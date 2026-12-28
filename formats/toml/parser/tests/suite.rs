//! toml-test (`scripts/fetch-toml-test.sh`), its list for TOML 1.1.0: every valid file is accepted
//! with the value the suite expects, and every invalid file is rejected with a rule. Skipped when the
//! suite has not been fetched, unless `PRUVO_REQUIRE_TOML_SUITE` is set, as in CI.
//!
//! The expected values are JSON, which the verified JSON parser reads. Each scalar there is a table of
//! its type and its value as a string.

use pruvo_json::result::{OutcomeX as JsonOutcome, ValueX as Json};
use pruvo_toml::parse::parse;
use pruvo_toml::result::{DateTimeX, DateX, OffsetX, OutcomeX, ScalarX, TimeX, ValueX};
use std::collections::BTreeMap;
use std::path::Path;

/// Deeper than any file nests.
const MAX_DEPTH: usize = 1000;

fn text(c: &[u32]) -> String {
    c.iter().map(|&c| char::from_u32(c).unwrap()).collect()
}

fn date(d: &DateX) -> String {
    format!("{:04}-{:02}-{:02}", d.year, d.month, d.day)
}

/// The suite writes fractions with or without trailing zeros, so they are left out here.
fn time(t: &TimeX) -> String {
    let f = text(&t.fraction);
    let f = f.trim_end_matches('0');
    let dot = if f.is_empty() { "" } else { "." };
    format!("{:02}:{:02}:{:02}{dot}{f}", t.hour, t.minute, t.second)
}

fn offset(o: &OffsetX) -> String {
    match o {
        OffsetX::Z => "Z".into(),
        OffsetX::Number {
            negative,
            hour,
            minute,
        } => format!("{}{hour:02}:{minute:02}", if *negative { '-' } else { '+' }),
    }
}

/// The suite's name for the scalar's type, and its value.
fn scalar(x: &ScalarX) -> (&'static str, String) {
    match x {
        ScalarX::String(c) => ("string", text(c)),
        ScalarX::Integer(t) => ("integer", text(t)),
        ScalarX::Float(t) => ("float", text(t)),
        ScalarX::Boolean(b) => ("bool", b.to_string()),
        ScalarX::DateTime(DateTimeX::Offset(d, t, o)) => {
            ("datetime", format!("{}T{}{}", date(d), time(t), offset(o)))
        }
        ScalarX::DateTime(DateTimeX::Local(d, t)) => {
            ("datetime-local", format!("{}T{}", date(d), time(t)))
        }
        ScalarX::DateTime(DateTimeX::Date(d)) => ("date-local", date(d)),
        ScalarX::DateTime(DateTimeX::Time(t)) => ("time-local", time(t)),
    }
}

fn integer(t: &str) -> i64 {
    let t = t.replace('_', "");
    for (prefix, radix) in [("0x", 16), ("0o", 8), ("0b", 2)] {
        if let Some(digits) = t.strip_prefix(prefix) {
            return i64::from_str_radix(digits, radix).unwrap();
        }
    }
    t.parse().unwrap()
}

fn same_scalar(x: &ScalarX, kind: &str, want: &str) -> bool {
    let (k, got) = scalar(x);
    k == kind
        && match kind {
            "integer" => integer(&got) == integer(want),
            "float" => {
                let number = |t: &str| t.replace('_', "").parse::<f64>().unwrap();
                let (a, b) = (number(&got), number(want));
                a.to_bits() == b.to_bits() || a == b || (a.is_nan() && b.is_nan())
            }
            // The same fraction, whatever zeros end it.
            "datetime" | "datetime-local" | "time-local" => {
                let (head, tail) = want.split_once('.').unwrap_or((want, ""));
                let n = tail.bytes().take_while(u8::is_ascii_digit).count();
                let f = tail[..n].trim_end_matches('0');
                let dot = if f.is_empty() { "" } else { "." };
                got == format!("{head}{dot}{f}{}", &tail[n..])
            }
            _ => got == want,
        }
}

/// The value is the one the suite expects. A scalar is `{"type": ..., "value": ...}`.
fn same(x: &ValueX, want: &Json) -> bool {
    match (x, want) {
        (ValueX::Scalar(x), Json::Object(ms)) if ms.len() == 2 => {
            let part = |name: &str| {
                ms.iter().find_map(|m| match &m.value {
                    Json::String(c) if text(&m.name) == name => Some(text(c)),
                    _ => None,
                })
            };
            match (part("type"), part("value")) {
                (Some(kind), Some(want)) => same_scalar(x, &kind, &want),
                _ => false,
            }
        }
        (ValueX::Array(xs), Json::Array(ws)) => {
            xs.len() == ws.len() && xs.iter().zip(ws).all(|(x, w)| same(x, w))
        }
        (ValueX::Table(ms), Json::Object(ws)) => {
            // Names are not repeated on either side.
            ms.len() == ws.len()
                && ms.iter().all(|m| {
                    ws.iter()
                        .any(|w| w.name == m.name && same(&m.value, &w.value))
                })
        }
        _ => false,
    }
}

#[test]
fn toml_test() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../toml-test/tests");
    if !dir.is_dir() {
        assert!(
            std::env::var_os("PRUVO_REQUIRE_TOML_SUITE").is_none(),
            "{} is missing: run scripts/fetch-toml-test.sh",
            dir.display()
        );
        eprintln!("skipped: run scripts/fetch-toml-test.sh first");
        return;
    }
    let list = std::fs::read_to_string(dir.join("files-toml-1.1.0")).unwrap();
    let mut valid = 0;
    let mut rules: BTreeMap<&str, usize> = BTreeMap::new();
    let mut wrong = Vec::new();
    for name in list.lines().filter(|l| l.ends_with(".toml")) {
        let r = parse(&std::fs::read(dir.join(name)).unwrap(), MAX_DEPTH).0;
        if name.starts_with("valid/") {
            valid += 1;
            let json = std::fs::read(dir.join(name).with_extension("json")).unwrap();
            let JsonOutcome::Accepted(want) = pruvo_json::parse::parse(&json, MAX_DEPTH).0 else {
                panic!("{name}: the expected value is not JSON");
            };
            match r {
                OutcomeX::Accepted(v) if same(&v, &want) => {}
                OutcomeX::Accepted(_) => wrong.push(format!("{name}: another value")),
                OutcomeX::NotToml(rule) => wrong.push(format!("{name}: {}", rule.id())),
                OutcomeX::ResourceLimit(l) => wrong.push(format!("{name}: {}", l.id())),
            }
        } else {
            match r {
                OutcomeX::NotToml(rule) => *rules.entry(rule.id()).or_default() += 1,
                _ => wrong.push(format!("{name}: not rejected")),
            }
        }
    }
    assert_eq!(wrong, Vec::<String>::new());
    assert_eq!(valid, 218);
    assert_eq!(rules.values().sum::<usize>(), 502);
    assert_eq!(
        rules.into_iter().collect::<Vec<_>>(),
        [
            ("TOML-BYTE-ORDER-MARK", 2),
            ("TOML-DATE-TIME", 30),
            ("TOML-ESCAPE", 6),
            ("TOML-ILLEGAL-BYTE-SEQUENCE", 9),
            ("TOML-KEY", 33),
            ("TOML-TABLE", 30),
            ("TOML-TEXT", 392),
        ]
    );
}
