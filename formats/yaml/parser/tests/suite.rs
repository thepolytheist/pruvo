//! The YAML test suite (`scripts/fetch-yaml-test-suite.sh`): every valid text is accepted with the
//! events the suite expects, and every invalid one is rejected with a rule. The two exceptions are
//! record 0001's. JSONTestSuite's valid texts are accepted too. The values of both are compared with the
//! JSON, which `pruvo-json` reads.
//! Skipped when a suite has not been fetched, unless `PRUVO_REQUIRE_YAML_SUITE` is set, as in CI.

use pruvo_json::parse::parse as parse_json;
use pruvo_json::result::{OutcomeX as JsonOutcome, ValueX as Json};
use pruvo_yaml::load::load;
use pruvo_yaml::loaded::{LimitsX, LoadedX, ValueX};
use pruvo_yaml::parse::parse;
use pruvo_yaml::result::{NodeX, OutcomeX, PropsX, TagX};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// Deeper than any file nests.
const MAX_DEPTH: usize = 1000;

fn text(c: &[u32]) -> String {
    c.iter().map(|&c| char::from_u32(c).unwrap()).collect()
}

fn escaped(t: &str) -> String {
    let mut out = String::new();
    for c in t.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\u{8}' => out.push_str("\\b"),
            c => out.push(c),
        }
    }
    out
}

fn props(p: &PropsX) -> String {
    let anchor = p.anchor.as_ref().map(|a| format!(" &{}", text(a)));
    let tag = p.tag.as_ref().map(|t| match t {
        TagX::NonSpecific => " <!>".to_string(),
        TagX::Full { prefix, suffix } => format!(" <{}{}>", text(prefix), text(suffix)),
    });
    anchor.unwrap_or_default() + &tag.unwrap_or_default()
}

/// The suite's events, without the style of a collection, and with every scalar that is not plain as
/// one in double quotes.
fn events(n: &NodeX, out: &mut Vec<String>) {
    match n {
        NodeX::Alias(a) => out.push(format!("=ALI *{}", text(a))),
        NodeX::Scalar {
            props: p,
            text: t,
            plain,
        } => out.push(format!(
            "=VAL{} {}{}",
            props(p),
            if *plain { ':' } else { '"' },
            escaped(&text(t))
        )),
        NodeX::Sequence { props: p, nodes } => {
            out.push(format!("+SEQ{}", props(p)));
            nodes.iter().for_each(|n| events(n, out));
            out.push("-SEQ".into());
        }
        NodeX::Mapping { props: p, entries } => {
            out.push(format!("+MAP{}", props(p)));
            for e in entries {
                events(&e.key, out);
                events(&e.value, out);
            }
            out.push("-MAP".into());
        }
    }
}

/// An event of the suite in the same form.
fn expected(line: &str) -> String {
    for doc in ["+DOC", "-DOC"] {
        if line.starts_with(doc) {
            return doc.into();
        }
    }
    for (open, style) in [("+SEQ", " []"), ("+MAP", " {}")] {
        if let Some(rest) = line.strip_prefix(open) {
            return format!("{open}{}", rest.strip_prefix(style).unwrap_or(rest));
        }
    }
    let Some(mut rest) = line.strip_prefix("=VAL") else {
        return line.into();
    };
    let mut out = "=VAL".to_string();
    while rest.starts_with(" &") || rest.starts_with(" <") {
        let end = rest[1..].find(' ').unwrap() + 1;
        out += &rest[..end];
        rest = &rest[end..];
    }
    let style = if rest.starts_with(" :") { ":" } else { "\"" };
    out + " " + style + &rest[2..]
}

fn is_there(dir: &Path, script: &str) -> bool {
    if dir.is_dir() {
        return true;
    }
    assert!(
        std::env::var_os("PRUVO_REQUIRE_YAML_SUITE").is_none(),
        "{} is missing: run {script}",
        dir.display()
    );
    eprintln!("skipped: run {script} first");
    false
}

/// The folders with a test: `XXXX`, or `XXXX/NN` where one has several.
fn tests(dir: &Path) -> Vec<PathBuf> {
    let subdirs = |d: &Path| {
        let mut v: Vec<PathBuf> = std::fs::read_dir(d)
            .unwrap()
            .map(|e| e.unwrap().path())
            .filter(|p| p.is_dir())
            .collect();
        v.sort();
        v
    };
    let mut out = Vec::new();
    for d in subdirs(dir) {
        if d.ends_with("name") || d.ends_with("tags") {
            continue;
        }
        if d.join("in.yaml").is_file() {
            out.push(d);
        } else {
            out.extend(subdirs(&d));
        }
    }
    out
}

#[test]
fn yaml_test_suite() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../yaml-test-suite");
    if !is_there(&dir, "scripts/fetch-yaml-test-suite.sh") {
        return;
    }
    let mut same = 0;
    let mut rules: BTreeMap<&str, usize> = BTreeMap::new();
    let mut other = Vec::new();
    for d in tests(&dir) {
        let name = d.strip_prefix(&dir).unwrap().display().to_string();
        let r = parse(&std::fs::read(d.join("in.yaml")).unwrap(), MAX_DEPTH).0;
        let invalid = d.join("error").is_file();
        match r {
            OutcomeX::NotYaml(rule) if invalid => *rules.entry(rule.id()).or_default() += 1,
            OutcomeX::NotYaml(rule) => other.push(format!("{name}: {}", rule.id())),
            OutcomeX::ResourceLimit(l) => other.push(format!("{name}: {}", l.id())),
            OutcomeX::Accepted(_) if invalid => other.push(format!("{name}: accepted")),
            OutcomeX::Accepted(docs) => {
                let mut got = vec!["+STR".to_string()];
                for doc in &docs {
                    got.push("+DOC".into());
                    events(&doc.root, &mut got);
                    got.push("-DOC".into());
                }
                got.push("-STR".into());
                let want = std::fs::read_to_string(d.join("test.event")).unwrap();
                let want: Vec<String> = want
                    .strip_suffix('\n')
                    .unwrap_or(&want)
                    .split('\n')
                    .map(expected)
                    .collect();
                if got == want {
                    same += 1;
                } else {
                    other.push(format!("{name}: other events"));
                }
            }
        }
    }
    // Record 0001: here the suite expects what the text of YAML 1.2.2 does not say.
    assert_eq!(
        other,
        ["JEF9/02: other events", "L24T/01: other events"],
        "exceptions"
    );
    assert_eq!(same, 306);
    assert_eq!(
        rules.into_iter().collect::<Vec<_>>(),
        [("YAML-DIRECTIVE", 1), ("YAML-STREAM", 92), ("YAML-TAG", 1)]
    );
}

/// "Every JSON file is also a valid YAML file", §1.3.
#[test]
fn json_test_suite() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../json/JSONTestSuite/test_parsing");
    if !is_there(&dir, "scripts/fetch-jsontestsuite.sh") {
        return;
    }
    let mut n = 0;
    for e in std::fs::read_dir(dir).unwrap() {
        let p = e.unwrap().path();
        let name = p.file_name().unwrap().to_string_lossy().into_owned();
        if !name.starts_with("y_") {
            continue;
        }
        n += 1;
        let r = parse(&std::fs::read(&p).unwrap(), MAX_DEPTH).0;
        assert!(matches!(r, OutcomeX::Accepted(_)), "{name}");
    }
    assert_eq!(n, 95);
}

fn values(x: &[u8]) -> Result<Vec<ValueX>, &'static str> {
    let limits = LimitsX {
        max_depth: MAX_DEPTH,
        max_copied: 100_000,
        max_key_digits: 100,
    };
    match load(x, limits).0 {
        LoadedX::Accepted(vs) => Ok(vs),
        LoadedX::Rejected(rule) => Err(rule.id()),
        LoadedX::ResourceLimit(limit) => Err(limit.id()),
    }
}

/// A number as JSON readers take it, in binary64.
fn number(t: &str) -> f64 {
    let whole = |digits, base| u64::from_str_radix(digits, base).unwrap() as f64;
    if let Some(d) = t.strip_prefix("0x") {
        whole(d, 16)
    } else if let Some(d) = t.strip_prefix("0o") {
        whole(d, 8)
    } else {
        t.parse().unwrap()
    }
}

/// Whether `v` is what `j` says. JSON has no tags, its keys are
/// texts, and the suite does not keep the order of a mapping's entries.
fn agrees(v: &ValueX, j: &Json) -> bool {
    match (v, j) {
        (ValueX::Null, Json::Null) => true,
        (ValueX::Bool(a), Json::Bool(b)) => a == b,
        (ValueX::Int(a) | ValueX::Float(a), Json::Number(b)) => {
            number(&text(a)) == number(&text(b))
        }
        (ValueX::Str { text: a, .. }, Json::String(b)) => a == b,
        (ValueX::Sequence { items, .. }, Json::Array(js)) => {
            items.len() == js.len() && items.iter().zip(js).all(|(v, j)| agrees(v, j))
        }
        (ValueX::Mapping { entries, .. }, Json::Object(ms)) => {
            entries.len() == ms.len()
                && entries.iter().all(|e| {
                    let key = match &e.key {
                        ValueX::Null => &Vec::new(),
                        ValueX::Str { text, .. } | ValueX::Int(text) | ValueX::Float(text) => text,
                        _ => return false,
                    };
                    ms.iter()
                        .any(|m| *key == m.name && agrees(&e.value, &m.value))
                })
        }
        _ => false,
    }
}

/// The JSON texts of a file, each of whole lines.
fn json_texts(file: &str) -> Vec<Json> {
    let mut out = Vec::new();
    let mut part = String::new();
    for line in file.lines() {
        part += line;
        part.push('\n');
        if let JsonOutcome::Accepted(v) = parse_json(part.as_bytes(), MAX_DEPTH).0 {
            out.push(v);
            part.clear();
        }
    }
    assert!(part.trim().is_empty(), "{part}");
    out
}

/// The suite's `in.json`, the values each valid text stands for, where JSON can write them.
#[test]
fn yaml_test_suite_values() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../yaml-test-suite");
    if !is_there(&dir, "scripts/fetch-yaml-test-suite.sh") {
        return;
    }
    let mut same = 0;
    let mut other = Vec::new();
    for d in tests(&dir) {
        if d.join("error").is_file() {
            continue;
        }
        let name = d.strip_prefix(&dir).unwrap().display().to_string();
        let got = match values(&std::fs::read(d.join("in.yaml")).unwrap()) {
            Ok(got) => got,
            Err(id) => {
                other.push(format!("{name}: {id}"));
                continue;
            }
        };
        let Ok(want) = std::fs::read_to_string(d.join("in.json")) else {
            continue;
        };
        let want = json_texts(&want);
        if got.len() == want.len() && got.iter().zip(&want).all(|(v, j)| agrees(v, j)) {
            same += 1;
        } else {
            other.push(format!("{name}: other values"));
        }
    }
    // Record 0001's two exceptions, and two texts with equal keys, which `parse` accepts.
    assert_eq!(
        other,
        [
            "2JQS: YAML-DUPLICATE-KEY",
            "JEF9/02: other values",
            "L24T/01: other values",
            "X38W: YAML-DUPLICATE-KEY"
        ],
        "exceptions"
    );
    assert_eq!(same, 277);
}

#[test]
fn json_test_suite_values() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../json/JSONTestSuite/test_parsing");
    if !is_there(&dir, "scripts/fetch-jsontestsuite.sh") {
        return;
    }
    let mut same = 0;
    let mut other = Vec::new();
    for e in std::fs::read_dir(dir).unwrap() {
        let p = e.unwrap().path();
        let name = p.file_name().unwrap().to_string_lossy().into_owned();
        if !name.starts_with("y_") {
            continue;
        }
        let x = std::fs::read(&p).unwrap();
        let JsonOutcome::Accepted(want) = parse_json(&x, MAX_DEPTH).0 else {
            panic!("{name}");
        };
        match values(&x) {
            Ok(got) if got.len() == 1 && agrees(&got[0], &want) => same += 1,
            Ok(_) => other.push(format!("{name}: other values")),
            Err(id) => other.push(format!("{name}: {id}")),
        }
    }
    other.sort();
    // JSON lets names repeat, and YAML does not, §1.3.
    assert_eq!(
        other,
        [
            "y_object_duplicated_key.json: YAML-DUPLICATE-KEY",
            "y_object_duplicated_key_and_value.json: YAML-DUPLICATE-KEY"
        ],
        "exceptions"
    );
    assert_eq!(same, 93);
}
