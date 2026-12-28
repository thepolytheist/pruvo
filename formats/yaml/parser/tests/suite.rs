//! The YAML test suite (`scripts/fetch-yaml-test-suite.sh`): every valid text is accepted with the
//! events the suite expects, and every invalid one is rejected with a rule. The two exceptions are
//! record 0001's. JSONTestSuite's valid texts are accepted too, but for what YAML 1.2.2 leaves out.
//! Skipped when a suite has not been fetched, unless `PRUVO_REQUIRE_YAML_SUITE` is set, as in CI.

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
