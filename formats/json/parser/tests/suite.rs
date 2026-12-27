//! JSONTestSuite (`scripts/fetch-jsontestsuite.sh`): every `y_` file is accepted, every `n_` file is
//! rejected with a rule, and each `i_` file, which the RFC leaves open, has the outcome recorded in
//! `suite-open-cases.txt`. Skipped when the suite has not been fetched, unless
//! `PRUVO_REQUIRE_JSON_SUITE` is set, as in CI.

use pruvo_json::parse::parse;
use pruvo_json::result::OutcomeX;
use std::fmt::Write;
use std::path::Path;

/// Deeper than any `y_` or `i_` file nests.
const MAX_DEPTH: usize = 1000;

fn outcome(x: &[u8], max_depth: usize) -> &'static str {
    match parse(x, max_depth).0 {
        OutcomeX::Accepted(_) => "accepted",
        OutcomeX::NotJson(rule) => rule.id(),
        OutcomeX::ResourceLimit(limit) => limit.id(),
    }
}

#[test]
fn json_test_suite() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../JSONTestSuite/test_parsing");
    if !dir.is_dir() {
        assert!(
            std::env::var_os("PRUVO_REQUIRE_JSON_SUITE").is_none(),
            "{} is missing: run scripts/fetch-jsontestsuite.sh",
            dir.display()
        );
        eprintln!("skipped: run scripts/fetch-jsontestsuite.sh first");
        return;
    }
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    let mut counts = (0, 0, 0);
    let mut open = String::new();
    let mut wrong = Vec::new();
    for name in &names {
        let got = outcome(&std::fs::read(dir.join(name)).unwrap(), MAX_DEPTH);
        match &name[..2] {
            "y_" => {
                counts.0 += 1;
                if got != "accepted" {
                    wrong.push(format!("{name}: {got}"));
                }
            }
            "n_" => {
                counts.1 += 1;
                // Not JSON at any depth, so never merely a limit.
                if !got.starts_with("JSON-") {
                    wrong.push(format!("{name}: {got}"));
                }
            }
            _ => {
                counts.2 += 1;
                writeln!(open, "{name} {got}").unwrap();
            }
        }
    }
    assert_eq!(wrong, Vec::<String>::new());
    assert_eq!(counts, (95, 188, 35));
    assert_eq!(open, include_str!("suite-open-cases.txt"));
}
