//! The outcome of expansion (`xoutcome::expansion_result`) is the spec's checker's
//! (`interp::entities::check_expansion`), under several budgets: on hand-picked documents, and on
//! the W3C suite once it has been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::document::rec_document;
use pruvo_parser::xoutcome::expansion_result;
use pruvo_spec::expansion::{Budget, ExpansionResult};
use pruvo_spec::interp::entities::check_expansion;
use pruvo_spec::model::Limit;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

fn show(e: &ExpansionResult) -> String {
    match e {
        ExpansionResult::WithinBudget => "within budget".to_string(),
        ExpansionResult::NotWellFormed(rule) => format!("fail {}", rule.id()),
        ExpansionResult::ResourceLimit(l) => format!(
            "limit {}",
            match l {
                Limit::EntityExpansionDepth => "depth",
                Limit::EntityExpansionCount => "count",
                Limit::EntityExpansionSize => "size",
            }
        ),
    }
}

const BUDGETS: [Budget; 3] = [
    Budget {
        max_depth: 1,
        max_count: 3,
        max_size: 100,
    },
    Budget {
        max_depth: 3,
        max_count: 10,
        max_size: 40,
    },
    Budget {
        max_depth: 64,
        max_count: 100_000,
        max_size: 10_000_000,
    },
];

/// Ours under each budget, after checking it against the spec's; `None` when the recognizer
/// rejects the document or its internal subset breaks WFC PEs in Internal Subset.
fn agree(t: &[u32]) -> Option<Vec<String>> {
    let (s, _) = rec_document(t);
    let s = s?;
    let pes = s
        .doctype
        .as_ref()
        .and_then(|d| d.subset.as_ref())
        .is_none_or(|sub| sub.pes_ok);
    if !pes {
        return None;
    }
    let mut res = Vec::new();
    for b in BUDGETS {
        let (ours, _) = expansion_result(t, &s, b);
        let want = check_expansion(t, b);
        assert_eq!(
            show(&ours),
            show(&want),
            "document {:?}, budget {b:?}",
            t.iter()
                .map(|&c| char::from_u32(c).unwrap_or('?'))
                .collect::<String>()
        );
        res.push(show(&ours));
    }
    Some(res)
}

#[test]
fn hand_picked() {
    let ok = "within budget";
    let lol = "<!DOCTYPE r [<!ENTITY a 'xy'><!ENTITY b '&a;&a;&a;'><!ENTITY c '&b;&b;&b;'><!ENTITY d '&c;&c;&c;'>]><r>&d;</r>";
    let cases: Vec<(&str, [&str; 3])> = vec![
        ("<r/>", [ok; 3]),
        ("<!DOCTYPE r [<!ENTITY a 'xyz'>]><r>&a;&a;</r>", [ok; 3]),
        // A limit of the budgeted reading decides first.
        (
            "<!DOCTYPE a [<!ENTITY % p ''>%p;%p;%p;%p;]><a/>",
            ["limit count", ok, ok],
        ),
        // A constraint before the limits.
        (
            "<!DOCTYPE a [<!ENTITY e '&e;'>]><a>&e;</a>",
            ["fail WFC-NO-RECURSION"; 3],
        ),
        (
            "<!DOCTYPE a [<!ENTITY e '<b>'>]><a>&e;</a>",
            ["fail P-43-CONTENT"; 3],
        ),
        // The limits of the document's expansions.
        (lol, ["limit depth", "limit depth", ok]),
        (
            "<!DOCTYPE r [<!ENTITY a 'xxxxxxxxxxxxxxxxxxxxx'>]><r>&a;&a;</r>",
            [ok, "limit size", ok],
        ),
    ];
    for (doc, want) in cases {
        let got = agree(&u(doc)).unwrap_or_else(|| panic!("document {doc} is not compared"));
        assert_eq!(got, want.to_vec(), "document {doc}");
    }
}

/// The W3C suite documents up to 2 KiB that the recognizer accepts.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    for (_, b) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(b) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            if agree(&t).is_some() {
                seen += 1;
            }
        }
    }
    assert!(seen > 0);
    eprintln!("The outcome of expansion agreed with the spec on {seen} suite documents");
}
