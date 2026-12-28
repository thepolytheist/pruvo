//! The first event of the budgeted reading of the internal subset over the skeleton
//! (`dtdb::dtd_b_result`) agrees with the spec's checker of expansion
//! (`interp::entities::check_expansion`): when the reading decides the outcome, it is the spec's;
//! otherwise the reading succeeded. On hand-picked documents, and on the W3C suite once it has
//! been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_xml::document::rec_document;
use pruvo_xml::dtdb::dtd_b_result;
use pruvo_xml_spec::expansion::{Budget, ExpansionResult};
use pruvo_xml_spec::interp::entities::check_expansion;
use pruvo_xml_spec::interp::params::ReadBX;
use pruvo_xml_spec::model::Limit;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

fn show(e: &Option<ExpansionResult>) -> String {
    match e {
        None => "none".to_string(),
        Some(ExpansionResult::WithinBudget) => "within budget".to_string(),
        Some(ExpansionResult::NotWellFormed(rule)) => format!("fail {}", rule.id()),
        Some(ExpansionResult::ResourceLimit(l)) => format!(
            "limit {}",
            match l {
                Limit::EntityExpansionDepth => "depth",
                Limit::EntityExpansionCount => "count",
                Limit::EntityExpansionSize => "size",
            }
        ),
    }
}

const BUDGETS: [(u64, u64, u64); 5] = [
    (0, 0, 0),
    (1, 1, 5),
    (1, 3, 100),
    (2, 100, 1000),
    (64, 100_000, 10_000_000),
];

/// Whether the reading decided the outcome, on the document `t` with the budget `b`; `None` when
/// the recognizer rejects the document.
fn agree(t: &[u32], b: Budget) -> Option<bool> {
    let (s, _) = rec_document(t);
    let s = s?;
    let (e, rb, _) = dtd_b_result(t, &s, b);
    match e {
        Some(e) => {
            assert_eq!(
                show(&Some(e)),
                show(&Some(check_expansion(t, b))),
                "document {t:02X?}, budget {b:?}"
            );
            Some(true)
        }
        None => {
            assert!(
                matches!(rb, ReadBX::Ok(..)),
                "document {t:02X?}, budget {b:?}"
            );
            Some(false)
        }
    }
}

fn budget(l: (u64, u64, u64)) -> Budget {
    Budget {
        max_depth: l.0,
        max_count: l.1,
        max_size: l.2,
    }
}

#[test]
fn hand_picked() {
    use ExpansionResult::*;
    use Limit::*;
    use pruvo_xml_spec::rules::Rule::*;
    // Each document with the outcome under each of `BUDGETS`, `None` where the reading succeeds.
    let cases: [(&str, [Option<ExpansionResult>; 5]); 8] = [
        ("<a/>", [None, None, None, None, None]),
        (
            "<!DOCTYPE a [<!ENTITY e 'x'>]><a>&e;</a>",
            [None, None, None, None, None],
        ),
        (
            "<!DOCTYPE a [<!ENTITY % p '<!ENTITY e \"x\">'>%p;]><a>&e;</a>",
            [
                Some(ResourceLimit(EntityExpansionDepth)),
                Some(ResourceLimit(EntityExpansionSize)),
                None,
                None,
                None,
            ],
        ),
        (
            "<!DOCTYPE a [<!ENTITY % p '&#37;p;'>%p;]><a/>",
            [
                Some(ResourceLimit(EntityExpansionDepth)),
                Some(NotWellFormed(WfcNoRecursion)),
                Some(NotWellFormed(WfcNoRecursion)),
                Some(NotWellFormed(WfcNoRecursion)),
                Some(NotWellFormed(WfcNoRecursion)),
            ],
        ),
        (
            "<?xml version='1.0' standalone='yes'?><!DOCTYPE a [%p;]><a/>",
            [None, None, None, None, None],
        ),
        (
            "<!DOCTYPE a [<!ENTITY % p '<!--'>%p;]><a/>",
            [
                Some(NotWellFormed(WfcPeBetweenDeclarations)),
                Some(NotWellFormed(WfcPeBetweenDeclarations)),
                Some(NotWellFormed(WfcPeBetweenDeclarations)),
                Some(NotWellFormed(WfcPeBetweenDeclarations)),
                Some(NotWellFormed(WfcPeBetweenDeclarations)),
            ],
        ),
        (
            "<!DOCTYPE a [<!ENTITY % p '<!ENTITY e \"&#37;q;\">'>%p;]><a/>",
            [
                Some(NotWellFormed(WfcPEsInInternalSubset)),
                Some(NotWellFormed(WfcPEsInInternalSubset)),
                Some(NotWellFormed(WfcPEsInInternalSubset)),
                Some(NotWellFormed(WfcPEsInInternalSubset)),
                Some(NotWellFormed(WfcPEsInInternalSubset)),
            ],
        ),
        (
            "<!DOCTYPE a [<!ENTITY % p ''>%p;%p;%p;%p;]><a/>",
            [
                Some(ResourceLimit(EntityExpansionDepth)),
                Some(ResourceLimit(EntityExpansionCount)),
                Some(ResourceLimit(EntityExpansionCount)),
                None,
                None,
            ],
        ),
    ];
    for (doc, want) in cases {
        let t = u(doc);
        let (s, _) = rec_document(&t);
        let s = s.unwrap_or_else(|| panic!("document {doc} is not recognized"));
        for (k, l) in BUDGETS.iter().enumerate() {
            let b = budget(*l);
            assert!(agree(&t, b).is_some());
            let (e, _, _) = dtd_b_result(&t, &s, b);
            assert_eq!(show(&e), show(&want[k]), "document {doc}, budget {l:?}");
        }
    }
}

/// Every W3C suite `.xml` document up to 2 KiB that `decl::decode` accepts, after line-end
/// normalization, under two budgets.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let (mut seen, mut decided) = (0, 0);
    for (_, b) in &files {
        if let (Ok((t, cr)), _) = pruvo_xml::decl::decode(b) {
            let (t, _) = pruvo_xml::normalize::le_norm_in_place(t, cr);
            for l in [BUDGETS[2], BUDGETS[4]] {
                if let Some(d) = agree(&t, budget(l)) {
                    seen += 1;
                    if d {
                        decided += 1;
                    }
                }
            }
        }
    }
    assert!(seen > 0);
    eprintln!(
        "agreed with the spec on {seen} suite readings, {decided} of them decided by the reading"
    );
}
