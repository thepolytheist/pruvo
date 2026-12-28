//! The parser's cascade through the tree's limits (`cascade::upto_limits_x`) agrees with the spec's
//! end-to-end checker (`interp::outcome::document_result`), under several budgets: where the cascade
//! stops, the spec gives the same rule or limit; where it does not, the spec's outcome comes from a
//! later step (a namespace constraint, or acceptance). On hand-picked
//! documents, the W3C suite once it has been fetched (`scripts/fetch-xmlts.sh`), and the local
//! mutation corpus (`--ignored`).

mod common;

use pruvo_xml::cascade::{Stop, upto_limits_x};
use pruvo_xml_spec::expansion::Budget;
use pruvo_xml_spec::interp::outcome::{OutcomeX, document_result};
use pruvo_xml_spec::model::Limit;
use pruvo_xml_spec::rules::Rule;
use vstd::prelude::Ghost;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

const BUDGETS: [Budget; 2] = [
    Budget {
        max_depth: 3,
        max_count: 10,
        max_size: 200,
    },
    Budget {
        max_depth: 64,
        max_count: 100_000,
        max_size: 10_000_000,
    },
];

/// The rules the steps after the cascade can report.
fn later_rule(r: Rule) -> bool {
    matches!(
        r,
        Rule::NscReservedPrefixesAndNamespaceNames
            | Rule::NscPrefixDeclared
            | Rule::NscNoPrefixUndeclaring
            | Rule::NscAttributesUnique
    )
}

fn lim(l: &Limit) -> &'static str {
    match l {
        Limit::EntityExpansionDepth => "depth",
        Limit::EntityExpansionCount => "count",
        Limit::EntityExpansionSize => "size",
    }
}

fn show(t: &[u32]) -> String {
    t.iter()
        .map(|&c| char::from_u32(c).unwrap_or('?'))
        .collect::<String>()
}

/// Where the cascade stops on `t` under `b`, after checking it against the spec's outcome.
fn agree(t: &[u32], b: Budget) -> Option<String> {
    let (r, _) = upto_limits_x(t, b, Ghost::assume_new());
    let want = document_result(t, b);
    match (&r.stop, &want) {
        (Some(Stop::Rule(x)), OutcomeX::NotWellFormed(y)) => {
            assert_eq!(x.id(), y.id(), "document {:?}", show(t));
            Some(x.id().to_string())
        }
        (Some(Stop::Unsupported(x)), OutcomeX::Unsupported(y)) => {
            assert_eq!(x.id(), y.id(), "document {:?}", show(t));
            Some(format!("unsupported {}", x.id()))
        }
        (Some(Stop::Limit(x)), OutcomeX::ResourceLimit(y)) => {
            assert_eq!(lim(x), lim(y), "document {:?}", show(t));
            Some(format!("limit {}", lim(x)))
        }
        (None, OutcomeX::Accepted(_)) => None,
        (None, OutcomeX::NotWellFormed(y)) if later_rule(*y) => None,
        _ => panic!("document {:?}: the cascade and the spec disagree", show(t)),
    }
}

#[test]
fn hand_picked() {
    let cases: Vec<(&str, Option<&str>)> = vec![
        ("<r/>", None),
        ("<r>", Some("P-1-DOCUMENT")),
        ("<r></s>", Some("WFC-ELEMENT-TYPE-MATCH")),
        ("<r a='1' a='2'/>", Some("WFC-UNIQUE-ATT-SPEC")),
        ("<r>&u;</r>", Some("WFC-ENTITY-DECLARED")),
        (
            "<!DOCTYPE r [<!ENTITY e '<s>'>]><r>&e;</r>",
            Some("P-43-CONTENT"),
        ),
        (
            "<!DOCTYPE r [<!ENTITY e '<s></t>'>]><r>&e;</r>",
            Some("WFC-ELEMENT-TYPE-MATCH"),
        ),
        ("<a:b:r/>", Some("NS-P-7-QNAME")),
        ("<r><?a:b x?></r>", Some("NS-P-4-NCNAME")),
        (
            "<!DOCTYPE r [<!ENTITY e SYSTEM 'e.xml'>]><r>&e;</r>",
            Some("unsupported OUT-OF-SCOPE-UNREAD-ENTITY"),
        ),
        ("<p:r/>", None),
    ];
    for (doc, want) in cases {
        let got = agree(&u(doc), BUDGETS[1]);
        assert_eq!(got.as_deref(), want, "document {doc}");
    }
}

/// Documents whose tree exceeds the small budget through the default values its start tags receive.
#[test]
fn tree_limits() {
    let many = |n: usize| "<a/>".repeat(n);
    let cases: Vec<(String, Option<&str>)> = vec![
        // Each `a` receives `v`, one expansion of `e` each.
        (
            format!("<!DOCTYPE r [<!ENTITY e 'x'><!ATTLIST a v CDATA '&e;'>]><r>{}</r>", many(4)),
            None,
        ),
        (
            format!("<!DOCTYPE r [<!ENTITY e 'x'><!ATTLIST a v CDATA '&e;'>]><r>{}</r>", many(12)),
            Some("limit count"),
        ),
        // Few expansions, each long.
        (
            format!(
                "<!DOCTYPE r [<!ENTITY e '{}'><!ATTLIST a v CDATA '&e;'>]><r>{}</r>",
                "y".repeat(40),
                many(6)
            ),
            Some("limit size"),
        ),
        // A specified attribute receives no default.
        (
            format!(
                "<!DOCTYPE r [<!ENTITY e 'x'><!ATTLIST a v CDATA '&e;'>]><r>{}</r>",
                "<a v='1'/>".repeat(12)
            ),
            None,
        ),
        // Tags read in a replacement text receive defaults too, once per reference.
        (
            "<!DOCTYPE r [<!ENTITY e 'x'><!ENTITY f '<a/><a/><a/>'><!ATTLIST a v CDATA '&e;'>]><r>&f;&f;&f;&f;</r>"
                .to_string(),
            Some("limit count"),
        ),
    ];
    for (doc, want) in cases {
        let got = agree(&u(&doc), BUDGETS[0]);
        assert_eq!(got.as_deref(), want, "document {doc}");
    }
}

/// The W3C suite documents up to 2 KiB, under each budget.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    let mut stopped = 0;
    for (_, x) in &files {
        if let (Ok((t, cr)), _) = pruvo_xml::decl::decode(x) {
            let (t, _) = pruvo_xml::normalize::le_norm_in_place(t, cr);
            for b in BUDGETS {
                seen += 1;
                stopped += agree(&t, b).is_some() as usize;
            }
        }
    }
    assert!(seen > 0);
    eprintln!("the cascade agrees with the spec's outcome on {seen} runs ({stopped} stopped)");
}

/// Every mutation-corpus input up to 2 KiB, under the larger budget. The corpus is local, so this runs
/// only with `--ignored`; see `common::corpus_files`.
#[test]
#[ignore = "needs the local mutation corpus (formats/xml/fuzz/mutation/corpus/bytes)"]
fn mutation_corpus() {
    let Some(files) = common::corpus_files(2048) else {
        return;
    };
    let mut seen = 0;
    for (_, x) in &files {
        if let (Ok((t, cr)), _) = pruvo_xml::decl::decode(x) {
            let (t, _) = pruvo_xml::normalize::le_norm_in_place(t, cr);
            // One budget: the spec's checker is slow, and the W3C run covers both.
            agree(&t, BUDGETS[1]);
            seen += 1;
        }
    }
    eprintln!("the cascade agrees with the spec's outcome on {seen} corpus runs");
}
