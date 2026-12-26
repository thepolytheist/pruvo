//! The four namespace constraints over the tree's events (`nsx::nsc_violation_of`), after the
//! cascade and the tree stage pass a document, agree with the spec's checker over the same events
//! (`interp::namespaces::nsc_violation_x`). On hand-picked documents and the W3C suite once it has
//! been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::cascade::upto_limits_x;
use pruvo_parser::nsx::{ns_tables, nsc_violation_of};
use pruvo_parser::ptstage::tree_x;
use pruvo_spec::expansion::Budget;
use pruvo_spec::interp::namespaces::nsc_violation_x;
use vstd::prelude::Ghost;

const BUDGET: Budget = Budget {
    max_depth: 64,
    max_count: 100_000,
    max_size: 10_000_000,
};

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

/// The rule the parser's pass reports on `t`, checked against the spec's checker, if the cascade
/// passes `t`.
fn agree(t: &[u32]) -> Option<Option<&'static str>> {
    let (up, _) = upto_limits_x(t, BUDGET, Ghost::assume_new());
    if up.stop.is_some() {
        return None;
    }
    let (sk, x) = (up.skel?, up.st?);
    let (w, _, _, _, _) = tree_x(t, &sk, BUDGET, x, Ghost::assume_new());
    let (evs, _) = w.out?;
    let (tabs, _) = ns_tables(&evs);
    let (got, _, _, _) = nsc_violation_of(&evs, &tabs, Ghost::assume_new());
    let want = nsc_violation_x(&evs);
    assert_eq!(
        got.map(|r| r.id()),
        want.map(|r| r.id()),
        "document {:?}",
        t
    );
    Some(got.map(|r| r.id()))
}

#[test]
fn hand_picked() {
    let cases: Vec<(&str, Option<&str>)> = vec![
        ("<r/>", None),
        ("<p:r xmlns:p='urn:a'/>", None),
        ("<p:r/>", Some("NSC-PREFIX-DECLARED")),
        ("<r xmlns:p='urn:a'><p:s/></r>", None),
        (
            "<r><s xmlns:p='urn:a'/><p:s/></r>",
            Some("NSC-PREFIX-DECLARED"),
        ),
        ("<r xmlns:p=''/>", Some("NSC-NO-PREFIX-UNDECLARING")),
        ("<r xmlns=''/>", None),
        (
            "<r xmlns:xmlns='urn:a'/>",
            Some("NSC-RESERVED-PREFIXES-AND-NAMESPACE-NAMES"),
        ),
        (
            "<r xmlns:xml='urn:a'/>",
            Some("NSC-RESERVED-PREFIXES-AND-NAMESPACE-NAMES"),
        ),
        (
            "<r xmlns:xml='http://www.w3.org/XML/1998/namespace'/>",
            None,
        ),
        ("<r xml:lang='en'/>", None),
        (
            "<r xmlns:a='urn:x' xmlns:b='urn:x' a:k='1' b:k='2'/>",
            Some("NSC-ATTRIBUTES-UNIQUE"),
        ),
        ("<r xmlns:a='urn:x' xmlns:b='urn:y' a:k='1' b:k='2'/>", None),
        ("<r xmlns:a='urn:x' a:k='1' k='2'/>", None),
        (
            "<!DOCTYPE r [<!ATTLIST r xmlns:p CDATA 'urn:d'>]><r><p:s/></r>",
            None,
        ),
        (
            "<!DOCTYPE r [<!ENTITY e '<p:s/>'>]><r xmlns:p='urn:a'>&e;</r>",
            None,
        ),
    ];
    for (doc, want) in cases {
        let got = agree(&u(doc)).unwrap_or_else(|| panic!("the cascade stopped on {doc}"));
        assert_eq!(got, want, "document {doc}");
    }
}

/// The W3C suite documents up to 2 KiB that the cascade passes.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    let mut broke = 0;
    for (_, x) in &files {
        if let (Ok(t), _) = pruvo_parser::decl::decode(x) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t);
            if let Some(r) = agree(&t) {
                seen += 1;
                broke += r.is_some() as usize;
            }
        }
    }
    assert!(seen > 0);
    eprintln!(
        "the namespace pass agrees with the spec's checker on {seen} documents ({broke} break a constraint)"
    );
}
