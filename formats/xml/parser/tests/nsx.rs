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
        // The names' ends alone settle these, without the table of namespace names.
        (
            "<r xmlns:a='urn:x' xmlns:b='urn:x' a:k='1' b:kk='2'/>",
            None,
        ),
        (
            "<r xmlns:a='urn:x' xmlns:ba='urn:x' a:k='1' ba:j='2'/>",
            None,
        ),
        // The table is read only at the second tag.
        (
            "<r xmlns:a='urn:x' a:k='1' a:j='2'><s xmlns:b='urn:x' a:k='1' b:k='2'/></r>",
            Some("NSC-ATTRIBUTES-UNIQUE"),
        ),
        (
            "<!DOCTYPE r [<!ATTLIST r b:k CDATA 'd'>]><r xmlns:a='urn:x' xmlns:b='urn:x' a:k='1'/>",
            Some("NSC-ATTRIBUTES-UNIQUE"),
        ),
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

/// Many attributes on one tag, more than are compared two by two, with and without a clash.
#[test]
fn many_attributes() {
    for n in [2, 15, 16, 17, 40] {
        let atts: String = (2..n).map(|i| format!(" a:n{i}='v'")).collect();
        let tag = |last: &str| format!("<r xmlns:a='u' xmlns:b='u'{atts} a:x='v' b:{last}='v'/>");
        assert_eq!(agree(&u(&tag("y"))), Some(None), "{n} attributes");
        assert_eq!(
            agree(&u(&tag("x"))),
            Some(Some("NSC-ATTRIBUTES-UNIQUE")),
            "{n} attributes"
        );
    }
}

/// Generated documents over few prefixes, names and namespace names, so that many clash.
#[test]
fn generated() {
    let mut state = 7u64;
    let mut next = |n: u64| {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) % n
    };
    let (mut seen, mut unique) = (0, 0);
    for _ in 0..4000 {
        let mut d = String::from("<r xmlns:a='u' xmlns:b='v' xmlns:c='u'>");
        for _ in 0..1 + next(3) {
            let mut names: Vec<String> = Vec::new();
            for _ in 0..next(5) {
                let p = ["", "a:", "b:", "c:", "xmlns:"][next(5) as usize];
                let l = ["a", "b", "c", "ab", "k"][next(5) as usize];
                let name = format!("{p}{l}");
                if !names.contains(&name) {
                    names.push(name);
                }
            }
            d.push_str("<s");
            for name in &names {
                d.push_str(&format!(" {name}='{}'", ["u", "v", "w"][next(3) as usize]));
            }
            d.push_str("/>");
        }
        d.push_str("</r>");
        if let Some(r) = agree(&u(&d)) {
            seen += 1;
            unique += (r == Some("NSC-ATTRIBUTES-UNIQUE")) as usize;
        }
    }
    assert!(seen > 3000 && unique > 200, "{seen} seen, {unique} clash");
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
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(x) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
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
