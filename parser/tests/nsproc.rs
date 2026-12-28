//! Namespace processing over the tree's events (`nsproc::ns_root_of`), after the cascade and the
//! tree stage pass a document, agrees with the spec's checker over the same events
//! (`interp::namespaces::ns_events`). On hand-picked documents and the W3C suite once it has been
//! fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::cascade::upto_limits_x;
use pruvo_parser::nsproc::ns_root_of;
use pruvo_parser::nsx::ns_tables;
use pruvo_parser::ptstage::tree_x;
use pruvo_spec::expansion::Budget;
use pruvo_spec::interp::namespaces::{AttributeX, MEventX, NameX, ns_events};
use vstd::prelude::Ghost;

const BUDGET: Budget = Budget {
    max_depth: 64,
    max_count: 100_000,
    max_size: 10_000_000,
};

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

fn s(v: &[u32]) -> String {
    v.iter().filter_map(|&c| char::from_u32(c)).collect()
}

fn o(v: &Option<Vec<u32>>) -> String {
    match v {
        Some(x) => format!("Some({})", s(x)),
        None => "None".into(),
    }
}

fn name(n: &NameX) -> String {
    format!(
        "{{{}}}{}:{}",
        o(&n.namespace.as_deref().cloned()),
        o(&n.prefix),
        s(&n.local)
    )
}

fn atts(v: &[AttributeX]) -> String {
    v.iter()
        .map(|a| {
            format!(
                "{}={}{}",
                name(&a.name),
                s(&a.value),
                if a.specified { "" } else { "*" }
            )
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// A model event, every field written out.
fn key(e: &MEventX) -> String {
    match e {
        MEventX::Start(n, a, d, b) => format!(
            "<{} [{}] [{}] [{}]>",
            name(n),
            atts(a),
            atts(d),
            b.iter()
                .map(|(p, ns)| format!("{}={}", o(p), s(ns)))
                .collect::<Vec<_>>()
                .join(" ")
        ),
        MEventX::End => "</>".into(),
        MEventX::Text(t) => format!("T({})", s(t)),
        MEventX::Comment(c) => format!("C({})", s(c)),
        MEventX::Pi(t, d) => format!("P({} {})", s(t), s(d)),
    }
}

/// The parser's model events of `t`, checked against the spec's checker, if the cascade passes
/// `t` and the tree breaks no namespace constraint.
fn agree(t: &[u32]) -> Option<Vec<String>> {
    let (up, _) = upto_limits_x(t, BUDGET, Ghost::assume_new());
    if up.stop.is_some() {
        return None;
    }
    let (sk, x) = (up.skel?, up.st?);
    let (w, _, _, _, _) = tree_x(t, &sk, BUDGET, x, Ghost::assume_new());
    let (evs, _) = w.out?;
    let (tabs, _) = ns_tables(&evs);
    let want: Vec<String> = ns_events(&evs).iter().map(key).collect();
    let (got, _, _, _) = ns_root_of(evs, &tabs, Ghost::assume_new());
    let got: Vec<String> = got.iter().map(key).collect();
    assert_eq!(got, want, "document {:?}", s(t));
    Some(got)
}

#[test]
fn hand_picked() {
    let x = "http://www.w3.org/XML/1998/namespace";
    let xs = "Some(http://www.w3.org/2000/xmlns/)";
    let cases: Vec<(&str, Vec<String>)> = vec![
        (
            "<r/>",
            vec![
                format!("<{{None}}None:r [] [] [Some(xml)={}]>", x),
                "</>".into(),
            ],
        ),
        (
            "<p:r xmlns:p='urn:a' a='1' p:b='2'/>",
            vec![
                format!(
                    "<{{Some(urn:a)}}Some(p):r [{{None}}None:a=1 {{Some(urn:a)}}Some(p):b=2] [{{{xs}}}Some(xmlns):p=urn:a] [Some(xml)={} Some(p)=urn:a]>",
                    x
                ),
                "</>".into(),
            ],
        ),
        (
            "<r xmlns='urn:d'><s xmlns=''>t<!--c--><?p d?></s></r>",
            vec![
                format!(
                    "<{{Some(urn:d)}}None:r [] [{{{xs}}}None:xmlns=urn:d] [Some(xml)={} None=urn:d]>",
                    x
                ),
                format!(
                    "<{{None}}None:s [] [{{{xs}}}None:xmlns=] [Some(xml)={}]>",
                    x
                ),
                "T(t)".into(),
                "C(c)".into(),
                "P(p d)".into(),
                "</>".into(),
                "</>".into(),
            ],
        ),
    ];
    for (doc, want) in cases {
        let got = agree(&u(doc)).unwrap_or_else(|| panic!("the cascade stopped on {doc}"));
        assert_eq!(got, want, "document {doc}");
    }
    // Redeclared prefixes, defaulted declarations and entities: agreement only.
    for doc in [
        "<r xmlns:p='urn:a'><s xmlns:p='urn:b'><p:t/></s><p:t/></r>",
        "<!DOCTYPE r [<!ATTLIST r xmlns:p CDATA 'urn:d'>]><r><p:s/></r>",
        "<!DOCTYPE r [<!ENTITY e '<p:s xmlns:p=\"urn:e\"/>'>]><r xmlns:p='urn:a'>&e;<p:t/></r>",
        "<r xmlns:xml='http://www.w3.org/XML/1998/namespace'/>",
        "<r>a<![CDATA[b]]>c</r>",
        // A prefix rebound at every level, and a default namespace undeclared and declared again:
        // each tag's bindings in scope come from its parent's.
        "<p:a xmlns:p='u1' xmlns='d'><p:a xmlns:p='u2' xmlns=''><p:a xmlns:p='u3' xmlns='e'><p:a/></p:a></p:a></p:a>",
        "<a xmlns:p='u' xmlns:q='v'><b xmlns:p='w'><c xmlns:q='x'/><d/></b><e/></a>",
    ] {
        agree(&u(doc)).unwrap_or_else(|| panic!("the cascade stopped on {doc}"));
    }
}

/// The W3C suite documents up to 2 KiB that the cascade passes.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    for (_, x) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(x) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            if agree(&t).is_some() {
                seen += 1;
            }
        }
    }
    assert!(seen > 0);
    eprintln!("namespace processing agrees with the spec's checker on {seen} documents");
}
