//! The document's model in the parser (`docmodelx::doc_model_of`), after the cascade and the tree
//! stage pass a document, agrees with the spec's checker (`interp::outcome::document_result`)
//! wherever that accepts it: the XML declaration's values, the comments and PIs around the document
//! element, and the document element after namespace processing. On hand-picked documents and the
//! W3C suite once it has been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::cascade::upto_limits_x;
use pruvo_parser::docmodelx::doc_model_of;
use pruvo_parser::nsx::ns_tables;
use pruvo_parser::ptstage::tree_x;
use pruvo_spec::expansion::Budget;
use pruvo_spec::interp::docmodel::{DocumentX, MiscX};
use pruvo_spec::interp::namespaces::MEventX;
use pruvo_spec::interp::outcome::{OutcomeX, document_result};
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
    v.as_deref().map(s).unwrap_or_else(|| "-".into())
}

fn miscs(v: &[MiscX]) -> String {
    v.iter()
        .map(|m| match m {
            MiscX::Comment(c) => format!("C({})", s(c)),
            MiscX::Pi(t, d) => format!("P({}|{})", s(t), s(d)),
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn name(n: &pruvo_spec::interp::namespaces::NameX) -> String {
    format!(
        "{{{}}}{}:{}",
        o(&n.namespace.as_deref().cloned()),
        o(&n.prefix),
        s(&n.local)
    )
}

fn ev(e: &MEventX) -> String {
    match e {
        MEventX::Start(n, a, d, b) => {
            let atts = |v: &[pruvo_spec::interp::namespaces::AttributeX]| {
                v.iter()
                    .map(|x| format!("{}={}{}", name(&x.name), s(&x.value), x.specified))
                    .collect::<Vec<_>>()
                    .join(" ")
            };
            let sc: Vec<String> = b
                .iter()
                .map(|(p, ns)| format!("{}={}", o(p), s(ns)))
                .collect();
            format!(
                "<{} [{}] [{}] [{}]>",
                name(n),
                atts(a),
                atts(d),
                sc.join(" ")
            )
        }
        MEventX::End => "</>".into(),
        MEventX::Text(t) => format!("T({})", s(t)),
        MEventX::Comment(c) => format!("C({})", s(c)),
        MEventX::Pi(t, d) => format!("P({}|{})", s(t), s(d)),
    }
}

/// A document model, every field written out.
fn key(d: &DocumentX) -> String {
    let decl = match &d.xml_declaration {
        None => "-".to_string(),
        Some(x) => format!("{}/{}/{:?}", s(&x.version), o(&x.encoding), x.standalone),
    };
    let root: Vec<String> = d.root.iter().map(ev).collect();
    format!(
        "{decl} ; {} ; {} ; {}",
        miscs(&d.misc_before),
        root.join(""),
        miscs(&d.misc_after)
    )
}

/// The parser's model of `t`, checked against the spec's checker, if the cascade passes `t` and
/// the checker accepts it.
fn agree(t: &[u32]) -> Option<String> {
    let OutcomeX::Accepted(want) = document_result(t, BUDGET) else {
        return None;
    };
    let (up, _) = upto_limits_x(t, BUDGET, Ghost::assume_new());
    assert!(up.stop.is_none(), "the cascade stopped on {:?}", s(t));
    let (sk, x) = (up.skel?, up.st?);
    let (w, _, _, _, _) = tree_x(t, &sk, BUDGET, x, Ghost::assume_new());
    let (evs, _) = w.out?;
    let (tabs, _) = ns_tables(&evs);
    let (got, _, _, _) = doc_model_of(
        t,
        &sk,
        &evs,
        &tabs,
        Ghost::assume_new(),
        Ghost::assume_new(),
    );
    assert_eq!(key(&got), key(&want), "document {:?}", s(t));
    Some(key(&got))
}

#[test]
fn hand_picked() {
    let cases: Vec<(&str, &str)> = vec![
        (
            "<a/>",
            "- ;  ; <{-}-:a [] [] [xml=http://www.w3.org/XML/1998/namespace]></> ; ",
        ),
        (
            "<?xml version='1.0' encoding=\"UTF-8\" standalone='yes'?><!--x--><?p d?><!DOCTYPE a><?q?><a/> <!--y-->",
            "1.0/UTF-8/Some(true) ; C(x) P(p|d) P(q|) ; <{-}-:a [] [] [xml=http://www.w3.org/XML/1998/namespace]></> ; C(y)",
        ),
        (
            "<?xml version=\"1.0\" standalone=\"no\" ?><a/>",
            "1.0/-/Some(false) ;  ; <{-}-:a [] [] [xml=http://www.w3.org/XML/1998/namespace]></> ; ",
        ),
    ];
    for (doc, want) in cases {
        let got = agree(&u(doc)).unwrap_or_else(|| panic!("not accepted: {doc}"));
        assert_eq!(got, want, "document {doc}");
    }
}

/// The W3C suite documents up to 2 KiB that the spec's checker accepts.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    for (_, x) in &files {
        if let (Ok(t), _) = pruvo_parser::decl::decode(x) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t);
            if agree(&t).is_some() {
                seen += 1;
            }
        }
    }
    assert!(seen > 0);
    eprintln!("the document's model agrees with the spec's checker on {seen} documents");
}
