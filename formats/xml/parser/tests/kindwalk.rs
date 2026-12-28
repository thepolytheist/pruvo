//! WFC Parsed Entity, No External Entity References and No `<` in Attribute Values over the
//! skeleton and Bind's reading of the internal subset (`kindwalk::kind_results`) agree with the
//! spec's checkers (`interp::entities::is_parsed_entity`, `is_no_external_entity_references`,
//! `is_no_lt_in_attribute_values`): on hand-picked documents, and on the W3C suite once it has been
//! fetched (`scripts/fetch-xmlts.sh`). Only documents whose internal subset meets WFC PEs in
//! Internal Subset are compared, as `kind_results` requires.

mod common;

use pruvo_parser::document::rec_document;
use pruvo_parser::kindwalk::kind_results;
use pruvo_spec::interp::entities::{
    is_no_external_entity_references, is_no_lt_in_attribute_values, is_parsed_entity,
};

/// The three results: Parsed Entity, No External Entity References, No `<` in Attribute Values.
type Kinds = (bool, bool, bool);

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

/// The three results on the document `t`, checked against the spec's checkers; `None` when the
/// recognizer rejects it or its internal subset breaks WFC PEs in Internal Subset.
fn agree(t: &[u32]) -> Option<Kinds> {
    let (s, _) = rec_document(t);
    let s = s?;
    if let Some(d) = &s.doctype
        && let Some(sub) = &d.subset
        && !sub.pes_ok
    {
        return None;
    }
    let (a, b, c, _, _) = kind_results(t, &s);
    assert_eq!(a, is_parsed_entity(t), "Parsed Entity, document {t:02X?}");
    assert_eq!(
        b,
        is_no_external_entity_references(t),
        "No External Entity References, document {t:02X?}"
    );
    assert_eq!(
        c,
        is_no_lt_in_attribute_values(t),
        "No < in Attribute Values, document {t:02X?}"
    );
    Some((a, b, c))
}

#[test]
fn hand_picked() {
    let cases: [(&str, Option<Kinds>); 15] = [
        ("<a/>", Some((true, true, true))),
        (
            "<!DOCTYPE a [<!ENTITY e 'x'>]><a b='&e;'>&e;</a>",
            Some((true, true, true)),
        ),
        (
            "<!DOCTYPE a [<!NOTATION n SYSTEM 'u'><!ENTITY e SYSTEM 'u' NDATA n>]><a>&e;</a>",
            Some((false, true, true)),
        ),
        (
            "<!DOCTYPE a [<!NOTATION n SYSTEM 'u'><!ENTITY e SYSTEM 'u' NDATA n>]><a b='&e;'/>",
            Some((false, false, true)),
        ),
        (
            "<!DOCTYPE a [<!ENTITY e SYSTEM 'u'>]><a>&e;</a>",
            Some((true, true, true)),
        ),
        (
            "<!DOCTYPE a [<!ENTITY e SYSTEM 'u'>]><a b='&e;'/>",
            Some((true, false, true)),
        ),
        (
            "<!DOCTYPE a [<!ENTITY e '&#60;'>]><a b='&e;'/>",
            Some((true, true, false)),
        ),
        (
            "<!DOCTYPE a [<!ENTITY e '&#60;'>]><a>&e;</a>",
            Some((true, true, true)),
        ),
        (
            "<!DOCTYPE a [<!ENTITY e '<b/>'>]><a><c d='&e;'/></a>",
            Some((true, true, false)),
        ),
        (
            "<!DOCTYPE a [<!ENTITY e 'x'><!ENTITY e '<'>]><a b='&e;'/>",
            Some((true, true, true)),
        ),
        (
            "<!DOCTYPE a [<!ENTITY % p '<!ENTITY e SYSTEM \"u\">'>%p;]><a b='&e;'/>",
            Some((true, false, true)),
        ),
        (
            "<?xml version='1.0' standalone='yes'?><!DOCTYPE a [<!ENTITY % p SYSTEM 'u'>%p;<!ENTITY e '<'>]><a b='&e;'/>",
            Some((true, true, false)),
        ),
        (
            "<?xml version='1.0'?><!DOCTYPE a [<!ENTITY % p SYSTEM 'u'>%p;<!ENTITY e '<'>]><a b='&e;'/>",
            Some((true, true, true)),
        ),
        (
            "<!DOCTYPE a [<!ENTITY e '&#x3c;'>]><a><b c='x&e;y'/></a>",
            Some((true, true, false)),
        ),
        (
            "<!DOCTYPE a [<!ENTITY % p SYSTEM 'u'>%p;<!ENTITY e '<'>]><a b='&e;'/>",
            Some((true, true, true)),
        ),
    ];
    for (doc, want) in cases {
        let got = agree(&u(doc));
        assert_eq!(got, want, "document {doc}");
    }
}

/// Every W3C suite `.xml` document up to 2 KiB that `decl::decode` accepts, after line-end
/// normalization, once the suite has been fetched.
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
    assert!(seen > 0, "no suite document");
    eprintln!(
        "Parsed Entity, No External Entity References and No < agreed on {seen} suite documents"
    );
}
