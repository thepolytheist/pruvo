//! Tests for the productions of Namespaces in XML 1.0 (Third Edition) (decision 0011, point 1).

use pruvo_spec::interp::namespaces::{
    is_default_att_name, is_nc_name, is_ns_att_name, is_prefixed_att_name, is_prefixed_name,
    is_qname, qname_parts_of,
};

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

fn text(v: Vec<u32>) -> String {
    v.into_iter().map(|c| char::from_u32(c).unwrap()).collect()
}

/// A qualified name's prefix, if any, and local part.
type Parts = (Option<String>, String);

/// The parts of `q`.
fn parts(q: &str) -> Option<Parts> {
    qname_parts_of(&cps(q)).map(|(p, l)| (p.map(text), text(l)))
}

#[test]
fn nc_names() {
    for s in ["a", "_x", "a-b.c", "xml", "xmlns", "é", "a\u{300}"] {
        assert!(is_nc_name(&cps(s)), "{s:?}");
    }
    for s in ["", ":", "a:b", ":a", "a:", "1a", "-a", "a b"] {
        assert!(!is_nc_name(&cps(s)), "{s:?}");
    }
}

/// A case: the name and its expected parts.
type Case = (&'static str, Option<(Option<&'static str>, &'static str)>);

#[test]
fn qnames() {
    let cases: [Case; 11] = [
        ("a", Some((None, "a"))),
        ("p:a", Some((Some("p"), "a"))),
        ("xmlns:p", Some((Some("xmlns"), "p"))),
        ("xml:lang", Some((Some("xml"), "lang"))),
        ("a:b:c", None),
        (":a", None),
        ("a:", None),
        (":", None),
        ("", None),
        ("1:a", None),
        ("a:1", None),
    ];
    for (q, want) in cases {
        let want = want.map(|(p, l)| (p.map(String::from), String::from(l)));
        assert_eq!(parts(q), want, "{q:?}");
        assert_eq!(is_qname(&cps(q)), want.is_some(), "{q:?}");
        let prefixed = matches!(want, Some((Some(_), _)));
        assert_eq!(is_prefixed_name(&cps(q)), prefixed, "{q:?}");
    }
}

#[test]
fn ns_att_names() {
    assert!(is_default_att_name(&cps("xmlns")));
    assert!(!is_default_att_name(&cps("xmlns:p")));
    assert!(is_prefixed_att_name(&cps("xmlns:p")));
    assert!(is_prefixed_att_name(&cps("xmlns:xml")));
    for s in ["xmlns", "xmlns:p", "xmlns:xmlns"] {
        assert!(is_ns_att_name(&cps(s)), "{s:?}");
    }
    for s in [
        "xmlns:",
        "xmlns:a:b",
        "xmlnsx",
        "Xmlns",
        "xml",
        "p:xmlns",
        "xmlns:1",
    ] {
        assert!(!is_ns_att_name(&cps(s)), "{s:?}");
    }
}
