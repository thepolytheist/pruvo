//! Tests for Namespaces in XML 1.0 (Third Edition): the productions (decision 0011, point 1) and
//! the four namespace constraints over the raw tree (decision 0011, point 3).

use pruvo_spec::interp::doctree::doc_tree_events;
use pruvo_spec::interp::namespaces::{
    is_default_att_name, is_nc_name, is_ns_att_name, is_prefixed_att_name, is_prefixed_name,
    is_qname, nsc_violation_x, qname_parts_of,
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
    for s in ["", ":", "a:b", ":a", "a:", "1a", "-a", "a b", "a\u{1}"] {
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

/// The first namespace constraint the tree of `s` violates, by rule ID.
fn nsc(s: &str) -> Option<&'static str> {
    let evs = doc_tree_events(&cps(s), 8, 8).unwrap_or_else(|| panic!("no tree for {s:?}"));
    nsc_violation_x(&evs).map(|r| r.id())
}

#[test]
fn namespace_constraints() {
    const RES: Option<&str> = Some("NSC-RESERVED-PREFIXES-AND-NAMESPACE-NAMES");
    const DECL: Option<&str> = Some("NSC-PREFIX-DECLARED");
    const UNDECL: Option<&str> = Some("NSC-NO-PREFIX-UNDECLARING");
    const UNIQ: Option<&str> = Some("NSC-ATTRIBUTES-UNIQUE");
    let xml = "http://www.w3.org/XML/1998/namespace";
    let xmlns = "http://www.w3.org/2000/xmlns/";
    let cases: Vec<(String, Option<&str>)> = vec![
        // Accepted (decision 0011, first table).
        ("<a/>".into(), None),
        ("<p:a xmlns:p='u'/>".into(), None),
        ("<a xmlns=''/>".into(), None),
        (format!("<a xmlns:xml='{xml}'/>"), None),
        ("<a xml:lang='en'/>".into(), None),
        ("<a xmlns:Xml='u' xmlns:xmlfoo='v'/>".into(), None),
        ("<a xmlns:p='u' p:xmlns='1'/>".into(), None),
        ("<a xmlns='u' xmlns:p='u' x='1' p:x='2'/>".into(), None),
        ("<a xmlns:p='u'><b><p:c/></b></a>".into(), None),
        (
            "<!DOCTYPE p:a [<!ATTLIST p:a xmlns:p CDATA 'u'>]><p:a/>".into(),
            None,
        ),
        (
            "<!DOCTYPE a [<!ATTLIST a xmlns:p CDATA 'u'>]><a p:x='1'/>".into(),
            None,
        ),
        (
            "<!DOCTYPE a [<!ENTITY e '<p:b/>'>]><a xmlns:p='u'>&e;</a>".into(),
            None,
        ),
        (
            "<a xmlns:p='u&#9;' xmlns:q='u ' p:x='1' q:x='2'/>".into(),
            None,
        ),
        // Reserved Prefixes and Namespace Names.
        ("<a xmlns:xml='u'/>".into(), RES),
        (format!("<a xmlns:p='{xml}'/>"), RES),
        (format!("<a xmlns='{xml}'/>"), RES),
        ("<a xmlns:xmlns='u'/>".into(), RES),
        (format!("<a xmlns:p='{xmlns}'/>"), RES),
        (format!("<a xmlns='{xmlns}'/>"), RES),
        ("<xmlns:a/>".into(), RES),
        (
            "<!DOCTYPE a [<!ATTLIST a xmlns:xml CDATA 'u'>]><a/>".into(),
            RES,
        ),
        // Prefix Declared.
        ("<a:b/>".into(), DECL),
        ("<a p:x='1'/>".into(), DECL),
        ("<a><b xmlns:p='u'/><p:c/></a>".into(), DECL),
        // No Prefix Undeclaring.
        ("<a xmlns:p=''/>".into(), UNDECL),
        (
            "<!DOCTYPE a [<!ENTITY e ''>]><a xmlns:p='&e;'/>".into(),
            UNDECL,
        ),
        ("<a xmlns:p='u'><p:b xmlns:p=''/></a>".into(), UNDECL),
        (
            "<!DOCTYPE a [<!ATTLIST a xmlns:p CDATA ''>]><a/>".into(),
            UNDECL,
        ),
        // Attributes Unique.
        ("<a xmlns:p='u' xmlns:q='u' p:x='1' q:x='2'/>".into(), UNIQ),
        (
            "<a xmlns:p='&#117;' xmlns:q='u' p:x='1' q:x='2'/>".into(),
            UNIQ,
        ),
        (
            "<!DOCTYPE a [<!ATTLIST a xmlns:p NMTOKEN ' u'>]><a xmlns:q='u' p:x='1' q:x='2'/>"
                .into(),
            UNIQ,
        ),
        (
            "<!DOCTYPE a [<!ATTLIST a q:x CDATA '2'>]><a xmlns:p='u' xmlns:q='u' p:x='1'/>".into(),
            UNIQ,
        ),
        // `xmlns:1` is not a [2] `PrefixedAttName`, so it declares nothing (#80 review).
        ("<a xmlns:1=''/>".into(), None),
        // The first constraint in order is the one reported.
        ("<a xmlns:xml='u' p:x='1'/>".into(), RES),
        ("<a p:x='1' xmlns:q=''/>".into(), DECL),
    ];
    for (s, want) in &cases {
        assert_eq!(nsc(s), *want, "{s:?}");
    }
}
