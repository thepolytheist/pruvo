//! Tests for Namespaces in XML 1.0 (Third Edition): the productions (decision 0011, point 1) and
//! the four namespace constraints over the raw tree (decision 0011, point 3).

use pruvo_xml_spec::interp::docmodel::{document_model, misc_pi_targets_x};
use pruvo_xml_spec::interp::doctree::doc_tree_events;
use pruvo_xml_spec::interp::namespaces::{
    AttributeX, MEventX, NameX, ns_events, tree_pi_targets_x, tree_qnames_x,
};
use pruvo_xml_spec::interp::namespaces::{
    is_default_att_name, is_nc_name, is_ns_att_name, is_prefixed_att_name, is_prefixed_name,
    is_qname, nsc_violation_x, qname_parts_of,
};
use pruvo_xml_spec::interp::nsnames::{doc_dtd_names, dtd_ncnames_x};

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

fn name_s(n: &NameX) -> String {
    let ns = n
        .namespace
        .as_deref()
        .cloned()
        .map(text)
        .map(|u| format!("{{{u}}}"))
        .unwrap_or_default();
    let p = n
        .prefix
        .clone()
        .map(|p| format!("{}:", text(p)))
        .unwrap_or_default();
    format!("{ns}{p}{}", text(n.local.clone()))
}

fn atts_s(v: &[AttributeX]) -> String {
    v.iter()
        .map(|a| {
            format!(
                " {}={:?}{}",
                name_s(&a.name),
                text(a.value.clone()),
                if a.specified { "" } else { "(d)" }
            )
        })
        .collect()
}

/// The model element of the document `s`, as events: `<name attributes | namespace attributes
/// | in-scope prefixes>`, text in quotes, `/` for an end tag.
fn model(s: &str) -> String {
    let evs = doc_tree_events(&cps(s), 8, 8).unwrap_or_else(|| panic!("no tree for {s:?}"));
    let mut out = Vec::new();
    for e in ns_events(&evs) {
        out.push(match e {
            MEventX::Start(n, a, d, b) => {
                let scope: Vec<String> = std::rc::Rc::unwrap_or_clone(b)
                    .into_iter()
                    .map(|(p, u)| {
                        format!(
                            "{}={}",
                            p.map(text).unwrap_or_default(),
                            text(std::rc::Rc::unwrap_or_clone(u))
                        )
                    })
                    .collect();
                format!(
                    "<{}{} |{} | {}>",
                    name_s(&n),
                    atts_s(&a),
                    atts_s(&d),
                    scope.join(",")
                )
            }
            MEventX::End => "/".into(),
            MEventX::Text(t) => format!("{:?}", text(t)),
            MEventX::Comment(c) => format!("<!--{}-->", text(c)),
            MEventX::Pi(t, d) => format!("<?{} {}?>", text(t), text(d)),
        });
    }
    out.join(" ")
}

#[test]
fn namespace_processing() {
    let xml = "xml=http://www.w3.org/XML/1998/namespace";
    let xmlns = "http://www.w3.org/2000/xmlns/";
    let cases: Vec<(&str, String)> = vec![
        ("<a/>", format!("<a | | {xml}> /")),
        (
            "<p:a xmlns:p='u' p:x='1' y='2'/>",
            format!("<{{u}}p:a {{u}}p:x=\"1\" y=\"2\" | {{{xmlns}}}xmlns:p=\"u\" | {xml},p=u> /"),
        ),
        // The default namespace applies to element names, not attribute names.
        (
            "<a xmlns='u' x='1'><b xmlns=''/></a>",
            format!(
                "<{{u}}a x=\"1\" | {{{xmlns}}}xmlns=\"u\" | {xml},=u> <b | {{{xmlns}}}xmlns=\"\" | {xml}> / /"
            ),
        ),
        // A redeclared prefix is in scope once, with its last binding.
        (
            "<a xmlns:p='u'><p:b xmlns:p='v'/></a>",
            format!(
                "<a | {{{xmlns}}}xmlns:p=\"u\" | {xml},p=u> <{{v}}p:b | {{{xmlns}}}xmlns:p=\"v\" | {xml},p=v> / /"
            ),
        ),
        // A defaulted declaration declares, and is not specified.
        (
            "<!DOCTYPE p:a [<!ATTLIST p:a xmlns:p CDATA 'u'>]><p:a/>",
            format!("<{{u}}p:a | {{{xmlns}}}xmlns:p=\"u\"(d) | {xml},p=u> /"),
        ),
        // xml:lang is in the xml namespace without a declaration.
        (
            "<a xml:lang='en'/>",
            format!("<a {{http://www.w3.org/XML/1998/namespace}}xml:lang=\"en\" | | {xml}> /"),
        ),
        // Text, comments and PIs; the element from an entity is in the scope of its parent.
        (
            "<!DOCTYPE a [<!ENTITY e '<p:b/>'>]><a xmlns:p='u'>t<!--c--><?pi d?>&e;</a>",
            format!(
                "<a | {{{xmlns}}}xmlns:p=\"u\" | {xml},p=u> \"t\" <!--c--> <?pi d?> <{{u}}p:b | | {xml},p=u> / /"
            ),
        ),
    ];
    for (s, want) in &cases {
        assert_eq!(model(s), *want, "{s:?}");
    }
}

/// Whether the names in the tree of `s` are `QName`s, its PI targets in content `NCName`s, and its
/// PI targets outside the document element `NCName`s.
fn names(s: &str) -> (bool, bool, bool) {
    let evs = doc_tree_events(&cps(s), 8, 8).unwrap_or_else(|| panic!("no tree for {s:?}"));
    let d = document_model(&cps(s), 8, 8).unwrap();
    let outside = misc_pi_targets_x(&d.misc_before) && misc_pi_targets_x(&d.misc_after);
    (tree_qnames_x(&evs), tree_pi_targets_x(&evs), outside)
}

#[test]
fn tree_names() {
    let cases: &[(&str, (bool, bool, bool))] = &[
        ("<a/>", (true, true, true)),
        (
            "<p:a xmlns:p='u' p:x='1' xml:lang='en'/>",
            (true, true, true),
        ),
        // Not QNames (decision 0011, first table).
        ("<a:b:c/>", (false, true, true)),
        ("<a: />", (false, true, true)),
        ("<:a/>", (false, true, true)),
        ("<a x:y:z='1'/>", (false, true, true)),
        ("<a xmlns:='u'/>", (false, true, true)),
        // A defaulted attribute is checked too.
        (
            "<!DOCTYPE a [<!ATTLIST a b:c:d CDATA '1'>]><a/>",
            (false, true, true),
        ),
        // An element read from an entity is in the tree.
        (
            "<!DOCTYPE a [<!ENTITY e '<b:c:d/>'>]><a>&e;</a>",
            (false, true, true),
        ),
        // PI targets.
        ("<a><?a:b?></a>", (true, false, true)),
        ("<?a:b?><a/>", (true, true, false)),
        ("<a/><?a:b c?>", (true, true, false)),
        ("<a><?ab c:d?></a>", (true, true, true)),
    ];
    for (s, want) in cases {
        assert_eq!(names(s), *want, "{s:?}");
    }
}

/// Whether the names outside the tree of `s` are `QName`s (`NS-P-7-QNAME`) and `NCName`s
/// (`NS-P-4-NCNAME`): the DTD as written and as read, the `doctypedecl` name, and the references in
/// the document element.
fn dtd_names(s: &str) -> (bool, bool) {
    doc_dtd_names(&cps(s), 8, 8).unwrap_or_else(|| panic!("no tree for {s:?}"))
}

#[test]
fn dtd_and_reference_names() {
    let cases: &[(&str, (bool, bool))] = &[
        ("<a/>", (true, true)),
        ("<!DOCTYPE a><a/>", (true, true)),
        // A full DTD with prefixed element and attribute names, NCNames elsewhere.
        (
            "<!DOCTYPE p:a [<!ENTITY e 'v &#65;'><!ELEMENT p:a (p:b|c)*>\
             <!ELEMENT p:b (#PCDATA|p:c)*>\
             <!ATTLIST p:a xmlns:p CDATA #FIXED 'u' p:x NOTATION (n) #IMPLIED y CDATA '&e;'>\
             <!ENTITY % pe ' '><!NOTATION n SYSTEM 's'>\
             <!ENTITY u SYSTEM 'f' NDATA n><?pi d?><!-- c -->%pe;]>\
             <p:a xmlns:p='u' a='&e;'>&e;</p:a>",
            (true, true),
        ),
        // Element and attribute names (NS [16] to [21]).
        ("<!DOCTYPE a:b:c><a/>", (false, true)),
        ("<!DOCTYPE a [<!ELEMENT a:b:c EMPTY>]><a/>", (false, true)),
        ("<!DOCTYPE a [<!ELEMENT a (b:c:d)>]><a/>", (false, true)),
        (
            "<!DOCTYPE a [<!ELEMENT a ((b,(c|d:e:f)?))+>]><a/>",
            (false, true),
        ),
        (
            "<!DOCTYPE a [<!ELEMENT a (#PCDATA|b:c:d)*>]><a/>",
            (false, true),
        ),
        (
            "<!DOCTYPE a [<!ATTLIST a:b:c x CDATA #IMPLIED>]><a/>",
            (false, true),
        ),
        (
            "<!DOCTYPE a [<!ATTLIST a x:y:z CDATA #IMPLIED>]><a/>",
            (false, true),
        ),
        // A colon is allowed in an element or attribute name...
        ("<!DOCTYPE a [<!ELEMENT p:a EMPTY>]><a/>", (true, true)),
        // ...but not in the other names (NS §7).
        ("<!DOCTYPE a [<!ENTITY a:b 'x'>]><a/>", (true, false)),
        ("<!DOCTYPE a [<!ENTITY % a:b 'x'>]><a/>", (true, false)),
        (
            "<!DOCTYPE a [<!NOTATION a:b SYSTEM 's'>]><a/>",
            (true, false),
        ),
        (
            "<!DOCTYPE a [<!NOTATION n SYSTEM 's'><!ENTITY u SYSTEM 'f' NDATA a:b>]><a/>",
            (true, false),
        ),
        (
            "<!DOCTYPE a [<!ATTLIST a x NOTATION (n|a:b) #IMPLIED>]><a/>",
            (true, false),
        ),
        ("<!DOCTYPE a [<?a:b?>]><a/>", (true, false)),
        // References in entity values and default values are tokens, read or not.
        ("<!DOCTYPE a [<!ENTITY e '&a:b;'>]><a/>", (true, false)),
        (
            "<!DOCTYPE a [<!ENTITY a:b 'x'><!ATTLIST a x CDATA '&a:b;'>]><a/>",
            (true, false),
        ),
        // References in the document element, in content and in attribute values.
        (
            "<!DOCTYPE a [<!ENTITY a:b 'x'>]><a>&a:b;</a>",
            (true, false),
        ),
        (
            "<!DOCTYPE a [<!ENTITY a:b 'x'>]><a x='&a:b;'/>",
            (true, false),
        ),
        // A parameter-entity reference between declarations.
        ("<!DOCTYPE a [<!ENTITY % e ' '>%e;]><a/>", (true, true)),
        // Markup in an entity value that is never read is not checked.
        ("<!DOCTYPE a [<!ENTITY e '<a:b:c/>'>]><a/>", (true, true)),
        // The declarations a parameter entity adds are (`dtd_text`).
        (
            "<!DOCTYPE a [<!ENTITY % p '<!ELEMENT a:b:c EMPTY>'>%p;]><a/>",
            (false, true),
        ),
        (
            "<!DOCTYPE a [<!ENTITY % p '<!ENTITY a:b \"x\">'>%p;]><a/>",
            (true, false),
        ),
        // A PI's content is not a name.
        ("<!DOCTYPE a [<?ab c:d:e?>]><a/>", (true, true)),
    ];
    for (s, want) in cases {
        assert_eq!(dtd_names(s), *want, "{s:?}");
    }
}

/// `dtd_ncnames_x` on the document element `e` with the internal subset `x`, which reads as
/// itself (no parameter entities): only reference names can fail, since `a:b` is never declared.
fn ref_ncnames(x: &str, e: &str) -> bool {
    let x = cps(x);
    let t = cps(e);
    dtd_ncnames_x(&t, &x, &x, 0, t.len())
}

#[test]
fn reference_names_alone() {
    let cases: &[(&str, &str, bool)] = &[
        // In a default value.
        ("<!ATTLIST z x CDATA '&a:b;'>", "<a/>", false),
        ("<!ATTLIST z x CDATA '&ab;'>", "<a/>", true),
        // In the document element's content and attribute values.
        ("", "<a>&a:b;</a>", false),
        ("", "<a>&ab;</a>", true),
        ("", "<a x='&a:b;'/>", false),
        ("", "<a x='&ab;'/>", true),
        ("", "<a><b y='1 &a:b;'/></a>", false),
    ];
    for (x, e, want) in cases {
        assert_eq!(ref_ncnames(x, e), *want, "{x:?} {e:?}");
    }
}

#[test]
fn whole_name_rules() {
    use pruvo_xml_spec::interp::outcome::ns_names_x;
    let f = |s: &str| ns_names_x(&cps(s));
    assert_eq!(f("<a/>"), (true, true));
    assert_eq!(f("<p:a xmlns:p='u'/>"), (true, true));
    // NS-P-7-QNAME: an element or attribute name, in the tree or in the DTD.
    assert_eq!(f("<a:b:c/>"), (false, true));
    assert_eq!(f("<a x:y:z='v'/>"), (false, true));
    assert_eq!(
        f("<!DOCTYPE a [<!ATTLIST a x:y:z CDATA #IMPLIED>]><a/>"),
        (false, true)
    );
    // NS-P-4-NCNAME: entity names, and PI targets in the tree and around it.
    assert_eq!(f("<!DOCTYPE a [<!ENTITY a:b 'x'>]><a/>"), (true, false));
    assert_eq!(f("<a><?p:q?></a>"), (true, false));
    assert_eq!(f("<?p:q?><a/>"), (true, false));
    assert_eq!(f("<a/><?p:q?>"), (true, false));
    // A tree read through a reference: its names count too.
    assert_eq!(
        f("<!DOCTYPE a [<!ENTITY e '<b:c:d/>'>]><a>&e;</a>"),
        (false, true)
    );
    // No tree: only the DTD side applies; no split: neither.
    assert_eq!(
        f("<!DOCTYPE a [<!ENTITY a:b 'x'>]><a>&u;</a>"),
        (true, false)
    );
    assert_eq!(f("<a>"), (true, true));
}
