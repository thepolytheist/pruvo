//! Tests for the raw tree (decision 0012, points 3 and 4): the parts of a start tag and an
//! element's attributes.

use pruvo_xml_spec::interp::attrs::tag_attributes_in;
use pruvo_xml_spec::interp::tags::tag_parts_of;

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

fn parts(tag: &str) -> Option<Vec<String>> {
    tag_parts_of(&cps(tag)).map(|ps| {
        ps.into_iter()
            .map(|p| p.into_iter().map(|c| char::from_u32(c).unwrap()).collect())
            .collect()
    })
}

#[test]
fn tag_parts() {
    let cases: &[(&str, Option<&[&str]>)] = &[
        ("<a>", Some(&["a"])),
        ("<a/>", Some(&["a"])),
        ("<a >", Some(&["a"])),
        ("<a:b-c.d />", Some(&["a:b-c.d"])),
        ("<a x='1'>", Some(&["a", "x", "'1'"])),
        (
            "<a x = \"1\" y='a b'/>",
            Some(&["a", "x", "\"1\"", "y", "'a b'"]),
        ),
        (
            "<a\tx='>'\ny=\"'\"\r\n>",
            Some(&["a", "x", "'>'", "y", "\"'\""]),
        ),
        // Not a start tag.
        ("", None),
        ("a", None),
        ("<>", None),
        ("<a", None),
        ("<a x>", None),
        ("<a x='1'y='2'>", None),
        ("<a x='1>", None),
        ("<a x='<'>", None),
        ("</a>", None),
        ("<a>x", None),
    ];
    for (tag, want) in cases {
        let want = want.map(|w| w.iter().map(|s| s.to_string()).collect::<Vec<_>>());
        assert_eq!(parts(tag), want, "tag_parts({tag:?})");
    }
}

fn text(v: Vec<u32>) -> String {
    v.into_iter().map(|c| char::from_u32(c).unwrap()).collect()
}

/// An attribute as the tests write it: name, value, specified.
type Att = (String, String, bool);

/// The element type and attributes of the start tag `tag`, with the internal subset `x0`, also
/// the DTD as read (no parameter entities here).
fn attributes(x0: &str, tag: &str) -> Option<(String, Vec<Att>)> {
    let x = cps(x0);
    tag_attributes_in(false, &x, &x, &cps(tag), 8).map(|(n, ats)| {
        let ats = ats
            .into_iter()
            .map(|(a, v, sp)| (text(a), text(v), sp))
            .collect();
        (text(n), ats)
    })
}

#[test]
fn tag_attributes() {
    type Case<'a> = (
        &'a str,
        &'a str,
        Option<(&'a str, &'a [(&'a str, &'a str, bool)])>,
    );
    let fixed = "<!ATTLIST a y CDATA 'd' z ID #IMPLIED w NMTOKEN ' k '>";
    let cases: &[Case] = &[
        // No declarations: the specified attributes, as CDATA.
        ("", "<a>", Some(("a", &[]))),
        ("", "<a x=' 1  2 '/>", Some(("a", &[("x", " 1  2 ", true)]))),
        // A repeated attribute is listed twice (Unique Att Spec is checked elsewhere).
        (
            "",
            "<a x='1' x='2'>",
            Some(("a", &[("x", "1", true), ("x", "2", true)])),
        ),
        // Defaults follow the specified attributes, in the order they are declared,
        // normalized for their type; #IMPLIED adds nothing.
        (
            fixed,
            "<a>",
            Some(("a", &[("y", "d", false), ("w", "k", false)])),
        ),
        (
            fixed,
            "<a y='s' z=' i '>",
            Some((
                "a",
                &[("y", "s", true), ("z", "i", true), ("w", "k", false)],
            )),
        ),
        (fixed, "<b>", Some(("b", &[]))),
        (
            "<!ATTLIST a p CDATA '2'><!ATTLIST a o CDATA #FIXED '1'>",
            "<a>",
            Some(("a", &[("p", "2", false), ("o", "1", false)])),
        ),
        // The first definition binds.
        (
            "<!ATTLIST a y CDATA '1'><!ATTLIST a y CDATA '2' z CDATA '3'>",
            "<a>",
            Some(("a", &[("y", "1", false), ("z", "3", false)])),
        ),
        (
            "<!ATTLIST a y CDATA #IMPLIED><!ATTLIST a y CDATA '2'>",
            "<a>",
            Some(("a", &[])),
        ),
        // References in a default bind over the declarations read before it (decision 0009).
        (
            "<!ENTITY e 'v'><!ATTLIST a y CDATA '[&e;]'>",
            "<a>",
            Some(("a", &[("y", "[v]", false)])),
        ),
        ("<!ATTLIST a y CDATA '&e;'><!ENTITY e 'v'>", "<a>", None),
        // References in a specified value bind over the whole DTD.
        (
            "<!ATTLIST a y ID #IMPLIED><!ENTITY e ' v '>",
            "<a y='&e;'>",
            Some(("a", &[("y", "v", true)])),
        ),
        // No attributes: not a start tag, or a value without a normalized form.
        ("", "<a x='1'y='2'>", None),
        ("", "a", None),
        ("", "<a x='&u;'>", None),
        ("<!ATTLIST a y CDATA '&#0;'>", "<a>", None),
        // ...unless the tag specifies that attribute.
        (
            "<!ATTLIST a y CDATA '&#0;'>",
            "<a y='1'>",
            Some(("a", &[("y", "1", true)])),
        ),
    ];
    for (x0, tag, want) in cases {
        let want = want.map(|(n, ats)| {
            let ats: Vec<Att> = ats
                .iter()
                .map(|(a, v, sp)| (a.to_string(), v.to_string(), *sp))
                .collect();
            (n.to_string(), ats)
        });
        assert_eq!(attributes(x0, tag), want, "tag_attributes({x0:?}, {tag:?})");
    }
}

#[test]
fn pi_parts() {
    use pruvo_xml_spec::interp::tree::pi_parts_of;
    let cases: &[(&str, Option<(&str, &str)>)] = &[
        ("<?t?>", Some(("t", ""))),
        ("<?t x?>", Some(("t", "x"))),
        // The white space after the target is not content; the rest is, as written.
        ("<?t \t\n x  y ?>", Some(("t", "x  y "))),
        ("<?a-b.c ?>", Some(("a-b.c", ""))),
        // Not a PI's parts: no white space after the target, a reserved target, `?>` inside.
        ("<?t%?>", None),
        ("<?xml x?>", None),
        ("<?XmL?>", None),
        ("<?t a?>b?>", None),
        ("<??>", None),
        ("<?", None),
    ];
    for (s, want) in cases {
        let got = pi_parts_of(&cps(s)).map(|(t, c)| (text(t), text(c)));
        let want = want.map(|(t, c)| (t.to_string(), c.to_string()));
        assert_eq!(got, want, "pi_parts({s:?})");
    }
}

/// The events of the element `s`, with the internal subset `x0`, also the DTD as read, as one
/// line: `<n a="v"(d)>`, text in quotes, `!c` for a comment, `?t c` for a PI, `/` for an end.
fn events(x0: &str, s: &str) -> Option<String> {
    events_f(x0, s, 8)
}

/// `events`, with references nested at most `f` deep.
fn events_f(x0: &str, s: &str, f: usize) -> Option<String> {
    use pruvo_xml_spec::interp::build::element_events;
    let x = cps(x0);
    element_events(false, &x, &x, &cps(s), f, 8).map(render)
}

/// Events as text: a start tag with its attributes (`(d)` marks a default), `/` for an end, text
/// in quotes, `!"..."` for a comment and `?"target""content"` for a PI.
fn render(ev: Vec<pruvo_xml_spec::interp::build::EventX>) -> String {
    use pruvo_xml_spec::interp::build::EventX;
    ev.into_iter()
        .map(|e| match e {
            EventX::Start(n, ats) => {
                let ats: String = ats
                    .into_iter()
                    .map(|(a, v, sp)| {
                        format!(
                            " {}=\"{}\"{}",
                            text(a),
                            text(v),
                            if sp { "" } else { "(d)" }
                        )
                    })
                    .collect();
                format!("<{}{}>", text(n), ats)
            }
            EventX::End => "/".to_string(),
            EventX::Text(t) => format!("{:?}", text(t)),
            EventX::Comment(c) => format!("!{:?}", text(c)),
            EventX::Pi(t, c) => format!("?{:?}{:?}", text(t), text(c)),
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// The tree of the document `s`, as events, with references nested at most `f` deep.
fn doc_events(s: &str, f: usize) -> Option<String> {
    pruvo_xml_spec::interp::doctree::doc_tree_events(&cps(s), f, 8).map(render)
}

#[test]
fn doc_tree_events_cases() {
    let ents = "<!DOCTYPE a [<!ENTITY t 'tt'><!ENTITY n '&t;&t;'>]>";
    let cases: &[(&str, Option<&str>)] = &[
        ("<a/>", Some("<a> /")),
        // The prolog's and epilog's comments and PIs are not in the document element.
        ("<!-- c --><?p q?><a>x</a><!-- d -->", Some(r#"<a> "x" /"#)),
        // Line ends are normalized first; a character reference still gives a CR.
        (
            "<?xml version='1.0'?>\r\n<a>x\r\ny\rz</a>",
            Some(r#"<a> "x\ny\nz" /"#),
        ),
        ("<a>x&#13;y</a>", Some(r#"<a> "x\ry" /"#)),
        // References bind in the DTD as read; defaults come from the internal subset.
        (
            "<!DOCTYPE a [<!ENTITY e 'v<b/>'>]><a>&e;</a>",
            Some(r#"<a> "v" <b> / /"#),
        ),
        (
            "<!DOCTYPE a [<!ATTLIST a d CDATA 'v'>]><a/>",
            Some(r#"<a d="v"(d)> /"#),
        ),
        // A comment before the document type declaration with the same text as the subset.
        ("<!-- [ ] --><!DOCTYPE a [ ]><a/>", Some("<a> /")),
        (&format!("{ents}<a>&n;</a>"), Some(r#"<a> "tttt" /"#)),
        // No tree: not a document, an undeclared entity.
        ("<a/><b/>", None),
        ("<a>&u;</a>", None),
    ];
    for (s, want) in cases {
        assert_eq!(doc_events(s, 8).as_deref(), *want, "doc_tree_events({s:?})");
    }
    // References nested deeper than the fuel bound are not read.
    assert_eq!(doc_events(&format!("{ents}<a>&n;</a>"), 1), None);
    assert_eq!(
        doc_events(&format!("{ents}<a>&n;</a>"), 2).as_deref(),
        Some(r#"<a> "tttt" /"#)
    );
}

#[test]
fn element_events_cases() {
    let ents = "<!ENTITY e 'x<b>y</b>z'><!ENTITY t 'tt'><!ENTITY n '&t;&t;'>";
    let cases: &[(&str, &str, Option<&str>)] = &[
        ("", "<a/>", Some("<a> /")),
        ("", "<a></a>", Some("<a> /")),
        ("", "<a>hi</a>", Some("<a> \"hi\" /")),
        (
            "",
            "<a x='1'><b/>t<c>u</c></a>",
            Some("<a x=\"1\"> <b> / \"t\" <c> \"u\" / /"),
        ),
        // Text merges across character references, CDATA sections and references.
        (
            "",
            "<a>x&#65;y<![CDATA[<z>]]>w</a>",
            Some("<a> \"xAy<z>w\" /"),
        ),
        ("", "<a>&lt;&amp;</a>", Some("<a> \"<&\" /")),
        // An empty CDATA section adds no text node.
        ("", "<a><![CDATA[]]><b/></a>", Some("<a> <b> / /")),
        // Comments and PIs are nodes.
        (
            "",
            "<a><!-- c --><?p  q r?></a>",
            Some(r#"<a> !" c " ?"p""q r" /"#),
        ),
        // References read their replacement texts, elements and all.
        (
            ents,
            "<a>[&e;]</a>",
            Some("<a> \"[x\" <b> \"y\" / \"z]\" /"),
        ),
        (ents, "<a>&n;</a>", Some("<a> \"tttt\" /")),
        // Defaults.
        ("<!ATTLIST a d CDATA 'v'>", "<a/>", Some("<a d=\"v\"(d)> /")),
        // No tree: an undeclared or unparsed reference, an illegal character reference, not an
        // element.
        ("", "<a>&u;</a>", None),
        ("", "<a>&#0;</a>", None),
        ("", "<a>", None),
        ("", "<a></a>x", None),
        ("<!ENTITY u SYSTEM 'u.xml'>", "<a>&u;</a>", None),
    ];
    for (x0, s, want) in cases {
        assert_eq!(
            events(x0, s).as_deref(),
            *want,
            "element_events({x0:?}, {s:?})"
        );
    }
    // References nested deeper than the fuel bound are not read.
    assert_eq!(events_f(ents, "<a>&t;</a>", 0), None);
    assert_eq!(events_f(ents, "<a>&n;</a>", 1), None);
    assert_eq!(
        events_f(ents, "<a>&n;</a>", 2).as_deref(),
        Some("<a> \"tttt\" /")
    );
    // Element Type Match is a separate constraint: the tree grammar reads a mismatched end tag.
    assert_eq!(events("", "<a></b>").as_deref(), Some("<a> /"));
}

/// A chain of `n` entities, each referring to the next, the last holding `<b/>`.
fn chain(n: usize) -> String {
    let mut decls = String::new();
    for k in 0..n {
        if k + 1 < n {
            decls.push_str(&format!("<!ENTITY e{k} '&e{};'>", k + 1));
        } else {
            decls.push_str(&format!("<!ENTITY e{k} '<b/>'>"));
        }
    }
    format!("<!DOCTYPE a [{decls}]><a>&e0;</a>")
}

#[test]
fn doc_tree_full_cases() {
    let full = |s: &str| pruvo_xml_spec::interp::treefuel::doc_tree_full(&cps(s)).map(render);
    // References nested 20 deep: fuel 8 finds no tree, the computed fuel does.
    let deep = chain(20);
    assert_eq!(doc_events(&deep, 8), None);
    assert_eq!(full(&deep).as_deref(), Some("<a> <b> / /"));
    // The same as the fixed fuel where that suffices.
    for s in [
        "<a/>",
        "<!DOCTYPE a [<!ENTITY e 'x'>]><a>&e;&lt;</a>",
        "<!DOCTYPE a [<!ATTLIST a x CDATA 'v'>]><a/>",
    ] {
        assert_eq!(full(s), doc_events(s, 8), "{s:?}");
    }
    // No tree: an undeclared entity, an illegal character reference (ledger 0030), not a document.
    for s in ["<a>&e;</a>", "<a>&#x100000000;</a>", "<a x='&#0;'/>", "<a>"] {
        assert_eq!(full(s), None, "{s:?}");
    }
}

/// The smallest `max_size` at which the tree of `s` stays within the size limit
/// (`interp::treelimits::tree_limits_of`), the other limits generous.
fn min_size(s: &str) -> u64 {
    use pruvo_xml_spec::expansion::Budget;
    use pruvo_xml_spec::interp::treelimits::tree_limits_of;
    let d = cps(s);
    (0..10_000u64)
        .find(|&n| {
            let b = Budget {
                max_depth: 64,
                max_count: 100_000,
                max_size: n,
            };
            match tree_limits_of(&d, b) {
                Some(r) => !r.2,
                None => panic!("no tree for {s}"),
            }
        })
        .expect("within 10,000")
}

#[test]
fn tree_limits_cases() {
    use pruvo_xml_spec::expansion::Budget;
    use pruvo_xml_spec::interp::treelimits::tree_limits_of;
    let big = Budget {
        max_depth: 64,
        max_count: 100_000,
        max_size: 1_000_000,
    };
    // No tree, no verdict.
    assert_eq!(tree_limits_of(&cps("<a>"), big), None);
    assert_eq!(
        tree_limits_of(&cps("<a/>"), big),
        Some((false, false, false))
    );
    let dtd = "<!DOCTYPE a [<!ENTITY e 'xxxxxxxxxx'><!ATTLIST a x CDATA '&e;'>]>";
    // A default applied costs; one the tag specifies does not.
    let applied = min_size(&format!("{dtd}<a/>"));
    let specified = min_size(&format!("{dtd}<a x='y'/>"));
    assert!(applied > specified, "{applied} vs {specified}");
    // Each element that receives the default costs it again.
    let two = min_size(&format!("{dtd}<a><a x='y'/><a/></a>"));
    let one = min_size(&format!("{dtd}<a><a x='y'/><a x='y'/></a>"));
    assert!(two > one, "{two} vs {one}");
    // Elements read through a reference in content count too.
    let dtd2 = |r: &str| {
        format!(
            "<!DOCTYPE a [<!ENTITY e 'xxxxxxxxxx'><!ATTLIST a x CDATA '&e;'><!ENTITY t '{r}'>]>"
        )
    };
    let through_a = min_size(&format!("{}<a x='y'>&t;</a>", dtd2("<a/>")));
    let through_b = min_size(&format!("{}<a x='y'>&t;</a>", dtd2("<b/>")));
    assert!(through_a > through_b, "{through_a} vs {through_b}");
}

#[test]
fn tree_guard_cases() {
    use pruvo_xml_spec::expansion::Budget;
    use pruvo_xml_spec::interp::treelimits::{tree_guard, tree_limits_of};
    let dtd = "<!DOCTYPE a [<!ENTITY e 'xxxxxxxxxx'><!ATTLIST a x CDATA '&e;'><!ENTITY t '<a/>'>]>";
    let docs = [
        "<a/>".to_string(),
        format!("{dtd}<a/>"),
        format!("{dtd}<a x='y'/>"),
        format!("{dtd}<a><a x='y'/><a/></a>"),
        format!("{dtd}<a x='y'>&t;&t;</a>"),
    ];
    // Where the document has a tree, the guard agrees with the check over the tree.
    for d in &docs {
        let s = cps(d);
        for n in [0u64, 20, 80, 1_000_000] {
            let b = Budget {
                max_depth: 64,
                max_count: 100_000,
                max_size: n,
            };
            assert_eq!(tree_guard(&s, b), tree_limits_of(&s, b), "{d} at {n}");
        }
    }
    // A long literal default applied to many elements: the guard decides from names alone.
    let long = "y".repeat(1000);
    let many = "<a/>".repeat(20);
    let s = cps(&format!(
        "<!DOCTYPE r [<!ATTLIST a x CDATA '{long}'>]><r>{many}</r>"
    ));
    let b = Budget {
        max_depth: 64,
        max_count: 100_000,
        max_size: 10_000,
    };
    assert_eq!(tree_guard(&s, b).map(|r| r.2), Some(true));
    let b = Budget {
        max_depth: 64,
        max_count: 100_000,
        max_size: 1_000_000,
    };
    assert_eq!(tree_guard(&s, b).map(|r| r.2), Some(false));
    // No tree, but start tags: the guard still decides the limits; the check over the tree cannot.
    let s = cps(&format!(
        "<!DOCTYPE r [<!ATTLIST a x CDATA '{long}'>]><r>&u;{many}</r>"
    ));
    let b = Budget {
        max_depth: 64,
        max_count: 100_000,
        max_size: 10_000,
    };
    assert_eq!(tree_limits_of(&s, b), None);
    assert_eq!(tree_guard(&s, b).map(|r| r.2), Some(true));
    // No split: nothing to decide.
    assert_eq!(tree_guard(&cps("<a>"), b), None);
}

#[test]
fn unread_a_cases() {
    use pruvo_xml_spec::interp::unread::unread_a_of;
    let f = |s: &str| unread_a_of(&cps(s));
    // References with no replacement text, read by the document element.
    assert_eq!(f("<a>&u;</a>"), Some(true));
    assert_eq!(f("<a x='&u;'/>"), Some(true));
    assert_eq!(
        f("<!DOCTYPE a [<!ENTITY e SYSTEM 'f'>]><a>&e;</a>"),
        Some(true)
    );
    assert_eq!(f("<!DOCTYPE a [<!ENTITY e '&u;'>]><a>&e;</a>"), Some(true));
    // Predefined, internal, or none.
    assert_eq!(f("<a>&amp;&lt;</a>"), Some(false));
    assert_eq!(f("<!DOCTYPE a [<!ENTITY e 'x'>]><a>&e;</a>"), Some(false));
    assert_eq!(f("<a/>"), Some(false));
    // An unread entity that the document element does not reach.
    assert_eq!(f("<!DOCTYPE a [<!ENTITY e '&u;'>]><a/>"), Some(false));
    assert_eq!(f("<a>"), None);
}

#[test]
fn out_of_scope_unread_cases() {
    use pruvo_xml_spec::interp::unread::out_of_scope_unread_x;
    let f = |s: &str| out_of_scope_unread_x(&cps(s));
    // Part (A): the document element reads it.
    assert!(f("<a>&u;</a>"));
    assert!(!f("<a>&amp;</a>"));
    // Part (B): a default value an element receives reads it.
    assert!(f("<!DOCTYPE a [<!ATTLIST a x CDATA '&u;'>]><a/>"));
    assert!(f("<!DOCTYPE a [<!ATTLIST b x CDATA '&u;'>]><a><b/></a>"));
    assert!(!f("<!DOCTYPE a [<!ATTLIST b x CDATA '&u;'>]><a><c/></a>"));
    // An attribute the tag specifies receives no default.
    assert!(!f("<!DOCTYPE a [<!ATTLIST a x CDATA '&u;'>]><a x='v'/>"));
    assert!(f("<!DOCTYPE a [<!ATTLIST a x CDATA '&u;'>]><a y='v'/>"));
    // Bound over the declarations read before the AttlistDecl.
    assert!(!f(
        "<!DOCTYPE a [<!ENTITY e 'v'><!ATTLIST a x CDATA '&e;'>]><a/>"
    ));
    assert!(f(
        "<!DOCTYPE a [<!ATTLIST a x CDATA '&e;'><!ENTITY e 'v'>]><a/>"
    ));
    // The DTD as read: declarations included by parameter-entity references count where read.
    assert!(!f(
        "<!DOCTYPE a [<!ENTITY % p \"<!ENTITY e 'v'>\">%p;<!ATTLIST a x CDATA '&e;'>]><a/>"
    ));
    assert!(f(
        "<!DOCTYPE a [<!ENTITY % p \"<!ENTITY e 'v'>\"><!ATTLIST a x CDATA '&e;'>%p;]><a/>"
    ));
    // Through a replacement text.
    assert!(f(
        "<!DOCTYPE a [<!ENTITY e '&u;'><!ATTLIST a x CDATA '&e;'>]><a/>"
    ));
    // An element read through a reference receives defaults too.
    assert!(f(
        "<!DOCTYPE a [<!ENTITY e '<b/>'><!ATTLIST b x CDATA '&u;'>]><a>&e;</a>"
    ));
    // The first declaration of an attribute binds.
    assert!(!f(
        "<!DOCTYPE a [<!ATTLIST a x CDATA 'v'><!ATTLIST a x CDATA '&u;'>]><a/>"
    ));
    // No document element: no reference is read.
    assert!(!f("<a>"));
}
