//! Tests for the raw tree (decision 0012, points 3 and 4): the parts of a start tag and an
//! element's attributes.

use pruvo_spec::interp::attrs::tag_attributes_in;
use pruvo_spec::interp::tags::tag_parts_of;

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
    use pruvo_spec::interp::tree::pi_parts_of;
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
