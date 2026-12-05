//! Tests for `interp::split::document_split`: where a document's internal subset and document
//! element are.

use pruvo_spec::interp::split::document_split;

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

/// The internal subset and the document element of `s`, as text.
fn split(s: &str) -> Option<(String, String)> {
    let v = cps(s);
    document_split(&v).map(|(a, b, i, j)| {
        let t = |lo: usize, hi: usize| {
            v[lo..hi]
                .iter()
                .map(|&c| char::from_u32(c).unwrap())
                .collect()
        };
        (t(a, b), t(i, j))
    })
}

#[test]
fn document_split_cases() {
    let cases: &[(&str, Option<(&str, &str)>)] = &[
        ("<a/>", Some(("", "<a/>"))),
        ("<a></a> <!-- c --> ", Some(("", "<a></a>"))),
        ("<?xml version='1.0'?><a/>", Some(("", "<a/>"))),
        // A PI whose target starts with `xml` is not the XML declaration.
        ("<?xml-stylesheet href='s'?><a/>", Some(("", "<a/>"))),
        (
            "<!-- c --><?p q?>\n<!DOCTYPE a SYSTEM 'u'>\n<a/>",
            Some(("", "<a/>")),
        ),
        ("<!DOCTYPE a []><a/>", Some(("", "<a/>"))),
        (
            "<!DOCTYPE a [<!ENTITY e 'x'>]><a>&e;</a>",
            Some(("<!ENTITY e 'x'>", "<a>&e;</a>")),
        ),
        // A `]` in a literal or a comment does not end the internal subset.
        (
            "<!DOCTYPE a [<!ENTITY e ']'><!-- ] -->]><a/>",
            Some(("<!ENTITY e ']'><!-- ] -->", "<a/>")),
        ),
        (
            "<!DOCTYPE a [ %p; <!ENTITY e 'x'> ]><a/>",
            Some((" %p; <!ENTITY e 'x'> ", "<a/>")),
        ),
        // Not documents.
        ("<a/><b/>", None),
        ("", None),
        ("<!DOCTYPE a [<!ENTITY e 'x'>]>", None),
        ("<!DOCTYPE a [<!ENTITY e 'x'>]<a/>", None),
    ];
    for (s, want) in cases {
        let got = split(s);
        assert_eq!(
            got.as_ref().map(|(x, e)| (x.as_str(), e.as_str())),
            *want,
            "document_split({s:?})"
        );
    }
}
