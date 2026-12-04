//! Tests for the raw tree (decision 0012, point 4): the parts of a start tag.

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
