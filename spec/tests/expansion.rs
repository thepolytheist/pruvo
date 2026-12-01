//! Tests for entity expansion (decision 0006): the replacement text of an entity value,
//! XML 1.0 (Fifth Edition) §4.5.

use pruvo_spec::interp::expansion::replacement_text_of;

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

fn rt(v: &str) -> Option<String> {
    replacement_text_of(&cps(v))
        .map(|r| r.into_iter().map(|c| char::from_u32(c).unwrap()).collect())
}

#[test]
fn replacement_text() {
    let cases: &[(&str, Option<&str>)] = &[
        ("''", Some("")),
        ("'abc'", Some("abc")),
        ("\"a'b\"", Some("a'b")),
        ("'a\"b'", Some("a\"b")),
        // Character references are replaced (§4.4.5, Included in Literal).
        ("\"a&#60;b\"", Some("a<b")),
        ("'&#x3C;&#x3c;&#0060;'", Some("<<<")),
        ("'&#38;#60;'", Some("&#60;")),
        ("'&#x10FFFF;'", Some("\u{10FFFF}")),
        // Entity references are bypassed (§4.4.7).
        ("'x&e;y'", Some("x&e;y")),
        ("'&amp;&lt;'", Some("&amp;&lt;")),
        // No replacement text: a parameter-entity reference (WFC PEs in Internal Subset), a
        // reference to an illegal character (WFC Legal Character, ledger 0010), or not an
        // entity value at all.
        ("'%p;'", None),
        ("'&#0;'", None),
        ("'&#xD800;'", None),
        ("'&#x110000;'", None),
        ("'&#99999999999;'", None),
        ("'a&b'", None),
        ("'a&#;'", None),
        ("'a", None),
        ("abc", None),
        ("", None),
    ];
    for (v, want) in cases {
        assert_eq!(rt(v).as_deref(), *want, "replacement text of {v:?}");
    }
}
