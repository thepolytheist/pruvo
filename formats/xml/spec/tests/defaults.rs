//! Tests for attribute defaults (decision 0012, point 3): the default value of an attribute in
//! the DTD as read, XML 1.0 (Fifth Edition) §3.3.2.

use pruvo_xml_spec::interp::defaults::att_default_in;

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

/// The default value of attribute `a` of element type `n`, with the internal subset `x`, and
/// the index of its declaration.
fn default(x: &str, n: &str, a: &str) -> Option<(usize, String)> {
    att_default_in(false, &cps(x), &cps(n), &cps(a)).map(|(k, v)| {
        (
            k,
            v.into_iter().map(|c| char::from_u32(c).unwrap()).collect(),
        )
    })
}

/// A case: the internal subset, the element type, the attribute, and the expected default with
/// the index of its declaration.
type Case = (
    &'static str,
    &'static str,
    &'static str,
    Option<(usize, &'static str)>,
);

#[test]
fn defaults() {
    let cases: &[Case] = &[
        // No declaration, or one without a default value.
        ("", "a", "x", None),
        ("<!ATTLIST a x CDATA #IMPLIED>", "a", "x", None),
        ("<!ATTLIST a x ID #REQUIRED>", "a", "x", None),
        ("<!ATTLIST b x CDATA 'd'>", "a", "x", None),
        // Plain and #FIXED default values, as written.
        ("<!ATTLIST a x CDATA 'd'>", "a", "x", Some((0, "'d'"))),
        (
            "<!ATTLIST a x CDATA \"a&#32;b\">",
            "a",
            "x",
            Some((0, "\"a&#32;b\"")),
        ),
        (
            "<!ATTLIST a y CDATA 'e' x NMTOKEN #FIXED  ' t '>",
            "a",
            "x",
            Some((0, "' t '")),
        ),
        ("<!ATTLIST a x (p|q) 'p'>", "a", "x", Some((0, "'p'"))),
        // The first definition binds: a later default does not apply (§3.3).
        ("<!ATTLIST a x CDATA #IMPLIED x CDATA 'd'>", "a", "x", None),
        (
            "<!ATTLIST a x CDATA #IMPLIED><!ATTLIST a x CDATA 'd'>",
            "a",
            "x",
            None,
        ),
        (
            "<!ATTLIST a x CDATA '1'><!ATTLIST a x CDATA '2'>",
            "a",
            "x",
            Some((0, "'1'")),
        ),
        (
            "<!ATTLIST a y CDATA '1'><!ATTLIST a x CDATA '2'>",
            "a",
            "x",
            Some((1, "'2'")),
        ),
        // A declaration in a parameter entity counts; one after an unread parameter-entity
        // reference is not processed (§5.1).
        (
            "<!ENTITY % p '<!ATTLIST a x CDATA \"d\">'>%p;",
            "a",
            "x",
            Some((0, "\"d\"")),
        ),
        ("%u;<!ATTLIST a x CDATA 'd'>", "a", "x", None),
    ];
    for (x, n, a, want) in cases {
        let want = want.map(|(k, v)| (k, v.to_string()));
        assert_eq!(default(x, n, a), want, "att_default_of({x:?}, {n}, {a})");
    }
}

/// The capped summary of the defaults' charges for one start tag, as `(depth, count, size)`.
fn tag_charge(
    x: &str,
    tag: &str,
    b: pruvo_xml_spec::expansion::Budget,
) -> Option<(u128, u128, u128)> {
    let x0 = cps(x);
    let (o, roots) = pruvo_xml_spec::interp::attrs::dtd_roots_full(false, &x0);
    pruvo_xml_spec::interp::treemeasure::tag_summary(false, &x0, &o, &roots, &cps(tag), b)
}

#[test]
fn defaults_charges() {
    use pruvo_xml_spec::expansion::{Budget, DEFAULT_BUDGET};
    let b = DEFAULT_BUDGET;
    // A literal default costs its length between the quotes, one for its application (ledger
    // 0061) and its name's length (ledger 0062), once per element that receives it.
    assert_eq!(
        tag_charge("<!ATTLIST a x CDATA 'abc'>", "<a>", b),
        Some((0, 0, 5))
    );
    // An empty default still costs its application and its name.
    assert_eq!(
        tag_charge("<!ATTLIST a x CDATA ''>", "<a>", b),
        Some((0, 0, 2))
    );
    assert_eq!(
        tag_charge("<!ATTLIST a abcdefghij CDATA ''>", "<a>", b),
        Some((0, 0, 11))
    );
    // A specified attribute receives no default, so costs nothing.
    assert_eq!(
        tag_charge("<!ATTLIST a x CDATA 'abc'>", "<a x='1'>", b),
        Some((0, 0, 0))
    );
    assert_eq!(
        tag_charge("<!ATTLIST a x CDATA 'abc'>", "<b/>", b),
        Some((0, 0, 0))
    );
    // Two defaults add up.
    assert_eq!(
        tag_charge("<!ATTLIST a x CDATA 'ab' y CDATA 'c'>", "<a>", b),
        Some((0, 0, 7))
    );
    assert_eq!(
        tag_charge("<!ATTLIST a x CDATA 'ab' y CDATA 'c'>", "<a y='z'>", b),
        Some((0, 0, 4))
    );
    // A reference in a default: its expansion's depth, count and copied text, plus the value as
    // written, one for the application and the name.
    assert_eq!(
        tag_charge("<!ENTITY e 'hello'><!ATTLIST a x CDATA '&e;'>", "<a>", b),
        Some((1, 1, 10))
    );
    // Capped at the budget's limit plus one.
    let small = Budget {
        max_depth: 64,
        max_count: 100,
        max_size: 2,
    };
    assert_eq!(
        tag_charge("<!ATTLIST a x CDATA 'abc'>", "<a>", small),
        Some((0, 0, 3))
    );
    assert_eq!(
        tag_charge("<!ATTLIST a x CDATA 'abcdef'>", "<a>", small),
        Some((0, 0, 3))
    );
    // Not a start tag.
    assert_eq!(tag_charge("<!ATTLIST a x CDATA 'abc'>", "a", b), None);
    // Several start tags.
    let tags = vec![cps("<a>"), cps("<a x='q'>"), cps("<a/>")];
    assert_eq!(
        pruvo_xml_spec::interp::treemeasure::tags_summary(
            false,
            &cps("<!ATTLIST a x CDATA 'abc'>"),
            &tags,
            b
        ),
        Some((0, 0, 10))
    );
}
