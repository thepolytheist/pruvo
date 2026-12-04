//! Tests for attribute defaults (decision 0012, point 3): the default value of an attribute in
//! the DTD as read, XML 1.0 (Fifth Edition) §3.3.2.

use pruvo_spec::interp::defaults::att_default_in;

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
