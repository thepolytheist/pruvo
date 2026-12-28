//! Tests for normalization (decision 0012, points 1 and 2): line ends, XML 1.0 (Fifth Edition)
//! §2.11, and attribute values, §3.3.3. The cases follow the probes of decision 0012, where
//! libxml2 2.15.4 and expat 2.11.0 agree.

use pruvo_xml_spec::interp::normalize::{att_collapse_of, att_norm_in, att_type_in, le_norm_of};

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

fn text(v: Vec<u32>) -> String {
    v.into_iter().map(|c| char::from_u32(c).unwrap()).collect()
}

#[test]
fn line_ends() {
    let cases: &[(&str, &str)] = &[
        ("", ""),
        ("abc", "abc"),
        ("a\nb", "a\nb"),
        ("a\r\nb", "a\nb"),
        ("a\rb", "a\nb"),
        ("a\r\r\nb", "a\n\nb"),
        ("a\n\rb\r", "a\n\nb\n"),
        ("\r\n\r\n", "\n\n"),
        ("\r", "\n"),
    ];
    for (s, want) in cases {
        assert_eq!(text(le_norm_of(&cps(s))), *want, "le_norm({s:?})");
    }
}

#[test]
fn collapse() {
    let cases: &[(&str, &str)] = &[
        ("", ""),
        ("   ", ""),
        ("a", "a"),
        ("  a   b ", "a b"),
        (" a  b  c ", "a b c"),
        ("ab", "ab"),
        // Only spaces collapse: by now every white-space character is a space.
        ("a\tb", "a\tb"),
    ];
    for (s, want) in cases {
        assert_eq!(text(att_collapse_of(&cps(s))), *want, "att_collapse({s:?})");
    }
}

/// The normalized value of `v` with the internal subset `x`, for declared type `ty`.
fn norm(x: &str, ty: &str, v: &str) -> Option<String> {
    att_norm_in(&cps(x), &cps(ty), &cps(v), 8).map(text)
}

#[test]
fn attribute_values() {
    let e = "<!ENTITY e \"x&#9;y\"><!ENTITY f \"[&e;]\"><!ENTITY g \"&lt;\"><!ENTITY s \" a  b \">";
    let cases: &[(&str, &str, &str, Option<&str>)] = &[
        // Undeclared, so CDATA: kept as written.
        ("", "CDATA", "\"  a   b \"", Some("  a   b ")),
        // Not CDATA: trimmed and collapsed.
        ("", "NMTOKENS", "\"  a   b \"", Some("a b")),
        ("", "ID", "\" k \"", Some("k")),
        ("", "(a|b)", "' a '", Some("a")),
        // White space becomes a space; a character reference adds its character.
        ("", "CDATA", "\"a\tb\nc\rd\"", Some("a b c d")),
        ("", "CDATA", "\"x&#9;y\"", Some("x\ty")),
        ("", "CDATA", "\"x&#13;&#10;y\"", Some("x\r\ny")),
        ("", "NMTOKENS", "\"&#32;a&#32;\"", Some("a")),
        // A tab literal in a replacement text becomes a space.
        (e, "CDATA", "\"&e;\"", Some("x y")),
        (e, "CDATA", "'&f;&f;'", Some("[x y][x y]")),
        (e, "NMTOKENS", "'&s;'", Some("a b")),
        (e, "CDATA", "'&s;'", Some(" a  b ")),
        // Predefined entities, undeclared or declared.
        ("", "CDATA", "'&lt;&gt;&amp;&apos;&quot;'", Some("<>&'\"")),
        (e, "CDATA", "'&g;'", Some("<")),
        ("<!ENTITY lt \"&#38;#60;\">", "CDATA", "'&lt;'", Some("<")),
        // The first declaration binds (§4.2).
        (
            "<!ENTITY e \"1\"><!ENTITY e \"2\">",
            "CDATA",
            "'&e;'",
            Some("1"),
        ),
        // No value: an undeclared or external entity, a predefined name declared external,
        // an illegal character reference, a recursive entity, or not an AttValue.
        ("", "CDATA", "'&nope;'", None),
        ("<!ENTITY x SYSTEM \"x.ent\">", "CDATA", "'&x;'", None),
        ("<!ENTITY lt SYSTEM \"lt.ent\">", "CDATA", "'&lt;'", None),
        ("", "CDATA", "'&#0;'", None),
        ("<!ENTITY r \"&r;\">", "CDATA", "'&r;'", None),
        ("", "CDATA", "'a<b'", None),
        ("", "CDATA", "'a", None),
    ];
    for (x, ty, v, want) in cases {
        assert_eq!(
            norm(x, ty, v).as_deref(),
            *want,
            "att_norm({x:?}, {ty:?}, {v:?})"
        );
    }
}

/// The declared type of attribute `a` of element type `n`, with the internal subset `x`.
fn att_type(sa: bool, x: &str, n: &str, a: &str) -> String {
    text(att_type_in(sa, &cps(x), &cps(n), &cps(a)))
}

#[test]
fn declared_types() {
    let cases: &[(bool, &str, &str, &str, &str)] = &[
        // Not declared: CDATA.
        (false, "", "a", "x", "CDATA"),
        (false, "<!ATTLIST b x ID #IMPLIED>", "a", "x", "CDATA"),
        (false, "<!ATTLIST a y ID #IMPLIED>", "a", "x", "CDATA"),
        (false, "<!ATTLIST a xy ID #IMPLIED>", "a", "x", "CDATA"),
        // Declared.
        (
            false,
            "<!ATTLIST a x NMTOKENS #IMPLIED>",
            "a",
            "x",
            "NMTOKENS",
        ),
        (
            false,
            "<!ATTLIST a y CDATA 'd' x ID #REQUIRED>",
            "a",
            "x",
            "ID",
        ),
        (false, "<!ATTLIST a x (p|q) 'p'>", "a", "x", "(p|q)"),
        (
            false,
            "<!ATTLIST a x NOTATION ( n ) #IMPLIED>",
            "a",
            "x",
            "NOTATION ( n )",
        ),
        (
            false,
            "<!ATTLIST\na\tx\r\nID\n#FIXED \"k\"\n>",
            "a",
            "x",
            "ID",
        ),
        // The first definition binds, within a declaration and across them (§3.3).
        (
            false,
            "<!ATTLIST a x ID #IMPLIED x NMTOKEN #IMPLIED>",
            "a",
            "x",
            "ID",
        ),
        (
            false,
            "<!ATTLIST a x CDATA '1'><!ATTLIST a x ID #IMPLIED>",
            "a",
            "x",
            "CDATA",
        ),
        (
            false,
            "<!ATTLIST a y ID #IMPLIED><!ATTLIST a x NMTOKEN #IMPLIED>",
            "a",
            "x",
            "NMTOKEN",
        ),
        // A value that looks like a definition is not one.
        (
            false,
            "<!ATTLIST a y CDATA ' x ID #IMPLIED' x NMTOKEN #IMPLIED>",
            "a",
            "x",
            "NMTOKEN",
        ),
        // A declaration in a parameter entity counts; one after an unread parameter-entity
        // reference is not processed (§5.1).
        (
            false,
            "<!ENTITY % p '<!ATTLIST a x ID #IMPLIED>'>%p;",
            "a",
            "x",
            "ID",
        ),
        (false, "%u;<!ATTLIST a x ID #IMPLIED>", "a", "x", "CDATA"),
    ];
    for (sa, x, n, a, want) in cases {
        assert_eq!(
            att_type(*sa, x, n, a),
            *want,
            "att_type_of({x:?}, {n}, {a})"
        );
    }
}
