//! The parser run on small inputs: each rule and limit by name, and the documents it builds. The proofs
//! cover every input; these show that the compiled parser and the spec mean what a reader expects.

use pruvo_yaml::parse::parse;
use pruvo_yaml::result::{DirectiveX, DocumentX, NodeX, OutcomeX, PropsX, TagX};

fn text(c: &[u32]) -> String {
    c.iter().map(|&c| char::from_u32(c).unwrap()).collect()
}

fn props(p: &PropsX) -> String {
    let tag = match &p.tag {
        None => String::new(),
        Some(TagX::NonSpecific) => "! ".into(),
        Some(TagX::Full { prefix, suffix }) => format!("!<{}{}> ", text(prefix), text(suffix)),
    };
    let anchor = p.anchor.as_ref().map(|a| format!("&{} ", text(a)));
    tag + &anchor.unwrap_or_default()
}

/// A node in a short form: plain scalars as they are, others in quotes.
fn show(n: &NodeX) -> String {
    match n {
        NodeX::Alias(a) => format!("*{}", text(a)),
        NodeX::Scalar {
            props: p,
            text: t,
            plain,
        } => {
            let t = text(t);
            props(p) + &if *plain { t } else { format!("{t:?}") }
        }
        NodeX::Sequence { props: p, nodes } => {
            let ns: Vec<String> = nodes.iter().map(show).collect();
            format!("{}[{}]", props(p), ns.join(","))
        }
        NodeX::Mapping { props: p, entries } => {
            let es: Vec<String> = entries
                .iter()
                .map(|e| format!("{}:{}", show(&e.key), show(&e.value)))
                .collect();
            format!("{}{{{}}}", props(p), es.join(","))
        }
    }
}

fn directive(d: &DirectiveX) -> String {
    match d {
        DirectiveX::Yaml { major, minor } => format!("%{}.{} ", text(major), text(minor)),
        DirectiveX::Tag { handle, prefix } => format!("%{}={} ", text(handle), text(prefix)),
        DirectiveX::Reserved { name, parameters } => {
            let ps: Vec<String> = parameters.iter().map(|p| text(p)).collect();
            format!("%{}({}) ", text(name), ps.join(","))
        }
    }
}

fn document(d: &DocumentX) -> String {
    d.directives.iter().map(directive).collect::<String>() + &show(&d.root)
}

fn run(x: &[u8], max_depth: usize) -> String {
    match parse(x, max_depth).0 {
        OutcomeX::Accepted(ds) => ds.iter().map(document).collect::<Vec<_>>().join(" | "),
        OutcomeX::NotYaml(rule) => rule.id().into(),
        OutcomeX::ResourceLimit(limit) => limit.id().into(),
    }
}

#[test]
fn documents() {
    for (x, want) in [
        ("", ""),
        ("# only a comment", ""),
        ("---", ""),
        ("a", "a"),
        ("a\n b", "a b"),
        ("- a\n- - b\n  - c\n-", "[a,[b,c],]"),
        ("a: 1\r\nb:\n- x\n? c\n: d", "{a:1,b:[x],c:d}"),
        (
            "[a, {b: c, d}, e: f, ? g, 'h':i]",
            "[a,{b:c,d:},{e:f},{g:},{\"h\":i}]",
        ),
        ("a: 1\na: 1", "{a:1,a:1}"),
        (
            r#""\x41\u00e9\ud83d\ude00""#.replace("\\ud83d\\ude00", "\\U0001F600").as_str(),
            "\"Aé😀\"",
        ),
        (r#""\uD83D\uDE00""#, "\"😀\""),
        ("'it''s'", "\"it's\""),
        ("|\n a\n  b\n\n", "\"a\\n b\\n\""),
        ("|+\n a\n\n", "\"a\\n\\n\""),
        (">-\n a\n b\n\n c", "\"a b\\nc\""),
        ("&a !!str x: *a", "{!<tag:yaml.org,2002:str> &a x:*a}"),
        ("! a", "! a"),
        ("--- a\n--- b\n...\nc", "a | b | c"),
        // Only a document that has ended lets a directive start.
        ("--- a\n%YAML 1.2\n---", "a %YAML 1.2 | "),
        (
            "%YAML 1.2\n%TAG !e! tag:e,2000:\n%X y z\n--- !e!f%21 a",
            "%1.2 %!e!=tag:e,2000: %X(y,z) !<tag:e,2000:f!> a",
        ),
    ] {
        assert_eq!(run(x.as_bytes(), 10), want, "{x}");
    }
}

/// Every encoding of §5.2, with and without a byte order mark.
#[test]
fn encodings() {
    let x = "a: é😀";
    let want = "{a:é😀}";
    let marked = format!("\u{FEFF}{x}");
    assert_eq!(run(x.as_bytes(), 2), want);
    assert_eq!(run(marked.as_bytes(), 2), want);
    for x in [x, &marked] {
        let bytes16 = |f: fn(u16) -> [u8; 2]| x.encode_utf16().flat_map(f).collect::<Vec<u8>>();
        let bytes32 =
            |f: fn(u32) -> [u8; 4]| x.chars().flat_map(|c| f(c as u32)).collect::<Vec<u8>>();
        assert_eq!(run(&bytes16(u16::to_be_bytes), 2), want);
        assert_eq!(run(&bytes16(u16::to_le_bytes), 2), want);
        assert_eq!(run(&bytes32(u32::to_be_bytes), 2), want);
        assert_eq!(run(&bytes32(u32::to_le_bytes), 2), want);
    }
}

#[test]
fn yaml_illegal_byte_sequence() {
    for x in [
        &b"a\xFF"[..],
        b"\xED\xA0\x80",
        b"a\xE2\x82",
        b"\xFE\xFF\x00",
        b"\xFE\xFF\xD8\x00",
        b"\xFF\xFE\x00\xDC",
        b"\x00\x00\xFE\xFF\x00\x00",
        b"\x00\x00\xFE\xFF\x00\x11\x00\x00",
    ] {
        assert_eq!(run(x, 10), "YAML-ILLEGAL-BYTE-SEQUENCE", "{x:X?}");
    }
}

#[test]
fn yaml_stream() {
    for x in [
        "[a",
        "a: b: c",
        "- a\n b: c",
        "\"a",
        "\"\\z\"",
        "'a' b",
        "@a",
        "a: |x\n b",
        "\ta: b",
        "a:\n\t- b",
        "%YAML 1.2\na",
        "[a]\n]",
        "&a &b c",
        "\u{1}",
    ] {
        assert_eq!(run(x.as_bytes(), 10), "YAML-STREAM", "{x}");
    }
}

#[test]
fn yaml_escape() {
    for x in [
        r#""\ud800""#,
        r#""\U00110000""#,
        r#"[{ "\udfff": 1 }]"#,
        r#"--- a
--- "\uDC00\uD800""#,
    ] {
        assert_eq!(run(x.as_bytes(), 10), "YAML-ESCAPE", "{x}");
    }
}

#[test]
fn yaml_directive() {
    for x in [
        "%YAML 1.2\n%YAML 1.2\n---",
        "%YAML 2.0\n---",
        "%TAG ! a\n%TAG ! b\n---",
    ] {
        assert_eq!(run(x.as_bytes(), 10), "YAML-DIRECTIVE", "{x}");
    }
}

#[test]
fn yaml_tag() {
    for x in ["!e!a b", "%TAG !e! x\n--- a\n--- !e!a b"] {
        assert_eq!(run(x.as_bytes(), 10), "YAML-TAG", "{x}");
    }
}

#[test]
fn yaml_alias() {
    for x in ["*a", "[*a, &a b]", "--- &a b\n--- *a"] {
        assert_eq!(run(x.as_bytes(), 10), "YAML-ALIAS", "{x}");
    }
    assert_eq!(run(b"[&a b, *a, &a c, *a]", 10), "[&a b,*a,&a c,*a]");
}

/// Each rule covers the whole stream before the next is checked.
#[test]
fn order_of_the_rules() {
    for (x, want) in [
        ("--- \"\\ud800\"\n--- [", "YAML-STREAM"),
        ("%YAML 2.0\n--- !e!a *a\n--- \"\\ud800\"", "YAML-STREAM"),
        ("%YAML 2.0\n---\n--- \"\\ud800\"", "YAML-ESCAPE"),
        ("--- !e!a b\n...\n%YAML 2.0\n---", "YAML-DIRECTIVE"),
        ("--- *a\n--- !e!a b", "YAML-TAG"),
        ("[[[*a]]]", "YAML-ALIAS"),
    ] {
        assert_eq!(run(x.as_bytes(), 1), want, "{x}");
    }
}

#[test]
fn limit_nesting_depth() {
    let deep = "LIMIT-NESTING-DEPTH";
    assert_eq!(run(b"a", 0), "a");
    assert_eq!(run(b"[]", 0), deep);
    assert_eq!(run(b"[]", 1), "[]");
    assert_eq!(run(b"- a: 1", 1), deep);
    assert_eq!(run(b"- a: 1", 2), "[{a:1}]");
    assert_eq!(run(b"[a: 1]", 1), deep);
}

/// Nesting uses no call stack, and past the limit no deep value is built.
#[test]
fn very_deep() {
    let n = 200_000;
    let deep = "LIMIT-NESTING-DEPTH";
    let flow = "[".repeat(n) + &"]".repeat(n);
    assert_eq!(run(flow.as_bytes(), 100), deep);
    assert_eq!(run(&flow.as_bytes()[..n], 100), "YAML-STREAM");
    let maps = "{a: ".repeat(n) + &"}".repeat(n);
    assert_eq!(run(maps.as_bytes(), 100), deep);
    assert_eq!(run("- ".repeat(n).as_bytes(), 100), deep);
    assert_eq!(run("? ".repeat(n).as_bytes(), 100), deep);
}

/// The time grows with the length, whatever makes other parsers go back.
#[test]
fn no_reading_twice() {
    let n = 100_000;
    // Every `[` could start a key, which ends only after 1024 characters or a line.
    assert_eq!(run("[a, ".repeat(n).as_bytes(), 1), "YAML-STREAM");
    // Every line could end a plain scalar.
    let OutcomeX::Accepted(ds) = parse("a\n".repeat(n).as_bytes(), 1).0 else {
        panic!("rejected");
    };
    assert_eq!(ds.len(), 1);
    // Every line is blank up to the last.
    assert_eq!(
        run(("a:".to_string() + &" \n".repeat(n) + " b").as_bytes(), 1),
        "{a:b}"
    );
    // Every anchor is new, and every alias the first.
    let mut x = String::new();
    for i in 0..n {
        x += &format!("- &a{i} b\n- *a0\n");
    }
    let OutcomeX::Accepted(ds) = parse(x.as_bytes(), 1).0 else {
        panic!("rejected");
    };
    let NodeX::Sequence { nodes, .. } = &ds[0].root else {
        panic!("no sequence");
    };
    assert_eq!(nodes.len(), 2 * n);
}
