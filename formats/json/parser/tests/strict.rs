//! The strict profile run on small inputs: each rule by name, and their order.

use pruvo_json::parse::parse;
use pruvo_json::result::OutcomeX;
use pruvo_json::strict::strict;

fn run(x: &str) -> &'static str {
    match parse(x.as_bytes(), usize::MAX).0 {
        OutcomeX::Accepted(v) => strict(&v).0.map_or("none", |r| r.id()),
        _ => panic!("not accepted: {x}"),
    }
}

#[test]
fn none() {
    for x in [
        "null",
        "1e400",
        r#""""#,
        r#"{"a":1,"A":2,"":3,"aa":{"a":[]}}"#,
        // The same name in two objects.
        r#"[{"a":1},{"a":{"a":1}}]"#,
        r#""\uD83D\uDE00\uFDCF\uFDF0\uFFFD""#,
    ] {
        assert_eq!(run(x), "none", "{x}");
    }
}

#[test]
fn ijson_unique_names() {
    for x in [
        r#"{"a":1,"a":1}"#,
        r#"{"":1,"b":2,"":3}"#,
        // Names are compared with their escapes decoded.
        r#"{"a":1,"\u0061":2}"#,
        r#"[1,{"x":[{"c":1,"b":2,"a":3,"b":4}]}]"#,
        // This rule comes first.
        r#"["\uD800",{"a":1,"a":2}]"#,
    ] {
        assert_eq!(run(x), "IJSON-UNIQUE-NAMES", "{x}");
    }
}

#[test]
fn ijson_no_surrogates() {
    for x in [
        r#""\uD800""#,
        r#"["a",{"\uDFFF":1}]"#,
        r#"{"a":["\uFFFF","\uDC00"]}"#,
    ] {
        assert_eq!(run(x), "IJSON-NO-SURROGATES", "{x}");
    }
}

#[test]
fn ijson_no_noncharacters() {
    for x in [
        r#""\uFDD0""#,
        r#"[{"\uFDEF":1}]"#,
        r#"{"a":"\uFFFE"}"#,
        "\"\u{1FFFF}\"",
        r#""\uDBFF\uDFFF""#,
    ] {
        assert_eq!(run(x), "IJSON-NO-NONCHARACTERS", "{x}");
    }
}

/// Every position of one repeated name among many.
#[test]
fn repeated_name_anywhere() {
    let n = 40;
    for i in 0..n {
        for j in i + 1..n {
            let ms: Vec<String> = (0..n)
                .map(|k| format!("\"{}\":0", (if k == j { i } else { k }) * 7 % n))
                .collect();
            assert_eq!(run(&format!("{{{}}}", ms.join(","))), "IJSON-UNIQUE-NAMES");
        }
    }
}
