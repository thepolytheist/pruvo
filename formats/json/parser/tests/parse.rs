//! The parser run on small inputs: each rule and limit by name, and the values it builds. The proofs
//! cover every input; these show that the compiled parser and the spec mean what a reader expects.

use pruvo_json::parse::parse;
use pruvo_json::result::{OutcomeX, ValueX};
use std::fmt::Write;

/// A value in a lossless form: code points in hex, numbers as written, every member in order.
fn show(v: &ValueX) -> String {
    let hex = |c: &[u32]| {
        let mut s = String::new();
        for x in c {
            write!(s, "<{x:X}>").unwrap();
        }
        s
    };
    match v {
        ValueX::Null => "null".into(),
        ValueX::Bool(b) => b.to_string(),
        ValueX::Number(t) => t.iter().map(|&c| c as u8 as char).collect(),
        ValueX::String(c) => format!("'{}'", hex(c)),
        ValueX::Array(vs) => {
            let vs: Vec<String> = vs.iter().map(show).collect();
            format!("[{}]", vs.join(","))
        }
        ValueX::Object(ms) => {
            let ms: Vec<String> = ms
                .iter()
                .map(|m| format!("'{}':{}", hex(&m.name), show(&m.value)))
                .collect();
            format!("{{{}}}", ms.join(","))
        }
    }
}

fn run(x: &[u8], max_depth: usize) -> String {
    match parse(x, max_depth).0 {
        OutcomeX::Accepted(v) => show(&v),
        OutcomeX::NotJson(rule) => rule.id().into(),
        OutcomeX::ResourceLimit(limit) => limit.id().into(),
    }
}

#[test]
fn values() {
    for (x, want) in [
        (" null ", "null"),
        ("true", "true"),
        ("\tfalse\r\n", "false"),
        ("-0.10e+05", "-0.10e+05"),
        ("0", "0"),
        (r#""""#, "''"),
        ("[]", "[]"),
        ("{ }", "{}"),
        (" [ 1 , [ ] , { } ] ", "[1,[],{}]"),
        (r#"{"a":1,"a":[2]}"#, "{'<61>':1,'<61>':[2]}"),
        (r#""\"\\\/\b\f\n\r\t""#, "'<22><5C><2F><8><C><A><D><9>'"),
        ("\"é😀\"", "'<E9><1F600>'"),
        // A pair of escapes is one code point; a surrogate without its other half stays as it is.
        (r#""\uD83D\ude00""#, "'<1F600>'"),
        (r#""\uD83Dx\uDE00""#, "'<D83D><78><DE00>'"),
        (r#""\uD83D\uD83D\uDE00""#, "'<D83D><1F600>'"),
    ] {
        assert_eq!(run(x.as_bytes(), 10), want, "{x}");
    }
}

#[test]
fn json_text() {
    for x in [
        "",
        " ",
        "nul",
        "nulll",
        "True",
        "01",
        "-",
        "+1",
        "1.",
        ".5",
        "1e",
        "1e+",
        "\"",
        "\"\\x\"",
        "\"\\u12G4\"",
        "\"\t\"",
        "[",
        "]",
        "[1",
        "[1,",
        "[1,]",
        "[,1]",
        "[1 2]",
        "[1}",
        "{",
        "{1:2}",
        "{\"a\"}",
        "{\"a\":}",
        "{\"a\":1,}",
        "{\"a\":1",
        "{\"a\":1]",
        "1 2",
        "[] []",
        "'a'",
    ] {
        assert_eq!(run(x.as_bytes(), 10), "JSON-TEXT", "{x}");
    }
}

#[test]
fn json_illegal_byte_sequence() {
    let cases: [&[u8]; 6] = [
        b"\"\xFF\"",
        b"\"\xC0\x80\"",
        b"\"\xE0\x80\x80\"",
        b"\"\xED\xA0\x80\"",
        b"\"\xF4\x90\x80\x80\"",
        b"\"\xE2\x82",
    ];
    for x in cases {
        assert_eq!(run(x, 10), "JSON-ILLEGAL-BYTE-SEQUENCE", "{x:X?}");
    }
}

#[test]
fn json_byte_order_mark() {
    assert_eq!(run(b"\xEF\xBB\xBFnull", 10), "JSON-BYTE-ORDER-MARK");
}

#[test]
fn limit_nesting_depth() {
    assert_eq!(run(b"1", 0), "1");
    assert_eq!(run(b"[]", 0), "LIMIT-NESTING-DEPTH");
    assert_eq!(run(b"[[1],{\"a\":[]}]", 2), "LIMIT-NESTING-DEPTH");
    assert_eq!(run(b"[[1],{\"a\":[]},2]", 3), "[[1],{'<61>':[]},2]");
    // Text that is not JSON is reported as that, however deep it nests.
    assert_eq!(run(b"[[[1]", 1), "JSON-TEXT");
}

/// Nesting uses no call stack, and past the limit no deep value is built.
#[test]
fn very_deep() {
    let n = 1_000_000;
    let x = "[".repeat(n) + &"]".repeat(n);
    assert_eq!(run(x.as_bytes(), 100), "LIMIT-NESTING-DEPTH");
    assert_eq!(run("[".repeat(n).as_bytes(), 100), "JSON-TEXT");
}
