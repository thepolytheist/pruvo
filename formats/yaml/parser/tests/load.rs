//! The loader run on small inputs: each rule and limit of values by name, and the values it builds. The
//! proofs cover every input; these show that the compiled loader and the spec mean what a reader
//! expects.

use pruvo_yaml::load::load;
use pruvo_yaml::loaded::{LimitsX, LoadedX, ValueX};
use pruvo_yaml::result::TagX;
use std::rc::Rc;

const LIMITS: LimitsX = LimitsX {
    max_depth: 100,
    max_copied: 1000,
    max_key_digits: 100,
};

fn text(c: &[u32]) -> String {
    c.iter().map(|&c| char::from_u32(c).unwrap()).collect()
}

fn tag(t: &Option<Rc<TagX>>) -> String {
    match t.as_deref() {
        None => String::new(),
        Some(TagX::NonSpecific) => "!<> ".into(),
        Some(TagX::Full { prefix, suffix }) => format!("!<{}{}> ", text(prefix), text(suffix)),
    }
}

/// A value in a short form: `i` before an integer, `f` before a float, quotes around a text.
fn show(v: &ValueX) -> String {
    match v {
        ValueX::Null => "null".into(),
        ValueX::Bool(b) => b.to_string(),
        ValueX::Int(t) => format!("i{}", text(t)),
        ValueX::Float(t) => format!("f{}", text(t)),
        ValueX::Str { tag: t, text: s } => format!("{}{:?}", tag(t), text(s)),
        ValueX::Sequence { tag: t, items } => {
            let vs: Vec<String> = items.iter().map(show).collect();
            format!("{}[{}]", tag(t), vs.join(","))
        }
        ValueX::Mapping { tag: t, entries } => {
            let es: Vec<String> = entries
                .iter()
                .map(|e| format!("{}:{}", show(&e.key), show(&e.value)))
                .collect();
            format!("{}{{{}}}", tag(t), es.join(","))
        }
    }
}

fn run(x: &str, limits: LimitsX) -> String {
    match load(x.as_bytes(), limits).0 {
        LoadedX::Accepted(vs) => vs.iter().map(show).collect::<Vec<_>>().join(" | "),
        LoadedX::Rejected(rule) => rule.id().into(),
        LoadedX::ResourceLimit(limit) => limit.id().into(),
    }
}

fn all(cases: &[(&str, &str)]) {
    for (x, want) in cases {
        assert_eq!(run(x, LIMITS), *want, "{x}");
    }
}

/// The Core schema's table, §10.3.2.
#[test]
fn plain_scalars() {
    all(&[
        ("[null, Null, NULL, ~, ]", "[null,null,null,null]"),
        ("- ", "[null]"),
        ("[true, True, TRUE, tRUE]", r#"[true,true,true,"tRUE"]"#),
        ("[false, False, FALSE]", "[false,false,false]"),
        ("[0, -19, +012, 0o7, 0x3aF]", "[i0,i-19,i+012,i0o7,i0x3aF]"),
        ("[0o8, -0x1, 0X1, 1_0]", r#"["0o8","-0x1","0X1","1_0"]"#),
        (
            "[1., .5, -1.5e+3, 1e3, 0., 1e]",
            r#"[f1.,f.5,f-1.5e+3,f1e3,f0.,"1e"]"#,
        ),
        (
            "[.inf, -.Inf, +.INF, .nan, .NaN, -.nan]",
            r#"[f.inf,f-.Inf,f+.INF,f.nan,f.NaN,"-.nan"]"#,
        ),
        // Not booleans, dates or merge keys, as in YAML 1.1.
        ("[yes, no, 2026-12-28]", r#"["yes","no","2026-12-28"]"#),
        ("{<<: {a: 1}}", r#"{"<<":{"a":i1}}"#),
        // Only a plain scalar is looked up.
        (r#"["1", 'true', ! 1]"#, r#"["1","true","1"]"#),
        ("a: 1\n--- b\n---\n", r#"{"a":i1} | "b" | null"#),
        ("", ""),
    ]);
}

#[test]
fn tags() {
    all(&[
        ("!!str 1", "\"1\""),
        (r#"!!int "0x1F""#, "i0x1F"),
        ("!!float 1", "f1"),
        ("!!null ''", "null"),
        ("!!bool 'TRUE'", "true"),
        ("!!seq []", "[]"),
        ("!!map {}", "{}"),
        ("!x 1", "!<!x> \"1\""),
        ("!x [1]", "!<!x> [i1]"),
        ("!<tag:e,2000:y> {a: }", "!<tag:e,2000:y> {\"a\":null}"),
        ("!!set {a: }", "!<tag:yaml.org,2002:set> {\"a\":null}"),
        ("!!int x", "YAML-TAG-CONTENT"),
        ("!!int 1.0", "YAML-TAG-CONTENT"),
        ("!!float x", "YAML-TAG-CONTENT"),
        ("!!bool yes", "YAML-TAG-CONTENT"),
        ("!!null no", "YAML-TAG-CONTENT"),
        ("!!seq a", "YAML-TAG-CONTENT"),
        ("!!map []", "YAML-TAG-CONTENT"),
        ("!!str {}", "YAML-TAG-CONTENT"),
    ]);
}

/// An alias is the value of the latest node to start with its anchor, §3.2.2.2.
#[test]
fn aliases() {
    all(&[
        ("[&a x, *a]", r#"["x","x"]"#),
        ("[&a [1], *a, *a]", "[[i1],[i1],[i1]]"),
        ("[&a x, &a y, *a]", r#"["x","y","y"]"#),
        ("[&a [&a x], *a]", r#"[["x"],"x"]"#),
        ("{&k a: *k}", r#"{"a":"a"}"#),
        ("[&a [*a]]", "YAML-CYCLE"),
        ("&a {k: [*a]}", "YAML-CYCLE"),
        ("&a {? *a : }", "YAML-CYCLE"),
        ("&a [&b [*a], *b]", "YAML-CYCLE"),
        ("[&a [&a x, *a]]", r#"[["x","x"]]"#),
        ("&a x\n--- *a", "YAML-ALIAS"),
    ]);
}

/// Keys are equal as values, §3.2.1.3: numbers by what they stand for, mappings in any order.
#[test]
fn equal_keys() {
    let same = "YAML-DUPLICATE-KEY";
    all(&[
        ("a: 1\na: 1", same),
        ("{a: 1, \"a\": 2}", same),
        ("{10: , 0xA: }", same),
        ("{0: , -0: }", same),
        ("{0o17: , +015: }", same),
        ("{1.0: , 10e-1: }", same),
        ("{0.0: , -0e7: }", same),
        ("{.inf: , +.Inf: }", same),
        ("{.nan: , .NaN: }", same),
        ("{~: , '': , : }", same),
        ("{[1, a]: , [0x1, a]: }", same),
        ("{{a: 1, b: 2}: , {b: 2, a: 1}: }", same),
        ("{&k a: , ? *k : }", same),
        ("{!x a: , !x a: }", same),
        ("x: [{y: {a: , a: }}]", same),
        ("a: 1\n---\nb: 1\nb: 1", same),
        ("{1: , 1.0: }", "{i1:null,f1.0:null}"),
        ("{1: , '1': }", "{i1:null,\"1\":null}"),
        ("{.inf: , -.inf: }", "{f.inf:null,f-.inf:null}"),
        (
            "{!x a: , !y a: , a: }",
            "{!<!x> \"a\":null,!<!y> \"a\":null,\"a\":null}",
        ),
        (
            "{[a, b]: , [b, a]: }",
            "{[\"a\",\"b\"]:null,[\"b\",\"a\"]:null}",
        ),
        ("[{a: 1}, {a: 1}]", "[{\"a\":i1},{\"a\":i1}]"),
    ]);
}

/// Each limit at the last value that stops a text, and the first that does not.
#[test]
fn limits() {
    let depth = "LIMIT-NESTING-DEPTH";
    let copied = "LIMIT-EXPANSION";
    let digits = "LIMIT-INTEGER-DIGITS";
    let set = |max_depth, max_copied, max_key_digits| LimitsX {
        max_depth,
        max_copied,
        max_key_digits,
    };
    for (x, stops, passes, want) in [
        ("[[a]]", set(1, 0, 0), set(2, 0, 0), depth),
        // The alias nests as deep as what it copies.
        ("[&a [[x]], [[*a]]]", set(4, 99, 0), set(5, 99, 0), depth),
        // A copy counts its nodes, and the characters of its numbers and texts: 1 + 4 + 3, twice.
        (
            "[&a [xyz, 12], *a, *a]",
            set(9, 15, 0),
            set(9, 16, 0),
            copied,
        ),
        // The limit is on all documents together.
        (
            "[&b x, *b]\n--- [&a x, *a]",
            set(9, 3, 0),
            set(9, 4, 0),
            copied,
        ),
        ("{0x123: a}", set(9, 0, 2), set(9, 0, 3), digits),
        ("{[0x123]: a}", set(9, 0, 2), set(9, 0, 3), digits),
        ("[&k 0x123, {*k : a}]", set(9, 9, 2), set(9, 9, 3), digits),
    ] {
        assert_eq!(run(x, stops), want, "{x}");
        assert!(!run(x, passes).contains("LIMIT"), "{x}");
    }
    // Only integers in keys that are not decimal count.
    assert_eq!(run("{12345: 0x12345}", set(9, 0, 0)), "{i12345:i0x12345}");
}

/// The "billion laughs": 9 levels of 9 aliases, or 200. The copies are counted before any is made.
#[test]
fn bomb() {
    for levels in [9, 200] {
        let mut x = String::from("a0: &a0 [lol,lol,lol,lol,lol,lol,lol,lol,lol]\n");
        for i in 1..levels {
            let row = vec![format!("*a{}", i - 1); 9].join(",");
            x += &format!("a{i}: &a{i} [{row}]\n");
        }
        let limits = LimitsX {
            max_depth: 1000,
            max_copied: 1_000_000,
            max_key_digits: 0,
        };
        assert_eq!(run(&x, limits), "LIMIT-EXPANSION");
    }
}
