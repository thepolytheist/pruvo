//! The parser run on small inputs: each rule and limit by name, and the values it builds. The proofs
//! cover every input; these show that the compiled parser and the spec mean what a reader expects.

use pruvo_toml::parse::parse;
use pruvo_toml::result::{DateTimeX, OffsetX, OutcomeX, ScalarX, ValueX};

fn text(c: &[u32]) -> String {
    c.iter().map(|&c| char::from_u32(c).unwrap()).collect()
}

/// A value in a short form: strings in quotes, numbers as written, every member in order.
fn show(v: &ValueX) -> String {
    match v {
        ValueX::Scalar(ScalarX::String(c)) => format!("{:?}", text(c)),
        ValueX::Scalar(ScalarX::Integer(t)) => format!("i{}", text(t)),
        ValueX::Scalar(ScalarX::Float(t)) => format!("f{}", text(t)),
        ValueX::Scalar(ScalarX::Boolean(b)) => b.to_string(),
        ValueX::Scalar(ScalarX::DateTime(d)) => {
            let (d, t, o) = match d {
                DateTimeX::Offset(d, t, o) => (Some(d), Some(t), Some(o)),
                DateTimeX::Local(d, t) => (Some(d), Some(t), None),
                DateTimeX::Date(d) => (Some(d), None, None),
                DateTimeX::Time(t) => (None, Some(t), None),
            };
            let mut s = String::new();
            if let Some(d) = d {
                s += &format!("{}/{}/{}", d.year, d.month, d.day);
            }
            if let Some(t) = t {
                s += &format!(
                    "T{}:{}:{}.{}",
                    t.hour,
                    t.minute,
                    t.second,
                    text(&t.fraction)
                );
            }
            s + &match o {
                None => String::new(),
                Some(OffsetX::Z) => "Z".into(),
                Some(OffsetX::Number {
                    negative,
                    hour,
                    minute,
                }) => format!("{}{hour}:{minute}", if *negative { '-' } else { '+' }),
            }
        }
        ValueX::Array(vs) => {
            let vs: Vec<String> = vs.iter().map(show).collect();
            format!("[{}]", vs.join(","))
        }
        ValueX::Table(ms) => {
            let ms: Vec<String> = ms
                .iter()
                .map(|m| format!("{}:{}", text(&m.name), show(&m.value)))
                .collect();
            format!("{{{}}}", ms.join(","))
        }
    }
}

fn run(x: &[u8], max_depth: usize) -> String {
    match parse(x, max_depth).0 {
        OutcomeX::Accepted(v) => show(&v),
        OutcomeX::NotToml(rule) => rule.id().into(),
        OutcomeX::ResourceLimit(limit) => limit.id().into(),
    }
}

#[test]
fn values() {
    for (x, want) in [
        ("", "{}"),
        ("# only a comment", "{}"),
        ("a = 1\r\nb = 0xF_f # c", "{a:i1,b:i0xF_f}"),
        ("a=-0.0\nb=+inf\nc=1e5", "{a:f-0.0,b:f+inf,c:f1e5}"),
        ("a = true\nb = false", "{a:true,b:false}"),
        (r#"a = "\tx\e\x41\u00e9""#, r#"{a:"\tx\u{1b}Aé"}"#),
        ("a = 'C:\\n'", r#"{a:"C:\\n"}"#),
        ("a = \"\"\"\n x \\\n   y\"\"\"\"", r#"{a:" x y\""}"#),
        ("a = '''\r\nx'''''", r#"{a:"x''"}"#),
        (
            "a = 1979-05-27 07:32:01.50-07:30",
            "{a:1979/5/27T7:32:1.50-7:30}",
        ),
        ("a = 1979-05-27t07:32z", "{a:1979/5/27T7:32:0.Z}"),
        ("a = 1979-05-27 # c", "{a:1979/5/27}"),
        ("a = 07:32", "{a:T7:32:0.}"),
        ("a = [ 1, [ ], {}, # c\n 'x', ]", r#"{a:[i1,[],{},"x"]}"#),
        ("a = {\n b.c = 1, b.d = 2,\n}", "{a:{b:{c:i1,d:i2}}}"),
        ("\"a b\".'' . c-1_ = 1", "{a b:{:{c-1_:i1}}}"),
    ] {
        assert_eq!(run(x.as_bytes(), 10), want, "{x}");
    }
}

/// Which tables the lines make, and that a name's place is where it first appears.
#[test]
fn tables() {
    for (x, want) in [
        (
            "[b]\nx=1\n[a]\ny=2\n[b.c]\nz=3",
            "{b:{x:i1,c:{z:i3}},a:{y:i2}}",
        ),
        ("[a.b]\nx=1\n[a]\ny=2", "{a:{b:{x:i1},y:i2}}"),
        ("[[a]]\nx=1\n[[a]]\n[a.b]\ny=2", "{a:[{x:i1},{b:{y:i2}}]}"),
        ("[[a.b]]\n[[a.b.c]]\n[[a.b.c]]", "{a:{b:[{c:[{},{}]}]}}"),
        ("a.b=1\na.c.d=2\n[a.c.e]", "{a:{b:i1,c:{d:i2,e:{}}}}"),
        // The same name written in two ways.
        ("[a]\n[\"b\"]\n['a'.b]", "{a:{b:{}},b:{}}"),
    ] {
        assert_eq!(run(x.as_bytes(), 10), want, "{x}");
    }
}

#[test]
fn toml_text() {
    for x in [
        "a",
        "a =",
        "= 1",
        "a = 1 b = 2",
        "a = 01",
        "a = 1.",
        "a = 1__0",
        "a = +0x1",
        "a = tru",
        "a = 'x",
        "a = \"\\z\"",
        "a = \"\n\"",
        "a = [1 2]",
        "a = [,]",
        "a = {,}",
        "a = 1979-05-27T",
        "a = 1\rb = 2",
        "a.. b = 1",
        "[a",
        "[[a]",
        "[[a] ]",
        "[]",
        "[a] b = 1",
        "# \u{0}",
    ] {
        assert_eq!(run(x.as_bytes(), 10), "TOML-TEXT", "{x}");
    }
}

#[test]
fn toml_illegal_byte_sequence() {
    for x in [&b"a = '\xFF'"[..], b"# \xED\xA0\x80", b"a = \xE2\x82"] {
        assert_eq!(run(x, 10), "TOML-ILLEGAL-BYTE-SEQUENCE", "{x:X?}");
    }
}

#[test]
fn toml_byte_order_mark() {
    assert_eq!(run(b"\xEF\xBB\xBFa = 1", 10), "TOML-BYTE-ORDER-MARK");
}

#[test]
fn toml_escape() {
    for x in [
        r#"a = "\ud800""#,
        r#"a = "\U00110000""#,
        r#""\udfff" = 1"#,
        r#"["\ud800"]"#,
        r#"[["\ud800"]]"#,
        r#"a = [{ "\ud800" = 1 }]"#,
    ] {
        assert_eq!(run(x.as_bytes(), 10), "TOML-ESCAPE", "{x}");
    }
}

#[test]
fn toml_date_time() {
    for x in [
        "a = 2100-02-29",
        "a = 2000-02-30",
        "a = 2001-04-31",
        "a = 2001-13-01",
        "a = 2001-01-00",
        "a = 24:00:00",
        "a = 23:60",
        "a = 23:59:61",
        "a = 2001-01-01T00:00:00+24:00",
        "a = [{ b = 2001-00-01 }]",
    ] {
        assert_eq!(run(x.as_bytes(), 10), "TOML-DATE-TIME", "{x}");
    }
    assert_eq!(run(b"a = 2000-02-29", 10), "{a:2000/2/29}");
    assert_eq!(run(b"a = 23:59:60", 10), "{a:T23:59:60.}");
}

#[test]
fn toml_key() {
    for x in [
        "a = 1\na = 2",
        "a = 1\n\"\\x61\" = 2",
        "a = 1\na.b = 2",
        "a = {}\na.b = 2",
        "a.b = 1\na.b.c = 2",
        "[a]\nb = 1\nb = 2",
        "[a.b]\n[a]\nb.c = 1",
        "[[a]]\nb = 1\nb = 1",
        "x = { a = 1, a = 2 }",
        "x = [{ a.b = 1, a = 2 }]",
    ] {
        assert_eq!(run(x.as_bytes(), 10), "TOML-KEY", "{x}");
    }
}

#[test]
fn toml_table() {
    for x in [
        "[a]\n[a]",
        "a = 1\n[a]",
        "a.b = 1\n[a]",
        "a = {}\n[a.b]",
        "a = []\n[[a]]",
        "[a]\n[[a]]",
        "[[a]]\n[a]",
        "[[a.b]]\n[a.b]",
    ] {
        assert_eq!(run(x.as_bytes(), 10), "TOML-TABLE", "{x}");
    }
}

/// Each rule covers the whole document before the next is checked, and the first line to break the
/// table rule names it.
#[test]
fn order_of_the_rules() {
    for (x, want) in [
        ("a = \"\\ud800\"\nb", "TOML-TEXT"),
        ("a = 24:00\nb = \"\\ud800\"", "TOML-ESCAPE"),
        ("[a]\n[a]\nb = 24:00", "TOML-DATE-TIME"),
        ("[a]\n[a]\nb = 1\nb = 1", "TOML-TABLE"),
        ("b = 1\nb = 1\n[a]\n[a]", "TOML-KEY"),
        ("[a.b.c.d]\n[a.b.c.d]", "TOML-TABLE"),
    ] {
        assert_eq!(run(x.as_bytes(), 1), want, "{x}");
    }
}

#[test]
fn limit_nesting_depth() {
    assert_eq!(run(b"", 0), "LIMIT-NESTING-DEPTH");
    assert_eq!(run(b"a = 1", 1), "{a:i1}");
    assert_eq!(run(b"a = []", 1), "LIMIT-NESTING-DEPTH");
    assert_eq!(run(b"a = [[], {b = 1}]", 3), "{a:[[],{b:i1}]}");
    assert_eq!(run(b"[a.b.c]", 3), "LIMIT-NESTING-DEPTH");
    assert_eq!(run(b"[a.b.c]", 4), "{a:{b:{c:{}}}}");
    assert_eq!(run(b"[[a]]", 2), "LIMIT-NESTING-DEPTH");
    assert_eq!(run(b"[[a]]", 3), "{a:[{}]}");
}

/// Nesting uses no call stack, in values, in keys or in headers, and past the limit no deep value is
/// built.
#[test]
fn very_deep() {
    let n = 200_000;
    let deep = "LIMIT-NESTING-DEPTH";
    let arrays = format!("a = {}{}", "[".repeat(n), "]".repeat(n));
    assert_eq!(run(arrays.as_bytes(), 100), deep);
    assert_eq!(run(&arrays.as_bytes()[..n], 100), "TOML-TEXT");
    let tables = format!("a = {}1{}", "{a=".repeat(n), "}".repeat(n));
    assert_eq!(run(tables.as_bytes(), 100), deep);
    let key = "a.".repeat(n) + "a";
    assert_eq!(run(format!("{key} = 1").as_bytes(), 100), deep);
    assert_eq!(run(format!("[{key}]\nb = 1").as_bytes(), 100), deep);
}

/// Many names in one table, and many lines below a long header, cost no more than their length does.
#[test]
fn many_names() {
    let n = 100_000;
    let mut x = String::new();
    for i in 0..n {
        x += &format!("k{i} = 1\n");
    }
    let OutcomeX::Accepted(ValueX::Table(ms)) = parse(x.as_bytes(), 1).0 else {
        panic!("rejected");
    };
    assert_eq!(ms.len(), n);
    x += "k0 = 1";
    assert_eq!(run(x.as_bytes(), 1), "TOML-KEY");
    let mut x = format!("[{}a]\n", "a.".repeat(n));
    for i in 0..n {
        x += &format!("k{i} = 1\n");
    }
    assert_eq!(run(x.as_bytes(), 1), "LIMIT-NESTING-DEPTH");
}
