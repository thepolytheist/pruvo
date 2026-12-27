//! The verified parser's driver for differential fuzzing (`formats/json/fuzz/README.md`): one text per
//! line in, in hex; one line out: `reject`, a space and the rule, or the value, a space and the first
//! rule of the strict profile it breaks, or `ok`.

use pruvo_json::parse::parse;
use pruvo_json::result::{OutcomeX, ValueX};
use pruvo_json::strict::strict;
use std::fmt::Write as _;
use std::io::{BufRead, BufWriter, Write};

/// Deeper than any text the fuzzer makes nests.
const MAX_DEPTH: usize = 1000;

fn string(s: &[u32], out: &mut String) {
    out.push('\'');
    for c in s {
        write!(out, "<{c:X}>").unwrap();
    }
    out.push('\'');
}

fn show(v: &ValueX, out: &mut String) {
    match v {
        ValueX::Null => out.push_str("null"),
        ValueX::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        ValueX::Number(t) => out.extend(t.iter().map(|&c| char::from_u32(c).unwrap())),
        ValueX::String(s) => string(s, out),
        ValueX::Array(vs) => {
            out.push('[');
            for v in vs {
                show(v, out);
                out.push(',');
            }
            out.push(']');
        }
        ValueX::Object(ms) => {
            out.push('{');
            for m in ms {
                string(&m.name, out);
                out.push(':');
                show(&m.value, out);
                out.push(',');
            }
            out.push('}');
        }
    }
}

fn main() {
    let mut out = BufWriter::new(std::io::stdout().lock());
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let x: Vec<u8> = (0..line.len() / 2)
            .map(|i| u8::from_str_radix(&line[2 * i..2 * i + 2], 16).unwrap())
            .collect();
        let mut s = String::new();
        match parse(&x, MAX_DEPTH).0 {
            OutcomeX::Accepted(v) => {
                show(&v, &mut s);
                s.push(' ');
                s.push_str(strict(&v).0.map_or("ok", |r| r.id()));
            }
            OutcomeX::NotJson(rule) => write!(s, "reject {}", rule.id()).unwrap(),
            OutcomeX::ResourceLimit(limit) => write!(s, "limit {}", limit.id()).unwrap(),
        }
        writeln!(out, "{s}").unwrap();
    }
}
