//! The verified loader's driver for comparing values: one text per line in, in hex; one line out:
//! `reject` or `limit`, a space and the name, or the values, a space and `ok`. The arguments, if any,
//! are the three limits.

use pruvo_yaml::load::load;
use pruvo_yaml::loaded::{LimitsX, LoadedX, ValueX};
use pruvo_yaml::result::TagX;
use std::fmt::Write as _;
use std::io::{BufRead, BufWriter, Write};
use std::rc::Rc;

fn string(mark: &str, parts: &[&[u32]], out: &mut String) {
    write!(out, "{mark}'").unwrap();
    for c in parts.iter().copied().flatten() {
        write!(out, "<{c:X}>").unwrap();
    }
    out.push('\'');
}

fn tag(t: &Option<Rc<TagX>>, out: &mut String) {
    match t.as_deref() {
        Some(TagX::Full { prefix, suffix }) => string("!", &[prefix, suffix], out),
        Some(TagX::NonSpecific) => string("!", &[], out),
        None => {}
    }
}

fn show(v: &ValueX, out: &mut String) {
    match v {
        ValueX::Null => out.push_str(" null"),
        ValueX::Bool(b) => write!(out, " {b}").unwrap(),
        ValueX::Int(t) => string(" int", &[t], out),
        ValueX::Float(t) => string(" float", &[t], out),
        ValueX::Str { tag: t, text } => {
            out.push_str(" str");
            tag(t, out);
            string("=", &[text], out);
        }
        ValueX::Sequence { tag: t, items } => {
            out.push_str(" +S");
            tag(t, out);
            for v in items {
                show(v, out);
            }
            out.push_str(" -S");
        }
        ValueX::Mapping { tag: t, entries } => {
            out.push_str(" +M");
            tag(t, out);
            for e in entries {
                show(&e.key, out);
                show(&e.value, out);
            }
            out.push_str(" -M");
        }
    }
}

fn main() {
    let limits: Vec<usize> = std::env::args()
        .skip(1)
        .map(|a| a.parse().unwrap())
        .collect();
    let limit = |i: usize, default| limits.get(i).copied().unwrap_or(default);
    let limits = LimitsX {
        max_depth: limit(0, 1000),
        max_copied: limit(1, 100_000),
        max_key_digits: limit(2, 1000),
    };
    let mut out = BufWriter::new(std::io::stdout().lock());
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let x: Vec<u8> = (0..line.len() / 2)
            .map(|i| u8::from_str_radix(&line[2 * i..2 * i + 2], 16).unwrap())
            .collect();
        let mut s = String::new();
        match load(&x, limits).0 {
            LoadedX::Accepted(docs) => {
                docs.iter().for_each(|d| show(d, &mut s));
                s.push_str(" ok");
            }
            LoadedX::Rejected(rule) => write!(s, "reject {}", rule.id()).unwrap(),
            LoadedX::ResourceLimit(limit) => write!(s, "limit {}", limit.id()).unwrap(),
        }
        writeln!(out, "{s}").unwrap();
    }
}
