//! The verified parser's driver for differential fuzzing (`formats/yaml/fuzz/README.md`): one text per
//! line in, in hex; one line out: `reject`, a space and the rule, or the events, a space and `ok`.

use pruvo_yaml::parse::parse;
use pruvo_yaml::result::{NodeX, OutcomeX, PropsX, TagX};
use std::fmt::Write as _;
use std::io::{BufRead, BufWriter, Write};

/// Deeper than any text the fuzzer makes nests.
const MAX_DEPTH: usize = 1000;

fn string(mark: &str, parts: &[&[u32]], out: &mut String) {
    write!(out, "{mark}'").unwrap();
    for c in parts.iter().copied().flatten() {
        write!(out, "<{c:X}>").unwrap();
    }
    out.push('\'');
}

fn props(p: &PropsX, out: &mut String) {
    if let Some(a) = &p.anchor {
        string("&", &[a], out);
    }
    match &p.tag {
        Some(TagX::NonSpecific) => string("!", &[&['!' as u32]], out),
        Some(TagX::Full { prefix, suffix }) => string("!", &[prefix, suffix], out),
        None => {}
    }
}

fn show(n: &NodeX, out: &mut String) {
    match n {
        NodeX::Alias(a) => string(" *", &[a], out),
        NodeX::Scalar {
            props: p,
            text,
            plain,
        } => {
            out.push_str(if *plain { " :" } else { " \"" });
            props(p, out);
            string("=", &[text], out);
        }
        NodeX::Sequence { props: p, nodes } => {
            out.push_str(" +S");
            props(p, out);
            for n in nodes {
                show(n, out);
            }
            out.push_str(" -S");
        }
        NodeX::Mapping { props: p, entries } => {
            out.push_str(" +M");
            props(p, out);
            for e in entries {
                show(&e.key, out);
                show(&e.value, out);
            }
            out.push_str(" -M");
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
            OutcomeX::Accepted(docs) => {
                for d in &docs {
                    s.push_str(" +D");
                    show(&d.root, &mut s);
                    s.push_str(" -D");
                }
                s.push_str(" ok");
            }
            OutcomeX::NotYaml(rule) => write!(s, "reject {}", rule.id()).unwrap(),
            OutcomeX::ResourceLimit(limit) => write!(s, "limit {}", limit.id()).unwrap(),
        }
        writeln!(out, "{s}").unwrap();
    }
}
