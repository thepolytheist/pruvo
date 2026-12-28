//! The driver for saphyr. The contract is in formats/yaml/fuzz/README.md.
//!
//! saphyr numbers the anchors of a stream and does not give their names, so `&` and `*` have numbers here.

use saphyr_parser::{Event, Parser, ScalarStyle, Tag};
use std::borrow::Cow;
use std::fmt::Write as _;
use std::io::{BufRead, BufWriter, Write};

fn string(mark: &str, s: &str, out: &mut String) {
    write!(out, "{mark}'").unwrap();
    for c in s.chars() {
        write!(out, "<{:X}>", c as u32).unwrap();
    }
    out.push('\'');
}

fn props(anchor: usize, tag: Option<Cow<'_, Tag>>, out: &mut String) {
    if anchor > 0 {
        write!(out, "&'{anchor}'").unwrap();
    }
    if let Some(t) = tag {
        string("!", &format!("{}{}", t.handle, t.suffix), out);
    }
}

fn events(text: &str) -> Option<String> {
    let mut out = String::new();
    for e in Parser::new_from_str(text) {
        match e.ok()?.0 {
            Event::DocumentStart(..) => out.push_str(" +D"),
            Event::DocumentEnd => out.push_str(" -D"),
            Event::SequenceStart(a, t) => {
                out.push_str(" +S");
                props(a, t, &mut out);
            }
            Event::SequenceEnd => out.push_str(" -S"),
            Event::MappingStart(a, t) => {
                out.push_str(" +M");
                props(a, t, &mut out);
            }
            Event::MappingEnd => out.push_str(" -M"),
            Event::Alias(a) => write!(out, " *'{a}'").unwrap(),
            Event::Scalar(v, style, a, t) => {
                out.push_str(if style == ScalarStyle::Plain {
                    " :"
                } else {
                    " \""
                });
                props(a, t, &mut out);
                string("=", &v, &mut out);
            }
            _ => {}
        }
    }
    Some(out)
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut out = BufWriter::new(std::io::stdout().lock());
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let x: Vec<u8> = (0..line.len() / 2)
            .map(|i| u8::from_str_radix(&line[2 * i..2 * i + 2], 16).unwrap())
            .collect();
        let text = String::from_utf8(x).unwrap();
        let answer = match std::panic::catch_unwind(|| events(&text)) {
            Ok(Some(events)) => events,
            Ok(None) => "reject".into(),
            Err(_) => "crash".into(),
        };
        writeln!(out, "{answer}").unwrap();
    }
}
