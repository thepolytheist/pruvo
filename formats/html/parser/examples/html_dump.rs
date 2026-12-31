//! The verified tokenizer's driver for comparing it with others: one text per line in, one line of JSON
//! out. A line is five words: `B` for bytes or `C` for characters, what the text is, the name of the last
//! start tag or `none`, `1` in SVG or MathML and else `0`, and the text. The name and the text are
//! numbers with commas between them, or `-` if empty. The JSON has the tokens, the errors, and for each
//! token whether it is a start tag.

use pruvo_html::result::{OutcomeX, StartX, TagX, TokenX};
use pruvo_html::tokenize::{tokenize, tokenize_characters};
use pruvo_html_spec::outcome::Content;
use std::io::{BufRead, BufWriter, Write};

fn numbers(s: &str) -> Vec<u32> {
    if s == "-" {
        return Vec::new();
    }
    s.split(',').map(|n| n.parse().unwrap()).collect()
}

fn list(items: impl Iterator<Item = String>) -> String {
    format!("[{}]", items.collect::<Vec<_>>().join(","))
}

fn text(s: &[u32]) -> String {
    list(s.iter().map(|c| c.to_string()))
}

fn optional(s: &Option<Vec<u32>>) -> String {
    s.as_ref().map_or("null".into(), |s| text(s))
}

fn tag(t: &TagX) -> String {
    let attributes = t
        .attributes
        .iter()
        .map(|a| format!("[{},{}]", text(&a.name), text(&a.value)));
    let attributes = list(attributes);
    format!("[\"T\",{},{},{attributes}]", text(&t.name), t.self_closing)
}

fn show(r: &OutcomeX) -> String {
    let (tokens, errors) = match r {
        OutcomeX::Tokens(tokens, errors) => (tokens, errors),
        OutcomeX::Unsupported(u) => return format!("{:?}", u.id()),
    };
    let (mut out, mut kinds) = (Vec::new(), Vec::new());
    for t in tokens {
        let (s, kind) = match t {
            TokenX::Text(s) => {
                for c in s {
                    out.push(format!("[\"C\",{c}]"));
                    kinds.push("0".into());
                }
                continue;
            }
            TokenX::StartTag(t) => (tag(t), "\"S\""),
            TokenX::EndTag(t) => (tag(t), "\"/\""),
            TokenX::Comment(s) => (format!("[\"!\",{}]", text(s)), "0"),
            TokenX::ProcessingInstruction { target, data } => {
                (format!("[\"?\",{},{}]", text(target), text(data)), "0")
            }
            TokenX::Doctype(d) => (
                format!(
                    "[\"D\",{},{},{},{}]",
                    optional(&d.name),
                    optional(&d.public),
                    optional(&d.system),
                    d.force_quirks
                ),
                "0",
            ),
            TokenX::EndOfFile => ("[\"E\"]".into(), "0"),
        };
        out.push(s);
        kinds.push(kind.into());
    }
    let errors = list(errors.iter().map(|e| format!("{:?}", e.id())));
    format!(
        "[{},{errors},{}]",
        list(out.into_iter()),
        list(kinds.into_iter())
    )
}

fn main() {
    let mut out = BufWriter::new(std::io::stdout().lock());
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split(' ').collect();
        let content = match f[1] {
            "data" => Content::Data,
            "rcdata" => Content::Rcdata,
            "rawtext" => Content::Rawtext,
            "script" => Content::ScriptData,
            "plaintext" => Content::Plaintext,
            "cdata" => Content::CdataSection,
            other => panic!("no such content: {other}"),
        };
        let start = StartX {
            content,
            last_start_tag: (f[2] != "none").then(|| numbers(f[2])),
            foreign: f[3] == "1",
        };
        let x = numbers(f[4]);
        let r = if f[0] == "B" {
            let x: Vec<u8> = x.iter().map(|&b| u8::try_from(b).unwrap()).collect();
            tokenize(&x, &start).0
        } else {
            tokenize_characters(&x, &start).0
        };
        writeln!(out, "{}", show(&r)).unwrap();
    }
}
