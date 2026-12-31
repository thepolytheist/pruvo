//! The verified tokenizer's driver for `formats/html/fuzz/`, whose README has the format of a line.

use pruvo_html::result::{OutcomeX, StartX, TagX, TokenX};
use pruvo_html::tokenize::tokenize_characters;
use pruvo_html_spec::outcome::Content;
use std::io::{BufRead, BufWriter, Write};

fn hex(s: &[u32]) -> String {
    let s: String = s.iter().map(|&c| char::from_u32(c).unwrap()).collect();
    s.bytes().map(|b| format!("{b:02x}")).collect()
}

fn optional(s: &Option<Vec<u32>>) -> String {
    s.as_ref().map_or("-".into(), |s| hex(s))
}

fn start_tag(t: &TagX) -> String {
    let attributes = t.attributes.iter();
    let attributes: String = attributes
        .map(|a| format!("{}={};", hex(&a.name), hex(&a.value)))
        .collect();
    format!(
        "s:{}:{}:{attributes},",
        hex(&t.name),
        u8::from(t.self_closing)
    )
}

fn token(t: &TokenX) -> String {
    match t {
        TokenX::Text(s) => format!("t:{},", hex(s)),
        TokenX::StartTag(t) => start_tag(t),
        TokenX::EndTag(t) => format!("e:{},", hex(&t.name)),
        TokenX::Comment(s) => format!("c:{},", hex(s)),
        TokenX::ProcessingInstruction { target, data } => {
            format!("p:{}:{},", hex(target), hex(data))
        }
        TokenX::Doctype(d) => format!(
            "d:{}:{}:{}:{},",
            optional(&d.name),
            optional(&d.public),
            optional(&d.system),
            u8::from(d.force_quirks)
        ),
        TokenX::EndOfFile => ".".into(),
    }
}

fn main() {
    let mut out = BufWriter::new(std::io::stdout().lock());
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split(' ').collect();
        let content = match f[0] {
            "data" => Content::Data,
            "rcdata" => Content::Rcdata,
            "rawtext" => Content::Rawtext,
            "script" => Content::ScriptData,
            "plaintext" => Content::Plaintext,
            "cdata" => Content::CdataSection,
            other => panic!("no such content: {other}"),
        };
        let characters = |s: &str| s.chars().map(u32::from).collect::<Vec<u32>>();
        let start = StartX {
            content,
            last_start_tag: (f[1] != "-").then(|| characters(f[1])),
            foreign: f[2] == "1",
        };
        let bytes: Vec<u8> = f[3]
            .as_bytes()
            .chunks(2)
            .map(|h| u8::from_str_radix(std::str::from_utf8(h).unwrap(), 16).unwrap())
            .collect();
        let text = characters(std::str::from_utf8(&bytes).unwrap());
        match tokenize_characters(&text, &start).0 {
            OutcomeX::Tokens(tokens, errors) => {
                let tokens: String = tokens.iter().map(token).collect();
                let errors: Vec<&str> = errors.iter().map(|e| e.id()).collect();
                let errors = if errors.is_empty() {
                    "-".into()
                } else {
                    errors.join(",")
                };
                writeln!(out, "{tokens} {errors}").unwrap();
            }
            OutcomeX::Unsupported(u) => writeln!(out, "{} -", u.id()).unwrap(),
        }
    }
}
