//! The parser, for comparing it with others. A line of the input is a context (or nothing), a tab, whether
//! scripting is on, a tab, and the text in hexadecimal digits of its UTF-8. The answer is the tree in the
//! format of the Web Platform Tests in such digits, its mode, the tree builder's errors, how many the
//! tokenizer had, and the size.

use pruvo_html::parse::parse;
use pruvo_html::tree_result::{ContextX, LimitsX, OptionsX, ParsedX};
use pruvo_html_spec::quirks::Quirks;
use pruvo_html_spec::tree::Namespace;
use std::io::BufRead;

#[path = "../tests/common/mod.rs"]
mod common;

fn main() {
    let max = std::env::args()
        .nth(1)
        .map(|x| x.parse().unwrap())
        .unwrap_or(usize::MAX);
    for l in std::io::stdin().lock().lines() {
        let l = l.unwrap();
        let f: Vec<&str> = l.split('\t').collect();
        let x: Vec<u8> = (0..f[2].len() / 2)
            .map(|i| u8::from_str_radix(&f[2][2 * i..2 * i + 2], 16).unwrap())
            .collect();
        let fragment = if f[0].is_empty() {
            None
        } else {
            let (namespace, name) = match f[0].split_once(' ') {
                Some(("svg", n)) => (Namespace::Svg, n),
                Some((_, n)) => (Namespace::MathMl, n),
                None => (Namespace::Html, f[0]),
            };
            Some(ContextX {
                namespace,
                name: name.chars().map(|c| c as u32).collect(),
                attributes: Vec::new(),
                in_form: false,
                quirks: Quirks::No,
            })
        };
        let options = OptionsX {
            scripting: f[1] == "1",
            fragment,
            limits: LimitsX {
                max_nesting: max,
                max_size: max,
            },
        };
        match parse(&x, &options).0 {
            ParsedX::Limit(l) => println!("{}", l.id()),
            ParsedX::Unsupported(u) => println!("{}", u.id()),
            ParsedX::Tree(t) => {
                let mut o = String::new();
                common::dump(&t, t.root, 0, &mut o);
                let e: Vec<String> = t
                    .tree_errors
                    .iter()
                    .map(|e| format!("{}/{}", e.place.id(), e.kind.id()))
                    .collect();
                let o: String = o
                    .trim_end_matches('\n')
                    .bytes()
                    .map(|b| format!("{b:02x}"))
                    .collect();
                println!(
                    "{o}\t{:?}\t{}\t{}\t{}",
                    t.quirks,
                    e.join(","),
                    t.errors.len(),
                    t.size
                );
            }
        }
    }
}
