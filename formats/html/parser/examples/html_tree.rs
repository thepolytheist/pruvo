//! The parser, for comparing it with others (`formats/html/fuzz/README.md` has the format of a line). After the
//! tree and its mode, the answer has the tree builder's errors. For a page that is out of scope it is the
//! outcome's ID.

use pruvo_html::parse::parse;
use pruvo_html::tree_result::{ContextX, LimitsX, OptionsX, ParsedX};
use pruvo_html_spec::quirks::Quirks;
use pruvo_html_spec::tree::Namespace;
use std::io::BufRead;

#[path = "../tests/common/mod.rs"]
mod common;

fn main() {
    for l in std::io::stdin().lock().lines() {
        let l = l.unwrap();
        let f: Vec<&str> = l.split(' ').collect();
        assert!(f[0] == "tree");
        // Decoding takes a byte order mark away. The others are given characters, and keep one.
        let mut x: Vec<u8> = b"\xEF\xBB\xBF".to_vec();
        x.extend(
            (0..f[3].len() / 2).map(|i| u8::from_str_radix(&f[3][2 * i..2 * i + 2], 16).unwrap()),
        );
        let fragment = f[1].split_once(':').map(|(namespace, name)| ContextX {
            namespace: match namespace {
                "svg" => Namespace::Svg,
                "math" => Namespace::MathMl,
                _ => Namespace::Html,
            },
            name: name.chars().map(|c| c as u32).collect(),
            attributes: Vec::new(),
            in_form: false,
            quirks: Quirks::No,
        });
        let options = OptionsX {
            scripting: f[2] == "1",
            fragment,
            limits: LimitsX {
                max_nesting: usize::MAX,
                max_size: usize::MAX,
            },
        };
        match parse(&x, &options).0 {
            ParsedX::Limit(l) => println!("{}", l.id()),
            ParsedX::Unsupported(u) => println!("{}", u.id()),
            ParsedX::Tree(t) => {
                let mut o = String::new();
                common::dump(&t, t.root, 0, &mut o);
                let o: String = o.bytes().map(|b| format!("{b:02x}")).collect();
                let e: Vec<String> = t
                    .tree_errors
                    .iter()
                    .map(|e| format!("{}/{}", e.place.id(), e.kind.id()))
                    .collect();
                let mode = match t.quirks {
                    Quirks::No => "no",
                    Quirks::Limited => "limited",
                    Quirks::Quirks => "quirks",
                };
                println!("{o} {mode} {}", e.join(","));
            }
        }
    }
}
