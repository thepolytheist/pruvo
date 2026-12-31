//! A tree as the Web Platform Tests write one, for the tests and the example.

use pruvo_html::tree_result::{NodeDataX, TreeX};
use pruvo_html_spec::tree::{AttributeNamespace, Namespace};
use std::fmt::Write as _;

/// The characters as a string, with U+FFFD for a surrogate.
pub fn text(x: &[u32]) -> String {
    x.iter()
        .map(|c| char::from_u32(*c).unwrap_or('\u{FFFD}'))
        .collect()
}

/// The children of the node `n` in the format of the Web Platform Tests, at the depth `d`.
pub fn dump(t: &TreeX, n: usize, d: usize, o: &mut String) {
    for c in &t.nodes[n].children {
        let c = *c;
        let p = format!("| {}", "  ".repeat(d));
        let v = &t.nodes[c];
        assert!(v.parent == Some(n));
        match &v.data {
            NodeDataX::Element(e) => {
                let ns = match e.namespace {
                    Namespace::Html => "",
                    Namespace::Svg => "svg ",
                    Namespace::MathMl => "math ",
                };
                writeln!(o, "{p}<{ns}{}>", text(&e.name)).unwrap();
                let mut a: Vec<(String, String)> = e
                    .attributes
                    .iter()
                    .map(|a| {
                        (
                            match a.namespace {
                                AttributeNamespace::None => "",
                                AttributeNamespace::XLink => "xlink ",
                                AttributeNamespace::Xml => "xml ",
                                AttributeNamespace::Xmlns => "xmlns ",
                            }
                            .to_string()
                                + &text(&a.name),
                            text(&a.value),
                        )
                    })
                    .collect();
                a.sort_by_key(|x| x.0.encode_utf16().collect::<Vec<_>>());
                for (k, v) in a {
                    writeln!(o, "{p}  {k}=\"{v}\"").unwrap();
                }
                if let Some(f) = e.content {
                    writeln!(o, "{p}  content").unwrap();
                    dump(t, f, d + 2, o);
                }
            }
            NodeDataX::Text(x) => writeln!(o, "{p}\"{}\"", text(x)).unwrap(),
            NodeDataX::Comment(x) => writeln!(o, "{p}<!-- {} -->", text(x)).unwrap(),
            NodeDataX::ProcessingInstruction { target, data } => {
                writeln!(o, "{p}<?{} {}?>", text(target), text(data)).unwrap()
            }
            NodeDataX::Doctype {
                name,
                public,
                system,
            } => {
                let q = if public.len() + system.len() > 0 {
                    format!(" \"{}\" \"{}\"", text(public), text(system))
                } else {
                    String::new()
                };
                writeln!(o, "{p}<!DOCTYPE {}{q}>", text(name)).unwrap()
            }
            NodeDataX::Document | NodeDataX::Fragment { .. } => panic!(),
        }
        dump(t, c, d + 1, o);
    }
}
