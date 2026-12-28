//! An accepted document written as libxml2 2.15.4's xmllint writes it with `--noent --dropdtd`
//! (decision 0025, item 4), from the tree decision 0023's C functions are copied from
//! (`pruvo_xml_ffi_core::tree`). The rules are xmllint's, observed and checked byte for byte by
//! `tests/xmllint.rs`:
//!
//! - The XML declaration: `version`, then `encoding` and `standalone` when the document's
//!   declaration has them, and a newline. Each node at the top level is followed by a newline.
//! - An element without children is written `<a/>`; its namespace declarations come before its
//!   attributes.
//! - In text, `&`, `<`, `>` and carriage return are escaped; in attribute values also `"`, tab
//!   and line feed. When the document declares no encoding, any character past ASCII in text or
//!   an attribute value is written as a hexadecimal character reference; names, comments and PIs
//!   are written as they are.
//! - A document that declares UTF-16 is written in UTF-16, little-endian, after a byte order
//!   mark; one that declares UTF-16LE or UTF-16BE in that byte order, without a mark; any other in
//!   UTF-8. Encoding names are compared without regard to case.

use pruvo_xml_ffi_core::tree::{Doc, Element, Node, NsRef};
use std::fmt::Write as _;

/// The bytes xmllint writes for `doc`.
pub fn document(doc: &Doc) -> Vec<u8> {
    let escape_non_ascii = doc.encoding.is_none();
    let mut out = String::new();
    out.push_str("<?xml version=\"");
    out.push_str(&doc.version);
    out.push('"');
    if let Some(e) = &doc.encoding {
        out.push_str(" encoding=\"");
        out.push_str(e);
        out.push('"');
    }
    match doc.standalone {
        1 => out.push_str(" standalone=\"yes\""),
        0 => out.push_str(" standalone=\"no\""),
        _ => {}
    }
    out.push_str("?>\n");
    for n in &doc.children {
        let mut w = Writer {
            out: &mut out,
            escape_non_ascii,
            scope: Vec::new(),
        };
        w.node(n);
        out.push('\n');
    }
    match doc.encoding.as_deref() {
        Some(e) if e.eq_ignore_ascii_case("UTF-16") => utf16(&out, false, true),
        Some(e) if e.eq_ignore_ascii_case("UTF-16LE") => utf16(&out, false, false),
        Some(e) if e.eq_ignore_ascii_case("UTF-16BE") => utf16(&out, true, false),
        _ => out.into_bytes(),
    }
}

/// `s` in UTF-16, big-endian or little-endian, after a byte order mark if `bom`.
fn utf16(s: &str, big_endian: bool, bom: bool) -> Vec<u8> {
    let mut v = Vec::with_capacity(2 * s.len() + 2);
    let mut unit = |u: u16| {
        v.extend_from_slice(&if big_endian {
            u.to_be_bytes()
        } else {
            u.to_le_bytes()
        })
    };
    if bom {
        unit(0xFEFF);
    }
    s.encode_utf16().for_each(unit);
    v
}

/// What is open while an element is written: each ancestor's namespace prefixes, innermost
/// last, so a name's [`NsRef`] finds its prefix.
struct Writer<'a> {
    out: &'a mut String,
    escape_non_ascii: bool,
    scope: Vec<Vec<Option<String>>>,
}

/// One step of the walk: a node to write, or an element to close.
enum Step<'n> {
    Node(&'n Node),
    Close(&'n Element),
}

impl Writer<'_> {
    /// Writes `n` and its descendants, with an explicit stack, so a deep tree cannot overflow
    /// the call stack.
    fn node(&mut self, n: &Node) {
        let mut stack = vec![Step::Node(n)];
        while let Some(step) = stack.pop() {
            match step {
                Step::Node(Node::Element(e)) => {
                    self.start(e);
                    if e.children.is_empty() {
                        self.out.push_str("/>");
                        self.scope.pop();
                    } else {
                        self.out.push('>');
                        stack.push(Step::Close(e));
                        stack.extend(e.children.iter().rev().map(Step::Node));
                    }
                }
                Step::Close(e) => {
                    self.out.push_str("</");
                    self.qname(e.ns, &e.name);
                    self.out.push('>');
                    self.scope.pop();
                }
                Step::Node(Node::Text(t)) => self.escaped(t, false),
                Step::Node(Node::Comment(c)) => {
                    self.out.push_str("<!--");
                    self.out.push_str(c);
                    self.out.push_str("-->");
                }
                Step::Node(Node::Pi(target, data)) => {
                    self.out.push_str("<?");
                    self.out.push_str(target);
                    if let Some(d) = data {
                        self.out.push(' ');
                        self.out.push_str(d);
                    }
                    self.out.push_str("?>");
                }
            }
        }
    }

    /// `<name`, the namespace declarations and the attributes; the element's declarations are
    /// pushed on the scope first, since its own name may use them.
    fn start(&mut self, e: &Element) {
        self.scope
            .push(e.ns_defs.iter().map(|d| d.prefix.clone()).collect());
        self.out.push('<');
        self.qname(e.ns, &e.name);
        for d in &e.ns_defs {
            self.out.push_str(" xmlns");
            if let Some(p) = &d.prefix {
                self.out.push(':');
                self.out.push_str(p);
            }
            self.out.push_str("=\"");
            self.escaped(&d.href, true);
            self.out.push('"');
        }
        for a in &e.attributes {
            self.out.push(' ');
            self.qname(a.ns, &a.name);
            self.out.push_str("=\"");
            self.escaped(&a.value, true);
            self.out.push('"');
        }
    }

    /// `prefix:local`, or `local` for a name in no namespace or in a default one.
    fn qname(&mut self, ns: Option<NsRef>, local: &str) {
        let prefix = match ns {
            None => None,
            Some(NsRef::Xml) => Some("xml"),
            Some(NsRef::Decl { up, index }) => self
                .scope
                .len()
                .checked_sub(up + 1)
                .and_then(|i| self.scope[i].get(index))
                .and_then(|p| p.as_deref()),
        };
        if let Some(p) = prefix {
            self.out.push_str(p);
            self.out.push(':');
        }
        self.out.push_str(local);
    }

    /// `s` with libxml2's escapes: text's, or an attribute value's when `attr`.
    fn escaped(&mut self, s: &str, attr: bool) {
        for c in s.chars() {
            match c {
                '&' => self.out.push_str("&amp;"),
                '<' => self.out.push_str("&lt;"),
                '>' => self.out.push_str("&gt;"),
                '\r' => self.out.push_str("&#13;"),
                '"' if attr => self.out.push_str("&quot;"),
                '\t' if attr => self.out.push_str("&#9;"),
                '\n' if attr => self.out.push_str("&#10;"),
                c if self.escape_non_ascii && !c.is_ascii() => {
                    let _ = write!(self.out, "&#x{:X};", u32::from(c));
                }
                c => self.out.push(c),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pruvo_xml_ffi_core::entry::parse_checked;
    use pruvo_xml_ffi_core::tree::build;
    use pruvo_xml_spec::expansion::DEFAULT_BUDGET;
    use pruvo_xml_spec::interp::outcome::OutcomeX;

    fn written(xml: &str, dtdattr: bool) -> String {
        let Ok(OutcomeX::Accepted(d)) = parse_checked(xml.as_bytes(), DEFAULT_BUDGET) else {
            panic!("not accepted: {xml}");
        };
        String::from_utf8(document(&build(&d, dtdattr).unwrap())).unwrap()
    }

    /// The outputs below are the pinned xmllint's, with `--noent --dropdtd`.
    #[test]
    fn escapes_without_a_declared_encoding() {
        assert_eq!(
            written("<a>\u{e9}&#xD;&#9;&#xA;\"'></a>", false),
            "<?xml version=\"1.0\"?>\n<a>&#xE9;&#13;\t\n\"'&gt;</a>\n"
        );
    }

    #[test]
    fn attribute_escapes_with_utf8() {
        assert_eq!(
            written(
                "<?xml version=\"1.0\" encoding=\"UTF-8\"?><a b=\"\u{e9}&#9;&#xA;&#xD;&lt;&gt;&quot;&apos;\">\u{e9}</a>",
                false
            ),
            "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<a b=\"\u{e9}&#9;&#10;&#13;&lt;&gt;&quot;'\">\u{e9}</a>\n"
        );
    }

    #[test]
    fn misc_and_standalone() {
        assert_eq!(
            written(
                "<?xml version=\"1.0\" standalone=\"yes\"?><!--c--><?p d?><a/><?q?>",
                false
            ),
            "<?xml version=\"1.0\" standalone=\"yes\"?>\n<!--c-->\n<?p d?>\n<a/>\n<?q?>\n"
        );
    }

    #[test]
    fn namespaces() {
        assert_eq!(
            written("<p:a xmlns:p='u' xmlns='v' p:x='1'><b/></p:a>", false),
            "<?xml version=\"1.0\"?>\n<p:a xmlns:p=\"u\" xmlns=\"v\" p:x=\"1\"><b/></p:a>\n"
        );
    }

    #[test]
    fn names_comments_and_pis_are_not_escaped() {
        assert_eq!(
            written(
                "<\u{e9} a='1'><!--\u{e9}--><?p\u{e9} d\u{e9}?>\u{e9}</\u{e9}>",
                false
            ),
            "<?xml version=\"1.0\"?>\n<\u{e9} a=\"1\"><!--\u{e9}--><?p\u{e9} d\u{e9}?>&#xE9;</\u{e9}>\n"
        );
    }

    #[test]
    fn defaulted_attributes_only_with_dtdattr() {
        let x = "<!DOCTYPE a [<!ATTLIST a d CDATA 'v'>]><a s='1'/>";
        assert_eq!(written(x, false), "<?xml version=\"1.0\"?>\n<a s=\"1\"/>\n");
        assert_eq!(
            written(x, true),
            "<?xml version=\"1.0\"?>\n<a s=\"1\" d=\"v\"/>\n"
        );
    }

    #[test]
    fn a_deep_tree() {
        let n = 50_000;
        let x = "<a>".repeat(n) + &"</a>".repeat(n);
        let Ok(OutcomeX::Accepted(d)) = parse_checked(x.as_bytes(), DEFAULT_BUDGET) else {
            panic!("a deep document is not accepted");
        };
        let w = document(&build(&d, false).unwrap());
        // `<a>` and `</a>` for each element but the innermost, `<a/>`, and the final newline.
        assert_eq!(
            w.len(),
            "<?xml version=\"1.0\"?>\n".len() + 7 * (n - 1) + 4 + 1
        );
    }
}
