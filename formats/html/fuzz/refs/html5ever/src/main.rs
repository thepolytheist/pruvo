//! html5ever as a reference tokenizer and parser (see ../../README.md for the format of a line).
//! It gives its errors as sentences, so they are not compared.

use html5ever::tendril::{StrTendril, TendrilSink};
use html5ever::tokenizer::states::{RawKind, State};
use html5ever::tokenizer::{
    BufferQueue, StartTag, Tag, Token, TokenSink, TokenSinkResult, Tokenizer, TokenizerOpts,
};
use html5ever::tree_builder::{QuirksMode, create_element};
use html5ever::driver::parse_fragment_for_element;
use html5ever::{LocalName, ParseOpts, QualName, expanded_name, local_name, ns, parse_document};
use markup5ever_rcdom::{Handle, NodeData, RcDom};
use std::cell::RefCell;
use std::fmt::Write as _;
use std::io::{BufRead, BufWriter, Write as _};

struct Sink {
    foreign: bool,
    out: RefCell<String>,
    text: RefCell<String>,
}

fn hex(s: &str) -> String {
    s.bytes().fold(String::new(), |mut o, b| {
        let _ = write!(o, "{b:02x}");
        o
    })
}

fn optional(s: &Option<StrTendril>) -> String {
    s.as_ref().map_or("-".into(), |s| hex(s))
}

fn tag(t: &Tag) -> String {
    if t.kind != StartTag {
        return format!("e:{}", hex(&t.name));
    }
    let mut s = format!("s:{}:{}:", hex(&t.name), u8::from(t.self_closing));
    for a in &t.attrs {
        let _ = write!(s, "{}={};", hex(&a.name.local), hex(&a.value));
    }
    s
}

impl Sink {
    fn token(&self, s: &str) {
        let text = self.text.take();
        let mut out = self.out.borrow_mut();
        if !text.is_empty() {
            let _ = write!(out, "t:{},", hex(&text));
        }
        out.push_str(s);
    }
}

impl TokenSink for Sink {
    type Handle = ();

    fn process_token(&self, token: Token, _line: u64) -> TokenSinkResult<()> {
        match token {
            Token::CharacterTokens(s) => self.text.borrow_mut().push_str(&s),
            Token::NullCharacterToken => self.text.borrow_mut().push('\0'),
            Token::TagToken(t) => self.token(&format!("{},", tag(&t))),
            Token::CommentToken(s) => self.token(&format!("c:{},", hex(&s))),
            Token::ProcessingInstructionToken(p) => {
                self.token(&format!("p:{}:{},", hex(&p.target), hex(&p.data)));
            }
            Token::DoctypeToken(d) => self.token(&format!(
                "d:{}:{}:{}:{},",
                optional(&d.name),
                optional(&d.public_id),
                optional(&d.system_id),
                u8::from(d.force_quirks)
            )),
            Token::EOFToken => self.token("."),
            Token::ParseError(_) => {}
        }
        TokenSinkResult::Continue
    }

    fn adjusted_current_node_present_but_not_in_html_namespace(&self) -> bool {
        self.foreign
    }
}

/// The children of `n` as the Web Platform Tests write them, at the depth `d`.
fn dump(n: &Handle, d: usize, o: &mut String) {
    for c in n.children.borrow().iter() {
        let p = format!("| {}", "  ".repeat(d));
        let _ = match &c.data {
            NodeData::Document => Ok(()),
            NodeData::Doctype {
                name,
                public_id,
                system_id,
            } if public_id.is_empty() && system_id.is_empty() => writeln!(o, "{p}<!DOCTYPE {name}>"),
            NodeData::Doctype {
                name,
                public_id,
                system_id,
            } => writeln!(o, "{p}<!DOCTYPE {name} \"{public_id}\" \"{system_id}\">"),
            NodeData::Text { contents } => writeln!(o, "{p}\"{}\"", contents.borrow()),
            NodeData::Comment { contents } => writeln!(o, "{p}<!-- {contents} -->"),
            NodeData::ProcessingInstruction { target, contents } => {
                writeln!(o, "{p}<?{target} {contents}?>")
            }
            NodeData::Element {
                name,
                attrs,
                template_contents,
                ..
            } => {
                let ns = if name.ns == ns!(svg) {
                    "svg "
                } else if name.ns == ns!(mathml) {
                    "math "
                } else {
                    ""
                };
                let _ = writeln!(o, "{p}<{ns}{}>", name.local);
                let mut all: Vec<(String, String)> = attrs
                    .borrow()
                    .iter()
                    .map(|a| {
                        let ns = if a.name.ns == ns!(xlink) {
                            "xlink "
                        } else if a.name.ns == ns!(xml) {
                            "xml "
                        } else if a.name.ns == ns!(xmlns) {
                            "xmlns "
                        } else {
                            ""
                        };
                        (format!("{ns}{}", a.name.local), a.value.to_string())
                    })
                    .collect();
                all.sort_by(|a, b| a.0.encode_utf16().cmp(b.0.encode_utf16()));
                for (name, value) in all {
                    let _ = writeln!(o, "{p}  {name}=\"{value}\"");
                }
                if let Some(content) = &*template_contents.borrow() {
                    let _ = writeln!(o, "{p}  content");
                    dump(content, d + 2, o);
                }
                Ok(())
            }
        };
        dump(c, d + 1, o);
    }
}

/// The tree of a document, or of the fragment that `context` gives, and the document's mode.
fn tree(context: &str, scripting: bool, input: &str) -> String {
    let mut options = ParseOpts::default();
    options.tree_builder.scripting_enabled = scripting;
    options.tokenizer.discard_bom = false;
    let mut out = String::new();
    let dom = match context.split_once(':') {
        None => {
            let dom = parse_document(RcDom::default(), options).one(input);
            dump(&dom.document, 0, &mut out);
            dom
        }
        Some((namespace, name)) => {
            let ns = match namespace {
                "svg" => ns!(svg),
                "math" => ns!(mathml),
                _ => ns!(html),
            };
            let name = QualName::new(None, ns, LocalName::from(name));
            let dom = RcDom::default();
            let is_form = name.expanded() == expanded_name!(html "form");
            let element = create_element(&dom, name, vec![]);
            let form = is_form.then(|| element.clone());
            let dom = parse_fragment_for_element(dom, options, element, scripting, form).one(input);
            dump(&dom.document.children.borrow()[0], 0, &mut out);
            dom
        }
    };
    let mode = match dom.quirks_mode.get() {
        QuirksMode::Quirks => "quirks",
        QuirksMode::LimitedQuirks => "limited",
        QuirksMode::NoQuirks => "no",
    };
    format!("{} {mode}", hex(&out))
}

fn main() {
    let mut out = BufWriter::new(std::io::stdout().lock());
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split(' ').collect();
        let bytes: Vec<u8> = f[3]
            .as_bytes()
            .chunks(2)
            .map(|h| u8::from_str_radix(std::str::from_utf8(h).unwrap(), 16).unwrap())
            .collect();
        if f[0] == "tree" {
            let input = std::str::from_utf8(&bytes).unwrap();
            writeln!(out, "{}", tree(f[1], f[2] == "1", input)).unwrap();
            continue;
        }
        let state = match f[0] {
            "data" => State::Data,
            "rcdata" => State::RawData(RawKind::Rcdata),
            "rawtext" => State::RawData(RawKind::Rawtext),
            "script" => State::RawData(RawKind::ScriptData),
            "plaintext" => State::Plaintext,
            "cdata" => State::CdataSection,
            other => panic!("no such content: {other}"),
        };
        let opts = TokenizerOpts {
            discard_bom: false,
            initial_state: Some(state),
            last_start_tag_name: (f[1] != "-").then(|| f[1].into()),
            ..Default::default()
        };
        let sink = Sink {
            foreign: f[2] == "1",
            out: RefCell::default(),
            text: RefCell::default(),
        };
        let input = BufferQueue::default();
        input.push_back(StrTendril::from(std::str::from_utf8(&bytes).unwrap()));
        let tokenizer = Tokenizer::new(sink, opts);
        while !input.is_empty() {
            let _ = tokenizer.feed(&input);
        }
        tokenizer.end();
        writeln!(out, "{} ?", tokenizer.sink.out.borrow()).unwrap();
    }
}
