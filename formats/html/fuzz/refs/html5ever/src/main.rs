//! html5ever's tokenizer as a reference tokenizer (see ../../README.md for the format of a line).
//! It gives its errors as sentences, so they are not compared.

use html5ever::tendril::StrTendril;
use html5ever::tokenizer::states::{RawKind, State};
use html5ever::tokenizer::{
    BufferQueue, StartTag, Tag, Token, TokenSink, TokenSinkResult, Tokenizer, TokenizerOpts,
};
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
