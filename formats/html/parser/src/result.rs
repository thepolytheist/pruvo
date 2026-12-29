//! What the tokenizer is given and returns, and the spec value each stands for.
//!
//! The views are trusted with the theorem statements: they say what "the same tokens" means.

use pruvo_html_spec::errors::Error;
#[cfg(verus_only)]
use pruvo_html_spec::outcome::Outcome;
#[cfg(verus_only)]
use pruvo_html_spec::outcome::Start;
use pruvo_html_spec::outcome::{Content, Unsupported};
#[cfg(verus_only)]
use pruvo_html_spec::tokenizer::{Attribute, Doctype, Tag, Token, characters};
use vstd::prelude::*;

verus! {

/// Where the tokenizer starts.
pub struct StartX {
    pub content: Content,
    /// The name of the last start tag. RCDATA, RAWTEXT and script data end only at its end tag.
    pub last_start_tag: Option<Vec<u32>>,
    /// The text is in an SVG or MathML element, where `<![CDATA[` starts a CDATA section.
    pub foreign: bool,
}

/// An attribute of a tag.
pub struct AttributeX {
    pub name: Vec<u32>,
    pub value: Vec<u32>,
}

/// A start or end tag.
pub struct TagX {
    pub name: Vec<u32>,
    pub self_closing: bool,
    /// Each name once, in the order of the text.
    pub attributes: Vec<AttributeX>,
}

/// A DOCTYPE. `None` is "missing", which is not the empty string.
pub struct DoctypeX {
    pub name: Option<Vec<u32>>,
    pub public: Option<Vec<u32>>,
    pub system: Option<Vec<u32>>,
    pub force_quirks: bool,
}

/// A token.
pub enum TokenX {
    Doctype(DoctypeX),
    StartTag(TagX),
    EndTag(TagX),
    Comment(Vec<u32>),
    ProcessingInstruction { target: Vec<u32>, data: Vec<u32> },
    /// A run of character tokens. Two runs may follow each other.
    Text(Vec<u32>),
    EndOfFile,
}

/// What the tokenizer returns.
pub enum OutcomeX {
    /// The tokens and the parse errors, each in order.
    Tokens(Vec<TokenX>, Vec<Error>),
    Unsupported(Unsupported),
}

/// The spec string `x` stands for, if there is one.
pub open spec fn string_view(x: Option<Vec<u32>>) -> Option<Seq<u32>> {
    match x {
        Some(s) => Some(s@),
        None => None,
    }
}

/// The spec's start that `x` stands for.
pub open spec fn start_view(x: StartX) -> Start {
    Start { content: x.content, last_start_tag: string_view(x.last_start_tag), foreign: x.foreign }
}

/// The spec tag `x` stands for.
pub open spec fn tag_view(x: TagX) -> Tag {
    Tag {
        name: x.name@,
        self_closing: x.self_closing,
        attributes: x.attributes@.map_values(
            |a: AttributeX| Attribute { name: a.name@, value: a.value@ },
        ),
    }
}

/// The spec tokens `x` stands for: one, except for text, which is one for each character.
pub open spec fn token_view(x: TokenX) -> Seq<Token> {
    match x {
        TokenX::Doctype(d) => seq![
            Token::Doctype(
                Doctype {
                    name: string_view(d.name),
                    public: string_view(d.public),
                    system: string_view(d.system),
                    force_quirks: d.force_quirks,
                },
            ),
        ],
        TokenX::StartTag(t) => seq![Token::StartTag(tag_view(t))],
        TokenX::EndTag(t) => seq![Token::EndTag(tag_view(t))],
        TokenX::Comment(s) => seq![Token::Comment(s@)],
        TokenX::ProcessingInstruction { target, data } => seq![
            Token::ProcessingInstruction { target: target@, data: data@ },
        ],
        TokenX::Text(s) => characters(s@),
        TokenX::EndOfFile => seq![Token::EndOfFile],
    }
}

/// The spec tokens of `xs`, in order.
pub open spec fn tokens_view(xs: Seq<TokenX>) -> Seq<Token>
    decreases xs.len(),
{
    if xs.len() == 0 {
        Seq::empty()
    } else {
        tokens_view(xs.drop_last()) + token_view(xs.last())
    }
}

/// The spec outcome `r` stands for.
pub open spec fn outcome_view(r: OutcomeX) -> Outcome {
    match r {
        OutcomeX::Tokens(ts, es) => Outcome::Tokens(tokens_view(ts@), es@),
        OutcomeX::Unsupported(u) => Outcome::Unsupported(u),
    }
}

} // verus!
