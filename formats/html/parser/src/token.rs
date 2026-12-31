//! A token as the tree builder takes it: one, where the tokenizer may give a run of characters.

#[cfg(verus_only)]
use crate::result::tag_view;
use crate::result::{DoctypeX, TagX};
#[cfg(verus_only)]
use crate::tok::doctype_view;
#[cfg(verus_only)]
use pruvo_html_spec::tokenizer::Token;
use pruvo_html_spec::tree_errors::Kind;
use vstd::prelude::*;

verus! {

pub enum TokX {
    Doctype(DoctypeX),
    StartTag(TagX),
    EndTag(TagX),
    Comment(Vec<u32>),
    ProcessingInstruction { target: Vec<u32>, data: Vec<u32> },
    Character(u32),
    EndOfFile,
}

impl TokX {
    /// The spec token that this one stands for.
    pub open spec fn v(self) -> Token {
        match self {
            TokX::Doctype(d) => Token::Doctype(doctype_view(d)),
            TokX::StartTag(t) => Token::StartTag(tag_view(t)),
            TokX::EndTag(t) => Token::EndTag(tag_view(t)),
            TokX::Comment(s) => Token::Comment(s@),
            TokX::ProcessingInstruction { target, data } => Token::ProcessingInstruction { target: target@, data: data@ },
            TokX::Character(c) => Token::Character(c),
            TokX::EndOfFile => Token::EndOfFile,
        }
    }

    /// The error of a token that is not expected.
    pub fn kind(&self) -> (k: Kind)
        ensures
            k == Kind::of(self.v()),
    {
        match self {
            TokX::Doctype(_) => Kind::UnexpectedDoctype,
            TokX::StartTag(_) => Kind::UnexpectedStartTag,
            TokX::EndTag(_) => Kind::UnexpectedEndTag,
            TokX::Comment(_) => Kind::UnexpectedComment,
            TokX::ProcessingInstruction { .. } => Kind::UnexpectedProcessingInstruction,
            TokX::Character(c) => if *c == 0 {
                Kind::UnexpectedNullCharacter
            } else {
                Kind::UnexpectedCharacter
            },
            TokX::EndOfFile => Kind::UnexpectedEndOfFile,
        }
    }
}

} // verus!
