//! The parse errors of the tree builder. The standard names one of them,
//! `non-void-html-element-start-tag-with-trailing-solidus`. The others are "parse error" in its text, so
//! their names here are made of the insertion mode that the tree builder was in and what was wrong, for
//! example `in-table/unexpected-start-tag`.
//!
//! Like the tokenizer's ([`crate::errors`]), they have no position.

use crate::builder::Mode;
#[cfg(verus_only)]
use crate::tokenizer::Token;
use vstd::prelude::*;

verus! {

/// Where the tree builder was.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    /// In this insertion mode.
    Mode(Mode),
    /// In the rules for parsing tokens in foreign content.
    ForeignContent,
}

/// What was wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// The token should not come here.
    UnexpectedDoctype,
    UnexpectedStartTag,
    UnexpectedEndTag,
    UnexpectedComment,
    UnexpectedProcessingInstruction,
    UnexpectedCharacter,
    UnexpectedNullCharacter,
    UnexpectedEndOfFile,
    /// The DOCTYPE is not `<!DOCTYPE html>`, with or without `SYSTEM "about:legacy-compat"`.
    WrongDoctype,
    /// An element is still open that should have been closed before.
    ElementNotClosed,
    /// An `xmlns` or `xmlns:xlink` attribute has another value than it must.
    WrongNamespace,
    /// The one with a name.
    NonVoidHtmlElementStartTagWithTrailingSolidus,
}

/// A parse error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TreeError {
    pub place: Place,
    pub kind: Kind,
}

impl Kind {
    /// The token `t` should not come here.
    pub open spec fn of(t: Token) -> Kind {
        match t {
            Token::Doctype(_) => Kind::UnexpectedDoctype,
            Token::StartTag(_) => Kind::UnexpectedStartTag,
            Token::EndTag(_) => Kind::UnexpectedEndTag,
            Token::Comment(_) => Kind::UnexpectedComment,
            Token::ProcessingInstruction { .. } => Kind::UnexpectedProcessingInstruction,
            Token::Character(c) => if c == 0 {
                Kind::UnexpectedNullCharacter
            } else {
                Kind::UnexpectedCharacter
            },
            Token::EndOfFile => Kind::UnexpectedEndOfFile,
        }
    }

    /// The second part of the error's name.
    pub fn id(self) -> &'static str {
        match self {
            Kind::UnexpectedDoctype => "unexpected-doctype",
            Kind::UnexpectedStartTag => "unexpected-start-tag",
            Kind::UnexpectedEndTag => "unexpected-end-tag",
            Kind::UnexpectedComment => "unexpected-comment",
            Kind::UnexpectedProcessingInstruction => "unexpected-processing-instruction",
            Kind::UnexpectedCharacter => "unexpected-character",
            Kind::UnexpectedNullCharacter => "unexpected-null-character",
            Kind::UnexpectedEndOfFile => "unexpected-end-of-file",
            Kind::WrongDoctype => "wrong-doctype",
            Kind::ElementNotClosed => "element-not-closed",
            Kind::WrongNamespace => "wrong-namespace",
            Kind::NonVoidHtmlElementStartTagWithTrailingSolidus =>
            "non-void-html-element-start-tag-with-trailing-solidus",
        }
    }
}

impl Place {
    /// The first part of the error's name.
    pub fn id(self) -> &'static str {
        match self {
            Place::ForeignContent => "in-foreign-content",
            Place::Mode(m) => match m {
                Mode::Initial => "initial",
                Mode::BeforeHtml => "before-html",
                Mode::BeforeHead => "before-head",
                Mode::InHead => "in-head",
                Mode::InHeadNoscript => "in-head-noscript",
                Mode::AfterHead => "after-head",
                Mode::InBody => "in-body",
                Mode::Text => "text",
                Mode::InTable => "in-table",
                Mode::InTableText => "in-table-text",
                Mode::InCaption => "in-caption",
                Mode::InColumnGroup => "in-column-group",
                Mode::InTableBody => "in-table-body",
                Mode::InRow => "in-row",
                Mode::InCell => "in-cell",
                Mode::InTemplate => "in-template",
                Mode::AfterBody => "after-body",
                Mode::InFrameset => "in-frameset",
                Mode::AfterFrameset => "after-frameset",
                Mode::AfterAfterBody => "after-after-body",
                Mode::AfterAfterFrameset => "after-after-frameset",
            },
        }
    }
}

} // verus!
