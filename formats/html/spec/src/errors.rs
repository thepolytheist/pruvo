//! The parse errors of the tokenizer and of the input stream (§13.2.2), by the names the standard gives
//! them. It names 52. The one that is missing here,
//! `non-void-html-element-start-tag-with-trailing-solidus`, is the tree builder's.
//!
//! The standard gives an error no position, so these have none.

use vstd::prelude::*;

verus! {

/// A parse error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    AbruptClosingOfEmptyComment,
    AbruptDoctypePublicIdentifier,
    AbruptDoctypeSystemIdentifier,
    AbsenceOfDigitsInNumericCharacterReference,
    CdataInHtmlContent,
    CharacterReferenceOutsideUnicodeRange,
    ControlCharacterInInputStream,
    ControlCharacterReference,
    DisallowedProcessingInstructionTarget,
    DuplicateAttribute,
    EndTagWithAttributes,
    EndTagWithTrailingSolidus,
    EofBeforeTagName,
    EofInCdata,
    EofInComment,
    EofInDoctype,
    EofInProcessingInstruction,
    EofInScriptHtmlCommentLikeText,
    EofInTag,
    IncorrectlyClosedComment,
    IncorrectlyOpenedComment,
    InvalidCharacterSequenceAfterDoctypeName,
    InvalidFirstCharacterOfProcessingInstructionTarget,
    InvalidFirstCharacterOfTagName,
    InvalidProcessingInstructionTarget,
    MissingAttributeValue,
    MissingDoctypeName,
    MissingDoctypePublicIdentifier,
    MissingDoctypeSystemIdentifier,
    MissingEndTagName,
    MissingQuoteBeforeDoctypePublicIdentifier,
    MissingQuoteBeforeDoctypeSystemIdentifier,
    MissingSemicolonAfterCharacterReference,
    MissingWhitespaceAfterDoctypePublicKeyword,
    MissingWhitespaceAfterDoctypeSystemKeyword,
    MissingWhitespaceBeforeDoctypeName,
    MissingWhitespaceBetweenAttributes,
    MissingWhitespaceBetweenDoctypePublicAndSystemIdentifiers,
    NestedComment,
    NoncharacterCharacterReference,
    NoncharacterInInputStream,
    NullCharacterReference,
    SurrogateCharacterReference,
    SurrogateInInputStream,
    UnexpectedCharacterAfterDoctypeSystemIdentifier,
    UnexpectedCharacterInAttributeName,
    UnexpectedCharacterInUnquotedAttributeValue,
    UnexpectedEqualsSignBeforeAttributeName,
    UnexpectedNullCharacter,
    UnexpectedSolidusInTag,
    UnknownNamedCharacterReference,
}

impl Error {
    /// The standard's name.
    pub fn id(self) -> &'static str {
        match self {
            Error::AbruptClosingOfEmptyComment => "abrupt-closing-of-empty-comment",
            Error::AbruptDoctypePublicIdentifier => "abrupt-doctype-public-identifier",
            Error::AbruptDoctypeSystemIdentifier => "abrupt-doctype-system-identifier",
            Error::AbsenceOfDigitsInNumericCharacterReference => {
                "absence-of-digits-in-numeric-character-reference"
            }
            Error::CdataInHtmlContent => "cdata-in-html-content",
            Error::CharacterReferenceOutsideUnicodeRange => {
                "character-reference-outside-unicode-range"
            }
            Error::ControlCharacterInInputStream => "control-character-in-input-stream",
            Error::ControlCharacterReference => "control-character-reference",
            Error::DisallowedProcessingInstructionTarget => {
                "disallowed-processing-instruction-target"
            }
            Error::DuplicateAttribute => "duplicate-attribute",
            Error::EndTagWithAttributes => "end-tag-with-attributes",
            Error::EndTagWithTrailingSolidus => "end-tag-with-trailing-solidus",
            Error::EofBeforeTagName => "eof-before-tag-name",
            Error::EofInCdata => "eof-in-cdata",
            Error::EofInComment => "eof-in-comment",
            Error::EofInDoctype => "eof-in-doctype",
            Error::EofInProcessingInstruction => "eof-in-processing-instruction",
            Error::EofInScriptHtmlCommentLikeText => "eof-in-script-html-comment-like-text",
            Error::EofInTag => "eof-in-tag",
            Error::IncorrectlyClosedComment => "incorrectly-closed-comment",
            Error::IncorrectlyOpenedComment => "incorrectly-opened-comment",
            Error::InvalidCharacterSequenceAfterDoctypeName => {
                "invalid-character-sequence-after-doctype-name"
            }
            Error::InvalidFirstCharacterOfProcessingInstructionTarget => {
                "invalid-first-character-of-processing-instruction-target"
            }
            Error::InvalidFirstCharacterOfTagName => "invalid-first-character-of-tag-name",
            Error::InvalidProcessingInstructionTarget => "invalid-processing-instruction-target",
            Error::MissingAttributeValue => "missing-attribute-value",
            Error::MissingDoctypeName => "missing-doctype-name",
            Error::MissingDoctypePublicIdentifier => "missing-doctype-public-identifier",
            Error::MissingDoctypeSystemIdentifier => "missing-doctype-system-identifier",
            Error::MissingEndTagName => "missing-end-tag-name",
            Error::MissingQuoteBeforeDoctypePublicIdentifier => {
                "missing-quote-before-doctype-public-identifier"
            }
            Error::MissingQuoteBeforeDoctypeSystemIdentifier => {
                "missing-quote-before-doctype-system-identifier"
            }
            Error::MissingSemicolonAfterCharacterReference => {
                "missing-semicolon-after-character-reference"
            }
            Error::MissingWhitespaceAfterDoctypePublicKeyword => {
                "missing-whitespace-after-doctype-public-keyword"
            }
            Error::MissingWhitespaceAfterDoctypeSystemKeyword => {
                "missing-whitespace-after-doctype-system-keyword"
            }
            Error::MissingWhitespaceBeforeDoctypeName => "missing-whitespace-before-doctype-name",
            Error::MissingWhitespaceBetweenAttributes => "missing-whitespace-between-attributes",
            Error::MissingWhitespaceBetweenDoctypePublicAndSystemIdentifiers => {
                "missing-whitespace-between-doctype-public-and-system-identifiers"
            }
            Error::NestedComment => "nested-comment",
            Error::NoncharacterCharacterReference => "noncharacter-character-reference",
            Error::NoncharacterInInputStream => "noncharacter-in-input-stream",
            Error::NullCharacterReference => "null-character-reference",
            Error::SurrogateCharacterReference => "surrogate-character-reference",
            Error::SurrogateInInputStream => "surrogate-in-input-stream",
            Error::UnexpectedCharacterAfterDoctypeSystemIdentifier => {
                "unexpected-character-after-doctype-system-identifier"
            }
            Error::UnexpectedCharacterInAttributeName => "unexpected-character-in-attribute-name",
            Error::UnexpectedCharacterInUnquotedAttributeValue => {
                "unexpected-character-in-unquoted-attribute-value"
            }
            Error::UnexpectedEqualsSignBeforeAttributeName => {
                "unexpected-equals-sign-before-attribute-name"
            }
            Error::UnexpectedNullCharacter => "unexpected-null-character",
            Error::UnexpectedSolidusInTag => "unexpected-solidus-in-tag",
            Error::UnknownNamedCharacterReference => "unknown-named-character-reference",
        }
    }
}

} // verus!
