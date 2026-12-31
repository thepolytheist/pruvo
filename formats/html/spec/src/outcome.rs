//! What a tokenizer must return, for any input (`formats/html/docs/0001-scope.md`, sections 3 and 4).

use crate::errors::Error;
#[cfg(verus_only)]
use crate::input::{decode, preprocess, utf16_mark};
use crate::tokenizer::Token;
#[cfg(verus_only)]
use crate::tokenizer::{State, Tokenizer};
#[cfg(verus_only)]
use crate::{comment, doctype, instruction, reference, script, tag, text};
#[cfg(verus_only)]
use pruvo_core::machine::{Next, Step, outcome};
use vstd::prelude::*;

verus! {

/// What the state of `t` does, on the input `x`: the 84 states of §13.2.5, in the standard's order.
/// Each consumes a character first, except the three that are given `t`.
pub open spec fn turn(x: Seq<u32>, t: Tokenizer) -> Tokenizer {
    let k = t.consume(x);
    let c = t.next(x);
    match t.state {
        State::Data => text::data(k, c),
        State::Rcdata => text::rcdata(k, c),
        State::Rawtext => text::rawtext(k, c),
        State::ScriptData => script::script_data(k, c),
        State::Plaintext => text::plaintext(k, c),
        State::TagOpen => tag::tag_open(k, c),
        State::EndTagOpen => tag::end_tag_open(k, c),
        State::TagName => tag::tag_name(k, c),
        State::RcdataLessThanSign => text::rcdata_less_than_sign(k, c),
        State::RcdataEndTagOpen => text::rcdata_end_tag_open(k, c),
        State::RcdataEndTagName => text::rcdata_end_tag_name(k, c),
        State::RawtextLessThanSign => text::rawtext_less_than_sign(k, c),
        State::RawtextEndTagOpen => text::rawtext_end_tag_open(k, c),
        State::RawtextEndTagName => text::rawtext_end_tag_name(k, c),
        State::ScriptDataLessThanSign => script::script_data_less_than_sign(k, c),
        State::ScriptDataEndTagOpen => script::script_data_end_tag_open(k, c),
        State::ScriptDataEndTagName => script::script_data_end_tag_name(k, c),
        State::ScriptDataEscapeStart => script::script_data_escape_start(k, c),
        State::ScriptDataEscapeStartDash => script::script_data_escape_start_dash(k, c),
        State::ScriptDataEscaped => script::script_data_escaped(k, c),
        State::ScriptDataEscapedDash => script::script_data_escaped_dash(k, c),
        State::ScriptDataEscapedDashDash => script::script_data_escaped_dash_dash(k, c),
        State::ScriptDataEscapedLessThanSign => script::script_data_escaped_less_than_sign(k, c),
        State::ScriptDataEscapedEndTagOpen => script::script_data_escaped_end_tag_open(k, c),
        State::ScriptDataEscapedEndTagName => script::script_data_escaped_end_tag_name(k, c),
        State::ScriptDataDoubleEscapeStart => script::script_data_double_escape_start(k, c),
        State::ScriptDataDoubleEscaped => script::script_data_double_escaped(k, c),
        State::ScriptDataDoubleEscapedDash => script::script_data_double_escaped_dash(k, c),
        State::ScriptDataDoubleEscapedDashDash => script::script_data_double_escaped_dash_dash(
            k,
            c,
        ),
        State::ScriptDataDoubleEscapedLessThanSign => script::script_data_double_escaped_less_than_sign(
            k,
            c,
        ),
        State::ScriptDataDoubleEscapeEnd => script::script_data_double_escape_end(k, c),
        State::BeforeAttributeName => tag::before_attribute_name(k, c),
        State::AttributeName => tag::attribute_name(k, c),
        State::AfterAttributeName => tag::after_attribute_name(k, c),
        State::BeforeAttributeValue => tag::before_attribute_value(k, c),
        State::AttributeValueDoubleQuoted => tag::attribute_value_double_quoted(k, c),
        State::AttributeValueSingleQuoted => tag::attribute_value_single_quoted(k, c),
        State::AttributeValueUnquoted => tag::attribute_value_unquoted(k, c),
        State::AfterAttributeValueQuoted => tag::after_attribute_value_quoted(k, c),
        State::SelfClosingStartTag => tag::self_closing_start_tag(k, c),
        State::BogusComment => comment::bogus_comment(k, c),
        State::MarkupDeclarationOpen => comment::markup_declaration_open(t, x),
        State::CommentStart => comment::comment_start(k, c),
        State::CommentStartDash => comment::comment_start_dash(k, c),
        State::Comment => comment::comment(k, c),
        State::CommentLessThanSign => comment::comment_less_than_sign(k, c),
        State::CommentLessThanSignBang => comment::comment_less_than_sign_bang(k, c),
        State::CommentLessThanSignBangDash => comment::comment_less_than_sign_bang_dash(k, c),
        State::CommentLessThanSignBangDashDash => comment::comment_less_than_sign_bang_dash_dash(
            k,
            c,
        ),
        State::CommentEndDash => comment::comment_end_dash(k, c),
        State::CommentEnd => comment::comment_end(k, c),
        State::CommentEndBang => comment::comment_end_bang(k, c),
        State::Doctype => doctype::doctype(k, c),
        State::BeforeDoctypeName => doctype::before_doctype_name(k, c),
        State::DoctypeName => doctype::doctype_name(k, c),
        State::AfterDoctypeName => doctype::after_doctype_name(k, c, x),
        State::AfterDoctypePublicKeyword => doctype::after_doctype_public_keyword(k, c),
        State::BeforeDoctypePublicIdentifier => doctype::before_doctype_public_identifier(k, c),
        State::DoctypePublicIdentifierDoubleQuoted => doctype::doctype_public_identifier_double_quoted(
            k,
            c,
        ),
        State::DoctypePublicIdentifierSingleQuoted => doctype::doctype_public_identifier_single_quoted(
            k,
            c,
        ),
        State::AfterDoctypePublicIdentifier => doctype::after_doctype_public_identifier(k, c),
        State::BetweenDoctypePublicAndSystemIdentifiers => doctype::between_doctype_public_and_system_identifiers(
            k,
            c,
        ),
        State::AfterDoctypeSystemKeyword => doctype::after_doctype_system_keyword(k, c),
        State::BeforeDoctypeSystemIdentifier => doctype::before_doctype_system_identifier(k, c),
        State::DoctypeSystemIdentifierDoubleQuoted => doctype::doctype_system_identifier_double_quoted(
            k,
            c,
        ),
        State::DoctypeSystemIdentifierSingleQuoted => doctype::doctype_system_identifier_single_quoted(
            k,
            c,
        ),
        State::AfterDoctypeSystemIdentifier => doctype::after_doctype_system_identifier(k, c),
        State::BogusDoctype => doctype::bogus_doctype(k, c),
        State::CdataSection => comment::cdata_section(k, c),
        State::CdataSectionBracket => comment::cdata_section_bracket(k, c),
        State::CdataSectionEnd => comment::cdata_section_end(k, c),
        State::ProcessingInstructionOpen => instruction::processing_instruction_open(k, c),
        State::ProcessingInstructionTarget => instruction::processing_instruction_target(k, c),
        State::AfterProcessingInstructionTarget => instruction::after_processing_instruction_target(
            k,
            c,
        ),
        State::ProcessingInstructionData => instruction::processing_instruction_data(k, c),
        State::ProcessingInstructionQuestionable => instruction::processing_instruction_questionable(
            k,
            c,
        ),
        State::CharacterReference => reference::character_reference(k, c),
        State::NamedCharacterReference => reference::named_character_reference(t, x),
        State::AmbiguousAmpersand => reference::ambiguous_ampersand(k, c),
        State::NumericCharacterReference => reference::numeric_character_reference(k, c),
        State::HexadecimalCharacterReferenceStart => reference::hexadecimal_character_reference_start(
            k,
            c,
        ),
        State::HexadecimalCharacterReference => reference::hexadecimal_character_reference(k, c),
        State::DecimalCharacterReference => reference::decimal_character_reference(k, c),
        State::NumericCharacterReferenceEnd => reference::numeric_character_reference_end(t),
    }
}

/// One step of the tokenizer on the input `x`. This is also the step that a tree builder will drive.
pub open spec fn tokenizer_step(x: Seq<u32>, t: Tokenizer) -> Next<Tokenizer, Tokenizer> {
    let u = turn(x, t);
    if u.broken {
        Next::Broken
    } else if u.emitted.len() > 0 && u.emitted.last() is EndOfFile {
        Next::Done(u)
    } else {
        Next::Go(u)
    }
}

/// The tokenizer running on `x` until it has emitted the end of the file.
pub open spec fn machine(x: Seq<u32>) -> Step<Tokenizer, Tokenizer> {
    |t: Tokenizer| tokenizer_step(x, t)
}

/// What the text is: the state that the tokenizer starts in. In a whole parse, the tree builder gives
/// one of these, by the element that the text is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Content {
    Data,
    Rcdata,
    Rawtext,
    ScriptData,
    Plaintext,
    CdataSection,
}

/// The state that reads `c`.
pub open spec fn content_state(c: Content) -> State {
    match c {
        Content::Data => State::Data,
        Content::Rcdata => State::Rcdata,
        Content::Rawtext => State::Rawtext,
        Content::ScriptData => State::ScriptData,
        Content::Plaintext => State::Plaintext,
        Content::CdataSection => State::CdataSection,
    }
}

/// Where the tokenizer starts.
pub struct Start {
    pub content: Content,
    /// The name of the last start tag, for which an end tag is appropriate.
    pub last_start_tag: Option<Seq<u32>>,
    /// The text is in an SVG or MathML element, where `<![CDATA[` starts a CDATA section.
    pub foreign: bool,
}

/// The tokenizer before its first step.
pub open spec fn initial(s: Start) -> Tokenizer {
    Tokenizer {
        state: content_state(s.content),
        pos: 0,
        checked: 0,
        return_state: State::Data,
        current: None,
        duplicate: false,
        last_start_tag: s.last_start_tag,
        temporary_buffer: Seq::empty(),
        character_reference_code: 0,
        foreign: s.foreign,
        emitted: Seq::empty(),
        errors: Seq::empty(),
        broken: false,
    }
}

/// Why an input is not read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unsupported {
    /// Bytes that start with the byte order mark of UTF-16.
    Encoding,
    /// A `<template for="…">` after a `<?marker …>` or a `<?start …>`, which might patch the tree.
    Patch,
    /// A `<selectedcontent>` in a `<select>`, which a browser fills with a copy of an option.
    SelectedContent,
}

impl Unsupported {
    pub fn id(self) -> &'static str {
        match self {
            Unsupported::Encoding => "OUT-OF-SCOPE-ENCODING",
            Unsupported::Patch => "OUT-OF-SCOPE-PATCH",
            Unsupported::SelectedContent => "OUT-OF-SCOPE-SELECTEDCONTENT",
        }
    }
}

/// The outcome of an input. HTML rejects nothing.
pub enum Outcome {
    /// The tokens, of which the last is the end of the file, and the errors, each in order.
    Tokens(Seq<Token>, Seq<Error>),
    Unsupported(Unsupported),
}

/// The outcome of the characters `x`. `None` would mean that the standard's algorithm never ends, or
/// asks for something that is not there. `interp::total` proves that this does not happen.
pub open spec fn spec_characters(x: Seq<u32>, s: Start) -> Option<Outcome> {
    match outcome(machine(preprocess(x)), initial(s)) {
        Some(t) => Some(Outcome::Tokens(t.emitted, t.errors)),
        None => None,
    }
}

/// The outcome of the bytes `x`, which the caller says are UTF-8.
pub open spec fn spec_bytes(x: Seq<u8>, s: Start) -> Option<Outcome> {
    if utf16_mark(x) {
        Some(Outcome::Unsupported(Unsupported::Encoding))
    } else {
        spec_characters(decode(x), s)
    }
}

} // verus!
