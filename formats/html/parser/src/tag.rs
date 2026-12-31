//! Tags and their attributes: `pruvo_html_spec::tag`.
//!
//! Each function is the spec's of the same name, phrase by phrase, on a [`Tok`]. `k` has consumed the next
//! input character, `c`.

use crate::chars::*;
use crate::tok::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use pruvo_html_spec::errors::Error;
#[cfg(verus_only)]
use pruvo_html_spec::tag as spec;
use pruvo_html_spec::tokenizer::State;
use vstd::prelude::*;

verus! {

/// §13.2.5.6, "Tag open state".
pub fn tag_open(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is TagOpen,
    ensures
        stepped(*old(k), *final(k), spec::tag_open(old(k).v(), c)),
{
    match c {
        // U+0021 EXCLAMATION MARK (!)
        Some(0x21) => {
            k.switch(State::MarkupDeclarationOpen);
        },
        // U+002F SOLIDUS (/)
        Some(0x2F) => {
            k.switch(State::EndTagOpen);
        },
        // ASCII alpha
        Some(c) if is_alpha(c) => {
            k.create_start_tag();
            k.reconsume(State::TagName);
        },
        // U+003F QUESTION MARK (?)
        Some(0x3F) => {
            k.clear_buffer();
            k.switch(State::ProcessingInstructionOpen);
        },
        // EOF
        None => {
            k.error(Error::EofBeforeTagName);
            k.emit_char(0x3C);
            k.emit_eof();
        },
        // Anything else
        _ => {
            k.error(Error::InvalidFirstCharacterOfTagName);
            k.emit_char(0x3C);
            k.reconsume(State::Data);
        },
    }
}

/// §13.2.5.7, "End tag open state".
pub fn end_tag_open(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is EndTagOpen,
    ensures
        stepped(*old(k), *final(k), spec::end_tag_open(old(k).v(), c)),
{
    match c {
        // ASCII alpha
        Some(c) if is_alpha(c) => {
            k.create_end_tag();
            k.reconsume(State::TagName);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.error(Error::MissingEndTagName);
            k.switch(State::Data);
        },
        // EOF
        None => {
            k.error(Error::EofBeforeTagName);
            k.emit_char(0x3C);
            k.emit_char(0x2F);
            k.emit_eof();
        },
        // Anything else
        _ => {
            k.error(Error::InvalidFirstCharacterOfTagName);
            k.create_empty_comment();
            k.reconsume(State::BogusComment);
        },
    }
}

/// §13.2.5.8, "Tag name state".
pub fn tag_name(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is TagName,
    ensures
        stepped(*old(k), *final(k), spec::tag_name(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
            k.switch(State::BeforeAttributeName);
        },
        // U+002F SOLIDUS (/)
        Some(0x2F) => {
            k.switch(State::SelfClosingStartTag);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.switch(State::Data);
            k.emit_current();
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.append_tag_name(0xFFFD);
        },
        // EOF
        None => {
            k.error(Error::EofInTag);
            k.emit_eof();
        },
        // ASCII upper alpha, and anything else
        Some(c) => {
            k.append_tag_name(to_lowercase(c));
        },
    }
}

/// §13.2.5.32, "Before attribute name state".
pub fn before_attribute_name(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is BeforeAttributeName,
    ensures
        stepped(*old(k), *final(k), spec::before_attribute_name(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
        },
        // U+002F SOLIDUS (/), U+003E GREATER-THAN SIGN (>), EOF
        Some(0x2F | 0x3E) | None => {
            k.reconsume(State::AfterAttributeName);
        },
        // U+003D EQUALS SIGN (=)
        Some(0x3D) => {
            k.error(Error::UnexpectedEqualsSignBeforeAttributeName);
            k.start_attribute(true);
            k.switch(State::AttributeName);
        },
        // Anything else
        _ => {
            k.start_attribute(false);
            k.reconsume(State::AttributeName);
        },
    }
}

/// §13.2.5.33, "Attribute name state".
///
/// The paragraph after the state's table, on leaving the state, is `leave_attribute_name`.
pub fn attribute_name(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is AttributeName,
    ensures
        stepped(*old(k), *final(k), spec::attribute_name(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
            k.leave_attribute_name();
            k.reconsume(State::AfterAttributeName);
        },
        // U+002F SOLIDUS (/), U+003E GREATER-THAN SIGN (>), EOF
        Some(0x2F | 0x3E) | None => {
            k.leave_attribute_name();
            k.reconsume(State::AfterAttributeName);
        },
        // U+003D EQUALS SIGN (=)
        Some(0x3D) => {
            k.leave_attribute_name();
            k.switch(State::BeforeAttributeValue);
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.append_attribute_name(0xFFFD);
        },
        // U+0022 QUOTATION MARK ("), U+0027 APOSTROPHE ('), U+003C LESS-THAN SIGN (<)
        Some(c) if c == 0x22 || c == 0x27 || c == 0x3C => {
            k.error(Error::UnexpectedCharacterInAttributeName);
            k.append_attribute_name(c);
        },
        // ASCII upper alpha, and anything else
        Some(c) => {
            k.append_attribute_name(to_lowercase(c));
        },
    }
}

/// §13.2.5.34, "After attribute name state".
pub fn after_attribute_name(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is AfterAttributeName,
    ensures
        stepped(*old(k), *final(k), spec::after_attribute_name(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
        },
        // U+002F SOLIDUS (/)
        Some(0x2F) => {
            k.switch(State::SelfClosingStartTag);
        },
        // U+003D EQUALS SIGN (=)
        Some(0x3D) => {
            k.switch(State::BeforeAttributeValue);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.switch(State::Data);
            k.emit_current();
        },
        // EOF
        None => {
            k.error(Error::EofInTag);
            k.emit_eof();
        },
        // Anything else
        _ => {
            k.start_attribute(false);
            k.reconsume(State::AttributeName);
        },
    }
}

/// §13.2.5.35, "Before attribute value state".
pub fn before_attribute_value(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is BeforeAttributeValue,
    ensures
        stepped(*old(k), *final(k), spec::before_attribute_value(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
        },
        // U+0022 QUOTATION MARK (")
        Some(0x22) => {
            k.switch(State::AttributeValueDoubleQuoted);
        },
        // U+0027 APOSTROPHE (')
        Some(0x27) => {
            k.switch(State::AttributeValueSingleQuoted);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.error(Error::MissingAttributeValue);
            k.switch(State::Data);
            k.emit_current();
        },
        // Anything else
        _ => {
            k.reconsume(State::AttributeValueUnquoted);
        },
    }
}

/// §13.2.5.36, "Attribute value (double-quoted) state".
pub fn attribute_value_double_quoted(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is AttributeValueDoubleQuoted,
    ensures
        stepped(*old(k), *final(k), spec::attribute_value_double_quoted(old(k).v(), c)),
{
    match c {
        // U+0022 QUOTATION MARK (")
        Some(0x22) => {
            k.switch(State::AfterAttributeValueQuoted);
        },
        // U+0026 AMPERSAND (&)
        Some(0x26) => {
            k.set_return_state(State::AttributeValueDoubleQuoted);
            k.switch(State::CharacterReference);
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.append_value(0xFFFD);
        },
        // EOF
        None => {
            k.error(Error::EofInTag);
            k.emit_eof();
        },
        // Anything else
        Some(c) => {
            k.append_value(c);
        },
    }
}

/// §13.2.5.37, "Attribute value (single-quoted) state".
pub fn attribute_value_single_quoted(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is AttributeValueSingleQuoted,
    ensures
        stepped(*old(k), *final(k), spec::attribute_value_single_quoted(old(k).v(), c)),
{
    match c {
        // U+0027 APOSTROPHE (')
        Some(0x27) => {
            k.switch(State::AfterAttributeValueQuoted);
        },
        // U+0026 AMPERSAND (&)
        Some(0x26) => {
            k.set_return_state(State::AttributeValueSingleQuoted);
            k.switch(State::CharacterReference);
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.append_value(0xFFFD);
        },
        // EOF
        None => {
            k.error(Error::EofInTag);
            k.emit_eof();
        },
        // Anything else
        Some(c) => {
            k.append_value(c);
        },
    }
}

/// §13.2.5.38, "Attribute value (unquoted) state".
pub fn attribute_value_unquoted(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is AttributeValueUnquoted,
    ensures
        stepped(*old(k), *final(k), spec::attribute_value_unquoted(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
            k.switch(State::BeforeAttributeName);
        },
        // U+0026 AMPERSAND (&)
        Some(0x26) => {
            k.set_return_state(State::AttributeValueUnquoted);
            k.switch(State::CharacterReference);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.switch(State::Data);
            k.emit_current();
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.append_value(0xFFFD);
        },
        // U+0022 QUOTATION MARK ("), U+0027 APOSTROPHE ('), U+003C LESS-THAN SIGN (<),
        // U+003D EQUALS SIGN (=), U+0060 GRAVE ACCENT (`)
        Some(c) if c == 0x22 || c == 0x27 || c == 0x3C || c == 0x3D || c == 0x60 => {
            k.error(Error::UnexpectedCharacterInUnquotedAttributeValue);
            k.append_value(c);
        },
        // EOF
        None => {
            k.error(Error::EofInTag);
            k.emit_eof();
        },
        // Anything else
        Some(c) => {
            k.append_value(c);
        },
    }
}

/// §13.2.5.39, "After attribute value (quoted) state".
pub fn after_attribute_value_quoted(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is AfterAttributeValueQuoted,
    ensures
        stepped(*old(k), *final(k), spec::after_attribute_value_quoted(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
            k.switch(State::BeforeAttributeName);
        },
        // U+002F SOLIDUS (/)
        Some(0x2F) => {
            k.switch(State::SelfClosingStartTag);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.switch(State::Data);
            k.emit_current();
        },
        // EOF
        None => {
            k.error(Error::EofInTag);
            k.emit_eof();
        },
        // Anything else
        _ => {
            k.error(Error::MissingWhitespaceBetweenAttributes);
            k.reconsume(State::BeforeAttributeName);
        },
    }
}

/// §13.2.5.40, "Self-closing start tag state".
pub fn self_closing_start_tag(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is SelfClosingStartTag,
    ensures
        stepped(*old(k), *final(k), spec::self_closing_start_tag(old(k).v(), c)),
{
    match c {
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.set_self_closing();
            k.switch(State::Data);
            k.emit_current();
        },
        // EOF
        None => {
            k.error(Error::EofInTag);
            k.emit_eof();
        },
        // Anything else
        _ => {
            k.error(Error::UnexpectedSolidusInTag);
            k.reconsume(State::BeforeAttributeName);
        },
    }
}

} // verus!
