//! Tags and their attributes (§13.2.5.6 to §13.2.5.8 and §13.2.5.32 to §13.2.5.40).
//!
//! In every state, `k` is the tokenizer once it has consumed the next input character, and `c` is that
//! character: "the current input character". Each case is headed by the characters it is for.

#[cfg(verus_only)]
use crate::chars::*;
#[cfg(verus_only)]
use crate::errors::Error;
#[cfg(verus_only)]
use crate::tokenizer::*;
use vstd::prelude::*;

verus! {

/// §13.2.5.6, "Tag open state".
pub open spec fn tag_open(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0021 EXCLAMATION MARK (!)
        Some(0x21) => k.switch(State::MarkupDeclarationOpen),
        // U+002F SOLIDUS (/)
        Some(0x2F) => k.switch(State::EndTagOpen),
        // ASCII alpha
        Some(c) if alpha(c) => k.create_start_tag().reconsume(State::TagName),
        // U+003F QUESTION MARK (?)
        Some(0x3F) => k.set_buffer(Seq::empty()).switch(State::ProcessingInstructionOpen),
        // EOF
        None => k.error(Error::EofBeforeTagName).emit_char(0x3C).emit_eof(),
        // Anything else
        _ => k.error(Error::InvalidFirstCharacterOfTagName).emit_char(0x3C).reconsume(State::Data),
    }
}

/// §13.2.5.7, "End tag open state".
pub open spec fn end_tag_open(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // ASCII alpha
        Some(c) if alpha(c) => k.create_end_tag().reconsume(State::TagName),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.error(Error::MissingEndTagName).switch(State::Data),
        // EOF
        None => k.error(Error::EofBeforeTagName).emit_char(0x3C).emit_char(0x2F).emit_eof(),
        // Anything else
        _ => k.error(Error::InvalidFirstCharacterOfTagName).create_comment(Seq::empty()).reconsume(
            State::BogusComment,
        ),
    }
}

/// §13.2.5.8, "Tag name state".
pub open spec fn tag_name(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k.switch(State::BeforeAttributeName),
        // U+002F SOLIDUS (/)
        Some(0x2F) => k.switch(State::SelfClosingStartTag),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.switch(State::Data).emit_current(),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).append_tag_name(0xFFFD),
        // EOF
        None => k.error(Error::EofInTag).emit_eof(),
        // ASCII upper alpha, and anything else
        Some(c) => k.append_tag_name(lowercase(c)),
    }
}

/// §13.2.5.32, "Before attribute name state".
pub open spec fn before_attribute_name(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k,
        // U+002F SOLIDUS (/), U+003E GREATER-THAN SIGN (>), EOF
        Some(0x2F | 0x3E) | None => k.reconsume(State::AfterAttributeName),
        // U+003D EQUALS SIGN (=)
        Some(0x3D) => k.error(Error::UnexpectedEqualsSignBeforeAttributeName).start_attribute(
            seq![0x3D],
        ).switch(State::AttributeName),
        // Anything else
        _ => k.start_attribute(Seq::empty()).reconsume(State::AttributeName),
    }
}

/// §13.2.5.33, "Attribute name state".
///
/// The paragraph after the state's table, on leaving the state, is `leave_attribute_name`.
pub open spec fn attribute_name(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k.leave_attribute_name().reconsume(
            State::AfterAttributeName,
        ),
        // U+002F SOLIDUS (/), U+003E GREATER-THAN SIGN (>), EOF
        Some(0x2F | 0x3E) | None => k.leave_attribute_name().reconsume(State::AfterAttributeName),
        // U+003D EQUALS SIGN (=)
        Some(0x3D) => k.leave_attribute_name().switch(State::BeforeAttributeValue),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).append_attribute_name(0xFFFD),
        // U+0022 QUOTATION MARK ("), U+0027 APOSTROPHE ('), U+003C LESS-THAN SIGN (<)
        Some(c) if c == 0x22 || c == 0x27 || c == 0x3C => k.error(
            Error::UnexpectedCharacterInAttributeName,
        ).append_attribute_name(c),
        // ASCII upper alpha, and anything else
        Some(c) => k.append_attribute_name(lowercase(c)),
    }
}

/// §13.2.5.34, "After attribute name state".
pub open spec fn after_attribute_name(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k,
        // U+002F SOLIDUS (/)
        Some(0x2F) => k.switch(State::SelfClosingStartTag),
        // U+003D EQUALS SIGN (=)
        Some(0x3D) => k.switch(State::BeforeAttributeValue),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.switch(State::Data).emit_current(),
        // EOF
        None => k.error(Error::EofInTag).emit_eof(),
        // Anything else
        _ => k.start_attribute(Seq::empty()).reconsume(State::AttributeName),
    }
}

/// §13.2.5.35, "Before attribute value state".
pub open spec fn before_attribute_value(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k,
        // U+0022 QUOTATION MARK (")
        Some(0x22) => k.switch(State::AttributeValueDoubleQuoted),
        // U+0027 APOSTROPHE (')
        Some(0x27) => k.switch(State::AttributeValueSingleQuoted),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.error(Error::MissingAttributeValue).switch(State::Data).emit_current(),
        // Anything else
        _ => k.reconsume(State::AttributeValueUnquoted),
    }
}

/// §13.2.5.36, "Attribute value (double-quoted) state".
pub open spec fn attribute_value_double_quoted(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0022 QUOTATION MARK (")
        Some(0x22) => k.switch(State::AfterAttributeValueQuoted),
        // U+0026 AMPERSAND (&)
        Some(0x26) => k.set_return_state(State::AttributeValueDoubleQuoted).switch(
            State::CharacterReference,
        ),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).append_attribute_value(seq![0xFFFD]),
        // EOF
        None => k.error(Error::EofInTag).emit_eof(),
        // Anything else
        Some(c) => k.append_attribute_value(seq![c]),
    }
}

/// §13.2.5.37, "Attribute value (single-quoted) state".
pub open spec fn attribute_value_single_quoted(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0027 APOSTROPHE (')
        Some(0x27) => k.switch(State::AfterAttributeValueQuoted),
        // U+0026 AMPERSAND (&)
        Some(0x26) => k.set_return_state(State::AttributeValueSingleQuoted).switch(
            State::CharacterReference,
        ),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).append_attribute_value(seq![0xFFFD]),
        // EOF
        None => k.error(Error::EofInTag).emit_eof(),
        // Anything else
        Some(c) => k.append_attribute_value(seq![c]),
    }
}

/// §13.2.5.38, "Attribute value (unquoted) state".
pub open spec fn attribute_value_unquoted(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k.switch(State::BeforeAttributeName),
        // U+0026 AMPERSAND (&)
        Some(0x26) => k.set_return_state(State::AttributeValueUnquoted).switch(
            State::CharacterReference,
        ),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.switch(State::Data).emit_current(),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).append_attribute_value(seq![0xFFFD]),
        // U+0022 QUOTATION MARK ("), U+0027 APOSTROPHE ('), U+003C LESS-THAN SIGN (<),
        // U+003D EQUALS SIGN (=), U+0060 GRAVE ACCENT (`)
        Some(c) if c == 0x22 || c == 0x27 || c == 0x3C || c == 0x3D || c == 0x60 => k.error(
            Error::UnexpectedCharacterInUnquotedAttributeValue,
        ).append_attribute_value(seq![c]),
        // EOF
        None => k.error(Error::EofInTag).emit_eof(),
        // Anything else
        Some(c) => k.append_attribute_value(seq![c]),
    }
}

/// §13.2.5.39, "After attribute value (quoted) state".
pub open spec fn after_attribute_value_quoted(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k.switch(State::BeforeAttributeName),
        // U+002F SOLIDUS (/)
        Some(0x2F) => k.switch(State::SelfClosingStartTag),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.switch(State::Data).emit_current(),
        // EOF
        None => k.error(Error::EofInTag).emit_eof(),
        // Anything else
        _ => k.error(Error::MissingWhitespaceBetweenAttributes).reconsume(State::BeforeAttributeName),
    }
}

/// §13.2.5.40, "Self-closing start tag state".
pub open spec fn self_closing_start_tag(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.set_self_closing().switch(State::Data).emit_current(),
        // EOF
        None => k.error(Error::EofInTag).emit_eof(),
        // Anything else
        _ => k.error(Error::UnexpectedSolidusInTag).reconsume(State::BeforeAttributeName),
    }
}

} // verus!
