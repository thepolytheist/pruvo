//! Text: the data, RCDATA, RAWTEXT and PLAINTEXT states, and where an RCDATA or RAWTEXT element ends
//! (§13.2.5.1 to §13.2.5.14 without the tags).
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

/// §13.2.5.1, "Data state".
pub open spec fn data(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0026 AMPERSAND (&)
        Some(0x26) => k.set_return_state(State::Data).switch(State::CharacterReference),
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => k.switch(State::TagOpen),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).emit_char(0),
        // EOF
        None => k.emit_eof(),
        // Anything else
        Some(c) => k.emit_char(c),
    }
}

/// §13.2.5.2, "RCDATA state".
pub open spec fn rcdata(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0026 AMPERSAND (&)
        Some(0x26) => k.set_return_state(State::Rcdata).switch(State::CharacterReference),
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => k.switch(State::RcdataLessThanSign),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).emit_char(0xFFFD),
        // EOF
        None => k.emit_eof(),
        // Anything else
        Some(c) => k.emit_char(c),
    }
}

/// §13.2.5.3, "RAWTEXT state".
pub open spec fn rawtext(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => k.switch(State::RawtextLessThanSign),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).emit_char(0xFFFD),
        // EOF
        None => k.emit_eof(),
        // Anything else
        Some(c) => k.emit_char(c),
    }
}

/// §13.2.5.5, "PLAINTEXT state".
pub open spec fn plaintext(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).emit_char(0xFFFD),
        // EOF
        None => k.emit_eof(),
        // Anything else
        Some(c) => k.emit_char(c),
    }
}

/// §13.2.5.9, "RCDATA less-than sign state".
pub open spec fn rcdata_less_than_sign(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002F SOLIDUS (/)
        Some(0x2F) => k.set_buffer(Seq::empty()).switch(State::RcdataEndTagOpen),
        // Anything else
        _ => k.emit_char(0x3C).reconsume(State::Rcdata),
    }
}

/// §13.2.5.10, "RCDATA end tag open state".
pub open spec fn rcdata_end_tag_open(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    end_tag_open_in(k, c, State::RcdataEndTagName, State::Rcdata)
}

/// §13.2.5.11, "RCDATA end tag name state".
pub open spec fn rcdata_end_tag_name(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    end_tag_name_in(k, c, State::Rcdata)
}

/// §13.2.5.12, "RAWTEXT less-than sign state".
pub open spec fn rawtext_less_than_sign(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002F SOLIDUS (/)
        Some(0x2F) => k.set_buffer(Seq::empty()).switch(State::RawtextEndTagOpen),
        // Anything else
        _ => k.emit_char(0x3C).reconsume(State::Rawtext),
    }
}

/// §13.2.5.13, "RAWTEXT end tag open state".
pub open spec fn rawtext_end_tag_open(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    end_tag_open_in(k, c, State::RawtextEndTagName, State::Rawtext)
}

/// §13.2.5.14, "RAWTEXT end tag name state".
pub open spec fn rawtext_end_tag_name(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    end_tag_name_in(k, c, State::Rawtext)
}

/// What the end tag open states of RCDATA, RAWTEXT, script data and escaped script data have in common:
/// `name` is the state for the tag's name, and `content` the state to go back to.
pub open spec fn end_tag_open_in(k: Tokenizer, c: Option<u32>, name: State, content: State) -> Tokenizer {
    match c {
        // ASCII alpha
        Some(c) if alpha(c) => k.create_end_tag().reconsume(name),
        // Anything else
        _ => k.emit_char(0x3C).emit_char(0x2F).reconsume(content),
    }
}

/// What the end tag name states of RCDATA, RAWTEXT, script data and escaped script data have in common:
/// `content` is the state to go back to. The standard sends an end tag that is not appropriate to
/// "anything else".
pub open spec fn end_tag_name_in(k: Tokenizer, c: Option<u32>, content: State) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) && k.appropriate_end_tag() => k.switch(State::BeforeAttributeName),
        // U+002F SOLIDUS (/)
        Some(0x2F) if k.appropriate_end_tag() => k.switch(State::SelfClosingStartTag),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) if k.appropriate_end_tag() => k.switch(State::Data).emit_current(),
        // ASCII upper alpha, ASCII lower alpha
        Some(c) if alpha(c) => k.append_tag_name(lowercase(c)).append_buffer(c),
        // Anything else
        _ => k.emit_char(0x3C).emit_char(0x2F).emit_chars(k.temporary_buffer).reconsume(content),
    }
}

} // verus!
