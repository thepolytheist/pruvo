//! Script data (§13.2.5.4 and §13.2.5.15 to §13.2.5.31).
//!
//! In every state, `k` is the tokenizer once it has consumed the next input character, and `c` is that
//! character: "the current input character". Each case is headed by the characters it is for.

#[cfg(verus_only)]
use crate::chars::*;
#[cfg(verus_only)]
use crate::errors::Error;
#[cfg(verus_only)]
use crate::text::{end_tag_name_in, end_tag_open_in};
#[cfg(verus_only)]
use crate::tokenizer::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// §13.2.5.4, "Script data state".
pub open spec fn script_data(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => k.switch(State::ScriptDataLessThanSign),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).emit_char(0xFFFD),
        // EOF
        None => k.emit_eof(),
        // Anything else
        Some(c) => k.emit_char(c),
    }
}

/// §13.2.5.15, "Script data less-than sign state".
pub open spec fn script_data_less_than_sign(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002F SOLIDUS (/)
        Some(0x2F) => k.set_buffer(Seq::empty()).switch(State::ScriptDataEndTagOpen),
        // U+0021 EXCLAMATION MARK (!)
        Some(0x21) => k.switch(State::ScriptDataEscapeStart).emit_char(0x3C).emit_char(0x21),
        // Anything else
        _ => k.emit_char(0x3C).reconsume(State::ScriptData),
    }
}

/// §13.2.5.16, "Script data end tag open state".
pub open spec fn script_data_end_tag_open(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    end_tag_open_in(k, c, State::ScriptDataEndTagName, State::ScriptData)
}

/// §13.2.5.17, "Script data end tag name state".
pub open spec fn script_data_end_tag_name(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    end_tag_name_in(k, c, State::ScriptData)
}

/// §13.2.5.18, "Script data escape start state".
pub open spec fn script_data_escape_start(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => k.switch(State::ScriptDataEscapeStartDash).emit_char(0x2D),
        // Anything else
        _ => k.reconsume(State::ScriptData),
    }
}

/// §13.2.5.19, "Script data escape start dash state".
pub open spec fn script_data_escape_start_dash(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => k.switch(State::ScriptDataEscapedDashDash).emit_char(0x2D),
        // Anything else
        _ => k.reconsume(State::ScriptData),
    }
}

/// §13.2.5.20, "Script data escaped state".
pub open spec fn script_data_escaped(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => k.switch(State::ScriptDataEscapedDash).emit_char(0x2D),
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => k.switch(State::ScriptDataEscapedLessThanSign),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).emit_char(0xFFFD),
        // EOF
        None => k.error(Error::EofInScriptHtmlCommentLikeText).emit_eof(),
        // Anything else
        Some(c) => k.emit_char(c),
    }
}

/// §13.2.5.21, "Script data escaped dash state".
pub open spec fn script_data_escaped_dash(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => k.switch(State::ScriptDataEscapedDashDash).emit_char(0x2D),
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => k.switch(State::ScriptDataEscapedLessThanSign),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).switch(State::ScriptDataEscaped).emit_char(
            0xFFFD,
        ),
        // EOF
        None => k.error(Error::EofInScriptHtmlCommentLikeText).emit_eof(),
        // Anything else
        Some(c) => k.switch(State::ScriptDataEscaped).emit_char(c),
    }
}

/// §13.2.5.22, "Script data escaped dash dash state".
pub open spec fn script_data_escaped_dash_dash(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => k.emit_char(0x2D),
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => k.switch(State::ScriptDataEscapedLessThanSign),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.switch(State::ScriptData).emit_char(0x3E),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).switch(State::ScriptDataEscaped).emit_char(
            0xFFFD,
        ),
        // EOF
        None => k.error(Error::EofInScriptHtmlCommentLikeText).emit_eof(),
        // Anything else
        Some(c) => k.switch(State::ScriptDataEscaped).emit_char(c),
    }
}

/// §13.2.5.23, "Script data escaped less-than sign state".
pub open spec fn script_data_escaped_less_than_sign(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002F SOLIDUS (/)
        Some(0x2F) => k.set_buffer(Seq::empty()).switch(State::ScriptDataEscapedEndTagOpen),
        // ASCII alpha
        Some(c) if alpha(c) => k.set_buffer(Seq::empty()).emit_char(0x3C).reconsume(
            State::ScriptDataDoubleEscapeStart,
        ),
        // Anything else
        _ => k.emit_char(0x3C).reconsume(State::ScriptDataEscaped),
    }
}

/// §13.2.5.24, "Script data escaped end tag open state".
pub open spec fn script_data_escaped_end_tag_open(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    end_tag_open_in(k, c, State::ScriptDataEscapedEndTagName, State::ScriptDataEscaped)
}

/// §13.2.5.25, "Script data escaped end tag name state".
pub open spec fn script_data_escaped_end_tag_name(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    end_tag_name_in(k, c, State::ScriptDataEscaped)
}

/// §13.2.5.26, "Script data double escape start state".
pub open spec fn script_data_double_escape_start(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE,
        // U+002F SOLIDUS (/), U+003E GREATER-THAN SIGN (>)
        Some(c) if space(c) || c == 0x2F || c == 0x3E => if k.temporary_buffer == str("script") {
            k.switch(State::ScriptDataDoubleEscaped).emit_char(c)
        } else {
            k.switch(State::ScriptDataEscaped).emit_char(c)
        },
        // ASCII upper alpha, ASCII lower alpha
        Some(c) if alpha(c) => k.append_buffer(lowercase(c)).emit_char(c),
        // Anything else
        _ => k.reconsume(State::ScriptDataEscaped),
    }
}

/// §13.2.5.27, "Script data double escaped state".
pub open spec fn script_data_double_escaped(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => k.switch(State::ScriptDataDoubleEscapedDash).emit_char(0x2D),
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => k.switch(State::ScriptDataDoubleEscapedLessThanSign).emit_char(0x3C),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).emit_char(0xFFFD),
        // EOF
        None => k.error(Error::EofInScriptHtmlCommentLikeText).emit_eof(),
        // Anything else
        Some(c) => k.emit_char(c),
    }
}

/// §13.2.5.28, "Script data double escaped dash state".
pub open spec fn script_data_double_escaped_dash(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => k.switch(State::ScriptDataDoubleEscapedDashDash).emit_char(0x2D),
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => k.switch(State::ScriptDataDoubleEscapedLessThanSign).emit_char(0x3C),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).switch(State::ScriptDataDoubleEscaped).emit_char(
            0xFFFD,
        ),
        // EOF
        None => k.error(Error::EofInScriptHtmlCommentLikeText).emit_eof(),
        // Anything else
        Some(c) => k.switch(State::ScriptDataDoubleEscaped).emit_char(c),
    }
}

/// §13.2.5.29, "Script data double escaped dash dash state".
pub open spec fn script_data_double_escaped_dash_dash(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => k.emit_char(0x2D),
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => k.switch(State::ScriptDataDoubleEscapedLessThanSign).emit_char(0x3C),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.switch(State::ScriptData).emit_char(0x3E),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).switch(State::ScriptDataDoubleEscaped).emit_char(
            0xFFFD,
        ),
        // EOF
        None => k.error(Error::EofInScriptHtmlCommentLikeText).emit_eof(),
        // Anything else
        Some(c) => k.switch(State::ScriptDataDoubleEscaped).emit_char(c),
    }
}

/// §13.2.5.30, "Script data double escaped less-than sign state".
pub open spec fn script_data_double_escaped_less_than_sign(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002F SOLIDUS (/)
        Some(0x2F) => k.set_buffer(Seq::empty()).switch(State::ScriptDataDoubleEscapeEnd).emit_char(
            0x2F,
        ),
        // Anything else
        _ => k.reconsume(State::ScriptDataDoubleEscaped),
    }
}

/// §13.2.5.31, "Script data double escape end state".
pub open spec fn script_data_double_escape_end(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE,
        // U+002F SOLIDUS (/), U+003E GREATER-THAN SIGN (>)
        Some(c) if space(c) || c == 0x2F || c == 0x3E => if k.temporary_buffer == str("script") {
            k.switch(State::ScriptDataEscaped).emit_char(c)
        } else {
            k.switch(State::ScriptDataDoubleEscaped).emit_char(c)
        },
        // ASCII upper alpha, ASCII lower alpha
        Some(c) if alpha(c) => k.append_buffer(lowercase(c)).emit_char(c),
        // Anything else
        _ => k.reconsume(State::ScriptDataDoubleEscaped),
    }
}

} // verus!
