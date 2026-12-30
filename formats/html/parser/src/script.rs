//! Script data: `pruvo_html_spec::script`.
//!
//! Each function is the spec's of the same name, phrase by phrase, on a [`Tok`]. `k` has consumed the next
//! input character, `c`.

use crate::chars::*;
use crate::text::{end_tag_name_in, end_tag_open_in};
use crate::tok::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use pruvo_html_spec::errors::Error;
#[cfg(verus_only)]
use pruvo_html_spec::script as spec;
use pruvo_html_spec::tokenizer::State;
use vstd::prelude::*;

verus! {

/// §13.2.5.4, "Script data state".
pub fn script_data(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptData,
    ensures
        stepped(*old(k), *final(k), spec::script_data(old(k).v(), c)),
{
    match c {
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => {
            k.switch(State::ScriptDataLessThanSign);
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.emit_char(0xFFFD);
        },
        // EOF
        None => {
            k.emit_eof();
        },
        // Anything else
        Some(c) => {
            k.emit_char(c);
        },
    }
}

/// §13.2.5.15, "Script data less-than sign state".
pub fn script_data_less_than_sign(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptDataLessThanSign,
    ensures
        stepped(*old(k), *final(k), spec::script_data_less_than_sign(old(k).v(), c)),
{
    match c {
        // U+002F SOLIDUS (/)
        Some(0x2F) => {
            k.clear_buffer();
            k.switch(State::ScriptDataEndTagOpen);
        },
        // U+0021 EXCLAMATION MARK (!)
        Some(0x21) => {
            k.switch(State::ScriptDataEscapeStart);
            k.emit_char(0x3C);
            k.emit_char(0x21);
        },
        // Anything else
        _ => {
            k.emit_char(0x3C);
            k.reconsume(State::ScriptData);
        },
    }
}

/// §13.2.5.16, "Script data end tag open state".
pub fn script_data_end_tag_open(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptDataEndTagOpen,
    ensures
        stepped(*old(k), *final(k), spec::script_data_end_tag_open(old(k).v(), c)),
{
    end_tag_open_in(k, c, State::ScriptDataEndTagName, State::ScriptData)
}

/// §13.2.5.17, "Script data end tag name state".
pub fn script_data_end_tag_name(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptDataEndTagName,
    ensures
        stepped(*old(k), *final(k), spec::script_data_end_tag_name(old(k).v(), c)),
{
    end_tag_name_in(k, c, State::ScriptData)
}

/// §13.2.5.18, "Script data escape start state".
pub fn script_data_escape_start(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptDataEscapeStart,
    ensures
        stepped(*old(k), *final(k), spec::script_data_escape_start(old(k).v(), c)),
{
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => {
            k.switch(State::ScriptDataEscapeStartDash);
            k.emit_char(0x2D);
        },
        // Anything else
        _ => {
            k.reconsume(State::ScriptData);
        },
    }
}

/// §13.2.5.19, "Script data escape start dash state".
pub fn script_data_escape_start_dash(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptDataEscapeStartDash,
    ensures
        stepped(*old(k), *final(k), spec::script_data_escape_start_dash(old(k).v(), c)),
{
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => {
            k.switch(State::ScriptDataEscapedDashDash);
            k.emit_char(0x2D);
        },
        // Anything else
        _ => {
            k.reconsume(State::ScriptData);
        },
    }
}

/// §13.2.5.20, "Script data escaped state".
pub fn script_data_escaped(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptDataEscaped,
    ensures
        stepped(*old(k), *final(k), spec::script_data_escaped(old(k).v(), c)),
{
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => {
            k.switch(State::ScriptDataEscapedDash);
            k.emit_char(0x2D);
        },
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => {
            k.switch(State::ScriptDataEscapedLessThanSign);
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.emit_char(0xFFFD);
        },
        // EOF
        None => {
            k.error(Error::EofInScriptHtmlCommentLikeText);
            k.emit_eof();
        },
        // Anything else
        Some(c) => {
            k.emit_char(c);
        },
    }
}

/// §13.2.5.21, "Script data escaped dash state".
pub fn script_data_escaped_dash(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptDataEscapedDash,
    ensures
        stepped(*old(k), *final(k), spec::script_data_escaped_dash(old(k).v(), c)),
{
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => {
            k.switch(State::ScriptDataEscapedDashDash);
            k.emit_char(0x2D);
        },
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => {
            k.switch(State::ScriptDataEscapedLessThanSign);
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.switch(State::ScriptDataEscaped);
            k.emit_char(0xFFFD);
        },
        // EOF
        None => {
            k.error(Error::EofInScriptHtmlCommentLikeText);
            k.emit_eof();
        },
        // Anything else
        Some(c) => {
            k.switch(State::ScriptDataEscaped);
            k.emit_char(c);
        },
    }
}

/// §13.2.5.22, "Script data escaped dash dash state".
pub fn script_data_escaped_dash_dash(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptDataEscapedDashDash,
    ensures
        stepped(*old(k), *final(k), spec::script_data_escaped_dash_dash(old(k).v(), c)),
{
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => {
            k.emit_char(0x2D);
        },
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => {
            k.switch(State::ScriptDataEscapedLessThanSign);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.switch(State::ScriptData);
            k.emit_char(0x3E);
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.switch(State::ScriptDataEscaped);
            k.emit_char(0xFFFD);
        },
        // EOF
        None => {
            k.error(Error::EofInScriptHtmlCommentLikeText);
            k.emit_eof();
        },
        // Anything else
        Some(c) => {
            k.switch(State::ScriptDataEscaped);
            k.emit_char(c);
        },
    }
}

/// §13.2.5.23, "Script data escaped less-than sign state".
pub fn script_data_escaped_less_than_sign(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptDataEscapedLessThanSign,
    ensures
        stepped(*old(k), *final(k), spec::script_data_escaped_less_than_sign(old(k).v(), c)),
{
    match c {
        // U+002F SOLIDUS (/)
        Some(0x2F) => {
            k.clear_buffer();
            k.switch(State::ScriptDataEscapedEndTagOpen);
        },
        // ASCII alpha
        Some(c) if is_alpha(c) => {
            k.clear_buffer();
            k.emit_char(0x3C);
            k.reconsume(State::ScriptDataDoubleEscapeStart);
        },
        // Anything else
        _ => {
            k.emit_char(0x3C);
            k.reconsume(State::ScriptDataEscaped);
        },
    }
}

/// §13.2.5.24, "Script data escaped end tag open state".
pub fn script_data_escaped_end_tag_open(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptDataEscapedEndTagOpen,
    ensures
        stepped(*old(k), *final(k), spec::script_data_escaped_end_tag_open(old(k).v(), c)),
{
    end_tag_open_in(k, c, State::ScriptDataEscapedEndTagName, State::ScriptDataEscaped)
}

/// §13.2.5.25, "Script data escaped end tag name state".
pub fn script_data_escaped_end_tag_name(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptDataEscapedEndTagName,
    ensures
        stepped(*old(k), *final(k), spec::script_data_escaped_end_tag_name(old(k).v(), c)),
{
    end_tag_name_in(k, c, State::ScriptDataEscaped)
}

/// §13.2.5.26, "Script data double escape start state".
pub fn script_data_double_escape_start(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptDataDoubleEscapeStart,
    ensures
        stepped(*old(k), *final(k), spec::script_data_double_escape_start(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE,
        // U+002F SOLIDUS (/), U+003E GREATER-THAN SIGN (>)
        Some(c) if is_space(c) || c == 0x2F || c == 0x3E => {
            proof { reveal_strlit("script"); assert(str("script") =~= seq![0x73u32, 0x63u32, 0x72u32, 0x69u32, 0x70u32, 0x74u32]); }
            if k.buffer_is(&[0x73, 0x63, 0x72, 0x69, 0x70, 0x74]) {
                k.switch(State::ScriptDataDoubleEscaped);
                k.emit_char(c);
            } else {
                k.switch(State::ScriptDataEscaped);
                k.emit_char(c);
            }
        },
        // ASCII upper alpha, ASCII lower alpha
        Some(c) if is_alpha(c) => {
            k.append_buffer(to_lowercase(c));
            k.emit_char(c);
        },
        // Anything else
        _ => {
            k.reconsume(State::ScriptDataEscaped);
        },
    }
}

/// §13.2.5.27, "Script data double escaped state".
pub fn script_data_double_escaped(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptDataDoubleEscaped,
    ensures
        stepped(*old(k), *final(k), spec::script_data_double_escaped(old(k).v(), c)),
{
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => {
            k.switch(State::ScriptDataDoubleEscapedDash);
            k.emit_char(0x2D);
        },
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => {
            k.switch(State::ScriptDataDoubleEscapedLessThanSign);
            k.emit_char(0x3C);
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.emit_char(0xFFFD);
        },
        // EOF
        None => {
            k.error(Error::EofInScriptHtmlCommentLikeText);
            k.emit_eof();
        },
        // Anything else
        Some(c) => {
            k.emit_char(c);
        },
    }
}

/// §13.2.5.28, "Script data double escaped dash state".
pub fn script_data_double_escaped_dash(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptDataDoubleEscapedDash,
    ensures
        stepped(*old(k), *final(k), spec::script_data_double_escaped_dash(old(k).v(), c)),
{
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => {
            k.switch(State::ScriptDataDoubleEscapedDashDash);
            k.emit_char(0x2D);
        },
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => {
            k.switch(State::ScriptDataDoubleEscapedLessThanSign);
            k.emit_char(0x3C);
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.switch(State::ScriptDataDoubleEscaped);
            k.emit_char(0xFFFD);
        },
        // EOF
        None => {
            k.error(Error::EofInScriptHtmlCommentLikeText);
            k.emit_eof();
        },
        // Anything else
        Some(c) => {
            k.switch(State::ScriptDataDoubleEscaped);
            k.emit_char(c);
        },
    }
}

/// §13.2.5.29, "Script data double escaped dash dash state".
pub fn script_data_double_escaped_dash_dash(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptDataDoubleEscapedDashDash,
    ensures
        stepped(*old(k), *final(k), spec::script_data_double_escaped_dash_dash(old(k).v(), c)),
{
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => {
            k.emit_char(0x2D);
        },
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => {
            k.switch(State::ScriptDataDoubleEscapedLessThanSign);
            k.emit_char(0x3C);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.switch(State::ScriptData);
            k.emit_char(0x3E);
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.switch(State::ScriptDataDoubleEscaped);
            k.emit_char(0xFFFD);
        },
        // EOF
        None => {
            k.error(Error::EofInScriptHtmlCommentLikeText);
            k.emit_eof();
        },
        // Anything else
        Some(c) => {
            k.switch(State::ScriptDataDoubleEscaped);
            k.emit_char(c);
        },
    }
}

/// §13.2.5.30, "Script data double escaped less-than sign state".
pub fn script_data_double_escaped_less_than_sign(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptDataDoubleEscapedLessThanSign,
    ensures
        stepped(*old(k), *final(k), spec::script_data_double_escaped_less_than_sign(old(k).v(), c)),
{
    match c {
        // U+002F SOLIDUS (/)
        Some(0x2F) => {
            k.clear_buffer();
            k.switch(State::ScriptDataDoubleEscapeEnd);
            k.emit_char(0x2F);
        },
        // Anything else
        _ => {
            k.reconsume(State::ScriptDataDoubleEscaped);
        },
    }
}

/// §13.2.5.31, "Script data double escape end state".
pub fn script_data_double_escape_end(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ScriptDataDoubleEscapeEnd,
    ensures
        stepped(*old(k), *final(k), spec::script_data_double_escape_end(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE,
        // U+002F SOLIDUS (/), U+003E GREATER-THAN SIGN (>)
        Some(c) if is_space(c) || c == 0x2F || c == 0x3E => {
            proof { reveal_strlit("script"); assert(str("script") =~= seq![0x73u32, 0x63u32, 0x72u32, 0x69u32, 0x70u32, 0x74u32]); }
            if k.buffer_is(&[0x73, 0x63, 0x72, 0x69, 0x70, 0x74]) {
                k.switch(State::ScriptDataEscaped);
                k.emit_char(c);
            } else {
                k.switch(State::ScriptDataDoubleEscaped);
                k.emit_char(c);
            }
        },
        // ASCII upper alpha, ASCII lower alpha
        Some(c) if is_alpha(c) => {
            k.append_buffer(to_lowercase(c));
            k.emit_char(c);
        },
        // Anything else
        _ => {
            k.reconsume(State::ScriptDataDoubleEscaped);
        },
    }
}

} // verus!
