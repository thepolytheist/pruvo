//! Text, and where an RCDATA or RAWTEXT element ends: `pruvo_html_spec::text`.
//!
//! Each function is the spec's of the same name, phrase by phrase, on a [`Tok`]. `k` has consumed the next
//! input character, `c`.

use crate::chars::*;
use crate::tok::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use pruvo_html_spec::errors::Error;
#[cfg(verus_only)]
use pruvo_html_spec::text as spec;
use pruvo_html_spec::tokenizer::State;
use vstd::prelude::*;

verus! {

/// §13.2.5.1, "Data state".
pub fn data(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is Data,
    ensures
        stepped(*old(k), *final(k), spec::data(old(k).v(), c)),
{
    match c {
        // U+0026 AMPERSAND (&)
        Some(0x26) => {
            k.set_return_state(State::Data);
            k.switch(State::CharacterReference);
        },
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => {
            k.switch(State::TagOpen);
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.emit_char(0);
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

/// §13.2.5.2, "RCDATA state".
pub fn rcdata(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is Rcdata,
    ensures
        stepped(*old(k), *final(k), spec::rcdata(old(k).v(), c)),
{
    match c {
        // U+0026 AMPERSAND (&)
        Some(0x26) => {
            k.set_return_state(State::Rcdata);
            k.switch(State::CharacterReference);
        },
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => {
            k.switch(State::RcdataLessThanSign);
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

/// §13.2.5.3, "RAWTEXT state".
pub fn rawtext(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is Rawtext,
    ensures
        stepped(*old(k), *final(k), spec::rawtext(old(k).v(), c)),
{
    match c {
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => {
            k.switch(State::RawtextLessThanSign);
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

/// §13.2.5.5, "PLAINTEXT state".
pub fn plaintext(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is Plaintext,
    ensures
        stepped(*old(k), *final(k), spec::plaintext(old(k).v(), c)),
{
    match c {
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

/// §13.2.5.9, "RCDATA less-than sign state".
pub fn rcdata_less_than_sign(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is RcdataLessThanSign,
    ensures
        stepped(*old(k), *final(k), spec::rcdata_less_than_sign(old(k).v(), c)),
{
    match c {
        // U+002F SOLIDUS (/)
        Some(0x2F) => {
            k.clear_buffer();
            k.switch(State::RcdataEndTagOpen);
        },
        // Anything else
        _ => {
            k.emit_char(0x3C);
            k.reconsume(State::Rcdata);
        },
    }
}

/// §13.2.5.10, "RCDATA end tag open state".
pub fn rcdata_end_tag_open(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is RcdataEndTagOpen,
    ensures
        stepped(*old(k), *final(k), spec::rcdata_end_tag_open(old(k).v(), c)),
{
    end_tag_open_in(k, c, State::RcdataEndTagName, State::Rcdata)
}

/// §13.2.5.11, "RCDATA end tag name state".
pub fn rcdata_end_tag_name(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is RcdataEndTagName,
    ensures
        stepped(*old(k), *final(k), spec::rcdata_end_tag_name(old(k).v(), c)),
{
    end_tag_name_in(k, c, State::Rcdata)
}

/// §13.2.5.12, "RAWTEXT less-than sign state".
pub fn rawtext_less_than_sign(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is RawtextLessThanSign,
    ensures
        stepped(*old(k), *final(k), spec::rawtext_less_than_sign(old(k).v(), c)),
{
    match c {
        // U+002F SOLIDUS (/)
        Some(0x2F) => {
            k.clear_buffer();
            k.switch(State::RawtextEndTagOpen);
        },
        // Anything else
        _ => {
            k.emit_char(0x3C);
            k.reconsume(State::Rawtext);
        },
    }
}

/// §13.2.5.13, "RAWTEXT end tag open state".
pub fn rawtext_end_tag_open(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is RawtextEndTagOpen,
    ensures
        stepped(*old(k), *final(k), spec::rawtext_end_tag_open(old(k).v(), c)),
{
    end_tag_open_in(k, c, State::RawtextEndTagName, State::Rawtext)
}

/// §13.2.5.14, "RAWTEXT end tag name state".
pub fn rawtext_end_tag_name(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is RawtextEndTagName,
    ensures
        stepped(*old(k), *final(k), spec::rawtext_end_tag_name(old(k).v(), c)),
{
    end_tag_name_in(k, c, State::Rawtext)
}

/// What the end tag open states of RCDATA, RAWTEXT, script data and escaped script data have in common:
/// `name` is the state for the tag's name, and `content` the state to go back to.
pub fn end_tag_open_in(k: &mut Tok, c: Option<u32>, name: State, content: State)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        name == State::RcdataEndTagName || name == State::RawtextEndTagName || name == State::ScriptDataEndTagName || name
            == State::ScriptDataEscapedEndTagName,
        content == State::Rcdata || content == State::Rawtext || content == State::ScriptData || content == State::ScriptDataEscaped,
        old(k).owed@ >= 2 * old(k).buffer@.len(),
    ensures
        stepped(*old(k), *final(k), spec::end_tag_open_in(old(k).v(), c, name, content)),
{
    match c {
        // ASCII alpha
        Some(c) if is_alpha(c) => {
            k.create_end_tag();
            k.reconsume(name);
        },
        // Anything else
        _ => {
            k.emit_char(0x3C);
            k.emit_char(0x2F);
            k.reconsume(content);
        },
    }
}

/// What the end tag name states of RCDATA, RAWTEXT, script data and escaped script data have in common:
/// `content` is the state to go back to.
pub fn end_tag_name_in(k: &mut Tok, c: Option<u32>, content: State)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is RcdataEndTagName || old(k).state is RawtextEndTagName || old(k).state is ScriptDataEndTagName || old(k).state
            is ScriptDataEscapedEndTagName,
        content == State::Rcdata || content == State::Rawtext || content == State::ScriptData || content == State::ScriptDataEscaped,
    ensures
        stepped(*old(k), *final(k), spec::end_tag_name_in(old(k).v(), c, content)),
{
    if let Some(c) = c {
        if is_alpha(c) {
            k.append_tag_name(to_lowercase(c));
            k.append_buffer(c);
            return ;
        }
        if (is_space(c) || c == 0x2F || c == 0x3E) && k.appropriate_end_tag() {
            if c == 0x2F {
                k.switch(State::SelfClosingStartTag);
            } else if c == 0x3E {
                k.switch(State::Data);
                k.emit_current();
            } else {
                k.switch(State::BeforeAttributeName);
            }
            return ;
        }
    }
    // Anything else
    k.emit_char(0x3C);
    k.emit_char(0x2F);
    k.emit_buffer();
    k.reconsume(content);
}

} // verus!
