//! Comments, what follows `<!`, and CDATA sections: `pruvo_html_spec::comment`.
//!
//! Each function is the spec's of the same name, phrase by phrase, on a [`Tok`]. `k` has consumed the next
//! input character, `c`.

use crate::tok::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_html_spec::comment as spec;
use pruvo_html_spec::errors::Error;
use pruvo_html_spec::tokenizer::State;
use vstd::prelude::*;

verus! {

/// §13.2.5.41, "Bogus comment state".
pub fn bogus_comment(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is BogusComment,
    ensures
        stepped(*old(k), *final(k), spec::bogus_comment(old(k).v(), c)),
{
    match c {
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.switch(State::Data);
            k.emit_current();
        },
        // EOF
        None => {
            k.emit_current();
            k.emit_eof();
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.append_comment_char(0xFFFD);
        },
        // Anything else
        Some(c) => {
            k.append_comment_char(c);
        },
    }
}

/// §13.2.5.42, "Markup declaration open state". Nothing is consumed yet.
pub fn markup_declaration_open(k: &mut Tok, x: &[u32])
    requires
        old(k).ready(),
        old(k).pos <= x@.len() <= usize::MAX / 2,
        old(k).state is MarkupDeclarationOpen,
    ensures
        stepped(*old(k), *final(k), spec::markup_declaration_open(old(k).v(), x@)),
{
    proof {
        reveal_strlit("--");
        assert(str("--") =~= seq![0x2Du32, 0x2Du32]);
    }
    proof {
        reveal_strlit("doctype");
        assert(str("doctype") =~= seq![0x64u32, 0x6Fu32, 0x63u32, 0x74u32, 0x79u32, 0x70u32, 0x65u32]);
    }
    proof {
        reveal_strlit("[CDATA[");
        assert(str("[CDATA[") =~= seq![0x5Bu32, 0x43u32, 0x44u32, 0x41u32, 0x54u32, 0x41u32, 0x5Bu32]);
    }
    if k.sees(x, &[0x2D, 0x2D]) {
        k.skip(2);
        k.create_empty_comment();
        k.switch(State::CommentStart);
    } else if k.sees_ignoring_case(x, k.pos, &[0x64, 0x6F, 0x63, 0x74, 0x79, 0x70, 0x65]) {
        k.skip(7);
        k.switch(State::Doctype);
    } else if k.sees(x, &[0x5B, 0x43, 0x44, 0x41, 0x54, 0x41, 0x5B]) {
        k.skip(7);
        if k.foreign {
            k.switch(State::CdataSection);
        } else {
            k.error(Error::CdataInHtmlContent);
            let s = [0x5B, 0x43, 0x44, 0x41, 0x54, 0x41, 0x5B];
            assert(s@ =~= str("[CDATA["));
            k.create_comment(&s);
            k.switch(State::BogusComment);
        }
    } else {
        k.check(x);
        k.error(Error::IncorrectlyOpenedComment);
        k.create_empty_comment();
        k.switch(State::BogusComment);
    }
}

/// §13.2.5.43, "Comment start state".
pub fn comment_start(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is CommentStart,
    ensures
        stepped(*old(k), *final(k), spec::comment_start(old(k).v(), c)),
{
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => {
            k.switch(State::CommentStartDash);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.error(Error::AbruptClosingOfEmptyComment);
            k.switch(State::Data);
            k.emit_current();
        },
        // Anything else
        _ => {
            k.reconsume(State::Comment);
        },
    }
}

/// §13.2.5.44, "Comment start dash state".
pub fn comment_start_dash(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is CommentStartDash,
    ensures
        stepped(*old(k), *final(k), spec::comment_start_dash(old(k).v(), c)),
{
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => {
            k.switch(State::CommentEnd);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.error(Error::AbruptClosingOfEmptyComment);
            k.switch(State::Data);
            k.emit_current();
        },
        // EOF
        None => {
            k.error(Error::EofInComment);
            k.emit_current();
            k.emit_eof();
        },
        // Anything else
        _ => {
            proof {
                reveal_strlit("-");
                assert(str("-") =~= seq![0x2Du32]);
            }
            k.append_comment_char(0x2D);
            k.reconsume(State::Comment);
        },
    }
}

/// §13.2.5.45, "Comment state".
pub fn comment(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is Comment,
    ensures
        stepped(*old(k), *final(k), spec::comment(old(k).v(), c)),
{
    match c {
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => {
            proof {
                reveal_strlit("<");
                assert(str("<") =~= seq![0x3Cu32]);
            }
            k.append_comment_char(0x3C);
            k.switch(State::CommentLessThanSign);
        },
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => {
            k.switch(State::CommentEndDash);
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.append_comment_char(0xFFFD);
        },
        // EOF
        None => {
            k.error(Error::EofInComment);
            k.emit_current();
            k.emit_eof();
        },
        // Anything else
        Some(c) => {
            k.append_comment_char(c);
        },
    }
}

/// §13.2.5.46, "Comment less-than sign state".
pub fn comment_less_than_sign(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is CommentLessThanSign,
    ensures
        stepped(*old(k), *final(k), spec::comment_less_than_sign(old(k).v(), c)),
{
    match c {
        // U+0021 EXCLAMATION MARK (!)
        Some(0x21) => {
            proof {
                reveal_strlit("!");
                assert(str("!") =~= seq![0x21u32]);
            }
            k.append_comment_char(0x21);
            k.switch(State::CommentLessThanSignBang);
        },
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => {
            proof {
                reveal_strlit("<");
                assert(str("<") =~= seq![0x3Cu32]);
            }
            k.append_comment_char(0x3C);
        },
        // Anything else
        _ => {
            k.reconsume(State::Comment);
        },
    }
}

/// §13.2.5.47, "Comment less-than sign bang state".
pub fn comment_less_than_sign_bang(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is CommentLessThanSignBang,
    ensures
        stepped(*old(k), *final(k), spec::comment_less_than_sign_bang(old(k).v(), c)),
{
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => {
            k.switch(State::CommentLessThanSignBangDash);
        },
        // Anything else
        _ => {
            k.reconsume(State::Comment);
        },
    }
}

/// §13.2.5.48, "Comment less-than sign bang dash state".
pub fn comment_less_than_sign_bang_dash(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is CommentLessThanSignBangDash,
    ensures
        stepped(*old(k), *final(k), spec::comment_less_than_sign_bang_dash(old(k).v(), c)),
{
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => {
            k.switch(State::CommentLessThanSignBangDashDash);
        },
        // Anything else
        _ => {
            k.reconsume(State::CommentEndDash);
        },
    }
}

/// §13.2.5.49, "Comment less-than sign bang dash dash state".
pub fn comment_less_than_sign_bang_dash_dash(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is CommentLessThanSignBangDashDash,
    ensures
        stepped(*old(k), *final(k), spec::comment_less_than_sign_bang_dash_dash(old(k).v(), c)),
{
    match c {
        // U+003E GREATER-THAN SIGN (>), EOF
        Some(0x3E) | None => {
            k.reconsume(State::CommentEnd);
        },
        // Anything else
        _ => {
            k.error(Error::NestedComment);
            k.reconsume(State::CommentEnd);
        },
    }
}

/// §13.2.5.50, "Comment end dash state".
pub fn comment_end_dash(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is CommentEndDash,
    ensures
        stepped(*old(k), *final(k), spec::comment_end_dash(old(k).v(), c)),
{
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => {
            k.switch(State::CommentEnd);
        },
        // EOF
        None => {
            k.error(Error::EofInComment);
            k.emit_current();
            k.emit_eof();
        },
        // Anything else
        _ => {
            proof {
                reveal_strlit("-");
                assert(str("-") =~= seq![0x2Du32]);
            }
            k.append_comment_char(0x2D);
            k.reconsume(State::Comment);
        },
    }
}

/// §13.2.5.51, "Comment end state".
pub fn comment_end(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is CommentEnd,
    ensures
        stepped(*old(k), *final(k), spec::comment_end(old(k).v(), c)),
{
    match c {
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.switch(State::Data);
            k.emit_current();
        },
        // U+0021 EXCLAMATION MARK (!)
        Some(0x21) => {
            k.switch(State::CommentEndBang);
        },
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => {
            proof {
                reveal_strlit("-");
                assert(str("-") =~= seq![0x2Du32]);
            }
            k.append_comment_char(0x2D);
        },
        // EOF
        None => {
            k.error(Error::EofInComment);
            k.emit_current();
            k.emit_eof();
        },
        // Anything else
        _ => {
            let s = [0x2Du32, 0x2Du32];
            proof {
                reveal_strlit("--");
                assert(s@ =~= str("--"));
            }
            k.append_comment(&s);
            k.reconsume(State::Comment);
        },
    }
}

/// §13.2.5.52, "Comment end bang state".
pub fn comment_end_bang(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is CommentEndBang,
    ensures
        stepped(*old(k), *final(k), spec::comment_end_bang(old(k).v(), c)),
{
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => {
            let s = [0x2Du32, 0x2Du32, 0x21u32];
            proof {
                reveal_strlit("--!");
                assert(s@ =~= str("--!"));
            }
            k.append_comment(&s);
            k.switch(State::CommentEndDash);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.error(Error::IncorrectlyClosedComment);
            k.switch(State::Data);
            k.emit_current();
        },
        // EOF
        None => {
            k.error(Error::EofInComment);
            k.emit_current();
            k.emit_eof();
        },
        // Anything else
        _ => {
            let s = [0x2Du32, 0x2Du32, 0x21u32];
            proof {
                reveal_strlit("--!");
                assert(s@ =~= str("--!"));
            }
            k.append_comment(&s);
            k.reconsume(State::Comment);
        },
    }
}

/// §13.2.5.69, "CDATA section state".
///
/// U+0000 is emitted like any other character, and left to the tree builder.
pub fn cdata_section(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is CdataSection,
    ensures
        stepped(*old(k), *final(k), spec::cdata_section(old(k).v(), c)),
{
    match c {
        // U+005D RIGHT SQUARE BRACKET (])
        Some(0x5D) => {
            k.switch(State::CdataSectionBracket);
        },
        // EOF
        None => {
            k.error(Error::EofInCdata);
            k.emit_eof();
        },
        // Anything else
        Some(c) => {
            k.emit_char(c);
        },
    }
}

/// §13.2.5.70, "CDATA section bracket state".
pub fn cdata_section_bracket(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is CdataSectionBracket,
    ensures
        stepped(*old(k), *final(k), spec::cdata_section_bracket(old(k).v(), c)),
{
    match c {
        // U+005D RIGHT SQUARE BRACKET (])
        Some(0x5D) => {
            k.switch(State::CdataSectionEnd);
        },
        // Anything else
        _ => {
            k.emit_char(0x5D);
            k.reconsume(State::CdataSection);
        },
    }
}

/// §13.2.5.71, "CDATA section end state".
pub fn cdata_section_end(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is CdataSectionEnd,
    ensures
        stepped(*old(k), *final(k), spec::cdata_section_end(old(k).v(), c)),
{
    match c {
        // U+005D RIGHT SQUARE BRACKET (])
        Some(0x5D) => {
            k.emit_char(0x5D);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.switch(State::Data);
        },
        // Anything else
        _ => {
            k.emit_char(0x5D);
            k.emit_char(0x5D);
            k.reconsume(State::CdataSection);
        },
    }
}

} // verus!
