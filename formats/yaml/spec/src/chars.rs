//! YAML 1.2.2 chapter 5, Character Productions: [1] to [62].
//!
//! A production that is one character is a predicate `is_<name>`. `emit` and `skip` make a part of one,
//! which emits the character or not: the text of a scalar is what its characters emit. A production that
//! only names one indicator, [4] to [21], is given where it is used, as `ch('-')`.

#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
use vstd::prelude::*;

verus! {

/// One character in `c`, emitting it.
pub open spec fn emit(c: spec_fn(u32) -> bool) -> P {
    g_emit(c, |x: u32| seq![Item::Char(x)])
}

/// One character in `c`, emitting nothing.
pub open spec fn skip(c: spec_fn(u32) -> bool) -> P {
    g_class(c)
}

/// The one character `c`, emitting nothing.
pub open spec fn ch(c: char) -> P {
    skip(|x: u32| x == c as u32)
}

/// The one character `c`, emitting it.
pub open spec fn emit_ch(c: char) -> P {
    emit(|x: u32| x == c as u32)
}

/// `A B C`.
pub open spec fn cat3(a: P, b: P, c: P) -> P {
    g_cat(a, g_cat(b, c))
}

/// `A B C D`.
pub open spec fn cat4(a: P, b: P, c: P, d: P) -> P {
    g_cat(a, cat3(b, c, d))
}

/// `A B C D E`.
pub open spec fn cat5(a: P, b: P, c: P, d: P, e: P) -> P {
    g_cat(a, cat4(b, c, d, e))
}

/// `A | B | C`.
pub open spec fn alt3(a: P, b: P, c: P) -> P {
    g_alt(a, g_alt(b, c))
}

/// `A | B | C | D`.
pub open spec fn alt4(a: P, b: P, c: P, d: P) -> P {
    g_alt(a, alt3(b, c, d))
}

/// No text at all: a production in a context for which the standard does not define it.
pub open spec fn undefined() -> P {
    |t: Seq<u32>, i: int, j: int, o: Seq<Item>| false
}

// --- §5.1 Character Set ---------------------------------------------------------------------------

/// [1] `c-printable`: `x09 | x0A | x0D | [x20-x7E] | x85 | [xA0-xD7FF] | [xE000-xFFFD] |
/// [x010000-x10FFFF]`.
pub open spec fn is_c_printable(c: u32) -> bool {
    c == 0x09 || c == 0x0A || c == 0x0D || 0x20 <= c <= 0x7E || c == 0x85 || 0xA0 <= c <= 0xD7FF
        || 0xE000 <= c <= 0xFFFD || 0x010000 <= c <= 0x10FFFF
}

/// [2] `nb-json`: `x09 | [x20-x10FFFF]`.
pub open spec fn is_nb_json(c: u32) -> bool {
    c == 0x09 || 0x20 <= c <= 0x10FFFF
}

// --- §5.2 Character Encodings ---------------------------------------------------------------------

/// [3] `c-byte-order-mark`: `xFEFF`.
pub open spec fn is_c_byte_order_mark(c: u32) -> bool {
    c == 0xFEFF
}

// --- §5.3 Indicator Characters --------------------------------------------------------------------

/// [22] `c-indicator`: `'-' | '?' | ':' | ',' | '[' | ']' | '{' | '}' | '#' | '&' | '*' | '!' | '|' |
/// '>' | "'" | '"' | '%' | c-reserved`, where [21] `c-reserved` is `'@' | '`'`.
pub open spec fn is_c_indicator(c: u32) -> bool {
    c == '-' as u32 || c == '?' as u32 || c == ':' as u32 || c == ',' as u32 || c == '[' as u32 || c
        == ']' as u32 || c == '{' as u32 || c == '}' as u32 || c == '#' as u32 || c == '&' as u32 || c
        == '*' as u32 || c == '!' as u32 || c == '|' as u32 || c == '>' as u32 || c == '\'' as u32 || c
        == '"' as u32 || c == '%' as u32 || c == '@' as u32 || c == '`' as u32
}

/// [23] `c-flow-indicator`: `',' | '[' | ']' | '{' | '}'`.
pub open spec fn is_c_flow_indicator(c: u32) -> bool {
    c == ',' as u32 || c == '[' as u32 || c == ']' as u32 || c == '{' as u32 || c == '}' as u32
}

// --- §5.4 Line Break Characters -------------------------------------------------------------------

/// [24] `b-line-feed`: `x0A`.
pub open spec fn is_b_line_feed(c: u32) -> bool {
    c == 0x0A
}

/// [25] `b-carriage-return`: `x0D`.
pub open spec fn is_b_carriage_return(c: u32) -> bool {
    c == 0x0D
}

/// [26] `b-char`: `b-line-feed | b-carriage-return`.
pub open spec fn is_b_char(c: u32) -> bool {
    is_b_line_feed(c) || is_b_carriage_return(c)
}

/// [27] `nb-char`: `c-printable - b-char - c-byte-order-mark`.
pub open spec fn is_nb_char(c: u32) -> bool {
    is_c_printable(c) && !is_b_char(c) && !is_c_byte_order_mark(c)
}

/// [28] `b-break`: `( b-carriage-return b-line-feed ) | b-carriage-return | b-line-feed`.
///
/// Added (scope record, section 3): a carriage return before a line feed is not a break alone.
pub open spec fn p_b_break() -> P {
    alt3(
        g_cat(skip(|c: u32| is_b_carriage_return(c)), skip(|c: u32| is_b_line_feed(c))),
        g_cat(
            skip(|c: u32| is_b_carriage_return(c)),
            g_not_ahead(skip(|c: u32| is_b_line_feed(c))),
        ),
        skip(|c: u32| is_b_line_feed(c)),
    )
}

/// The part `a`, which emits nothing, emitting the character `c`.
pub open spec fn standing_for(a: P, c: u32) -> P {
    g_node(a, |o: Seq<Item>, x: Item| o.len() == 0 && x == Item::Char(c))
}

/// [29] `b-as-line-feed`: `b-break`. A line break of the content is one line feed, however it is written.
pub open spec fn p_b_as_line_feed() -> P {
    standing_for(p_b_break(), 0x0A)
}

/// [30] `b-non-content`: `b-break`.
pub open spec fn p_b_non_content() -> P {
    p_b_break()
}

/// `<start-of-line>`, §4.1: the start of the text, or after a line break. A line break written as two
/// characters ends after the second.
///
/// After a byte order mark at the start of a line is also the start of a line, since [202] lets one stand
/// before the first line of a document (scope record, section 3).
pub open spec fn starts_line(t: Seq<u32>, i: int) -> bool
    decreases i,
{
    if i <= 0 {
        i == 0
    } else {
        i <= t.len() && (is_b_line_feed(t[i - 1]) || (is_b_carriage_return(t[i - 1]) && !(i < t.len()
            && is_b_line_feed(t[i]))) || (is_c_byte_order_mark(t[i - 1]) && starts_line(t, i - 1)))
    }
}

/// `<start-of-line>`.
pub open spec fn start_of_line() -> P {
    g_here(|t: Seq<u32>, i: int| starts_line(t, i))
}

// --- §5.5 White Space Characters ------------------------------------------------------------------

/// [31] `s-space`: `x20`.
pub open spec fn is_s_space(c: u32) -> bool {
    c == 0x20
}

/// [32] `s-tab`: `x09`.
pub open spec fn is_s_tab(c: u32) -> bool {
    c == 0x09
}

/// [33] `s-white`: `s-space | s-tab`.
pub open spec fn is_s_white(c: u32) -> bool {
    is_s_space(c) || is_s_tab(c)
}

/// [34] `ns-char`: `nb-char - s-white`.
pub open spec fn is_ns_char(c: u32) -> bool {
    is_nb_char(c) && !is_s_white(c)
}

// --- §5.6 Miscellaneous Characters ----------------------------------------------------------------

/// [35] `ns-dec-digit`: `[x30-x39]`.
pub open spec fn is_ns_dec_digit(c: u32) -> bool {
    0x30 <= c <= 0x39
}

/// [36] `ns-hex-digit`: `ns-dec-digit | [x41-x46] | [x61-x66]`.
pub open spec fn is_ns_hex_digit(c: u32) -> bool {
    is_ns_dec_digit(c) || 0x41 <= c <= 0x46 || 0x61 <= c <= 0x66
}

/// [37] `ns-ascii-letter`: `[x41-x5A] | [x61-x7A]`.
pub open spec fn is_ns_ascii_letter(c: u32) -> bool {
    0x41 <= c <= 0x5A || 0x61 <= c <= 0x7A
}

/// [38] `ns-word-char`: `ns-dec-digit | ns-ascii-letter | '-'`.
pub open spec fn is_ns_word_char(c: u32) -> bool {
    is_ns_dec_digit(c) || is_ns_ascii_letter(c) || c == '-' as u32
}

/// The characters that [39] `ns-uri-char` allows alone: `ns-word-char | '#' | ';' | '/' | '?' | ':' |
/// '@' | '&' | '=' | '+' | '$' | ',' | '_' | '.' | '!' | '~' | '*' | "'" | '(' | ')' | '[' | ']'`.
pub open spec fn is_uri_single(c: u32) -> bool {
    is_ns_word_char(c) || c == '#' as u32 || c == ';' as u32 || c == '/' as u32 || c == '?' as u32 || c
        == ':' as u32 || c == '@' as u32 || c == '&' as u32 || c == '=' as u32 || c == '+' as u32 || c
        == '$' as u32 || c == ',' as u32 || c == '_' as u32 || c == '.' as u32 || c == '!' as u32 || c
        == '~' as u32 || c == '*' as u32 || c == '\'' as u32 || c == '(' as u32 || c == ')' as u32 || c
        == '[' as u32 || c == ']' as u32
}

/// `'%' ns-hex-digit{2}`, an escaped byte of a URI, emitted as it is written.
pub open spec fn p_uri_escape() -> P {
    cat3(
        emit_ch('%'),
        emit(|c: u32| is_ns_hex_digit(c)),
        emit(|c: u32| is_ns_hex_digit(c)),
    )
}

/// [39] `ns-uri-char`: `( '%' ns-hex-digit{2} )` or one of the characters of `is_uri_single`.
pub open spec fn p_ns_uri_char() -> P {
    g_alt(p_uri_escape(), emit(|c: u32| is_uri_single(c)))
}

/// [40] `ns-tag-char`: `ns-uri-char - c-tag - c-flow-indicator`, where [15] `c-tag` is `'!'`.
pub open spec fn p_ns_tag_char() -> P {
    g_minus(g_minus(p_ns_uri_char(), ch('!')), skip(|c: u32| is_c_flow_indicator(c)))
}

// --- §5.7 Escaped Characters ----------------------------------------------------------------------

/// What the escape of one character `c` after the `\` stands for, [42] to [58], or `None`.
pub open spec fn short_escape(c: u32) -> Option<u32> {
    if c == '0' as u32 {
        Some(0x00)  // [42] ns-esc-null
    } else if c == 'a' as u32 {
        Some(0x07)  // [43] ns-esc-bell
    } else if c == 'b' as u32 {
        Some(0x08)  // [44] ns-esc-backspace
    } else if c == 't' as u32 || c == 0x09 {
        Some(0x09)  // [45] ns-esc-horizontal-tab
    } else if c == 'n' as u32 {
        Some(0x0A)  // [46] ns-esc-line-feed
    } else if c == 'v' as u32 {
        Some(0x0B)  // [47] ns-esc-vertical-tab
    } else if c == 'f' as u32 {
        Some(0x0C)  // [48] ns-esc-form-feed
    } else if c == 'r' as u32 {
        Some(0x0D)  // [49] ns-esc-carriage-return
    } else if c == 'e' as u32 {
        Some(0x1B)  // [50] ns-esc-escape
    } else if c == 0x20 {
        Some(0x20)  // [51] ns-esc-space
    } else if c == '"' as u32 {
        Some(0x22)  // [52] ns-esc-double-quote
    } else if c == '/' as u32 {
        Some(0x2F)  // [53] ns-esc-slash
    } else if c == '\\' as u32 {
        Some(0x5C)  // [54] ns-esc-backslash
    } else if c == 'N' as u32 {
        Some(0x85)  // [55] ns-esc-next-line
    } else if c == '_' as u32 {
        Some(0xA0)  // [56] ns-esc-non-breaking-space
    } else if c == 'L' as u32 {
        Some(0x2028)  // [57] ns-esc-line-separator
    } else if c == 'P' as u32 {
        Some(0x2029)  // [58] ns-esc-paragraph-separator
    } else {
        None
    }
}

/// `ns-hex-digit{2}`.
pub open spec fn hex2() -> P {
    g_cat(emit(|c: u32| is_ns_hex_digit(c)), emit(|c: u32| is_ns_hex_digit(c)))
}

/// `ns-hex-digit{4}`.
pub open spec fn hex4() -> P {
    g_cat(hex2(), hex2())
}

/// `ns-hex-digit{8}`.
pub open spec fn hex8() -> P {
    g_cat(hex4(), hex4())
}

/// [59] `ns-esc-8-bit`: `'x' ns-hex-digit{2}`.
pub open spec fn p_ns_esc_8_bit() -> P {
    g_cat(ch('x'), hex_char(hex2()))
}

/// [60] `ns-esc-16-bit`: `'u' ns-hex-digit{4}`.
pub open spec fn p_ns_esc_16_bit() -> P {
    g_cat(ch('u'), hex_char(hex4()))
}

/// [61] `ns-esc-32-bit`: `'U' ns-hex-digit{8}`.
pub open spec fn p_ns_esc_32_bit() -> P {
    g_cat(ch('U'), hex_char(hex8()))
}

/// [62] `c-ns-esc-char`: `c-escape ( ns-esc-null | ... | ns-esc-32-bit )`, where [41] `c-escape` is `'\'`.
/// It emits the character that the escape stands for.
pub open spec fn p_c_ns_esc_char() -> P {
    g_cat(
        ch('\\'),
        alt4(
            g_emit(
                |c: u32| short_escape(c) is Some,
                |c: u32| seq![Item::Char(short_escape(c).unwrap())],
            ),
            p_ns_esc_8_bit(),
            p_ns_esc_16_bit(),
            p_ns_esc_32_bit(),
        ),
    )
}

} // verus!
