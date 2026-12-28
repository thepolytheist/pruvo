//! From bytes to characters: YAML 1.2.2 §5.2, Character Encodings.
//!
//! A byte order mark stays in the text, where [3] `c-byte-order-mark` reads it.

#[cfg(verus_only)]
use pruvo_core::utf8::utf8_decode;
use vstd::prelude::*;

verus! {

/// The encodings that a processor must support, §5.2.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Encoding {
    Utf8,
    Utf16Be,
    Utf16Le,
    Utf32Be,
    Utf32Le,
}

/// The encoding of `x` by its first bytes: the table of §5.2, row by row. Each encoding has one row for a
/// byte order mark and one for a text that starts with an ASCII character.
pub open spec fn detect(x: Seq<u8>) -> Encoding {
    let n = x.len();
    if n >= 4 && x[0] == 0x00 && x[1] == 0x00 && x[2] == 0xFE && x[3] == 0xFF {
        Encoding::Utf32Be
    } else if n >= 4 && x[0] == 0x00 && x[1] == 0x00 && x[2] == 0x00 {
        Encoding::Utf32Be
    } else if n >= 4 && x[0] == 0xFF && x[1] == 0xFE && x[2] == 0x00 && x[3] == 0x00 {
        Encoding::Utf32Le
    } else if n >= 4 && x[1] == 0x00 && x[2] == 0x00 && x[3] == 0x00 {
        Encoding::Utf32Le
    } else if n >= 2 && x[0] == 0xFE && x[1] == 0xFF {
        Encoding::Utf16Be
    } else if n >= 2 && x[0] == 0x00 {
        Encoding::Utf16Be
    } else if n >= 2 && x[0] == 0xFF && x[1] == 0xFE {
        Encoding::Utf16Le
    } else if n >= 2 && x[1] == 0x00 {
        Encoding::Utf16Le
    } else {
        // With the byte order mark `EF BB BF`, or by default.
        Encoding::Utf8
    }
}

/// A Unicode scalar value: any code point but a surrogate.
pub open spec fn scalar_value(c: int) -> bool {
    0 <= c <= 0xD7FF || 0xE000 <= c <= 0x10FFFF
}

/// The UTF-16 code unit at byte `i` of `x`, big-endian if `be`, else little-endian.
pub open spec fn utf16_unit(x: Seq<u8>, i: int, be: bool) -> int {
    if be {
        x[i] * 0x100 + x[i + 1]
    } else {
        x[i + 1] * 0x100 + x[i]
    }
}

/// The character that the UTF-16 sequence at the start of `x` encodes and its length in bytes, or `None` if
/// there is no well-formed one: The Unicode Standard, §3.9, D91. A high surrogate needs a low one after
/// it, and a low surrogate one before it.
pub open spec fn utf16_first(x: Seq<u8>, be: bool) -> Option<(u32, int)> {
    if x.len() < 2 {
        None
    } else {
        let u = utf16_unit(x, 0, be);
        if scalar_value(u) {
            Some((u as u32, 2))
        } else if u <= 0xDBFF && x.len() >= 4 && 0xDC00 <= utf16_unit(x, 2, be) <= 0xDFFF {
            Some(((0x10000 + (u - 0xD800) * 0x400 + (utf16_unit(x, 2, be) - 0xDC00)) as u32, 4))
        } else {
            None
        }
    }
}

/// The character that the UTF-32 unit at the start of `x` encodes and its length in bytes, or `None` if it
/// is not a Unicode scalar value: The Unicode Standard, §3.9, D90.
pub open spec fn utf32_first(x: Seq<u8>, be: bool) -> Option<(u32, int)> {
    if x.len() < 4 {
        None
    } else {
        let u = if be {
            x[0] * 0x1000000 + x[1] * 0x10000 + x[2] * 0x100 + x[3]
        } else {
            x[3] * 0x1000000 + x[2] * 0x10000 + x[1] * 0x100 + x[0]
        };
        if scalar_value(u) {
            Some((u as u32, 4))
        } else {
            None
        }
    }
}

/// `x` decoded by `first`, which gives one character and its length: the characters before the first
/// ill-formed sequence, and whether all of `x` is well-formed.
pub open spec fn decode_with(first: spec_fn(Seq<u8>) -> Option<(u32, int)>, x: Seq<u8>) -> (Seq<u32>, bool)
    decreases x.len(),
{
    if x.len() == 0 {
        (Seq::empty(), true)
    } else {
        match first(x) {
            Some((c, n)) => if 1 <= n <= x.len() {
                let r = decode_with(first, x.subrange(n, x.len() as int));
                (seq![c] + r.0, r.1)
            } else {
                (Seq::empty(), false)
            },
            None => (Seq::empty(), false),
        }
    }
}

/// The text of the bytes `x` in the encoding that they show, and whether all of it is well-formed.
pub open spec fn decode(x: Seq<u8>) -> (Seq<u32>, bool) {
    match detect(x) {
        Encoding::Utf8 => utf8_decode(x),
        Encoding::Utf16Be => decode_with(|y: Seq<u8>| utf16_first(y, true), x),
        Encoding::Utf16Le => decode_with(|y: Seq<u8>| utf16_first(y, false), x),
        Encoding::Utf32Be => decode_with(|y: Seq<u8>| utf32_first(y, true), x),
        Encoding::Utf32Le => decode_with(|y: Seq<u8>| utf32_first(y, false), x),
    }
}

} // verus!
