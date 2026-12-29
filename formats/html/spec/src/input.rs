//! From the input to the characters that the tokenizer reads (§13.2.3).

#[cfg(verus_only)]
use crate::chars::*;
#[cfg(verus_only)]
use crate::errors::Error;
#[cfg(verus_only)]
use pruvo_core::utf8::{byte_in, utf8_first};
use vstd::prelude::*;

verus! {

/// In UTF-8, `b` may follow the first byte `a` (Encoding Standard, §8.1.1, "UTF-8 decoder": the lower
/// and the upper boundary).
pub open spec fn may_follow(a: u8, b: u8) -> bool {
    if a == 0xE0 {
        byte_in(b, 0xA0, 0xBF)
    } else if a == 0xED {
        byte_in(b, 0x80, 0x9F)
    } else if a == 0xF0 {
        byte_in(b, 0x90, 0xBF)
    } else if a == 0xF4 {
        byte_in(b, 0x80, 0x8F)
    } else {
        byte_in(a, 0xC2, 0xF4) && byte_in(b, 0x80, 0xBF)
    }
}

/// How many bytes one U+FFFD stands for, where `x` does not start with a character: the longest start
/// of a character there is, or else one byte. The decoder puts the byte at which it finds the error
/// back into the input, unless it is the first.
pub open spec fn ill_formed_len(x: Seq<u8>) -> int {
    if x.len() < 2 || !may_follow(x[0], x[1]) {
        1
    } else if x.len() < 3 || !byte_in(x[2], 0x80, 0xBF) {
        2
    } else {
        3
    }
}

/// `x` from the byte `i` on, decoded as UTF-8, with U+FFFD for what is ill-formed (Encoding Standard,
/// §8.1.1, "UTF-8 decoder", with the error mode "replacement").
pub open spec fn decode_from(x: Seq<u8>, i: int) -> Seq<u32>
    decreases x.len() - i,
{
    if i < 0 || i >= x.len() {
        Seq::empty()
    } else {
        let rest = x.subrange(i, x.len() as int);
        match utf8_first(rest) {
            Some((c, n)) => if n >= 1 {
                seq![c] + decode_from(x, i + n)
            } else {
                Seq::empty()
            },
            None => seq![0xFFFDu32] + decode_from(x, i + ill_formed_len(rest)),
        }
    }
}

/// `x` starts with the byte order mark of UTF-16, big or little endian, which overrides the encoding
/// that the caller gave (Encoding Standard, §6, "BOM sniff").
pub open spec fn utf16_mark(x: Seq<u8>) -> bool {
    x.len() >= 2 && ((x[0] == 0xFE && x[1] == 0xFF) || (x[0] == 0xFF && x[1] == 0xFE))
}

/// The characters of the bytes `x`, without a leading byte order mark (Encoding Standard, §6, "UTF-8
/// decode").
pub open spec fn decode(x: Seq<u8>) -> Seq<u32> {
    if x.len() >= 3 && x[0] == 0xEF && x[1] == 0xBB && x[2] == 0xBF {
        decode_from(x, 3)
    } else {
        decode_from(x, 0)
    }
}

/// "Normalize newlines" (Infra Standard, §4.7) in `x` from `i` on: U+000D U+000A becomes U+000A, and so
/// does any other U+000D.
pub open spec fn normalize_from(x: Seq<u32>, i: int) -> Seq<u32>
    decreases x.len() - i,
{
    if i < 0 || i >= x.len() {
        Seq::empty()
    } else if x[i] == 0xD {
        seq![0xAu32] + normalize_from(
            x,
            if i + 1 < x.len() && x[i + 1] == 0xA {
                i + 2
            } else {
                i + 1
            },
        )
    } else {
        seq![x[i]] + normalize_from(x, i + 1)
    }
}

/// §13.2.3.5, "Preprocessing the input stream": the characters that the tokenizer reads.
pub open spec fn preprocess(x: Seq<u32>) -> Seq<u32> {
    normalize_from(x, 0)
}

/// §13.2.3.5: the parse error that the character `c` is, wherever it stands in the input.
pub open spec fn input_error(c: u32) -> Option<Error> {
    if surrogate(c as int) {
        Some(Error::SurrogateInInputStream)
    } else if noncharacter(c as int) {
        Some(Error::NoncharacterInInputStream)
    } else if control(c as int) && !whitespace(c as int) && c != 0 {
        Some(Error::ControlCharacterInInputStream)
    } else {
        None
    }
}

} // verus!
