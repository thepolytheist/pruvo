//! UTF-8 (The Unicode Standard, §3.9; RFC 3629): which bytes are well-formed, and the characters
//! they encode. XML's encoding layer and JSON's both read it (decision 0016).
//!
//! These definitions are part of the trusted spec of every format that uses them.

use vstd::prelude::*;

verus! {

/// A UTF-8 continuation byte in `lo..=hi`.
pub open spec fn byte_in(b: u8, lo: u8, hi: u8) -> bool {
    lo <= b && b <= hi
}

/// The scalar value that the well-formed UTF-8 sequence at the start of `x` encodes, and its
/// length, or `None` if `x` does not start with one: The Unicode Standard, §3.9, Table 3-7
/// (Well-Formed UTF-8 Byte Sequences), as RFC 3629 §4 also writes it. So no overlong form, no
/// surrogate (`ED A0..BF`), nothing above U+10FFFF, and no sequence cut short.
pub open spec fn utf8_first(x: Seq<u8>) -> Option<(u32, int)> {
    if x.len() == 0 {
        None
    } else if x[0] <= 0x7F {
        Some((x[0] as u32, 1))
    } else if x.len() >= 2 && byte_in(x[0], 0xC2, 0xDF) && byte_in(x[1], 0x80, 0xBF) {
        Some(((((x[0] as int) - 0xC0) * 64 + ((x[1] as int) - 0x80)) as u32, 2))
    } else if x.len() >= 3 && ((x[0] == 0xE0 && byte_in(x[1], 0xA0, 0xBF)) || (byte_in(
        x[0],
        0xE1,
        0xEC,
    ) && byte_in(x[1], 0x80, 0xBF)) || (x[0] == 0xED && byte_in(x[1], 0x80, 0x9F)) || (byte_in(
        x[0],
        0xEE,
        0xEF,
    ) && byte_in(x[1], 0x80, 0xBF))) && byte_in(x[2], 0x80, 0xBF) {
        Some(
            (
                (((x[0] as int) - 0xE0) * 4096 + ((x[1] as int) - 0x80) * 64 + ((x[2] as int)
                    - 0x80)) as u32,
                3,
            ),
        )
    } else if x.len() >= 4 && ((x[0] == 0xF0 && byte_in(x[1], 0x90, 0xBF)) || (byte_in(
        x[0],
        0xF1,
        0xF3,
    ) && byte_in(x[1], 0x80, 0xBF)) || (x[0] == 0xF4 && byte_in(x[1], 0x80, 0x8F))) && byte_in(
        x[2],
        0x80,
        0xBF,
    ) && byte_in(x[3], 0x80, 0xBF) {
        Some(
            (
                (((x[0] as int) - 0xF0) * 262144 + ((x[1] as int) - 0x80) * 4096 + ((x[2] as int)
                    - 0x80) * 64 + ((x[3] as int) - 0x80)) as u32,
                4,
            ),
        )
    } else {
        None
    }
}

/// `x` decoded as UTF-8: the scalar values of the well-formed
/// sequences before the first ill-formed one, and whether all of `x` is well-formed.
pub open spec fn utf8_decode(x: Seq<u8>) -> (Seq<u32>, bool)
    decreases x.len(),
{
    if x.len() == 0 {
        (Seq::empty(), true)
    } else {
        match utf8_first(x) {
            Some((c, n)) => if 1 <= n <= x.len() {
                let r = utf8_decode(x.subrange(n, x.len() as int));
                (seq![c] + r.0, r.1)
            } else {
                (Seq::empty(), false)
            },
            None => (Seq::empty(), false),
        }
    }
}

} // verus!
