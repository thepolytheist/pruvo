//! From the input to the characters that the tokenizer reads: decoding, and then newlines.

use pruvo_core::interp::decode::first;
#[cfg(verus_only)]
use pruvo_core::utf8::{byte_in, utf8_first};
#[cfg(verus_only)]
use pruvo_html_spec::input;
use vstd::prelude::*;

verus! {

/// `b` is a byte in `lo..=hi`.
fn is_in(b: u8, lo: u8, hi: u8) -> (r: bool)
    ensures
        r == byte_in(b, lo, hi),
{
    lo <= b && b <= hi
}

fn may_follow(a: u8, b: u8) -> (r: bool)
    ensures
        r == input::may_follow(a, b),
{
    if a == 0xE0 {
        is_in(b, 0xA0, 0xBF)
    } else if a == 0xED {
        is_in(b, 0x80, 0x9F)
    } else if a == 0xF0 {
        is_in(b, 0x90, 0xBF)
    } else if a == 0xF4 {
        is_in(b, 0x80, 0x8F)
    } else {
        is_in(a, 0xC2, 0xF4) && is_in(b, 0x80, 0xBF)
    }
}

/// How many bytes one U+FFFD stands for at `i`, where no character starts.
fn ill_formed(x: &[u8], i: usize) -> (n: usize)
    requires
        i < x@.len(),
        utf8_first(x@.subrange(i as int, x@.len() as int)) is None,
    ensures
        1 <= n <= x@.len() - i,
        n == input::ill_formed_len(x@.subrange(i as int, x@.len() as int)),
{
    let ghost t = x@.subrange(i as int, x@.len() as int);
    let n = x.len() - i;
    if n < 2 {
        return 1;
    }
    assert(t[0] == x@[i as int] && t[1] == x@[i + 1]);
    if !may_follow(x[i], x[i + 1]) {
        1
    } else if n < 3 {
        2
    } else {
        assert(t[2] == x@[i + 2]);
        if !is_in(x[i + 2], 0x80, 0xBF) {
            2
        } else {
            3
        }
    }
}

/// The bytes start with the byte order mark of UTF-16.
pub fn is_utf16(x: &[u8]) -> (r: bool)
    ensures
        r == input::utf16_mark(x@),
{
    x.len() >= 2 && ((x[0] == 0xFE && x[1] == 0xFF) || (x[0] == 0xFF && x[1] == 0xFE))
}

/// The characters of the bytes `x`.
pub fn decode(x: &[u8]) -> (r: (Vec<u32>, Ghost<nat>))
    ensures
        r.0@ == input::decode(x@),
        r.0@.len() <= x@.len(),
        r.1@ <= 2 * x@.len() + 1,
{
    let start: usize = if x.len() >= 3 && x[0] == 0xEF && x[1] == 0xBB && x[2] == 0xBF {
        3
    } else {
        0
    };
    let mut out: Vec<u32> = Vec::with_capacity(x.len());
    let mut i: usize = start;
    let ghost mut cost: nat = 0;
    proof {
        assert(out@ + input::decode_from(x@, i as int) =~= input::decode(x@));
    }
    while i < x.len()
        invariant
            i <= x@.len(),
            out@.len() <= i,
            cost <= 2 * i,
            out@ + input::decode_from(x@, i as int) == input::decode(x@),
        decreases x@.len() - i,
    {
        let ghost before = out@;
        let b = x[i];
        let (c, n) = if b <= 0x7F {
            assert(x@.subrange(i as int, x@.len() as int)[0] == b);
            (b as u32, 1)
        } else {
            match first(x, i) {
                Some(r) => r,
                None => (0xFFFD, ill_formed(x, i)),
            }
        };
        out.push(c);
        proof {
            assert(input::decode_from(x@, i as int) == seq![c] + input::decode_from(x@, i + n));
            assert(before + (seq![c] + input::decode_from(x@, i + n)) =~= out@ + input::decode_from(x@, i + n));
            cost = cost + 2;
        }
        i += n;
    }
    proof {
        assert(out@ + input::decode_from(x@, i as int) =~= out@);
    }
    (out, Ghost(cost + 1))
}

/// The characters with each U+000D, or U+000D U+000A, as U+000A.
pub fn preprocess(x: &[u32]) -> (r: (Vec<u32>, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        r.0@ == input::preprocess(x@),
        r.0@.len() <= x@.len(),
        r.1@ <= 2 * x@.len() + 1,
{
    let mut out: Vec<u32> = Vec::with_capacity(x.len());
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    proof {
        assert(out@ + input::normalize_from(x@, 0) =~= input::preprocess(x@));
    }
    while i < x.len()
        invariant
            x@.len() <= usize::MAX / 2,
            i <= x@.len(),
            out@.len() <= i,
            cost <= 2 * i,
            out@ + input::normalize_from(x@, i as int) == input::preprocess(x@),
        decreases x@.len() - i,
    {
        let ghost before = out@;
        let (c, n) = if x[i] == 0xD {
            if i + 1 < x.len() && x[i + 1] == 0xA {
                (0xA, 2)
            } else {
                (0xA, 1)
            }
        } else {
            (x[i], 1)
        };
        out.push(c);
        proof {
            assert(input::normalize_from(x@, i as int) == seq![c] + input::normalize_from(x@, i + n));
            assert(before + (seq![c] + input::normalize_from(x@, i + n)) =~= out@ + input::normalize_from(x@, i + n));
            cost = cost + 2;
        }
        i += n;
    }
    proof {
        assert(out@ + input::normalize_from(x@, i as int) =~= out@);
    }
    (out, Ghost(cost + 1))
}

} // verus!
