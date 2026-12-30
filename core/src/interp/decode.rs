//! Bytes to characters, equal to `utf8::utf8_decode`: the first stage of JSON's parser and TOML's.

#[cfg(verus_only)]
use crate::utf8::*;
use vstd::prelude::*;

verus! {

/// `b` is a UTF-8 continuation byte in `lo..=hi`.
fn is_in(b: u8, lo: u8, hi: u8) -> (r: bool)
    ensures
        r == byte_in(b, lo, hi),
{
    lo <= b && b <= hi
}

/// The character at `i` and the length of its bytes, or `None` if none is well-formed there.
pub fn first(x: &[u8], i: usize) -> (r: Option<(u32, usize)>)
    requires
        i < x@.len(),
    ensures
        match r {
            Some((c, n)) => 1 <= n <= x@.len() - i && utf8_first(x@.subrange(i as int, x@.len() as int)) == Some((c, n as int)),
            None => utf8_first(x@.subrange(i as int, x@.len() as int)) is None,
        },
{
    let ghost t = x@.subrange(i as int, x@.len() as int);
    let n = x.len() - i;
    let a = x[i];
    assert(t[0] == a);
    if a <= 0x7F {
        return Some((a as u32, 1));
    }
    if n < 2 {
        return None;
    }
    let b = x[i + 1];
    assert(t[1] == b);
    if is_in(a, 0xC2, 0xDF) && is_in(b, 0x80, 0xBF) {
        return Some(((a as u32 - 0xC0) * 64 + (b as u32 - 0x80), 2));
    }
    if n < 3 {
        return None;
    }
    let c = x[i + 2];
    assert(t[2] == c);
    if ((a == 0xE0 && is_in(b, 0xA0, 0xBF)) || (is_in(a, 0xE1, 0xEC) && is_in(b, 0x80, 0xBF)) || (a == 0xED && is_in(b, 0x80, 0x9F)) || (is_in(
        a,
        0xEE,
        0xEF,
    ) && is_in(b, 0x80, 0xBF))) && is_in(c, 0x80, 0xBF) {
        return Some(((a as u32 - 0xE0) * 4096 + (b as u32 - 0x80) * 64 + (c as u32 - 0x80), 3));
    }
    if n < 4 {
        return None;
    }
    let d = x[i + 3];
    assert(t[3] == d);
    if ((a == 0xF0 && is_in(b, 0x90, 0xBF)) || (is_in(a, 0xF1, 0xF3) && is_in(b, 0x80, 0xBF)) || (a == 0xF4 && is_in(b, 0x80, 0x8F))) && is_in(
        c,
        0x80,
        0xBF,
    ) && is_in(d, 0x80, 0xBF) {
        return Some(((a as u32 - 0xF0) * 262144 + (b as u32 - 0x80) * 4096 + (c as u32 - 0x80) * 64 + (d as u32 - 0x80), 4));
    }
    None
}

/// The characters of `x`, or `None` if it is not well-formed UTF-8. The cost is a step for each
/// character and one for its place in the output.
pub fn decode(x: &[u8]) -> (r: (Option<Vec<u32>>, Ghost<nat>))
    ensures
        match r.0 {
            Some(s) => utf8_decode(x@) == (s@, true) && s@.len() <= x@.len(),
            None => !utf8_decode(x@).1,
        },
        r.1@ <= 2 * x@.len() + 1,
{
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    proof {
        assert(x@.subrange(0, x@.len() as int) =~= x@);
        assert(out@ + utf8_decode(x@).0 =~= utf8_decode(x@).0);
    }
    while i < x.len()
        invariant
            i <= x@.len(),
            out@.len() <= i,
            cost <= 2 * i,
            utf8_decode(x@).0 == out@ + utf8_decode(x@.subrange(i as int, x@.len() as int)).0,
            utf8_decode(x@).1 == utf8_decode(x@.subrange(i as int, x@.len() as int)).1,
        decreases x@.len() - i,
    {
        let ghost t = x@.subrange(i as int, x@.len() as int);
        let ghost before = out@;
        match first(x, i) {
            None => {
                return (None, Ghost(cost + 1));
            },
            Some((c, n)) => {
                out.push(c);
                proof {
                    let u = t.subrange(n as int, t.len() as int);
                    assert(u =~= x@.subrange(i + n, x@.len() as int));
                    assert(utf8_decode(t).0 == seq![c] + utf8_decode(u).0);
                    assert(before + (seq![c] + utf8_decode(u).0) =~= out@ + utf8_decode(u).0);
                    cost = cost + 2;
                }
                i += n;
            },
        }
    }
    proof {
        assert(out@ + Seq::<u32>::empty() =~= out@);
    }
    (Some(out), Ghost(cost + 1))
}

} // verus!
