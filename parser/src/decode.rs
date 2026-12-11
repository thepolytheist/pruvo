//! Decode, the parser's first stage (decision 0018, section 1): the bytes of a document to its
//! characters. This module has the encoding detection and the two decoders of decision 0014,
//! each proven equal to its definition in `pruvo_spec::encoding`, the decoders with a cost
//! linear in the bytes they read (decision 0018, section 5).
//!
//! The code follows `pruvo_spec::interp::encoding`, whose functions it cannot call: they report
//! no cost, and the decoders loop (decision 0018, section 6). Detection reads at most four
//! bytes, so it is written here without a loop and counts as one step where it is called.

use pruvo_spec::encoding::Detected;
#[cfg(verus_only)]
use pruvo_spec::encoding::{
    detect, starts_with, ucs4_mark, unread_signature, utf8_decode, utf8_first, utf16_decode,
    utf16_first, utf16_unit,
};
use vstd::prelude::*;

verus! {

// --- Detection (decision 0014, point 2) --------------------------------------------------------

/// `x` starts with the two bytes `a b`.
fn starts2(x: &[u8], a: u8, b: u8) -> (r: bool)
    ensures
        r == starts_with(x@, seq![a, b]),
{
    let r = x.len() >= 2 && x[0] == a && x[1] == b;
    proof {
        if x@.len() >= 2 {
            let p = x@.subrange(0, 2);
            assert(p[0] == x@[0] && p[1] == x@[1]);
            if r {
                assert(p =~= seq![a, b]);
            }
        }
    }
    r
}

/// `x` starts with the three bytes `a b c`.
fn starts3(x: &[u8], a: u8, b: u8, c: u8) -> (r: bool)
    ensures
        r == starts_with(x@, seq![a, b, c]),
{
    let r = x.len() >= 3 && x[0] == a && x[1] == b && x[2] == c;
    proof {
        if x@.len() >= 3 {
            let p = x@.subrange(0, 3);
            assert(p[0] == x@[0] && p[1] == x@[1] && p[2] == x@[2]);
            if r {
                assert(p =~= seq![a, b, c]);
            }
        }
    }
    r
}

/// `x` starts with the four bytes `a b c d`.
fn starts4(x: &[u8], a: u8, b: u8, c: u8, d: u8) -> (r: bool)
    ensures
        r == starts_with(x@, seq![a, b, c, d]),
{
    let r = x.len() >= 4 && x[0] == a && x[1] == b && x[2] == c && x[3] == d;
    proof {
        if x@.len() >= 4 {
            let p = x@.subrange(0, 4);
            assert(p[0] == x@[0] && p[1] == x@[1] && p[2] == x@[2] && p[3] == x@[3]);
            if r {
                assert(p =~= seq![a, b, c, d]);
            }
        }
    }
    r
}

/// The encoding the first bytes of `x` determine, and the length of its byte order mark: the
/// spec's `detect`. It reads at most four bytes and does not loop, so it costs one step.
pub fn detect_bytes(x: &[u8]) -> (r: (Detected, usize))
    ensures
        r.0 == detect(x@).0,
        r.1 as int == detect(x@).1,
        r.1 <= x@.len(),
{
    let mark = starts4(x, 0x00, 0x00, 0xFE, 0xFF) || starts4(x, 0xFF, 0xFE, 0x00, 0x00) || starts4(
        x,
        0x00,
        0x00,
        0xFF,
        0xFE,
    ) || starts4(x, 0xFE, 0xFF, 0x00, 0x00);
    proof {
        assert(mark == ucs4_mark(x@));
    }
    if mark {
        return (Detected::Unread, 0);
    }
    if starts3(x, 0xEF, 0xBB, 0xBF) {
        return (Detected::Utf8, 3);
    }
    if starts2(x, 0xFE, 0xFF) {
        return (Detected::Utf16Be, 2);
    }
    if starts2(x, 0xFF, 0xFE) {
        return (Detected::Utf16Le, 2);
    }
    if starts4(x, 0x00, 0x3C, 0x00, 0x3F) {
        return (Detected::Utf16BeNoMark, 0);
    }
    if starts4(x, 0x3C, 0x00, 0x3F, 0x00) {
        return (Detected::Utf16LeNoMark, 0);
    }
    let sig = starts4(x, 0x00, 0x00, 0x00, 0x3C) || starts4(x, 0x3C, 0x00, 0x00, 0x00) || starts4(
        x,
        0x00,
        0x00,
        0x3C,
        0x00,
    ) || starts4(x, 0x00, 0x3C, 0x00, 0x00) || starts4(x, 0x4C, 0x6F, 0xA7, 0x94);
    proof {
        assert(sig == unread_signature(x@));
    }
    if sig {
        (Detected::Unread, 0)
    } else {
        (Detected::Utf8, 0)
    }
}

// --- UTF-8 (decision 0014, point 3) ------------------------------------------------------------

/// The first UTF-8 sequence of the bytes of `x` from `i`: the spec's `utf8_first`. It does not
/// loop, so it costs one step.
fn utf8_first_at(x: &[u8], i: usize) -> (r: Option<(u32, usize)>)
    requires
        i < x@.len(),
    ensures
        ({
            let t = x@.subrange(i as int, x@.len() as int);
            match r {
                None => utf8_first(t) is None,
                Some((c, n)) => utf8_first(t) == Some((c, n as int)) && 1 <= n <= t.len(),
            }
        }),
{
    let ghost t = x@.subrange(i as int, x@.len() as int);
    let left = x.len() - i;
    let b0 = x[i];
    proof {
        assert(t[0] == b0);
    }
    if b0 <= 0x7F {
        return Some((b0 as u32, 1));
    }
    if left >= 2 && 0xC2 <= b0 && b0 <= 0xDF && 0x80 <= x[i + 1] && x[i + 1] <= 0xBF {
        let b1 = x[i + 1];
        proof {
            assert(t[1] == b1);
        }
        return Some((((b0 as u32) - 0xC0) * 64 + ((b1 as u32) - 0x80), 2));
    }
    if left >= 3 {
        let b1 = x[i + 1];
        let b2 = x[i + 2];
        proof {
            assert(t[1] == b1 && t[2] == b2);
        }
        if ((b0 == 0xE0 && 0xA0 <= b1 && b1 <= 0xBF) || (0xE1 <= b0 && b0 <= 0xEC && 0x80 <= b1
            && b1 <= 0xBF) || (b0 == 0xED && 0x80 <= b1 && b1 <= 0x9F) || (0xEE <= b0 && b0 <= 0xEF
            && 0x80 <= b1 && b1 <= 0xBF)) && 0x80 <= b2 && b2 <= 0xBF {
            return Some(
                (((b0 as u32) - 0xE0) * 4096 + ((b1 as u32) - 0x80) * 64 + ((b2 as u32) - 0x80), 3),
            );
        }
    }
    if left >= 4 {
        let b1 = x[i + 1];
        let b2 = x[i + 2];
        let b3 = x[i + 3];
        proof {
            assert(t[1] == b1 && t[2] == b2 && t[3] == b3);
        }
        if ((b0 == 0xF0 && 0x90 <= b1 && b1 <= 0xBF) || (0xF1 <= b0 && b0 <= 0xF3 && 0x80 <= b1
            && b1 <= 0xBF) || (b0 == 0xF4 && 0x80 <= b1 && b1 <= 0x8F)) && 0x80 <= b2 && b2 <= 0xBF
            && 0x80 <= b3 && b3 <= 0xBF {
            return Some(
                (
                    ((b0 as u32) - 0xF0) * 262144 + ((b1 as u32) - 0x80) * 4096 + ((b2 as u32)
                        - 0x80) * 64 + ((b3 as u32) - 0x80),
                    4,
                ),
            );
        }
    }
    None
}

/// The bytes of `x` from `start` decoded as UTF-8: the spec's `utf8_decode`, with its cost.
/// The output buffer is allocated once, with room for one character per byte left, since no
/// sequence is shorter than a byte: that costs one step per byte, and no push grows it. Each
/// iteration then costs three steps (the iteration, `utf8_first_at`, and the character pushed)
/// and reads at least one byte; the last, failing one costs two.
pub fn utf8_decode_bytes(x: &[u8], start: usize) -> (r: (Vec<u32>, bool, Ghost<nat>))
    requires
        start <= x@.len(),
    ensures
        (r.0@, r.1) == utf8_decode(x@.subrange(start as int, x@.len() as int)),
        r.2@ <= 4 * (x@.len() - start) + 2,
{
    let ghost whole = utf8_decode(x@.subrange(start as int, x@.len() as int));
    let mut out: Vec<u32> = Vec::with_capacity(x.len() - start);
    let ghost mut cost: nat = (x@.len() - start) as nat;
    let mut i = start;
    while i < x.len()
        invariant
            start <= i <= x@.len(),
            whole == utf8_decode(x@.subrange(start as int, x@.len() as int)),
            whole == (out@ + utf8_decode(x@.subrange(i as int, x@.len() as int)).0, utf8_decode(
                x@.subrange(i as int, x@.len() as int),
            ).1),
            cost <= (x@.len() - start) + 3 * (i - start),
        decreases x@.len() - i,
    {
        let ghost t = x@.subrange(i as int, x@.len() as int);
        let first = utf8_first_at(x, i);
        proof {
            cost = cost + 2;
        }
        match first {
            None => {
                proof {
                    assert(utf8_decode(t) == (Seq::<u32>::empty(), false));
                    assert(out@ + Seq::<u32>::empty() =~= out@);
                }
                return (out, false, Ghost(cost));
            },
            Some((c, n)) => {
                proof {
                    assert(t.subrange(n as int, t.len() as int) =~= x@.subrange(
                        i + n,
                        x@.len() as int,
                    ));
                    let r = utf8_decode(t.subrange(n as int, t.len() as int));
                    assert(utf8_decode(t) == (seq![c] + r.0, r.1));
                    assert(out@.push(c) + r.0 =~= out@ + (seq![c] + r.0));
                }
                out.push(c);
                proof {
                    cost = cost + 1;
                }
                i += n;
            },
        }
    }
    proof {
        assert(x@.subrange(i as int, x@.len() as int).len() == 0);
        assert(out@ + Seq::<u32>::empty() =~= out@);
    }
    (out, true, Ghost(cost))
}

// --- UTF-16 (decision 0014, point 3) -----------------------------------------------------------

/// The UTF-16 code unit at byte `i` of `x`: the spec's `utf16_unit`.
fn utf16_unit_at(x: &[u8], i: usize, be: bool) -> (r: u32)
    requires
        i + 1 < x@.len(),
    ensures
        r as int == utf16_unit(x@, i as int, be),
        r <= 0xFFFF,
{
    let j = i + 1;
    let hi = x[i] as u32;
    let lo = x[j] as u32;
    if be {
        hi * 256 + lo
    } else {
        lo * 256 + hi
    }
}

/// The first UTF-16 sequence of the bytes of `x` from `i`: the spec's `utf16_first`. It does not
/// loop, so it costs one step.
fn utf16_first_at(x: &[u8], i: usize, be: bool) -> (r: Option<(u32, usize)>)
    requires
        i < x@.len(),
    ensures
        ({
            let t = x@.subrange(i as int, x@.len() as int);
            match r {
                None => utf16_first(t, be) is None,
                Some((c, n)) => utf16_first(t, be) == Some((c, n as int)) && 1 <= n <= t.len(),
            }
        }),
{
    let ghost t = x@.subrange(i as int, x@.len() as int);
    let left = x.len() - i;
    if left < 2 {
        return None;
    }
    let u = utf16_unit_at(x, i, be);
    proof {
        assert(t[0] == x@[i as int] && t[1] == x@[i + 1]);
        assert(utf16_unit(t, 0, be) == u as int);
    }
    if 0xD800 <= u && u <= 0xDBFF {
        if left >= 4 {
            let v = utf16_unit_at(x, i + 2, be);
            proof {
                assert(t[2] == x@[i + 2] && t[3] == x@[i + 3]);
                assert(utf16_unit(t, 2, be) == v as int);
            }
            if 0xDC00 <= v && v <= 0xDFFF {
                return Some((0x10000 + (u - 0xD800) * 1024 + (v - 0xDC00), 4));
            }
        }
        None
    } else if 0xDC00 <= u && u <= 0xDFFF {
        None
    } else {
        Some((u, 2))
    }
}

/// The bytes of `x` from `start` decoded as UTF-16 in the byte order `be`: the spec's
/// `utf16_decode`, with its cost, counted as in `utf8_decode_bytes` (the buffer is allocated
/// once, for one character per byte left).
pub fn utf16_decode_bytes(x: &[u8], start: usize, be: bool) -> (r: (Vec<u32>, bool, Ghost<nat>))
    requires
        start <= x@.len(),
    ensures
        (r.0@, r.1) == utf16_decode(x@.subrange(start as int, x@.len() as int), be),
        r.2@ <= 4 * (x@.len() - start) + 2,
{
    let ghost whole = utf16_decode(x@.subrange(start as int, x@.len() as int), be);
    let mut out: Vec<u32> = Vec::with_capacity(x.len() - start);
    let ghost mut cost: nat = (x@.len() - start) as nat;
    let mut i = start;
    while i < x.len()
        invariant
            start <= i <= x@.len(),
            whole == utf16_decode(x@.subrange(start as int, x@.len() as int), be),
            whole == (out@ + utf16_decode(x@.subrange(i as int, x@.len() as int), be).0,
                utf16_decode(x@.subrange(i as int, x@.len() as int), be).1),
            cost <= (x@.len() - start) + 3 * (i - start),
        decreases x@.len() - i,
    {
        let ghost t = x@.subrange(i as int, x@.len() as int);
        let first = utf16_first_at(x, i, be);
        proof {
            cost = cost + 2;
        }
        match first {
            None => {
                proof {
                    assert(utf16_decode(t, be) == (Seq::<u32>::empty(), false));
                    assert(out@ + Seq::<u32>::empty() =~= out@);
                }
                return (out, false, Ghost(cost));
            },
            Some((c, n)) => {
                proof {
                    assert(t.subrange(n as int, t.len() as int) =~= x@.subrange(
                        i + n,
                        x@.len() as int,
                    ));
                    let r = utf16_decode(t.subrange(n as int, t.len() as int), be);
                    assert(utf16_decode(t, be) == (seq![c] + r.0, r.1));
                    assert(out@.push(c) + r.0 =~= out@ + (seq![c] + r.0));
                }
                out.push(c);
                proof {
                    cost = cost + 1;
                }
                i += n;
            },
        }
    }
    proof {
        assert(x@.subrange(i as int, x@.len() as int).len() == 0);
        assert(out@ + Seq::<u32>::empty() =~= out@);
    }
    (out, true, Ghost(cost))
}

} // verus!
