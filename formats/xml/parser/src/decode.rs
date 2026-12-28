//! Decode, the parser's first stage (decision 0018, section 1): the bytes of a document to its
//! characters. This module has the encoding detection and the two decoders of decision 0014,
//! each proven equal to its definition in `pruvo_xml_spec::encoding`, the decoders with a cost
//! linear in the bytes they read (decision 0018, section 5).
//!
//! The code follows `pruvo_xml_spec::interp::encoding`, whose functions it cannot call: they report
//! no cost, and the decoders loop (decision 0018, section 6). Detection reads at most four
//! bytes, so it is written here without a loop and counts as one step where it is called.

use pruvo_xml_spec::encoding::Detected;
#[cfg(verus_only)]
use pruvo_xml_spec::encoding::{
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

/// A run of `k` ASCII bytes decodes to those bytes, then the rest.
proof fn lemma_ascii_run(t: Seq<u8>, k: int)
    requires
        0 <= k <= t.len(),
        forall|q: int| 0 <= q < k ==> #[trigger] t[q] < 0x80,
    ensures
        utf8_decode(t) == (Seq::new(k as nat, |q: int| t[q] as u32) + utf8_decode(t.subrange(k, t.len() as int)).0, utf8_decode(
            t.subrange(k, t.len() as int),
        ).1),
    decreases k,
{
    let r = utf8_decode(t.subrange(k, t.len() as int));
    let m = Seq::new(k as nat, |q: int| t[q] as u32);
    if k == 0 {
        assert(t.subrange(0, t.len() as int) =~= t);
        assert(m + r.0 =~= r.0);
    } else {
        let t1 = t.subrange(1, t.len() as int);
        assert forall|q: int| 0 <= q < k - 1 implies #[trigger] t1[q] < 0x80 by {
            assert(t1[q] == t[q + 1]);
        }
        lemma_ascii_run(t1, k - 1);
        assert(t1.subrange(k - 1, t1.len() as int) =~= t.subrange(k, t.len() as int));
        assert(t[0] < 0x80);
        assert(utf8_first(t) == Some((t[0] as u32, 1int)));
        let m1 = Seq::new((k - 1) as nat, |q: int| t1[q] as u32);
        assert(seq![t[0] as u32] + (m1 + r.0) =~= m + r.0);
    }
}

/// The sixteen bytes of `x` from `i`, if they are all ASCII. It does not loop, so it costs one
/// step; the compiler reads and widens them together.
#[inline(always)]
fn ascii16(x: &[u8], i: usize) -> (r: Option<[u32; 16]>)
    requires
        i + 16 <= x@.len(),
    ensures
        r matches Some(a) ==> a@.len() == 16 && forall|q: int| 0 <= q < 16 ==> x@[i + q] < 0x80 && #[trigger] a@[q] == x@[i + q] as u32,
{
    let _n = x.len();
    let s = vstd::slice::slice_subrange(x, i, i + 16);
    let ok = (s[0] < 0x80) & (s[1] < 0x80) & (s[2] < 0x80) & (s[3] < 0x80) & (s[4] < 0x80) & (s[5] < 0x80) & (s[6] < 0x80) & (s[7]
        < 0x80) & (s[8] < 0x80) & (s[9] < 0x80) & (s[10] < 0x80) & (s[11] < 0x80) & (s[12] < 0x80) & (s[13] < 0x80) & (s[14] < 0x80)
        & (s[15] < 0x80);
    if ok {
        proof {
            assert forall|q: int| 0 <= q < 16 implies s@[q] == #[trigger] x@[i + q] by {}
        }
        Some(
            [
                s[0] as u32,
                s[1] as u32,
                s[2] as u32,
                s[3] as u32,
                s[4] as u32,
                s[5] as u32,
                s[6] as u32,
                s[7] as u32,
                s[8] as u32,
                s[9] as u32,
                s[10] as u32,
                s[11] as u32,
                s[12] as u32,
                s[13] as u32,
                s[14] as u32,
                s[15] as u32,
            ],
        )
    } else {
        None
    }
}

/// Whether `s` has no carriage return: `le_norm` leaves such a text as it is.
pub open spec fn no_cr(s: Seq<u32>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] != 0x0D
}

/// Whether the bytes `s` are all ASCII, and whether one is a carriage return. It reads every one
/// whatever it finds, so the compiler can test several at a time: a step per byte.
#[inline(always)]
fn all_ascii(s: &[u8]) -> (r: (bool, bool, Ghost<nat>))
    ensures
        r.0 == forall|q: int| 0 <= q < s@.len() ==> #[trigger] s@[q] < 0x80,
        r.1 == exists|q: int| 0 <= q < s@.len() && #[trigger] s@[q] == 0x0D,
        r.2@ == s@.len(),
{
    let mut bits: u8 = 0;
    let mut cr = false;
    let mut k: usize = 0;
    while k < s.len()
        invariant
            k <= s@.len(),
            bits < 0x80 <==> forall|q: int| 0 <= q < k ==> #[trigger] s@[q] < 0x80,
            cr == exists|q: int| 0 <= q < k && #[trigger] s@[q] == 0x0D,
        decreases s@.len() - k,
    {
        let b = s[k];
        proof {
            assert((bits | b) < 0x80 <==> bits < 0x80 && b < 0x80) by (bit_vector);
            assert(b == s@[k as int]);
        }
        bits |= b;
        let hit = b == 0x0D;
        let ghost cr0 = cr;
        cr |= hit;
        proof {
            if cr0 {
                let q = choose|q: int| 0 <= q < k && #[trigger] s@[q] == 0x0D;
                assert(0 <= q < k + 1 && s@[q] == 0x0D);
            }
            if hit {
                assert(s@[k as int] == 0x0D);
            }
        }
        k += 1;
    }
    (bits < 0x80, cr, Ghost(s@.len()))
}

/// The sixty-four bytes `b` as characters, a step each. Kept out of line: inlined next to
/// `all_ascii`, the compiler takes the bytes it has just tested out of their vector one by one.
#[inline(never)]
fn wide64(b: &[u8], a: &mut [u32; 64])
    requires
        b@.len() == 64,
    ensures
        final(a)@ =~= Seq::new(64, |q: int| b@[q] as u32),
{
    let mut k: usize = 0;
    while k < 64
        invariant
            k <= 64,
            b@.len() == 64,
            a@.len() == 64,
            forall|q: int| 0 <= q < k ==> #[trigger] a@[q] == b@[q] as u32,
        decreases 64 - k,
    {
        a[k] = b[k] as u32;
        k += 1;
    }
}

/// Appends the sixty-four ASCII bytes of `x` from `i` to `out`, as characters: a step each to widen
/// them, two to copy them, and two more.
#[inline(always)]
fn push64(out: &mut Vec<u32>, x: &[u8], i: usize) -> (c: Ghost<nat>)
    requires
        i + 64 <= x@.len(),
    ensures
        final(out)@ =~= old(out)@ + Seq::new(64, |q: int| x@[i + q] as u32),
        c@ <= 194,
{
    let _n = x.len();
    let b = vstd::slice::slice_subrange(x, i, i + 64);
    let mut a = [0u32; 64];
    wide64(b, &mut a);
    let Ghost(c) = crate::bulk::push_all(out, a.as_slice());
    proof {
        assert forall|q: int| 0 <= q < 64 implies #[trigger] a@[q] == x@[i + q] as u32 by {
            assert(b@[q] == x@[i + q]);
        }
    }
    Ghost(c + 66)
}

/// The bytes of `x` from `start` decoded as UTF-8: the spec's `utf8_decode`, with its cost, and
/// whether the text may have a carriage return (`r.2`), so that no later pass looks for one.
/// The output buffer is allocated once, with room for one character per byte left, since no
/// sequence is shorter than a byte: that costs one step per byte, and no push grows it. Each
/// iteration reads sixty-four ASCII bytes, for a step a byte to test them (`all_ascii`), three to widen
/// and copy them and a few more, sixteen (`ascii16`), for the iteration, the test and three steps a character, or
/// one character, for three steps (the iteration, `utf8_first_at`, and the character
/// pushed) and a failed test; the last, failing one costs three.
pub fn utf8_decode_bytes(x: &[u8], start: usize) -> (r: (Vec<u32>, bool, bool, Ghost<nat>))
    requires
        start <= x@.len(),
    ensures
        (r.0@, r.1) == utf8_decode(x@.subrange(start as int, x@.len() as int)),
        !r.2 ==> no_cr(r.0@),
        r.3@ <= 6 * (x@.len() - start) + 3,
{
    let ghost whole = utf8_decode(x@.subrange(start as int, x@.len() as int));
    let mut out: Vec<u32> = Vec::with_capacity(x.len() - start);
    let ghost mut cost: nat = (x@.len() - start) as nat;
    let mut i = start;
    let mut cr = false;
    let mut next = start;
    let mut next64 = start;
    while i < x.len()
        invariant
            start <= i <= x@.len(),
            !cr ==> no_cr(out@),
            whole == utf8_decode(x@.subrange(start as int, x@.len() as int)),
            whole == (out@ + utf8_decode(x@.subrange(i as int, x@.len() as int)).0, utf8_decode(
                x@.subrange(i as int, x@.len() as int),
            ).1),
            next64 <= x@.len(),
            cost <= (x@.len() - start) + 4 * (i - start) + (if next64 > i { next64 as int } else { i as int }) - start,
        decreases x@.len() - i,
    {
        // Sixty-four ASCII bytes at a time. After a test that fails, the next is sixty-four bytes on.
        if i >= next64 && x.len() - i >= 64 {
            let b = vstd::slice::slice_subrange(x, i, i + 64);
            let (ok, c13, Ghost(ct)) = all_ascii(b);
            if ok {
                let ghost t = x@.subrange(i as int, x@.len() as int);
                let ghost o0 = out@;
                let Ghost(cb) = push64(&mut out, x, i);
                cr = cr || c13;
                proof {
                    assert forall|q: int| 0 <= q < 64 implies #[trigger] t[q] < 0x80 by {
                        assert(b@[q] == x@[i + q]);
                    }
                    lemma_ascii_run(t, 64);
                    assert(t.subrange(64, t.len() as int) =~= x@.subrange(i + 64, x@.len() as int));
                    let m = Seq::new(64, |q: int| t[q] as u32);
                    let r = utf8_decode(x@.subrange(i + 64, x@.len() as int));
                    assert(out@ =~= o0 + m);
                    assert(o0 + (m + r.0) =~= out@ + r.0);
                    if !cr {
                        assert forall|k: int| 0 <= k < out@.len() implies #[trigger] out@[k] != 0x0D by {
                            if k >= o0.len() {
                                assert(b@[k - o0.len()] == x@[i + (k - o0.len())]);
                            }
                        }
                    }
                    cost = cost + ct + cb + 2;
                }
                i += 64;
                continue;
            }
            next64 = i + 64;
            proof {
                cost = cost + ct;
            }
        }
        // Sixteen ASCII bytes at a time: one step for the test, and three per character, two to copy it
        // and one to look for a carriage return. After
        // a test that fails, the next is sixteen bytes on.
        if i >= next && x.len() - i >= 16 {
            if let Some(b) = ascii16(x, i) {
                let ghost t = x@.subrange(i as int, x@.len() as int);
                let ghost o0 = out@;
                let Ghost(cb) = crate::bulk::push_all(&mut out, b.as_slice());
                let (c13, Ghost(cs)) = crate::bulk::has_char(b.as_slice(), 0x0D);
                cr = cr || c13;
                proof {
                    assert forall|q: int| 0 <= q < 16 implies #[trigger] t[q] < 0x80 by {
                        assert(b@[q] == x@[i + q] as u32);
                    }
                    lemma_ascii_run(t, 16);
                    assert(t.subrange(16, t.len() as int) =~= x@.subrange(i + 16, x@.len() as int));
                    let m = Seq::new(16, |q: int| t[q] as u32);
                    assert(b@ =~= m);
                    let r = utf8_decode(x@.subrange(i + 16, x@.len() as int));
                    assert(o0 + (m + r.0) =~= out@ + r.0);
                    cost = cost + cb + cs + 2;
                }
                i += 16;
                continue;
            }
            next = i + 16;
        }
        let ghost t = x@.subrange(i as int, x@.len() as int);
        let first = utf8_first_at(x, i);
        proof {
            // The iteration, the test above and `utf8_first_at`.
            cost = cost + 3;
        }
        match first {
            None => {
                proof {
                    assert(utf8_decode(t) == (Seq::<u32>::empty(), false));
                    assert(out@ + Seq::<u32>::empty() =~= out@);
                }
                return (out, false, cr, Ghost(cost));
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
                cr = cr || c == 0x0D;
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
    (out, true, cr, Ghost(cost))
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
pub fn utf16_decode_bytes(x: &[u8], start: usize, be: bool) -> (r: (Vec<u32>, bool, bool, Ghost<nat>))
    requires
        start <= x@.len(),
    ensures
        (r.0@, r.1) == utf16_decode(x@.subrange(start as int, x@.len() as int), be),
        !r.2 ==> no_cr(r.0@),
        r.3@ <= 4 * (x@.len() - start) + 2,
{
    let ghost whole = utf16_decode(x@.subrange(start as int, x@.len() as int), be);
    let mut out: Vec<u32> = Vec::with_capacity(x.len() - start);
    let ghost mut cost: nat = (x@.len() - start) as nat;
    let mut i = start;
    let mut cr = false;
    while i < x.len()
        invariant
            start <= i <= x@.len(),
            !cr ==> no_cr(out@),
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
                return (out, false, cr, Ghost(cost));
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
                cr = cr || c == 0x0D;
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
    (out, true, cr, Ghost(cost))
}

} // verus!
