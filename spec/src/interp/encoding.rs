//! Checkers for XML 1.0 (Fifth Edition) §4.3.3.

use crate::encoding::Detected;
#[cfg(verus_only)]
use crate::encoding::*;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::grammar::*;
use vstd::prelude::*;

verus! {

fn ascii_letter_exec(c: u32) -> (r: bool)
    ensures
        r == is_ascii_letter(c),
{
    (0x41 <= c && c <= 0x5A) || (0x61 <= c && c <= 0x7A)
}

/// Executable check for production [81] `EncName`.
pub fn is_enc_name(s: &[u32]) -> (r: bool)
    ensures
        r == p_enc_name(s@),
{
    if s.is_empty() || !ascii_letter_exec(s[0]) {
        return false;
    }
    let mut i: usize = 1;
    while i < s.len()
        invariant
            1 <= i <= s@.len(),
            is_ascii_letter(s@[0]),
            forall|j: int| 1 <= j < i ==> {
                let c = #[trigger] s@[j];
                is_ascii_letter(c) || (0x30 <= c && c <= 0x39) || c == 0x2E || c == 0x5F
                    || c == 0x2D
            },
        decreases s@.len() - i,
    {
        let c = s[i];
        if !(ascii_letter_exec(c) || (0x30 <= c && c <= 0x39) || c == 0x2E || c == 0x5F || c == 0x2D) {
            return false;
        }
        i += 1;
    }
    true
}


/// The hand-written `p_enc_name` equals the combinator transcription of production [81].
pub proof fn lemma_enc_name_grammar(s: Seq<u32>)
    ensures
        p_enc_name(s) == p_enc_name_grammar()(s),
{
    lemma_cat_class_left(ascii_letter(), star(class(enc_name_rest())), s);
    if s.len() >= 1 {
        let rest = s.subrange(1, s.len() as int);
        lemma_star_class(enc_name_rest(), rest);
        assert forall|i: int| 1 <= i < s.len() implies rest[i - 1] == s[i] by {}
        assert forall|i: int| 0 <= i < rest.len() implies rest[i] == s[i + 1] by {}
    }
}

// --- Detection (decision 0014, point 2) --------------------------------------------------------

/// `x` starts with the bytes `p`.
fn starts_with_x(x: &[u8], p: &[u8]) -> (r: bool)
    ensures
        r == starts_with(x@, p@),
{
    if p.len() > x.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < p.len()
        invariant
            i <= p@.len() <= x@.len(),
            forall|k: int| 0 <= k < i ==> x@[k] == p@[k],
        decreases p@.len() - i,
    {
        if x[i] != p[i] {
            proof {
                assert(x@.subrange(0, p@.len() as int)[i as int] != p@[i as int]);
            }
            return false;
        }
        i += 1;
    }
    assert(x@.subrange(0, p@.len() as int) =~= p@);
    true
}

/// Executable `detect`.
pub fn detect_x(x: &[u8]) -> (r: (Detected, usize))
    ensures
        r.0 == detect(x@).0,
        r.1 as int == detect(x@).1,
        r.1 <= x@.len(),
{
    let m1: [u8; 4] = [0x00, 0x00, 0xFE, 0xFF];
    let m2: [u8; 4] = [0xFF, 0xFE, 0x00, 0x00];
    let m3: [u8; 4] = [0x00, 0x00, 0xFF, 0xFE];
    let m4: [u8; 4] = [0xFE, 0xFF, 0x00, 0x00];
    let b8: [u8; 3] = [0xEF, 0xBB, 0xBF];
    let be: [u8; 2] = [0xFE, 0xFF];
    let le: [u8; 2] = [0xFF, 0xFE];
    let nbe: [u8; 4] = [0x00, 0x3C, 0x00, 0x3F];
    let nle: [u8; 4] = [0x3C, 0x00, 0x3F, 0x00];
    let s1: [u8; 4] = [0x00, 0x00, 0x00, 0x3C];
    let s2: [u8; 4] = [0x3C, 0x00, 0x00, 0x00];
    let s3: [u8; 4] = [0x00, 0x00, 0x3C, 0x00];
    let s4: [u8; 4] = [0x00, 0x3C, 0x00, 0x00];
    let s5: [u8; 4] = [0x4C, 0x6F, 0xA7, 0x94];
    proof {
        assert(m1@ =~= seq![0x00u8, 0x00, 0xFE, 0xFF]);
        assert(m2@ =~= seq![0xFFu8, 0xFE, 0x00, 0x00]);
        assert(m3@ =~= seq![0x00u8, 0x00, 0xFF, 0xFE]);
        assert(m4@ =~= seq![0xFEu8, 0xFF, 0x00, 0x00]);
        assert(b8@ =~= seq![0xEFu8, 0xBB, 0xBF]);
        assert(be@ =~= seq![0xFEu8, 0xFF]);
        assert(le@ =~= seq![0xFFu8, 0xFE]);
        assert(nbe@ =~= seq![0x00u8, 0x3C, 0x00, 0x3F]);
        assert(nle@ =~= seq![0x3Cu8, 0x00, 0x3F, 0x00]);
        assert(s1@ =~= seq![0x00u8, 0x00, 0x00, 0x3C]);
        assert(s2@ =~= seq![0x3Cu8, 0x00, 0x00, 0x00]);
        assert(s3@ =~= seq![0x00u8, 0x00, 0x3C, 0x00]);
        assert(s4@ =~= seq![0x00u8, 0x3C, 0x00, 0x00]);
        assert(s5@ =~= seq![0x4Cu8, 0x6F, 0xA7, 0x94]);
    }
    if starts_with_x(x, &m1) || starts_with_x(x, &m2) || starts_with_x(x, &m3)
        || starts_with_x(x, &m4) {
        (Detected::Unread, 0)
    } else if starts_with_x(x, &b8) {
        (Detected::Utf8, 3)
    } else if starts_with_x(x, &be) {
        (Detected::Utf16Be, 2)
    } else if starts_with_x(x, &le) {
        (Detected::Utf16Le, 2)
    } else if starts_with_x(x, &nbe) {
        (Detected::Utf16BeNoMark, 0)
    } else if starts_with_x(x, &nle) {
        (Detected::Utf16LeNoMark, 0)
    } else if starts_with_x(x, &s1) || starts_with_x(x, &s2) || starts_with_x(x, &s3)
        || starts_with_x(x, &s4) || starts_with_x(x, &s5) {
        (Detected::Unread, 0)
    } else {
        (Detected::Utf8, 0)
    }
}

// --- UTF-8 (decision 0014, point 3) ------------------------------------------------------------

/// Executable `utf8_first` on the bytes of `x` from `i`.
fn utf8_first_x(x: &[u8], i: usize) -> (r: Option<(u32, usize)>)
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

/// Executable `utf8_decode` of the bytes of `x` from `start`.
pub fn utf8_decode_x(x: &[u8], start: usize) -> (r: (Vec<u32>, bool))
    requires
        start <= x@.len(),
    ensures
        (r.0@, r.1) == utf8_decode(x@.subrange(start as int, x@.len() as int)),
{
    let ghost whole = utf8_decode(x@.subrange(start as int, x@.len() as int));
    let mut out: Vec<u32> = Vec::new();
    let mut i = start;
    while i < x.len()
        invariant
            start <= i <= x@.len(),
            whole == utf8_decode(x@.subrange(start as int, x@.len() as int)),
            whole == (out@ + utf8_decode(x@.subrange(i as int, x@.len() as int)).0, utf8_decode(
                x@.subrange(i as int, x@.len() as int),
            ).1),
        decreases x@.len() - i,
    {
        let ghost t = x@.subrange(i as int, x@.len() as int);
        match utf8_first_x(x, i) {
            None => {
                proof {
                    assert(utf8_decode(t) == (Seq::<u32>::empty(), false));
                    assert(out@ + Seq::<u32>::empty() =~= out@);
                }
                return (out, false);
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
                i += n;
            },
        }
    }
    proof {
        assert(x@.subrange(i as int, x@.len() as int).len() == 0);
        assert(out@ + Seq::<u32>::empty() =~= out@);
    }
    (out, true)
}

// --- UTF-16 (decision 0014, point 3) -----------------------------------------------------------

/// The UTF-16 code unit at byte `i` of `x`.
fn utf16_unit_x(x: &[u8], i: usize, be: bool) -> (r: u32)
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

/// Executable `utf16_first` on the bytes of `x` from `i`.
fn utf16_first_x(x: &[u8], i: usize, be: bool) -> (r: Option<(u32, usize)>)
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
    let u = utf16_unit_x(x, i, be);
    proof {
        assert(t[0] == x@[i as int] && t[1] == x@[i + 1]);
        assert(utf16_unit(t, 0, be) == u as int);
    }
    if 0xD800 <= u && u <= 0xDBFF {
        if left >= 4 {
            let v = utf16_unit_x(x, i + 2, be);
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

/// Executable `utf16_decode` of the bytes of `x` from `start`, in the byte order `be`.
pub fn utf16_decode_x(x: &[u8], start: usize, be: bool) -> (r: (Vec<u32>, bool))
    requires
        start <= x@.len(),
    ensures
        (r.0@, r.1) == utf16_decode(x@.subrange(start as int, x@.len() as int), be),
{
    let ghost whole = utf16_decode(x@.subrange(start as int, x@.len() as int), be);
    let mut out: Vec<u32> = Vec::new();
    let mut i = start;
    while i < x.len()
        invariant
            start <= i <= x@.len(),
            whole == utf16_decode(x@.subrange(start as int, x@.len() as int), be),
            whole == (out@ + utf16_decode(x@.subrange(i as int, x@.len() as int), be).0,
                utf16_decode(x@.subrange(i as int, x@.len() as int), be).1),
        decreases x@.len() - i,
    {
        let ghost t = x@.subrange(i as int, x@.len() as int);
        match utf16_first_x(x, i, be) {
            None => {
                proof {
                    assert(utf16_decode(t, be) == (Seq::<u32>::empty(), false));
                    assert(out@ + Seq::<u32>::empty() =~= out@);
                }
                return (out, false);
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
                i += n;
            },
        }
    }
    proof {
        assert(x@.subrange(i as int, x@.len() as int).len() == 0);
        assert(out@ + Seq::<u32>::empty() =~= out@);
    }
    (out, true)
}

} // verus!
