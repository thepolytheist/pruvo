//! Checkers for XML 1.0 (Fifth Edition) §4.3.3.

#[cfg(verus_only)]
use crate::common::{p_s, space};
use crate::encoding::Detected;
#[cfg(verus_only)]
use crate::encoding::*;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::grammar::has_prefix;
#[cfg(verus_only)]
use crate::interp::grammar::*;
#[cfg(verus_only)]
use crate::interp::prolog_layout::*;
#[cfg(verus_only)]
use crate::interp::xml_decl::{decl_end, decl_tail_sd, lemma_decl_end, lemma_parts_shape};
use crate::interp::xml_decl::{
    first_nonspace_exec, is_decl_tail_sd, is_encoding_decl, is_version_info, second_quote,
};
#[cfg(verus_only)]
use crate::prolog::{p_sd_decl, p_version_info};
use crate::rules::Rule;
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

// --- The declared encoding (decision 0014, point 4) --------------------------------------------

/// The `S? '?>'` at the start of `u` ends two past `u`'s first non-whitespace character, which
/// is `?`, followed by `>`.
pub proof fn lemma_decl_end_forced(u: Seq<u32>, i: int)
    requires
        0 <= i <= u.len(),
        decl_end()(u.subrange(0, i)),
    ensures
        i == fns_index(u) + 2,
        u[fns_index(u)] == 0x3F,
        u[fns_index(u) + 1] == 0x3E,
{
    let t = u.subrange(0, i);
    lemma_decl_end(t);
    assert forall|j: int| 0 <= j < i - 2 implies space()(#[trigger] u[j]) by {
        assert(t[j] == u[j]);
    }
    assert(t[i - 2] == u[i - 2] && t[i - 1] == u[i - 1]);
    assert(!space()(u[i - 2]));
    assert(first_nonspace(u, i - 2));
    lemma_fns_index(u);
    lemma_fns_unique(u, i - 2, fns_index(u));
}

/// A match of `SDDecl? S? '?>'` ends with `?>`.
pub proof fn lemma_tail_ends(t: Seq<u32>)
    requires
        decl_tail_sd()(t),
    ensures
        t.len() >= 2,
        t[t.len() - 2] == 0x3F,
        !space()(t[t.len() - 2]),
{
    let j = choose|j: int|
        0 <= j <= t.len() && opt(p_sd_decl())(t.subrange(0, j)) && decl_end()(
            t.subrange(j, t.len() as int),
        );
    let u = t.subrange(j, t.len() as int);
    lemma_decl_end(u);
    assert(u[u.len() - 2] == t[t.len() - 2]);
}

/// A prefix `z[0..i]` that contains a non-whitespace character has the first non-whitespace
/// character of `z`.
pub proof fn lemma_fns_of_prefix(z: Seq<u32>, i: int, p: int)
    requires
        0 <= p < i <= z.len(),
        !space()(z[p]),
    ensures
        0 <= fns_index(z) <= p,
        first_nonspace(z, fns_index(z)),
        fns_index(z.subrange(0, i)) == fns_index(z),
{
    let t = z.subrange(0, i);
    lemma_fns_index(z);
    let f = fns_index(z);
    if f > p {
        assert(space()(z[p]));
    }
    assert forall|j: int| 0 <= j < f implies space()(#[trigger] t[j]) by {
        assert(t[j] == z[j]);
    }
    assert(t[f] == z[f]);
    assert(first_nonspace(t, f));
    lemma_fns_index(t);
    lemma_fns_unique(t, f, fns_index(t));
}

/// Where a match of `SDDecl? S? '?>'` at the start of `z` ends, without an `SDDecl` (the first
/// non-whitespace character of `z` is not `s`).
pub proof fn lemma_tail_forced_plain(z: Seq<u32>, i: int)
    requires
        0 <= i <= z.len(),
        decl_tail_sd()(z.subrange(0, i)),
        !fns_char_is(z, 0x73),
    ensures
        i == fns_index(z) + 2,
        z[fns_index(z)] == 0x3F,
        z[fns_index(z) + 1] == 0x3E,
{
    let t = z.subrange(0, i);
    lemma_tail_ends(t);
    assert(t[i - 2] == z[i - 2]);
    lemma_fns_of_prefix(z, i, i - 2);
    lemma_parts_shape();
    assert forall|y: Seq<u32>| #[trigger] decl_end()(y) implies !fns_char_is(y, 0x73) by {
        crate::interp::xml_decl::lemma_decl_end_first(y, 0x73);
    }
    assert(t[fns_index(z)] == z[fns_index(z)]);
    lemma_opt_by_first(p_sd_decl(), decl_end(), t, 0x73);
    assert(!fns_char_is(t, 0x73));
    assert(decl_end()(t));
    lemma_decl_end_forced(z, i);
}

/// Where a match of `SDDecl? S? '?>'` at the start of `z` ends, with an `SDDecl` (the first
/// non-whitespace character of `z` is `s`): the `SDDecl` ends at the second quote of `z`, `k3`.
pub proof fn lemma_tail_forced_sd(z: Seq<u32>, i: int, k3: int)
    requires
        0 <= i <= z.len(),
        decl_tail_sd()(z.subrange(0, i)),
        fns_char_is(z, 0x73),
        0 <= k3 < z.len(),
        quote_shape(z.subrange(0, k3 + 1)),
    ensures
        ({
            let w = z.subrange(k3 + 1, z.len() as int);
            &&& i == k3 + 1 + fns_index(w) + 2
            &&& w[fns_index(w)] == 0x3F
            &&& w[fns_index(w) + 1] == 0x3E
        }),
{
    let t = z.subrange(0, i);
    lemma_tail_ends(t);
    assert(t[i - 2] == z[i - 2]);
    lemma_fns_of_prefix(z, i, i - 2);
    lemma_parts_shape();
    assert forall|y: Seq<u32>| #[trigger] decl_end()(y) implies !fns_char_is(y, 0x73) by {
        crate::interp::xml_decl::lemma_decl_end_first(y, 0x73);
    }
    assert(t[fns_index(z)] == z[fns_index(z)]);
    lemma_opt_by_first(p_sd_decl(), decl_end(), t, 0x73);
    assert(fns_char_is(t, 0x73));
    assert(cat(p_sd_decl(), decl_end())(t));
    let j = choose|j: int|
        0 <= j <= t.len() && p_sd_decl()(t.subrange(0, j)) && decl_end()(
            t.subrange(j, t.len() as int),
        );
    assert(t.subrange(0, j) =~= z.subrange(0, j));
    lemma_quote_shape_unique(z, j, k3 + 1);
    let w = z.subrange(k3 + 1, z.len() as int);
    assert(t.subrange(j, t.len() as int) =~= w.subrange(0, i - j));
    lemma_decl_end_forced(w, i - j);
}

/// `SDDecl? S? '?>'` cannot start `z` if `z` starts (after whitespace) with `s` and has fewer
/// than two quotes.
pub proof fn lemma_tail_sd_quotes(z: Seq<u32>, i: int)
    requires
        0 <= i <= z.len(),
        decl_tail_sd()(z.subrange(0, i)),
        fns_char_is(z, 0x73),
    ensures
        qcount(z) >= 2,
{
    let t = z.subrange(0, i);
    lemma_tail_ends(t);
    assert(t[i - 2] == z[i - 2]);
    lemma_fns_of_prefix(z, i, i - 2);
    lemma_parts_shape();
    assert forall|y: Seq<u32>| #[trigger] decl_end()(y) implies !fns_char_is(y, 0x73) by {
        crate::interp::xml_decl::lemma_decl_end_first(y, 0x73);
    }
    assert(t[fns_index(z)] == z[fns_index(z)]);
    lemma_opt_by_first(p_sd_decl(), decl_end(), t, 0x73);
    assert(fns_char_is(t, 0x73));
    assert(cat(p_sd_decl(), decl_end())(t));
    let j = choose|j: int|
        0 <= j <= t.len() && p_sd_decl()(t.subrange(0, j)) && decl_end()(
            t.subrange(j, t.len() as int),
        );
    assert(t.subrange(0, j) =~= z.subrange(0, j));
    lemma_qcount_prefix(z, j);
}

/// The end of a match of `SDDecl? S? '?>'` at the start of `z`, if there is one; there is at
/// most one.
fn tail_end(z: &[u32]) -> (r: Option<usize>)
    ensures
        match r {
            Some(l) => l <= z@.len() && decl_tail_sd()(z@.subrange(0, l as int)),
            None => forall|i: int| 0 <= i <= z@.len() ==> !#[trigger] decl_tail_sd()(z@.subrange(0, i)),
        },
{
    let f = first_nonspace_exec(z);
    if f < z.len() && z[f] == 0x73 {
        match second_quote(z) {
            None => {
                proof {
                    assert forall|i: int| 0 <= i <= z@.len() implies !#[trigger] decl_tail_sd()(
                        z@.subrange(0, i),
                    ) by {
                        if decl_tail_sd()(z@.subrange(0, i)) {
                            lemma_tail_sd_quotes(z@, i);
                        }
                    }
                }
                None
            },
            Some(k3) => {
                let w = vstd::slice::slice_subrange(z, k3 + 1, z.len());
                let g = first_nonspace_exec(w);
                proof {
                    assert(w@ =~= z@.subrange(k3 + 1, z@.len() as int));
                }
                if g < w.len() && w.len() - g >= 2 && w[g] == 0x3F && w[g + 1] == 0x3E {
                    let l = k3 + 1 + g + 2;
                    let ok = is_decl_tail_sd(vstd::slice::slice_subrange(z, 0, l));
                    proof {
                        assert forall|i: int| 0 <= i <= z@.len() && #[trigger] decl_tail_sd()(
                            z@.subrange(0, i),
                        ) implies i == l by {
                            lemma_tail_forced_sd(z@, i, k3 as int);
                        }
                    }
                    if ok {
                        Some(l)
                    } else {
                        None
                    }
                } else {
                    proof {
                        assert forall|i: int| 0 <= i <= z@.len() implies !#[trigger] decl_tail_sd()(
                            z@.subrange(0, i),
                        ) by {
                            if decl_tail_sd()(z@.subrange(0, i)) {
                                lemma_tail_forced_sd(z@, i, k3 as int);
                            }
                        }
                    }
                    None
                }
            },
        }
    } else {
        if f < z.len() && z.len() - f >= 2 && z[f] == 0x3F && z[f + 1] == 0x3E {
            let l = f + 2;
            let ok = is_decl_tail_sd(vstd::slice::slice_subrange(z, 0, l));
            proof {
                assert forall|i: int| 0 <= i <= z@.len() && #[trigger] decl_tail_sd()(
                    z@.subrange(0, i),
                ) implies i == l by {
                    lemma_tail_forced_plain(z@, i);
                }
            }
            if ok {
                Some(l)
            } else {
                None
            }
        } else {
            proof {
                assert forall|i: int| 0 <= i <= z@.len() implies !#[trigger] decl_tail_sd()(
                    z@.subrange(0, i),
                ) by {
                    if decl_tail_sd()(z@.subrange(0, i)) {
                        lemma_tail_forced_plain(z@, i);
                    }
                }
            }
            None
        }
    }
}

/// The first quote of `e` is at `q`: what `quoted_text` reads.
pub proof fn lemma_quoted_text_unique(e: Seq<u32>, q: int, n: Seq<u32>)
    requires
        0 <= q < e.len() - 1,
        e[q] == 0x22 || e[q] == 0x27,
        forall|j: int| 0 <= j < q ==> e[j] != 0x22 && e[j] != 0x27,
        quoted_text(e, n),
    ensures
        n == e.subrange(q + 1, e.len() - 1),
{
    let i = choose|i: int|
        0 <= i < e.len() - 1 && (e[i] == 0x22 || e[i] == 0x27) && (forall|j: int|
            0 <= j < i ==> e[j] != 0x22 && e[j] != 0x27) && n == e.subrange(i + 1, e.len() - 1);
    if i < q {
        assert(e[i] != 0x22 && e[i] != 0x27);
    }
    if q < i {
        assert(e[q] != 0x22 && e[q] != 0x27);
    }
}

/// The index of the first quote of `e`, which has the `kv` quote shape.
fn first_quote(e: &[u32]) -> (q: usize)
    requires
        quote_shape(e@),
    ensures
        q < e@.len() - 1,
        e@[q as int] == 0x22 || e@[q as int] == 0x27,
        forall|j: int| 0 <= j < q ==> e@[j] != 0x22 && e@[j] != 0x27,
{
    let mut q: usize = 0;
    while q < e.len() && e[q] != 0x22 && e[q] != 0x27
        invariant
            q <= e@.len(),
            forall|j: int| 0 <= j < q ==> e@[j] != 0x22 && e@[j] != 0x27,
        decreases e@.len() - q,
    {
        q += 1;
    }
    proof {
        let n = e@.len() as int;
        if q as int >= n - 1 {
            let pre = e@.subrange(0, n - 1);
            assert forall|j: int| 0 <= j < pre.len() implies !is_quote(#[trigger] pre[j]) by {
                assert(pre[j] == e@[j]);
            }
            lemma_qcount_none(pre);
            lemma_qcount_one(e@[n - 1]);
            lemma_qcount_append(pre, seq![e@[n - 1]]);
            assert(pre + seq![e@[n - 1]] =~= e@);
        }
    }
    q
}

/// The parts of a declaration that `declares_encoding` asserts exists.
pub proof fn lemma_declares_witness(c: Seq<u32>, n: Seq<u32>) -> (r: (int, int, int))
    requires
        declares_encoding(c, n),
    ensures
        5 <= r.0 <= r.1 <= r.2 <= c.len(),
        c.subrange(0, 5) == str("<?xml"),
        p_version_info()(c.subrange(5, r.0)),
        p_encoding_decl()(c.subrange(r.0, r.1)),
        quoted_text(c.subrange(r.0, r.1), n),
        decl_tail_sd()(c.subrange(r.1, r.2)),
{
    choose|a: int, b: int, k: int|
        #![trigger p_version_info()(c.subrange(5, a)), p_encoding_decl()(c.subrange(a, b)), c.subrange(b, k)]
        5 <= a <= b <= k <= c.len() && c.subrange(0, 5) == str("<?xml") && p_version_info()(
            c.subrange(5, a),
        ) && p_encoding_decl()(c.subrange(a, b)) && quoted_text(c.subrange(a, b), n) && cat(
            opt(p_sd_decl()),
            cat(opt(p_s()), lit(str("?>"))),
        )(c.subrange(b, k))
}

/// Executable `declares_encoding`: the bounds of the one encoding name the XML declaration at
/// the start of `c` declares, or `None` if it declares none.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn declared_name_x(c: &[u32]) -> (r: Option<(usize, usize)>)
    ensures
        match r {
            Some((i, j)) => i <= j <= c@.len() && declares_encoding(c@, c@.subrange(i as int, j as int))
                && forall|n: Seq<u32>| #[trigger] declares_encoding(c@, n) ==> n == c@.subrange(i as int, j as int),
            None => forall|n: Seq<u32>| !#[trigger] declares_encoding(c@, n),
        },
{
    let open: [u32; 5] = [0x3C, 0x3F, 0x78, 0x6D, 0x6C];
    proof {
        reveal_strlit("<?xml");
        assert(open@ =~= str("<?xml"));
        lemma_parts_shape();
    }
    if !has_prefix(c, open.as_slice()) {
        return None;
    }
    let rest = vstd::slice::slice_subrange(c, 5, c.len());
    proof {
        assert(rest@ =~= c@.subrange(5, c@.len() as int));
    }
    // Any declaration: its VersionInfo and EncodingDecl end at second quotes.
    let k1 = match second_quote(rest) {
        None => {
            proof {
                assert forall|n: Seq<u32>| !#[trigger] declares_encoding(c@, n) by {
                    if declares_encoding(c@, n) {
                        let (a, b, k) = lemma_declares_witness(c@, n);
                        assert(rest@.subrange(0, a - 5) =~= c@.subrange(5, a));
                        lemma_qcount_prefix(rest@, a - 5);
                    }
                }
            }
            return None;
        },
        Some(k1) => k1,
    };
    let a = 5 + k1 + 1;
    proof {
        assert(rest@.subrange(0, k1 + 1) =~= c@.subrange(5, a as int));
    }
    proof {
        assert forall|a2: int| 5 <= a2 <= c@.len() && #[trigger] p_version_info()(
            c@.subrange(5, a2),
        ) implies a2 == a by {
            assert(rest@.subrange(0, a2 - 5) =~= c@.subrange(5, a2));
            lemma_quote_shape_unique(rest@, a2 - 5, k1 + 1);
        }
    }
    if !is_version_info(vstd::slice::slice_subrange(c, 5, a)) {
        return None;
    }
    let y = vstd::slice::slice_subrange(c, a, c.len());
    proof {
        assert(y@ =~= c@.subrange(a as int, c@.len() as int));
    }
    let k2 = match second_quote(y) {
        None => {
            proof {
                assert forall|n: Seq<u32>| !#[trigger] declares_encoding(c@, n) by {
                    if declares_encoding(c@, n) {
                        let (a2, b, k) = lemma_declares_witness(c@, n);
                        assert(a2 == a);
                        assert(y@.subrange(0, b - a) =~= c@.subrange(a as int, b));
                        lemma_qcount_prefix(y@, b - a);
                    }
                }
            }
            return None;
        },
        Some(k2) => k2,
    };
    let b = a + k2 + 1;
    proof {
        assert(y@.subrange(0, k2 + 1) =~= c@.subrange(a as int, b as int));
        assert forall|b2: int| a <= b2 <= c@.len() && #[trigger] p_encoding_decl()(
            c@.subrange(a as int, b2),
        ) implies b2 == b by {
            assert(y@.subrange(0, b2 - a) =~= c@.subrange(a as int, b2));
            lemma_quote_shape_unique(y@, b2 - a, k2 + 1);
        }
    }
    let e = vstd::slice::slice_subrange(c, a, b);
    if !is_encoding_decl(e) {
        return None;
    }
    let q = first_quote(e);
    let ni = a + q + 1;
    let nj = b - 1;
    proof {
        assert(e@.subrange(q + 1, e@.len() - 1) =~= c@.subrange(ni as int, nj as int));
        assert(quoted_text(e@, c@.subrange(ni as int, nj as int)));
    }
    let z = vstd::slice::slice_subrange(c, b, c.len());
    proof {
        assert(z@ =~= c@.subrange(b as int, c@.len() as int));
    }
    match tail_end(z) {
        None => {
            proof {
                assert forall|n: Seq<u32>| !#[trigger] declares_encoding(c@, n) by {
                    if declares_encoding(c@, n) {
                        let (a2, b2, k) = lemma_declares_witness(c@, n);
                        assert(a2 == a && b2 == b);
                        assert(z@.subrange(0, k - b) =~= c@.subrange(b as int, k));
                    }
                }
            }
            None
        },
        Some(_l) => {
            proof {
                let k = b + _l;
                assert(z@.subrange(0, _l as int) =~= c@.subrange(b as int, k as int));
                assert(declares_encoding(c@, c@.subrange(ni as int, nj as int))) by {
                    assert(p_version_info()(c@.subrange(5, a as int)));
                    assert(p_encoding_decl()(c@.subrange(a as int, b as int)));
                    assert(decl_tail_sd()(c@.subrange(b as int, k as int)));
                }
                assert forall|n: Seq<u32>| #[trigger] declares_encoding(c@, n) implies n
                    == c@.subrange(ni as int, nj as int) by {
                    let (a2, b2, k2) = lemma_declares_witness(c@, n);
                    assert(a2 == a && b2 == b);
                    lemma_quoted_text_unique(e@, q as int, n);
                }
            }
            Some((ni, nj))
        },
    }
}

// --- Agreement (decision 0014, points 5 to 7) --------------------------------------------------

fn ascii_upper_x(c: u32) -> (r: u32)
    ensures
        r == ascii_upper(c),
{
    if 0x61 <= c && c <= 0x7A {
        c - 0x20
    } else {
        c
    }
}

/// Executable `name_is`.
fn name_is_x(n: &[u32], t: &[u32]) -> (r: bool)
    ensures
        r == name_is(n@, t@),
{
    if n.len() != t.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < n.len()
        invariant
            i <= n@.len() == t@.len(),
            forall|j: int| 0 <= j < i ==> ascii_upper(#[trigger] n@[j]) == t@[j],
        decreases n@.len() - i,
    {
        if ascii_upper_x(n[i]) != t[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Executable `name_verdict`.
fn name_verdict_x(d: Detected, mark: bool, n: &[u32]) -> (r: Option<Rule>)
    ensures
        r == name_verdict(d, mark, n@),
{
    let t8: [u32; 5] = [0x55, 0x54, 0x46, 0x2D, 0x38];
    let t16: [u32; 6] = [0x55, 0x54, 0x46, 0x2D, 0x31, 0x36];
    let tbe: [u32; 8] = [0x55, 0x54, 0x46, 0x2D, 0x31, 0x36, 0x42, 0x45];
    let tle: [u32; 8] = [0x55, 0x54, 0x46, 0x2D, 0x31, 0x36, 0x4C, 0x45];
    proof {
        reveal_strlit("UTF-8");
        reveal_strlit("UTF-16");
        reveal_strlit("UTF-16BE");
        reveal_strlit("UTF-16LE");
        assert(t8@ =~= str("UTF-8"));
        assert(t16@ =~= str("UTF-16"));
        assert(tbe@ =~= str("UTF-16BE"));
        assert(tle@ =~= str("UTF-16LE"));
    }
    let u8n = name_is_x(n, t8.as_slice());
    let u16n = name_is_x(n, t16.as_slice());
    let ben = name_is_x(n, tbe.as_slice());
    let len = name_is_x(n, tle.as_slice());
    match d {
        Detected::Utf16BeNoMark => if ben {
            None
        } else if u8n || u16n || len {
            Some(Rule::EncDeclarationMismatch)
        } else {
            Some(Rule::OutOfScopeEncoding)
        },
        Detected::Utf16LeNoMark => if len {
            None
        } else if u8n || u16n || ben {
            Some(Rule::EncDeclarationMismatch)
        } else {
            Some(Rule::OutOfScopeEncoding)
        },
        _ => if u8n {
            if matches!(d, Detected::Utf8) {
                None
            } else {
                Some(Rule::EncDeclarationMismatch)
            }
        } else if u16n {
            if matches!(d, Detected::Utf16Be | Detected::Utf16Le) {
                None
            } else {
                Some(Rule::EncDeclarationMismatch)
            }
        } else if ben || len || mark {
            Some(Rule::EncDeclarationMismatch)
        } else {
            Some(Rule::OutOfScopeEncoding)
        },
    }
}

/// Executable `decode_as` of the bytes of `x` from `m`.
fn decode_as_x(d: Detected, x: &[u8], m: usize) -> (r: (Vec<u32>, bool))
    requires
        m <= x@.len(),
    ensures
        (r.0@, r.1) == decode_as(d, x@.subrange(m as int, x@.len() as int)),
{
    match d {
        Detected::Utf8 => utf8_decode_x(x, m),
        Detected::Utf16Be | Detected::Utf16BeNoMark => utf16_decode_x(x, m, true),
        Detected::Utf16Le | Detected::Utf16LeNoMark => utf16_decode_x(x, m, false),
        Detected::Unread => (Vec::new(), false),
    }
}

/// Executable `bytes_chars`: the characters of a document given as bytes, or the rule of
/// §4.3.3 it breaks (decision 0014, points 1 to 8).
pub fn bytes_chars_x(x: &[u8]) -> (r: Result<Vec<u32>, Rule>)
    ensures
        match r {
            Ok(v) => bytes_chars(x@) == Ok::<Seq<u32>, Rule>(v@),
            Err(e) => bytes_chars(x@) == Err::<Seq<u32>, Rule>(e),
        },
{
    let (d, m) = detect_x(x);
    if matches!(d, Detected::Unread) {
        return Err(Rule::OutOfScopeEncoding);
    }
    let (s, ok) = decode_as_x(d, x, m);
    let ghost sv = s@;
    let no_mark = matches!(d, Detected::Utf16BeNoMark | Detected::Utf16LeNoMark);
    match declared_name_x(s.as_slice()) {
        Some((i, j)) => {
            let n = vstd::slice::slice_subrange(s.as_slice(), i, j);
            let v = name_verdict_x(d, m > 0, n);
            proof {
                assert(n@ =~= sv.subrange(i as int, j as int));
            }
            match v {
                Some(Rule::OutOfScopeEncoding) => Err(Rule::OutOfScopeEncoding),
                Some(Rule::EncDeclarationMismatch) => {
                    proof {
                        assert(!exists|n2: Seq<u32>|
                            #![trigger declares_encoding(sv, n2)]
                            declares_encoding(sv, n2) && name_verdict(d, m > 0, n2) == Some(
                                Rule::OutOfScopeEncoding,
                            ));
                    }
                    Err(Rule::EncDeclarationMismatch)
                },
                _ => {
                    proof {
                        assert(v is None) by {
                            assert(name_verdict(d, m > 0, n@) is None || name_verdict(d, m > 0, n@)
                                == Some(Rule::OutOfScopeEncoding) || name_verdict(d, m > 0, n@)
                                == Some(Rule::EncDeclarationMismatch));
                        }
                        assert(!exists|n2: Seq<u32>|
                            #![trigger declares_encoding(sv, n2)]
                            declares_encoding(sv, n2) && name_verdict(d, m > 0, n2) == Some(
                                Rule::OutOfScopeEncoding,
                            ));
                        assert(!exists|n2: Seq<u32>|
                            #![trigger declares_encoding(sv, n2)]
                            declares_encoding(sv, n2) && name_verdict(d, m > 0, n2) == Some(
                                Rule::EncDeclarationMismatch,
                            ));
                        assert(declares_encoding(sv, n@));
                    }
                    if !ok {
                        Err(Rule::EncIllegalByteSequence)
                    } else {
                        Ok(s)
                    }
                },
            }
        },
        None => {
            if no_mark {
                Err(Rule::EncDeclarationMismatch)
            } else if !ok {
                Err(Rule::EncIllegalByteSequence)
            } else {
                Ok(s)
            }
        },
    }
}

} // verus!
