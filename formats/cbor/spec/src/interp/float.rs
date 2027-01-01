//! Widening a floating-point number loses nothing, and the checkers for it.

#[cfg(verus_only)]
use crate::deterministic::{has_half, has_single};
#[cfg(verus_only)]
use crate::float::*;
use vstd::prelude::*;

verus! {

/// The sign, exponent and significand fields of a narrower number.
#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub struct Fields {
    pub sign: u64,
    pub exponent: u64,
    pub significand: u64,
}

/// The fields are those of a format with `digits` significand bits and `ones` as its greatest exponent.
pub open spec fn fields_ok(f: Fields, ones: u64, digits: u64) -> bool {
    f.sign < 2 && f.exponent <= ones && f.significand < 1u64 << digits
}

/// The two formats that `widen` is used with: binary16 and binary32.
pub open spec fn format_ok(ones: u64, bias: u64, digits: u64) -> bool {
    ||| ones == 0x1F && bias == 15 && digits == 10
    ||| ones == 0xFF && bias == 127 && digits == 23
}

proof fn lemma_fields(sign: u64, e: u64, s: u64)
    requires
        sign < 2,
        e <= 0x7FF,
        s < 0x10_0000_0000_0000,
    ensures
        double_bits(sign, e, s) >> 63 == sign,
        (double_bits(sign, e, s) >> 52) & 0x7FF == e,
        double_bits(sign, e, s) & 0xF_FFFF_FFFF_FFFF == s,
{
    assert(((sign << 63) | (e << 52) | s) >> 63 == sign) by (bit_vector)
        requires
            sign < 2,
            e <= 0x7FF,
            s < 0x10_0000_0000_0000,
    ;
    assert((((sign << 63) | (e << 52) | s) >> 52) & 0x7FF == e) by (bit_vector)
        requires
            sign < 2,
            e <= 0x7FF,
            s < 0x10_0000_0000_0000,
    ;
    assert(((sign << 63) | (e << 52) | s) & 0xF_FFFF_FFFF_FFFF == s) by (bit_vector)
        requires
            sign < 2,
            e <= 0x7FF,
            s < 0x10_0000_0000_0000,
    ;
}

proof fn lemma_fields_back(b: u64)
    ensures
        double_bits(b >> 63, (b >> 52) & 0x7FF, b & 0xF_FFFF_FFFF_FFFF) == b,
        b >> 63 < 2,
        (b >> 52) & 0x7FF <= 0x7FF,
        b & 0xF_FFFF_FFFF_FFFF < 0x10_0000_0000_0000,
{
    assert(((b >> 63) << 63) | (((b >> 52) & 0x7FF) << 52) | (b & 0xF_FFFF_FFFF_FFFF) == b) by (bit_vector);
    assert(b >> 63 < 2 && (b >> 52) & 0x7FF <= 0x7FF && b & 0xF_FFFF_FFFF_FFFF < 0x10_0000_0000_0000)
        by (bit_vector);
}

proof fn lemma_top_bit(m: u64, d: u64)
    requires
        0 < m < 1u64 << d,
        d <= 23,
    ensures
        top_bit(m) < d,
        1u64 << top_bit(m) <= m < 1u64 << ((top_bit(m) + 1) as u64),
    decreases d,
{
    if m <= 1 {
        assert(1u64 << 0u64 == 1 && 1u64 << 1u64 == 2) by (bit_vector);
        if d == 0 {
            assert(1u64 << 0u64 == 1) by (bit_vector);
        }
    } else {
        assert(d > 0) by {
            if d == 0 {
                assert(1u64 << 0u64 == 1) by (bit_vector);
            }
        }
        let e = (d - 1) as u64;
        assert(m / 2 < 1u64 << e) by (bit_vector)
            requires
                m < 1u64 << d,
                0 < d <= 23,
                e == d - 1,
        ;
        lemma_top_bit(m / 2, e);
        let p = top_bit(m / 2);
        let q = (p + 1) as u64;
        let r = (p + 2) as u64;
        assert(1u64 << q <= m && m < 1u64 << r) by (bit_vector)
            requires
                1u64 << p <= m / 2,
                m / 2 < 1u64 << q,
                p < 23,
                q == p + 1,
                r == p + 2,
        ;
    }
}

/// `p` is the highest set bit of `m`.
proof fn lemma_top_bit_is(m: u64, p: u64)
    requires
        p < 23,
        1u64 << p <= m < 1u64 << ((p + 1) as u64),
    ensures
        m > 0,
        top_bit(m) == p,
{
    let q = (p + 1) as u64;
    assert(1u64 << p >= 1 && 1u64 << q <= 1u64 << 23u64) by (bit_vector)
        requires
            p < 23,
            q == p + 1,
    ;
    lemma_top_bit(m, 23);
    let t = top_bit(m);
    let u = (t + 1) as u64;
    assert(t == p) by (bit_vector)
        requires
            p < 23,
            t < 23,
            q == p + 1,
            u == t + 1,
            1u64 << p <= m,
            m < 1u64 << q,
            1u64 << t <= m,
            m < 1u64 << u,
    ;
}

/// A significand moved to the top of a binary64 one, and back.
proof fn lemma_shift(m: u64, digits: u64)
    requires
        digits <= 23,
        m < 1u64 << digits,
    ensures
        ({
            let k = (52 - digits) as u64;
            &&& m << k < 0x10_0000_0000_0000
            &&& (m << k) >> k == m
            &&& ((m << k) >> k) << k == m << k
        }),
{
    let k = (52 - digits) as u64;
    assert(m << k < 0x10_0000_0000_0000 && (m << k) >> k == m) by (bit_vector)
        requires
            digits <= 23,
            k == 52 - digits,
            m < 1u64 << digits,
    ;
}

proof fn lemma_shift_back(s: u64, digits: u64)
    requires
        digits <= 23,
        s < 0x10_0000_0000_0000,
    ensures
        s >> ((52 - digits) as u64) < 1u64 << digits,
{
    let k = (52 - digits) as u64;
    assert(s >> k < 1u64 << digits) by (bit_vector)
        requires
            digits <= 23,
            k == 52 - digits,
            s < 0x10_0000_0000_0000,
    ;
}

/// The same for a subnormal number with its highest bit at `p`.
proof fn lemma_shift_subnormal(m: u64, p: u64)
    requires
        p < 23,
        1u64 << p <= m < 1u64 << ((p + 1) as u64),
    ensures
        ({
            let k = (52 - p) as u64;
            let s = (m << k) & 0xF_FFFF_FFFF_FFFF;
            &&& s < 0x10_0000_0000_0000
            &&& (0x10_0000_0000_0000 | s) >> k == m
            &&& ((0x10_0000_0000_0000 | s) >> k) << k == 0x10_0000_0000_0000 | s
        }),
{
    let k = (52 - p) as u64;
    let q = (p + 1) as u64;
    let s = (m << k) & 0xF_FFFF_FFFF_FFFF;
    assert(s < 0x10_0000_0000_0000 && (0x10_0000_0000_0000u64 | s) >> k == m && m << k == 0x10_0000_0000_0000u64
        | s) by (bit_vector)
        requires
            p < 23,
            k == 52 - p,
            q == p + 1,
            1u64 << p <= m,
            m < 1u64 << q,
            s == (m << k) & 0xF_FFFF_FFFF_FFFF,
    ;
}

proof fn lemma_shift_subnormal_back(s: u64, p: u64)
    requires
        p < 23,
        s < 0x10_0000_0000_0000,
        ({
            let k = (52 - p) as u64;
            ((0x10_0000_0000_0000 | s) >> k) << k == 0x10_0000_0000_0000 | s
        }),
    ensures
        ({
            let k = (52 - p) as u64;
            let m = (0x10_0000_0000_0000 | s) >> k;
            &&& 1u64 << p <= m < 1u64 << ((p + 1) as u64)
            &&& (m << k) & 0xF_FFFF_FFFF_FFFF == s
        }),
{
    let k = (52 - p) as u64;
    let q = (p + 1) as u64;
    let m = (0x10_0000_0000_0000 | s) >> k;
    assert(1u64 << p <= m && m < 1u64 << q && (m << k) & 0xF_FFFF_FFFF_FFFF == s) by (bit_vector)
        requires
            p < 23,
            k == 52 - p,
            q == p + 1,
            s < 0x10_0000_0000_0000,
            m == (0x10_0000_0000_0000u64 | s) >> k,
            m << k == 0x10_0000_0000_0000u64 | s,
    ;
}

/// The fields that widen to the binary64 bits `b`, or `None` if there are none.
pub open spec fn narrow(b: u64, ones: u64, bias: u64, digits: u64) -> Option<Fields> {
    let sign = b >> 63;
    let e = (b >> 52) & 0x7FF;
    let s = b & 0xF_FFFF_FFFF_FFFF;
    let k = (52 - digits) as u64;
    let lowest = (1024 - bias - digits) as u64;
    if e == 0 && s == 0 {
        Some(Fields { sign, exponent: 0, significand: 0 })
    } else if e == 0x7FF && (s >> k) << k == s {
        Some(Fields { sign, exponent: ones, significand: s >> k })
    } else if 1023 - bias < e < 1023 - bias + ones && (s >> k) << k == s {
        Some(Fields { sign, exponent: (e + bias - 1023) as u64, significand: s >> k })
    } else if lowest <= e < lowest + digits && ((0x10_0000_0000_0000 | s) >> ((52 - (e - lowest)) as u64)) << ((52
        - (e - lowest)) as u64) == 0x10_0000_0000_0000 | s {
        Some(
            Fields {
                sign,
                exponent: 0,
                significand: (0x10_0000_0000_0000 | s) >> ((52 - (e - lowest)) as u64),
            },
        )
    } else {
        None
    }
}

proof fn lemma_narrow_widen(f: Fields, ones: u64, bias: u64, digits: u64)
    requires
        format_ok(ones, bias, digits),
        fields_ok(f, ones, digits),
    ensures
        narrow(widen(f.sign, f.exponent, f.significand, ones, bias, digits), ones, bias, digits) == Some(f),
{
    let m = f.significand;
    lemma_shift(m, digits);
    let k = (52 - digits) as u64;
    assert(0u64 >> k == 0 && 0u64 << k == 0) by (bit_vector);
    if f.exponent == ones {
        lemma_fields(f.sign, 0x7FF, m << k);
    } else if f.exponent != 0 {
        lemma_fields(f.sign, (f.exponent + 1023 - bias) as u64, m << k);
    } else if m == 0 {
        lemma_fields(f.sign, 0, 0);
    } else {
        lemma_top_bit(m, digits);
        let p = top_bit(m);
        lemma_shift_subnormal(m, p);
        let s = (m << ((52 - p) as u64)) & 0x000F_FFFF_FFFF_FFFF;
        lemma_fields(f.sign, (p + 1024 - bias - digits) as u64, s);
    }
}

proof fn lemma_widen_narrow(b: u64, ones: u64, bias: u64, digits: u64)
    requires
        format_ok(ones, bias, digits),
        narrow(b, ones, bias, digits) is Some,
    ensures
        ({
            let f = narrow(b, ones, bias, digits)->0;
            fields_ok(f, ones, digits) && widen(f.sign, f.exponent, f.significand, ones, bias, digits) == b
        }),
{
    lemma_fields_back(b);
    let f = narrow(b, ones, bias, digits)->0;
    let e = (b >> 52) & 0x7FF;
    let s = b & 0xF_FFFF_FFFF_FFFF;
    lemma_shift_back(s, digits);
    assert(1u64 << 10u64 == 0x400 && 1u64 << 23u64 == 0x80_0000) by (bit_vector);
    let lowest = (1024 - bias - digits) as u64;
    if e == 0 && s == 0 {
    } else if f.exponent == 0 && !(e == 0x7FF) && lowest <= e < lowest + digits {
        let p = (e - lowest) as u64;
        lemma_shift_subnormal_back(s, p);
        lemma_top_bit_is(f.significand, p);
        let q = (p + 1) as u64;
        assert(1u64 << q <= 1u64 << digits) by (bit_vector)
            requires
                q <= digits,
                digits <= 23,
        ;
    }
}

/// The fields of a binary16 number, as `widen_half` takes them.
pub open spec fn half_fields(f: u16) -> Fields {
    let b = f as u64;
    Fields { sign: b >> 15, exponent: (b >> 10) & 0x1F, significand: b & 0x3FF }
}

/// The fields of a binary32 number, as `widen_single` takes them.
pub open spec fn single_fields(f: u32) -> Fields {
    let b = f as u64;
    Fields { sign: b >> 31, exponent: (b >> 23) & 0xFF, significand: b & 0x7F_FFFF }
}

proof fn lemma_half_fields(f: u16)
    ensures
        fields_ok(half_fields(f), 0x1F, 10),
{
    let b = f as u64;
    assert(b >> 15 < 2 && (b >> 10) & 0x1F <= 0x1F && b & 0x3FF < 1u64 << 10u64) by (bit_vector)
        requires
            b < 0x1_0000,
    ;
}

proof fn lemma_single_fields(f: u32)
    ensures
        fields_ok(single_fields(f), 0xFF, 23),
{
    let b = f as u64;
    assert(b >> 31 < 2 && (b >> 23) & 0xFF <= 0xFF && b & 0x7F_FFFF < 1u64 << 23u64) by (bit_vector)
        requires
            b < 0x1_0000_0000,
    ;
}

/// A binary64 number has a binary16 form exactly when `narrow` finds its fields.
pub proof fn lemma_has_half(b: u64)
    ensures
        has_half(b) <==> narrow(b, 0x1F, 15, 10) is Some,
{
    if has_half(b) {
        let f = choose|f: u16| #[trigger] widen_half(f) == b;
        lemma_half_fields(f);
        lemma_narrow_widen(half_fields(f), 0x1F, 15, 10);
    }
    if narrow(b, 0x1F, 15, 10) is Some {
        lemma_widen_narrow(b, 0x1F, 15, 10);
        let g = narrow(b, 0x1F, 15, 10)->0;
        let (s, e, m) = (g.sign, g.exponent, g.significand);
        let c = (s << 15) | (e << 10) | m;
        assert(c < 0x1_0000 && c >> 15 == s && (c >> 10) & 0x1F == e && c & 0x3FF == m) by (bit_vector)
            requires
                c == (s << 15) | (e << 10) | m,
                s < 2,
                e <= 0x1F,
                m < 1u64 << 10u64,
        ;
        assert(half_fields(c as u16) == g);
        assert(widen_half(c as u16) == b);
    }
}

/// A binary64 number has a binary32 form exactly when `narrow` finds its fields.
pub proof fn lemma_has_single(b: u64)
    ensures
        has_single(b) <==> narrow(b, 0xFF, 127, 23) is Some,
{
    if has_single(b) {
        let f = choose|f: u32| #[trigger] widen_single(f) == b;
        lemma_single_fields(f);
        lemma_narrow_widen(single_fields(f), 0xFF, 127, 23);
    }
    if narrow(b, 0xFF, 127, 23) is Some {
        lemma_widen_narrow(b, 0xFF, 127, 23);
        let g = narrow(b, 0xFF, 127, 23)->0;
        let (s, e, m) = (g.sign, g.exponent, g.significand);
        let c = (s << 31) | (e << 23) | m;
        assert(c < 0x1_0000_0000 && c >> 31 == s && (c >> 23) & 0xFF == e && c & 0x7F_FFFF == m) by (bit_vector)
            requires
                c == (s << 31) | (e << 23) | m,
                s < 2,
                e <= 0xFF,
                m < 1u64 << 23u64,
        ;
        assert(single_fields(c as u32) == g);
        assert(widen_single(c as u32) == b);
    }
}

/// No two binary16 numbers widen to the same bits, and no two binary32 numbers do.
pub proof fn theorem_widen_injective()
    ensures
        forall|f: u16, g: u16| #[trigger] widen_half(f) == #[trigger] widen_half(g) ==> f == g,
        forall|f: u32, g: u32| #[trigger] widen_single(f) == #[trigger] widen_single(g) ==> f == g,
{
    assert forall|f: u16, g: u16| #[trigger] widen_half(f) == #[trigger] widen_half(g) implies f == g by {
        lemma_half_fields(f);
        lemma_half_fields(g);
        lemma_narrow_widen(half_fields(f), 0x1F, 15, 10);
        lemma_narrow_widen(half_fields(g), 0x1F, 15, 10);
        let (b, c) = (f as u64, g as u64);
        assert(b == c) by (bit_vector)
            requires
                b < 0x1_0000,
                c < 0x1_0000,
                b >> 15 == c >> 15,
                (b >> 10) & 0x1F == (c >> 10) & 0x1F,
                b & 0x3FF == c & 0x3FF,
        ;
    }
    assert forall|f: u32, g: u32| #[trigger] widen_single(f) == #[trigger] widen_single(g) implies f == g by {
        lemma_single_fields(f);
        lemma_single_fields(g);
        lemma_narrow_widen(single_fields(f), 0xFF, 127, 23);
        lemma_narrow_widen(single_fields(g), 0xFF, 127, 23);
        let (b, c) = (f as u64, g as u64);
        assert(b == c) by (bit_vector)
            requires
                b < 0x1_0000_0000,
                c < 0x1_0000_0000,
                b >> 31 == c >> 31,
                (b >> 23) & 0xFF == (c >> 23) & 0xFF,
                b & 0x7F_FFFF == c & 0x7F_FFFF,
        ;
    }
}

// --- Checkers ---------------------------------------------------------------------------------------

/// `top_bit`, for a significand of at most 23 bits.
fn top_bit_x(m: u64) -> (r: u64)
    requires
        0 < m < 0x80_0000,
    ensures
        r == top_bit(m),
        r < 23,
    decreases m,
{
    proof {
        assert(1u64 << 23u64 == 0x80_0000) by (bit_vector);
        lemma_top_bit(m, 23);
    }
    if m <= 1 {
        0
    } else {
        1 + top_bit_x(m / 2)
    }
}

fn widen_x(sign: u64, exponent: u64, significand: u64, ones: u64, bias: u64, digits: u64) -> (r: u64)
    requires
        format_ok(ones, bias, digits),
        fields_ok(Fields { sign, exponent, significand }, ones, digits),
    ensures
        r == widen(sign, exponent, significand, ones, bias, digits),
{
    if exponent == ones {
        (sign << 63) | (0x7FF << 52) | (significand << (52 - digits))
    } else if exponent != 0 {
        (sign << 63) | ((exponent + 1023 - bias) << 52) | (significand << (52 - digits))
    } else if significand == 0 {
        assert((sign << 63) | (0u64 << 52) | 0 == sign << 63) by (bit_vector);
        sign << 63
    } else {
        proof {
            assert(1u64 << 10u64 == 0x400 && 1u64 << 23u64 == 0x80_0000) by (bit_vector);
        }
        let p = top_bit_x(significand);
        (sign << 63) | ((p + 1024 - bias - digits) << 52) | ((significand << (52 - p)) & 0x000F_FFFF_FFFF_FFFF)
    }
}

/// `widen_half`.
pub fn widen_half_x(f: u16) -> (r: u64)
    ensures
        r == widen_half(f),
{
    proof {
        lemma_half_fields(f);
    }
    let b = f as u64;
    widen_x(b >> 15, (b >> 10) & 0x1F, b & 0x3FF, 0x1F, 15, 10)
}

/// `widen_single`.
pub fn widen_single_x(f: u32) -> (r: u64)
    ensures
        r == widen_single(f),
{
    proof {
        lemma_single_fields(f);
    }
    let b = f as u64;
    widen_x(b >> 31, (b >> 23) & 0xFF, b & 0x7F_FFFF, 0xFF, 127, 23)
}

/// `narrow` finds fields.
fn narrows(b: u64, ones: u64, bias: u64, digits: u64) -> (r: bool)
    requires
        format_ok(ones, bias, digits),
    ensures
        r == narrow(b, ones, bias, digits) is Some,
{
    let e = (b >> 52) & 0x7FF;
    let s = b & 0xF_FFFF_FFFF_FFFF;
    let k = 52 - digits;
    let lowest = 1024 - bias - digits;
    let normal = e == 0x7FF || (1023 - bias < e && e < 1023 - bias + ones);
    if (e == 0 && s == 0) || (normal && (s >> k) << k == s) {
        true
    } else if lowest <= e && e < lowest + digits {
        let k = 52 - (e - lowest);
        ((0x10_0000_0000_0000 | s) >> k) << k == 0x10_0000_0000_0000 | s
    } else {
        false
    }
}

/// `has_half`.
pub fn has_half_x(b: u64) -> (r: bool)
    ensures
        r == has_half(b),
{
    proof {
        lemma_has_half(b);
    }
    narrows(b, 0x1F, 15, 10)
}

/// `has_single`.
pub fn has_single_x(b: u64) -> (r: bool)
    ensures
        r == has_single(b),
{
    proof {
        lemma_has_single(b);
    }
    narrows(b, 0xFF, 127, 23)
}

} // verus!
