//! Floating-point numbers of the three widths, RFC 8949 §3.3, on their bits.
//!
//! A number is compared after it is widened to binary64, which holds every binary16 and binary32 value
//! exactly (IEEE 754-2019 §3.4, Table 3.5). Widening is arithmetic on the sign, exponent and
//! significand fields, so no operation here rounds.

use vstd::prelude::*;

verus! {

/// The position of the highest bit that is set in `m`, for `m > 0`.
pub open spec fn top_bit(m: u64) -> u64
    decreases m,
{
    if m <= 1 {
        0
    } else {
        (1 + top_bit(m / 2)) as u64
    }
}

/// The bits of a binary64 number: its sign, biased exponent and significand fields.
pub open spec fn double_bits(sign: u64, exponent: u64, significand: u64) -> u64 {
    (sign << 63) | (exponent << 52) | significand
}

/// The fields of a binary16 or binary32 number, widened to binary64. `exponent` is biased by `bias`,
/// and all ones in it is `ones`. The significand field has `digits` bits.
///
/// - All ones: an infinity, or a NaN, whose significand gets zeros at its right (§4.1).
/// - Not zero: a normal number. Only the bias changes, to 1023.
/// - Zero: zero, or the subnormal number `significand * 2^(1 - bias - digits)`. Its highest bit, at
///   `p`, becomes the implicit one of a normal binary64 number.
pub open spec fn widen(sign: u64, exponent: u64, significand: u64, ones: u64, bias: u64, digits: u64) -> u64 {
    if exponent == ones {
        double_bits(sign, 0x7FF, significand << ((52 - digits) as u64))
    } else if exponent != 0 {
        double_bits(sign, (exponent + 1023 - bias) as u64, significand << ((52 - digits) as u64))
    } else if significand == 0 {
        double_bits(sign, 0, 0)
    } else {
        let p = top_bit(significand);
        double_bits(
            sign,
            (p + 1024 - bias - digits) as u64,
            (significand << ((52 - p) as u64)) & 0x000F_FFFF_FFFF_FFFF,
        )
    }
}

/// The binary64 bits of the binary16 number `f`, §3.3, Appendix D: 1 sign bit, 5 exponent bits biased
/// by 15, and 10 significand bits.
pub open spec fn widen_half(f: u16) -> u64 {
    let b = f as u64;
    widen(b >> 15, (b >> 10) & 0x1F, b & 0x3FF, 0x1F, 15, 10)
}

/// The binary64 bits of the binary32 number `f`, §3.3: 1 sign bit, 8 exponent bits biased by 127, and
/// 23 significand bits.
pub open spec fn widen_single(f: u32) -> u64 {
    let b = f as u64;
    widen(b >> 31, (b >> 23) & 0xFF, b & 0x7F_FFFF, 0xFF, 127, 23)
}

/// The binary64 bits of -0.0.
pub open spec fn minus_zero() -> u64 {
    0x8000_0000_0000_0000
}

/// Two binary64 numbers are the same map key, §5.6.1: "numerically equal (specifically, -0.0 is equal
/// to 0.0)", or NaNs with the same significand and, by erratum 8589, the same sign. Apart from the two
/// zeros, numbers that are equal have the same bits, and so do such NaNs.
pub open spec fn same_number(a: u64, b: u64) -> bool {
    a == b || ((a == 0 || a == minus_zero()) && (b == 0 || b == minus_zero()))
}

} // verus!
