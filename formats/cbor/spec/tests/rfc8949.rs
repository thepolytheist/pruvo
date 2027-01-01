//! The checker, which is proven to give the specification's outcome, on RFC 8949's own examples and on
//! one input for each rule. So these tests are of the specification.

use pruvo_cbor_spec::interp::outcome::{check_deterministic, check_valid, check_well_formed};
use pruvo_cbor_spec::interp::result::{ItemX, OutcomeX};
use pruvo_cbor_spec::interp::valid::float_bits_x;
use pruvo_cbor_spec::rules::{Limit, Rule};

const DEPTH: usize = 256;

fn bytes(hex: &str) -> Vec<u8> {
    (0..hex.len() / 2)
        .map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}

fn id(r: &OutcomeX) -> &'static str {
    match r {
        OutcomeX::Accepted(_) => "ok",
        OutcomeX::Rejected(rule) => rule.id(),
        OutcomeX::ResourceLimit(limit) => limit.id(),
    }
}

/// The outcome at the three levels.
fn levels(hex: &str) -> [&'static str; 3] {
    let x = bytes(hex);
    [
        id(&check_well_formed(&x, DEPTH)),
        id(&check_valid(&x, DEPTH)),
        id(&check_deterministic(&x, DEPTH)),
    ]
}

/// Not well-formed, so the same rule at every level.
fn malformed(hex: &str, rule: Rule) {
    assert_eq!(levels(hex), [rule.id(); 3], "{hex}");
}

/// Well-formed, but not valid.
fn invalid(hex: &str, rule: Rule) {
    assert_eq!(levels(hex), ["ok", rule.id(), rule.id()], "{hex}");
}

/// Valid, but not deterministic.
fn loose(hex: &str, rule: Rule) {
    assert_eq!(levels(hex), ["ok", "ok", rule.id()], "{hex}");
}

fn deterministic(hex: &str) {
    assert_eq!(levels(hex), ["ok"; 3], "{hex}");
}

/// RFC 8949 Appendix A, Table 6: all 81 examples are valid.
#[test]
fn appendix_a() {
    let examples = "\
        00 01 0a 17 1818 1819 1864 1903e8 1a000f4240 1b000000e8d4a51000 1bffffffffffffffff \
        c249010000000000000000 3bffffffffffffffff c349010000000000000000 20 29 3863 3903e7 \
        f90000 f98000 f93c00 fb3ff199999999999a f93e00 f97bff fa47c35000 fa7f7fffff \
        fb7e37e43c8800759c f90001 f90400 f9c400 fbc010666666666666 f97c00 f97e00 f9fc00 \
        fa7f800000 fa7fc00000 faff800000 fb7ff0000000000000 fb7ff8000000000000 \
        fbfff0000000000000 f4 f5 f6 f7 f0 f8ff c074323031332d30332d32315432303a30343a30305a \
        c11a514b67b0 c1fb41d452d9ec200000 d74401020304 d818456449455446 \
        d82076687474703a2f2f7777772e6578616d706c652e636f6d 40 4401020304 60 6161 6449455446 \
        62225c 62c3bc 63e6b0b4 64f0908591 80 83010203 8301820203820405 \
        98190102030405060708090a0b0c0d0e0f101112131415161718181819 a0 a201020304 \
        a26161016162820203 826161a161626163 a56161614161626142616361436164614461656145 \
        5f42010243030405ff 7f657374726561646d696e67ff 9fff 9f018202039f0405ffff \
        9f01820203820405ff 83018202039f0405ff 83019f0203ff820405 \
        9f0102030405060708090a0b0c0d0e0f101112131415161718181819ff bf61610161629f0203ffff \
        826161bf61626163ff bf6346756ef563416d7421ff";
    let mut n = 0;
    for hex in examples.split_whitespace() {
        assert_eq!(levels(hex)[1], "ok", "{hex}");
        n += 1;
    }
    assert_eq!(n, 81);
}

/// RFC 8949 Appendix F.1: every example breaks the rule that its heading names.
#[test]
fn appendix_f() {
    let examples = [
        // End of input in a head
        (
            Rule::Truncated,
            "18 19 1a 1b 1901 1a0102 1b01020304050607 38 58 78 98 9a01ff00 b8 d8 f8 f900 \
             fa0000 fb000000",
        ),
        // Definite-length strings with short data
        (
            Rule::Truncated,
            "41 61 5affffffff00 5bffffffffffffffff010203 7affffffff00 \
             7b7fffffffffffffff010203",
        ),
        // Definite-length maps and arrays not closed with enough items
        (
            Rule::Truncated,
            "81 818181818181818181 8200 a1 a20102 a100 a2000000",
        ),
        // Tag number not followed by tag content
        (Rule::Truncated, "c0"),
        // Indefinite-length strings not closed by a "break" stop code
        (Rule::Truncated, "5f4100 7f6100"),
        // Indefinite-length maps and arrays not closed by a "break" stop code
        (
            Rule::Truncated,
            "9f 9f0102 bf bf01020102 819f 9f8000 9f9f9f9f9fffffffff 9f819f819f9fffffff",
        ),
        // Reserved additional information values
        (
            Rule::ReservedInfo,
            "1c 1d 1e 3c 3d 3e 5c 5d 5e 7c 7d 7e 9c 9d 9e bc bd be dc dd de fc fd fe",
        ),
        // Reserved two-byte encodings of simple values
        (Rule::SimpleValue, "f800 f801 f818 f81f"),
        // Indefinite-length string chunks not of the correct type
        (
            Rule::StringChunk,
            "5f00ff 5f21ff 5f6100ff 5f80ff 5fa0ff 5fc000ff 5fe0ff 7f4100ff",
        ),
        // Indefinite-length string chunks not definite length
        (Rule::StringChunk, "5f5f4100ffff 7f7f6100ffff"),
        // Break occurring on its own outside of an indefinite-length item
        (Rule::Break, "ff"),
        // Break occurring in a definite-length array or map or a tag
        (
            Rule::Break,
            "81ff 8200ff a1ff a1ff00 a100ff a20000ff 9f81ff 9f829f819f9fffffffff",
        ),
        // Break in an indefinite-length map that would lead to an odd number of items (bre
        (Rule::Break, "bf00ff bf000000ff"),
        // Reserved additional information 31 with major type 0, 1 or 6
        (Rule::IndefiniteLength, "1f 3f df"),
    ];
    let mut n = 0;
    for (rule, inputs) in examples {
        for hex in inputs.split_whitespace() {
            malformed(hex, rule);
            n += 1;
        }
    }
    assert_eq!(n, 94);
}

// One test for each rule, named after it.

#[test]
fn cbor_truncated() {
    malformed("", Rule::Truncated);
    malformed("f8", Rule::Truncated);
    // A length that no memory holds needs no memory to reject.
    malformed("5bffffffffffffffff", Rule::Truncated);
    malformed("bbffffffffffffffff", Rule::Truncated);
}

#[test]
fn cbor_trailing_data() {
    malformed("0000", Rule::TrailingData);
    malformed("00ff", Rule::TrailingData);
}

#[test]
fn cbor_reserved_info() {
    malformed("1c", Rule::ReservedInfo);
    // The first byte that no item can have decides, in a chunk too.
    malformed("5f1c", Rule::ReservedInfo);
    malformed("81fe", Rule::ReservedInfo);
}

#[test]
fn cbor_simple_value() {
    malformed("f814", Rule::SimpleValue);
    malformed("f81f", Rule::SimpleValue);
    deterministic("f820");
}

#[test]
fn cbor_string_chunk() {
    malformed("5f81", Rule::StringChunk);
    malformed("5f6161ff", Rule::StringChunk);
    malformed("7f7fffff", Rule::StringChunk);
}

#[test]
fn cbor_break() {
    malformed("ff", Rule::Break);
    malformed("bf00ff", Rule::Break);
}

#[test]
fn cbor_indefinite_length() {
    malformed("1f", Rule::IndefiniteLength);
    malformed("5fdf", Rule::IndefiniteLength);
}

#[test]
fn cbor_utf8() {
    invalid("61ff", Rule::Utf8);
    // A surrogate, and an overlong form.
    invalid("63eda080", Rule::Utf8);
    invalid("62c080", Rule::Utf8);
    // U+00E9 divided between two chunks.
    invalid("7f61c361a9ff", Rule::Utf8);
    loose("7f62c3a9ff", Rule::DetLength);
    // UTF-8 comes before duplicate keys, wherever each is.
    invalid("82a20000000061ff", Rule::Utf8);
}

#[test]
fn cbor_duplicate_key() {
    invalid("a200000000", Rule::DuplicateKey);
    // 0 in two widths, "a" whole and in a chunk, 1.0 in two widths, and 0.0 with -0.0.
    invalid("a20000180000", Rule::DuplicateKey);
    invalid("a26161007f6161ff00", Rule::DuplicateKey);
    invalid("a2f93c0000fa3f80000000", Rule::DuplicateKey);
    invalid("a2f9000000f9800000", Rule::DuplicateKey);
    // Two maps with the same pairs in another order.
    invalid("a2a20001020300a20203000100", Rule::DuplicateKey);
    // Inside a tag in an array.
    invalid("81c0a200000000", Rule::DuplicateKey);
    // Keys that are not equal: 1 and 1.0, 5 and the bignum 5, "a" and h'61', [1, 2] and [2, 1].
    deterministic("a20100f93c0000");
    deterministic("a20500c2410500");
    deterministic("a2416100616100");
    deterministic("a28201020082020100");
    // NaNs of another payload or sign, by erratum 8589.
    deterministic("a2f97e0000f97e0100");
    deterministic("a2f97e0000f9fe0000");
}

#[test]
fn cbor_det_argument() {
    for hex in [
        "1817",
        "190018",
        "1a00000100",
        "1b0000000000010000",
        "580100",
        "980100",
        "b8010000",
        "d80000",
    ] {
        loose(hex, Rule::DetArgument);
    }
    for hex in ["17", "1818", "190100", "1a00010000", "1b0000000100000000"] {
        deterministic(hex);
    }
    // Tags are not interpreted, so a bignum that fits in an integer passes (ledger 0002).
    deterministic("c24105");
}

#[test]
fn cbor_det_float() {
    // 1.0, 0.1f32, infinity, a NaN, and the least subnormal numbers of binary16 and binary32.
    loose("fa3f800000", Rule::DetFloat);
    loose("fb3ff0000000000000", Rule::DetFloat);
    loose("fb3fb99999a0000000", Rule::DetFloat);
    loose("fa7f800000", Rule::DetFloat);
    loose("fb7ff8000000000000", Rule::DetFloat);
    loose("fa33800000", Rule::DetFloat);
    loose("fb36a0000000000000", Rule::DetFloat);
    for hex in [
        "f93c00",
        "fa3dcccccd",
        "fb3fb999999999999a",
        "fa33000000",
        "fb3690000000000000",
    ] {
        deterministic(hex);
    }
    // A payload that does not fit keeps its width.
    deterministic("fa7fc00001");
}

#[test]
fn cbor_det_length() {
    for hex in ["5fff", "7fff", "9fff", "bfff", "c09fff"] {
        loose(hex, Rule::DetLength);
    }
}

#[test]
fn cbor_det_key_order() {
    loose("a201000000", Rule::DetKeyOrder);
    // The order of §4.2.1: 10, 100, -1, "z", "aa", [100], [-1], false.
    deterministic("a80a001864002000617a006261610081186400812000f400");
    // §4.2.3's older order puts the shorter -1 before 100.
    loose("a30a002000186400", Rule::DetKeyOrder);
}

#[test]
fn limit_nesting_depth() {
    let limited = |hex: &str, d: usize| id(&check_well_formed(&bytes(hex), d));
    assert_eq!(limited("00", 0), "ok");
    assert_eq!(limited("80", 0), Limit::NestingDepth.id());
    assert_eq!(limited("c100", 0), Limit::NestingDepth.id());
    assert_eq!(limited("8180", 1), Limit::NestingDepth.id());
    assert_eq!(limited("8180", 2), "ok");
    // The chunks of a string are not a level.
    assert_eq!(limited("5f4100ff", 0), "ok");
    // Malformed input is malformed at any depth, and the stack is not at risk.
    let mut deep = vec![0x81u8; 1_000_000];
    assert!(matches!(
        check_well_formed(&deep, 1),
        OutcomeX::Rejected(Rule::Truncated)
    ));
    deep.push(0);
    assert!(matches!(
        check_well_formed(&deep, 1),
        OutcomeX::ResourceLimit(Limit::NestingDepth)
    ));
}

/// Widening agrees with the processor's: every binary16 number, through its value, and a sample of the
/// binary32 ones.
#[test]
fn widening() {
    for bits in 0..=u16::MAX {
        let (sign, e, m) = (
            bits >> 15,
            i32::from(bits >> 10 & 31),
            f64::from(bits & 1023),
        );
        let size = match e {
            31 if m == 0.0 => f64::INFINITY,
            31 => continue,
            0 => m * 2f64.powi(-24),
            _ => (1024.0 + m) * 2f64.powi(e - 25),
        };
        let value = if sign == 1 { -size } else { size };
        assert_eq!(
            float_bits_x(&ItemX::Half(bits)),
            Some(value.to_bits()),
            "{bits:04x}"
        );
    }
    for i in 0..=u32::MAX / 65_521 {
        let f = f32::from_bits(i * 65_521);
        if !f.is_nan() {
            assert_eq!(
                float_bits_x(&ItemX::Single(f.to_bits())),
                Some(f64::from(f).to_bits())
            );
        }
    }
}
