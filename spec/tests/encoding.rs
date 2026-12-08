//! Tests for the encoding layer's detection and decoding (decision 0014, points 2 and 3): the
//! byte order marks and appendix F's signatures, and UTF-8 and UTF-16 decoding, compared with
//! Rust's standard library, which decodes as Unicode §3.9 defines.

use pruvo_spec::encoding::Detected;
use pruvo_spec::interp::encoding::{detect_x, utf8_decode_x, utf16_decode_x};

#[test]
fn detection() {
    let cases: &[(&[u8], Detected, usize)] = &[
        (b"", Detected::Utf8, 0),
        (b"<x/>", Detected::Utf8, 0),
        (b"\xEF\xBB\xBF<x/>", Detected::Utf8, 3),
        (b"\xFE\xFF\x00<", Detected::Utf16Be, 2),
        (b"\xFF\xFE<\x00", Detected::Utf16Le, 2),
        (b"\x00<\x00?\x00x", Detected::Utf16BeNoMark, 0),
        (b"<\x00?\x00x\x00", Detected::Utf16LeNoMark, 0),
        (b"\x00<\x00x", Detected::Utf8, 0),
        (b"\x00\x00\xFE\xFF", Detected::Unread, 0),
        (b"\xFF\xFE\x00\x00", Detected::Unread, 0),
        (b"\x00\x00\xFF\xFE", Detected::Unread, 0),
        (b"\xFE\xFF\x00\x00", Detected::Unread, 0),
        (b"\x00\x00\x00<", Detected::Unread, 0),
        (b"<\x00\x00\x00", Detected::Unread, 0),
        (b"\x00\x00<\x00", Detected::Unread, 0),
        (b"\x00<\x00\x00", Detected::Unread, 0),
        (b"\x4C\x6F\xA7\x94", Detected::Unread, 0),
        (b"\xFE", Detected::Utf8, 0),
        (b"\xEF\xBB", Detected::Utf8, 0),
    ];
    for (x, d, n) in cases {
        assert_eq!(detect_x(x), (*d, *n), "detect({x:02X?})");
    }
}

fn utf8_std(x: &[u8]) -> (Vec<u32>, bool) {
    match std::str::from_utf8(x) {
        Ok(s) => (s.chars().map(u32::from).collect(), true),
        Err(e) => {
            let good = std::str::from_utf8(&x[..e.valid_up_to()]).unwrap();
            (good.chars().map(u32::from).collect(), false)
        }
    }
}

fn utf16_std(x: &[u8], be: bool) -> (Vec<u32>, bool) {
    let units: Vec<u16> = x
        .chunks(2)
        .filter(|c| c.len() == 2)
        .map(|c| {
            if be {
                u16::from_be_bytes([c[0], c[1]])
            } else {
                u16::from_le_bytes([c[0], c[1]])
            }
        })
        .collect();
    let mut out = Vec::new();
    for r in char::decode_utf16(units) {
        match r {
            Ok(c) => out.push(u32::from(c)),
            Err(_) => return (out, false),
        }
    }
    (out, x.len().is_multiple_of(2))
}

#[test]
fn utf8_table_3_7() {
    let cases: &[&[u8]] = &[
        b"",
        b"abc",
        "é€𐀀\u{10FFFF}\u{FFFF}".as_bytes(),
        b"\xC0\xAF",
        b"\xC1\xBF",
        b"\xE0\x80\xAF",
        b"\xE0\x9F\xBF",
        b"\xED\xA0\x80",
        b"\xED\xBF\xBF",
        b"\xF0\x80\x80\xAF",
        b"\xF0\x8F\xBF\xBF",
        b"\xF4\x90\x80\x80",
        b"\xF5\x80\x80\x80",
        b"\xF8\x88\x80\x80\x80",
        b"\x80",
        b"a\xE2\x82",
        b"a\xE2\x82\xACb",
        b"<doc>\xED\xA0\x80</doc>",
    ];
    for x in cases {
        assert_eq!(utf8_decode_x(x, 0), utf8_std(x), "utf8({x:02X?})");
    }
    assert_eq!(utf8_decode_x(b"\xEF\xBB\xBFab", 3), utf8_std(b"ab"));
}

#[test]
fn utf16_surrogates() {
    let cases: &[&[u8]] = &[
        b"",
        b"\x00a",
        b"\xD8\x00\xDC\x00",
        b"\xDB\xFF\xDF\xFF",
        b"\xD8\x00",
        b"\xD8\x00\x00a",
        b"\xDC\x00\xD8\x00",
        b"\x00a\x00",
        b"\xFF\xFE",
    ];
    for x in cases {
        assert_eq!(
            utf16_decode_x(x, 0, true),
            utf16_std(x, true),
            "utf16be({x:02X?})"
        );
        assert_eq!(
            utf16_decode_x(x, 0, false),
            utf16_std(x, false),
            "utf16le({x:02X?})"
        );
    }
}

/// Every one- and two-byte input, and a sample of longer ones, decode as the standard library
/// decodes them.
#[test]
fn decoders_match_std() {
    let mut inputs: Vec<Vec<u8>> = Vec::new();
    for a in 0..=255u8 {
        inputs.push(vec![a]);
        for b in 0..=255u8 {
            inputs.push(vec![a, b]);
        }
    }
    let mut seed: u64 = 0x2545_F491_4F6C_DD1D;
    for _ in 0..200_000 {
        let mut v = Vec::new();
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let len = (seed % 7) as usize;
        for _ in 0..len {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let b = (seed >> 24) as u8;
            v.push(match seed % 4 {
                0 => 0x80 | (b & 0x3F),
                1 => 0xC0 | (b & 0x3F),
                2 => b & 0x7F,
                _ => b,
            });
        }
        inputs.push(v);
    }
    for x in &inputs {
        assert_eq!(utf8_decode_x(x, 0), utf8_std(x), "utf8({x:02X?})");
        assert_eq!(
            utf16_decode_x(x, 0, true),
            utf16_std(x, true),
            "utf16be({x:02X?})"
        );
        assert_eq!(
            utf16_decode_x(x, 0, false),
            utf16_std(x, false),
            "utf16le({x:02X?})"
        );
    }
}
