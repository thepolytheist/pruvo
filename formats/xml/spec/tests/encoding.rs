//! Tests for the encoding layer's detection and decoding (decision 0014, points 2 and 3): the
//! byte order marks and appendix F's signatures, and UTF-8 and UTF-16 decoding, compared with
//! Rust's standard library, which decodes as Unicode §3.9 defines; and the declared encoding,
//! its agreement with the detected encoding, and the outcome of a document given as bytes
//! (points 1 and 4 to 8).

use pruvo_xml_spec::encoding::Detected;
use pruvo_xml_spec::expansion::DEFAULT_BUDGET;
use pruvo_xml_spec::interp::encoding::{
    bytes_chars_x, declared_name_x, detect_x, utf8_decode_x, utf16_decode_x,
};
use pruvo_xml_spec::interp::outcome::{OutcomeX, bytes_result};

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

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

fn declared(s: &str) -> Option<String> {
    let c = cps(s);
    declared_name_x(&c).map(|(i, j)| {
        c[i..j]
            .iter()
            .map(|&u| char::from_u32(u).unwrap())
            .collect()
    })
}

#[test]
fn declared_encoding() {
    let cases: &[(&str, Option<&str>)] = &[
        ("<x/>", None),
        ("<?xml version='1.0'?><x/>", None),
        ("<?xml version='1.0' encoding='UTF-8'?><x/>", Some("UTF-8")),
        (
            "<?xml version=\"1.0\" encoding=\"utf-16\" standalone='yes' ?>",
            Some("utf-16"),
        ),
        (
            "<?xml  version = '1.0'  encoding = 'a.b_c-9' ?>",
            Some("a.b_c-9"),
        ),
        (
            "<?xml version='1.0' encoding='encoding'?>",
            Some("encoding"),
        ),
        // Not a match of [23]: no declaration.
        ("<?xml encoding='UTF-16'?><x/>", None),
        ("<?xml version='1.0' encoding='_UTF-8'?><x/>", None),
        (
            "<?xml version='1.0' encoding='UTF-16' standalone='maybe'?>",
            None,
        ),
        ("<?xml version='1.0' encoding='UTF-16'", None),
        ("<?xml version='1.0' encoding='UTF-16'?", None),
        (
            "<?xml version='1.0' standalone='yes' encoding='UTF-16'?>",
            None,
        ),
        ("<?xml version='1.0'encoding='UTF-16'?>", None),
    ];
    for (s, want) in cases {
        assert_eq!(declared(s).as_deref(), *want, "declared({s:?})");
    }
}

fn verdict(x: &[u8]) -> String {
    match bytes_chars_x(x) {
        Ok(c) => format!(
            "ok {}",
            c.iter()
                .map(|&u| char::from_u32(u).unwrap())
                .collect::<String>()
        ),
        Err(r) => r.id().to_string(),
    }
}

fn be(s: &str) -> Vec<u8> {
    s.encode_utf16().flat_map(|u| u.to_be_bytes()).collect()
}

fn le(s: &str) -> Vec<u8> {
    s.encode_utf16().flat_map(|u| u.to_le_bytes()).collect()
}

fn cat(a: &[u8], b: &[u8]) -> Vec<u8> {
    [a, b].concat()
}

/// Decision 0014, points 5 to 7: agreement and the order of the three rules.
#[test]
fn agreement() {
    let d = |n: &str| format!("<?xml version='1.0' encoding='{n}'?><x/>");
    let cases: Vec<(Vec<u8>, &str)> = vec![
        (b"<x/>".to_vec(), "ok <x/>"),
        (d("UTF-8").into_bytes(), "ok"),
        (d("utf-8").into_bytes(), "ok"),
        (cat(b"\xEF\xBB\xBF", d("UTF-8").as_bytes()), "ok"),
        (cat(b"\xFE\xFF", &be(&d("UTF-16"))), "ok"),
        (cat(b"\xFF\xFE", &le(&d("Utf-16"))), "ok"),
        (cat(b"\xFE\xFF", &be("<x/>")), "ok <x/>"),
        (be(&d("UTF-16BE")), "ok"),
        (le(&d("utf-16le")), "ok"),
        // Mismatches.
        (d("UTF-16").into_bytes(), "ENC-DECLARATION-MISMATCH"),
        (d("UTF-16BE").into_bytes(), "ENC-DECLARATION-MISMATCH"),
        (
            cat(b"\xEF\xBB\xBF", d("ISO-8859-1").as_bytes()),
            "ENC-DECLARATION-MISMATCH",
        ),
        (
            cat(b"\xFE\xFF", &be(&d("UTF-8"))),
            "ENC-DECLARATION-MISMATCH",
        ),
        (
            cat(b"\xFE\xFF", &be(&d("UTF-16BE"))),
            "ENC-DECLARATION-MISMATCH",
        ),
        (
            cat(b"\xFE\xFF", &be(&d("UTF-16LE"))),
            "ENC-DECLARATION-MISMATCH",
        ),
        (be(&d("UTF-16")), "ENC-DECLARATION-MISMATCH"),
        (be(&d("UTF-16LE")), "ENC-DECLARATION-MISMATCH"),
        (be("<?pi?><x/>"), "ENC-DECLARATION-MISMATCH"),
        // Encodings v1 does not read.
        (d("ISO-8859-1").into_bytes(), "OUT-OF-SCOPE-ENCODING"),
        (d("US-ASCII").into_bytes(), "OUT-OF-SCOPE-ENCODING"),
        (d("UTF8").into_bytes(), "OUT-OF-SCOPE-ENCODING"),
        (be(&d("ISO-10646-UCS-2")), "OUT-OF-SCOPE-ENCODING"),
        (
            b"\x00\x00\x00<\x00\x00\x00x".to_vec(),
            "OUT-OF-SCOPE-ENCODING",
        ),
        (
            b"\xFF\xFE\x00\x00<\x00\x00\x00".to_vec(),
            "OUT-OF-SCOPE-ENCODING",
        ),
        (b"\x4C\x6F\xA7\x94".to_vec(), "OUT-OF-SCOPE-ENCODING"),
        // Illegal bytes, after the declaration is checked.
        (b"<x>\xC0\xAF</x>".to_vec(), "ENC-ILLEGAL-BYTE-SEQUENCE"),
        (
            cat(d("UTF-8").as_bytes(), b"\xFF"),
            "ENC-ILLEGAL-BYTE-SEQUENCE",
        ),
        (
            cat(d("UTF-16").as_bytes(), b"\xFF"),
            "ENC-DECLARATION-MISMATCH",
        ),
        (
            cat(d("ISO-8859-1").as_bytes(), b"\xE9"),
            "OUT-OF-SCOPE-ENCODING",
        ),
        (
            cat(b"\xFE\xFF", &cat(&be("<x/>"), b"\x00")),
            "ENC-ILLEGAL-BYTE-SEQUENCE",
        ),
        (cat(b"\xFE\xFF", b"\xDC\x00"), "ENC-ILLEGAL-BYTE-SEQUENCE"),
        // A malformed declaration declares nothing: the grammar rejects it later.
        (
            b"<?xml encoding='ASCII' ?><x/>".to_vec(),
            "ok <?xml encoding='ASCII' ?><x/>",
        ),
    ];
    for (x, want) in &cases {
        let got = verdict(x);
        if *want == "ok" {
            assert!(got.starts_with("ok "), "bytes {x:02X?}: {got}");
        } else {
            assert_eq!(got, *want, "bytes {x:02X?}");
        }
    }
}

fn outcome(x: &[u8]) -> String {
    match bytes_result(x, DEFAULT_BUDGET) {
        OutcomeX::Accepted(_) => "accepted".to_string(),
        OutcomeX::NotWellFormed(r) => r.id().to_string(),
        OutcomeX::Unsupported(r) => format!("unsupported {}", r.id()),
        OutcomeX::ResourceLimit(_) => "limit".to_string(),
    }
}

/// The three W3C suite documents of ledger 0026, and the end-to-end outcome of bytes.
#[test]
fn ledger_0026_and_outcomes() {
    // rmt-e2e-61: UTF-8 bytes, declared UTF-16, no mark.
    let e61 = b"<?xml version=\"1.0\" encoding=\"UTF-16\"?>\n<root/>\n";
    assert_eq!(outcome(e61), "ENC-DECLARATION-MISMATCH");
    // hst-lhs-007: a UTF-8 mark, declared ISO-8859-1.
    let lhs7 = b"\xEF\xBB\xBF<?xml version='1.0' encoding='iso-8859-1'?><x/>\n";
    assert_eq!(outcome(lhs7), "ENC-DECLARATION-MISMATCH");
    // hst-lhs-008: a UTF-16BE mark, declared UTF-8.
    let lhs8 = cat(
        b"\xFE\xFF",
        &be("<?xml version='1.0' encoding='utf-8'?><x/>"),
    );
    assert_eq!(outcome(&lhs8), "ENC-DECLARATION-MISMATCH");
    // An encoding v1 does not read gives no verdict (decision 0031).
    assert_eq!(
        outcome(b"<?xml version='1.0' encoding='iso-8859-1'?><x/>"),
        "unsupported OUT-OF-SCOPE-ENCODING"
    );
    // Through to the document's own rules.
    assert_eq!(outcome(b"<x/>"), "accepted");
    assert_eq!(
        outcome(&cat(b"\xFF\xFE", &le("<x>\u{10000}</x>"))),
        "accepted"
    );
    assert_eq!(outcome(b"<?xml encoding='ASCII' ?><x/>"), "P-1-DOCUMENT");
    assert_eq!(
        outcome(b"<doc>\xED\xA0\x80</doc>"),
        "ENC-ILLEGAL-BYTE-SEQUENCE"
    );
    assert_eq!(outcome(b"\x00<doc/>"), "P-1-DOCUMENT");
}
