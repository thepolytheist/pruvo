//! Decision 0024, item 5: what each caller-named encoding gives the verified parser.

use pruvo_preload::encoding::{EncodingError, document_name, prepare};

fn utf16le(s: &str) -> Vec<u8> {
    s.encode_utf16().flat_map(u16::to_le_bytes).collect()
}

fn utf16be(s: &str) -> Vec<u8> {
    s.encode_utf16().flat_map(u16::to_be_bytes).collect()
}

fn utf32(s: &str, le: bool) -> Vec<u8> {
    s.chars()
        .flat_map(|c| {
            let u = c as u32;
            if le { u.to_le_bytes() } else { u.to_be_bytes() }
        })
        .collect()
}

const DOC: &str = "<a b='\u{e9}\u{100}'>\u{1F600}</a>";

#[test]
fn no_name_and_utf8_pass_unchanged() {
    let b = DOC.as_bytes();
    assert_eq!(prepare(b, None).unwrap().as_ref(), b);
    assert_eq!(prepare(b, Some("utf-8")).unwrap().as_ref(), b);
    // Unchanged even when the bytes are not UTF-8: the verified parser rejects them itself.
    assert_eq!(prepare(&[0xFF], Some("UTF-8")).unwrap().as_ref(), &[0xFF]);
}

#[test]
fn utf16_with_its_mark_passes_unchanged() {
    let mut le = vec![0xFF, 0xFE];
    le.extend(utf16le(DOC));
    let mut be = vec![0xFE, 0xFF];
    be.extend(utf16be(DOC));
    assert_eq!(prepare(&le, Some("UTF-16LE")).unwrap().as_ref(), &le[..]);
    assert_eq!(prepare(&be, Some("UTF-16BE")).unwrap().as_ref(), &be[..]);
    assert_eq!(prepare(&le, Some("UTF-16")).unwrap().as_ref(), &le[..]);
}

#[test]
fn utf16_without_a_mark_is_converted() {
    assert_eq!(
        prepare(&utf16le(DOC), Some("UTF-16LE")).unwrap().as_ref(),
        DOC.as_bytes()
    );
    assert_eq!(
        prepare(&utf16be(DOC), Some("utf-16be")).unwrap().as_ref(),
        DOC.as_bytes()
    );
    // Plain UTF-16 without a mark says nothing about the byte order.
    assert!(matches!(
        prepare(&utf16le(DOC), Some("UTF-16")),
        Err(EncodingError::Unsupported(_))
    ));
}

#[test]
fn latin1_and_utf32_are_converted() {
    let latin = "<a>caf\u{e9}</a>";
    let bytes: Vec<u8> = latin.chars().map(|c| c as u8).collect();
    assert_eq!(
        prepare(&bytes, Some("ISO-8859-1")).unwrap().as_ref(),
        latin.as_bytes()
    );
    assert_eq!(
        prepare(&utf32(DOC, true), Some("UTF-32LE"))
            .unwrap()
            .as_ref(),
        DOC.as_bytes()
    );
    assert_eq!(
        prepare(&utf32(DOC, false), Some("UTF-32BE"))
            .unwrap()
            .as_ref(),
        DOC.as_bytes()
    );
}

#[test]
fn bad_units_are_invalid() {
    // An odd byte count, an unpaired surrogate, a code point past U+10FFFF.
    let odd = &utf16le(DOC)[1..];
    assert!(matches!(
        prepare(odd, Some("UTF-16LE")),
        Err(EncodingError::Invalid(_))
    ));
    assert!(matches!(
        prepare(&[0x00, 0xD8, 0x41, 0x00], Some("UTF-16LE")),
        Err(EncodingError::Invalid(_))
    ));
    assert!(matches!(
        prepare(&0x11_0000u32.to_le_bytes(), Some("UTF-32LE")),
        Err(EncodingError::Invalid(_))
    ));
}

#[test]
fn a_converted_declaration_of_encoding_is_refused() {
    let declared = "<?xml version='1.0' encoding='UTF-16'?><a/>";
    assert!(matches!(
        prepare(&utf16le(declared), Some("UTF-16LE")),
        Err(EncodingError::DeclaredAfterConversion(_))
    ));
    // A declaration without an encoding, or text that merely mentions one, is fine.
    for ok in [
        "<?xml version='1.0'?><a/>",
        "<a>encoding</a>",
        "<?xml-stylesheet x?><a/>",
    ] {
        assert_eq!(
            prepare(&utf16le(ok), Some("UTF-16LE")).unwrap().as_ref(),
            ok.as_bytes(),
            "{ok}"
        );
    }
}

#[test]
fn other_names_are_refused() {
    for name in ["ASCII", "Shift_JIS", "UTF-7", "EBCDIC", ""] {
        assert!(
            matches!(
                prepare(b"<a/>", Some(name)),
                Err(EncodingError::Unsupported(_))
            ),
            "{name}"
        );
    }
}

#[test]
fn utf8_named_is_not_detected_as_another() {
    // A UTF-16 byte order mark is not UTF-8, and UTF-16 without one starts with `<` then NUL.
    let bom16: &[u8] = b"\xFF\xFE<\0a\0/\0>\0";
    let plain16: &[u8] = b"<\0?\0x\0m\0l\0 \0?\0>\0<\0a\0/\0>\0";
    assert!(matches!(
        prepare(b"\0\0\0<\0\0\0a", Some("UTF-8")),
        Err(EncodingError::Invalid(_))
    ));
    for name in ["UTF-8", "UTF8", "utf-8"] {
        assert!(matches!(
            prepare(bom16, Some(name)),
            Err(EncodingError::Invalid(_))
        ));
        assert!(matches!(
            prepare(plain16, Some(name)),
            Err(EncodingError::Invalid(_))
        ));
    }
    assert_eq!(
        prepare(b"<a>\xC3\xA9</a>", Some("UTF-8")).unwrap().as_ref(),
        b"<a>\xC3\xA9</a>"
    );
    assert_eq!(
        prepare(b"\xEF\xBB\xBF<a/>", Some("UTF-8"))
            .unwrap()
            .as_ref(),
        b"\xEF\xBB\xBF<a/>"
    );
}

#[test]
fn document_name_is_libxml2s() {
    for n in ["UTF-8", "utf8", "Utf-8"] {
        assert_eq!(document_name(n), "UTF-8");
    }
    for n in ["latin1", "UTF-16LE", "utf-16", "UTF-32BE"] {
        assert_eq!(document_name(n), n);
    }
}
