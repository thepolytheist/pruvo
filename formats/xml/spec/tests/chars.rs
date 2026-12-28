//! Boundary tests for production [2] `Char` (XML 1.0 Fifth Edition §2.2).

use pruvo_xml_spec::interp::chars::is_char;

#[test]
fn accepts_allowed_whitespace() {
    for c in [0x9, 0xA, 0xD] {
        assert!(is_char(c), "{c:#x}");
    }
}

#[test]
fn rejects_other_c0_controls() {
    for c in (0x0..0x20).filter(|c| ![0x9, 0xA, 0xD].contains(c)) {
        assert!(!is_char(c), "{c:#x}");
    }
}

#[test]
fn range_boundaries() {
    let cases = [
        (0x20, true),
        (0xD7FF, true),
        (0xD800, false), // surrogates are never characters
        (0xDFFF, false),
        (0xE000, true),
        (0xFFFD, true),
        (0xFFFE, false),
        (0xFFFF, false),
        (0x10000, true),
        (0x10FFFF, true),
        (0x110000, false),
        (u32::MAX, false),
    ];
    for (c, expected) in cases {
        assert_eq!(is_char(c), expected, "{c:#x}");
    }
}
