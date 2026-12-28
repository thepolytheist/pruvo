//! Tests for productions [4] `NameStartChar`, [4a] `NameChar` and [5] `Name`
//! (XML 1.0 Fifth Edition §2.3).

use pruvo_xml_spec::interp::names::{is_name, is_name_char, is_name_start_char};

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

#[test]
fn name_start_char_range_boundaries() {
    let cases = [
        (':' as u32, true),
        ('_' as u32, true),
        ('A' as u32, true),
        ('z' as u32, true),
        ('-' as u32, false),
        ('.' as u32, false),
        ('0' as u32, false),
        (0xB7, false),
        (0xBF, false),
        (0xC0, true),
        (0xD7, false), // multiplication sign
        (0xF7, false), // division sign
        (0x2FF, true),
        (0x300, false), // combining marks: NameChar only
        (0x37E, false), // Greek question mark
        (0x1FFF, true),
        (0x2000, false),
        (0x200C, true), // ZWNJ
        (0x200E, false),
        (0x218F, true),
        (0x2190, false),
        (0x3000, false), // ideographic space
        (0x3001, true),
        (0xD7FF, true),
        (0xF8FF, false), // private use
        (0xF900, true),
        (0xFDD0, false), // noncharacters
        (0xFDF0, true),
        (0xFFFD, true),
        (0xFFFE, false),
        (0x10000, true),
        (0xEFFFF, true),
        (0xF0000, false),
        (0x10FFFF, false),
    ];
    for (c, expected) in cases {
        assert_eq!(is_name_start_char(c), expected, "{c:#x}");
    }
}

#[test]
fn name_char_adds_digits_and_combining_marks() {
    for c in ['-', '.', '0', '9']
        .map(u32::from)
        .into_iter()
        .chain([0xB7, 0x300, 0x36F, 0x203F, 0x2040])
    {
        assert!(!is_name_start_char(c) && is_name_char(c), "{c:#x}");
    }
    for c in [0x2F, 0x3B, 0x3E, 0x370] {
        assert_eq!(is_name_char(c), is_name_start_char(c), "{c:#x}");
    }
    assert!(!is_name_char(0x2041));
}

#[test]
fn names() {
    for ok in [
        "a",
        "_",
        ":",
        "a:b",
        "x-1.2",
        "élément",
        "日本語",
        "a\u{300}",
    ] {
        assert!(is_name(&cps(ok)), "{ok:?} should be a Name");
    }
    for bad in [
        "",
        "1a",
        "-a",
        ".a",
        "\u{300}a",
        "a b",
        "a>",
        "a/",
        "a\u{2041}",
    ] {
        assert!(!is_name(&cps(bad)), "{bad:?} should not be a Name");
    }
}
