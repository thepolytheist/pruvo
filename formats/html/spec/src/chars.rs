//! Classes of characters, as the Infra Standard (§4.5, "Code points") names them. A character is a
//! code point, and `None` is the end of the input, which the standard writes as "EOF".

use vstd::prelude::*;

verus! {

/// ASCII whitespace, without U+000D: the input has none once its newlines are normalized. The
/// tokenizer's states list these four characters one by one.
pub open spec fn space(c: u32) -> bool {
    c == 0x9 || c == 0xA || c == 0xC || c == 0x20
}

/// ASCII digit.
pub open spec fn digit(c: u32) -> bool {
    0x30 <= c <= 0x39
}

/// ASCII upper hex digit that is not a digit: `A` to `F`.
pub open spec fn upper_hex(c: u32) -> bool {
    0x41 <= c <= 0x46
}

/// ASCII lower hex digit that is not a digit: `a` to `f`.
pub open spec fn lower_hex(c: u32) -> bool {
    0x61 <= c <= 0x66
}

/// ASCII upper alpha.
pub open spec fn upper(c: u32) -> bool {
    0x41 <= c <= 0x5A
}

/// ASCII lower alpha.
pub open spec fn lower(c: u32) -> bool {
    0x61 <= c <= 0x7A
}

/// ASCII alpha.
pub open spec fn alpha(c: u32) -> bool {
    upper(c) || lower(c)
}

/// ASCII alphanumeric.
pub open spec fn alphanumeric(c: u32) -> bool {
    digit(c) || alpha(c)
}

/// A surrogate.
pub open spec fn surrogate(c: int) -> bool {
    0xD800 <= c <= 0xDFFF
}

/// A noncharacter: U+FDD0 to U+FDEF, and the last two code points of each plane.
pub open spec fn noncharacter(c: int) -> bool {
    0xFDD0 <= c <= 0xFDEF || (0xFFFE <= c <= 0x10FFFF && c % 0x10000 >= 0xFFFE)
}

/// A control: U+0000 to U+001F, and U+007F to U+009F.
pub open spec fn control(c: int) -> bool {
    0 <= c <= 0x1F || 0x7F <= c <= 0x9F
}

/// ASCII whitespace, with U+000D. The tree builder's modes use it, since `&#13;` gives them one.
pub open spec fn whitespace(c: int) -> bool {
    c == 0x9 || c == 0xA || c == 0xC || c == 0xD || c == 0x20
}

/// "The lowercase version of the current input character (add 0x0020 to the character's code point)",
/// and any other character as it is.
pub open spec fn lowercase(c: u32) -> u32 {
    if upper(c) {
        (c + 0x20) as u32
    } else {
        c
    }
}

/// `s` is an ASCII case-insensitive match for `t`, which has no upper-case letter.
pub open spec fn matches_ignoring_case(s: Seq<u32>, t: Seq<u32>) -> bool {
    s.map_values(|c: u32| lowercase(c)) == t
}

} // verus!
