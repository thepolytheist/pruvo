//! XML 1.0 (Fifth Edition) §2.2 Characters.

use vstd::prelude::*;

verus! {

/// Production [2] `Char`, XML 1.0 (Fifth Edition) §2.2.
///
/// `Char ::= #x9 | #xA | #xD | [#x20-#xD7FF] | [#xE000-#xFFFD] | [#x10000-#x10FFFF]`
pub open spec fn p_char(c: u32) -> bool {
    c == 0x9 || c == 0xA || c == 0xD
        || (0x20 <= c && c <= 0xD7FF)
        || (0xE000 <= c && c <= 0xFFFD)
        || (0x10000 <= c && c <= 0x10FFFF)
}

/// Executable check for production [2] `Char`, proven equal to [`p_char`].
pub fn is_char(c: u32) -> (r: bool)
    ensures
        r == p_char(c),
{
    c == 0x9 || c == 0xA || c == 0xD
        || (0x20 <= c && c <= 0xD7FF)
        || (0xE000 <= c && c <= 0xFFFD)
        || (0x10000 <= c && c <= 0x10FFFF)
}

} // verus!
