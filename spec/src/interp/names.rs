//! Checkers for XML 1.0 (Fifth Edition) §2.3 names.

#[cfg(verus_only)]
use crate::names::{p_name, p_name_char, p_name_start_char};
use vstd::prelude::*;

verus! {

/// Executable check for production [4] `NameStartChar`.
pub fn is_name_start_char(c: u32) -> (r: bool)
    ensures
        r == p_name_start_char(c),
{
    c == 0x3A
        || (0x41 <= c && c <= 0x5A)
        || c == 0x5F
        || (0x61 <= c && c <= 0x7A)
        || (0xC0 <= c && c <= 0xD6)
        || (0xD8 <= c && c <= 0xF6)
        || (0xF8 <= c && c <= 0x2FF)
        || (0x370 <= c && c <= 0x37D)
        || (0x37F <= c && c <= 0x1FFF)
        || (0x200C <= c && c <= 0x200D)
        || (0x2070 <= c && c <= 0x218F)
        || (0x2C00 <= c && c <= 0x2FEF)
        || (0x3001 <= c && c <= 0xD7FF)
        || (0xF900 <= c && c <= 0xFDCF)
        || (0xFDF0 <= c && c <= 0xFFFD)
        || (0x10000 <= c && c <= 0xEFFFF)
}

/// Executable check for production [4a] `NameChar`.
pub fn is_name_char(c: u32) -> (r: bool)
    ensures
        r == p_name_char(c),
{
    is_name_start_char(c)
        || c == 0x2D
        || c == 0x2E
        || (0x30 <= c && c <= 0x39)
        || c == 0xB7
        || (0x300 <= c && c <= 0x36F)
        || (0x203F <= c && c <= 0x2040)
}

/// Executable check for production [5] `Name`.
pub fn is_name(s: &[u32]) -> (r: bool)
    ensures
        r == p_name(s@),
{
    if s.is_empty() || !is_name_start_char(s[0]) {
        return false;
    }
    let mut i: usize = 1;
    while i < s.len()
        invariant
            1 <= i <= s@.len(),
            p_name_start_char(s@[0]),
            forall|j: int| 1 <= j < i ==> #[trigger] p_name_char(s@[j]),
        decreases s@.len() - i,
    {
        if !is_name_char(s[i]) {
            return false;
        }
        i += 1;
    }
    true
}

} // verus!
