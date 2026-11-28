//! Checkers for XML 1.0 (Fifth Edition) §2.3 (except names).

#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::common::*;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::chars::is_char;
#[cfg(verus_only)]
use crate::interp::grammar::*;
use crate::interp::names::is_name_char;
#[cfg(verus_only)]
use crate::names::name_char;
use vstd::prelude::*;

verus! {

/// Executable check for the alternatives of production [3].
pub fn is_space(c: u32) -> (r: bool)
    ensures
        r == space()(c),
{
    c == 0x20 || c == 0x9 || c == 0xD || c == 0xA
}

/// Executable check for production [3] `S`.
pub fn is_s(s: &[u32]) -> (r: bool)
    ensures
        r == p_s()(s@),
{
    proof {
        lemma_plus_class(space(), s@);
    }
    if s.is_empty() {
        return false;
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
            forall|j: int| 0 <= j < i ==> space()(#[trigger] s@[j]),
        decreases s@.len() - i,
    {
        if !is_space(s[i]) {
            proof {
                lemma_plus_class(space(), s@);
            }
            return false;
        }
        i += 1;
    }
    proof {
        lemma_plus_class(space(), s@);
    }
    true
}

/// Executable check for production [7] `Nmtoken`.
pub fn is_nmtoken(s: &[u32]) -> (r: bool)
    ensures
        r == p_nmtoken()(s@),
{
    proof {
        lemma_plus_class(name_char(), s@);
    }
    if s.is_empty() {
        return false;
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
            forall|j: int| 0 <= j < i ==> name_char()(#[trigger] s@[j]),
        decreases s@.len() - i,
    {
        if !is_name_char(s[i]) {
            proof {
                lemma_plus_class(name_char(), s@);
            }
            return false;
        }
        i += 1;
    }
    proof {
        lemma_plus_class(name_char(), s@);
    }
    true
}

/// A quote, then characters that are `Char`s other than that quote, then the same quote.
fn is_quoted_chars(s: &[u32], q: u32) -> (r: bool)
    ensures
        r == (s@.len() >= 2 && s@[0] == q && s@[s@.len() - 1] == q && forall|i: int|
            1 <= i < s@.len() - 1 ==> p_char(#[trigger] s@[i]) && s@[i] != q),
{
    let n = s.len();
    if n < 2 || s[0] != q || s[n - 1] != q {
        return false;
    }
    let mut i: usize = 1;
    while i < n - 1
        invariant
            2 <= n == s@.len(),
            1 <= i <= n - 1,
            forall|j: int| 1 <= j < i ==> p_char(#[trigger] s@[j]) && s@[j] != q,
        decreases n - 1 - i,
    {
        if !is_char(s[i]) || s[i] == q {
            return false;
        }
        i += 1;
    }
    true
}

/// Executable check for production [11] `SystemLiteral`.
pub fn is_system_literal(s: &[u32]) -> (r: bool)
    ensures
        r == p_system_literal()(s@),
{
    proof {
        reveal_strlit("\"");
        reveal_strlit("'");
        assert(str("\"") =~= seq![0x22u32]);
        assert(str("'") =~= seq![0x27u32]);
        lemma_quoted(0x22, not_dquote(), s@);
        lemma_quoted(0x27, not_squote(), s@);
    }
    is_quoted_chars(s, 0x22) || is_quoted_chars(s, 0x27)
}

/// Executable check for the alternatives of production [13] `PubidChar`.
pub fn is_pubid_char_code(c: u32) -> (r: bool)
    ensures
        r == pubid_char()(c),
{
    c == 0x20 || c == 0xD || c == 0xA || (0x61 <= c && c <= 0x7A) || (0x41 <= c && c <= 0x5A)
        || (0x30 <= c && c <= 0x39) || c == 0x2D || c == 0x27 || c == 0x28 || c == 0x29 || c
        == 0x2B || c == 0x2C || c == 0x2E || c == 0x2F || c == 0x3A || c == 0x3D || c == 0x3F
        || c == 0x3B || c == 0x21 || c == 0x2A || c == 0x23 || c == 0x40 || c == 0x24 || c
        == 0x5F || c == 0x25
}

/// Executable check for production [13] `PubidChar`.
pub fn is_pubid_char(s: &[u32]) -> (r: bool)
    ensures
        r == p_pubid_char()(s@),
{
    s.len() == 1 && is_pubid_char_code(s[0])
}

/// A quote, then `PubidChar`s other than that quote, then the same quote.
fn is_quoted_pubid(s: &[u32], q: u32) -> (r: bool)
    ensures
        r == (s@.len() >= 2 && s@[0] == q && s@[s@.len() - 1] == q && forall|i: int|
            1 <= i < s@.len() - 1 ==> pubid_char()(#[trigger] s@[i]) && s@[i] != q),
{
    let n = s.len();
    if n < 2 || s[0] != q || s[n - 1] != q {
        return false;
    }
    let mut i: usize = 1;
    while i < n - 1
        invariant
            2 <= n == s@.len(),
            1 <= i <= n - 1,
            forall|j: int| 1 <= j < i ==> pubid_char()(#[trigger] s@[j]) && s@[j] != q,
        decreases n - 1 - i,
    {
        if !is_pubid_char_code(s[i]) || s[i] == q {
            return false;
        }
        i += 1;
    }
    true
}

/// Executable check for production [12] `PubidLiteral`.
pub fn is_pubid_literal(s: &[u32]) -> (r: bool)
    ensures
        r == p_pubid_literal()(s@),
{
    proof {
        reveal_strlit("\"");
        reveal_strlit("'");
        assert(str("\"") =~= seq![0x22u32]);
        assert(str("'") =~= seq![0x27u32]);
        // '"' PubidChar* '"': PubidChar never includes '"', so "other than the quote" is free.
        let dq_class = |c: u32| pubid_char()(c) && c != 0x22;
        assert(pubid_char() =~= dq_class);
        lemma_quoted(0x22, dq_class, s@);
        // "'" (PubidChar - "'")* "'"
        lemma_minus_class_lit(pubid_char(), 0x27);
        lemma_quoted(0x27, |c: u32| pubid_char()(c) && c != 0x27, s@);
    }
    is_quoted_pubid(s, 0x22) || is_quoted_pubid(s, 0x27)
}

} // verus!
