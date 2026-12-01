//! Checkers for XML 1.0 (Fifth Edition) §4.1.

#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::chars::is_char;
use crate::interp::ends::ends_whole_from;
#[cfg(verus_only)]
use crate::interp::ends::{is_ends, lemma_starts_with_lit, starts_with};
#[cfg(verus_only)]
use crate::interp::grammar::*;
use crate::interp::names::is_name;
#[cfg(verus_only)]
use crate::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::prolog::digit;
#[cfg(verus_only)]
use crate::references::*;
use crate::rules::{Rule, WfResult};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// The first value above every legal code point. Character-reference values are computed
/// saturating at this bound, so arbitrarily long digit strings cannot overflow.
pub const CODE_LIMIT: u32 = 0x110000;

pub open spec fn min_int(a: int, b: int) -> int {
    if a <= b {
        a
    } else {
        b
    }
}

fn is_digit_code(c: u32) -> (r: bool)
    ensures
        r == digit()(c),
{
    0x30 <= c && c <= 0x39
}

fn is_hex_digit_code(c: u32) -> (r: bool)
    ensures
        r == hex_digit()(c),
{
    (0x30 <= c && c <= 0x39) || (0x61 <= c && c <= 0x66) || (0x41 <= c && c <= 0x46)
}

/// Executable check for `[0-9]+`.
fn is_digits(s: &[u32]) -> (r: bool)
    ensures
        r == plus(class(digit()))(s@),
{
    proof {
        lemma_plus_class(digit(), s@);
    }
    if s.is_empty() {
        return false;
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
            forall|j: int| 0 <= j < i ==> digit()(#[trigger] s@[j]),
        decreases s@.len() - i,
    {
        if !is_digit_code(s[i]) {
            proof {
                lemma_plus_class(digit(), s@);
            }
            return false;
        }
        i += 1;
    }
    proof {
        lemma_plus_class(digit(), s@);
    }
    true
}

/// Executable check for `[0-9a-fA-F]+`.
fn is_hex_digits(s: &[u32]) -> (r: bool)
    ensures
        r == plus(class(hex_digit()))(s@),
{
    proof {
        lemma_plus_class(hex_digit(), s@);
    }
    if s.is_empty() {
        return false;
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
            forall|j: int| 0 <= j < i ==> hex_digit()(#[trigger] s@[j]),
        decreases s@.len() - i,
    {
        if !is_hex_digit_code(s[i]) {
            proof {
                lemma_plus_class(hex_digit(), s@);
            }
            return false;
        }
        i += 1;
    }
    proof {
        lemma_plus_class(hex_digit(), s@);
    }
    true
}

/// Executable check for production [66] `CharRef`.
pub fn is_char_ref(s: &[u32]) -> (r: bool)
    ensures
        r == p_char_ref()(s@),
{
    proof {
        reveal_strlit("&#");
        reveal_strlit("&#x");
        reveal_strlit(";");
        assert(str("&#") =~= seq![0x26u32, 0x23]);
        assert(str("&#x") =~= seq![0x26u32, 0x23, 0x78]);
        assert(str(";") =~= seq![0x3Bu32]);
        lemma_delimited(str("&#"), plus(class(digit())), str(";"), s@);
        lemma_delimited(str("&#x"), plus(class(hex_digit())), str(";"), s@);
    }
    let n = s.len();
    if n < 4 || s[0] != 0x26 || s[1] != 0x23 || s[n - 1] != 0x3B {
        proof {
            if n >= 2 {
                assert(s@.subrange(0, 2)[0] == s@[0] && s@.subrange(0, 2)[1] == s@[1]);
            }
            if n >= 3 {
                assert(s@.subrange(0, 3)[0] == s@[0] && s@.subrange(0, 3)[1] == s@[1]);
            }
            if n >= 1 {
                assert(s@.subrange(n - 1, n as int)[0] == s@[n - 1]);
            }
        }
        return false;
    }
    proof {
        assert(s@.subrange(0, 2) =~= seq![0x26u32, 0x23]);
        assert(s@.subrange(n - 1, n as int) =~= seq![0x3Bu32]);
        if s@[2] == 0x78 {
            assert(s@.subrange(0, 3) =~= seq![0x26u32, 0x23, 0x78]);
        } else {
            assert(s@.subrange(0, 3)[2] == s@[2]);
        }
        // In the decimal branch the middle starts at index 2; an `x` there is not a digit.
        lemma_plus_class(digit(), s@.subrange(2, n - 1));
        assert(s@.subrange(2, n - 1)[0] == s@[2]);
    }
    if s[2] == 0x78 {
        n >= 5 && is_hex_digits(slice_subrange(s, 3, n - 1))
    } else {
        is_digits(slice_subrange(s, 2, n - 1))
    }
}

pub proof fn lemma_decimal_value_nonneg(ds: Seq<u32>)
    requires
        forall|i: int| 0 <= i < ds.len() ==> digit()(#[trigger] ds[i]),
    ensures
        decimal_value(ds) >= 0,
    decreases ds.len(),
{
    if ds.len() > 0 {
        let p = ds.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies digit()(#[trigger] p[i]) by {
            assert(p[i] == ds[i]);
        }
        lemma_decimal_value_nonneg(p);
        assert(digit()(ds[ds.len() - 1]));
    }
}

pub proof fn lemma_hex_value_nonneg(ds: Seq<u32>)
    requires
        forall|i: int| 0 <= i < ds.len() ==> hex_digit()(#[trigger] ds[i]),
    ensures
        hex_value(ds) >= 0,
    decreases ds.len(),
{
    if ds.len() > 0 {
        let p = ds.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies hex_digit()(#[trigger] p[i]) by {
            assert(p[i] == ds[i]);
        }
        lemma_hex_value_nonneg(p);
        assert(hex_digit()(ds[ds.len() - 1]));
    }
}

/// Saturating at `l` after each digit gives the same result as saturating once at the end.
proof fn lemma_saturate(x: int, d: int, base: int, l: int)
    requires
        x >= 0,
        0 <= d < base,
        base >= 2,
        l > 0,
    ensures
        min_int(base * x + d, l) == min_int(base * min_int(x, l) + d, l),
{
    if x > l {
        assert(base * x >= x) by (nonlinear_arith)
            requires
                base >= 2,
                x >= 0,
        ;
        assert(base * l >= l) by (nonlinear_arith)
            requires
                base >= 2,
                l > 0,
        ;
    }
}

/// The value of a decimal digit string, saturated at [`CODE_LIMIT`].
fn decimal_code(ds: &[u32]) -> (v: u32)
    requires
        forall|i: int| 0 <= i < ds@.len() ==> digit()(#[trigger] ds@[i]),
    ensures
        v as int == min_int(decimal_value(ds@), CODE_LIMIT as int),
{
    let mut acc: u32 = 0;
    let mut i: usize = 0;
    while i < ds.len()
        invariant
            0 <= i <= ds@.len(),
            forall|j: int| 0 <= j < ds@.len() ==> digit()(#[trigger] ds@[j]),
            acc <= CODE_LIMIT,
            acc as int == min_int(decimal_value(ds@.subrange(0, i as int)), CODE_LIMIT as int),
        decreases ds@.len() - i,
    {
        let d = ds[i] - 0x30;
        let t = acc * 10 + d;
        proof {
            let prefix = ds@.subrange(0, i as int);
            let next = ds@.subrange(0, i + 1);
            assert(next.drop_last() =~= prefix);
            assert(next.last() == ds@[i as int]);
            assert forall|j: int| 0 <= j < prefix.len() implies digit()(#[trigger] prefix[j]) by {
                assert(prefix[j] == ds@[j]);
            }
            lemma_decimal_value_nonneg(prefix);
            lemma_saturate(decimal_value(prefix), d as int, 10, CODE_LIMIT as int);
        }
        acc = if t > CODE_LIMIT {
            CODE_LIMIT
        } else {
            t
        };
        i += 1;
    }
    proof {
        assert(ds@.subrange(0, ds@.len() as int) =~= ds@);
    }
    acc
}

fn hex_digit_code(c: u32) -> (v: u32)
    requires
        hex_digit()(c),
    ensures
        v as int == hex_digit_value(c),
        v < 16,
{
    if c <= 0x39 {
        c - 0x30
    } else if c <= 0x46 {
        c - 0x41 + 10
    } else {
        c - 0x61 + 10
    }
}

/// The value of a hexadecimal digit string, saturated at [`CODE_LIMIT`].
fn hex_code(ds: &[u32]) -> (v: u32)
    requires
        forall|i: int| 0 <= i < ds@.len() ==> hex_digit()(#[trigger] ds@[i]),
    ensures
        v as int == min_int(hex_value(ds@), CODE_LIMIT as int),
{
    let mut acc: u32 = 0;
    let mut i: usize = 0;
    while i < ds.len()
        invariant
            0 <= i <= ds@.len(),
            forall|j: int| 0 <= j < ds@.len() ==> hex_digit()(#[trigger] ds@[j]),
            acc <= CODE_LIMIT,
            acc as int == min_int(hex_value(ds@.subrange(0, i as int)), CODE_LIMIT as int),
        decreases ds@.len() - i,
    {
        let d = hex_digit_code(ds[i]);
        let t = acc * 16 + d;
        proof {
            let prefix = ds@.subrange(0, i as int);
            let next = ds@.subrange(0, i + 1);
            assert(next.drop_last() =~= prefix);
            assert(next.last() == ds@[i as int]);
            assert forall|j: int| 0 <= j < prefix.len() implies hex_digit()(#[trigger] prefix[j]) by {
                assert(prefix[j] == ds@[j]);
            }
            lemma_hex_value_nonneg(prefix);
            lemma_saturate(hex_value(prefix), d as int, 16, CODE_LIMIT as int);
        }
        acc = if t > CODE_LIMIT {
            CODE_LIMIT
        } else {
            t
        };
        i += 1;
    }
    proof {
        assert(ds@.subrange(0, ds@.len() as int) =~= ds@);
    }
    acc
}

/// Executable: `s` is a [66] `CharRef` to the character `c`.
pub fn is_char_ref_to(s: &[u32], c: u32) -> (r: bool)
    requires
        c < CODE_LIMIT,
    ensures
        r == (p_char_ref()(s@) && char_ref_value(s@) == c as int),
{
    if !is_char_ref(s) {
        return false;
    }
    let n = s.len();
    proof {
        reveal_strlit("&#x");
        reveal_strlit("&#");
        reveal_strlit(";");
        assert(str("&#") =~= seq![0x26u32, 0x23]);
        assert(str("&#x") =~= seq![0x26u32, 0x23, 0x78]);
        assert(str(";") =~= seq![0x3Bu32]);
        lemma_delimited(str("&#"), plus(class(digit())), str(";"), s@);
        lemma_delimited(str("&#x"), plus(class(hex_digit())), str(";"), s@);
        lemma_plus_class(digit(), s@.subrange(2, n - 1));
        lemma_plus_class(hex_digit(), s@.subrange(3, n - 1));
    }
    let v = if s[2] == 0x78 {
        let ds = slice_subrange(s, 3, n - 1);
        proof {
            reveal_strlit("&#x");
            reveal_strlit("&#");
            reveal_strlit(";");
            lemma_delimited(str("&#x"), plus(class(hex_digit())), str(";"), s@);
            lemma_plus_class(hex_digit(), ds@);
        }
        hex_code(ds)
    } else {
        let ds = slice_subrange(s, 2, n - 1);
        proof {
            reveal_strlit("&#x");
            reveal_strlit("&#");
            reveal_strlit(";");
            assert(str("&#x") =~= seq![0x26u32, 0x23, 0x78]);
            assert(s@.subrange(0, 3)[2] == s@[2]);
            lemma_delimited(str("&#"), plus(class(digit())), str(";"), s@);
            lemma_delimited(str("&#x"), plus(class(hex_digit())), str(";"), s@);
            lemma_plus_class(digit(), ds@);
        }
        decimal_code(ds)
    };
    v == c
}

/// Executable check for production [66] `CharRef` and WFC Legal Character, proven equal to
/// `spec_char_ref_result`.
pub fn check_char_ref(s: &[u32]) -> (r: WfResult)
    ensures
        r == spec_char_ref_result(s@),
{
    if !is_char_ref(s) {
        return WfResult::NotWellFormed(Rule::P66CharRef);
    }
    let n = s.len();
    proof {
        // A CharRef has at least one digit between its delimiters.
        reveal_strlit("&#x");
        reveal_strlit("&#");
        reveal_strlit(";");
        assert(str("&#") =~= seq![0x26u32, 0x23]);
        assert(str("&#x") =~= seq![0x26u32, 0x23, 0x78]);
        assert(str(";") =~= seq![0x3Bu32]);
        lemma_delimited(str("&#"), plus(class(digit())), str(";"), s@);
        lemma_delimited(str("&#x"), plus(class(hex_digit())), str(";"), s@);
        lemma_plus_class(digit(), s@.subrange(2, n - 1));
        lemma_plus_class(hex_digit(), s@.subrange(3, n - 1));
    }
    let v = if s[2] == 0x78 {
        let ds = slice_subrange(s, 3, n - 1);
        proof {
            reveal_strlit("&#x");
            reveal_strlit("&#");
            reveal_strlit(";");
            lemma_delimited(str("&#x"), plus(class(hex_digit())), str(";"), s@);
            lemma_plus_class(hex_digit(), ds@);
        }
        hex_code(ds)
    } else {
        let ds = slice_subrange(s, 2, n - 1);
        proof {
            reveal_strlit("&#x");
            reveal_strlit("&#");
            reveal_strlit(";");
            assert(str("&#x") =~= seq![0x26u32, 0x23, 0x78]);
            assert(s@.subrange(0, 3)[2] == s@[2]);
            lemma_delimited(str("&#"), plus(class(digit())), str(";"), s@);
            lemma_delimited(str("&#x"), plus(class(hex_digit())), str(";"), s@);
            lemma_plus_class(digit(), ds@);
        }
        decimal_code(ds)
    };
    if v <= 0x10FFFF && is_char(v) {
        WfResult::WellFormed
    } else {
        WfResult::NotWellFormed(Rule::WfcLegalCharacter)
    }
}

/// Executable: the character a [66] `CharRef` refers to, when `s` is one and the character
/// satisfies WFC Legal Character (§4.1).
pub fn legal_char_of_ref(s: &[u32]) -> (r: Option<u32>)
    ensures
        r.is_some() == (p_char_ref()(s@) && wfc_legal_character(s@)),
        r.is_some() ==> r.unwrap() as int == char_ref_value(s@),
{
    if !is_char_ref(s) {
        return None;
    }
    let n = s.len();
    proof {
        // A CharRef has at least one digit between its delimiters.
        reveal_strlit("&#x");
        reveal_strlit("&#");
        reveal_strlit(";");
        assert(str("&#") =~= seq![0x26u32, 0x23]);
        assert(str("&#x") =~= seq![0x26u32, 0x23, 0x78]);
        assert(str(";") =~= seq![0x3Bu32]);
        lemma_delimited(str("&#"), plus(class(digit())), str(";"), s@);
        lemma_delimited(str("&#x"), plus(class(hex_digit())), str(";"), s@);
        lemma_plus_class(digit(), s@.subrange(2, n - 1));
        lemma_plus_class(hex_digit(), s@.subrange(3, n - 1));
    }
    let v = if s[2] == 0x78 {
        let ds = slice_subrange(s, 3, n - 1);
        proof {
            reveal_strlit("&#x");
            reveal_strlit("&#");
            reveal_strlit(";");
            lemma_delimited(str("&#x"), plus(class(hex_digit())), str(";"), s@);
            lemma_plus_class(hex_digit(), ds@);
        }
        hex_code(ds)
    } else {
        let ds = slice_subrange(s, 2, n - 1);
        proof {
            reveal_strlit("&#x");
            reveal_strlit("&#");
            reveal_strlit(";");
            assert(str("&#x") =~= seq![0x26u32, 0x23, 0x78]);
            assert(s@.subrange(0, 3)[2] == s@[2]);
            lemma_delimited(str("&#"), plus(class(digit())), str(";"), s@);
            lemma_delimited(str("&#x"), plus(class(hex_digit())), str(";"), s@);
            lemma_plus_class(digit(), ds@);
        }
        decimal_code(ds)
    };
    if v <= 0x10FFFF && is_char(v) {
        Some(v)
    } else {
        None
    }
}


/// `'open' Name ';'`, for [68] and [69].
fn is_named_ref(s: &[u32], open: u32) -> (r: bool)
    ensures
        r == cat(lit(seq![open]), cat(p_name_grammar(), lit(seq![0x3Bu32])))(s@),
{
    proof {
        lemma_delimited(seq![open], p_name_grammar(), seq![0x3Bu32], s@);
    }
    let n = s.len();
    if n < 3 || s[0] != open || s[n - 1] != 0x3B {
        proof {
            if n >= 1 {
                assert(s@.subrange(0, 1)[0] == s@[0]);
                assert(s@.subrange(n - 1, n as int)[0] == s@[n - 1]);
            }
            if n >= 2 {
                lemma_name_grammar(s@.subrange(1, n - 1));
            }
        }
        return false;
    }
    let name = slice_subrange(s, 1, n - 1);
    proof {
        assert(s@.subrange(0, 1) =~= seq![open]);
        assert(s@.subrange(n - 1, n as int) =~= seq![0x3Bu32]);
        lemma_name_grammar(name@);
    }
    is_name(name)
}

/// Executable check for production [68] `EntityRef`.
pub fn is_entity_ref(s: &[u32]) -> (r: bool)
    ensures
        r == p_entity_ref()(s@),
{
    proof {
        reveal_strlit("&");
        reveal_strlit(";");
        assert(str("&") =~= seq![0x26u32]);
        assert(str(";") =~= seq![0x3Bu32]);
    }
    is_named_ref(s, 0x26)
}

/// Executable check for production [69] `PEReference`.
pub fn is_pe_reference(s: &[u32]) -> (r: bool)
    ensures
        r == p_pe_reference()(s@),
{
    proof {
        reveal_strlit("%");
        reveal_strlit(";");
        assert(str("%") =~= seq![0x25u32]);
        assert(str(";") =~= seq![0x3Bu32]);
    }
    is_named_ref(s, 0x25)
}

/// Executable check for production [67] `Reference`.
pub fn is_reference(s: &[u32]) -> (r: bool)
    ensures
        r == p_reference()(s@),
{
    is_entity_ref(s) || is_char_ref(s)
}

/// The shape every reference has, which is what lets a scanner find where it ends: it starts
/// with `open`, ends with `;`, and has no other `;` (names and digits never contain one).
pub open spec fn ref_shape(x: Seq<u32>, open: u32) -> bool {
    &&& x.len() >= 3
    &&& x[0] == open
    &&& x[x.len() - 1] == 0x3B
    &&& forall|j: int| 0 <= j < x.len() - 1 ==> #[trigger] x[j] != 0x3B
}

proof fn lemma_named_ref_shape(x: Seq<u32>, open: u32)
    requires
        cat(lit(seq![open]), cat(p_name_grammar(), lit(seq![0x3Bu32])))(x),
        open != 0x3B,
    ensures
        ref_shape(x, open),
{
    lemma_delimited(seq![open], p_name_grammar(), seq![0x3Bu32], x);
    let name = x.subrange(1, x.len() - 1);
    lemma_name_grammar(name);
    assert(x.subrange(0, 1)[0] == x[0]);
    assert(x.subrange(x.len() - 1, x.len() as int)[0] == x[x.len() - 1]);
    assert forall|j: int| 0 <= j < x.len() - 1 implies #[trigger] x[j] != 0x3B by {
        if j > 0 {
            assert(name[j - 1] == x[j]);
            if j > 1 {
                assert(crate::names::p_name_char(name[j - 1]));
            }
        }
    }
}

/// Every [67] `Reference` starts with `&` and ends at its first `;`.
pub proof fn lemma_reference_shape(x: Seq<u32>)
    requires
        p_reference()(x),
    ensures
        ref_shape(x, 0x26),
{
    reveal_strlit("&");
    reveal_strlit("&#");
    reveal_strlit("&#x");
    reveal_strlit(";");
    assert(str("&") =~= seq![0x26u32]);
    assert(str("&#") =~= seq![0x26u32, 0x23]);
    assert(str("&#x") =~= seq![0x26u32, 0x23, 0x78]);
    assert(str(";") =~= seq![0x3Bu32]);
    if p_entity_ref()(x) {
        lemma_named_ref_shape(x, 0x26);
    } else {
        lemma_delimited(str("&#"), plus(class(digit())), str(";"), x);
        lemma_delimited(str("&#x"), plus(class(hex_digit())), str(";"), x);
        assert(x.subrange(0, 2)[0] == x[0]);
        assert(x.subrange(x.len() - 1, x.len() as int)[0] == x[x.len() - 1]);
        if plus(class(digit()))(x.subrange(2, x.len() - 1)) {
            let ds = x.subrange(2, x.len() - 1);
            lemma_plus_class(digit(), ds);
            assert forall|j: int| 0 <= j < x.len() - 1 implies #[trigger] x[j] != 0x3B by {
                if j >= 2 {
                    assert(ds[j - 2] == x[j]);
                } else if j == 1 {
                    assert(x.subrange(0, 2)[1] == x[1]);
                }
            }
        } else {
            let ds = x.subrange(3, x.len() - 1);
            lemma_plus_class(hex_digit(), ds);
            assert forall|j: int| 0 <= j < x.len() - 1 implies #[trigger] x[j] != 0x3B by {
                if j >= 3 {
                    assert(ds[j - 3] == x[j]);
                } else if j >= 1 {
                    assert(x.subrange(0, 3)[j] == x[j]);
                }
            }
        }
    }
}

/// Every [69] `PEReference` starts with `%` and ends at its first `;`.
pub proof fn lemma_pe_reference_shape(x: Seq<u32>)
    requires
        p_pe_reference()(x),
    ensures
        ref_shape(x, 0x25),
{
    reveal_strlit("%");
    reveal_strlit(";");
    assert(str("%") =~= seq![0x25u32]);
    assert(str(";") =~= seq![0x3Bu32]);
    lemma_named_ref_shape(x, 0x25);
}

/// Ends of [69] `PEReference`.
pub fn ends_pe_reference(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_pe_reference(), r@),
{
    proof {
        reveal_strlit("%");
        lemma_starts_with_lit(str("%"), cat(p_name_grammar(), lit(str(";"))));
    }
    ends_whole_from(s, k, &is_pe_reference, Ghost(p_pe_reference()), 0x25)
}

/// Ends of [67] `Reference`.
pub fn ends_reference(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_reference(), r@),
{
    proof {
        reveal_strlit("&");
        reveal_strlit("&#");
        reveal_strlit("&#x");
        lemma_starts_with_lit(str("&"), cat(p_name_grammar(), lit(str(";"))));
        lemma_starts_with_lit(str("&#"), cat(plus(class(digit())), lit(str(";"))));
        lemma_starts_with_lit(str("&#x"), cat(plus(class(hex_digit())), lit(str(";"))));
        assert(starts_with(p_reference(), 0x26u32));
    }
    ends_whole_from(s, k, &is_reference, Ghost(p_reference()), 0x26)
}

} // verus!
