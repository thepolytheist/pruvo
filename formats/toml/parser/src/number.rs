//! Reading an integer or a float: whether a whole run of characters is one.
//!
//! `scalar` finds where a value that is not a string ends before asking what it is, so the functions
//! here take the value's characters alone.

#[cfg(verus_only)]
use crate::ws::*;
#[cfg(verus_only)]
use pruvo_core::grammar::*;
#[cfg(verus_only)]
use pruvo_core::interp::pos::*;
#[cfg(verus_only)]
use pruvo_toml_spec::syntax::*;
use vstd::prelude::*;

verus! {

// --- Digits and underscores -----------------------------------------------------------------------

/// `c` is a digit in base `b`: 2, 8, 10 or 16.
pub open spec fn is_digit(c: u32, b: int) -> bool {
    if b == 2 {
        0x30 <= c <= 0x31
    } else if b == 8 {
        0x30 <= c <= 0x37
    } else if b == 10 {
        0x30 <= c <= 0x39
    } else {
        0x30 <= c <= 0x39 || 0x41 <= c <= 0x46 || 0x61 <= c <= 0x66
    }
}

/// The rule for one digit.
pub open spec fn digit_rule(b: int) -> Lang {
    if b == 2 {
        p_digit0_1()
    } else if b == 8 {
        p_digit0_7()
    } else if b == 10 {
        p_digit()
    } else {
        p_hexdig()
    }
}

pub proof fn lemma_digit(s: Seq<u32>, i: int, j: int, b: int)
    ensures
        at(digit_rule(b), s, i, j) <==> (0 <= i < s.len() && j == i + 1 && is_digit(s[i], b)),
{
    lemma_class_at(|c: u32| 0x30 <= c <= 0x31, s, i, j);
    lemma_class_at(|c: u32| 0x30 <= c <= 0x37, s, i, j);
    lemma_class_at(|c: u32| 0x30 <= c <= 0x39, s, i, j);
    lemma_class_at(|c: u32| 0x30 <= c <= 0x39 || 0x41 <= c <= 0x46 || 0x61 <= c <= 0x66, s, i, j);
}

/// Where the rest of a number's digits from `i` end, an underscore allowed before each.
pub open spec fn more_end(s: Seq<u32>, i: int, b: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && is_digit(s[i], b) {
        more_end(s, i + 1, b)
    } else if 0 <= i && i + 1 < s.len() && s[i] == 0x5F && is_digit(s[i + 1], b) {
        more_end(s, i + 2, b)
    } else {
        i
    }
}

/// One step of `more_digits`.
pub open spec fn more_one(b: int) -> Lang {
    alt(digit_rule(b), cat(ch(0x5F), digit_rule(b)))
}

pub proof fn lemma_more_end(s: Seq<u32>, i: int, b: int)
    requires
        0 <= i <= s.len(),
    ensures
        i <= more_end(s, i, b) <= s.len(),
        at(star(more_one(b)), s, i, more_end(s, i, b)),
    decreases s.len() - i,
{
    let l = more_one(b);
    let e = more_end(s, i, b);
    if i < s.len() && is_digit(s[i], b) {
        lemma_more_end(s, i + 1, b);
        lemma_digit(s, i, i + 1, b);
        assert(at(l, s, i, i + 1));
        lemma_star_cons(l, s, i, i + 1, e);
    } else if i + 1 < s.len() && s[i] == 0x5F && is_digit(s[i + 1], b) {
        lemma_more_end(s, i + 2, b);
        lemma_ch(0x5F, s, i, i + 1);
        lemma_digit(s, i + 1, i + 2, b);
        lemma_glue(ch(0x5F), digit_rule(b), s, i, i + 1, i + 2);
        assert(at(l, s, i, i + 2));
        lemma_star_cons(l, s, i, i + 2, e);
    } else {
        lemma_star_none(l, s, i);
    }
}

pub proof fn lemma_more_to(s: Seq<u32>, i: int, j: int, b: int)
    requires
        at(star(more_one(b)), s, i, j),
    ensures
        more_end(s, i, b) == more_end(s, j, b),
    decreases j - i,
{
    let l = more_one(b);
    if i < j {
        let m = lemma_star_first(l, s, i, j);
        lemma_digit(s, i, m, b);
        if !at(digit_rule(b), s, i, m) {
            assert(at(cat(ch(0x5F), digit_rule(b)), s, i, m));
            let a = lemma_cut(ch(0x5F), digit_rule(b), s, i, m);
            lemma_ch(0x5F, s, i, a);
            lemma_digit(s, a, m, b);
        }
        lemma_more_to(s, m, j, b);
    }
}

/// A character that no digits go on with.
pub open spec fn breaks(s: Seq<u32>, j: int) -> bool {
    j == s.len() || (0 <= j < s.len() && (s[j] == 0x2E || s[j] == 0x65 || s[j] == 0x45))
}

/// Where the decimal digits from `i` end, if there is one there.
pub open spec fn digits_end(s: Seq<u32>, i: int) -> Option<int> {
    if 0 <= i < s.len() && is_digit(s[i], 10) {
        Some(more_end(s, i + 1, 10))
    } else {
        None
    }
}

/// `zero-prefixable-int`.
proof fn lemma_digits_end(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_zero_prefixable_int(), s, i, j) && breaks(s, j) ==> digits_end(s, i) == Some(j),
        digits_end(s, i) == Some(j) ==> at(p_zero_prefixable_int(), s, i, j) && i < j <= s.len(),
{
    let l = star(more_one(10));
    if at(p_zero_prefixable_int(), s, i, j) && breaks(s, j) {
        let m = lemma_cut(p_digit(), l, s, i, j);
        lemma_digit(s, i, m, 10);
        lemma_more_to(s, m, j, 10);
    }
    if digits_end(s, i) == Some(j) {
        lemma_digit(s, i, i + 1, 10);
        lemma_more_end(s, i + 1, 10);
        lemma_glue(p_digit(), l, s, i, i + 1, j);
    }
}

/// Where the sign at `i` ends, or `i` if there is none.
pub open spec fn sign_end(s: Seq<u32>, i: int) -> int {
    if 0 <= i < s.len() && (s[i] == 0x2D || s[i] == 0x2B) {
        i + 1
    } else {
        i
    }
}

pub proof fn lemma_sign(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_sign(), s, i, j) <==> (0 <= i <= j <= s.len() && (j == i || (j == i + 1 && sign_end(s, i) == j))),
{
    lemma_ch(0x2D, s, i, j);
    lemma_ch(0x2B, s, i, j);
}

// --- Integers -------------------------------------------------------------------------------------

/// Where the `unsigned-dec-int` at `i` ends, if there is one: a zero alone, or all the digits.
pub open spec fn dec_end(s: Seq<u32>, i: int) -> Option<int> {
    if 0 <= i < s.len() && s[i] == 0x30 {
        Some(i + 1)
    } else {
        digits_end(s, i)
    }
}

proof fn lemma_dec_end(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_unsigned_dec_int(), s, i, j) && breaks(s, j) ==> dec_end(s, i) == Some(j),
        dec_end(s, i) == Some(j) ==> at(p_unsigned_dec_int(), s, i, j) && i < j <= s.len(),
{
    let l = more_one(10);
    if at(p_unsigned_dec_int(), s, i, j) && breaks(s, j) {
        lemma_digit(s, i, j, 10);
        if !at(p_digit(), s, i, j) {
            assert(at(cat(p_digit1_9(), plus(l)), s, i, j));
            let m = lemma_cut(p_digit1_9(), plus(l), s, i, j);
            lemma_class_at(|c: u32| 0x31 <= c <= 0x39, s, i, m);
            let n = lemma_cut(l, star(l), s, m, j);
            assert(m < n) by {
                lemma_digit(s, m, n, 10);
                if !at(p_digit(), s, m, n) {
                    let x = lemma_cut(ch(0x5F), p_digit(), s, m, n);
                    lemma_ch(0x5F, s, m, x);
                    lemma_digit(s, x, n, 10);
                }
            }
            lemma_star_cons(l, s, m, n, j);
            lemma_more_to(s, m, j, 10);
        }
    }
    if dec_end(s, i) == Some(j) {
        lemma_digit(s, i, i + 1, 10);
        lemma_more_end(s, i + 1, 10);
        if j > i + 1 {
            lemma_class_at(|c: u32| 0x31 <= c <= 0x39, s, i, i + 1);
            let n = lemma_star_first(l, s, i + 1, j);
            lemma_glue(l, star(l), s, i + 1, n, j);
            lemma_glue(p_digit1_9(), plus(l), s, i, i + 1, j);
        }
    }
}

/// Where the `dec-int` at the start ends, if there is one.
pub open spec fn int_end(s: Seq<u32>) -> Option<int> {
    dec_end(s, sign_end(s, 0))
}

proof fn lemma_int_end(s: Seq<u32>, j: int)
    ensures
        at(p_dec_int(), s, 0, j) && breaks(s, j) ==> int_end(s) == Some(j),
        int_end(s) == Some(j) ==> at(p_dec_int(), s, 0, j) && 0 < j <= s.len(),
{
    if at(p_dec_int(), s, 0, j) && breaks(s, j) {
        let m = lemma_cut(p_sign(), p_unsigned_dec_int(), s, 0, j);
        lemma_sign(s, 0, m);
        lemma_dec_end(s, m, j);
        assert(is_digit(s[m], 10));
    }
    if int_end(s) == Some(j) {
        let m = sign_end(s, 0);
        lemma_sign(s, 0, m);
        lemma_dec_end(s, m, j);
        lemma_glue(p_sign(), p_unsigned_dec_int(), s, 0, m, j);
    }
}

/// The base that the prefix `0x`, `0o` or `0b` gives, 0 without one.
pub open spec fn base(s: Seq<u32>) -> int {
    if s.len() < 2 || s[0] != 0x30 {
        0
    } else if s[1] == 0x78 {
        16
    } else if s[1] == 0x6F {
        8
    } else if s[1] == 0x62 {
        2
    } else {
        0
    }
}

/// `s` is an `integer`.
pub open spec fn is_integer(s: Seq<u32>) -> bool {
    if base(s) != 0 {
        s.len() > 2 && is_digit(s[2], base(s)) && more_end(s, 3, base(s)) == s.len()
    } else {
        int_end(s) == Some(s.len() as int)
    }
}

/// An `integer` with the prefix `0c`, in base `b`.
proof fn lemma_based(s: Seq<u32>, c: u32, b: int)
    requires
        b == 2 || b == 8 || b == 16,
        c == if b == 2 {
            0x62u32
        } else if b == 8 {
            0x6F
        } else {
            0x78
        },
    ensures
        cat(lit(seq![0x30, c]), cat(digit_rule(b), star(more_one(b))))(s) <==> base(s) == b && is_integer(s),
{
    let n = s.len() as int;
    let l = star(more_one(b));
    assert(s.subrange(0, n) =~= s);
    if cat(lit(seq![0x30, c]), cat(digit_rule(b), l))(s) {
        let i = lemma_cut(lit(seq![0x30, c]), cat(digit_rule(b), l), s, 0, n);
        lemma_lit2(0x30, c, s, 0, i);
        let m = lemma_cut(digit_rule(b), l, s, i, n);
        lemma_digit(s, i, m, b);
        lemma_more_to(s, m, n, b);
    }
    if base(s) == b && is_integer(s) {
        lemma_lit2(0x30, c, s, 0, 2);
        lemma_digit(s, 2, 3, b);
        lemma_more_end(s, 3, b);
        lemma_glue(digit_rule(b), l, s, 2, 3, n);
        lemma_glue(lit(seq![0x30, c]), cat(digit_rule(b), l), s, 0, 2, n);
    }
}

pub proof fn lemma_integer(s: Seq<u32>)
    ensures
        p_integer()(s) <==> is_integer(s),
{
    let n = s.len() as int;
    assert(s.subrange(0, n) =~= s);
    lemma_based(s, 0x78, 16);
    lemma_based(s, 0x6F, 8);
    lemma_based(s, 0x62, 2);
    lemma_int_end(s, n);
    assert(p_dec_int()(s) == at(p_dec_int(), s, 0, n));
    if base(s) != 0 {
        assert(int_end(s) == Some(1int));
    }
}

// --- Floats ---------------------------------------------------------------------------------------

/// `exp` from `i` to the end.
pub open spec fn is_exp(s: Seq<u32>, i: int) -> bool {
    &&& 0 <= i < s.len()
    &&& s[i] == 0x65 || s[i] == 0x45
    &&& digits_end(s, sign_end(s, i + 1)) == Some(s.len() as int)
}

proof fn lemma_exp(s: Seq<u32>, i: int)
    ensures
        at(p_exp(), s, i, s.len() as int) <==> is_exp(s, i),
{
    let n = s.len() as int;
    let e = alt(ch(0x65), ch(0x45));
    let r = cat(p_sign(), p_zero_prefixable_int());
    if at(p_exp(), s, i, n) {
        let a = lemma_cut(e, r, s, i, n);
        lemma_ch(0x65, s, i, a);
        lemma_ch(0x45, s, i, a);
        assert(at(ch(0x65), s, i, a) || at(ch(0x45), s, i, a));
        let b = lemma_cut(p_sign(), p_zero_prefixable_int(), s, a, n);
        lemma_sign(s, a, b);
        lemma_digits_end(s, b, n);
    }
    if is_exp(s, i) {
        lemma_ch(0x65, s, i, i + 1);
        lemma_ch(0x45, s, i, i + 1);
        assert(at(e, s, i, i + 1));
        let b = sign_end(s, i + 1);
        lemma_sign(s, i + 1, b);
        lemma_digits_end(s, b, n);
        lemma_glue(p_sign(), p_zero_prefixable_int(), s, i + 1, b, n);
        lemma_glue(e, r, s, i, i + 1, n);
    }
}

/// `inf` or `nan` from `i` to the end.
pub open spec fn is_special(s: Seq<u32>, i: int) -> bool {
    &&& 0 <= i
    &&& s.len() == i + 3
    &&& (s[i] == 0x69 && s[i + 1] == 0x6E && s[i + 2] == 0x66) || (s[i] == 0x6E && s[i + 1] == 0x61 && s[i + 2] == 0x6E)
}

/// `exp / frac [ exp ]` from `i` to the end.
pub open spec fn is_float_rest(s: Seq<u32>, i: int) -> bool {
    if 0 <= i < s.len() && s[i] == 0x2E {
        match digits_end(s, i + 1) {
            Some(j) => j == s.len() || is_exp(s, j),
            None => false,
        }
    } else {
        is_exp(s, i)
    }
}

/// `s` is a `float`.
pub open spec fn is_float(s: Seq<u32>) -> bool {
    is_special(s, sign_end(s, 0)) || match int_end(s) {
        Some(i) => is_float_rest(s, i),
        None => false,
    }
}

proof fn lemma_float_rest(s: Seq<u32>, i: int)
    ensures
        at(alt(p_exp(), cat(p_frac(), opt(p_exp()))), s, i, s.len() as int) <==> is_float_rest(s, i),
{
    let n = s.len() as int;
    lemma_exp(s, i);
    if at(cat(p_frac(), opt(p_exp())), s, i, n) {
        let j = lemma_cut(p_frac(), opt(p_exp()), s, i, n);
        let a = lemma_cut(ch(0x2E), p_zero_prefixable_int(), s, i, j);
        lemma_ch(0x2E, s, i, a);
        lemma_exp(s, j);
        lemma_digits_end(s, a, j);
    }
    if is_float_rest(s, i) && s[i] == 0x2E {
        let j = digits_end(s, i + 1)->Some_0;
        lemma_ch(0x2E, s, i, i + 1);
        lemma_digits_end(s, i + 1, j);
        lemma_glue(ch(0x2E), p_zero_prefixable_int(), s, i, i + 1, j);
        lemma_exp(s, j);
        assert(at(opt(p_exp()), s, j, n));
        lemma_glue(p_frac(), opt(p_exp()), s, i, j, n);
    }
}

proof fn lemma_special(s: Seq<u32>)
    ensures
        p_special_float()(s) <==> is_special(s, sign_end(s, 0)),
{
    let n = s.len() as int;
    assert(s.subrange(0, n) =~= s);
    let a = lit(seq![0x69u32, 0x6E, 0x66]);
    let b = lit(seq![0x6Eu32, 0x61, 0x6E]);
    if p_special_float()(s) {
        let i = lemma_cut(p_sign(), alt(a, b), s, 0, n);
        lemma_sign(s, 0, i);
        lemma_lit3(0x69, 0x6E, 0x66, s, i, n);
        lemma_lit3(0x6E, 0x61, 0x6E, s, i, n);
        assert(at(a, s, i, n) || at(b, s, i, n));
    }
    if is_special(s, sign_end(s, 0)) {
        let i = sign_end(s, 0);
        lemma_sign(s, 0, i);
        lemma_lit3(0x69, 0x6E, 0x66, s, i, n);
        lemma_lit3(0x6E, 0x61, 0x6E, s, i, n);
        assert(at(alt(a, b), s, i, n));
        lemma_glue(p_sign(), alt(a, b), s, 0, i, n);
    }
}

pub proof fn lemma_float(s: Seq<u32>)
    ensures
        p_float()(s) <==> is_float(s),
{
    let n = s.len() as int;
    let r = alt(p_exp(), cat(p_frac(), opt(p_exp())));
    assert(s.subrange(0, n) =~= s);
    lemma_special(s);
    if cat(p_dec_int(), r)(s) {
        let i = lemma_cut(p_dec_int(), r, s, 0, n);
        lemma_float_rest(s, i);
        lemma_int_end(s, i);
    }
    if int_end(s) is Some && is_float_rest(s, int_end(s)->Some_0) {
        let i = int_end(s)->Some_0;
        lemma_float_rest(s, i);
        lemma_int_end(s, i);
        lemma_glue(p_dec_int(), r, s, 0, i, n);
    }
}

/// No text is both an integer and a float.
pub proof fn lemma_integer_or_float(s: Seq<u32>)
    ensures
        !(is_integer(s) && is_float(s)),
{
    if base(s) != 0 {
        assert(int_end(s) == Some(1int));
    }
}

// --- Characters -----------------------------------------------------------------------------------

/// A character that a number, a boolean or a date can hold: a letter, a digit, or one of `+-_.:`.
pub open spec fn bare(c: u32) -> bool {
    0x30 <= c <= 0x3A || 0x41 <= c <= 0x5A || 0x61 <= c <= 0x7A || c == 0x2B || c == 0x2D || c == 0x5F || c == 0x2E
}

/// Every character from `i` to `j` is `bare`.
pub open spec fn all_bare(s: Seq<u32>, i: int, j: int) -> bool {
    forall|m: int| i <= m < j ==> bare(#[trigger] s[m])
}

proof fn lemma_more_bare(s: Seq<u32>, i: int, b: int)
    requires
        0 <= i <= s.len(),
    ensures
        i <= more_end(s, i, b) <= s.len(),
        all_bare(s, i, more_end(s, i, b)),
    decreases s.len() - i,
{
    if i < s.len() && is_digit(s[i], b) {
        lemma_more_bare(s, i + 1, b);
    } else if i + 1 < s.len() && s[i] == 0x5F && is_digit(s[i + 1], b) {
        lemma_more_bare(s, i + 2, b);
    }
}

pub proof fn lemma_number_bare(s: Seq<u32>)
    ensures
        is_integer(s) || is_float(s) ==> all_bare(s, 0, s.len() as int) && s.len() > 0,
{
    let n = s.len() as int;
    if is_integer(s) && base(s) != 0 {
        lemma_more_bare(s, 3, base(s));
    } else if (is_integer(s) || is_float(s)) && int_end(s) is Some {
        let a = sign_end(s, 0);
        let i = int_end(s)->Some_0;
        lemma_more_bare(s, a + 1, 10);
        assert(all_bare(s, 0, i));
        if is_float(s) && !is_special(s, a) {
            if s[i] == 0x2E {
                let j = digits_end(s, i + 1)->Some_0;
                lemma_more_bare(s, i + 2, 10);
                assert(all_bare(s, 0, j));
                if j < n {
                    lemma_exp_bare(s, j);
                }
            } else {
                lemma_exp_bare(s, i);
            }
        }
    }
}

proof fn lemma_exp_bare(s: Seq<u32>, i: int)
    requires
        is_exp(s, i),
    ensures
        all_bare(s, i, s.len() as int),
{
    lemma_more_bare(s, sign_end(s, i + 1) + 1, 10);
}

// --- The readers ----------------------------------------------------------------------------------

/// Whether `c` is a digit in base `b`.
fn digit_in(c: u32, b: u32) -> (r: bool)
    requires
        b == 2 || b == 8 || b == 10 || b == 16,
    ensures
        r == is_digit(c, b as int),
{
    if b == 16 {
        (0x30 <= c && c <= 0x39) || (0x41 <= c && c <= 0x46) || (0x61 <= c && c <= 0x66)
    } else {
        0x30 <= c && c < 0x30 + b
    }
}

/// Skips the rest of a number's digits.
fn skip_more(s: &[u32], i: usize, b: u32) -> (r: (usize, Ghost<nat>))
    requires
        i <= s@.len(),
        b == 2 || b == 8 || b == 10 || b == 16,
    ensures
        r.0 == more_end(s@, i as int, b as int),
        i <= r.0 <= s@.len(),
        r.1@ <= r.0 - i,
{
    let mut j = i;
    let ghost mut cost: nat = 0;
    loop
        invariant
            i <= j <= s@.len(),
            b == 2 || b == 8 || b == 10 || b == 16,
            more_end(s@, j as int, b as int) == more_end(s@, i as int, b as int),
            cost <= j - i,
        decreases s@.len() - j,
    {
        if j < s.len() && digit_in(s[j], b) {
            j += 1;
        } else if s.len() - j >= 2 && s[j] == 0x5F && digit_in(s[j + 1], b) {
            j += 2;
        } else {
            return (j, Ghost(cost));
        }
        proof {
            cost = cost + 1;
        }
    }
}

/// `digits_end`.
fn skip_digits(s: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= s@.len(),
    ensures
        match r.0 {
            Some(j) => digits_end(s@, i as int) == Some(j as int) && i < j <= s@.len() && r.1@ <= j - i,
            None => digits_end(s@, i as int) is None && r.1@ == 0,
        },
{
    if i < s.len() && digit_in(s[i], 10) {
        let (j, Ghost(n)) = skip_more(s, i + 1, 10);
        (Some(j), Ghost(n))
    } else {
        (None, Ghost(0))
    }
}

/// `sign_end`.
fn skip_sign(s: &[u32], i: usize) -> (r: usize)
    requires
        i <= s@.len(),
    ensures
        r == sign_end(s@, i as int),
        i <= r <= s@.len(),
{
    if i < s.len() && (s[i] == 0x2D || s[i] == 0x2B) {
        i + 1
    } else {
        i
    }
}

/// `int_end`.
fn skip_int(s: &[u32]) -> (r: (Option<usize>, Ghost<nat>))
    ensures
        match r.0 {
            Some(j) => int_end(s@) == Some(j as int) && j <= s@.len() && r.1@ <= j,
            None => int_end(s@) is None && r.1@ == 0,
        },
{
    let i = skip_sign(s, 0);
    if i < s.len() && s[i] == 0x30 {
        (Some(i + 1), Ghost(0))
    } else {
        skip_digits(s, i)
    }
}

/// `is_exp`.
fn read_exp(s: &[u32], i: usize) -> (r: (bool, Ghost<nat>))
    requires
        i <= s@.len(),
    ensures
        r.0 == is_exp(s@, i as int),
        r.1@ <= s@.len() - i,
{
    if i < s.len() && (s[i] == 0x65 || s[i] == 0x45) {
        let a = skip_sign(s, i + 1);
        let (j, Ghost(n)) = skip_digits(s, a);
        match j {
            Some(j) => (j == s.len(), Ghost(n)),
            None => (false, Ghost(n)),
        }
    } else {
        (false, Ghost(0))
    }
}

/// What a number is.
#[derive(Clone, Copy)]
pub enum Kind {
    Integer,
    Float,
    Neither,
}

/// What number `s` is. The cost is within a step for each character.
pub fn read_number(s: &[u32]) -> (r: (Kind, Ghost<nat>))
    ensures
        match r.0 {
            Kind::Integer => is_integer(s@),
            Kind::Float => is_float(s@),
            Kind::Neither => !is_integer(s@) && !is_float(s@),
        },
        r.1@ <= s@.len(),
{
    let ghost t = s@;
    let b: u32 = if s.len() < 2 || s[0] != 0x30 {
        0
    } else if s[1] == 0x78 {
        16
    } else if s[1] == 0x6F {
        8
    } else if s[1] == 0x62 {
        2
    } else {
        0
    };
    if b != 0 {
        proof {
            assert(int_end(t) == Some(1int));
            assert(!is_float(t));
        }
        if s.len() > 2 && digit_in(s[2], b) {
            let (j, Ghost(n)) = skip_more(s, 3, b);
            return (
                if j == s.len() {
                    Kind::Integer
                } else {
                    Kind::Neither
                },
                Ghost(n),
            );
        }
        return (Kind::Neither, Ghost(0));
    }
    let a = skip_sign(s, 0);
    if s.len() - a == 3 && ((s[a] == 0x69 && s[a + 1] == 0x6E && s[a + 2] == 0x66) || (s[a] == 0x6E && s[a + 1] == 0x61 && s[a + 2]
        == 0x6E)) {
        return (Kind::Float, Ghost(0));
    }
    let (i, Ghost(n)) = skip_int(s);
    let i = match i {
        Some(i) => i,
        None => {
            return (Kind::Neither, Ghost(n));
        },
    };
    if i == s.len() {
        return (Kind::Integer, Ghost(n));
    }
    if s[i] == 0x2E {
        let (j, Ghost(n1)) = skip_digits(s, i + 1);
        return match j {
            None => (Kind::Neither, Ghost(n + n1)),
            Some(j) => if j == s.len() {
                (Kind::Float, Ghost(n + n1))
            } else {
                let (e, Ghost(n2)) = read_exp(s, j);
                (
                    if e {
                        Kind::Float
                    } else {
                        Kind::Neither
                    },
                    Ghost(n + n1 + n2),
                )
            },
        };
    }
    let (e, Ghost(n1)) = read_exp(s, i);
    (
        if e {
            Kind::Float
        } else {
            Kind::Neither
        },
        Ghost(n + n1),
    )
}

} // verus!
