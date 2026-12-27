//! Reading a number, RFC 8259 §6, and the three literal names, §3.
//!
//! A number can be the start of a longer one (`1` of `12`), so its end is found by reading as far as
//! the rules allow. Where a value ends, white space, `,`, `]`, `}` or the end of the text follows
//! (`cont::follows`), so no shorter number could have been meant.

#[cfg(verus_only)]
use crate::cont::follows;
#[cfg(verus_only)]
use crate::pos::*;
#[cfg(verus_only)]
use pruvo_core::grammar::*;
#[cfg(verus_only)]
use pruvo_core::interp::grammar::{lemma_plus_class, lemma_star_class};
#[cfg(verus_only)]
use pruvo_json_spec::syntax::*;
use vstd::prelude::*;

verus! {

/// `DIGIT`.
pub open spec fn digit(c: u32) -> bool {
    0x30 <= c <= 0x39
}

/// The characters from `a` to `b` are digits.
pub open spec fn all_digits(s: Seq<u32>, a: int, b: int) -> bool {
    0 <= a <= b <= s.len() && forall|m: int| a <= m < b ==> digit(#[trigger] s[m])
}

/// The digits from `a` end at `b`.
pub open spec fn run(s: Seq<u32>, a: int, b: int) -> bool {
    all_digits(s, a, b) && (b < s.len() ==> !digit(s[b]))
}

/// `*DIGIT` and `1*DIGIT`.
proof fn lemma_digits(s: Seq<u32>, a: int, b: int)
    ensures
        at(star(p_digit()), s, a, b) <==> all_digits(s, a, b),
        at(plus(p_digit()), s, a, b) <==> all_digits(s, a, b) && a < b,
{
    let c = |c: u32| 0x30 <= c <= 0x39;
    if 0 <= a <= b <= s.len() {
        let t = s.subrange(a, b);
        lemma_star_class(c, t);
        lemma_plus_class(c, t);
        if forall|i: int| 0 <= i < t.len() ==> c(#[trigger] t[i]) {
            assert forall|m: int| a <= m < b implies digit(#[trigger] s[m]) by {
                assert(c(t[m - a]));
            }
        }
        if all_digits(s, a, b) {
            assert forall|i: int| 0 <= i < t.len() implies c(#[trigger] t[i]) by {
                assert(digit(s[a + i]));
            }
        }
    }
}

/// `int` from `a` to `b`.
pub open spec fn int_at(s: Seq<u32>, a: int, b: int) -> bool {
    all_digits(s, a, b) && a < b && (s[a] == 0x30 ==> b == a + 1)
}

proof fn lemma_int(s: Seq<u32>, a: int, b: int)
    ensures
        at(p_int(), s, a, b) <==> int_at(s, a, b),
{
    lemma_ch(0x30, s, a, b);
    let d = p_digit1_9();
    if at(cat(d, star(p_digit())), s, a, b) {
        let m = lemma_cut(d, star(p_digit()), s, a, b);
        assert(s.subrange(a, m)[0] == s[a]);
        lemma_digits(s, m, b);
    }
    if int_at(s, a, b) && s[a] != 0x30 {
        assert(s.subrange(a, a + 1)[0] == s[a]);
        lemma_digits(s, a + 1, b);
        lemma_glue(d, star(p_digit()), s, a, a + 1, b);
    }
}

/// `frac` from `a` to `b`.
pub open spec fn frac_at(s: Seq<u32>, a: int, b: int) -> bool {
    0 <= a < s.len() && s[a] == 0x2E && all_digits(s, a + 1, b) && a + 1 < b
}

proof fn lemma_frac(s: Seq<u32>, a: int, b: int)
    ensures
        at(p_frac(), s, a, b) <==> frac_at(s, a, b),
{
    if at(p_frac(), s, a, b) {
        let m = lemma_cut(ch(0x2E), plus(p_digit()), s, a, b);
        lemma_ch(0x2E, s, a, m);
        lemma_digits(s, m, b);
    }
    if frac_at(s, a, b) {
        lemma_ch(0x2E, s, a, a + 1);
        lemma_digits(s, a + 1, b);
        lemma_glue(ch(0x2E), plus(p_digit()), s, a, a + 1, b);
    }
}

/// `-` or `+`.
pub open spec fn sign(c: u32) -> bool {
    c == 0x2D || c == 0x2B
}

/// `e` or `E`.
pub open spec fn is_e(c: u32) -> bool {
    c == 0x65 || c == 0x45
}

/// Where the digits of an exponent whose `e` is at `a` start.
pub open spec fn exp_digits(s: Seq<u32>, a: int) -> int {
    if a + 1 < s.len() && sign(s[a + 1]) {
        a + 2
    } else {
        a + 1
    }
}

/// `exp` from `a` to `b`.
pub open spec fn exp_at(s: Seq<u32>, a: int, b: int) -> bool {
    0 <= a < s.len() && is_e(s[a]) && all_digits(s, exp_digits(s, a), b) && exp_digits(s, a) < b
}

proof fn lemma_exp(s: Seq<u32>, a: int, b: int)
    ensures
        at(p_exp(), s, a, b) <==> exp_at(s, a, b),
{
    let e = alt(ch(0x65), ch(0x45));
    let g = alt(ch(0x2D), ch(0x2B));
    let ds = plus(p_digit());
    if at(p_exp(), s, a, b) {
        let m = lemma_cut(e, cat(opt(g), ds), s, a, b);
        lemma_ch(0x65, s, a, m);
        lemma_ch(0x45, s, a, m);
        assert(at(ch(0x65), s, a, m) || at(ch(0x45), s, a, m));
        let n = lemma_cut(opt(g), ds, s, m, b);
        lemma_ch(0x2D, s, m, n);
        lemma_ch(0x2B, s, m, n);
        lemma_digits(s, n, b);
        if m < n {
            assert(at(ch(0x2D), s, m, n) || at(ch(0x2B), s, m, n));
        } else {
            assert(digit(s[n]));
        }
    }
    if exp_at(s, a, b) {
        let n = exp_digits(s, a);
        lemma_ch(0x65, s, a, a + 1);
        lemma_ch(0x45, s, a, a + 1);
        assert(at(e, s, a, a + 1));
        lemma_ch(0x2D, s, a + 1, n);
        lemma_ch(0x2B, s, a + 1, n);
        assert(at(opt(g), s, a + 1, n));
        lemma_digits(s, n, b);
        lemma_glue(opt(g), ds, s, a + 1, n, b);
        lemma_glue(e, cat(opt(g), ds), s, a, a + 1, b);
    }
}

/// A `number` from `k` to `j` by the ends of its parts: the sign's, the integer's and the fraction's.
pub open spec fn parts(s: Seq<u32>, k: int, a: int, b: int, c: int, j: int) -> bool {
    &&& 0 <= k < s.len()
    &&& (a == k || (a == k + 1 && s[k] == 0x2D))
    &&& int_at(s, a, b)
    &&& (c == b || frac_at(s, b, c))
    &&& (j == c || exp_at(s, c, j))
}

proof fn lemma_parts_make(s: Seq<u32>, k: int, a: int, b: int, c: int, j: int)
    requires
        parts(s, k, a, b, c, j),
    ensures
        at(p_number(), s, k, j),
{
    lemma_ch(0x2D, s, k, a);
    lemma_int(s, a, b);
    lemma_frac(s, b, c);
    lemma_exp(s, c, j);
    assert(at(opt(ch(0x2D)), s, k, a));
    assert(at(opt(p_frac()), s, b, c));
    assert(at(opt(p_exp()), s, c, j));
    lemma_glue(opt(p_frac()), opt(p_exp()), s, b, c, j);
    lemma_glue(p_int(), cat(opt(p_frac()), opt(p_exp())), s, a, b, j);
    lemma_glue(opt(ch(0x2D)), cat(p_int(), cat(opt(p_frac()), opt(p_exp()))), s, k, a, j);
}

proof fn lemma_parts_find(s: Seq<u32>, k: int, j: int) -> (r: (int, int, int))
    requires
        at(p_number(), s, k, j),
    ensures
        parts(s, k, r.0, r.1, r.2, j),
{
    let a = lemma_cut(opt(ch(0x2D)), cat(p_int(), cat(opt(p_frac()), opt(p_exp()))), s, k, j);
    let b = lemma_cut(p_int(), cat(opt(p_frac()), opt(p_exp())), s, a, j);
    let c = lemma_cut(opt(p_frac()), opt(p_exp()), s, b, j);
    lemma_ch(0x2D, s, k, a);
    lemma_int(s, a, b);
    lemma_frac(s, b, c);
    lemma_exp(s, c, j);
    (a, b, c)
}

/// The end of the digits from `a`.
fn skip_digits(s: &[u32], a: usize) -> (r: (usize, Ghost<nat>))
    requires
        a <= s@.len(),
    ensures
        run(s@, a as int, r.0 as int),
        r.1@ == r.0 - a,
{
    let mut b = a;
    while b < s.len() && 0x30 <= s[b] && s[b] <= 0x39
        invariant
            all_digits(s@, a as int, b as int),
        decreases s@.len() - b,
    {
        b += 1;
    }
    (b, Ghost((b - a) as nat))
}

/// Where the integer of a number at `k` starts: past the minus sign, if there is one.
pub open spec fn int_start(s: Seq<u32>, k: int) -> int {
    if s[k] == 0x2D {
        k + 1
    } else {
        k
    }
}

/// `b` is as far as the integer from `a` goes.
pub open spec fn int_end(s: Seq<u32>, a: int, b: int) -> bool {
    int_at(s, a, b) && (s[a] != 0x30 ==> run(s, a, b))
}

/// `c` is as far as the fraction from `b` goes, if there is one.
pub open spec fn frac_end(s: Seq<u32>, b: int, c: int) -> bool {
    if b < s.len() && s[b] == 0x2E {
        run(s, b + 1, c)
    } else {
        c == b
    }
}

/// `e` is as far as the exponent from `c` goes, if there is one.
pub open spec fn exp_end(s: Seq<u32>, c: int, e: int) -> bool {
    if c < s.len() && is_e(s[c]) {
        run(s, exp_digits(s, c), e)
    } else {
        e == c
    }
}

/// Digits that end where no digit follows end where the run does.
proof fn lemma_run_end(s: Seq<u32>, a: int, b: int, b2: int)
    requires
        run(s, a, b),
        run(s, a, b2),
    ensures
        b == b2,
{
    if b < b2 {
        assert(digit(s[b]));
    }
    if b2 < b {
        assert(digit(s[b2]));
    }
}

/// The parts of a number that ends where a value can are as long as they can be.
proof fn lemma_longest(s: Seq<u32>, k: int, a: int, b: int, c: int, j: int)
    requires
        parts(s, k, a, b, c, j),
        follows(s, j),
    ensures
        a == int_start(s, k),
        int_end(s, a, b),
        frac_end(s, b, c),
        exp_end(s, c, j),
{
    assert(digit(s[a]));
    assert(c != b ==> digit(s[b + 1]));
}

/// Such a number's ends are the ones found by reading as far as the rules allow.
proof fn lemma_same_int(s: Seq<u32>, k: int, a: int, b: int, a2: int, b2: int, c2: int, j: int)
    requires
        a == int_start(s, k),
        int_end(s, a, b),
        parts(s, k, a2, b2, c2, j),
        follows(s, j),
    ensures
        a2 == a,
        b2 == b,
{
    lemma_longest(s, k, a2, b2, c2, j);
    if s[a] != 0x30 {
        lemma_run_end(s, a, b, b2);
    }
}

/// The same past the fraction.
proof fn lemma_same_frac(s: Seq<u32>, k: int, a: int, b: int, c: int, a2: int, b2: int, c2: int, j: int)
    requires
        a == int_start(s, k),
        int_end(s, a, b),
        frac_end(s, b, c),
        parts(s, k, a2, b2, c2, j),
        follows(s, j),
    ensures
        b2 == b,
        c2 == c,
{
    lemma_same_int(s, k, a, b, a2, b2, c2, j);
    lemma_longest(s, k, a2, b2, c2, j);
    if b < s.len() && s[b] == 0x2E {
        lemma_run_end(s, b + 1, c, c2);
    }
}

/// The longest reading is the only one that ends where a value can.
proof fn lemma_number_end(s: Seq<u32>, k: int, a: int, b: int, c: int, e: int)
    requires
        a == int_start(s, k),
        int_end(s, a, b),
        frac_end(s, b, c),
        exp_end(s, c, e),
    ensures
        forall|j: int| #[trigger] at(p_number(), s, k, j) && follows(s, j) ==> j == e,
{
    assert forall|j: int| #[trigger] at(p_number(), s, k, j) && follows(s, j) implies j == e by {
        let (a2, b2, c2) = lemma_parts_find(s, k, j);
        lemma_same_frac(s, k, a, b, c, a2, b2, c2, j);
        lemma_longest(s, k, a2, b2, c2, j);
        if c < s.len() && is_e(s[c]) {
            lemma_run_end(s, exp_digits(s, c), e, j);
        }
    }
}

/// Two numbers at `k` that end where a value can are the same one.
pub proof fn lemma_number_same(s: Seq<u32>, k: int, i: int, j: int)
    requires
        at(p_number(), s, k, i),
        at(p_number(), s, k, j),
        follows(s, i),
        follows(s, j),
    ensures
        i == j,
{
    let (a, b, c) = lemma_parts_find(s, k, i);
    lemma_longest(s, k, a, b, c, i);
    lemma_number_end(s, k, a, b, c, i);
}

/// Without a digit where the integer must start, there is no number.
proof fn lemma_no_int(s: Seq<u32>, k: int)
    requires
        0 <= k < s.len(),
        int_start(s, k) < s.len() ==> !digit(s[int_start(s, k)]),
    ensures
        forall|j: int| ! #[trigger] at(p_number(), s, k, j),
{
    assert forall|j: int| ! #[trigger] at(p_number(), s, k, j) by {
        if at(p_number(), s, k, j) {
            let (a2, b2, c2) = lemma_parts_find(s, k, j);
            assert(digit(s[a2]));
        }
    }
}

/// A decimal point with no digit after it: no number here ends where a value can.
proof fn lemma_no_frac(s: Seq<u32>, k: int, a: int, b: int)
    requires
        a == int_start(s, k),
        int_end(s, a, b),
        b < s.len(),
        s[b] == 0x2E,
        run(s, b + 1, b + 1),
    ensures
        forall|j: int| #[trigger] at(p_number(), s, k, j) ==> !follows(s, j),
{
    assert forall|j: int| #[trigger] at(p_number(), s, k, j) implies !follows(s, j) by {
        let (a2, b2, c2) = lemma_parts_find(s, k, j);
        if follows(s, j) {
            lemma_same_int(s, k, a, b, a2, b2, c2, j);
            if c2 != b2 {
                assert(digit(s[b + 1]));
            }
        }
    }
}

/// An `e` with no digits after it: no number here ends where a value can.
proof fn lemma_no_exp(s: Seq<u32>, k: int, a: int, b: int, c: int)
    requires
        a == int_start(s, k),
        int_end(s, a, b),
        frac_end(s, b, c),
        0 <= c < s.len(),
        is_e(s[c]),
        run(s, exp_digits(s, c), exp_digits(s, c)),
    ensures
        forall|j: int| #[trigger] at(p_number(), s, k, j) ==> !follows(s, j),
{
    assert forall|j: int| #[trigger] at(p_number(), s, k, j) implies !follows(s, j) by {
        let (a2, b2, c2) = lemma_parts_find(s, k, j);
        if follows(s, j) {
            lemma_same_frac(s, k, a, b, c, a2, b2, c2, j);
            if j != c2 {
                assert(digit(s[exp_digits(s, c)]));
            }
        }
    }
}

/// The end of the number at `k`, or `None` if none is there. If a number at `k` ends where a value can,
/// it is this one. The cost is at most a step for each character read.
pub fn read_number(s: &[u32], k: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        k < s@.len(),
    ensures
        match r.0 {
            Some(e) => {
                &&& k < e <= s@.len()
                &&& at(p_number(), s@, k as int, e as int)
                &&& forall|j: int| #[trigger] at(p_number(), s@, k as int, j) && follows(s@, j) ==> j == e
                &&& r.1@ <= e - k
            },
            None => {
                &&& forall|j: int| #[trigger] at(p_number(), s@, k as int, j) ==> !follows(s@, j)
                &&& r.1@ <= s@.len() - k
            },
        },
{
    let ghost t = s@;
    let ghost k0 = k as int;
    let a = if s[k] == 0x2D {
        k + 1
    } else {
        k
    };
    if a >= s.len() || s[a] < 0x30 || s[a] > 0x39 {
        proof {
            lemma_no_int(t, k0);
        }
        return (None, Ghost(0));
    }
    let ghost a0 = a as int;
    let (b, Ghost(n1)) = if s[a] == 0x30 {
        (a + 1, Ghost(0nat))
    } else {
        skip_digits(s, a)
    };
    let ghost b0 = b as int;
    assert(int_end(t, a0, b0)) by {
        assert(digit(t[a0]));
    }
    let (c, Ghost(n2)) = if b < s.len() && s[b] == 0x2E {
        let (c, Ghost(n)) = skip_digits(s, b + 1);
        if c == b + 1 {
            proof {
                lemma_no_frac(t, k0, a0, b0);
            }
            return (None, Ghost(n1 + n));
        }
        (c, Ghost(n))
    } else {
        (b, Ghost(0nat))
    };
    let ghost c0 = c as int;
    assert(frac_end(t, b0, c0));
    let (e, Ghost(n3)) = if c < s.len() && (s[c] == 0x65 || s[c] == 0x45) {
        let d = if s.len() - c >= 2 && (s[c + 1] == 0x2D || s[c + 1] == 0x2B) {
            c + 2
        } else {
            c + 1
        };
        assert(d == exp_digits(t, c0));
        let (e, Ghost(n)) = skip_digits(s, d);
        if e == d {
            proof {
                lemma_no_exp(t, k0, a0, b0, c0);
            }
            return (None, Ghost(n1 + n2 + n));
        }
        (e, Ghost(n))
    } else {
        (c, Ghost(0nat))
    };
    proof {
        assert(exp_end(t, c0, e as int));
        assert(parts(t, k0, a0, b0, c0, e as int));
        lemma_parts_make(t, k0, a0, b0, c0, e as int);
        lemma_number_end(t, k0, a0, b0, c0, e as int);
    }
    (Some(e), Ghost(n1 + n2 + n3))
}

/// The four characters `a b c d` are at `k`.
pub fn four_at(s: &[u32], k: usize, a: u32, b: u32, c: u32, d: u32) -> (r: bool)
    requires
        k <= s@.len(),
    ensures
        r == at(lit(seq![a, b, c, d]), s@, k as int, k + 4),
{
    let r = s.len() - k >= 4 && s[k] == a && s[k + 1] == b && s[k + 2] == c && s[k + 3] == d;
    proof {
        let w = seq![a, b, c, d];
        if k + 4 <= s@.len() {
            let t = s@.subrange(k as int, k + 4);
            if r {
                assert(t =~= w);
            }
            if t == w {
                assert(t[0] == a && t[1] == b && t[2] == c && t[3] == d);
            }
        }
    }
    r
}

/// The five characters of `false` are at `k`.
pub fn false_at(s: &[u32], k: usize) -> (r: bool)
    requires
        k <= s@.len(),
    ensures
        r == at(p_false(), s@, k as int, k + 5),
{
    let r = s.len() - k >= 5 && s[k] == 0x66 && s[k + 1] == 0x61 && s[k + 2] == 0x6C && s[k + 3] == 0x73 && s[k + 4] == 0x65;
    proof {
        let w = seq![0x66u32, 0x61, 0x6C, 0x73, 0x65];
        if k + 5 <= s@.len() {
            let t = s@.subrange(k as int, k + 5);
            if r {
                assert(t =~= w);
            }
            if t == w {
                assert(t[0] == 0x66 && t[1] == 0x61 && t[2] == 0x6C && t[3] == 0x73 && t[4] == 0x65);
            }
        }
    }
    r
}

} // verus!
