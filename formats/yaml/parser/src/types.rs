//! What a scalar means under the Core schema (`pruvo_yaml_spec::value::scalar_value_of`): the table of §10.3.2,
//! read from left to right, and what the schema's own tags allow.

#[cfg(verus_only)]
use crate::blank::{cend, lemma_cend, lemma_cend_is};
#[cfg(verus_only)]
use crate::resolve::core_prefix;
use crate::result::TagX;
#[cfg(verus_only)]
use crate::result::tag_view;
#[cfg(verus_only)]
use pruvo_core::grammar::*;
#[cfg(verus_only)]
use pruvo_core::interp::grammar::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::Tag;
#[cfg(verus_only)]
use pruvo_yaml_spec::value::*;
use vstd::prelude::*;

verus! {

// --- The rows as positions ------------------------------------------------------------------------

pub open spec fn dig() -> spec_fn(u32) -> bool {
    |c: u32| is_ns_dec_digit(c)
}

/// Where the digits from `i` end.
pub open spec fn run(t: Seq<u32>, i: int) -> int {
    cend(dig(), t, i)
}

/// The length of a sign at `i`.
pub open spec fn sign_at(t: Seq<u32>, i: int) -> int {
    if 0 <= i < t.len() && (t[i] == 0x2D || t[i] == 0x2B) {
        1
    } else {
        0
    }
}

/// `t` ends with digits from `i` on, at least one.
pub open spec fn digits_from(t: Seq<u32>, i: int) -> bool {
    0 <= i < t.len() && run(t, i) == t.len()
}

/// `t` has a point at `i`.
pub open spec fn point_at(t: Seq<u32>, i: int) -> bool {
    0 <= i < t.len() && t[i] == 0x2E
}

/// Where a decimal number from `a` on ends, without its exponent.
pub open spec fn dec_end(t: Seq<u32>, a: int) -> int {
    let b = run(t, a);
    if point_at(t, b) {
        run(t, b + 1)
    } else {
        b
    }
}

/// It has a digit.
pub open spec fn dec_ok(t: Seq<u32>, a: int) -> bool {
    if point_at(t, run(t, a)) {
        dec_end(t, a) > a + 1
    } else {
        dec_end(t, a) > a
    }
}

pub open spec fn mark_at(t: Seq<u32>, e: int) -> bool {
    0 <= e < t.len() && (t[e] == 0x65 || t[e] == 0x45)
}

/// `t` is a number of row 7.
pub open spec fn number_ok(t: Seq<u32>) -> bool {
    let a = sign_at(t, 0);
    let e = dec_end(t, a);
    dec_ok(t, a) && (e == t.len() || (mark_at(t, e) && digits_from(t, e + 1 + sign_at(t, e + 1))))
}

/// Where `A B` cuts a text.
proof fn lemma_cut(a: Lang, b: Lang, s: Seq<u32>) -> (i: int)
    requires
        cat(a, b)(s),
    ensures
        0 <= i <= s.len(),
        a(s.subrange(0, i)),
        b(s.subrange(i, s.len() as int)),
{
    choose|i: int| 0 <= i <= s.len() && #[trigger] a(s.subrange(0, i)) && b(s.subrange(i, s.len() as int))
}

proof fn lemma_digits(s: Seq<u32>)
    ensures
        core_digits()(s) == digits_from(s, 0),
{
    lemma_plus_class(|c: u32| is_ns_dec_digit(c), s);
    lemma_cend(dig(), s, 0);
    if s.len() > 0 && forall|i: int| 0 <= i < s.len() ==> is_ns_dec_digit(#[trigger] s[i]) {
        lemma_cend_is(dig(), s, 0, s.len() as int);
    }
}

/// The digits of a part of `t` are those of `t`.
proof fn lemma_run_part(t: Seq<u32>, a: int, i: int)
    requires
        0 <= a <= t.len(),
        0 <= i <= t.len() - a,
    ensures
        run(t.subrange(a, t.len() as int), i) + a == run(t, a + i),
{
    let s = t.subrange(a, t.len() as int);
    lemma_cend(dig(), s, i);
    let j = run(s, i);
    assert forall|k: int| a + i <= k < a + j implies dig()(#[trigger] t[k]) by {
        assert(t[k] == s[k - a]);
    }
    if j < s.len() {
        assert(t[a + j] == s[j]);
    }
    lemma_cend_is(dig(), t, a + i, a + j);
}

proof fn lemma_from_part(t: Seq<u32>, a: int, i: int)
    requires
        0 <= a <= t.len(),
        0 <= i <= t.len() - a,
    ensures
        digits_from(t.subrange(a, t.len() as int), i) == digits_from(t, a + i),
{
    lemma_run_part(t, a, i);
}

/// `[-+]? A`, if no text of `A` starts with a sign.
proof fn lemma_signed(a: Lang, t: Seq<u32>)
    requires
        forall|s: Seq<u32>| #[trigger] a(s) ==> sign_at(s, 0) == 0,
    ensures
        cat(opt(core_sign()), a)(t) == a(t.subrange(sign_at(t, 0), t.len() as int)),
{
    let n = t.len() as int;
    let l = sign_at(t, 0);
    let r = t.subrange(l, n);
    if cat(opt(core_sign()), a)(t) {
        let i = lemma_cut(opt(core_sign()), a, t);
        if i == 0 {
            assert(t.subrange(0, n) =~= t);
            assert(l == 0);
        } else {
            assert(t.subrange(0, i)[0] == t[0]);
        }
        assert(i == l);
    }
    if a(r) {
        if l == 1 {
            assert(core_sign()(t.subrange(0, 1)));
        } else {
            assert(t.subrange(0, 0).len() == 0);
        }
        assert(opt(core_sign())(t.subrange(0, l)));
    }
}

pub proof fn lemma_int_10(t: Seq<u32>)
    ensures
        core_int_10()(t) == digits_from(t, sign_at(t, 0)),
{
    assert forall|s: Seq<u32>| #[trigger] core_digits()(s) implies sign_at(s, 0) == 0 by {
        lemma_digits(s);
        lemma_cend(dig(), s, 0);
    }
    lemma_signed(core_digits(), t);
    let l = sign_at(t, 0);
    lemma_digits(t.subrange(l, t.len() as int));
    lemma_from_part(t, l, 0);
}

/// `w A`, for a word `w` of two characters.
proof fn lemma_word_then(w: Seq<u32>, a: Lang, t: Seq<u32>)
    requires
        w.len() == 2,
    ensures
        cat(lit(w), a)(t) == (t.len() >= 2 && t[0] == w[0] && t[1] == w[1] && a(t.subrange(2, t.len() as int))),
{
    if cat(lit(w), a)(t) {
        let i = lemma_cut(lit(w), a, t);
        assert(t.subrange(0, i) == w);
        assert(t[0] == w[0] && t[1] == w[1]);
    }
    if t.len() >= 2 && t[0] == w[0] && t[1] == w[1] && a(t.subrange(2, t.len() as int)) {
        assert(t.subrange(0, 2) =~= w);
        assert(lit(w)(t.subrange(0, 2)));
    }
}

/// All of `t` from 2 on satisfies `c`, and there is some.
pub open spec fn rest_is(c: spec_fn(u32) -> bool, t: Seq<u32>) -> bool {
    t.len() > 2 && forall|k: int| 2 <= k < t.len() ==> c(#[trigger] t[k])
}

proof fn lemma_rest(c: spec_fn(u32) -> bool, t: Seq<u32>)
    requires
        t.len() >= 2,
    ensures
        plus(class(c))(t.subrange(2, t.len() as int)) == rest_is(c, t),
{
    let s = t.subrange(2, t.len() as int);
    lemma_plus_class(c, s);
    if rest_is(c, t) {
        assert forall|i: int| 0 <= i < s.len() implies c(#[trigger] s[i]) by {
            assert(s[i] == t[i + 2]);
        }
    }
    if plus(class(c))(s) {
        assert forall|k: int| 2 <= k < t.len() implies c(#[trigger] t[k]) by {
            assert(s[k - 2] == t[k]);
        }
    }
}

pub open spec fn oct() -> spec_fn(u32) -> bool {
    |c: u32| 0x30 <= c <= 0x37
}

pub open spec fn hexa() -> spec_fn(u32) -> bool {
    |c: u32| is_ns_hex_digit(c)
}

/// `t` starts with `0` and then `c`.
pub open spec fn prefixed(t: Seq<u32>, c: u32) -> bool {
    t.len() >= 2 && t[0] == 0x30 && t[1] == c
}

pub proof fn lemma_int_8(t: Seq<u32>)
    ensures
        core_int_8()(t) == (prefixed(t, 0x6F) && rest_is(oct(), t)),
{
    reveal_strlit("0o");
    let c = |c: u32| '0' as u32 <= c <= '7' as u32;
    lemma_word_then(str("0o"), plus(class(c)), t);
    if t.len() >= 2 {
        lemma_rest(c, t);
        if rest_is(c, t) {
            assert forall|k: int| 2 <= k < t.len() implies oct()(#[trigger] t[k]) by {
                assert(c(t[k]));
            }
        }
        if rest_is(oct(), t) {
            assert forall|k: int| 2 <= k < t.len() implies c(#[trigger] t[k]) by {
                assert(oct()(t[k]));
            }
        }
    }
}

pub proof fn lemma_int_16(t: Seq<u32>)
    ensures
        core_int_16()(t) == (prefixed(t, 0x78) && rest_is(hexa(), t)),
{
    reveal_strlit("0x");
    lemma_word_then(str("0x"), plus(class(|c: u32| is_ns_hex_digit(c))), t);
    if t.len() >= 2 {
        lemma_rest(|c: u32| is_ns_hex_digit(c), t);
    }
}

/// `t` is a decimal number without a sign or an exponent.
spec fn plain_dec(t: Seq<u32>) -> bool {
    dec_ok(t, 0) && dec_end(t, 0) == t.len()
}

proof fn lemma_dot()
    ensures
        str(".") == seq![0x2Eu32],
{
    reveal_strlit(".");
    assert(str(".") =~= seq![0x2Eu32]);
}

proof fn lemma_decimal(s: Seq<u32>)
    ensures
        core_decimal()(s) == plain_dec(s),
{
    let n = s.len() as int;
    let d = dig();
    let c = |c: u32| is_ns_dec_digit(c);
    let after = cat(lit(str(".")), star(class(c)));
    lemma_dot();
    let b = run(s, 0);
    lemma_cend(d, s, 0);
    if core_decimal()(s) {
        if cat(lit(str(".")), core_digits())(s) {
            let i = lemma_cut(lit(str(".")), core_digits(), s);
            assert(s.subrange(0, i) == seq![0x2Eu32]);
            assert(s.subrange(0, 1)[0] == s[0]);
            lemma_digits(s.subrange(1, n));
            lemma_from_part(s, 1, 0);
            assert(b == 0);
        } else {
            let i = lemma_cut(core_digits(), opt(after), s);
            let x = s.subrange(0, i);
            let y = s.subrange(i, n);
            lemma_digits(x);
            lemma_cend(d, x, 0);
            assert forall|k: int| 0 <= k < i implies d(#[trigger] s[k]) by {
                assert(x[k] == s[k]);
            }
            if y.len() > 0 {
                assert(after(y));
                let j = lemma_cut(lit(str(".")), star(class(c)), y);
                assert(y.subrange(0, j) == seq![0x2Eu32]);
                assert(y.subrange(0, 1)[0] == s[i]);
                lemma_cend_is(d, s, 0, i);
                let z = y.subrange(1, y.len() as int);
                lemma_star_class(c, z);
                assert forall|k: int| i + 1 <= k < n implies d(#[trigger] s[k]) by {
                    assert(z[k - i - 1] == s[k]);
                }
                lemma_cend_is(d, s, i + 1, n);
            } else {
                lemma_cend_is(d, s, 0, n);
            }
        }
    }
    if plain_dec(s) {
        if point_at(s, b) {
            lemma_cend(d, s, b + 1);
            if b == 0 {
                assert(s.subrange(0, 1) =~= seq![0x2Eu32]);
                lemma_digits(s.subrange(1, n));
                lemma_from_part(s, 1, 0);
                assert(cat(lit(str(".")), core_digits())(s));
            } else {
                let x = s.subrange(0, b);
                let y = s.subrange(b, n);
                assert forall|k: int| 0 <= k < b implies d(#[trigger] x[k]) by {
                    assert(x[k] == s[k]);
                }
                lemma_cend_is(d, x, 0, b);
                lemma_digits(x);
                let z = y.subrange(1, y.len() as int);
                assert(y.subrange(0, 1) =~= seq![0x2Eu32]);
                assert forall|k: int| 0 <= k < z.len() implies c(#[trigger] z[k]) by {
                    assert(z[k] == s[b + 1 + k]);
                    assert(d(s[b + 1 + k]));
                }
                lemma_star_class(c, z);
                assert(after(y));
                assert(opt(after)(y));
            }
        } else {
            assert(s.subrange(0, n) =~= s);
            assert(s.subrange(n, n).len() == 0);
            lemma_digits(s);
            assert(core_digits()(s.subrange(0, n)) && opt(after)(s.subrange(n, n)));
        }
    }
}

proof fn lemma_exponent(s: Seq<u32>)
    ensures
        core_exponent()(s) == (mark_at(s, 0) && digits_from(s, 1 + sign_at(s, 1))),
{
    let c = |c: u32| is_exponent_mark(c);
    lemma_cat_class_left(c, cat(opt(core_sign()), core_digits()), s);
    if s.len() >= 1 {
        let r = s.subrange(1, s.len() as int);
        lemma_int_10(r);
        assert(sign_at(r, 0) == sign_at(s, 1)) by {
            if s.len() > 1 {
                assert(r[0] == s[1]);
            }
        }
        if s.len() > 1 {
            lemma_from_part(s, 1, sign_at(r, 0));
        }
    }
}

/// What a decimal number without a sign has: digits and at most one point.
proof fn lemma_dec_chars(s: Seq<u32>, a: int)
    requires
        0 <= a <= s.len(),
    ensures
        a <= dec_end(s, a) <= s.len(),
        forall|k: int| a <= k < dec_end(s, a) ==> dig()(#[trigger] s[k]) || (k == run(s, a) && s[k] == 0x2E),
        dec_end(s, a) < s.len() ==> !dig()(s[dec_end(s, a)]),
{
    lemma_cend(dig(), s, a);
    let b = run(s, a);
    if point_at(s, b) {
        lemma_cend(dig(), s, b + 1);
    }
}

/// `dec_end` and `dec_ok` of a part of `t`, up to `e`, if the number does not go on after it.
proof fn lemma_dec_part(t: Seq<u32>, a: int, e: int)
    requires
        0 <= a <= e <= t.len(),
        e < t.len() ==> mark_at(t, e),
    ensures
        plain_dec(t.subrange(a, e)) == (dec_ok(t, a) && dec_end(t, a) == e),
{
    let s = t.subrange(a, e);
    let d = dig();
    let b = run(s, 0);
    lemma_cend(d, s, 0);
    assert forall|k: int| a <= k < a + b implies d(#[trigger] t[k]) by {
        assert(t[k] == s[k - a]);
    }
    if a + b < t.len() {
        if b < s.len() {
            assert(t[a + b] == s[b]);
        }
        assert(!d(t[a + b]));
    }
    lemma_cend_is(d, t, a, a + b);
    if point_at(s, b) {
        assert(t[a + b] == s[b]);
        let c = run(s, b + 1);
        lemma_cend(d, s, b + 1);
        assert forall|k: int| a + b + 1 <= k < a + c implies d(#[trigger] t[k]) by {
            assert(t[k] == s[k - a]);
        }
        if a + c < t.len() {
            if c < s.len() {
                assert(t[a + c] == s[c]);
            }
            assert(!d(t[a + c]));
        }
        lemma_cend_is(d, t, a + b + 1, a + c);
    } else if point_at(t, a + b) {
        assert(a + b < e ==> s[b] == t[a + b]);
        assert(false);
    }
}

proof fn lemma_float_number(t: Seq<u32>)
    ensures
        core_float_number()(t) == number_ok(t),
{
    let n = t.len() as int;
    let l = sign_at(t, 0);
    let u = cat(core_decimal(), opt(core_exponent()));
    assert forall|s: Seq<u32>| #[trigger] u(s) implies sign_at(s, 0) == 0 by {
        let i = lemma_cut(core_decimal(), opt(core_exponent()), s);
        let x = s.subrange(0, i);
        lemma_decimal(x);
        lemma_dec_chars(x, 0);
        assert(x[0] == s[0]);
        assert(dig()(x[0]) || x[0] == 0x2E);
    }
    lemma_signed(u, t);
    let s = t.subrange(l, n);
    if u(s) {
        let i = lemma_cut(core_decimal(), opt(core_exponent()), s);
        let y = s.subrange(i, s.len() as int);
        let e = l + i;
        assert(s.subrange(0, i) =~= t.subrange(l, e));
        assert(y =~= t.subrange(e, n));
        lemma_decimal(s.subrange(0, i));
        lemma_exponent(y);
        if y.len() > 0 {
            assert(y[0] == t[e]);
            lemma_exponent_part(t, e);
        }
        lemma_dec_part(t, l, e);
    }
    if number_ok(t) {
        let e = dec_end(t, l);
        lemma_dec_chars(t, l);
        lemma_dec_part(t, l, e);
        let i = e - l;
        let y = s.subrange(i, s.len() as int);
        assert(s.subrange(0, i) =~= t.subrange(l, e));
        assert(y =~= t.subrange(e, n));
        lemma_decimal(s.subrange(0, i));
        lemma_exponent(y);
        if e < n {
            assert(y[0] == t[e]);
            lemma_exponent_part(t, e);
        }
        assert(core_decimal()(s.subrange(0, i)) && opt(core_exponent())(y));
    }
}

proof fn lemma_exponent_part(t: Seq<u32>, e: int)
    requires
        0 <= e < t.len(),
    ensures
        digits_from(t.subrange(e, t.len() as int), 1 + sign_at(t.subrange(e, t.len() as int), 1)) == digits_from(
            t,
            e + 1 + sign_at(t, e + 1),
        ),
        sign_at(t.subrange(e, t.len() as int), 1) == sign_at(t, e + 1),
{
    let y = t.subrange(e, t.len() as int);
    if e + 1 < t.len() {
        assert(y[1] == t[e + 1]);
    }
    let l = sign_at(t, e + 1);
    if e + 1 + l <= t.len() {
        lemma_from_part(t, e, 1 + l);
    }
}

// --- Words ----------------------------------------------------------------------------------------

/// The words of the table, and the names of the schema's tags.
proof fn lemma_words()
    ensures
        str("null") == seq![0x6Eu32, 0x75, 0x6C, 0x6C],
        str("Null") == seq![0x4Eu32, 0x75, 0x6C, 0x6C],
        str("NULL") == seq![0x4Eu32, 0x55, 0x4C, 0x4C],
        str("~") == seq![0x7Eu32],
        str("true") == seq![0x74u32, 0x72, 0x75, 0x65],
        str("True") == seq![0x54u32, 0x72, 0x75, 0x65],
        str("TRUE") == seq![0x54u32, 0x52, 0x55, 0x45],
        str("false") == seq![0x66u32, 0x61, 0x6C, 0x73, 0x65],
        str("False") == seq![0x46u32, 0x61, 0x6C, 0x73, 0x65],
        str("FALSE") == seq![0x46u32, 0x41, 0x4C, 0x53, 0x45],
        str(".inf") == seq![0x2Eu32, 0x69, 0x6E, 0x66],
        str(".Inf") == seq![0x2Eu32, 0x49, 0x6E, 0x66],
        str(".INF") == seq![0x2Eu32, 0x49, 0x4E, 0x46],
        str(".nan") == seq![0x2Eu32, 0x6E, 0x61, 0x6E],
        str(".NaN") == seq![0x2Eu32, 0x4E, 0x61, 0x4E],
        str(".NAN") == seq![0x2Eu32, 0x4E, 0x41, 0x4E],
{
    reveal_strlit("null");
    reveal_strlit("Null");
    reveal_strlit("NULL");
    reveal_strlit("~");
    reveal_strlit("true");
    reveal_strlit("True");
    reveal_strlit("TRUE");
    reveal_strlit("false");
    reveal_strlit("False");
    reveal_strlit("FALSE");
    reveal_strlit(".inf");
    reveal_strlit(".Inf");
    reveal_strlit(".INF");
    reveal_strlit(".nan");
    reveal_strlit(".NaN");
    reveal_strlit(".NAN");
    assert(str("null") =~= seq![0x6Eu32, 0x75, 0x6C, 0x6C]);
    assert(str("Null") =~= seq![0x4Eu32, 0x75, 0x6C, 0x6C]);
    assert(str("NULL") =~= seq![0x4Eu32, 0x55, 0x4C, 0x4C]);
    assert(str("~") =~= seq![0x7Eu32]);
    assert(str("true") =~= seq![0x74u32, 0x72, 0x75, 0x65]);
    assert(str("True") =~= seq![0x54u32, 0x72, 0x75, 0x65]);
    assert(str("TRUE") =~= seq![0x54u32, 0x52, 0x55, 0x45]);
    assert(str("false") =~= seq![0x66u32, 0x61, 0x6C, 0x73, 0x65]);
    assert(str("False") =~= seq![0x46u32, 0x61, 0x6C, 0x73, 0x65]);
    assert(str("FALSE") =~= seq![0x46u32, 0x41, 0x4C, 0x53, 0x45]);
    assert(str(".inf") =~= seq![0x2Eu32, 0x69, 0x6E, 0x66]);
    assert(str(".Inf") =~= seq![0x2Eu32, 0x49, 0x6E, 0x66]);
    assert(str(".INF") =~= seq![0x2Eu32, 0x49, 0x4E, 0x46]);
    assert(str(".nan") =~= seq![0x2Eu32, 0x6E, 0x61, 0x6E]);
    assert(str(".NaN") =~= seq![0x2Eu32, 0x4E, 0x61, 0x4E]);
    assert(str(".NAN") =~= seq![0x2Eu32, 0x4E, 0x41, 0x4E]);
}

/// Whether `t` is the four characters given from `i` on.
fn is4(t: &[u32], i: usize, a: u32, b: u32, c: u32, d: u32) -> (r: bool)
    requires
        i <= 1,
    ensures
        r == (t@.len() == i + 4 && t@.subrange(i as int, t@.len() as int) == seq![a, b, c, d]),
{
    let r = t.len() == i + 4 && t[i] == a && t[i + 1] == b && t[i + 2] == c && t[i + 3] == d;
    proof {
        if t@.len() == i + 4 {
            let s = t@.subrange(i as int, t@.len() as int);
            let w = seq![a, b, c, d];
            assert(s[0] == t@[i as int] && s[1] == t@[i + 1] && s[2] == t@[i + 2] && s[3] == t@[i + 3]);
            assert(w[0] == a && w[1] == b && w[2] == c && w[3] == d);
            if r {
                assert(s =~= w);
            }
        }
    }
    r
}

fn is5(t: &[u32], a: u32, b: u32, c: u32, d: u32, e: u32) -> (r: bool)
    ensures
        r == (t@ == seq![a, b, c, d, e]),
{
    let r = t.len() == 5 && t[0] == a && t[1] == b && t[2] == c && t[3] == d && t[4] == e;
    proof {
        let w = seq![a, b, c, d, e];
        assert(w[0] == a && w[1] == b && w[2] == c && w[3] == d && w[4] == e);
        if r {
            assert(t@ =~= w);
        }
    }
    r
}

fn is_null(t: &[u32]) -> (r: bool)
    ensures
        r == core_null()(t@),
{
    proof {
        lemma_words();
        assert(t@.subrange(0, t@.len() as int) =~= t@);
        assert(t@.len() == 1 && t@[0] == 0x7E ==> t@ =~= seq![0x7Eu32]);
        assert(t@.len() == 0 ==> t@ =~= Seq::empty());
    }
    t.is_empty() || (t.len() == 1 && t[0] == 0x7E) || is4(t, 0, 0x6E, 0x75, 0x6C, 0x6C) || is4(
        t,
        0,
        0x4E,
        0x75,
        0x6C,
        0x6C,
    ) || is4(t, 0, 0x4E, 0x55, 0x4C, 0x4C)
}

fn is_true(t: &[u32]) -> (r: bool)
    ensures
        r == core_true()(t@),
{
    proof {
        lemma_words();
        assert(t@.subrange(0, t@.len() as int) =~= t@);
    }
    is4(t, 0, 0x74, 0x72, 0x75, 0x65) || is4(t, 0, 0x54, 0x72, 0x75, 0x65) || is4(t, 0, 0x54, 0x52, 0x55, 0x45)
}

fn is_false(t: &[u32]) -> (r: bool)
    ensures
        r == core_false()(t@),
{
    proof {
        lemma_words();
    }
    is5(t, 0x66, 0x61, 0x6C, 0x73, 0x65) || is5(t, 0x46, 0x61, 0x6C, 0x73, 0x65) || is5(t, 0x46, 0x41, 0x4C, 0x53, 0x45)
}

pub fn is_nan(t: &[u32]) -> (r: bool)
    ensures
        r == core_nan()(t@),
{
    proof {
        lemma_words();
        assert(t@.subrange(0, t@.len() as int) =~= t@);
    }
    is4(t, 0, 0x2E, 0x6E, 0x61, 0x6E) || is4(t, 0, 0x2E, 0x4E, 0x61, 0x4E) || is4(t, 0, 0x2E, 0x4E, 0x41, 0x4E)
}

pub fn is_infinity(t: &[u32]) -> (r: bool)
    ensures
        r == core_infinity()(t@),
{
    let ghost w = alt(alt(lit(str(".inf")), lit(str(".Inf"))), lit(str(".INF")));
    proof {
        lemma_words();
        assert forall|s: Seq<u32>| #[trigger] w(s) implies sign_at(s, 0) == 0 by {
            assert(s[0] == 0x2E);
        }
        lemma_signed(w, t@);
    }
    let i: usize = if !t.is_empty() && (t[0] == 0x2D || t[0] == 0x2B) {
        1
    } else {
        0
    };
    proof {
        let s = t@.subrange(i as int, t@.len() as int);
        assert(i == sign_at(t@, 0));
        assert(w(s) ==> s.len() == 4);
    }
    is4(t, i, 0x2E, 0x69, 0x6E, 0x66) || is4(t, i, 0x2E, 0x49, 0x6E, 0x66) || is4(t, i, 0x2E, 0x49, 0x4E, 0x46)
}

// --- Numbers --------------------------------------------------------------------------------------

pub fn run_of(t: &[u32], i: usize) -> (r: (usize, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        r.0 == run(t@, i as int),
        i <= r.0 <= t@.len(),
        r.1@ == r.0 - i,
{
    let mut j = i;
    while j < t.len() && 0x30 <= t[j] && t[j] <= 0x39
        invariant
            i <= j <= t@.len(),
            run(t@, i as int) == run(t@, j as int),
        decreases t@.len() - j,
    {
        j += 1;
    }
    (j, Ghost((j - i) as nat))
}

pub fn sign_of(t: &[u32], i: usize) -> (r: usize)
    ensures
        r == sign_at(t@, i as int),
{
    if i < t.len() && (t[i] == 0x2D || t[i] == 0x2B) {
        1
    } else {
        0
    }
}

/// `is_int`.
pub fn int_text(t: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == is_int(t@),
        r.1@ <= t@.len(),
{
    proof {
        lemma_int_10(t@);
        lemma_int_8(t@);
        lemma_int_16(t@);
    }
    let n = t.len();
    if n >= 2 && t[0] == 0x30 && (t[1] == 0x6F || t[1] == 0x78) {
        proof {
            // It is not decimal.
            lemma_cend(dig(), t@, 0);
            if run(t@, 0) == n {
                assert(dig()(t@[1]));
            }
        }
        let wide = t[1] == 0x78;
        let mut i: usize = 2;
        while i < n && ((0x30 <= t[i] && t[i] <= 0x37) || (wide && ((0x38 <= t[i] && t[i] <= 0x39) || (0x41 <= t[i] && t[i]
            <= 0x46) || (0x61 <= t[i] && t[i] <= 0x66))))
            invariant
                2 <= i <= n,
                n == t@.len(),
                forall|k: int|
                    2 <= k < i ==> if wide {
                        hexa()(#[trigger] t@[k])
                    } else {
                        oct()(t@[k])
                    },
            decreases n - i,
        {
            i += 1;
        }
        proof {
            if i < n {
                assert(if wide {
                    !hexa()(t@[i as int])
                } else {
                    !oct()(t@[i as int])
                });
            }
        }
        return (i == n && n > 2, Ghost(i as nat));
    }
    let l = sign_of(t, 0);
    if l == n {
        return (false, Ghost(0));
    }
    let (j, Ghost(g)) = run_of(t, l);
    (j == n, Ghost(g))
}

/// Where the number `t` ends without its exponent, or `None` if `t` is not a number of row 7.
pub fn number_text(t: &[u32]) -> (r: (Option<usize>, Ghost<nat>))
    ensures
        match r.0 {
            Some(e) => number_ok(t@) && e == dec_end(t@, sign_at(t@, 0)) && e <= t@.len(),
            None => !number_ok(t@),
        },
        r.0 is Some == core_float_number()(t@),
        r.1@ <= t@.len(),
{
    proof {
        lemma_float_number(t@);
        lemma_dec_chars(t@, sign_at(t@, 0));
    }
    let n = t.len();
    let a = sign_of(t, 0);
    let (b, Ghost(g)) = run_of(t, a);
    let (e, ok, Ghost(g1)) = if b < n && t[b] == 0x2E {
        let (e, Ghost(g1)) = run_of(t, b + 1);
        (e, e > a + 1, Ghost(g1))
    } else {
        (b, b > a, Ghost(0nat))
    };
    if !ok {
        return (None, Ghost(g + g1));
    }
    if e == n {
        return (Some(e), Ghost(g + g1));
    }
    if t[e] != 0x65 && t[e] != 0x45 {
        return (None, Ghost(g + g1));
    }
    let f = e + 1 + sign_of(t, e + 1);
    if f >= n {
        return (None, Ghost(g + g1));
    }
    let (h, Ghost(g2)) = run_of(t, f);
    if h == n {
        (Some(e), Ghost(g + g1 + g2))
    } else {
        (None, Ghost(g + g1 + g2))
    }
}

// --- The table ------------------------------------------------------------------------------------

/// What a scalar is. Its text is beside it.
#[derive(Clone, Copy)]
pub enum Kind {
    Null,
    True,
    False,
    Int,
    Float,
    /// A string, or a text under a tag that the schema does not know.
    Text,
}

/// The value of the text `t` of this kind, with the tag `tag` if it is one that the schema does not define.
pub open spec fn kind_value(k: Kind, tag: Option<Seq<u32>>, t: Seq<u32>) -> Value {
    match k {
        Kind::Null => Value::Null,
        Kind::True => Value::Bool(true),
        Kind::False => Value::Bool(false),
        Kind::Int => Value::Int(t),
        Kind::Float => Value::Float(t),
        Kind::Text => Value::Str { tag, text: t },
    }
}

fn float_text(t: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == is_float(t@),
        r.1@ <= t@.len(),
{
    if is_infinity(t) || is_nan(t) {
        return (true, Ghost(0));
    }
    let (r, g) = number_text(t);
    (r.is_some(), g)
}

/// `plain_value`.
fn plain_kind(t: &[u32]) -> (r: (Kind, Ghost<nat>))
    ensures
        kind_value(r.0, None, t@) == plain_value(t@),
        r.1@ <= 2 * t@.len(),
{
    if is_null(t) {
        return (Kind::Null, Ghost(0));
    }
    if is_true(t) {
        return (Kind::True, Ghost(0));
    }
    if is_false(t) {
        return (Kind::False, Ghost(0));
    }
    let (b, Ghost(g)) = int_text(t);
    if b {
        return (Kind::Int, Ghost(g));
    }
    let (b, Ghost(g1)) = float_text(t);
    if b {
        (Kind::Float, Ghost(g + g1))
    } else {
        (Kind::Text, Ghost(g + g1))
    }
}

// --- Tags -----------------------------------------------------------------------------------------

/// Which of the schema's tags a tag is.
#[derive(Clone, Copy)]
enum Core {
    Map,
    Seq,
    Str,
    Null,
    Bool,
    Int,
    Float,
    Other,
}

spec fn core_is(x: Core, g: Seq<u32>) -> bool {
    &&& (x is Map) == (g == core_tag(str("map")))
    &&& (x is Seq) == (g == core_tag(str("seq")))
    &&& (x is Str) == (g == core_tag(str("str")))
    &&& (x is Null) == (g == core_tag(str("null")))
    &&& (x is Bool) == (g == core_tag(str("bool")))
    &&& (x is Int) == (g == core_tag(str("int")))
    &&& (x is Float) == (g == core_tag(str("float")))
}

/// Which character of the tag `p` and then `s` is at `i`, or 0.
fn at(p: &[u32], s: &[u32], i: usize) -> (r: u32)
    ensures
        r == if i < p@.len() + s@.len() {
            (p@ + s@)[i as int]
        } else {
            0
        },
{
    if i < p.len() {
        p[i]
    } else if i - p.len() < s.len() {
        s[i - p.len()]
    } else {
        0
    }
}

proof fn lemma_names()
    ensures
        str("tag:yaml.org,2002:") == core_prefix(),
        str("map") == seq![0x6Du32, 0x61, 0x70],
        str("seq") == seq![0x73u32, 0x65, 0x71],
        str("str") == seq![0x73u32, 0x74, 0x72],
        str("int") == seq![0x69u32, 0x6E, 0x74],
        str("null") == seq![0x6Eu32, 0x75, 0x6C, 0x6C],
        str("bool") == seq![0x62u32, 0x6F, 0x6F, 0x6C],
        str("float") == seq![0x66u32, 0x6C, 0x6F, 0x61, 0x74],
{
    reveal_strlit("tag:yaml.org,2002:");
    reveal_strlit("map");
    reveal_strlit("seq");
    reveal_strlit("str");
    reveal_strlit("int");
    reveal_strlit("null");
    reveal_strlit("bool");
    reveal_strlit("float");
    assert(str("tag:yaml.org,2002:") =~= core_prefix());
    assert(str("map") =~= seq![0x6Du32, 0x61, 0x70]);
    assert(str("seq") =~= seq![0x73u32, 0x65, 0x71]);
    assert(str("str") =~= seq![0x73u32, 0x74, 0x72]);
    assert(str("int") =~= seq![0x69u32, 0x6E, 0x74]);
    assert(str("null") =~= seq![0x6Eu32, 0x75, 0x6C, 0x6C]);
    assert(str("bool") =~= seq![0x62u32, 0x6F, 0x6F, 0x6C]);
    assert(str("float") =~= seq![0x66u32, 0x6C, 0x6F, 0x61, 0x74]);
}

/// `g` is `core_prefix` and then `w` if it is long enough and has these characters.
proof fn lemma_core_tag(g: Seq<u32>, w: Seq<u32>)
    ensures
        g == core_prefix() + w <==> g.len() == 18 + w.len() && (forall|i: int|
            0 <= i < 18 ==> #[trigger] g[i] == core_prefix()[i]) && (forall|i: int|
            0 <= i < w.len() ==> g[18 + i] == #[trigger] w[i]),
{
    let c = core_prefix() + w;
    if g == c {
        assert forall|i: int| 0 <= i < 18 implies #[trigger] g[i] == core_prefix()[i] by {
            assert(c[i] == core_prefix()[i]);
        }
        assert forall|i: int| 0 <= i < w.len() implies g[18 + i] == #[trigger] w[i] by {
            assert(c[18 + i] == w[i]);
        }
    }
    if g.len() == 18 + w.len() && (forall|i: int| 0 <= i < 18 ==> #[trigger] g[i] == core_prefix()[i]) && (forall|i: int|
        0 <= i < w.len() ==> g[18 + i] == #[trigger] w[i]) {
        assert forall|i: int| 0 <= i < g.len() implies g[i] == c[i] by {
            if i >= 18 {
                assert(g[18 + (i - 18)] == w[i - 18]);
            }
        }
        assert(g =~= c);
    }
}

fn has_core_prefix(p: &[u32], s: &[u32]) -> (r: bool)
    ensures
        r ==> p@.len() + s@.len() >= 18,
        r == (p@.len() + s@.len() >= 18 && forall|i: int| 0 <= i < 18 ==> #[trigger] (p@ + s@)[i] == core_prefix()[i]),
{
    let r = at(p, s, 0) == 0x74 && at(p, s, 1) == 0x61 && at(p, s, 2) == 0x67 && at(p, s, 3) == 0x3A && at(p, s, 4)
        == 0x79 && at(p, s, 5) == 0x61 && at(p, s, 6) == 0x6D && at(p, s, 7) == 0x6C && at(p, s, 8) == 0x2E && at(
        p,
        s,
        9,
    ) == 0x6F && at(p, s, 10) == 0x72 && at(p, s, 11) == 0x67 && at(p, s, 12) == 0x2C && at(p, s, 13) == 0x32 && at(
        p,
        s,
        14,
    ) == 0x30 && at(p, s, 15) == 0x30 && at(p, s, 16) == 0x32 && at(p, s, 17) == 0x3A;
    proof {
        let g = p@ + s@;
        let c = core_prefix();
        assert(c[0] == 0x74 && c[1] == 0x61 && c[2] == 0x67 && c[3] == 0x3A && c[4] == 0x79 && c[5] == 0x61 && c[6] == 0x6D
            && c[7] == 0x6C && c[8] == 0x2E && c[9] == 0x6F && c[10] == 0x72 && c[11] == 0x67 && c[12] == 0x2C && c[13]
            == 0x32 && c[14] == 0x30 && c[15] == 0x30 && c[16] == 0x32 && c[17] == 0x3A);
        if !r && g.len() >= 18 {
            assert(g[0] != c[0] || g[1] != c[1] || g[2] != c[2] || g[3] != c[3] || g[4] != c[4] || g[5] != c[5] || g[6]
                != c[6] || g[7] != c[7] || g[8] != c[8] || g[9] != c[9] || g[10] != c[10] || g[11] != c[11] || g[12]
                != c[12] || g[13] != c[13] || g[14] != c[14] || g[15] != c[15] || g[16] != c[16] || g[17] != c[17]);
        }
    }
    r
}

/// Which of the schema's tags `p` and then `s` is.
fn core_of(p: &[u32], s: &[u32]) -> (r: Core)
    ensures
        core_is(r, p@ + s@),
{
    let ghost g = p@ + s@;
    proof {
        lemma_names();
        lemma_core_tag(g, seq![0x6Du32, 0x61, 0x70]);
        lemma_core_tag(g, seq![0x73u32, 0x65, 0x71]);
        lemma_core_tag(g, seq![0x73u32, 0x74, 0x72]);
        lemma_core_tag(g, seq![0x69u32, 0x6E, 0x74]);
        lemma_core_tag(g, seq![0x6Eu32, 0x75, 0x6C, 0x6C]);
        lemma_core_tag(g, seq![0x62u32, 0x6F, 0x6F, 0x6C]);
        lemma_core_tag(g, seq![0x66u32, 0x6C, 0x6F, 0x61, 0x74]);
        lemma_spots3(g, 0x6D, 0x61, 0x70);
        lemma_spots3(g, 0x73, 0x65, 0x71);
        lemma_spots3(g, 0x73, 0x74, 0x72);
        lemma_spots3(g, 0x69, 0x6E, 0x74);
        lemma_spots4(g, 0x6E, 0x75, 0x6C, 0x6C);
        lemma_spots4(g, 0x62, 0x6F, 0x6F, 0x6C);
        lemma_spots5(g, 0x66, 0x6C, 0x6F, 0x61, 0x74);
    }
    if p.len() > 23 || s.len() > 23 || !has_core_prefix(p, s) {
        return Core::Other;
    }
    let n = p.len() + s.len();
    let a = at(p, s, 18);
    let b = at(p, s, 19);
    let c = at(p, s, 20);
    let d = at(p, s, 21);
    let e = at(p, s, 22);
    if n == 21 {
        if a == 0x6D && b == 0x61 && c == 0x70 {
            Core::Map
        } else if a == 0x73 && b == 0x65 && c == 0x71 {
            Core::Seq
        } else if a == 0x73 && b == 0x74 && c == 0x72 {
            Core::Str
        } else if a == 0x69 && b == 0x6E && c == 0x74 {
            Core::Int
        } else {
            Core::Other
        }
    } else if n == 22 {
        if a == 0x6E && b == 0x75 && c == 0x6C && d == 0x6C {
            Core::Null
        } else if a == 0x62 && b == 0x6F && c == 0x6F && d == 0x6C {
            Core::Bool
        } else {
            Core::Other
        }
    } else if n == 23 && a == 0x66 && b == 0x6C && c == 0x6F && d == 0x61 && e == 0x74 {
        Core::Float
    } else {
        Core::Other
    }
}

/// The characters from 18 on, one by one.
proof fn lemma_spots3(g: Seq<u32>, a: u32, b: u32, c: u32)
    ensures
        ({
            let w = seq![a, b, c];
            w.len() == 3 && ((forall|i: int| 0 <= i < w.len() ==> g[18 + i] == #[trigger] w[i]) <==> g[18] == a && g[19]
                == b && g[20] == c)
        }),
{
    let w = seq![a, b, c];
    assert(w[0] == a && w[1] == b && w[2] == c);
}

proof fn lemma_spots4(g: Seq<u32>, a: u32, b: u32, c: u32, d: u32)
    ensures
        ({
            let w = seq![a, b, c, d];
            w.len() == 4 && ((forall|i: int| 0 <= i < w.len() ==> g[18 + i] == #[trigger] w[i]) <==> g[18] == a && g[19]
                == b && g[20] == c && g[21] == d)
        }),
{
    let w = seq![a, b, c, d];
    assert(w[0] == a && w[1] == b && w[2] == c && w[3] == d);
}

proof fn lemma_spots5(g: Seq<u32>, a: u32, b: u32, c: u32, d: u32, e: u32)
    ensures
        ({
            let w = seq![a, b, c, d, e];
            w.len() == 5 && ((forall|i: int| 0 <= i < w.len() ==> g[18 + i] == #[trigger] w[i]) <==> g[18] == a && g[19]
                == b && g[20] == c && g[21] == d && g[22] == e)
        }),
{
    let w = seq![a, b, c, d, e];
    assert(w[0] == a && w[1] == b && w[2] == c && w[3] == d && w[4] == e);
}

/// The tag that a value keeps if it keeps the one its node has.
pub open spec fn kept(tag: Option<TagX>, keep: bool) -> Option<Seq<u32>> {
    match tag {
        Some(TagX::Full { prefix, suffix }) if keep => Some(prefix@ + suffix@),
        _ => None,
    }
}

pub open spec fn opt_tag_view(tag: Option<TagX>) -> Option<Tag> {
    match tag {
        Some(t) => Some(tag_view(t)),
        None => None,
    }
}

/// `scalar_value_of`: the kind of the scalar and whether it keeps its tag, or `None` if the tag does not allow it.
pub fn scalar_kind(tag: &Option<TagX>, t: &[u32], plain: bool) -> (r: (Option<(Kind, bool)>, Ghost<nat>))
    ensures
        scalar_value_of(opt_tag_view(*tag), t@, plain) == match r.0 {
            Some((k, keep)) => Some(kind_value(k, kept(*tag, keep), t@)),
            None => None,
        },
        r.0 is Some && (r.0->0).1 ==> *tag is Some && tag->0 is Full,
        r.1@ <= 2 * t@.len(),
{
    match tag {
        None => if plain {
            let (k, g) = plain_kind(t);
            (Some((k, false)), g)
        } else {
            (Some((Kind::Text, false)), Ghost(0))
        },
        Some(TagX::NonSpecific) => (Some((Kind::Text, false)), Ghost(0)),
        Some(TagX::Full { prefix, suffix }) => {
            let c = core_of(prefix.as_slice(), suffix.as_slice());
            proof {
                lemma_names();
                lemma_names_differ();
            }
            match c {
                Core::Str => (Some((Kind::Text, false)), Ghost(0)),
                Core::Null => if is_null(t) {
                    (Some((Kind::Null, false)), Ghost(0))
                } else {
                    (None, Ghost(0))
                },
                Core::Bool => if is_true(t) {
                    (Some((Kind::True, false)), Ghost(0))
                } else if is_false(t) {
                    (Some((Kind::False, false)), Ghost(0))
                } else {
                    (None, Ghost(0))
                },
                Core::Int => {
                    let (b, g) = int_text(t);
                    if b {
                        (Some((Kind::Int, false)), g)
                    } else {
                        (None, g)
                    }
                },
                Core::Float => {
                    let (b, g) = float_text(t);
                    if b {
                        (Some((Kind::Float, false)), g)
                    } else {
                        (None, g)
                    }
                },
                Core::Map | Core::Seq => (None, Ghost(0)),
                Core::Other => (Some((Kind::Text, true)), Ghost(0)),
            }
        },
    }
}

/// The names of the schema's tags are not the same.
proof fn lemma_names_differ()
    ensures
        core_tag(str("map")) != core_tag(str("seq")),
{
    lemma_names();
    let a = core_tag(str("map"));
    let b = core_tag(str("seq"));
    assert(a[18] == 0x6D && b[18] == 0x73);
}

/// The tag of a sequence or a mapping.
pub open spec fn own_tag(map: bool) -> Seq<u32> {
    if map {
        core_tag(str("map"))
    } else {
        core_tag(str("seq"))
    }
}

/// `collection_tag`: whether the collection keeps its tag, or `None` if it cannot have it.
pub fn collection_kind(tag: &Option<TagX>, map: bool) -> (r: Option<bool>)
    ensures
        collection_tag(opt_tag_view(*tag), own_tag(map)) == match r {
            Some(keep) => Some(kept(*tag, keep)),
            None => None,
        },
        r is Some && r->0 ==> *tag is Some && tag->0 is Full,
{
    match tag {
        None => Some(false),
        Some(TagX::NonSpecific) => Some(false),
        Some(TagX::Full { prefix, suffix }) => {
            let c = core_of(prefix.as_slice(), suffix.as_slice());
            proof {
                lemma_names_differ();
            }
            match c {
                Core::Map => if map {
                    Some(false)
                } else {
                    None
                },
                Core::Seq => if map {
                    None
                } else {
                    Some(false)
                },
                Core::Other => Some(true),
                _ => None,
            }
        },
    }
}

} // verus!
