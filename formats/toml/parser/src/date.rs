//! Reading a date, a time or both: whether a whole run of characters is one, and its parts.

#[cfg(verus_only)]
use crate::number::*;
use crate::result::{DateTimeX, DateX, OffsetX, ScalarX, TimeX};
#[cfg(verus_only)]
use crate::result::{date_view, offset_view, scalar_view, time_view};
#[cfg(verus_only)]
use crate::ws::*;
#[cfg(verus_only)]
use pruvo_core::grammar::*;
#[cfg(verus_only)]
use pruvo_core::interp::pos::*;
#[cfg(verus_only)]
use pruvo_toml_spec::scalar::*;
#[cfg(verus_only)]
use pruvo_toml_spec::syntax::*;
use vstd::prelude::*;

verus! {

// --- The shapes -----------------------------------------------------------------------------------

/// A decimal digit at `i`.
pub open spec fn d1(s: Seq<u32>, i: int) -> bool {
    0 <= i < s.len() && 0x30 <= s[i] <= 0x39
}

/// Two of them.
pub open spec fn d2(s: Seq<u32>, i: int) -> bool {
    d1(s, i) && d1(s, i + 1)
}

/// The character `c` at `i`.
pub open spec fn char_at(s: Seq<u32>, i: int, c: u32) -> bool {
    0 <= i < s.len() && s[i] == c
}

/// A `full-date` at `i`.
pub open spec fn date_at(s: Seq<u32>, i: int) -> bool {
    d2(s, i) && d2(s, i + 2) && char_at(s, i + 4, 0x2D) && d2(s, i + 5) && char_at(s, i + 7, 0x2D) && d2(s, i + 8)
}

/// Where the digits from `i` end.
pub open spec fn run_end(s: Seq<u32>, i: int) -> int
    decreases s.len() - i,
{
    if d1(s, i) {
        run_end(s, i + 1)
    } else {
        i
    }
}

/// Where the `partial-time` at `i` ends, if there is one, read as far as it goes.
pub open spec fn time_end(s: Seq<u32>, i: int) -> Option<int> {
    if !(d2(s, i) && char_at(s, i + 2, 0x3A) && d2(s, i + 3)) {
        None
    } else if !char_at(s, i + 5, 0x3A) {
        Some(i + 5)
    } else if !d2(s, i + 6) {
        None
    } else if !char_at(s, i + 8, 0x2E) {
        Some(i + 8)
    } else if d1(s, i + 9) {
        Some(run_end(s, i + 9))
    } else {
        None
    }
}

/// A `time-offset` from `i` to the end.
pub open spec fn offset_at(s: Seq<u32>, i: int) -> bool {
    if char_at(s, i, 0x5A) || char_at(s, i, 0x7A) {
        s.len() == i + 1
    } else {
        (char_at(s, i, 0x2B) || char_at(s, i, 0x2D)) && s.len() == i + 6 && d2(s, i + 1) && char_at(s, i + 3, 0x3A) && d2(s, i + 4)
    }
}

/// `T`, `t` or a space at `i`.
pub open spec fn delim_at(s: Seq<u32>, i: int) -> bool {
    char_at(s, i, 0x54) || char_at(s, i, 0x74) || char_at(s, i, 0x20)
}

/// `s` is a `date-time`.
pub open spec fn is_date_time(s: Seq<u32>) -> bool {
    let n = s.len() as int;
    if char_at(s, 2, 0x3A) {
        time_end(s, 0) == Some(n)
    } else {
        date_at(s, 0) && (n == 10 || (delim_at(s, 10) && match time_end(s, 11) {
            Some(j) => j == n || offset_at(s, j),
            None => false,
        }))
    }
}

// --- The shapes are the grammar's -----------------------------------------------------------------

proof fn lemma_d1(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_digit(), s, i, j) <==> (d1(s, i) && j == i + 1),
{
    lemma_class_at(|c: u32| 0x30 <= c <= 0x39, s, i, j);
}

proof fn lemma_d2(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_2digit(), s, i, j) <==> (d2(s, i) && j == i + 2),
{
    if at(p_2digit(), s, i, j) {
        let m = lemma_cut(p_digit(), p_digit(), s, i, j);
        lemma_d1(s, i, m);
        lemma_d1(s, m, j);
    }
    if d2(s, i) && j == i + 2 {
        lemma_d1(s, i, i + 1);
        lemma_d1(s, i + 1, j);
        lemma_glue(p_digit(), p_digit(), s, i, i + 1, j);
    }
}

/// Two digits, the character `c`, and `l`.
proof fn lemma_d2_then(l: Lang, c: u32, s: Seq<u32>, i: int, j: int)
    ensures
        at(cat(p_2digit(), cat(ch(c), l)), s, i, j) <==> (d2(s, i) && char_at(s, i + 2, c) && at(l, s, i + 3, j)),
{
    if at(cat(p_2digit(), cat(ch(c), l)), s, i, j) {
        let a = lemma_cut(p_2digit(), cat(ch(c), l), s, i, j);
        lemma_d2(s, i, a);
        let b = lemma_cut(ch(c), l, s, a, j);
        lemma_ch(c, s, a, b);
    }
    if d2(s, i) && char_at(s, i + 2, c) && at(l, s, i + 3, j) {
        lemma_d2(s, i, i + 2);
        lemma_ch(c, s, i + 2, i + 3);
        lemma_glue(ch(c), l, s, i + 2, i + 3, j);
        lemma_glue(p_2digit(), cat(ch(c), l), s, i, i + 2, j);
    }
}

proof fn lemma_date(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_full_date(), s, i, j) <==> (date_at(s, i) && j == i + 10),
{
    let y = cat(p_2digit(), p_2digit());
    let r = cat(p_2digit(), cat(ch(0x2D), p_2digit()));
    if at(p_full_date(), s, i, j) {
        let a = lemma_cut(y, cat(ch(0x2D), r), s, i, j);
        let b = lemma_cut(p_2digit(), p_2digit(), s, i, a);
        lemma_d2(s, i, b);
        lemma_d2(s, b, a);
        let c = lemma_cut(ch(0x2D), r, s, a, j);
        lemma_ch(0x2D, s, a, c);
        lemma_d2_then(p_2digit(), 0x2D, s, c, j);
        lemma_d2(s, c + 3, j);
    }
    if date_at(s, i) && j == i + 10 {
        lemma_d2(s, i, i + 2);
        lemma_d2(s, i + 2, i + 4);
        lemma_glue(p_2digit(), p_2digit(), s, i, i + 2, i + 4);
        lemma_d2(s, i + 8, j);
        lemma_d2_then(p_2digit(), 0x2D, s, i + 5, j);
        lemma_ch(0x2D, s, i + 4, i + 5);
        lemma_glue(ch(0x2D), r, s, i + 4, i + 5, j);
        lemma_glue(y, cat(ch(0x2D), r), s, i, i + 4, j);
    }
}

pub proof fn lemma_run_end(s: Seq<u32>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        i <= run_end(s, i) <= s.len(),
        forall|m: int| i <= m < run_end(s, i) ==> d1(s, m),
        !d1(s, run_end(s, i)),
        at(star(p_digit()), s, i, run_end(s, i)),
    decreases s.len() - i,
{
    if d1(s, i) {
        lemma_run_end(s, i + 1);
        lemma_d1(s, i, i + 1);
        lemma_star_cons(p_digit(), s, i, i + 1, run_end(s, i));
    } else {
        lemma_star_none(p_digit(), s, i);
    }
}

proof fn lemma_run_to(s: Seq<u32>, i: int, j: int)
    requires
        at(star(p_digit()), s, i, j),
        !d1(s, j),
    ensures
        run_end(s, i) == j,
    decreases j - i,
{
    if i < j {
        let m = lemma_star_first(p_digit(), s, i, j);
        lemma_d1(s, i, m);
        lemma_run_to(s, m, j);
    }
}

/// The end, or a character that an offset starts with.
pub open spec fn time_stop(s: Seq<u32>, j: int) -> bool {
    j == s.len() || char_at(s, j, 0x5A) || char_at(s, j, 0x7A) || char_at(s, j, 0x2B) || char_at(s, j, 0x2D)
}

/// `[ time-secfrac ]`.
proof fn lemma_secfrac(s: Seq<u32>, i: int, j: int)
    ensures
        at(opt(p_time_secfrac()), s, i, j) && time_stop(s, j) ==> if char_at(s, i, 0x2E) {
            d1(s, i + 1) && run_end(s, i + 1) == j
        } else {
            i == j
        },
        0 <= i <= s.len() && !char_at(s, i, 0x2E) && i == j ==> at(opt(p_time_secfrac()), s, i, j),
        char_at(s, i, 0x2E) && d1(s, i + 1) && run_end(s, i + 1) == j ==> at(opt(p_time_secfrac()), s, i, j),
{
    let d = p_digit();
    if at(p_time_secfrac(), s, i, j) && time_stop(s, j) {
        let a = lemma_cut(ch(0x2E), plus(d), s, i, j);
        lemma_ch(0x2E, s, i, a);
        let b = lemma_cut(d, star(d), s, a, j);
        lemma_d1(s, a, b);
        lemma_run_to(s, b, j);
    }
    if char_at(s, i, 0x2E) && d1(s, i + 1) && run_end(s, i + 1) == j {
        lemma_run_end(s, i + 2);
        lemma_ch(0x2E, s, i, i + 1);
        lemma_d1(s, i + 1, i + 2);
        lemma_glue(d, star(d), s, i + 1, i + 2, j);
        lemma_glue(ch(0x2E), plus(d), s, i, i + 1, j);
    }
}

/// `[ ":" time-second [ time-secfrac ] ]` at `i`.
spec fn p_seconds() -> Lang {
    opt(cat(ch(0x3A), cat(p_2digit(), opt(p_time_secfrac()))))
}

proof fn lemma_time(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_partial_time(), s, i, j) && time_stop(s, j) ==> time_end(s, i) == Some(j),
        time_end(s, i) == Some(j) ==> at(p_partial_time(), s, i, j) && i + 5 <= j <= s.len(),
{
    let sf = opt(p_time_secfrac());
    let r = cat(p_2digit(), sf);
    lemma_d2_then(cat(p_2digit(), p_seconds()), 0x3A, s, i, j);
    if at(p_partial_time(), s, i, j) && time_stop(s, j) {
        let a = lemma_cut(p_2digit(), p_seconds(), s, i + 3, j);
        lemma_d2(s, i + 3, a);
        if a < j {
            assert(at(cat(ch(0x3A), r), s, a, j));
            let b = lemma_cut(ch(0x3A), r, s, a, j);
            lemma_ch(0x3A, s, a, b);
            let c = lemma_cut(p_2digit(), sf, s, b, j);
            lemma_d2(s, b, c);
            lemma_secfrac(s, c, j);
        }
    }
    if time_end(s, i) == Some(j) {
        let a = i + 5;
        lemma_d2(s, i + 3, a);
        if char_at(s, a, 0x3A) {
            lemma_ch(0x3A, s, a, a + 1);
            lemma_d2(s, a + 1, a + 3);
            if char_at(s, a + 3, 0x2E) {
                lemma_run_end(s, a + 4);
            }
            lemma_secfrac(s, a + 3, j);
            lemma_glue(p_2digit(), sf, s, a + 1, a + 3, j);
            lemma_glue(ch(0x3A), r, s, a, a + 1, j);
        }
        assert(at(p_seconds(), s, a, j));
        lemma_glue(p_2digit(), p_seconds(), s, i + 3, a, j);
    }
}

proof fn lemma_offset(s: Seq<u32>, i: int)
    ensures
        at(p_time_offset(), s, i, s.len() as int) <==> offset_at(s, i),
{
    let n = s.len() as int;
    let g = alt(ch(0x2B), ch(0x2D));
    let r = cat(p_2digit(), cat(ch(0x3A), p_2digit()));
    lemma_ch(0x5A, s, i, n);
    lemma_ch(0x7A, s, i, n);
    if at(p_time_numoffset(), s, i, n) {
        let a = lemma_cut(g, r, s, i, n);
        lemma_ch(0x2B, s, i, a);
        lemma_ch(0x2D, s, i, a);
        assert(at(ch(0x2B), s, i, a) || at(ch(0x2D), s, i, a));
        lemma_d2_then(p_2digit(), 0x3A, s, a, n);
        lemma_d2(s, a + 3, n);
    }
    if offset_at(s, i) && !char_at(s, i, 0x5A) && !char_at(s, i, 0x7A) {
        lemma_ch(0x2B, s, i, i + 1);
        lemma_ch(0x2D, s, i, i + 1);
        assert(at(g, s, i, i + 1));
        lemma_d2(s, i + 4, n);
        lemma_d2_then(p_2digit(), 0x3A, s, i + 1, n);
        lemma_glue(g, r, s, i, i + 1, n);
    }
}

/// `full-date time-delim` and then `l`.
proof fn lemma_date_then(l: Lang, s: Seq<u32>)
    ensures
        cat(p_full_date(), cat(p_time_delim(), l))(s) <==> date_at(s, 0) && delim_at(s, 10) && at(l, s, 11, s.len() as int),
{
    let n = s.len() as int;
    assert(s.subrange(0, n) =~= s);
    if cat(p_full_date(), cat(p_time_delim(), l))(s) {
        let a = lemma_cut(p_full_date(), cat(p_time_delim(), l), s, 0, n);
        lemma_date(s, 0, a);
        let b = lemma_cut(p_time_delim(), l, s, a, n);
        lemma_ch(0x54, s, a, b);
        lemma_ch(0x74, s, a, b);
        lemma_ch(0x20, s, a, b);
        assert(at(ch(0x54), s, a, b) || at(ch(0x74), s, a, b) || at(ch(0x20), s, a, b));
    }
    if date_at(s, 0) && delim_at(s, 10) && at(l, s, 11, n) {
        lemma_date(s, 0, 10);
        lemma_ch(0x54, s, 10, 11);
        lemma_ch(0x74, s, 10, 11);
        lemma_ch(0x20, s, 10, 11);
        assert(at(p_time_delim(), s, 10, 11));
        lemma_glue(p_time_delim(), l, s, 10, 11, n);
        lemma_glue(p_full_date(), cat(p_time_delim(), l), s, 0, 10, n);
    }
}

pub proof fn lemma_date_time(s: Seq<u32>)
    ensures
        p_date_time()(s) <==> is_date_time(s),
{
    let n = s.len() as int;
    assert(s.subrange(0, n) =~= s);
    lemma_date(s, 0, n);
    lemma_time(s, 0, n);
    lemma_date_then(p_full_time(), s);
    lemma_date_then(p_partial_time(), s);
    lemma_time(s, 11, n);
    if at(p_full_time(), s, 11, n) {
        let j = lemma_cut(p_partial_time(), p_time_offset(), s, 11, n);
        lemma_offset(s, j);
        lemma_time(s, 11, j);
    }
    if is_date_time(s) && !char_at(s, 2, 0x3A) && n != 10 {
        let j = time_end(s, 11)->Some_0;
        if j != n {
            lemma_offset(s, j);
            lemma_time(s, 11, j);
            lemma_glue(p_partial_time(), p_time_offset(), s, 11, j, n);
        }
    }
}

// --- What it is not, and its characters -----------------------------------------------------------

/// A date or time is neither an integer nor a float.
pub proof fn lemma_date_or_number(s: Seq<u32>)
    ensures
        !(is_date_time(s) && (is_integer(s) || is_float(s))),
{
    if is_date_time(s) {
        reveal_with_fuel(more_end, 6);
        assert(is_digit(s[0], 10) && is_digit(s[1], 10));
        assert(sign_end(s, 0) == 0);
        assert(base(s) == 0);
    }
}

/// Every character is one that `number::bare` allows, but for a space between a date and a time.
pub proof fn lemma_date_bare(s: Seq<u32>)
    requires
        is_date_time(s),
    ensures
        s.len() >= 5,
        all_bare(s, 0, s.len() as int) || (s.len() > 11 && date_at(s, 0) && s[10] == 0x20 && d1(s, 11) && all_bare(s, 0, 10) && all_bare(
            s,
            11,
            s.len() as int,
        )),
{
    let n = s.len() as int;
    if char_at(s, 2, 0x3A) {
        lemma_time_bare(s, 0);
    } else {
        assert(all_bare(s, 0, 10));
        if n != 10 {
            let j = time_end(s, 11)->Some_0;
            lemma_time_bare(s, 11);
            assert(all_bare(s, j, n));
        }
    }
}

proof fn lemma_time_bare(s: Seq<u32>, i: int)
    requires
        time_end(s, i) is Some,
    ensures
        all_bare(s, i, time_end(s, i)->Some_0),
        i + 5 <= time_end(s, i)->Some_0 <= s.len(),
{
    if char_at(s, i + 5, 0x3A) && char_at(s, i + 8, 0x2E) {
        lemma_run_end(s, i + 9);
        assert forall|m: int| i <= m < time_end(s, i)->Some_0 implies bare(#[trigger] s[m]) by {
            if m >= i + 9 {
                assert(d1(s, m));
            }
        }
    }
}

// --- The readers ----------------------------------------------------------------------------------

/// Whether two digits are at `i`.
fn two(s: &[u32], i: usize) -> (r: bool)
    requires
        i <= s@.len(),
    ensures
        r == d2(s@, i as int),
{
    s.len() - i >= 2 && 0x30 <= s[i] && s[i] <= 0x39 && 0x30 <= s[i + 1] && s[i + 1] <= 0x39
}

/// Whether the character `c` is at `i`.
fn is_at(s: &[u32], i: usize, c: u32) -> (r: bool)
    ensures
        r == char_at(s@, i as int, c),
{
    i < s.len() && s[i] == c
}

/// The number that the two digits at `i` stand for.
fn pair(s: &[u32], i: usize) -> (r: u8)
    requires
        d2(s@, i as int),
    ensures
        r == field(s@, i as int, i + 2),
        r <= 99,
{
    proof {
        let t = s@.subrange(i as int, i + 2);
        assert(t.drop_last() =~= seq![s@[i as int]]);
        assert(seq![s@[i as int]].drop_last() =~= Seq::empty());
        reveal_with_fuel(digits, 3);
    }
    ((s[i] - 0x30) * 10 + (s[i + 1] - 0x30)) as u8
}

/// Whether a `full-date` is at `i`.
pub fn is_date(s: &[u32], i: usize) -> (r: bool)
    requires
        i <= s@.len(),
    ensures
        r == date_at(s@, i as int),
{
    s.len() - i >= 10 && two(s, i) && two(s, i + 2) && s[i + 4] == 0x2D && two(s, i + 5) && s[i + 7] == 0x2D && two(s, i + 8)
}

/// The date at the start.
fn read_date(s: &[u32]) -> (r: DateX)
    requires
        date_at(s@, 0),
    ensures
        date_view(r) == date(s@),
{
    let a = pair(s, 0);
    let b = pair(s, 2);
    proof {
        let t = s@.subrange(0, 4);
        let u = t.drop_last();
        assert(u.drop_last() =~= s@.subrange(0, 2));
        assert(t.last() == s@[3] && u.last() == s@[2]);
        assert(digits(t, 10) == digits(u, 10) * 10 + digit(s@[3]));
        assert(digits(u, 10) == digits(s@.subrange(0, 2), 10) * 10 + digit(s@[2]));
        let v = s@.subrange(2, 4);
        assert(v.drop_last() =~= seq![s@[2]]);
        assert(seq![s@[2]].drop_last() =~= Seq::empty());
        reveal_with_fuel(digits, 3);
    }
    DateX { year: a as u16 * 100 + b as u16, month: pair(s, 5), day: pair(s, 8) }
}

/// The `partial-time` at `i`, and the position after it.
fn read_time(s: &[u32], i: usize) -> (r: (Option<(TimeX, usize)>, Ghost<nat>))
    requires
        i <= s@.len(),
    ensures
        match r.0 {
            Some((x, j)) => time_end(s@, i as int) == Some(j as int) && i < j <= s@.len() && time_view(x) == time(
                s@.subrange(i as int, j as int),
            ) && r.1@ <= 2 * (j - i),
            None => time_end(s@, i as int) is None && r.1@ <= 2 * (s@.len() - i),
        },
{
    let ghost k = i as int;
    if !(s.len() - i >= 5 && two(s, i) && s[i + 2] == 0x3A && two(s, i + 3)) {
        return (None, Ghost(0));
    }
    let hour = pair(s, i);
    let minute = pair(s, i + 3);
    let mut fraction: Vec<u32> = Vec::new();
    if !is_at(s, i + 5, 0x3A) {
        proof {
            let t = s@.subrange(k, k + 5);
            lemma_fields(s@, k, k + 5);
            assert(fraction@ =~= Seq::empty());
        }
        return (Some((TimeX { hour, minute, second: 0, fraction }, i + 5)), Ghost(0));
    }
    if s.len() - i < 8 || !two(s, i + 6) {
        return (None, Ghost(0));
    }
    let second = pair(s, i + 6);
    if !is_at(s, i + 8, 0x2E) {
        proof {
            lemma_fields(s@, k, k + 8);
            assert(fraction@ =~= Seq::empty());
        }
        return (Some((TimeX { hour, minute, second, fraction }, i + 8)), Ghost(0));
    }
    let mut j = i + 9;
    while j < s.len() && 0x30 <= s[j] && s[j] <= 0x39
        invariant
            i + 9 <= j <= s@.len(),
            run_end(s@, j as int) == run_end(s@, i + 9),
            fraction@ =~= s@.subrange(i + 9, j as int),
        decreases s@.len() - j,
    {
        fraction.push(s[j]);
        j += 1;
    }
    if j == i + 9 {
        return (None, Ghost(0));
    }
    proof {
        lemma_run_end(s@, k + 9);
        lemma_fields(s@, k, j as int);
        assert(s@.subrange(k, j as int).subrange(9, j - k) =~= fraction@);
    }
    (Some((TimeX { hour, minute, second, fraction }, j)), Ghost((2 * (j - i - 9)) as nat))
}

/// The fields of a part of the text, by position in it.
proof fn lemma_fields(s: Seq<u32>, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
    ensures
        forall|a: int, b: int| 0 <= a <= b <= j - i ==> #[trigger] field(s.subrange(i, j), a, b) == field(s, i + a, i + b),
{
    assert forall|a: int, b: int| 0 <= a <= b <= j - i implies #[trigger] field(s.subrange(i, j), a, b) == field(s, i + a, i + b) by {
        assert(s.subrange(i, j).subrange(a, b) =~= s.subrange(i + a, i + b));
    }
}

/// The `time-offset` from `i` to the end.
fn read_offset(s: &[u32], i: usize) -> (r: Option<OffsetX>)
    requires
        i < s@.len(),
    ensures
        match r {
            Some(x) => offset_at(s@, i as int) && offset_view(x) == offset(s@.subrange(i as int, s@.len() as int)),
            None => !offset_at(s@, i as int),
        },
{
    let c = s[i];
    let n = s.len() - i;
    proof {
        lemma_fields(s@, i as int, s@.len() as int);
        assert(s@.subrange(i as int, s@.len() as int)[0] == c);
    }
    if c == 0x5A || c == 0x7A {
        if n == 1 {
            Some(OffsetX::Z)
        } else {
            None
        }
    } else if (c == 0x2B || c == 0x2D) && n == 6 && two(s, i + 1) && s[i + 3] == 0x3A && two(s, i + 4) {
        Some(OffsetX::Number { negative: c == 0x2D, hour: pair(s, i + 1), minute: pair(s, i + 4) })
    } else {
        None
    }
}

/// Where the time ends in what follows a date's delimiter: `scalar::date_time` looks for the offset's
/// first character.
proof fn lemma_find_offset(s: Seq<u32>, j: int)
    requires
        time_end(s, 11) == Some(j),
        j == s.len() || offset_at(s, j),
    ensures
        11 <= j <= s.len(),
        find(s.subrange(11, s.len() as int), 0, |c: u32| c == 0x5A || c == 0x7A || c == 0x2B || c == 0x2D) == j - 11,
{
    let t = s.subrange(11, s.len() as int);
    let p = |c: u32| c == 0x5A || c == 0x7A || c == 0x2B || c == 0x2D;
    lemma_time_bare(s, 11);
    assert forall|k: int| 0 <= k < j - 11 implies !p(#[trigger] t[k]) by {
        assert(t[k] == s[11 + k]);
        if char_at(s, 16, 0x3A) && char_at(s, 19, 0x2E) && k >= 9 {
            lemma_run_end(s, 20);
            assert(d1(s, 11 + k));
        }
    }
    if j < s.len() {
        assert(t[j - 11] == s[j]);
    }
    crate::string::lemma_find(t, 0, j - 11, p);
}

/// The date and time that `s` is, if it is one.
pub fn read_date_time(s: &[u32]) -> (r: (Option<ScalarX>, Ghost<nat>))
    ensures
        match r.0 {
            Some(x) => is_date_time(s@) && scalar_view(x) == Scalar::DateTime(date_time(s@)),
            None => !is_date_time(s@),
        },
        r.1@ <= 2 * s@.len(),
{
    let ghost t = s@;
    let ghost len = t.len() as int;
    let n = s.len();
    assert(t.subrange(0, len) =~= t);
    if is_at(s, 2, 0x3A) {
        let (r, Ghost(c)) = read_time(s, 0);
        return match r {
            Some((x, j)) => if j == n {
                (Some(ScalarX::DateTime(DateTimeX::Time(x))), Ghost(c))
            } else {
                (None, Ghost(c))
            },
            None => (None, Ghost(c)),
        };
    }
    if !is_date(s, 0) {
        return (None, Ghost(0));
    }
    let d = read_date(s);
    if n == 10 {
        return (Some(ScalarX::DateTime(DateTimeX::Date(d))), Ghost(0));
    }
    if !(s[10] == 0x54 || s[10] == 0x74 || s[10] == 0x20) {
        return (None, Ghost(0));
    }
    let (r, Ghost(c)) = read_time(s, 11);
    let (x, j) = match r {
        Some(p) => p,
        None => {
            return (None, Ghost(c));
        },
    };
    let ghost u = t.subrange(11, len);
    if j == n {
        proof {
            lemma_find_offset(t, j as int);
        }
        return (Some(ScalarX::DateTime(DateTimeX::Local(d, x))), Ghost(c));
    }
    match read_offset(s, j) {
        Some(o) => {
            proof {
                lemma_find_offset(t, j as int);
                assert(u.subrange(0, j - 11) =~= t.subrange(11, j as int));
                assert(u.subrange(j - 11, len - 11) =~= t.subrange(j as int, len));
            }
            (Some(ScalarX::DateTime(DateTimeX::Offset(d, x, o))), Ghost(c))
        },
        None => (None, Ghost(c)),
    }
}

} // verus!
