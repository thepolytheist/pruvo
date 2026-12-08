//! Lemmas about the grammar combinators in [`crate::grammar`], used by every checker that
//! proves itself equal to a production written with them.

#[cfg(verus_only)]
use crate::grammar::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `[c]*` matches exactly the strings whose every character satisfies `c`.
pub proof fn lemma_star_class(c: spec_fn(u32) -> bool, s: Seq<u32>)
    ensures
        in_star(class(c), s) == (forall|i: int| 0 <= i < s.len() ==> c(#[trigger] s[i])),
    decreases s.len(),
{
    if s.len() > 0 {
        let rest = s.subrange(1, s.len() as int);
        lemma_star_class(c, rest);
        if forall|i: int| 0 <= i < s.len() ==> c(#[trigger] s[i]) {
            assert(class(c)(s.subrange(0, 1)));
            assert forall|i: int| 0 <= i < rest.len() implies c(#[trigger] rest[i]) by {
                assert(rest[i] == s[i + 1]);
            }
        }
        if in_star(class(c), s) {
            let i = choose|i: int|
                1 <= i <= s.len() && #[trigger] class(c)(s.subrange(0, i)) && in_star(
                    class(c),
                    s.subrange(i, s.len() as int),
                );
            assert(i == 1);
            assert forall|j: int| 0 <= j < s.len() implies c(#[trigger] s[j]) by {
                if j == 0 {
                    assert(s.subrange(0, 1)[0] == s[0]);
                } else {
                    assert(rest[j - 1] == s[j]);
                }
            }
        }
    }
}

/// `[c]+` matches exactly the non-empty strings whose every character satisfies `c`.
pub proof fn lemma_plus_class(c: spec_fn(u32) -> bool, s: Seq<u32>)
    ensures
        plus(class(c))(s) == (s.len() > 0 && forall|i: int| 0 <= i < s.len() ==> c(#[trigger] s[i])),
{
    if s.len() > 0 {
        let rest = s.subrange(1, s.len() as int);
        lemma_star_class(c, rest);
        if plus(class(c))(s) {
            let i = choose|i: int|
                0 <= i <= s.len() && class(c)(s.subrange(0, i)) && star(class(c))(
                    s.subrange(i, s.len() as int),
                );
            assert(i == 1);
            assert(s.subrange(0, 1)[0] == s[0]);
            assert forall|j: int| 0 <= j < s.len() implies c(#[trigger] s[j]) by {
                if j > 0 {
                    assert(rest[j - 1] == s[j]);
                }
            }
        }
        if forall|i: int| 0 <= i < s.len() ==> c(#[trigger] s[i]) {
            assert(class(c)(s.subrange(0, 1)));
            assert forall|i: int| 0 <= i < rest.len() implies c(#[trigger] rest[i]) by {
                assert(rest[i] == s[i + 1]);
            }
        }
    } else {
        assert forall|i: int| 0 <= i <= s.len() implies !class(c)(s.subrange(0, i)) by {}
    }
}

/// A literal at the start of a concatenation fixes the split.
pub proof fn lemma_cat_lit_left(t: Seq<u32>, b: Lang, s: Seq<u32>)
    ensures
        cat(lit(t), b)(s) == (t.len() <= s.len() && s.subrange(0, t.len() as int) == t && b(
            s.subrange(t.len() as int, s.len() as int),
        )),
{
    if t.len() <= s.len() && s.subrange(0, t.len() as int) == t && b(
        s.subrange(t.len() as int, s.len() as int),
    ) {
        assert(lit(t)(s.subrange(0, t.len() as int)));
    }
}

/// Concatenation is associative.
pub proof fn lemma_cat_assoc(a: Lang, b: Lang, c: Lang, s: Seq<u32>)
    ensures
        cat(cat(a, b), c)(s) == cat(a, cat(b, c))(s),
{
    if cat(cat(a, b), c)(s) {
        let i = choose|i: int|
            0 <= i <= s.len() && cat(a, b)(s.subrange(0, i)) && c(s.subrange(i, s.len() as int));
        let ab = s.subrange(0, i);
        let j = choose|j: int|
            0 <= j <= ab.len() && a(ab.subrange(0, j)) && b(ab.subrange(j, ab.len() as int));
        let rest = s.subrange(j, s.len() as int);
        assert(ab.subrange(0, j) =~= s.subrange(0, j));
        assert(rest.subrange(0, i - j) =~= ab.subrange(j, ab.len() as int));
        assert(rest.subrange(i - j, rest.len() as int) =~= s.subrange(i, s.len() as int));
        assert(cat(b, c)(rest));
    }
    if cat(a, cat(b, c))(s) {
        let j = choose|j: int|
            0 <= j <= s.len() && a(s.subrange(0, j)) && cat(b, c)(s.subrange(j, s.len() as int));
        let rest = s.subrange(j, s.len() as int);
        let k = choose|k: int|
            0 <= k <= rest.len() && b(rest.subrange(0, k)) && c(
                rest.subrange(k, rest.len() as int),
            );
        let ab = s.subrange(0, j + k);
        assert(ab.subrange(0, j) =~= s.subrange(0, j));
        assert(ab.subrange(j, ab.len() as int) =~= rest.subrange(0, k));
        assert(rest.subrange(k, rest.len() as int) =~= s.subrange(j + k, s.len() as int));
        assert(cat(a, b)(ab));
    }
}

/// A one-character class at the start of a concatenation fixes the split.
pub proof fn lemma_cat_class_left(c: spec_fn(u32) -> bool, b: Lang, s: Seq<u32>)
    ensures
        cat(class(c), b)(s) == (s.len() >= 1 && c(s[0]) && b(s.subrange(1, s.len() as int))),
{
    if cat(class(c), b)(s) {
        let i = choose|i: int|
            0 <= i <= s.len() && class(c)(s.subrange(0, i)) && b(s.subrange(i, s.len() as int));
        assert(i == 1);
        assert(s.subrange(0, 1)[0] == s[0]);
    }
    if s.len() >= 1 && c(s[0]) && b(s.subrange(1, s.len() as int)) {
        assert(class(c)(s.subrange(0, 1)));
    }
}

/// A literal at the end of a concatenation fixes the split.
pub proof fn lemma_cat_lit_right(a: Lang, t: Seq<u32>, s: Seq<u32>)
    ensures
        cat(a, lit(t))(s) == (t.len() <= s.len() && s.subrange(s.len() - t.len(), s.len() as int)
            == t && a(s.subrange(0, s.len() - t.len()))),
{
    if cat(a, lit(t))(s) {
        let i = choose|i: int|
            0 <= i <= s.len() && a(s.subrange(0, i)) && lit(t)(s.subrange(i, s.len() as int));
        assert(s.subrange(i, s.len() as int).len() == t.len());
    }
    if t.len() <= s.len() && s.subrange(s.len() - t.len(), s.len() as int) == t && a(
        s.subrange(0, s.len() - t.len()),
    ) {
        assert(lit(t)(s.subrange(s.len() - t.len(), s.len() as int)));
    }
}

/// `s` contains `t` as a contiguous substring.
pub open spec fn contains(s: Seq<u32>, t: Seq<u32>) -> bool {
    exists|k: int| 0 <= k && k + t.len() <= s.len() && #[trigger] s.subrange(k, k + t.len()) == t
}

/// `[c]* t [c]*` (when every character of `t` satisfies `c`) matches exactly the strings of
/// `c` characters that contain `t`. This is the shape of every "does not contain `]]>`" or
/// "does not contain `?>`" exclusion in the grammar.
pub proof fn lemma_contains(c: spec_fn(u32) -> bool, t: Seq<u32>, s: Seq<u32>)
    requires
        forall|i: int| 0 <= i < t.len() ==> c(#[trigger] t[i]),
    ensures
        cat(star(class(c)), cat(lit(t), star(class(c))))(s) == ((forall|i: int|
            0 <= i < s.len() ==> c(#[trigger] s[i])) && contains(s, t)),
{
    let all_c = forall|i: int| 0 <= i < s.len() ==> c(#[trigger] s[i]);
    if cat(star(class(c)), cat(lit(t), star(class(c))))(s) {
        let k = choose|k: int|
            0 <= k <= s.len() && star(class(c))(s.subrange(0, k)) && cat(lit(t), star(class(c)))(
                s.subrange(k, s.len() as int),
            );
        let pre = s.subrange(0, k);
        let post = s.subrange(k, s.len() as int);
        lemma_star_class(c, pre);
        lemma_cat_lit_left(t, star(class(c)), post);
        let tail = post.subrange(t.len() as int, post.len() as int);
        lemma_star_class(c, tail);
        assert(s.subrange(k, k + t.len()) =~= post.subrange(0, t.len() as int));
        assert forall|i: int| 0 <= i < s.len() implies c(#[trigger] s[i]) by {
            if i < k {
                assert(pre[i] == s[i]);
            } else if i < k + t.len() {
                assert(post.subrange(0, t.len() as int)[i - k] == s[i]);
                assert(t[i - k] == s[i]);
            } else {
                assert(tail[i - k - t.len()] == s[i]);
            }
        }
    }
    if all_c && contains(s, t) {
        let k = choose|k: int|
            0 <= k && k + t.len() <= s.len() && #[trigger] s.subrange(k, k + t.len()) == t;
        let pre = s.subrange(0, k);
        let post = s.subrange(k, s.len() as int);
        let tail = post.subrange(t.len() as int, post.len() as int);
        lemma_star_class(c, pre);
        lemma_star_class(c, tail);
        assert forall|i: int| 0 <= i < pre.len() implies c(#[trigger] pre[i]) by {
            assert(pre[i] == s[i]);
        }
        assert forall|i: int| 0 <= i < tail.len() implies c(#[trigger] tail[i]) by {
            assert(tail[i] == s[i + k + t.len()]);
        }
        assert(post.subrange(0, t.len() as int) =~= s.subrange(k, k + t.len()));
        lemma_cat_lit_left(t, star(class(c)), post);
    }
}


/// `'open' inner 'close'` matches exactly the strings that start with `open`, end with
/// `close` (without overlapping it) and have a middle in `inner`. Covers comments, CDATA
/// sections and quoted literals.
pub proof fn lemma_delimited(o: Seq<u32>, inner: Lang, c: Seq<u32>, s: Seq<u32>)
    ensures
        cat(lit(o), cat(inner, lit(c)))(s) == (o.len() + c.len() <= s.len() && s.subrange(
            0,
            o.len() as int,
        ) == o && s.subrange(s.len() - c.len(), s.len() as int) == c && inner(
            s.subrange(o.len() as int, s.len() - c.len()),
        )),
{
    lemma_cat_lit_left(o, cat(inner, lit(c)), s);
    if o.len() <= s.len() {
        let m = s.subrange(o.len() as int, s.len() as int);
        lemma_cat_lit_right(inner, c, m);
        if c.len() <= m.len() {
            assert(m.subrange(m.len() - c.len(), m.len() as int) =~= s.subrange(
                s.len() - c.len(),
                s.len() as int,
            ));
            assert(m.subrange(0, m.len() - c.len()) =~= s.subrange(
                o.len() as int,
                s.len() - c.len(),
            ));
        }
    }
}

/// `[c] - 'x'` is the character class `c` without `x`.
pub proof fn lemma_minus_class_lit(c: spec_fn(u32) -> bool, x: u32)
    ensures
        minus(class(c), lit(seq![x])) == class(|y: u32| c(y) && y != x),
{
    let a = minus(class(c), lit(seq![x]));
    let b = class(|y: u32| c(y) && y != x);
    assert forall|s: Seq<u32>| #[trigger] a(s) == b(s) by {
        if s.len() == 1 && s[0] == x {
            assert(s =~= seq![x]);
        }
    }
    assert(a =~= b);
}

/// `'a' | 'b'` for single characters is the class `{a, b}`.
pub proof fn lemma_alt_lits_class(a: u32, b: u32)
    ensures
        alt(lit(seq![a]), lit(seq![b])) == class(|c: u32| c == a || c == b),
{
    let l = alt(lit(seq![a]), lit(seq![b]));
    let r = class(|c: u32| c == a || c == b);
    assert forall|s: Seq<u32>| #[trigger] l(s) == r(s) by {
        if s.len() == 1 {
            if s[0] == a {
                assert(s =~= seq![a]);
            }
            if s[0] == b {
                assert(s =~= seq![b]);
            }
        }
    }
    assert(l =~= r);
}

/// `[c]* - ([c]* t [c]*)` matches exactly the strings of `c` characters that do not contain
/// `t`, when every character of `t` satisfies `c`.
pub proof fn lemma_star_without(c: spec_fn(u32) -> bool, t: Seq<u32>, s: Seq<u32>)
    requires
        forall|i: int| 0 <= i < t.len() ==> c(#[trigger] t[i]),
    ensures
        minus(star(class(c)), cat(star(class(c)), cat(lit(t), star(class(c)))))(s) == ((forall|
            i: int,
        |
            0 <= i < s.len() ==> c(#[trigger] s[i])) && !contains(s, t)),
{
    lemma_star_class(c, s);
    lemma_contains(c, t, s);
}

/// Executable: `t` is a prefix of `s`.
pub fn has_prefix(s: &[u32], t: &[u32]) -> (r: bool)
    ensures
        r == (t@.len() <= s@.len() && s@.subrange(0, t@.len() as int) == t@),
{
    if t.len() > s.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < t.len()
        invariant
            0 <= i <= t@.len() <= s@.len(),
            forall|j: int| 0 <= j < i ==> s@[j] == t@[j],
        decreases t@.len() - i,
    {
        if s[i] != t[i] {
            assert(s@.subrange(0, t@.len() as int)[i as int] == s@[i as int]);
            return false;
        }
        i += 1;
    }
    assert(s@.subrange(0, t@.len() as int) =~= t@);
    true
}

/// Executable: `t` is a suffix of `s`.
pub fn has_suffix(s: &[u32], t: &[u32]) -> (r: bool)
    ensures
        r == (t@.len() <= s@.len() && s@.subrange(s@.len() - t@.len(), s@.len() as int) == t@),
{
    if t.len() > s.len() {
        return false;
    }
    let tail = slice_subrange(s, s.len() - t.len(), s.len());
    let r = has_prefix(tail, t);
    assert(tail@.subrange(0, t@.len() as int) =~= tail@);
    r
}

/// Executable: `s` contains `t`.
pub fn contains_exec(s: &[u32], t: &[u32]) -> (r: bool)
    ensures
        r == contains(s@, t@),
{
    if t.len() > s.len() {
        return false;
    }
    let last = s.len() - t.len();
    let mut k: usize = 0;
    loop
        invariant
            t@.len() <= s@.len(),
            last == s@.len() - t@.len(),
            0 <= k <= last,
            forall|j: int| 0 <= j < k ==> #[trigger] s@.subrange(j, j + t@.len()) != t@,
        decreases last - k,
    {
        let rest = slice_subrange(s, k, s.len());
        let found = has_prefix(rest, t);
        assert(rest@.subrange(0, t@.len() as int) =~= s@.subrange(k as int, k + t@.len()));
        if found {
            return true;
        }
        if k == last {
            return false;
        }
        k += 1;
    }
}


/// `q [c]* q` for a one-character quote `q`: starts and ends with `q`, and every character
/// in between satisfies `c`.
pub proof fn lemma_quoted(q: u32, c: spec_fn(u32) -> bool, s: Seq<u32>)
    ensures
        cat(lit(seq![q]), cat(star(class(c)), lit(seq![q])))(s) == (s.len() >= 2 && s[0] == q
            && s[s.len() - 1] == q && forall|i: int| 1 <= i < s.len() - 1 ==> c(#[trigger] s[i])),
{
    lemma_delimited(seq![q], star(class(c)), seq![q], s);
    if s.len() >= 2 {
        let mid = s.subrange(1, s.len() - 1);
        lemma_star_class(c, mid);
        assert(s.subrange(0, 1) == seq![q] <==> s[0] == q) by {
            if s[0] == q {
                assert(s.subrange(0, 1) =~= seq![q]);
            }
            assert(s.subrange(0, 1)[0] == s[0]);
        }
        assert(s.subrange(s.len() - 1, s.len() as int) == seq![q] <==> s[s.len() - 1] == q) by {
            if s[s.len() - 1] == q {
                assert(s.subrange(s.len() - 1, s.len() as int) =~= seq![q]);
            }
            assert(s.subrange(s.len() - 1, s.len() as int)[0] == s[s.len() - 1]);
        }
        assert((forall|i: int| 0 <= i < mid.len() ==> c(#[trigger] mid[i])) == (forall|i: int|
            1 <= i < s.len() - 1 ==> c(#[trigger] s[i]))) by {
            assert forall|i: int| 1 <= i < s.len() - 1 implies mid[i - 1] == s[i] by {}
            assert forall|i: int| 0 <= i < mid.len() implies mid[i] == s[i + 1] by {}
        }
    }
}

// --- Languages that never contain a character --------------------------------------------

/// No character of `s` is `c`.
pub open spec fn free_of(s: Seq<u32>, c: u32) -> bool {
    forall|i: int| 0 <= i < s.len() ==> s[i] != c
}

/// No string in `l` contains the character `c`.
pub open spec fn avoids(l: Lang, c: u32) -> bool {
    forall|s: Seq<u32>| #[trigger] l(s) ==> free_of(s, c)
}

/// A literal avoids every character it does not contain.
pub proof fn lemma_avoids_lit(t: Seq<u32>, c: u32)
    requires
        free_of(t, c),
    ensures
        avoids(lit(t), c),
{
}

/// A class avoids every character outside it.
pub proof fn lemma_avoids_class(p: spec_fn(u32) -> bool, c: u32)
    requires
        !p(c),
    ensures
        avoids(class(p), c),
{
}

/// `A B` avoids what both `A` and `B` avoid.
pub proof fn lemma_avoids_cat(a: Lang, b: Lang, c: u32)
    requires
        avoids(a, c),
        avoids(b, c),
    ensures
        avoids(cat(a, b), c),
{
    assert forall|s: Seq<u32>| #[trigger] cat(a, b)(s) implies free_of(s, c) by {
        let i = choose|i: int| 0 <= i <= s.len() && a(s.subrange(0, i)) && b(s.subrange(i, s.len() as int));
        assert(free_of(s.subrange(0, i), c));
        assert(free_of(s.subrange(i, s.len() as int), c));
        assert forall|j: int| 0 <= j < s.len() implies s[j] != c by {
            if j < i {
                assert(s.subrange(0, i)[j] == s[j]);
            } else {
                assert(s.subrange(i, s.len() as int)[j - i] == s[j]);
            }
        }
    }
}

/// `A | B` avoids what both `A` and `B` avoid.
pub proof fn lemma_avoids_alt(a: Lang, b: Lang, c: u32)
    requires
        avoids(a, c),
        avoids(b, c),
    ensures
        avoids(alt(a, b), c),
{
}

/// `A?` avoids what `A` avoids.
pub proof fn lemma_avoids_opt(a: Lang, c: u32)
    requires
        avoids(a, c),
    ensures
        avoids(opt(a), c),
{
}

/// Every string in `A*` avoids what `A` avoids.
proof fn lemma_in_star_free(a: Lang, c: u32, s: Seq<u32>)
    requires
        avoids(a, c),
        in_star(a, s),
    ensures
        free_of(s, c),
    decreases s.len(),
{
    if s.len() > 0 {
        let i = choose|i: int|
            1 <= i <= s.len() && #[trigger] a(s.subrange(0, i)) && in_star(a, s.subrange(i, s.len() as int));
        let rest = s.subrange(i, s.len() as int);
        lemma_in_star_free(a, c, rest);
        assert(free_of(s.subrange(0, i), c));
        assert forall|j: int| 0 <= j < s.len() implies s[j] != c by {
            if j < i {
                assert(s.subrange(0, i)[j] == s[j]);
            } else {
                assert(rest[j - i] == s[j]);
            }
        }
    }
}

/// `A*` avoids what `A` avoids.
pub proof fn lemma_avoids_star(a: Lang, c: u32)
    requires
        avoids(a, c),
    ensures
        avoids(star(a), c),
{
    assert forall|s: Seq<u32>| #[trigger] star(a)(s) implies free_of(s, c) by {
        lemma_in_star_free(a, c, s);
    }
}

/// `A+` avoids what `A` avoids.
pub proof fn lemma_avoids_plus(a: Lang, c: u32)
    requires
        avoids(a, c),
    ensures
        avoids(plus(a), c),
{
    lemma_avoids_star(a, c);
    lemma_avoids_cat(a, star(a), c);
}

} // verus!
