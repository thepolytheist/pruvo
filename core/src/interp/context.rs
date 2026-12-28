//! Proofs about the grammars of [`crate::context`]: where nothing around a match counts, they match
//! what the combinators of [`crate::grammar`] match, and worked examples of the ones that look around.

#[cfg(verus_only)]
use crate::context::*;
#[cfg(verus_only)]
use crate::grammar::*;
use vstd::prelude::*;

verus! {

/// From `i` up to `j` in `t`, `a` matches exactly when the characters there are in `l`.
pub open spec fn same_at<A>(a: Part<A>, l: Lang, t: Seq<u32>, i: int, j: int) -> bool {
    a_matches(a, t, i, j) == (0 <= i <= j <= t.len() && l(t.subrange(i, j)))
}

/// `a` matches a stretch of a text exactly when `l` matches its characters: what is around it does
/// not count, and it lies within the text.
pub open spec fn same_lang<A>(a: Part<A>, l: Lang) -> bool {
    forall|t: Seq<u32>, i: int, j: int| #[trigger] same_at(a, l, t, i, j)
}

/// `a` matches from `i` up to `j`, emitting something.
pub open spec fn a_matches<A>(a: Part<A>, t: Seq<u32>, i: int, j: int) -> bool {
    exists|o: Seq<A>| #[trigger] a(t, i, j, o)
}

proof fn lemma_same<A>(a: Part<A>, l: Lang, t: Seq<u32>, i: int, j: int)
    requires
        same_lang(a, l),
    ensures
        a_matches(a, t, i, j) == (0 <= i <= j <= t.len() && l(t.subrange(i, j))),
{
    assert(same_at(a, l, t, i, j));
}

pub proof fn lemma_lit<A>(s: Seq<u32>)
    ensures
        same_lang(g_lit::<A>(s), lit(s)),
{
    assert forall|t: Seq<u32>, i: int, j: int| #[trigger] same_at(g_lit::<A>(s), lit(s), t, i, j) by {
        if 0 <= i <= j <= t.len() && lit(s)(t.subrange(i, j)) {
            assert(t.subrange(i, j).len() == j - i);
            assert(g_lit::<A>(s)(t, i, j, Seq::empty()));
        }
    }
}

pub proof fn lemma_emit<A>(c: spec_fn(u32) -> bool, out: spec_fn(u32) -> Seq<A>)
    ensures
        same_lang(g_emit(c, out), class(c)),
{
    assert forall|t: Seq<u32>, i: int, j: int| #[trigger] same_at(g_emit(c, out), class(c), t, i, j) by {
        if 0 <= i <= j <= t.len() && class(c)(t.subrange(i, j)) {
            assert(t.subrange(i, j).len() == j - i);
            assert(t.subrange(i, j)[0] == t[i]);
            assert(g_emit(c, out)(t, i, j, out(t[i])));
        }
        if a_matches(g_emit(c, out), t, i, j) {
            assert(t.subrange(i, j)[0] == t[i]);
        }
    }
}

pub proof fn lemma_cat<A>(a: Part<A>, b: Part<A>, l: Lang, m: Lang)
    requires
        same_lang(a, l),
        same_lang(b, m),
    ensures
        same_lang(g_cat(a, b), cat(l, m)),
{
    assert forall|t: Seq<u32>, i: int, j: int| #[trigger] same_at(g_cat(a, b), cat(l, m), t, i, j) by {
        let s = t.subrange(i, j);
        if a_matches(g_cat(a, b), t, i, j) {
            let o = choose|o: Seq<A>| #[trigger] g_cat(a, b)(t, i, j, o);
            let (k, n) = choose|k: int, n: int|
                i <= k <= j && 0 <= n <= o.len() && #[trigger] a(t, i, k, o.take(n)) && b(
                    t,
                    k,
                    j,
                    o.skip(n),
                );
            assert(b(t, k, j, o.skip(n)));
            assert(a_matches(a, t, i, k) && a_matches(b, t, k, j));
            lemma_same(a, l, t, i, k);
            lemma_same(b, m, t, k, j);
            assert(s.subrange(0, k - i) =~= t.subrange(i, k));
            assert(s.subrange(k - i, s.len() as int) =~= t.subrange(k, j));
        }
        if 0 <= i <= j <= t.len() && cat(l, m)(s) {
            let n = choose|n: int|
                0 <= n <= s.len() && l(s.subrange(0, n)) && m(s.subrange(n, s.len() as int));
            let k = i + n;
            assert(s.subrange(0, n) =~= t.subrange(i, k));
            assert(s.subrange(n, s.len() as int) =~= t.subrange(k, j));
            lemma_same(a, l, t, i, k);
            lemma_same(b, m, t, k, j);
            let p = choose|o: Seq<A>| #[trigger] a(t, i, k, o);
            let q = choose|o: Seq<A>| #[trigger] b(t, k, j, o);
            let o = p + q;
            assert(o.take(p.len() as int) =~= p && o.skip(p.len() as int) =~= q);
            assert(a(t, i, k, o.take(p.len() as int)));
            assert(g_cat(a, b)(t, i, j, o));
        }
    }
}

pub proof fn lemma_alt<A>(a: Part<A>, b: Part<A>, l: Lang, m: Lang)
    requires
        same_lang(a, l),
        same_lang(b, m),
    ensures
        same_lang(g_alt(a, b), alt(l, m)),
{
    assert forall|t: Seq<u32>, i: int, j: int| #[trigger] same_at(g_alt(a, b), alt(l, m), t, i, j) by {
        lemma_same(a, l, t, i, j);
        lemma_same(b, m, t, i, j);
        if a_matches(g_alt(a, b), t, i, j) {
            let o = choose|o: Seq<A>| #[trigger] g_alt(a, b)(t, i, j, o);
            assert(a(t, i, j, o) || b(t, i, j, o));
        }
        if a_matches(a, t, i, j) {
            let o = choose|o: Seq<A>| #[trigger] a(t, i, j, o);
            assert(g_alt(a, b)(t, i, j, o));
        }
        if a_matches(b, t, i, j) {
            let o = choose|o: Seq<A>| #[trigger] b(t, i, j, o);
            assert(g_alt(a, b)(t, i, j, o));
        }
    }
}

pub proof fn lemma_minus<A>(a: Part<A>, b: Part<A>, l: Lang, m: Lang)
    requires
        same_lang(a, l),
        same_lang(b, m),
    ensures
        same_lang(g_minus(a, b), minus(l, m)),
{
    assert forall|t: Seq<u32>, i: int, j: int| #[trigger] same_at(g_minus(a, b), minus(l, m), t, i, j) by {
        lemma_same(a, l, t, i, j);
        lemma_same(b, m, t, i, j);
        if a_matches(g_minus(a, b), t, i, j) {
            let o = choose|o: Seq<A>| #[trigger] g_minus(a, b)(t, i, j, o);
            assert(a(t, i, j, o));
        }
        if a_matches(a, t, i, j) && !a_matches(b, t, i, j) {
            let o = choose|o: Seq<A>| #[trigger] a(t, i, j, o);
            assert(g_minus(a, b)(t, i, j, o));
        }
    }
}

pub proof fn lemma_opt<A>(a: Part<A>, l: Lang)
    requires
        same_lang(a, l),
    ensures
        same_lang(g_opt(a), opt(l)),
{
    assert forall|t: Seq<u32>, i: int, j: int| #[trigger] same_at(g_opt(a), opt(l), t, i, j) by {
        lemma_same(a, l, t, i, j);
        if a_matches(g_opt(a), t, i, j) {
            let o = choose|o: Seq<A>| #[trigger] g_opt(a)(t, i, j, o);
            assert(g_empty::<A>()(t, i, j, o) || a(t, i, j, o));
        }
        if a_matches(a, t, i, j) {
            let o = choose|o: Seq<A>| #[trigger] a(t, i, j, o);
            assert(g_opt(a)(t, i, j, o));
        }
        if 0 <= i <= t.len() && i == j {
            assert(g_empty::<A>()(t, i, j, Seq::empty()));
            assert(g_opt(a)(t, i, j, Seq::empty()));
        }
    }
}

/// `A*` over a stretch, by its length.
proof fn lemma_star_at<A>(a: Part<A>, l: Lang, t: Seq<u32>, i: int, j: int)
    requires
        same_lang(a, l),
    ensures
        a_matches(g_star(a), t, i, j) == (0 <= i <= j <= t.len() && star(l)(t.subrange(i, j))),
    decreases j - i,
{
    let s = t.subrange(i, j);
    if a_matches(g_star(a), t, i, j) {
        let o = choose|o: Seq<A>| #[trigger] g_star(a)(t, i, j, o);
        assert(in_g_star(a, t, i, j, o));
        if i < j {
            let (k, n) = choose|k: int, n: int|
                i < k <= j && 0 <= n <= o.len() && #[trigger] a(t, i, k, o.take(n)) && in_g_star(
                    a,
                    t,
                    k,
                    j,
                    o.skip(n),
                );
            assert(a(t, i, k, o.take(n)));
            assert(g_star(a)(t, k, j, o.skip(n)));
            lemma_same(a, l, t, i, k);
            lemma_star_at(a, l, t, k, j);
            assert(s.subrange(0, k - i) =~= t.subrange(i, k));
            assert(s.subrange(k - i, s.len() as int) =~= t.subrange(k, j));
        }
    }
    if 0 <= i <= j <= t.len() && star(l)(s) {
        if i == j {
            assert(g_star(a)(t, i, j, Seq::empty()));
        } else {
            let n = choose|n: int|
                1 <= n <= s.len() && #[trigger] l(s.subrange(0, n)) && in_star(
                    l,
                    s.subrange(n, s.len() as int),
                );
            let k = i + n;
            assert(s.subrange(0, n) =~= t.subrange(i, k));
            assert(s.subrange(n, s.len() as int) =~= t.subrange(k, j));
            lemma_same(a, l, t, i, k);
            lemma_star_at(a, l, t, k, j);
            let p = choose|o: Seq<A>| #[trigger] a(t, i, k, o);
            let q = choose|o: Seq<A>| #[trigger] g_star(a)(t, k, j, o);
            assert(in_g_star(a, t, k, j, q));
            let o = p + q;
            assert(o.take(p.len() as int) =~= p && o.skip(p.len() as int) =~= q);
            assert(a(t, i, k, o.take(p.len() as int)));
            assert(in_g_star(a, t, i, j, o));
            assert(g_star(a)(t, i, j, o));
        }
    }
}

pub proof fn lemma_star<A>(a: Part<A>, l: Lang)
    requires
        same_lang(a, l),
    ensures
        same_lang(g_star(a), star(l)),
{
    assert forall|t: Seq<u32>, i: int, j: int| #[trigger] same_at(g_star(a), star(l), t, i, j) by {
        lemma_star_at(a, l, t, i, j);
    }
}

pub proof fn lemma_plus<A>(a: Part<A>, l: Lang)
    requires
        same_lang(a, l),
    ensures
        same_lang(g_plus(a), plus(l)),
{
    lemma_star(a, l);
    lemma_cat(a, g_star(a), l, star(l));
}

/// Lookahead reads the text after the match: `a` before a `b`, and `a` not before one.
proof fn example_ahead()
    ensures
        ({
            let b = g_lit::<u32>(seq![98u32]);
            &&& g_cat(g_lit(seq![97u32]), g_ahead(b))(seq![97u32, 98], 0, 1, seq![])
            &&& !g_cat(g_lit(seq![97u32]), g_not_ahead(b))(seq![97u32, 98], 0, 1, seq![])
            &&& g_cat(g_lit(seq![97u32]), g_not_ahead(b))(seq![97u32, 99], 0, 1, seq![])
            &&& !g_cat(g_lit(seq![97u32]), g_ahead(b))(seq![97u32, 99], 0, 1, seq![])
        }),
{
    let a = g_lit::<u32>(seq![97u32]);
    let b = g_lit::<u32>(seq![98u32]);
    let e = Seq::<u32>::empty();
    let t = seq![97u32, 98];
    let u = seq![97u32, 99];
    assert(t.subrange(0, 1) =~= seq![97u32]);
    assert(t.subrange(1, 2) =~= seq![98u32]);
    assert(u.subrange(0, 1) =~= seq![97u32]);
    assert(b(t, 1, 2, e));
    assert(matches_from(b, t, 1));
    assert(e.take(0) =~= e && e.skip(0) =~= e);
    assert(a(t, 0, 1, e.take(0)) && g_ahead(b)(t, 1, 1, e));
    assert(!matches_from(b, u, 1)) by {
        if matches_from(b, u, 1) {
            let (k, p) = choose|k: int, p: Seq<u32>| 1 <= k <= u.len() && #[trigger] b(u, 1, k, p);
            assert(u.subrange(1, k)[0] == 99);
        }
    }
    assert(a(u, 0, 1, e.take(0)) && g_not_ahead(b)(u, 1, 1, e));
}

/// Under `g_until`, the end of the input is where the text stops, and lookahead sees no further.
proof fn example_until()
    ensures
        ({
            let stop = |t: Seq<u32>, i: int| 0 <= i < t.len() && t[i] == 46;
            let t = seq![97u32, 46, 98];
            &&& g_until(stop, g_cat(g_lit::<u32>(seq![97u32]), g_end()))(t, 0, 1, seq![])
            &&& !g_until(stop, g_lit::<u32>(seq![97u32, 46]))(t, 0, 2, seq![])
        }),
{
    let stop = |t: Seq<u32>, i: int| 0 <= i < t.len() && t[i] == 46;
    let t = seq![97u32, 46, 98];
    let a = g_lit::<u32>(seq![97u32]);
    let e = Seq::<u32>::empty();
    assert(!stop(t, 0) && stop(t, 1));
    assert(first_stop(stop, t, 0, 1));
    assert(t.take(1).subrange(0, 1) =~= seq![97u32]);
    assert(e.take(0) =~= e && e.skip(0) =~= e);
    assert(a(t.take(1), 0, 1, e.take(0)) && g_end::<u32>()(t.take(1), 1, 1, e));
    assert(g_cat(a, g_end())(t.take(1), 0, 1, e));
    assert forall|x: int| #[trigger] first_stop(stop, t, 0, x) implies x == 1 by {
        if x > 1 {
            assert(!stop(t, 1));
        }
    }
}

/// Lookbehind reads the text before the match.
proof fn example_behind()
    ensures
        g_behind(g_lit::<u32>(seq![97u32]))(seq![97u32, 98], 1, 1, seq![]),
        !g_behind(g_lit::<u32>(seq![97u32]))(seq![97u32, 98], 2, 2, seq![]),
{
    let a = g_lit::<u32>(seq![97u32]);
    let t = seq![97u32, 98];
    assert(t.subrange(0, 1) =~= seq![97u32]);
    assert(a(t, 0, 1, Seq::empty()));
    assert forall|k: int, p: Seq<u32>| 0 <= k <= 2 implies !#[trigger] a(t, k, 2, p) by {
        if a(t, k, 2, p) {
            assert(t.subrange(k, 2)[0] == 98);
        }
    }
}

/// The trace keeps the order of the text: `ab` emits `a`, then `b`.
proof fn example_trace()
    ensures
        ({
            let a = g_emit(|c: u32| c == 97, |c: u32| seq![c]);
            let b = g_emit(|c: u32| c == 98, |c: u32| seq![c]);
            &&& g_cat(a, b)(seq![97u32, 98], 0, 2, seq![97u32, 98])
            &&& !g_cat(a, b)(seq![97u32, 98], 0, 2, seq![98u32, 97])
        }),
{
    let a = g_emit(|c: u32| c == 97, |c: u32| seq![c]);
    let b = g_emit(|c: u32| c == 98, |c: u32| seq![c]);
    let t = seq![97u32, 98];
    let o = seq![97u32, 98];
    let r = seq![98u32, 97];
    assert(o.take(1) =~= seq![97u32] && o.skip(1) =~= seq![98u32]);
    assert(a(t, 0, 1, o.take(1)) && b(t, 1, 2, o.skip(1)));
    assert forall|k: int, n: int|
        0 <= k <= 2 && 0 <= n <= r.len() && #[trigger] a(t, 0, k, r.take(n)) implies false by {
        assert(r.take(n).len() == 1);
        assert(r.take(n)[0] == 98);
        assert(seq![t[0]][0] == 97);
    }
}

} // verus!
