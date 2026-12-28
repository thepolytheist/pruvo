//! Separation, where it may be read in two steps ([81] and then [81] again), and what a plain scalar's next line
//! has to do with it.

#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::fold::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::lines::all;
#[cfg(verus_only)]
use crate::node::lemma_separated;
#[cfg(verus_only)]
use crate::plain::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::spaces;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

/// The next character from `i` on that is no blank and no comment, if [81] can reach it or it is at `i`.
pub open spec fn next_solid(n: int, t: Seq<u32>, i: int) -> Option<int> {
    if solid(t, i) {
        Some(i)
    } else {
        match separated(n, t, i) {
            Some(q) => if solid(t, q) {
                Some(q)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `s-separate-lines(n)?`.
pub proof fn run_opt_separate(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        refuses(t, k),
    ensures
        run(g_opt(p_s_separate_lines(n)), t, i, k) == match next_solid(n, t, i) {
            Some(q) => k(q, e()),
            None => none(),
        },
        next_solid(n, t, i) is Some ==> i <= next_solid(n, t, i)->0 < t.len(),
{
    run_opt(p_s_separate_lines(n), t, i, k);
    run_separate_lines(n, t, i, k);
    lemma_separated(n, t, i);
    if solid(t, i) {
        lemma_cend(whites(), t, i);
        assert(wend(t, i) == i);
    }
}

/// `k` starts from the next solid character, but may allow more there.
pub open spec fn from_solid(n: int, t: Seq<u32>, k: K) -> bool {
    forall|j: int, o: Seq<Item>| 0 <= j <= t.len() ==> match next_solid(n, t, j) {
        Some(q) => or(#[trigger] k(j, o), k(q, o)) == k(q, o),
        None => k(j, o) == none(),
    }
}

/// Of the ends of a part, the one that allows the most.
pub proof fn run_best(a: P, t: Seq<u32>, i: int, k: K, m: int)
    requires
        0 <= i <= m <= t.len(),
        a(t, i, m, e()),
        forall|j: int, o: Seq<Item>|
            0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) ==> or(k(j, o), k(m, e())) == k(m, e()),
    ensures
        run(a, t, i, k) == k(m, e()),
{
    reveal(run);
    assert forall|out: Seq<Item>| #[trigger] run(a, t, i, k)(out) == k(m, e())(out) by {
        if run(a, t, i, k)(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) && k(j, o)(out);
            assert(or(k(j, o), k(m, e()))(out));
        }
    }
    assert(run(a, t, i, k) =~= k(m, e()));
}

/// In the white space from `i` on, or right after it, the same solid character is next as from `i`.
proof fn lemma_in_whites(n: int, t: Seq<u32>, i: int, j: int)
    requires
        0 <= i <= j <= wend(t, i),
        i <= t.len(),
        next_solid(n, t, j) is Some,
        j > i || starts_line(t, i) || i == t.len(),
    ensures
        solid(t, wend(t, i)) ==> next_solid(n, t, j) == Some(wend(t, i)) && rest_of_line(t, i) is None
            && separated(n, t, i) == Some(wend(t, i)),
        !solid(t, wend(t, i)) ==> next_solid(n, t, j) == separated(n, t, i) && rest_of_line(t, i)
            is Some,
{
    lemma_cend(whites(), t, i);
    lemma_wend_mid(t, i, j);
    lemma_line_solid(t, i);
    lemma_line_solid(t, j);
    let w = wend(t, i);
    if i < j {
        assert(is_s_white(t[j - 1]));
        assert(!starts_line(t, j));
        assert(is_s_white(t[i]));
        if starts_line(t, i) {
            lemma_before_break(t, i);
        }
    }
    if j < w {
        assert(is_s_white(t[j]));
    }
}

proof fn lemma_wend_mid(t: Seq<u32>, i: int, j: int)
    requires
        0 <= i <= j <= wend(t, i),
        i <= t.len(),
    ensures
        wend(t, j) == wend(t, i),
    decreases j - i,
{
    lemma_cend(whites(), t, i);
    if i < j {
        lemma_wend_mid(t, i + 1, j);
    }
}

/// `all` where `p` does not hold: a part followed by this matches nothing if it only ends where `p` holds.
spec fn unless(p: spec_fn(int, Seq<Item>) -> bool) -> K {
    |j: int, o: Seq<Item>| when(!p(j, o), all())
}

proof fn lemma_ends(a: P, t: Seq<u32>, i: int, p: spec_fn(int, Seq<Item>) -> bool)
    requires
        run(a, t, i, unless(p)) == none(),
    ensures
        forall|j: int, o: Seq<Item>|
            0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) ==> p(j, o),
{
    assert forall|j: int, o: Seq<Item>| 0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) implies p(j, o) by {
        if !p(j, o) {
            assert(unless(p)(j, o)(e()));
            run_has(a, t, i, unless(p), j, o, e());
            assert(!none()(e()));
        }
    }
}

pub open spec fn line_or_end(t: Seq<u32>, p: int) -> bool {
    0 <= p <= t.len() && (starts_line(t, p) || p == t.len())
}

/// Where `s-l-comments` can end.
pub proof fn lemma_comments_ends(t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        forall|p: int, o: Seq<Item>|
            0 <= i <= p <= t.len() && #[trigger] p_s_l_comments()(t, i, p, o) ==> o == e() && line_or_end(
                t,
                p,
            ) && after_comments(t, i) == Some(skip_lines(t, p)),
{
    let q = |p: int, o: Seq<Item>|
        o == e() && line_or_end(t, p) && after_comments(t, i) == Some(skip_lines(t, p));
    let k = unless(q);
    assert(absorbs(t, k)) by {
        assert forall|p: int|
            0 <= p <= t.len() && (starts_line(t, p) || p == t.len()) && #[trigger] rest_of_line(t, p)
                is Some implies or(k(p, e()), k(rest_of_line(t, p)->0, e())) == k(
            rest_of_line(t, p)->0,
            e(),
        ) by {
            lemma_before_break(t, p);
        }
    }
    run_s_l_comments(t, i, k);
    if after_comments(t, i) is Some {
        let p = after_comments(t, i)->0;
        lemma_before_break(t, i);
        if starts_line(t, i) {
            lemma_skip_lines(t, i);
        } else {
            lemma_skip_lines(t, rest_of_line(t, i)->0);
        }
        assert(skip_lines(t, p) == p);
    }
    lemma_ends(p_s_l_comments(), t, i, q);
}

/// Where the indentation and the white space of a line can end.
proof fn lemma_prefix_ends(n: int, t: Seq<u32>, p: int)
    requires
        line_or_end(t, p),
    ensures
        forall|j: int, o: Seq<Item>|
            0 <= p <= j <= t.len() && #[trigger] p_s_flow_line_prefix(n)(t, p, j, o) ==> o == e() && j
                <= wend(t, p) && 0 <= n <= spaces(t, p),
{
    let q = |j: int, o: Seq<Item>| o == e() && p <= j <= wend(t, p) && 0 <= n <= spaces(t, p);
    let k = unless(q);
    lemma_cend(whites(), t, p);
    lemma_spaces(t, p);
    lemma_wend_from(t, p, p + spaces(t, p));
    lemma_cend(whites(), t, p + spaces(t, p));
    let x = p_s_separate_in_line();
    let l = then(g_opt(x), t, k);
    run_cat(p_s_indent(n), g_opt(x), t, p, k);
    run_s_indent(n, t, p, l);
    if 0 <= n <= spaces(t, p) {
        let m = p + n;
        assert(l(m, e()) == run(g_opt(x), t, m, pre(e(), k)));
        run_opt(x, t, m, k);
        lemma_wend_from(t, p, m);
        run_separate_in_line(t, m, k);
    }
    lemma_ends(p_s_flow_line_prefix(n), t, p, q);
}

/// Where `s-separate-lines(n)` can end, the same solid character is next, if any is.
pub proof fn lemma_separate_ends(n: int, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        0 <= i <= j <= t.len(),
        n >= 0,
        p_s_separate_lines(n)(t, i, j, o),
    ensures
        o == e(),
        next_solid(n, t, j) is Some ==> next_solid(n, t, j) == separated(n, t, i),
{
    let c = p_s_l_comments();
    let pf = p_s_flow_line_prefix(n);
    lemma_cend(whites(), t, i);
    if g_cat(c, pf)(t, i, j, o) {
        let (p, m) = choose|p: int, m: int|
            i <= p <= j && 0 <= m <= o.len() && #[trigger] c(t, i, p, o.take(m)) && pf(t, p, j, o.skip(m));
        lemma_comments_ends(t, i);
        lemma_prefix_ends(n, t, p);
        assert(o =~= o.take(m) + o.skip(m));
        assert(o =~= e());
        if next_solid(n, t, j) is Some {
            lemma_in_whites(n, t, p, j);
            lemma_skip_lines(t, p);
            lemma_before_break(t, i);
            lemma_line_solid(t, p);
        }
    } else {
        let x = p_s_separate_in_line();
        let q = |j: int, o: Seq<Item>| o == e() && i <= j <= wend(t, i) && (j > i || starts_line(t, i));
        assert(x(t, i, j, o));
        let c = whites();
        assert(x == g_alt(g_plus(skip(c)), start_of_line()));
        run_alt(g_plus(skip(c)), start_of_line(), t, i, unless(q));
        run_plus_skip(c, t, i, unless(q));
        run_here(|t: Seq<u32>, i: int| starts_line(t, i), t, i, unless(q));
        lemma_ends(x, t, i, q);
        if next_solid(n, t, j) is Some {
            lemma_in_whites(n, t, i, j);
        }
    }
}

/// `s-separate-lines(n)`, before something that separation can start too.
pub proof fn run_separate_again(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        from_solid(n, t, k),
    ensures
        run(p_s_separate_lines(n), t, i, k) == match separated(n, t, i) {
            Some(q) => if solid(t, q) {
                k(q, e())
            } else {
                none()
            },
            None => none(),
        },
{
    let a = p_s_separate_lines(n);
    lemma_separated(n, t, i);
    assert forall|j: int, o: Seq<Item>| 0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) implies (
    next_solid(n, t, j) is None && k(j, o) == none()) || (o == e() && next_solid(n, t, j) == separated(
        n,
        t,
        i,
    ) && or(k(j, o), k(separated(n, t, i)->0, o)) == k(separated(n, t, i)->0, o)) by {
        lemma_separate_ends(n, t, i, j, o);
        assert(k(j, o) == k(j, o));
    }
    if separated(n, t, i) is Some && solid(t, separated(n, t, i)->0) {
        let q = separated(n, t, i)->0;
        // It is an end itself.
        let only = |j: int, o: Seq<Item>| when(j == q && o == e(), all());
        assert(refuses(t, only));
        run_separate_lines(n, t, i, only);
        assert(only(q, e())(e()));
        reveal(run);
        assert(run(a, t, i, only)(e()));
        assert(a(t, i, q, e()));
        run_best(a, t, i, k, q);
    } else {
        run_none(a, t, i, k);
    }
}

// --- Plain scalars --------------------------------------------------------------------------------

proof fn lemma_empties_skip(n: int, t: Seq<u32>, p: int)
    requires
        line_or_end(t, p),
        n >= 0,
    ensures
        skip_lines(t, after_empties(true, n, t, p)) == skip_lines(t, p),
    decreases t.len() - p,
{
    if empty_line(true, n, t, p) is Some {
        let q = empty_line(true, n, t, p)->0;
        lemma_empty_line(true, n, t, p);
        lemma_spaces(t, p);
        lemma_cend(whites(), t, p);
        lemma_wend_from(t, p, p + spaces(t, p));
        lemma_cend(whites(), t, p + spaces(t, p));
        assert(rest_of_line(t, p) == Some(q));
        lemma_empties_skip(n, t, q);
    }
}

/// The next line of a plain scalar starts where separation ends.
pub proof fn lemma_plain_next_separated(inner: bool, n: int, t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
        n >= 0,
        plain_next(inner, n, t, i) is Some,
    ensures
        ({
            let q = (plain_next(inner, n, t, i)->0).0;
            plain_at(inner, t, q) && (q > i ==> t[q] != 0x23 && next_solid(n, t, i) == Some(q)) && i <= q
        }),
{
    let w = wend(t, i);
    lemma_cend(whites(), t, i);
    if plain_at(inner, t, w) {
        if w > i {
            assert(is_s_white(t[w - 1]));
            assert(is_s_white(t[i]));
        }
    } else {
        let q = w + brk(t, w);
        let p = after_empties(true, n, t, q);
        let j = wend(t, p);
        lemma_brk_starts(t, w);
        lemma_after_empties(true, n, t, q);
        lemma_empties_skip(n, t, q);
        lemma_cend(whites(), t, p);
        if j > p {
            assert(is_s_white(t[j - 1]));
        }
        assert(t[j] != 0x23);
        assert(rest_of_line(t, i) == Some(q));
        assert(skip_lines(t, p) == p);
        if w > i {
            assert(is_s_white(t[i]));
        }
    }
}

} // verus!
