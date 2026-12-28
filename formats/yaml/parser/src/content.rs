//! The text of literal and folded block scalars: [173] to [182].

#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::fold::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::lines::*;
#[cfg(verus_only)]
use crate::plain::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::Chomp;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

/// Where a part ends, and the characters it stands for.
pub type Read = Option<(int, Seq<u32>)>;

pub open spec fn stop(r: Read) -> int {
    match r {
        Some((j, x)) => j,
        None => 0,
    }
}

pub open spec fn said(r: Read) -> Seq<u32> {
    match r {
        Some((j, x)) => x,
        None => Seq::empty(),
    }
}

/// Before something that does not start inside a line, `a` reads exactly `r` at `i`; if that is nothing, `a`
/// does not match there.
pub open spec fn reads(a: P, t: Seq<u32>, i: int, r: Read) -> bool {
    match r {
        Some((j, x)) => forall|k: K| at_break(t, k) ==> #[trigger] run(a, t, i, k) == k(j, chars(x)),
        None => forall|k: K| #[trigger] run(a, t, i, k) == none(),
    }
}

/// `i` is not inside a line.
pub open spec fn outside(t: Seq<u32>, i: int) -> bool {
    0 <= i <= t.len() && !(i < t.len() && is_nb_char(t[i]))
}

/// `a` does not start inside a line.
pub open spec fn dead(a: P, t: Seq<u32>) -> bool {
    forall|v: int, k: K| 0 <= v < t.len() && is_nb_char(t[v]) ==> #[trigger] run(a, t, v, k) == none()
}

pub proof fn lemma_reads_matches(a: P, t: Seq<u32>, i: int, r: Read)
    requires
        0 <= i <= t.len(),
        reads(a, t, i, r),
        r is Some ==> outside(t, stop(r)),
    ensures
        matches_from(a, t, i) == r is Some,
{
    if r is Some {
        let k = any_at_break(t);
        assert(at_break(t, k));
        assert(run(a, t, i, k) == all());
        lemma_matches_line(a, t, i);
    } else {
        lemma_matches(a, t, i);
        assert(run(a, t, i, any()) == none());
        assert(all()(e()) && !none()(e()));
    }
}

/// `( a b ) c` is `a ( b c )`.
pub proof fn run_assoc(a: P, b: P, c: P, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(g_cat(g_cat(a, b), c), t, i, k) == run(g_cat(a, g_cat(b, c)), t, i, k),
{
    let l = then(c, t, k);
    run_cat(g_cat(a, b), c, t, i, k);
    run_cat(a, b, t, i, l);
    run_cat(a, g_cat(b, c), t, i, k);
    let x = then(b, t, l);
    let y = then(g_cat(b, c), t, k);
    assert forall|j: int, o: Seq<Item>| 0 <= j <= t.len() implies #[trigger] x(j, o) == y(j, o) by {
        lemma_then_pre(c, t, o, k);
        run_cat(b, c, t, j, pre(o, k));
    }
    assert forall|j: int, o: Seq<Item>| i <= j <= t.len() && #[trigger] a(t, i, j, o) implies x(j, o) == y(
        j,
        o,
    ) by {}
    run_same(a, a, t, i, x, y);
}

/// `a* [ lookahead ≠ a ]`: everything that `a` can read, again and again.
pub open spec fn greedy(a: P) -> P {
    g_cat(g_star(a), g_not_ahead(a))
}

/// What is read by reading `nx` again and again, and where that ends.
pub open spec fn more(nx: spec_fn(int) -> Read, t: Seq<u32>, i: int) -> (int, Seq<u32>)
    decreases t.len() - i,
{
    match nx(i) {
        Some((j, x)) => if i < j <= t.len() {
            (more(nx, t, j).0, x + more(nx, t, j).1)
        } else {
            (i, Seq::empty())
        },
        None => (i, Seq::empty()),
    }
}

/// `nx` says what `a` reads.
pub open spec fn steps(a: P, nx: spec_fn(int) -> Read, t: Seq<u32>) -> bool {
    &&& dead(a, t)
    &&& forall|i: int| outside(t, i) ==> #[trigger] reads(a, t, i, nx(i))
    &&& forall|i: int|
        outside(t, i) && #[trigger] nx(i) is Some ==> i < stop(nx(i)) && outside(t, stop(nx(i)))
}

pub proof fn lemma_more(a: P, nx: spec_fn(int) -> Read, t: Seq<u32>, i: int)
    requires
        outside(t, i),
        steps(a, nx, t),
    ensures
        i <= more(nx, t, i).0,
        outside(t, more(nx, t, i).0),
    decreases t.len() - i,
{
    if nx(i) is Some {
        lemma_more(a, nx, t, stop(nx(i)));
    }
}

pub proof fn lemma_greedy_dead(a: P, t: Seq<u32>, k: K)
    requires
        dead(a, t),
        at_break(t, k),
    ensures
        at_break(t, then(g_not_ahead(a), t, k)),
        forall|v: int, o: Seq<Item>|
            0 <= v < t.len() && is_nb_char(t[v]) ==> #[trigger] run(
                g_star(a),
                t,
                v,
                pre(o, then(g_not_ahead(a), t, k)),
            ) == none(),
        at_break(t, then(greedy(a), t, k)),
{
    let w = then(g_not_ahead(a), t, k);
    assert forall|v: int, o: Seq<Item>| 0 <= v < t.len() && is_nb_char(t[v]) implies #[trigger] w(v, o)
        == none() by {
        run_not_ahead(a, t, v, pre(o, k));
    }
    assert forall|v: int, o: Seq<Item>| 0 <= v < t.len() && is_nb_char(t[v]) implies #[trigger] run(
        g_star(a),
        t,
        v,
        pre(o, w),
    ) == none() by {
        run_star(a, t, v, pre(o, w));
        assert(w(v, o + e()) == none());
    }
    let z = then(greedy(a), t, k);
    assert forall|v: int, o: Seq<Item>| 0 <= v < t.len() && is_nb_char(t[v]) implies #[trigger] z(v, o)
        == none() by {
        run_cat(g_star(a), g_not_ahead(a), t, v, pre(o, k));
        lemma_then_pre(g_not_ahead(a), t, o, k);
        assert(run(g_star(a), t, v, pre(o, w)) == none());
    }
}

/// `greedy` reads everything that `a` can.
pub proof fn run_greedy(a: P, nx: spec_fn(int) -> Read, t: Seq<u32>, i: int, k: K)
    requires
        outside(t, i),
        steps(a, nx, t),
        at_break(t, k),
    ensures
        run(greedy(a), t, i, k) == k(more(nx, t, i).0, chars(more(nx, t, i).1)),
    decreases t.len() - i,
{
    let na = g_not_ahead(a);
    let w = then(na, t, k);
    let g = again(a, t, i, w);
    let r = nx(i);
    assert(reads(a, t, i, r));
    run_cat(g_star(a), na, t, i, k);
    run_star(a, t, i, w);
    assert(w(i, e()) == run(na, t, i, pre(e(), k)));
    run_not_ahead(a, t, i, k);
    lemma_reads_matches(a, t, i, r);
    lemma_greedy_dead(a, t, k);
    match r {
        Some((j, x)) => {
            let o = chars(x);
            assert(at_break(t, g)) by {
                assert forall|v: int, o: Seq<Item>| 0 <= v < t.len() && is_nb_char(t[v]) implies #[trigger] g(
                    v,
                    o,
                ) == none() by {
                    assert(run(g_star(a), t, v, pre(o, w)) == none());
                }
            }
            assert(run(a, t, i, g) == g(j, o));
            assert(g(j, o) == run(g_star(a), t, j, pre(o, w)));
            run_greedy(a, nx, t, j, pre(o, k));
            run_cat(g_star(a), na, t, j, pre(o, k));
            lemma_then_pre(na, t, o, k);
            let m = more(nx, t, j);
            assert(o + chars(m.1) =~= chars(x + m.1));
        },
        None => {
            assert(chars(Seq::empty()) =~= e());
        },
    }
}

// --- What ends a scalar ---------------------------------------------------------------------------

/// The value of a block scalar and where it ends, given its lines of text, `r`.
pub open spec fn with_end(r: Read, n: int, c: Chomp, t: Seq<u32>, i: int) -> Read {
    match r {
        Some((j, x)) => match scalar_end(n, c, t, j) {
            Some((f, y)) => Some((f, x + y)),
            None => None,
        },
        None => Some((trail_end(n, t, after_empties(false, n, t, i)), kept(n, c, t, i))),
    }
}

/// `k`, after what `r` read.
pub open spec fn after(r: Read, k: K) -> Goal {
    match r {
        Some((j, x)) => k(j, chars(x)),
        None => none(),
    }
}

proof fn lemma_end_dead(n: int, c: Chomp, t: Seq<u32>, k: K)
    ensures
        at_break(t, then(p_b_chomped_last(c), t, k)),
{
    let l = then(p_b_chomped_last(c), t, k);
    assert forall|v: int, o: Seq<Item>| 0 <= v < t.len() && is_nb_char(t[v]) implies #[trigger] l(v, o)
        == none() by {
        run_chomped_last(c, t, v, pre(o, k));
    }
}

/// `( lines b-chomped-last(t) | [ lookahead ≠ lines ] ) l-chomped-empty(n,t)`.
pub proof fn run_content(a: P, r: Read, n: int, c: Chomp, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        starts_line(t, i) || i == t.len(),
        n >= 0,
        reads(a, t, i, r),
        r is Some ==> outside(t, stop(r)),
        absorbs_all(t, k),
    ensures
        run(
            g_cat(g_alt(g_cat(a, p_b_chomped_last(c)), g_not_ahead(a)), p_l_chomped_empty(n, c)),
            t,
            i,
            k,
        ) == after(with_end(r, n, c, t, i), k),
{
    let b = p_b_chomped_last(c);
    let z = p_l_chomped_empty(n, c);
    let m = then(z, t, k);
    run_cat(g_alt(g_cat(a, b), g_not_ahead(a)), z, t, i, k);
    run_alt(g_cat(a, b), g_not_ahead(a), t, i, m);
    run_cat(a, b, t, i, m);
    run_not_ahead(a, t, i, m);
    lemma_reads_matches(a, t, i, r);
    lemma_end_dead(n, c, t, m);
    match r {
        Some((j, x)) => {
            let o = chars(x);
            assert(then(b, t, m)(j, o) == run(b, t, j, pre(o, m)));
            lemma_then_pre(z, t, o, k);
            lemma_absorbs_pre(t, k, o);
            run_scalar_end(n, c, t, j, pre(o, k));
            if scalar_end(n, c, t, j) is Some {
                let y = said(scalar_end(n, c, t, j));
                assert(o + chars(y) =~= chars(x + y));
            }
        },
        None => {
            assert(m(i, e()) == run(z, t, i, pre(e(), k)));
            run_chomped_empty(n, c, t, i, k);
            assert(chars(Seq::empty()) =~= e());
        },
    }
}

// --- Literal --------------------------------------------------------------------------------------

/// The lines of text after the one that ends at `i`: the next one.
pub open spec fn next_text(n: int, t: Seq<u32>) -> spec_fn(int) -> Read {
    |i: int|
        if brk(t, i) > 0 {
            match text_line(n, t, i + brk(t, i)) {
                Some((c, s, j)) => Some((j, lfs(1 + c) + t.subrange(s, j))),
                None => None,
            }
        } else {
            None
        }
}

/// The lines of text of a literal scalar.
pub open spec fn literal_lines(n: int, t: Seq<u32>, i: int) -> Read {
    match text_line(n, t, i) {
        Some((c, s, j)) => {
            let m = more(next_text(n, t), t, j);
            Some((m.0, lfs(c) + t.subrange(s, j) + m.1))
        },
        None => None,
    }
}

pub proof fn lemma_next_text(n: int, t: Seq<u32>)
    requires
        n >= 0,
    ensures
        steps(p_b_nb_literal_next(n), next_text(n, t), t),
{
    let a = p_b_nb_literal_next(n);
    let nx = next_text(n, t);
    let b = p_l_nb_literal_text(n);
    let lf = seq![Item::Char(0x0A)];
    assert forall|i: int, k: K| 0 <= i <= t.len() implies #[trigger] run(a, t, i, k) == when(
        brk(t, i) > 0,
        run(b, t, i + brk(t, i), pre(lf, k)),
    ) by {
        run_cat(p_b_as_line_feed(), b, t, i, k);
        run_break_as(0x0A, t, i, then(b, t, k));
    }
    assert forall|i: int| outside(t, i) implies #[trigger] reads(a, t, i, nx(i)) by {
        let q = i + brk(t, i);
        if brk(t, i) > 0 {
            lemma_brk_starts(t, i);
            match text_line(n, t, q) {
                Some((c, s, j)) => {
                    assert forall|k: K| at_break(t, k) implies #[trigger] run(a, t, i, k) == k(
                        j,
                        chars(said(nx(i))),
                    ) by {
                        run_text_line(n, t, q, pre(lf, k));
                        assert(lf + chars(lfs(c) + t.subrange(s, j)) =~= chars(lfs(1 + c) + t.subrange(s, j)));
                    }
                },
                None => {
                    assert forall|k: K| #[trigger] run(a, t, i, k) == none() by {
                        run_text_line(n, t, q, pre(lf, k));
                    }
                },
            }
        }
    }
    assert forall|i: int| outside(t, i) && #[trigger] nx(i) is Some implies i < stop(nx(i)) && outside(
        t,
        stop(nx(i)),
    ) by {
        lemma_brk_starts(t, i);
        lemma_text_line(n, t, i + brk(t, i));
    }
}

/// [173] `l-literal-content(n,t)`.
pub proof fn run_literal(n: int, c: Chomp, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        starts_line(t, i) || i == t.len(),
        n >= 0,
        absorbs_all(t, k),
    ensures
        run(p_l_literal_content(n, c), t, i, k) == after(
            with_end(literal_lines(n, t, i), n, c, t, i),
            k,
        ),
{
    let a = p_l_nb_literal_text(n);
    let x = p_b_nb_literal_next(n);
    let b = p_b_chomped_last(c);
    let z = p_l_chomped_empty(n, c);
    let g = g_cat(a, greedy(x));
    let m = then(z, t, k);
    let r = literal_lines(n, t, i);
    lemma_next_text(n, t);
    lemma_text_line(n, t, i);
    assert forall|l: K| at_break(t, l) || r is None implies #[trigger] run(g, t, i, l) == after(r, l) by {
        run_cat(a, greedy(x), t, i, l);
        let u = then(greedy(x), t, l);
        if r is Some {
            let (c0, s, j) = text_line(n, t, i)->0;
            let o = chars(lfs(c0) + t.subrange(s, j));
            lemma_greedy_dead(x, t, l);
            run_text_line(n, t, i, u);
            run_greedy(x, next_text(n, t), t, j, pre(o, l));
            let y = more(next_text(n, t), t, j).1;
            assert(o + chars(y) =~= chars(lfs(c0) + t.subrange(s, j) + y));
        } else {
            run_text_line(n, t, i, u);
        }
    }
    if r is Some {
        lemma_more(x, next_text(n, t), t, { let (c0, s, j) = text_line(n, t, i)->0; j });
    }
    // The grammar groups the parts differently, and looks ahead for the first line alone.
    let a4 = cat4(a, g_star(x), g_not_ahead(x), b);
    run_content(g, r, n, c, t, i, k);
    run_cat(g_alt(a4, g_not_ahead(a)), z, t, i, k);
    run_alt(a4, g_not_ahead(a), t, i, m);
    run_cat(g_alt(g_cat(g, b), g_not_ahead(g)), z, t, i, k);
    run_alt(g_cat(g, b), g_not_ahead(g), t, i, m);
    run_not_ahead(a, t, i, m);
    run_not_ahead(g, t, i, m);
    lemma_matches_text(n, t, i);
    lemma_reads_matches(g, t, i, r);
    // a ((x* !x) b) = (a (x* !x)) b
    run_assoc(a, greedy(x), b, t, i, m);
    let p = g_cat(g_star(x), g_cat(g_not_ahead(x), b));
    let q = g_cat(greedy(x), b);
    run_cat(a, p, t, i, m);
    run_cat(a, q, t, i, m);
    let k1 = then(p, t, m);
    let k2 = then(q, t, m);
    assert forall|j: int, o: Seq<Item>| i <= j <= t.len() && #[trigger] a(t, i, j, o) implies k1(j, o)
        == k2(j, o) by {
        run_assoc(g_star(x), g_not_ahead(x), b, t, j, pre(o, m));
    }
    run_same(a, a, t, i, k1, k2);
}

} // verus!
