//! Rewriting rules for the grammar.
//!
//! The parser is proven one step at a time. A step has read some of the text, and what is left is a part `a`
//! of the grammar, from the position `i`, and then whatever `k` stands for. [`run`] is what a whole text can
//! still write from there: a set of lists of items. Each rule here says that two such sets are equal.
//!
//! So if every step of the parser keeps the set, and the last step leaves one list or none, the text writes
//! exactly that. This gives soundness, completeness and one stream per text together, and it needs no second
//! description of the grammar.

#[cfg(verus_only)]
use pruvo_core::context::Part;
#[cfg(verus_only)]
use pruvo_core::context::*;
use pruvo_yaml_spec::tree::Item;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

/// What a text can still write: the lists of items for which it holds.
pub type Goal = spec_fn(Seq<Item>) -> bool;

/// What follows a part that ends at a position, having emitted some items.
pub type K = spec_fn(int, Seq<Item>) -> Goal;

/// Nothing: there is no reading.
pub open spec fn none() -> Goal {
    |out: Seq<Item>| false
}

/// The readings of both.
pub open spec fn or(a: Goal, b: Goal) -> Goal {
    |out: Seq<Item>| a(out) || b(out)
}

/// The readings of `a` if `b`, or none.
pub open spec fn when(b: bool, a: Goal) -> Goal {
    if b {
        a
    } else {
        none()
    }
}

/// What the text `t` can still write by the part `a` from `i` on, and then `k`.
#[verifier::opaque]
pub open spec fn run(a: Part<Item>, t: Seq<u32>, i: int, k: K) -> Goal {
    |out: Seq<Item>|
        exists|j: int, o: Seq<Item>|
            0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) && k(j, o)(out)
}

/// `k`, with the items `p` before those it is given.
pub open spec fn pre(p: Seq<Item>, k: K) -> K {
    |j: int, o: Seq<Item>| k(j, p + o)
}

/// The part `b`, and then `k`.
pub open spec fn then(b: Part<Item>, t: Seq<u32>, k: K) -> K {
    |j: int, o: Seq<Item>| run(b, t, j, pre(o, k))
}

/// The rest of a repetition of `a` after one at `i`, and then `k`.
pub open spec fn again(a: Part<Item>, t: Seq<u32>, i: int, k: K) -> K {
    |j: int, o: Seq<Item>| when(j > i, run(g_star(a), t, j, pre(o, k)))
}

/// The one item that `w` makes of the items given, and then `k`.
pub open spec fn wrapped(w: spec_fn(Seq<Item>, Item) -> bool, k: K) -> K {
    |j: int, o: Seq<Item>|
        |out: Seq<Item>| exists|x: Item| #[trigger] w(o, x) && k(j, seq![x])(out)
}

pub open spec fn e() -> Seq<Item> {
    Seq::empty()
}

// --- Sets -----------------------------------------------------------------------------------------

pub broadcast proof fn none_or(a: Goal)
    ensures
        #[trigger] or(none(), a) == a,
{
    assert(or(none(), a) =~= a);
}

pub broadcast proof fn or_none(a: Goal)
    ensures
        #[trigger] or(a, none()) == a,
{
    assert(or(a, none()) =~= a);
}

pub broadcast proof fn or_same(a: Goal)
    ensures
        #[trigger] or(a, a) == a,
{
    assert(or(a, a) =~= a);
}

pub proof fn or_assoc(a: Goal, b: Goal, c: Goal)
    ensures
        or(or(a, b), c) == or(a, or(b, c)),
{
    assert(or(or(a, b), c) =~= or(a, or(b, c)));
}

pub proof fn or_is_none(a: Goal, b: Goal)
    requires
        or(a, b) == none(),
    ensures
        a == none(),
        b == none(),
{
    assert forall|out: Seq<Item>| !#[trigger] a(out) && !#[trigger] b(out) by {
        assert(!none()(out));
        assert(!or(a, b)(out));
    }
    assert(a =~= none());
    assert(b =~= none());
}

pub proof fn or_comm(a: Goal, b: Goal)
    ensures
        or(a, b) == or(b, a),
{
    assert(or(a, b) =~= or(b, a));
}

pub broadcast proof fn pre_empty(k: K)
    ensures
        #[trigger] pre(e(), k) == k,
{
    assert forall|j: int, o: Seq<Item>| pre(e(), k)(j, o) == #[trigger] k(j, o) by {
        assert(e() + o =~= o);
    }
    assert(pre(e(), k) =~= k);
}

pub proof fn pre_pre(p: Seq<Item>, q: Seq<Item>, k: K)
    ensures
        pre(q, pre(p, k)) == pre(p + q, k),
{
    assert forall|j: int, o: Seq<Item>|
        pre(q, pre(p, k))(j, o) == #[trigger] pre(p + q, k)(j, o) by {
        assert(p + (q + o) =~= (p + q) + o);
    }
    assert(pre(q, pre(p, k)) =~= pre(p + q, k));
}

pub broadcast group sets {
    none_or,
    or_none,
    or_same,
    pre_empty,
}

// --- One rule for each combinator -----------------------------------------------------------------

/// Two parts that match the same from `i` on, followed by the same.
pub proof fn run_same(a: P, b: P, t: Seq<u32>, i: int, k: K, l: K)
    requires
        forall|j: int, o: Seq<Item>|
            0 <= i <= j <= t.len() ==> #[trigger] a(t, i, j, o) == b(t, i, j, o),
        forall|j: int, o: Seq<Item>|
            0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) ==> k(j, o) == l(j, o),
    ensures
        run(a, t, i, k) == run(b, t, i, l),
{
    reveal(run);
    assert forall|out: Seq<Item>| #[trigger]
        run(a, t, i, k)(out) == run(b, t, i, l)(out) by {
        if run(a, t, i, k)(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) && k(j, o)(out);
            assert(b(t, i, j, o) && l(j, o)(out));
        }
        if run(b, t, i, l)(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] b(t, i, j, o) && l(j, o)(out);
            assert(a(t, i, j, o) == b(t, i, j, o));
            assert(k(j, o) == l(j, o));
        }
    }
    assert(run(a, t, i, k) =~= run(b, t, i, l));
}

/// Where a part ends in only one way.
pub proof fn run_one(a: P, t: Seq<u32>, i: int, k: K, m: int, p: Seq<Item>)
    requires
        0 <= i <= m <= t.len(),
        a(t, i, m, p),
        forall|j: int, o: Seq<Item>|
            0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) ==> (j == m && o == p) || k(j, o)
                == none(),
    ensures
        run(a, t, i, k) == k(m, p),
{
    reveal(run);
    assert forall|out: Seq<Item>| #[trigger] run(a, t, i, k)(out) == k(m, p)(out) by {}
    assert(run(a, t, i, k) =~= k(m, p));
}

/// Where a part does not match, or nothing can follow.
pub proof fn run_none(a: P, t: Seq<u32>, i: int, k: K)
    requires
        forall|j: int, o: Seq<Item>|
            0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) ==> k(j, o) == none(),
    ensures
        run(a, t, i, k) == none(),
{
    reveal(run);
    assert(run(a, t, i, k) =~= none());
}

pub proof fn run_cat(a: P, b: P, t: Seq<u32>, i: int, k: K)
    ensures
        run(g_cat(a, b), t, i, k) == run(a, t, i, then(b, t, k)),
{
    reveal(run);
    let l = run(g_cat(a, b), t, i, k);
    let r = run(a, t, i, then(b, t, k));
    assert forall|out: Seq<Item>| #[trigger] l(out) == r(out) by {
        if l(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] g_cat(a, b)(t, i, j, o) && k(j, o)(out);
            let (m, n) = choose|m: int, n: int|
                i <= m <= j && 0 <= n <= o.len() && #[trigger] a(t, i, m, o.take(n)) && b(
                    t,
                    m,
                    j,
                    o.skip(n),
                );
            assert(o.take(n) + o.skip(n) =~= o);
            assert(pre(o.take(n), k)(j, o.skip(n)) == k(j, o));
            assert(run(b, t, m, pre(o.take(n), k))(out));
            assert(then(b, t, k)(m, o.take(n))(out));
        }
        if r(out) {
            let (m, p) = choose|m: int, p: Seq<Item>|
                0 <= i <= m <= t.len() && #[trigger] a(t, i, m, p) && then(b, t, k)(m, p)(out);
            assert(run(b, t, m, pre(p, k))(out));
            let (j, q) = choose|j: int, q: Seq<Item>|
                0 <= m <= j <= t.len() && #[trigger] b(t, m, j, q) && pre(p, k)(j, q)(out);
            let o = p + q;
            assert(o.take(p.len() as int) =~= p);
            assert(o.skip(p.len() as int) =~= q);
            assert(a(t, i, m, o.take(p.len() as int)));
            assert(g_cat(a, b)(t, i, j, o));
        }
    }
    assert(l =~= r);
}

pub proof fn run_alt(a: P, b: P, t: Seq<u32>, i: int, k: K)
    ensures
        run(g_alt(a, b), t, i, k) == or(run(a, t, i, k), run(b, t, i, k)),
{
    reveal(run);
    let l = run(g_alt(a, b), t, i, k);
    let r = or(run(a, t, i, k), run(b, t, i, k));
    assert forall|out: Seq<Item>| #[trigger] l(out) == r(out) by {
        if l(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] g_alt(a, b)(t, i, j, o) && k(j, o)(out);
            assert(a(t, i, j, o) || b(t, i, j, o));
        }
        if run(a, t, i, k)(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) && k(j, o)(out);
            assert(g_alt(a, b)(t, i, j, o));
        }
        if run(b, t, i, k)(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] b(t, i, j, o) && k(j, o)(out);
            assert(g_alt(a, b)(t, i, j, o));
        }
    }
    assert(l =~= r);
}

pub proof fn run_here(p: spec_fn(Seq<u32>, int) -> bool, t: Seq<u32>, i: int, k: K)
    ensures
        run(g_here(p), t, i, k) == when(0 <= i <= t.len() && p(t, i), k(i, e())),
{
    if 0 <= i <= t.len() && p(t, i) {
        assert forall|j: int, o: Seq<Item>|
            0 <= i <= j <= t.len() && #[trigger] g_here::<Item>(p)(t, i, j, o) implies j == i && o
            == e() by {
            assert(o =~= e());
        }
        run_one(g_here(p), t, i, k, i, e());
    } else {
        run_none(g_here(p), t, i, k);
    }
}

pub proof fn run_empty(t: Seq<u32>, i: int, k: K)
    ensures
        run(g_empty(), t, i, k) == when(0 <= i <= t.len(), k(i, e())),
{
    run_here(|t: Seq<u32>, i: int| true, t, i, k);
}

pub proof fn run_end(t: Seq<u32>, i: int, k: K)
    ensures
        run(g_end(), t, i, k) == when(i == t.len(), k(i, e())),
{
    run_here(|t: Seq<u32>, i: int| i == t.len(), t, i, k);
}

pub proof fn run_emit(c: spec_fn(u32) -> bool, out: spec_fn(u32) -> Seq<Item>, t: Seq<u32>, i: int, k: K)
    ensures
        run(g_emit(c, out), t, i, k) == when(
            0 <= i < t.len() && c(t[i]),
            k(i + 1, out(t[i])),
        ),
{
    if 0 <= i < t.len() && c(t[i]) {
        run_one(g_emit(c, out), t, i, k, i + 1, out(t[i]));
    } else {
        run_none(g_emit(c, out), t, i, k);
    }
}

pub proof fn run_opt(a: P, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(g_opt(a), t, i, k) == or(k(i, e()), run(a, t, i, k)),
{
    run_alt(g_empty(), a, t, i, k);
    run_empty(t, i, k);
}

pub proof fn run_star(a: P, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(g_star(a), t, i, k) == or(k(i, e()), run(a, t, i, again(a, t, i, k))),
{
    reveal(run);
    let l = run(g_star(a), t, i, k);
    let r = or(k(i, e()), run(a, t, i, again(a, t, i, k)));
    assert forall|out: Seq<Item>| #[trigger] l(out) == r(out) by {
        if l(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] g_star(a)(t, i, j, o) && k(j, o)(out);
            assert(in_g_star(a, t, i, j, o));
            if i == j {
                assert(o =~= e());
            } else {
                let (m, n) = choose|m: int, n: int|
                    i < m <= j && 0 <= n <= o.len() && #[trigger] a(t, i, m, o.take(n))
                        && in_g_star(a, t, m, j, o.skip(n));
                assert(o.take(n) + o.skip(n) =~= o);
                assert(g_star(a)(t, m, j, o.skip(n)));
                assert(pre(o.take(n), k)(j, o.skip(n)) == k(j, o));
                assert(run(g_star(a), t, m, pre(o.take(n), k))(out));
                assert(again(a, t, i, k)(m, o.take(n))(out));
            }
        }
        if k(i, e())(out) {
            assert(g_star(a)(t, i, i, e()));
        }
        if run(a, t, i, again(a, t, i, k))(out) {
            let (m, p) = choose|m: int, p: Seq<Item>|
                0 <= i <= m <= t.len() && #[trigger] a(t, i, m, p) && again(a, t, i, k)(m, p)(out);
            assert(run(g_star(a), t, m, pre(p, k))(out));
            let (j, q) = choose|j: int, q: Seq<Item>|
                0 <= m <= j <= t.len() && #[trigger] g_star(a)(t, m, j, q) && pre(p, k)(j, q)(out);
            let o = p + q;
            assert(o.take(p.len() as int) =~= p);
            assert(o.skip(p.len() as int) =~= q);
            assert(a(t, i, m, o.take(p.len() as int)));
            assert(in_g_star(a, t, i, j, o));
            assert(g_star(a)(t, i, j, o));
        }
    }
    assert(l =~= r);
}

pub proof fn run_node(a: P, w: spec_fn(Seq<Item>, Item) -> bool, t: Seq<u32>, i: int, k: K)
    ensures
        run(g_node(a, w), t, i, k) == run(a, t, i, wrapped(w, k)),
{
    reveal(run);
    let l = run(g_node(a, w), t, i, k);
    let r = run(a, t, i, wrapped(w, k));
    assert forall|out: Seq<Item>| #[trigger] l(out) == r(out) by {
        if l(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] g_node(a, w)(t, i, j, o) && k(j, o)(out);
            let (inner, x) = choose|inner: Seq<Item>, x: Item| #[trigger]
                a(t, i, j, inner) && #[trigger] w(inner, x) && o == seq![x];
            assert(wrapped(w, k)(j, inner)(out));
        }
        if r(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) && wrapped(w, k)(j, o)(out);
            let x = choose|x: Item| #[trigger] w(o, x) && k(j, seq![x])(out);
            assert(g_node(a, w)(t, i, j, seq![x]));
        }
    }
    assert(l =~= r);
}

/// `g_where(a, p)` is `a`, where what follows asks for `p`.
pub open spec fn where_(p: spec_fn(Seq<u32>, int, int) -> bool, t: Seq<u32>, i: int, k: K) -> K {
    |j: int, o: Seq<Item>| when(p(t, i, j), k(j, o))
}

pub proof fn run_where(a: P, p: spec_fn(Seq<u32>, int, int) -> bool, t: Seq<u32>, i: int, k: K)
    ensures
        run(g_where(a, p), t, i, k) == run(a, t, i, where_(p, t, i, k)),
{
    reveal(run);
    let l = run(g_where(a, p), t, i, k);
    let r = run(a, t, i, where_(p, t, i, k));
    assert forall|out: Seq<Item>| #[trigger] l(out) == r(out) by {
        if l(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] g_where(a, p)(t, i, j, o) && k(j, o)(out);
            assert(a(t, i, j, o));
        }
        if r(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) && where_(p, t, i, k)(j, o)(out);
            assert(g_where(a, p)(t, i, j, o));
        }
    }
    assert(l =~= r);
}

/// `f(m)` for one `m` only.
pub proof fn run_some(f: spec_fn(nat) -> P, t: Seq<u32>, i: int, k: K, m: nat)
    requires
        forall|n: nat| n != m ==> run(#[trigger] f(n), t, i, k) == none(),
    ensures
        run(g_some(f), t, i, k) == run(f(m), t, i, k),
{
    reveal(run);
    let l = run(g_some(f), t, i, k);
    let r = run(f(m), t, i, k);
    assert forall|out: Seq<Item>| #[trigger] l(out) == r(out) by {
        if l(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] g_some(f)(t, i, j, o) && k(j, o)(out);
            let n = choose|n: nat| (#[trigger] f(n))(t, i, j, o);
            assert(run(f(n), t, i, k)(out));
            if n != m {
                assert(!none()(out));
            }
        }
        if r(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] f(m)(t, i, j, o) && k(j, o)(out);
            assert(g_some(f)(t, i, j, o));
        }
    }
    assert(l =~= r);
}

/// `f(m)` for no `m`.
pub proof fn run_some_none(f: spec_fn(nat) -> P, t: Seq<u32>, i: int, k: K)
    requires
        forall|n: nat| run(#[trigger] f(n), t, i, k) == none(),
    ensures
        run(g_some(f), t, i, k) == none(),
{
    run_some(f, t, i, k, 0);
    assert(run(f(0), t, i, k) == none());
}

/// What `out` a reading gives, from one match.
pub proof fn run_has(a: P, t: Seq<u32>, i: int, k: K, j: int, o: Seq<Item>, out: Seq<Item>)
    requires
        0 <= i <= j <= t.len(),
        a(t, i, j, o),
        k(j, o)(out),
    ensures
        run(a, t, i, k)(out),
{
    reveal(run);
}

} // verus!
