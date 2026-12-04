//! Lemmas about the traced grammars of `spec/src/traced.rs` (decision 0006).

#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;

verus! {

/// Appending one more non-empty piece, with its trace, to a match of `A*` gives a match of
/// `A*` with the traces concatenated.
pub proof fn lemma_t_star_append<A>(a: Traced<A>, s1: Seq<u32>, o1: Seq<A>, s2: Seq<u32>, o2: Seq<A>)
    requires
        in_t_star(a, s1, o1),
        a(s2, o2),
        s2.len() > 0,
    ensures
        in_t_star(a, s1 + s2, o1 + o2),
    decreases s1.len(),
{
    if s1.len() == 0 {
        assert(s1 + s2 =~= s2);
        assert(o1 + o2 =~= o2);
        assert(s2.subrange(0, s2.len() as int) =~= s2);
        assert(o2.subrange(0, o2.len() as int) =~= o2);
        assert(in_t_star(a, s2.subrange(s2.len() as int, s2.len() as int), o2.subrange(o2.len() as int, o2.len() as int)));
    } else {
        let (i, j) = choose|i: int, j: int|
            1 <= i <= s1.len() && 0 <= j <= o1.len() && #[trigger] a(s1.subrange(0, i), o1.subrange(0, j))
                && in_t_star(a, s1.subrange(i, s1.len() as int), o1.subrange(j, o1.len() as int));
        lemma_t_star_append(a, s1.subrange(i, s1.len() as int), o1.subrange(j, o1.len() as int), s2, o2);
        assert((s1 + s2).subrange(0, i) =~= s1.subrange(0, i));
        assert((o1 + o2).subrange(0, j) =~= o1.subrange(0, j));
        assert((s1 + s2).subrange(i, (s1 + s2).len() as int) =~= s1.subrange(i, s1.len() as int) + s2);
        assert((o1 + o2).subrange(j, (o1 + o2).len() as int) =~= o1.subrange(j, o1.len() as int) + o2);
    }
}

/// The first piece of a non-empty match of `A*` that starts at `i` in `u`: it ends at `k`,
/// emits `o`, and the rest matches `A*` with the rest of the trace.
pub proof fn lemma_t_star_first<A>(a: Traced<A>, u: Seq<u32>, i: int, t: Seq<A>) -> (res: (int, Seq<A>))
    requires
        0 <= i < u.len(),
        in_t_star(a, u.subrange(i, u.len() as int), t),
    ensures
        i < res.0 <= u.len(),
        a(u.subrange(i, res.0), res.1),
        res.1.len() <= t.len(),
        t.subrange(0, res.1.len() as int) == res.1,
        in_t_star(a, u.subrange(res.0, u.len() as int), t.subrange(res.1.len() as int, t.len() as int)),
{
    let w = u.subrange(i, u.len() as int);
    let (p, q) = choose|p: int, q: int|
        1 <= p <= w.len() && 0 <= q <= t.len() && #[trigger] a(w.subrange(0, p), t.subrange(0, q))
            && in_t_star(a, w.subrange(p, w.len() as int), t.subrange(q, t.len() as int));
    assert(w.subrange(0, p) =~= u.subrange(i, i + p));
    assert(w.subrange(p, w.len() as int) =~= u.subrange(i + p, u.len() as int));
    (i + p, t.subrange(0, q))
}

// --- Scanning a match of `A*` piece by piece ----------------------------------------------------
//
// A scanner reads `u` from the left, one piece of `a` at a time, where each piece and its trace
// are the only ones that can start there (`t_first_is`). `t_scanned` is what it knows after `i`
// characters: the trace so far, and that every trace of `u` starts with it. Its last state gives
// the one trace of `u`; a position where no piece starts shows there is none.

/// Every piece of `a` that starts at `i` in `u` ends at `k` and emits `o`.
pub open spec fn t_first_is<A>(a: Traced<A>, u: Seq<u32>, i: int, k: int, o: Seq<A>) -> bool {
    forall|kk: int, oo: Seq<A>| i < kk <= u.len() && #[trigger] a(u.subrange(i, kk), oo) ==> kk == k && oo == o
}

/// After `i` characters of `u`, having emitted `out`: that prefix gives `out`, and every trace of
/// `u` starts with `out` and continues with a trace of the rest.
pub open spec fn t_scanned<A>(a: Traced<A>, u: Seq<u32>, i: int, out: Seq<A>) -> bool {
    &&& 0 <= i <= u.len()
    &&& in_t_star(a, u.subrange(0, i), out)
    &&& forall|r: Seq<A>|
        #[trigger] in_t_star(a, u, r) ==> out.len() <= r.len() && r.subrange(0, out.len() as int) == out && in_t_star(
            a,
            u.subrange(i, u.len() as int),
            r.subrange(out.len() as int, r.len() as int),
        )
}

/// The scanner's start.
pub proof fn lemma_t_scan_start<A>(a: Traced<A>, u: Seq<u32>)
    ensures
        t_scanned(a, u, 0, Seq::<A>::empty()),
{
    assert(u.subrange(0, u.len() as int) =~= u);
    assert forall|r: Seq<A>| #[trigger] in_t_star(a, u, r) implies Seq::<A>::empty().len() <= r.len() && r.subrange(0, 0)
        == Seq::<A>::empty() && in_t_star(a, u.subrange(0, u.len() as int), r.subrange(0, r.len() as int)) by {
        assert(r.subrange(0, r.len() as int) =~= r);
        assert(r.subrange(0, 0) =~= Seq::<A>::empty());
    }
}

/// One step for one trace `r` of `u`.
proof fn lemma_t_scan_step_trace<A>(a: Traced<A>, u: Seq<u32>, i: int, k: int, out: Seq<A>, o: Seq<A>, r: Seq<A>)
    requires
        t_scanned(a, u, i, out),
        i < k <= u.len(),
        t_first_is(a, u, i, k, o),
        in_t_star(a, u, r),
    ensures
        (out + o).len() <= r.len(),
        r.subrange(0, (out + o).len() as int) == out + o,
        in_t_star(a, u.subrange(k, u.len() as int), r.subrange((out + o).len() as int, r.len() as int)),
{
    let rr = r.subrange(out.len() as int, r.len() as int);
    let (kk, oo) = lemma_t_star_first(a, u, i, rr);
    assert(kk == k && oo == o);
    assert(r.subrange(0, (out + o).len() as int) =~= r.subrange(0, out.len() as int) + rr.subrange(0, o.len() as int));
    assert(rr.subrange(o.len() as int, rr.len() as int) =~= r.subrange((out + o).len() as int, r.len() as int));
}

/// One step: the only piece at `i` ends at `k` and emits `o`.
pub proof fn lemma_t_scan_step<A>(a: Traced<A>, u: Seq<u32>, i: int, k: int, out: Seq<A>, o: Seq<A>)
    requires
        t_scanned(a, u, i, out),
        i < k <= u.len(),
        a(u.subrange(i, k), o),
        t_first_is(a, u, i, k, o),
    ensures
        t_scanned(a, u, k, out + o),
{
    lemma_t_star_append(a, u.subrange(0, i), out, u.subrange(i, k), o);
    assert(u.subrange(0, i) + u.subrange(i, k) =~= u.subrange(0, k));
    assert forall|r: Seq<A>| #[trigger] in_t_star(a, u, r) implies (out + o).len() <= r.len() && r.subrange(
        0,
        (out + o).len() as int,
    ) == out + o && in_t_star(a, u.subrange(k, u.len() as int), r.subrange((out + o).len() as int, r.len() as int)) by {
        lemma_t_scan_step_trace(a, u, i, k, out, o, r);
    }
}

/// No piece starts at `i`: `u` has no trace.
pub proof fn lemma_t_scan_stuck<A>(a: Traced<A>, u: Seq<u32>, i: int, out: Seq<A>)
    requires
        t_scanned(a, u, i, out),
        i < u.len(),
        forall|kk: int, oo: Seq<A>| i < kk <= u.len() ==> !#[trigger] a(u.subrange(i, kk), oo),
    ensures
        forall|r: Seq<A>| !#[trigger] in_t_star(a, u, r),
{
    assert forall|r: Seq<A>| !#[trigger] in_t_star(a, u, r) by {
        if in_t_star(a, u, r) {
            let rr = r.subrange(out.len() as int, r.len() as int);
            let (kk, oo) = lemma_t_star_first(a, u, i, rr);
        }
    }
}

/// The scanner's end: `out` is the one trace of `u`.
pub proof fn lemma_t_scan_done<A>(a: Traced<A>, u: Seq<u32>, out: Seq<A>)
    requires
        t_scanned(a, u, u.len() as int, out),
    ensures
        in_t_star(a, u, out),
        forall|r: Seq<A>| #[trigger] in_t_star(a, u, r) ==> r == out,
{
    assert(u.subrange(0, u.len() as int) =~= u);
    assert forall|r: Seq<A>| #[trigger] in_t_star(a, u, r) implies r == out by {
        let rest = r.subrange(out.len() as int, r.len() as int);
        assert(in_t_star(a, u.subrange(u.len() as int, u.len() as int), rest));
        assert(rest.len() == 0);
        assert(r =~= r.subrange(0, out.len() as int) + rest);
    }
}

} // verus!
