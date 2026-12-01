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

} // verus!
