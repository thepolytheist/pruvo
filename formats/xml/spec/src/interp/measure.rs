//! Lemmas about the expansion measures of `formats/xml/spec/src/expansion.rs` (decision 0006).

use crate::expansion::Budget;
#[cfg(verus_only)]
use crate::expansion::{combine_measures, measure_at, measure_with, measures_of, rt_of, rt_refs};
#[cfg(verus_only)]
use crate::expansion::{over, ref_edge};
use crate::interp::entities::seq_eq;
use crate::interp::refgraph::Trace;
use crate::interp::refgraph::{Tables, build_graph, find_ref, reach_idx};
#[cfg(verus_only)]
use crate::interp::refgraph::{
    distinct, edge, graph_of, graph_ok, in_nodes, ipath, kedge, lemma_ipath_snoc, lemma_kedge, out,
    reach_from, refs_table, rt_table, tables_ok,
};
use crate::interp::refscan::RefT;
#[cfg(verus_only)]
use crate::interp::refscan::refs_view;
#[cfg(verus_only)]
use crate::model::Limit;
use vstd::prelude::*;

verus! {

/// The measures of no references.
pub proof fn lemma_measures_of_empty(inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool, ns: Seq<(bool, Seq<u32>)>, m: (nat, nat, nat))
    requires
        ns.len() == 0,
    ensures
        measures_of(inner, ns, m) <==> m == (0nat, 0nat, 0nat),
{
    let ms = Seq::<(nat, nat, nat)>::empty();
    assert(combine_measures(ms) == (0nat, 0nat, 0nat));
    if measures_of(inner, ns, m) {
        let ms2 = choose|ms2: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms2)]
            ms2.len() == ns.len() && (forall|i: int| 0 <= i < ns.len() ==> inner(ns[i].0, ns[i].1, #[trigger] ms2[i])) && m == combine_measures(ms2);
        assert(ms2 =~= ms);
    }
}

/// The measures of a non-empty list of references: a measure of the first, combined with one
/// of the rest. With `lemma_measures_of_empty`, this is the recursive definition `measures_of`
/// had before ledger 0012, so the two define the same relation.
pub proof fn lemma_measures_of_step(inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool, ns: Seq<(bool, Seq<u32>)>, m: (nat, nat, nat))
    requires
        ns.len() > 0,
    ensures
        measures_of(inner, ns, m) <==> exists|m1: (nat, nat, nat), m2: (nat, nat, nat)|
            #![trigger inner(ns[0].0, ns[0].1, m1), measures_of(inner, ns.subrange(1, ns.len() as int), m2)]
            inner(ns[0].0, ns[0].1, m1) && measures_of(inner, ns.subrange(1, ns.len() as int), m2) && m == (
                if m1.0 >= m2.0 {
                    m1.0
                } else {
                    m2.0
                },
                m1.1 + m2.1,
                m1.2 + m2.2,
            ),
{
    let rest = ns.subrange(1, ns.len() as int);
    if measures_of(inner, ns, m) {
        let ms = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == ns.len() && (forall|i: int| 0 <= i < ns.len() ==> inner(ns[i].0, ns[i].1, #[trigger] ms[i])) && m == combine_measures(ms);
        let ms2 = ms.subrange(1, ms.len() as int);
        assert(inner(ns[0].0, ns[0].1, ms[0]));
        assert forall|i: int| 0 <= i < rest.len() implies inner(rest[i].0, rest[i].1, #[trigger] ms2[i]) by {
            assert(ms2[i] == ms[i + 1]);
            assert(rest[i] == ns[i + 1]);
        }
        assert(measures_of(inner, rest, combine_measures(ms2)));
    }
    if exists|m1: (nat, nat, nat), m2: (nat, nat, nat)|
        #![trigger inner(ns[0].0, ns[0].1, m1), measures_of(inner, ns.subrange(1, ns.len() as int), m2)]
        inner(ns[0].0, ns[0].1, m1) && measures_of(inner, ns.subrange(1, ns.len() as int), m2) && m == (
            if m1.0 >= m2.0 {
                m1.0
            } else {
                m2.0
            },
            m1.1 + m2.1,
            m1.2 + m2.2,
        ) {
        let (m1, m2) = choose|m1: (nat, nat, nat), m2: (nat, nat, nat)|
            #![trigger inner(ns[0].0, ns[0].1, m1), measures_of(inner, ns.subrange(1, ns.len() as int), m2)]
            inner(ns[0].0, ns[0].1, m1) && measures_of(inner, ns.subrange(1, ns.len() as int), m2) && m == (
                if m1.0 >= m2.0 {
                    m1.0
                } else {
                    m2.0
                },
                m1.1 + m2.1,
                m1.2 + m2.2,
            );
        let ms2 = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == rest.len() && (forall|i: int| 0 <= i < rest.len() ==> inner(rest[i].0, rest[i].1, #[trigger] ms[i])) && m2 == combine_measures(ms);
        let ms = seq![m1] + ms2;
        assert(ms.subrange(1, ms.len() as int) =~= ms2);
        assert forall|i: int| 0 <= i < ns.len() implies inner(ns[i].0, ns[i].1, #[trigger] ms[i]) by {
            if i > 0 {
                assert(ms[i] == ms2[i - 1]);
                assert(rest[i - 1] == ns[i]);
            }
        }
        assert(combine_measures(ms) == m);
    }
}

// --- Fuel ----------------------------------------------------------------------------------------

/// A measure relation `inner` is contained in `outer`.
pub open spec fn sub_rel(inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool, outer: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool) -> bool {
    forall|a: bool, n: Seq<u32>, m: (nat, nat, nat)| #[trigger] inner(a, n, m) ==> outer(a, n, m)
}

/// `measures_of` grows with the relation it is given.
pub proof fn lemma_measures_of_mono(
    inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool,
    outer: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool,
    ns: Seq<(bool, Seq<u32>)>,
    m: (nat, nat, nat),
)
    requires
        sub_rel(inner, outer),
        measures_of(inner, ns, m),
    ensures
        measures_of(outer, ns, m),
{
    let ms = choose|ms: Seq<(nat, nat, nat)>|
        #![trigger combine_measures(ms)]
        ms.len() == ns.len() && (forall|i: int| 0 <= i < ns.len() ==> inner(ns[i].0, ns[i].1, #[trigger] ms[i])) && m == combine_measures(ms);
    assert forall|i: int| 0 <= i < ns.len() implies outer(ns[i].0, ns[i].1, #[trigger] ms[i]) by {
        assert(inner(ns[i].0, ns[i].1, ms[i]));
    }
}

/// `measure_with` grows with the relation it is given.
pub proof fn lemma_measure_with_mono(
    x: Seq<u32>,
    inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool,
    outer: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool,
)
    requires
        sub_rel(inner, outer),
    ensures
        sub_rel(measure_with(x, inner), measure_with(x, outer)),
{
    assert forall|a: bool, n: Seq<u32>, m: (nat, nat, nat)| #[trigger] measure_with(x, inner)(a, n, m) implies measure_with(x, outer)(a, n, m) by {
        if exists|r: Seq<u32>| rt_of(x, n, r) {
            let (r, ns, mm) = choose|r: Seq<u32>, ns: Seq<(bool, Seq<u32>)>, mm: (nat, nat, nat)|
                rt_of(x, n, r) && rt_refs(a, r, ns) && measures_of(inner, ns, mm) && m == (mm.0 + 1, mm.1 + 1, mm.2 + r.len());
            lemma_measures_of_mono(inner, outer, ns, mm);
        }
    }
}

/// More fuel relates every reference to at least the measures it did.
pub proof fn lemma_measure_at_mono(x: Seq<u32>, f: nat, g: nat)
    requires
        f <= g,
    ensures
        sub_rel(measure_at(x, f), measure_at(x, g)),
    decreases g,
{
    if f == 0 {
        assert(sub_rel(measure_at(x, 0), measure_at(x, g)));
    } else if f < g {
        lemma_measure_at_mono(x, (f - 1) as nat, (g - 1) as nat);
        assert(measure_at(x, f) == measure_with(x, measure_at(x, (f - 1) as nat)));
        assert(measure_at(x, g) == measure_with(x, measure_at(x, (g - 1) as nat)));
        lemma_measure_with_mono(x, measure_at(x, (f - 1) as nat), measure_at(x, (g - 1) as nat));
    }
}

// --- Summaries -----------------------------------------------------------------------------------

/// `v` capped at `c`.
pub open spec fn cl(v: nat, c: nat) -> nat {
    if v < c {
        v
    } else {
        c
    }
}

/// Component `k` (0 depth, 1 count, 2 size) of a measure.
pub open spec fn comp(m: (nat, nat, nat), k: int) -> nat {
    if k == 0 {
        m.0
    } else if k == 1 {
        m.1
    } else {
        m.2
    }
}

/// `o` summarizes the measures `p` holds of, with each component capped by `c`: `None` when it
/// holds of none, else per component the largest capped value, which some measure reaches.
pub open spec fn summ_ok(p: spec_fn((nat, nat, nat)) -> bool, o: Option<(nat, nat, nat)>, c: (nat, nat, nat)) -> bool {
    &&& (o is None <==> !exists|m: (nat, nat, nat)| #[trigger] p(m))
    &&& o is Some ==> forall|k: int|
        0 <= k < 3 ==> {
            &&& forall|m: (nat, nat, nat)| #[trigger] p(m) ==> cl(comp(m, k), comp(c, k)) <= comp(o->Some_0, k)
            &&& exists|m: (nat, nat, nat)| #[trigger] p(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k)
        }
}

/// Two summaries combined as `combine_measures` combines measures.
pub open spec fn join(a: (nat, nat, nat), b: (nat, nat, nat), c: (nat, nat, nat)) -> (nat, nat, nat) {
    (if a.0 >= b.0 { a.0 } else { b.0 }, cl(a.1 + b.1, c.1), cl(a.2 + b.2, c.2))
}

/// The summary of the references at the nodes `idxs`, from the summaries `sm` of the nodes.
pub open spec fn seq_summ(sm: Seq<Option<(nat, nat, nat)>>, idxs: Seq<usize>, c: (nat, nat, nat)) -> Option<(nat, nat, nat)>
    decreases idxs.len(),
{
    if idxs.len() == 0 {
        Some((0nat, 0nat, 0nat))
    } else {
        match (sm[idxs[0] as int], seq_summ(sm, idxs.subrange(1, idxs.len() as int), c)) {
            (Some(a), Some(b)) => Some(join(a, b, c)),
            _ => None,
        }
    }
}

/// The measures `inner` relates the reference `e` to.
pub open spec fn at_ref(inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool, e: (bool, Seq<u32>)) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)| inner(e.0, e.1, m)
}

/// The measures `measures_of(inner, ns, _)` relates the references `ns` to.
pub open spec fn of_refs(inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool, ns: Seq<(bool, Seq<u32>)>) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)| measures_of(inner, ns, m)
}

/// The measures of a list are those combined from a measure of its first reference and one of
/// the rest (`lemma_measures_of_step`, for every `m`).
proof fn lemma_of_refs_step(inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool, ns: Seq<(bool, Seq<u32>)>)
    requires
        ns.len() > 0,
    ensures
        forall|m: (nat, nat, nat)| #[trigger] of_refs(inner, ns)(m) <==> exists|m1: (nat, nat, nat), m2: (nat, nat, nat)|
            #![trigger at_ref(inner, ns[0])(m1), of_refs(inner, ns.subrange(1, ns.len() as int))(m2)]
            at_ref(inner, ns[0])(m1) && of_refs(inner, ns.subrange(1, ns.len() as int))(m2) && m == combine2(m1, m2),
{
    assert forall|m: (nat, nat, nat)| #[trigger] of_refs(inner, ns)(m) <==> exists|m1: (nat, nat, nat), m2: (nat, nat, nat)|
        #![trigger at_ref(inner, ns[0])(m1), of_refs(inner, ns.subrange(1, ns.len() as int))(m2)]
        at_ref(inner, ns[0])(m1) && of_refs(inner, ns.subrange(1, ns.len() as int))(m2) && m == combine2(m1, m2) by {
        lemma_measures_of_step(inner, ns, m);
        if of_refs(inner, ns)(m) {
            let (m1, m2) = choose|m1: (nat, nat, nat), m2: (nat, nat, nat)|
                #![trigger inner(ns[0].0, ns[0].1, m1), measures_of(inner, ns.subrange(1, ns.len() as int), m2)]
                inner(ns[0].0, ns[0].1, m1) && measures_of(inner, ns.subrange(1, ns.len() as int), m2) && m == (
                    if m1.0 >= m2.0 {
                        m1.0
                    } else {
                        m2.0
                    },
                    m1.1 + m2.1,
                    m1.2 + m2.2,
                );
            assert(at_ref(inner, ns[0])(m1) && of_refs(inner, ns.subrange(1, ns.len() as int))(m2) && m == combine2(m1, m2));
        }
        if exists|m1: (nat, nat, nat), m2: (nat, nat, nat)|
            #![trigger at_ref(inner, ns[0])(m1), of_refs(inner, ns.subrange(1, ns.len() as int))(m2)]
            at_ref(inner, ns[0])(m1) && of_refs(inner, ns.subrange(1, ns.len() as int))(m2) && m == combine2(m1, m2) {
            let (m1, m2) = choose|m1: (nat, nat, nat), m2: (nat, nat, nat)|
                #![trigger at_ref(inner, ns[0])(m1), of_refs(inner, ns.subrange(1, ns.len() as int))(m2)]
                at_ref(inner, ns[0])(m1) && of_refs(inner, ns.subrange(1, ns.len() as int))(m2) && m == combine2(m1, m2);
            assert(inner(ns[0].0, ns[0].1, m1) && measures_of(inner, ns.subrange(1, ns.len() as int), m2));
        }
    }
}

/// Two measures combined as `measures_of` combines a first reference's and the rest's.
pub open spec fn combine2(m1: (nat, nat, nat), m2: (nat, nat, nat)) -> (nat, nat, nat) {
    (if m1.0 >= m2.0 { m1.0 } else { m2.0 }, m1.1 + m2.1, m1.2 + m2.2)
}

/// Capping commutes with `combine2` and `join`, per component.
proof fn lemma_join_cl(m1: (nat, nat, nat), m2: (nat, nat, nat), a: (nat, nat, nat), b: (nat, nat, nat), c: (nat, nat, nat), k: int)
    requires
        0 <= k < 3,
        comp(a, k) <= comp(c, k),
        comp(b, k) <= comp(c, k),
    ensures
        cl(comp(m1, k), comp(c, k)) <= comp(a, k) && cl(comp(m2, k), comp(c, k)) <= comp(b, k) ==> cl(comp(combine2(m1, m2), k), comp(c, k))
            <= comp(join(a, b, c), k),
        cl(comp(m1, k), comp(c, k)) == comp(a, k) && cl(comp(m2, k), comp(c, k)) == comp(b, k) ==> cl(comp(combine2(m1, m2), k), comp(c, k))
            == comp(join(a, b, c), k),
{
}

/// The summary of a list of references, from those of its references.
pub proof fn lemma_seq_summ(
    inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool,
    sm: Seq<Option<(nat, nat, nat)>>,
    idxs: Seq<usize>,
    ns: Seq<(bool, Seq<u32>)>,
    c: (nat, nat, nat),
)
    requires
        idxs.len() == ns.len(),
        forall|t: int| 0 <= t < idxs.len() ==> (#[trigger] idxs[t] as int) < sm.len(),
        forall|t: int| 0 <= t < idxs.len() ==> summ_ok(at_ref(inner, ns[t]), #[trigger] sm[idxs[t] as int], c),
    ensures
        summ_ok(of_refs(inner, ns), seq_summ(sm, idxs, c), c),
    decreases idxs.len(),
{
    let o = seq_summ(sm, idxs, c);
    if idxs.len() == 0 {
        assert forall|m: (nat, nat, nat)| #[trigger] of_refs(inner, ns)(m) <==> m == (0nat, 0nat, 0nat) by {
            lemma_measures_of_empty(inner, ns, m);
        }
        assert(of_refs(inner, ns)((0nat, 0nat, 0nat)));
        assert forall|k: int| 0 <= k < 3 implies {
            &&& forall|m: (nat, nat, nat)| #[trigger] of_refs(inner, ns)(m) ==> cl(comp(m, k), comp(c, k)) <= comp(o->Some_0, k)
            &&& exists|m: (nat, nat, nat)| #[trigger] of_refs(inner, ns)(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k)
        } by {
            assert(cl(comp((0nat, 0nat, 0nat), k), comp(c, k)) == comp(o->Some_0, k));
        }
    } else {
        let rest = ns.subrange(1, ns.len() as int);
        let ir = idxs.subrange(1, idxs.len() as int);
        assert forall|t: int| 0 <= t < ir.len() implies summ_ok(at_ref(inner, rest[t]), #[trigger] sm[ir[t] as int], c) by {
            assert(ir[t] == idxs[t + 1]);
            assert(rest[t] == ns[t + 1]);
        }
        assert forall|t: int| 0 <= t < ir.len() implies (#[trigger] ir[t] as int) < sm.len() by {
            assert(ir[t] == idxs[t + 1]);
        }
        lemma_seq_summ(inner, sm, ir, rest, c);
        lemma_of_refs_step(inner, ns);
        let h = sm[idxs[0] as int];
        let r = seq_summ(sm, ir, c);
        assert(summ_ok(at_ref(inner, ns[0]), h, c));
        if h is None || r is None {
            assert forall|m: (nat, nat, nat)| !#[trigger] of_refs(inner, ns)(m) by {
                if of_refs(inner, ns)(m) {
                    let (m1, m2) = choose|m1: (nat, nat, nat), m2: (nat, nat, nat)|
                        #![trigger at_ref(inner, ns[0])(m1), of_refs(inner, rest)(m2)]
                        at_ref(inner, ns[0])(m1) && of_refs(inner, rest)(m2) && m == combine2(m1, m2);
                }
            }
        } else {
            let a = h->Some_0;
            let b = r->Some_0;
            assert(o == Some(join(a, b, c)));
            let m1 = choose|m: (nat, nat, nat)| #[trigger] at_ref(inner, ns[0])(m);
            let m2 = choose|m: (nat, nat, nat)| #[trigger] of_refs(inner, rest)(m);
            assert(of_refs(inner, ns)(combine2(m1, m2)));
            assert forall|k: int| 0 <= k < 3 implies {
                &&& forall|m: (nat, nat, nat)| #[trigger] of_refs(inner, ns)(m) ==> cl(comp(m, k), comp(c, k)) <= comp(o->Some_0, k)
                &&& exists|m: (nat, nat, nat)| #[trigger] of_refs(inner, ns)(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k)
            } by {
                lemma_seq_comp(inner, ns, rest, a, b, c, k);
            }
        }
    }
}

/// One component of `lemma_seq_summ`'s non-empty case.
proof fn lemma_seq_comp(
    inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool,
    ns: Seq<(bool, Seq<u32>)>,
    rest: Seq<(bool, Seq<u32>)>,
    a: (nat, nat, nat),
    b: (nat, nat, nat),
    c: (nat, nat, nat),
    k: int,
)
    requires
        0 <= k < 3,
        ns.len() > 0,
        rest == ns.subrange(1, ns.len() as int),
        summ_ok(at_ref(inner, ns[0]), Some(a), c),
        summ_ok(of_refs(inner, rest), Some(b), c),
        forall|m: (nat, nat, nat)| #[trigger] of_refs(inner, ns)(m) <==> exists|m1: (nat, nat, nat), m2: (nat, nat, nat)|
            #![trigger at_ref(inner, ns[0])(m1), of_refs(inner, ns.subrange(1, ns.len() as int))(m2)]
            at_ref(inner, ns[0])(m1) && of_refs(inner, ns.subrange(1, ns.len() as int))(m2) && m == combine2(m1, m2),
    ensures
        forall|m: (nat, nat, nat)| #[trigger] of_refs(inner, ns)(m) ==> cl(comp(m, k), comp(c, k)) <= comp(join(a, b, c), k),
        exists|m: (nat, nat, nat)| #[trigger] of_refs(inner, ns)(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(join(a, b, c), k),
{
    let oa = Some(a);
    let ob = Some(b);
    assert(oa->Some_0 == a);
    assert(ob->Some_0 == b);
    assert(exists|m: (nat, nat, nat)| #[trigger] at_ref(inner, ns[0])(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(oa->Some_0, k));
    assert(exists|m: (nat, nat, nat)| #[trigger] of_refs(inner, rest)(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(ob->Some_0, k));
    let ma = choose|m: (nat, nat, nat)| #[trigger] at_ref(inner, ns[0])(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(a, k);
    let mb = choose|m: (nat, nat, nat)| #[trigger] of_refs(inner, rest)(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(b, k);
    assert(comp(a, k) <= comp(c, k));
    assert(comp(b, k) <= comp(c, k));
    assert(forall|m: (nat, nat, nat)| #[trigger] at_ref(inner, ns[0])(m) ==> cl(comp(m, k), comp(c, k)) <= comp(oa->Some_0, k));
    assert(forall|m: (nat, nat, nat)| #[trigger] of_refs(inner, rest)(m) ==> cl(comp(m, k), comp(c, k)) <= comp(ob->Some_0, k));
    lemma_join_cl(ma, mb, a, b, c, k);
    assert(of_refs(inner, ns)(combine2(ma, mb)));
    assert forall|m: (nat, nat, nat)| #[trigger] of_refs(inner, ns)(m) implies cl(comp(m, k), comp(c, k)) <= comp(join(a, b, c), k) by {
        let (m1, m2) = choose|m1: (nat, nat, nat), m2: (nat, nat, nat)|
            #![trigger at_ref(inner, ns[0])(m1), of_refs(inner, rest)(m2)]
            at_ref(inner, ns[0])(m1) && of_refs(inner, rest)(m2) && m == combine2(m1, m2);
        lemma_join_cl(m1, m2, a, b, c, k);
    }
}

// --- One node, one more unit of fuel ------------------------------------------------------------

/// The larger of two summaries, per component.
pub open spec fn maxo(p: Option<(nat, nat, nat)>, q: Option<(nat, nat, nat)>) -> Option<(nat, nat, nat)> {
    match (p, q) {
        (None, _) => q,
        (_, None) => p,
        (Some(a), Some(b)) => Some(
            (if a.0 >= b.0 { a.0 } else { b.0 }, if a.1 >= b.1 { a.1 } else { b.1 }, if a.2 >= b.2 { a.2 } else { b.2 }),
        ),
    }
}

/// A summary shifted as `measure_with` shifts a measure: one level deeper, one more
/// expansion, `d` more characters.
pub open spec fn shift(o: Option<(nat, nat, nat)>, d: nat, c: (nat, nat, nat)) -> Option<(nat, nat, nat)> {
    match o {
        None => None,
        Some(t) => Some((cl(t.0 + 1, c.0), cl(t.1 + 1, c.1), cl(t.2 + d, c.2))),
    }
}

/// The measures `p` holds of, shifted.
pub open spec fn shifted(p: spec_fn((nat, nat, nat)) -> bool, d: nat) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)| exists|mm: (nat, nat, nat)| #[trigger] p(mm) && m == (mm.0 + 1, mm.1 + 1, mm.2 + d)
}

/// Either of two predicates on measures.
pub open spec fn either(p: spec_fn((nat, nat, nat)) -> bool, q: spec_fn((nat, nat, nat)) -> bool) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)| p(m) || q(m)
}

/// Summaries shift with their measures.
pub proof fn lemma_shift(p: spec_fn((nat, nat, nat)) -> bool, o: Option<(nat, nat, nat)>, d: nat, c: (nat, nat, nat))
    requires
        summ_ok(p, o, c),
    ensures
        summ_ok(shifted(p, d), shift(o, d, c), c),
{
    let q = shifted(p, d);
    if o is None {
        assert forall|m: (nat, nat, nat)| !#[trigger] q(m) by {
            if q(m) {
                let mm = choose|mm: (nat, nat, nat)| #[trigger] p(mm) && m == (mm.0 + 1, mm.1 + 1, mm.2 + d);
            }
        }
    } else {
        let t = o->Some_0;
        let mm0 = choose|m: (nat, nat, nat)| #[trigger] p(m);
        assert(q((mm0.0 + 1, mm0.1 + 1, mm0.2 + d)));
        assert forall|k: int| 0 <= k < 3 implies {
            &&& forall|m: (nat, nat, nat)| #[trigger] q(m) ==> cl(comp(m, k), comp(c, k)) <= comp(shift(o, d, c)->Some_0, k)
            &&& exists|m: (nat, nat, nat)| #[trigger] q(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(shift(o, d, c)->Some_0, k)
        } by {
            assert(exists|m: (nat, nat, nat)| #[trigger] p(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k));
            let ma = choose|m: (nat, nat, nat)| #[trigger] p(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k);
            let mq = (ma.0 + 1, ma.1 + 1, ma.2 + d);
            assert(q(mq));
            assert(cl(comp(mq, k), comp(c, k)) == comp(shift(o, d, c)->Some_0, k));
            assert forall|m: (nat, nat, nat)| #[trigger] q(m) implies cl(comp(m, k), comp(c, k)) <= comp(shift(o, d, c)->Some_0, k) by {
                let mm = choose|mm: (nat, nat, nat)| #[trigger] p(mm) && m == (mm.0 + 1, mm.1 + 1, mm.2 + d);
                assert(cl(comp(mm, k), comp(c, k)) <= comp(o->Some_0, k));
            }
        }
    }
}

/// The summary of either of two predicates is the larger of theirs.
pub proof fn lemma_either(p: spec_fn((nat, nat, nat)) -> bool, q: spec_fn((nat, nat, nat)) -> bool, op: Option<(nat, nat, nat)>, oq: Option<(nat, nat, nat)>, c: (nat, nat, nat))
    requires
        summ_ok(p, op, c),
        summ_ok(q, oq, c),
    ensures
        summ_ok(either(p, q), maxo(op, oq), c),
{
    let e = either(p, q);
    let o = maxo(op, oq);
    if op is None && oq is None {
        assert forall|m: (nat, nat, nat)| !#[trigger] e(m) by {
            assert(!p(m) && !q(m));
        }
    } else {
        if op is Some {
            let m0 = choose|m: (nat, nat, nat)| #[trigger] p(m);
            assert(e(m0));
        } else {
            let m0 = choose|m: (nat, nat, nat)| #[trigger] q(m);
            assert(e(m0));
        }
        assert forall|k: int| 0 <= k < 3 implies {
            &&& forall|m: (nat, nat, nat)| #[trigger] e(m) ==> cl(comp(m, k), comp(c, k)) <= comp(o->Some_0, k)
            &&& exists|m: (nat, nat, nat)| #[trigger] e(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k)
        } by {
            if op is Some {
                assert(exists|m: (nat, nat, nat)| #[trigger] p(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(op->Some_0, k));
                assert(forall|m: (nat, nat, nat)| #[trigger] p(m) ==> cl(comp(m, k), comp(c, k)) <= comp(op->Some_0, k));
            }
            if oq is Some {
                assert(exists|m: (nat, nat, nat)| #[trigger] q(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(oq->Some_0, k));
                assert(forall|m: (nat, nat, nat)| #[trigger] q(m) ==> cl(comp(m, k), comp(c, k)) <= comp(oq->Some_0, k));
            }
            let pick_p = op is Some && (oq is None || comp(op->Some_0, k) >= comp(oq->Some_0, k));
            if pick_p {
                let ma = choose|m: (nat, nat, nat)| #[trigger] p(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(op->Some_0, k);
                assert(e(ma));
                assert(cl(comp(ma, k), comp(c, k)) == comp(o->Some_0, k));
            } else {
                let ma = choose|m: (nat, nat, nat)| #[trigger] q(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(oq->Some_0, k);
                assert(e(ma));
                assert(cl(comp(ma, k), comp(c, k)) == comp(o->Some_0, k));
            }
        }
    }
}

/// Two predicates that hold of the same measures have the same summaries.
pub proof fn lemma_summ_ext(p: spec_fn((nat, nat, nat)) -> bool, q: spec_fn((nat, nat, nat)) -> bool, o: Option<(nat, nat, nat)>, c: (nat, nat, nat))
    requires
        summ_ok(p, o, c),
        forall|m: (nat, nat, nat)| #[trigger] p(m) <==> #[trigger] q(m),
    ensures
        summ_ok(q, o, c),
{
    assert(p == q) by {
        assert(forall|m: (nat, nat, nat)| #[trigger] p(m) == q(m));
    }
}

/// The summary of one replacement text: the references at the nodes `ixk` (if it has a trace
/// in the context), shifted by its length `d`.
pub open spec fn choice_summ(sm: Seq<Option<(nat, nat, nat)>>, ixk: Option<Vec<usize>>, d: nat, c: (nat, nat, nat)) -> Option<(nat, nat, nat)> {
    match ixk {
        None => None,
        Some(v) => shift(seq_summ(sm, v@, c), d, c),
    }
}

/// The largest summary over the first `kk` replacement texts of `n`.
pub open spec fn best_upto(
    sm: Seq<Option<(nat, nat, nat)>>,
    n: Seq<u32>,
    names: Seq<Vec<u32>>,
    rts: Seq<Vec<u32>>,
    ix: Seq<Option<Vec<usize>>>,
    c: (nat, nat, nat),
    kk: int,
) -> Option<(nat, nat, nat)>
    decreases kk,
{
    if kk <= 0 {
        None
    } else {
        maxo(
            best_upto(sm, n, names, rts, ix, c, kk - 1),
            if names[kk - 1]@ == n {
                choice_summ(sm, ix[kk - 1], rts[kk - 1]@.len(), c)
            } else {
                None
            },
        )
    }
}

/// The summary of the reference `n` after one more unit of fuel: over its replacement texts if
/// it is an internal entity, else `(0, 0, 0)` (`measure_with`).
pub open spec fn node_next(
    sm: Seq<Option<(nat, nat, nat)>>,
    n: Seq<u32>,
    names: Seq<Vec<u32>>,
    rts: Seq<Vec<u32>>,
    ix: Seq<Option<Vec<usize>>>,
    c: (nat, nat, nat),
) -> Option<(nat, nat, nat)> {
    if exists|k: int| 0 <= k < names.len() && #[trigger] names[k]@ == n {
        best_upto(sm, n, names, rts, ix, c, names.len() as int)
    } else {
        Some((0nat, 0nat, 0nat))
    }
}

/// `ix[k]` lists, for each reference of the trace `rf[k]` of the `k`-th replacement text, a
/// node holding it.
pub open spec fn ix_ok(ix: Seq<Option<Vec<usize>>>, rf: Seq<Option<Trace>>, nv: Seq<RefT>) -> bool {
    &&& ix.len() == rf.len()
    &&& forall|k: int| 0 <= k < ix.len() ==> (#[trigger] ix[k] is Some <==> rf[k] is Some)
    &&& forall|k: int|
        0 <= k < ix.len() && #[trigger] ix[k] is Some ==> ix[k]->Some_0@.len() == out(rf[k]).len() && forall|t: int|
            0 <= t < ix[k]->Some_0@.len() ==> (#[trigger] ix[k]->Some_0@[t] as int) < nv.len() && nv[ix[k]->Some_0@[t] as int] == out(rf[k])[t]
}

/// The measures of the first `kk` replacement texts of `n` in context `a`, as `measure_with`
/// relates them.
pub open spec fn upto_rel(
    inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool,
    n: Seq<u32>,
    names: Seq<Vec<u32>>,
    rts: Seq<Vec<u32>>,
    rf: Seq<Option<Trace>>,
    kk: int,
) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)|
        exists|k: int|
            0 <= k < kk && names[k]@ == n && rf[k] is Some && #[trigger] shifted(of_refs(inner, out(rf[k])), rts[k]@.len())(m)
}

proof fn lemma_best_upto(
    inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool,
    sm: Seq<Option<(nat, nat, nat)>>,
    nv: Seq<RefT>,
    n: Seq<u32>,
    names: Seq<Vec<u32>>,
    rts: Seq<Vec<u32>>,
    rf: Seq<Option<Trace>>,
    ix: Seq<Option<Vec<usize>>>,
    c: (nat, nat, nat),
    kk: int,
)
    requires
        0 <= kk <= names.len(),
        names.len() == rts.len(),
        ix_ok(ix, rf, nv),
        ix.len() == names.len(),
        nv.len() == sm.len(),
        forall|k: int, t: int|
            0 <= k < names.len() && names[k]@ == n && ix[k] is Some && 0 <= t < ix[k]->Some_0@.len() ==> summ_ok(
                at_ref(inner, nv[#[trigger] ix[k]->Some_0@[t] as int]),
                sm[ix[k]->Some_0@[t] as int],
                c,
            ),
    ensures
        summ_ok(upto_rel(inner, n, names, rts, rf, kk), best_upto(sm, n, names, rts, ix, c, kk), c),
    decreases kk,
{
    let p = upto_rel(inner, n, names, rts, rf, kk);
    if kk == 0 {
        assert forall|m: (nat, nat, nat)| !#[trigger] p(m) by {}
    } else {
        let k = kk - 1;
        lemma_best_upto(inner, sm, nv, n, names, rts, rf, ix, c, k);
        let prev = upto_rel(inner, n, names, rts, rf, k);
        let d = rts[k]@.len();
        let q: spec_fn((nat, nat, nat)) -> bool = if names[k]@ == n && rf[k] is Some {
            shifted(of_refs(inner, out(rf[k])), d)
        } else {
            |m: (nat, nat, nat)| false
        };
        let oq = if names[k]@ == n {
            choice_summ(sm, ix[k], d, c)
        } else {
            None
        };
        if names[k]@ == n && rf[k] is Some {
            let idx = ix[k]->Some_0@;
            let ns = out(rf[k]);
            assert forall|t: int| 0 <= t < idx.len() implies summ_ok(at_ref(inner, ns[t]), #[trigger] sm[idx[t] as int], c) by {
                assert(nv[idx[t] as int] == ns[t]);
            }
            assert forall|t: int| 0 <= t < idx.len() implies (#[trigger] idx[t] as int) < sm.len() by {}
            lemma_seq_summ(inner, sm, idx, ns, c);
            lemma_shift(of_refs(inner, ns), seq_summ(sm, idx, c), d, c);
            assert(q == shifted(of_refs(inner, out(rf[k])), d));
            assert(oq == shift(seq_summ(sm, idx, c), d, c));
        } else {
            assert forall|m: (nat, nat, nat)| !#[trigger] q(m) by {}
            assert(oq is None);
        }
        assert(summ_ok(q, oq, c));
        lemma_either(prev, q, best_upto(sm, n, names, rts, ix, c, k), oq, c);
        assert forall|m: (nat, nat, nat)| #[trigger] either(prev, q)(m) <==> #[trigger] p(m) by {
            if p(m) {
                let k2 = choose|k2: int|
                    0 <= k2 < kk && names[k2]@ == n && rf[k2] is Some && #[trigger] shifted(of_refs(inner, out(rf[k2])), rts[k2]@.len())(m);
                if k2 < k {
                    assert(prev(m));
                } else {
                    assert(q(m));
                }
            }
            if prev(m) {
                let k2 = choose|k2: int|
                    0 <= k2 < k && names[k2]@ == n && rf[k2] is Some && #[trigger] shifted(of_refs(inner, out(rf[k2])), rts[k2]@.len())(m);
                assert(p(m));
            }
            if q(m) && !prev(m) {
                assert(names[k]@ == n && rf[k] is Some);
                assert(shifted(of_refs(inner, out(rf[k])), rts[k]@.len())(m));
                assert(p(m));
            }
        }
        lemma_summ_ext(either(prev, q), p, maxo(best_upto(sm, n, names, rts, ix, c, k), oq), c);
    }
}

/// **One more unit of fuel at one node**: from summaries of `inner` at the nodes its
/// replacement texts reference, `node_next` summarizes `measure_with(x, inner)` at `(a, n)`.
pub proof fn lemma_node_next(
    x: Seq<u32>,
    inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool,
    sm: Seq<Option<(nat, nat, nat)>>,
    nv: Seq<RefT>,
    a: bool,
    n: Seq<u32>,
    names: Seq<Vec<u32>>,
    rts: Seq<Vec<u32>>,
    rf: Seq<Option<Trace>>,
    ix: Seq<Option<Vec<usize>>>,
    c: (nat, nat, nat),
)
    requires
        rt_table(x, names, rts),
        refs_table(rts, a, rf),
        ix_ok(ix, rf, nv),
        nv.len() == sm.len(),
        forall|k: int, t: int|
            0 <= k < names.len() && names[k]@ == n && ix[k] is Some && 0 <= t < ix[k]->Some_0@.len() ==> summ_ok(
                at_ref(inner, nv[#[trigger] ix[k]->Some_0@[t] as int]),
                sm[ix[k]->Some_0@[t] as int],
                c,
            ),
    ensures
        summ_ok(at_ref(measure_with(x, inner), (a, n)), node_next(sm, n, names, rts, ix, c), c),
{
    let p = at_ref(measure_with(x, inner), (a, n));
    let o = node_next(sm, n, names, rts, ix, c);
    if exists|k: int| 0 <= k < names.len() && #[trigger] names[k]@ == n {
        let k0 = choose|k: int| 0 <= k < names.len() && #[trigger] names[k]@ == n;
        assert(rt_of(x, n, rts[k0]@));
        lemma_best_upto(inner, sm, nv, n, names, rts, rf, ix, c, names.len() as int);
        let q = upto_rel(inner, n, names, rts, rf, names.len() as int);
        assert forall|m: (nat, nat, nat)| #[trigger] q(m) <==> #[trigger] p(m) by {
            if q(m) {
                let k = choose|k: int|
                    0 <= k < names.len() && names[k]@ == n && rf[k] is Some && #[trigger] shifted(of_refs(inner, out(rf[k])), rts[k]@.len())(m);
                let mm = choose|mm: (nat, nat, nat)| #[trigger] of_refs(inner, out(rf[k]))(mm) && m == (mm.0 + 1, mm.1 + 1, mm.2 + rts[k]@.len());
                assert(rt_of(x, n, rts[k]@));
                assert(rt_refs(a, rts[k]@, out(rf[k])));
                assert(measures_of(inner, out(rf[k]), mm));
                assert(measure_with(x, inner)(a, n, m));
            }
            if p(m) {
                let (r, ns, mm) = choose|r: Seq<u32>, ns: Seq<(bool, Seq<u32>)>, mm: (nat, nat, nat)|
                    rt_of(x, n, r) && rt_refs(a, r, ns) && measures_of(inner, ns, mm) && m == (mm.0 + 1, mm.1 + 1, mm.2 + r.len());
                let k = choose|k: int| 0 <= k < names.len() && names[k]@ == n && rts[k]@ == r;
                assert(rt_refs(a, rts[k]@, ns));
                assert(rf[k] is Some && out(rf[k]) == ns);
                assert(of_refs(inner, out(rf[k]))(mm));
                assert(shifted(of_refs(inner, out(rf[k])), rts[k]@.len())(m));
            }
        }
        lemma_summ_ext(q, p, o, c);
    } else {
        assert forall|r: Seq<u32>| !rt_of(x, n, r) by {
            if rt_of(x, n, r) {
                let k = choose|k: int| 0 <= k < names.len() && names[k]@ == n && rts[k]@ == r;
                assert(names[k]@ == n);
            }
        }
        assert forall|m: (nat, nat, nat)| #[trigger] p(m) <==> m == (0nat, 0nat, 0nat) by {}
        assert(p((0nat, 0nat, 0nat)));
        assert forall|k: int| 0 <= k < 3 implies {
            &&& forall|m: (nat, nat, nat)| #[trigger] p(m) ==> cl(comp(m, k), comp(c, k)) <= comp(o->Some_0, k)
            &&& exists|m: (nat, nat, nat)| #[trigger] p(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k)
        } by {
            assert(cl(comp((0nat, 0nat, 0nat), k), comp(c, k)) == comp(o->Some_0, k));
        }
    }
}

// --- The marked nodes ---------------------------------------------------------------------------

/// The marks of a search are closed under the edges of the graph.
pub proof fn lemma_marks_closed(g: Seq<Vec<usize>>, starts: Seq<usize>, mk: Seq<bool>, v: int, w: int)
    requires
        graph_ok(g),
        mk.len() == g.len(),
        forall|u: int| 0 <= u < g.len() ==> (mk[u] <==> reach_from(g, starts, u)),
        0 <= v < g.len(),
        mk[v],
        edge(g, v, w),
    ensures
        0 <= w < g.len() && mk[w],
{
    let t = choose|t: int| 0 <= t < g[v]@.len() && #[trigger] g[v]@[t] as int == w;
    assert((g[v]@[t] as int) < g.len());
    let i = choose|i: int| 0 <= i < starts.len() && (starts[i] as int == v || exists|k: int| #[trigger] ipath(g, starts[i] as int, v, k));
    if starts[i] as int == v {
        assert(ipath(g, starts[i] as int, w, 1));
    } else {
        let k = choose|k: int| #[trigger] ipath(g, starts[i] as int, v, k);
        lemma_ipath_snoc(g, starts[i] as int, v, w, k);
    }
    assert(reach_from(g, starts, w));
}

/// The index table of context `a`.
pub open spec fn ctx_ix(ic: Seq<Option<Vec<usize>>>, ia: Seq<Option<Vec<usize>>>, a: bool) -> Seq<Option<Vec<usize>>> {
    if a {
        ia
    } else {
        ic
    }
}

/// The nodes the replacement texts of a marked node reference are marked.
pub open spec fn ix_closed(mk: Seq<bool>, nv: Seq<RefT>, names: Seq<Vec<u32>>, ic: Seq<Option<Vec<usize>>>, ia: Seq<Option<Vec<usize>>>) -> bool {
    forall|v: int, k: int, t: int|
        0 <= v < nv.len() && mk[v] && 0 <= k < names.len() && names[k]@ == nv[v].1 && ctx_ix(ic, ia, nv[v].0)[k] is Some && 0 <= t
            < ctx_ix(ic, ia, nv[v].0)[k]->Some_0@.len() ==> mk[#[trigger] ctx_ix(ic, ia, nv[v].0)[k]->Some_0@[t] as int]
}

/// The index tables of a marked graph are closed.
pub proof fn lemma_ix_closed(
    x: Seq<u32>,
    nv: Seq<RefT>,
    g: Seq<Vec<usize>>,
    starts: Seq<usize>,
    mk: Seq<bool>,
    names: Seq<Vec<u32>>,
    rts: Seq<Vec<u32>>,
    rc: Seq<Option<Trace>>,
    ra: Seq<Option<Trace>>,
    ic: Seq<Option<Vec<usize>>>,
    ia: Seq<Option<Vec<usize>>>,
)
    requires
        graph_of(x, nv, g),
        distinct(nv),
        tables_ok(x, names, rts, rc, ra),
        ix_ok(ic, rc, nv),
        ix_ok(ia, ra, nv),
        mk.len() == g.len(),
        forall|u: int| 0 <= u < g.len() ==> (mk[u] <==> reach_from(g, starts, u)),
    ensures
        ix_closed(mk, nv, names, ic, ia),
{
    assert forall|v: int, k: int, t: int|
        0 <= v < nv.len() && mk[v] && 0 <= k < names.len() && names[k]@ == nv[v].1 && ctx_ix(ic, ia, nv[v].0)[k] is Some && 0 <= t
            < ctx_ix(ic, ia, nv[v].0)[k]->Some_0@.len() implies mk[#[trigger] ctx_ix(ic, ia, nv[v].0)[k]->Some_0@[t] as int] by {
        let a = nv[v].0;
        let n = nv[v].1;
        let rf = if a { ra } else { rc };
        let ix = ctx_ix(ic, ia, a);
        let i = ix[k]->Some_0@[t] as int;
        let e = out(rf[k])[t];
        assert(nv[i] == e);
        assert(kedge(names, rf, n, e.0, e.1));
        lemma_kedge(x, names, rts, a, rf, n, e.0, e.1);
        assert(ref_edge(x, nv[v].0, nv[v].1, e.0, e.1));
        let w = choose|w: int| edge(g, v, w) && nv[w] == (e.0, e.1);
        lemma_marks_closed(g, starts, mk, v, w);
        assert(nv[w] == nv[i]);
    }
}

// --- Rounds -------------------------------------------------------------------------------------

/// `sm` summarizes `inner` at every marked node.
pub open spec fn desc_m(inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool, sm: Seq<Option<(nat, nat, nat)>>, mk: Seq<bool>, nv: Seq<RefT>, c: (nat, nat, nat)) -> bool {
    &&& sm.len() == nv.len()
    &&& mk.len() == nv.len()
    &&& forall|v: int| 0 <= v < nv.len() && mk[v] ==> summ_ok(at_ref(inner, nv[v]), #[trigger] sm[v], c)
}

/// One round: the next summary of every marked node, `None` elsewhere.
pub open spec fn round_spec(
    sm: Seq<Option<(nat, nat, nat)>>,
    mk: Seq<bool>,
    nv: Seq<RefT>,
    names: Seq<Vec<u32>>,
    rts: Seq<Vec<u32>>,
    ic: Seq<Option<Vec<usize>>>,
    ia: Seq<Option<Vec<usize>>>,
    c: (nat, nat, nat),
) -> Seq<Option<(nat, nat, nat)>> {
    Seq::new(nv.len(), |v: int| if mk[v] { node_next(sm, nv[v].1, names, rts, ctx_ix(ic, ia, nv[v].0), c) } else { None })
}

/// **A round adds one unit of fuel**: from summaries of `inner`, `round_spec` gives those of
/// `measure_with(x, inner)`.
pub proof fn lemma_round(
    x: Seq<u32>,
    inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool,
    sm: Seq<Option<(nat, nat, nat)>>,
    mk: Seq<bool>,
    nv: Seq<RefT>,
    names: Seq<Vec<u32>>,
    rts: Seq<Vec<u32>>,
    rc: Seq<Option<Trace>>,
    ra: Seq<Option<Trace>>,
    ic: Seq<Option<Vec<usize>>>,
    ia: Seq<Option<Vec<usize>>>,
    c: (nat, nat, nat),
)
    requires
        desc_m(inner, sm, mk, nv, c),
        tables_ok(x, names, rts, rc, ra),
        ix_ok(ic, rc, nv),
        ix_ok(ia, ra, nv),
        ix_closed(mk, nv, names, ic, ia),
    ensures
        desc_m(measure_with(x, inner), round_spec(sm, mk, nv, names, rts, ic, ia, c), mk, nv, c),
{
    let r = round_spec(sm, mk, nv, names, rts, ic, ia, c);
    assert forall|v: int| 0 <= v < nv.len() && mk[v] implies summ_ok(at_ref(measure_with(x, inner), nv[v]), #[trigger] r[v], c) by {
        let a = nv[v].0;
        let n = nv[v].1;
        let ix = ctx_ix(ic, ia, a);
        let rf = if a { ra } else { rc };
        assert(refs_table(rts, a, rf));
        assert(ix_ok(ix, rf, nv));
        assert forall|k: int, t: int|
            0 <= k < names.len() && names[k]@ == n && ix[k] is Some && 0 <= t < ix[k]->Some_0@.len() implies summ_ok(
                at_ref(inner, nv[#[trigger] ix[k]->Some_0@[t] as int]),
                sm[ix[k]->Some_0@[t] as int],
                c,
            ) by {
            assert(mk[ctx_ix(ic, ia, nv[v].0)[k]->Some_0@[t] as int]);
            assert((ix[k]->Some_0@[t] as int) < nv.len());
        }
        lemma_node_next(x, inner, sm, nv, a, n, names, rts, rf, ix, c);
        assert(nv[v] == (a, n));
    }
}

/// `o` is within the caps `c`.
pub open spec fn le_c(o: Option<(nat, nat, nat)>, c: (nat, nat, nat)) -> bool {
    o is Some ==> o->Some_0.0 <= c.0 && o->Some_0.1 <= c.1 && o->Some_0.2 <= c.2
}

/// Every summary in `sm` is within the caps.
pub open spec fn all_le_c(sm: Seq<Option<(nat, nat, nat)>>, c: (nat, nat, nat)) -> bool {
    forall|v: int| 0 <= v < sm.len() ==> le_c(#[trigger] sm[v], c)
}

proof fn lemma_seq_summ_le(sm: Seq<Option<(nat, nat, nat)>>, idxs: Seq<usize>, c: (nat, nat, nat))
    requires
        all_le_c(sm, c),
        forall|t: int| 0 <= t < idxs.len() ==> (#[trigger] idxs[t] as int) < sm.len(),
    ensures
        le_c(seq_summ(sm, idxs, c), c),
    decreases idxs.len(),
{
    if idxs.len() > 0 {
        let ir = idxs.subrange(1, idxs.len() as int);
        assert forall|t: int| 0 <= t < ir.len() implies (#[trigger] ir[t] as int) < sm.len() by {
            assert(ir[t] == idxs[t + 1]);
        }
        lemma_seq_summ_le(sm, ir, c);
        assert(le_c(sm[idxs[0] as int], c));
    }
}

proof fn lemma_best_upto_le(sm: Seq<Option<(nat, nat, nat)>>, n: Seq<u32>, names: Seq<Vec<u32>>, rts: Seq<Vec<u32>>, ix: Seq<Option<Vec<usize>>>, c: (nat, nat, nat), kk: int)
    requires
        all_le_c(sm, c),
        0 <= kk <= names.len(),
        ix.len() == names.len(),
        forall|k: int, t: int| 0 <= k < ix.len() && ix[k] is Some && 0 <= t < ix[k]->Some_0@.len() ==> (#[trigger] ix[k]->Some_0@[t] as int) < sm.len(),
    ensures
        le_c(best_upto(sm, n, names, rts, ix, c, kk), c),
    decreases kk,
{
    if kk > 0 {
        lemma_best_upto_le(sm, n, names, rts, ix, c, kk - 1);
        let k = kk - 1;
        if ix[k] is Some {
            let idx = ix[k]->Some_0@;
            assert forall|t: int| 0 <= t < idx.len() implies (#[trigger] idx[t] as int) < sm.len() by {
                assert(ix[k]->Some_0@[t] == idx[t]);
            }
            lemma_seq_summ_le(sm, idx, c);
        }
    }
}

/// A round keeps the summaries within the caps.
pub proof fn lemma_round_le(
    sm: Seq<Option<(nat, nat, nat)>>,
    mk: Seq<bool>,
    nv: Seq<RefT>,
    names: Seq<Vec<u32>>,
    rts: Seq<Vec<u32>>,
    rc: Seq<Option<Trace>>,
    ra: Seq<Option<Trace>>,
    ic: Seq<Option<Vec<usize>>>,
    ia: Seq<Option<Vec<usize>>>,
    c: (nat, nat, nat),
)
    requires
        all_le_c(sm, c),
        sm.len() == nv.len(),
        mk.len() == nv.len(),
        ic.len() == names.len(),
        ia.len() == names.len(),
        ix_ok(ic, rc, nv),
        ix_ok(ia, ra, nv),
    ensures
        all_le_c(round_spec(sm, mk, nv, names, rts, ic, ia, c), c),
{
    let r = round_spec(sm, mk, nv, names, rts, ic, ia, c);
    assert forall|v: int| 0 <= v < r.len() implies le_c(#[trigger] r[v], c) by {
        if mk[v] {
            let ix = ctx_ix(ic, ia, nv[v].0);
            let rf = if nv[v].0 { ra } else { rc };
            assert(ix_ok(ix, rf, nv));
            assert forall|k: int, t: int| 0 <= k < ix.len() && ix[k] is Some && 0 <= t < ix[k]->Some_0@.len() implies (#[trigger] ix[k]->Some_0@[t] as int) < sm.len() by {}
            lemma_best_upto_le(sm, nv[v].1, names, rts, ix, c, names.len() as int);
        }
    }
}

// --- Executable rounds ---------------------------------------------------------------------------

/// A summary, executable: capped components fit in `u128`.
pub type Sx = Option<(u128, u128, u128)>;

/// The spec view of an executable summary.
pub open spec fn sv(o: Sx) -> Option<(nat, nat, nat)> {
    match o {
        None => None,
        Some(t) => Some((t.0 as nat, t.1 as nat, t.2 as nat)),
    }
}

/// The spec view of executable summaries.
pub open spec fn svs(sm: Seq<Sx>) -> Seq<Option<(nat, nat, nat)>> {
    sm.map_values(|o: Sx| sv(o))
}

/// The spec view of executable caps.
pub open spec fn cv(c: (u128, u128, u128)) -> (nat, nat, nat) {
    (c.0 as nat, c.1 as nat, c.2 as nat)
}

/// Caps that keep sums of two capped values, plus a length, within `u128`.
pub open spec fn caps_ok(c: (u128, u128, u128)) -> bool {
    c.0 <= 0x1_0000_0000_0000_0000 && c.1 <= 0x1_0000_0000_0000_0000 && c.2 <= 0x1_0000_0000_0000_0000
}

fn cl_x(v: u128, c: u128) -> (r: u128)
    ensures
        r as nat == cl(v as nat, c as nat),
{
    if v < c {
        v
    } else {
        c
    }
}

fn join_x(a: (u128, u128, u128), b: (u128, u128, u128), c: (u128, u128, u128)) -> (r: (u128, u128, u128))
    requires
        caps_ok(c),
        le_c(sv(Some(a)), cv(c)),
        le_c(sv(Some(b)), cv(c)),
    ensures
        sv(Some(r)) == Some(join(sv(Some(a))->Some_0, sv(Some(b))->Some_0, cv(c))),
{
    let d = if a.0 >= b.0 {
        a.0
    } else {
        b.0
    };
    (d, cl_x(a.1 + b.1, c.1), cl_x(a.2 + b.2, c.2))
}

/// Executable `seq_summ`, from the last reference back.
fn seq_summ_x(sm: &[Sx], idx: &[usize], c: (u128, u128, u128)) -> (r: Sx)
    requires
        caps_ok(c),
        all_le_c(svs(sm@), cv(c)),
        forall|t: int| 0 <= t < idx@.len() ==> (#[trigger] idx@[t] as int) < sm@.len(),
    ensures
        sv(r) == seq_summ(svs(sm@), idx@, cv(c)),
{
    let mut acc: Sx = Some((0, 0, 0));
    let mut t = idx.len();
    proof {
        assert(idx@.subrange(t as int, idx@.len() as int) =~= Seq::<usize>::empty());
    }
    while t > 0
        invariant
            caps_ok(c),
            all_le_c(svs(sm@), cv(c)),
            forall|t: int| 0 <= t < idx@.len() ==> (#[trigger] idx@[t] as int) < sm@.len(),
            t <= idx@.len(),
            sv(acc) == seq_summ(svs(sm@), idx@.subrange(t as int, idx@.len() as int), cv(c)),
        decreases t,
    {
        let i = idx[t - 1];
        let ghost tail = idx@.subrange(t as int, idx@.len() as int);
        let ghost here = idx@.subrange(t - 1, idx@.len() as int);
        proof {
            assert(here.subrange(1, here.len() as int) =~= tail);
            assert(here[0] == i);
            let ir = tail;
            assert forall|q: int| 0 <= q < ir.len() implies (#[trigger] ir[q] as int) < sm@.len() by {
                assert(ir[q] == idx@[t + q]);
            }
            lemma_seq_summ_le(svs(sm@), ir, cv(c));
            assert(le_c(svs(sm@)[i as int], cv(c)));
        }
        acc = match (sm[i], acc) {
            (Some(a), Some(b)) => Some(join_x(a, b, c)),
            _ => None,
        };
        t -= 1;
    }
    proof {
        assert(idx@.subrange(0, idx@.len() as int) =~= idx@);
    }
    acc
}

fn maxo_x(p: Sx, q: Sx) -> (r: Sx)
    ensures
        sv(r) == maxo(sv(p), sv(q)),
{
    match (p, q) {
        (None, _) => q,
        (_, None) => p,
        (Some(a), Some(b)) => Some(
            (if a.0 >= b.0 { a.0 } else { b.0 }, if a.1 >= b.1 { a.1 } else { b.1 }, if a.2 >= b.2 { a.2 } else { b.2 }),
        ),
    }
}

/// Executable `node_next`.
fn node_next_x(sm: &[Sx], n: &[u32], names: &[Vec<u32>], rts: &[Vec<u32>], ix: &[Option<Vec<usize>>], c: (u128, u128, u128)) -> (r: Sx)
    requires
        caps_ok(c),
        all_le_c(svs(sm@), cv(c)),
        ix@.len() == names@.len(),
        rts@.len() == names@.len(),
        forall|k: int, t: int| 0 <= k < ix@.len() && ix@[k] is Some && 0 <= t < ix@[k]->Some_0@.len() ==> (#[trigger] ix@[k]->Some_0@[t] as int) < sm@.len(),
    ensures
        sv(r) == node_next(svs(sm@), n@, names@, rts@, ix@, cv(c)),
{
    let mut acc: Sx = None;
    let mut found = false;
    let mut k: usize = 0;
    while k < names.len()
        invariant
            caps_ok(c),
            all_le_c(svs(sm@), cv(c)),
            ix@.len() == names@.len(),
            rts@.len() == names@.len(),
            forall|k: int, t: int| 0 <= k < ix@.len() && ix@[k] is Some && 0 <= t < ix@[k]->Some_0@.len() ==> (#[trigger] ix@[k]->Some_0@[t] as int) < sm@.len(),
            k <= names@.len(),
            sv(acc) == best_upto(svs(sm@), n@, names@, rts@, ix@, cv(c), k as int),
            found == exists|k2: int| 0 <= k2 < k && #[trigger] names@[k2]@ == n@,
        decreases names@.len() - k,
    {
        let ghost acc0 = sv(acc);
        if seq_eq(names[k].as_slice(), n) {
            let cand = match &ix[k] {
                None => None,
                Some(v) => {
                    proof {
                        assert forall|t: int| 0 <= t < v@.len() implies (#[trigger] v@[t] as int) < sm@.len() by {
                            assert(ix@[k as int]->Some_0@[t] == v@[t]);
                        }
                    }
                    match seq_summ_x(sm, v.as_slice(), c) {
                        None => None,
                        Some(t) => {
                            proof {
                                assert forall|q: int| 0 <= q < v@.len() implies (#[trigger] v@[q] as int) < sm@.len() by {
                                    assert(ix@[k as int]->Some_0@[q] == v@[q]);
                                }
                                lemma_seq_summ_le(svs(sm@), v@, cv(c));
                            }
                            let d = rts[k].len() as u128;
                            Some((cl_x(t.0 + 1, c.0), cl_x(t.1 + 1, c.1), cl_x(t.2 + d, c.2)))
                        },
                    }
                },
            };
            proof {
                assert(sv(cand) == choice_summ(svs(sm@), ix@[k as int], rts@[k as int]@.len(), cv(c)));
            }
            acc = maxo_x(acc, cand);
            found = true;
        }
        proof {
            assert(sv(acc) == best_upto(svs(sm@), n@, names@, rts@, ix@, cv(c), k + 1));
        }
        k += 1;
    }
    if found {
        acc
    } else {
        Some((0, 0, 0))
    }
}

/// Executable `round_spec`.
#[allow(clippy::too_many_arguments)]
fn round_x(
    sm: &[Sx],
    mk: &[bool],
    nodes: &[(bool, Vec<u32>)],
    names: &[Vec<u32>],
    rts: &[Vec<u32>],
    ic: &[Option<Vec<usize>>],
    ia: &[Option<Vec<usize>>],
    c: (u128, u128, u128),
    Ghost(rc): Ghost<Seq<Option<Trace>>>,
    Ghost(ra): Ghost<Seq<Option<Trace>>>,
) -> (r: Vec<Sx>)
    requires
        caps_ok(c),
        all_le_c(svs(sm@), cv(c)),
        sm@.len() == nodes@.len(),
        mk@.len() == nodes@.len(),
        ic@.len() == names@.len(),
        ia@.len() == names@.len(),
        rts@.len() == names@.len(),
        ix_ok(ic@, rc, refs_view(nodes@)),
        ix_ok(ia@, ra, refs_view(nodes@)),
    ensures
        svs(r@) == round_spec(svs(sm@), mk@, refs_view(nodes@), names@, rts@, ic@, ia@, cv(c)),
{
    let mut r: Vec<Sx> = Vec::new();
    let mut v: usize = 0;
    let ghost want = round_spec(svs(sm@), mk@, refs_view(nodes@), names@, rts@, ic@, ia@, cv(c));
    while v < nodes.len()
        invariant
            caps_ok(c),
            all_le_c(svs(sm@), cv(c)),
            sm@.len() == nodes@.len(),
            mk@.len() == nodes@.len(),
            ic@.len() == names@.len(),
            ia@.len() == names@.len(),
            rts@.len() == names@.len(),
            ix_ok(ic@, rc, refs_view(nodes@)),
            ix_ok(ia@, ra, refs_view(nodes@)),
            want == round_spec(svs(sm@), mk@, refs_view(nodes@), names@, rts@, ic@, ia@, cv(c)),
            v <= nodes@.len(),
            r@.len() == v,
            forall|q: int| 0 <= q < v ==> sv(#[trigger] r@[q]) == want[q],
        decreases nodes@.len() - v,
    {
        let o = if mk[v] {
            let ix = if nodes[v].0 {
                ia
            } else {
                ic
            };
            proof {
                assert(ix@ == ctx_ix(ic@, ia@, refs_view(nodes@)[v as int].0));
                let rf = if nodes@[v as int].0 { ra } else { rc };
                assert(ix_ok(ix@, rf, refs_view(nodes@)));
                assert forall|k: int, t: int| 0 <= k < ix@.len() && ix@[k] is Some && 0 <= t < ix@[k]->Some_0@.len() implies (#[trigger] ix@[k]->Some_0@[t] as int) < sm@.len() by {}
            }
            node_next_x(sm, nodes[v].1.as_slice(), names, rts, ix, c)
        } else {
            None
        };
        r.push(o);
        proof {
            assert(r@[v as int] == o);
        }
        v += 1;
    }
    proof {
        assert(svs(r@) =~= want);
    }
    r
}

// --- Index tables ---------------------------------------------------------------------------------

/// Executable: for each trace in `rf`, the nodes holding its references.
pub fn index_table(nodes: &[(bool, Vec<u32>)], rf: &[Option<Trace>]) -> (ix: Vec<Option<Vec<usize>>>)
    requires
        forall|k: int, j: int| 0 <= k < rf@.len() && 0 <= j < out(rf@[k]).len() ==> in_nodes(refs_view(nodes@), #[trigger] out(rf@[k])[j]),
    ensures
        ix_ok(ix@, rf@, refs_view(nodes@)),
{
    let mut ix: Vec<Option<Vec<usize>>> = Vec::new();
    let mut k: usize = 0;
    while k < rf.len()
        invariant
            forall|k: int, j: int| 0 <= k < rf@.len() && 0 <= j < out(rf@[k]).len() ==> in_nodes(refs_view(nodes@), #[trigger] out(rf@[k])[j]),
            k <= rf@.len(),
            ix@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] ix@[k2] is Some <==> rf@[k2] is Some),
            forall|k2: int|
                0 <= k2 < k && #[trigger] ix@[k2] is Some ==> ix@[k2]->Some_0@.len() == out(rf@[k2]).len() && forall|t: int|
                    0 <= t < ix@[k2]->Some_0@.len() ==> (#[trigger] ix@[k2]->Some_0@[t] as int) < refs_view(nodes@).len() && refs_view(nodes@)[ix@[k2]->Some_0@[t] as int]
                        == out(rf@[k2])[t],
        decreases rf@.len() - k,
    {
        let e = match &rf[k] {
            None => None,
            Some(v) => {
                let mut l: Vec<usize> = Vec::new();
                let mut t: usize = 0;
                while t < v.len()
                    invariant
                        forall|k: int, j: int| 0 <= k < rf@.len() && 0 <= j < out(rf@[k]).len() ==> in_nodes(refs_view(nodes@), #[trigger] out(rf@[k])[j]),
                        k < rf@.len(),
                        rf@[k as int] == Some(*v),
                        out(rf@[k as int]) == refs_view(v@),
                        t <= v@.len(),
                        l@.len() == t,
                        forall|q: int| 0 <= q < t ==> (#[trigger] l@[q] as int) < refs_view(nodes@).len() && refs_view(nodes@)[l@[q] as int] == out(rf@[k as int])[q],
                    decreases v@.len() - t,
                {
                    proof {
                        assert(in_nodes(refs_view(nodes@), out(rf@[k as int])[t as int]));
                        assert(out(rf@[k as int])[t as int] == (v@[t as int].0, v@[t as int].1@));
                    }
                    let i = find_ref(nodes, v[t].0, v[t].1.as_slice()).unwrap();
                    l.push(i);
                    proof {
                        assert(l@[t as int] == i);
                    }
                    t += 1;
                }
                Some(l)
            },
        };
        ix.push(e);
        proof {
            assert(ix@[k as int] == e);
        }
        k += 1;
    }
    ix
}

// --- The fixpoint ---------------------------------------------------------------------------------

/// How much a summary holds.
pub open spec fn pot(o: Option<(nat, nat, nat)>) -> nat {
    match o {
        None => 0,
        Some(t) => 1 + t.0 + t.1 + t.2,
    }
}

/// The potential of a list of summaries.
pub open spec fn pot_sum(sm: Seq<Option<(nat, nat, nat)>>) -> nat
    decreases sm.len(),
{
    if sm.len() == 0 {
        0
    } else {
        pot_sum(sm.drop_last()) + pot(sm.last())
    }
}

/// `len` times `p`.
pub open spec fn bnd(len: nat, p: nat) -> nat
    decreases len,
{
    if len == 0 {
        0
    } else {
        bnd((len - 1) as nat, p) + p
    }
}

/// `o1` is at most `o2`: none, or both with every component at most.
pub open spec fn le_o(o1: Option<(nat, nat, nat)>, o2: Option<(nat, nat, nat)>) -> bool {
    o1 is None || (o2 is Some && o1->Some_0.0 <= o2->Some_0.0 && o1->Some_0.1 <= o2->Some_0.1 && o1->Some_0.2 <= o2->Some_0.2)
}

proof fn lemma_pot_bound(sm: Seq<Option<(nat, nat, nat)>>, c: (nat, nat, nat))
    requires
        all_le_c(sm, c),
    ensures
        pot_sum(sm) <= bnd(sm.len(), 1 + c.0 + c.1 + c.2),
    decreases sm.len(),
{
    if sm.len() > 0 {
        let d = sm.drop_last();
        assert forall|v: int| 0 <= v < d.len() implies le_c(#[trigger] d[v], c) by {
            assert(d[v] == sm[v]);
        }
        lemma_pot_bound(d, c);
        assert(le_c(sm[sm.len() - 1], c));
    }
}

proof fn lemma_pot_mono(s1: Seq<Option<(nat, nat, nat)>>, s2: Seq<Option<(nat, nat, nat)>>)
    requires
        s1.len() == s2.len(),
        forall|v: int| 0 <= v < s1.len() ==> le_o(#[trigger] s1[v], s2[v]),
    ensures
        pot_sum(s1) <= pot_sum(s2),
        s1 != s2 ==> pot_sum(s1) < pot_sum(s2),
    decreases s1.len(),
{
    if s1.len() == 0 {
        assert(s1 =~= s2);
    } else {
        let d1 = s1.drop_last();
        let d2 = s2.drop_last();
        assert forall|v: int| 0 <= v < d1.len() implies le_o(#[trigger] d1[v], d2[v]) by {
            assert(d1[v] == s1[v] && d2[v] == s2[v]);
        }
        lemma_pot_mono(d1, d2);
        let l = s1.len() - 1;
        assert(le_o(s1[l], s2[l]));
        assert(pot(s1[l]) <= pot(s2[l]));
        if s1[l] != s2[l] {
            if s1[l] is Some {
                let t1 = s1[l]->Some_0;
                let t2 = s2[l]->Some_0;
                assert(t1 != t2);
                assert(t1.0 != t2.0 || t1.1 != t2.1 || t1.2 != t2.2);
            }
            assert(pot(s1[l]) < pot(s2[l]));
        }
        if s1 != s2 {
            if d1 == d2 {
                assert(s1[l] != s2[l]) by {
                    if s1[l] == s2[l] {
                        assert(s1 =~= s2) by {
                            assert forall|v: int| 0 <= v < s1.len() implies s1[v] == s2[v] by {
                                if v < l {
                                    assert(d1[v] == d2[v]);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// Summaries at more fuel are at least those at less.
proof fn lemma_desc_mono(
    x: Seq<u32>,
    f: nat,
    s1: Seq<Option<(nat, nat, nat)>>,
    s2: Seq<Option<(nat, nat, nat)>>,
    mk: Seq<bool>,
    nv: Seq<RefT>,
    c: (nat, nat, nat),
)
    requires
        desc_m(measure_at(x, f), s1, mk, nv, c),
        desc_m(measure_at(x, f + 1), s2, mk, nv, c),
        forall|v: int| 0 <= v < nv.len() && !mk[v] ==> #[trigger] s1[v] is None,
    ensures
        forall|v: int| 0 <= v < s1.len() ==> le_o(#[trigger] s1[v], s2[v]),
{
    lemma_measure_at_mono(x, f, f + 1);
    assert forall|v: int| 0 <= v < s1.len() implies le_o(#[trigger] s1[v], s2[v]) by {
        if mk[v] && s1[v] is Some {
            let p1 = at_ref(measure_at(x, f), nv[v]);
            let p2 = at_ref(measure_at(x, f + 1), nv[v]);
            assert(summ_ok(p1, s1[v], c));
            assert(summ_ok(p2, s2[v], c));
            let m0 = choose|m: (nat, nat, nat)| #[trigger] p1(m);
            assert(p2(m0));
            assert forall|k: int| 0 <= k < 3 implies comp(s1[v]->Some_0, k) <= comp(s2[v]->Some_0, k) by {
                assert(exists|m: (nat, nat, nat)| #[trigger] p1(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(s1[v]->Some_0, k));
                let m = choose|m: (nat, nat, nat)| #[trigger] p1(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(s1[v]->Some_0, k);
                assert(p2(m));
                assert(forall|m: (nat, nat, nat)| #[trigger] p2(m) ==> cl(comp(m, k), comp(c, k)) <= comp(s2[v]->Some_0, k));
            }
            assert(comp(s1[v]->Some_0, 0) <= comp(s2[v]->Some_0, 0));
            assert(comp(s1[v]->Some_0, 1) <= comp(s2[v]->Some_0, 1));
            assert(comp(s1[v]->Some_0, 2) <= comp(s2[v]->Some_0, 2));
        }
    }
}

/// At a fixpoint of the rounds, the summaries hold for every larger fuel.
proof fn lemma_fixpoint(
    x: Seq<u32>,
    f: nat,
    g: nat,
    sm: Seq<Option<(nat, nat, nat)>>,
    mk: Seq<bool>,
    nv: Seq<RefT>,
    names: Seq<Vec<u32>>,
    rts: Seq<Vec<u32>>,
    rc: Seq<Option<Trace>>,
    ra: Seq<Option<Trace>>,
    ic: Seq<Option<Vec<usize>>>,
    ia: Seq<Option<Vec<usize>>>,
    c: (nat, nat, nat),
)
    requires
        f <= g,
        desc_m(measure_at(x, f), sm, mk, nv, c),
        round_spec(sm, mk, nv, names, rts, ic, ia, c) == sm,
        tables_ok(x, names, rts, rc, ra),
        ix_ok(ic, rc, nv),
        ix_ok(ia, ra, nv),
        ix_closed(mk, nv, names, ic, ia),
    ensures
        desc_m(measure_at(x, g), sm, mk, nv, c),
    decreases g - f,
{
    if f < g {
        lemma_round(x, measure_at(x, f), sm, mk, nv, names, rts, rc, ra, ic, ia, c);
        assert(measure_at(x, f + 1) == measure_with(x, measure_at(x, f)));
        lemma_fixpoint(x, f + 1, g, sm, mk, nv, names, rts, rc, ra, ic, ia, c);
    }
}

// --- One split ------------------------------------------------------------------------------------

/// The roots `ns` of one split, with the internal subset `x`, have a measure over the limit `l`
/// of the budget `b`, at some fuel.
#[verifier::opaque]
pub open spec fn split_exceeds(x: Seq<u32>, ns: Seq<RefT>, l: Limit, b: Budget) -> bool {
    exists|f: nat, m: (nat, nat, nat)| #[trigger] measures_of(measure_at(x, f), ns, m) && over(l, m, b)
}

/// The component the limit `l` bounds.
pub open spec fn limit_comp(l: Limit) -> int {
    match l {
        Limit::EntityExpansionDepth => 0,
        Limit::EntityExpansionCount => 1,
        Limit::EntityExpansionSize => 2,
    }
}

/// The caps of a budget: one more than each limit.
pub open spec fn caps_of(b: Budget) -> (nat, nat, nat) {
    (b.max_depth as nat + 1, b.max_count as nat + 1, b.max_size as nat + 1)
}

/// `over` on a capped component.
proof fn lemma_over_cl(l: Limit, m: (nat, nat, nat), b: Budget)
    ensures
        over(l, m, b) <==> cl(comp(m, limit_comp(l)), comp(caps_of(b), limit_comp(l))) > comp(caps_of(b), limit_comp(l)) - 1,
{
}

/// The summary of the roots decides each limit.
pub proof fn lemma_split_exceeds(x: Seq<u32>, ns: Seq<RefT>, f: nat, o: Option<(nat, nat, nat)>, b: Budget, l: Limit)
    requires
        forall|g: nat| g >= f ==> summ_ok(of_refs(#[trigger] measure_at(x, g), ns), o, caps_of(b)),
    ensures
        split_exceeds(x, ns, l, b) <==> (o is Some && comp(o->Some_0, limit_comp(l)) > comp(caps_of(b), limit_comp(l)) - 1),
{
    reveal(split_exceeds);
    let c = caps_of(b);
    let k = limit_comp(l);
    if split_exceeds(x, ns, l, b) {
        let (f2, m) = choose|f2: nat, m: (nat, nat, nat)| #[trigger] measures_of(measure_at(x, f2), ns, m) && over(l, m, b);
        let g = if f2 >= f { f2 } else { f };
        lemma_measure_at_mono(x, f2, g);
        lemma_measures_of_mono(measure_at(x, f2), measure_at(x, g), ns, m);
        assert(summ_ok(of_refs(measure_at(x, g), ns), o, c));
        assert(of_refs(measure_at(x, g), ns)(m));
        assert(o is Some);
        assert(forall|m: (nat, nat, nat)| #[trigger] of_refs(measure_at(x, g), ns)(m) ==> cl(comp(m, k), comp(c, k)) <= comp(o->Some_0, k));
        lemma_over_cl(l, m, b);
    }
    if o is Some && comp(o->Some_0, k) > comp(c, k) - 1 {
        assert(summ_ok(of_refs(measure_at(x, f), ns), o, c));
        assert(exists|m: (nat, nat, nat)| #[trigger] of_refs(measure_at(x, f), ns)(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k));
        let m = choose|m: (nat, nat, nat)| #[trigger] of_refs(measure_at(x, f), ns)(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k);
        lemma_over_cl(l, m, b);
        assert(measures_of(measure_at(x, f), ns, m) && over(l, m, b));
    }
}

/// Executable: whether two lists of summaries are the same.
fn same_x(p: &[Sx], q: &[Sx]) -> (r: bool)
    ensures
        r == (svs(p@) == svs(q@)),
{
    if p.len() != q.len() {
        proof {
            assert(svs(p@).len() != svs(q@).len());
        }
        return false;
    }
    let mut i: usize = 0;
    while i < p.len()
        invariant
            p@.len() == q@.len(),
            i <= p@.len(),
            forall|j: int| 0 <= j < i ==> sv(#[trigger] p@[j]) == sv(q@[j]),
        decreases p@.len() - i,
    {
        let eq = match (p[i], q[i]) {
            (None, None) => true,
            (Some(a), Some(b)) => a.0 == b.0 && a.1 == b.1 && a.2 == b.2,
            _ => false,
        };
        if !eq {
            proof {
                assert(svs(p@)[i as int] != svs(q@)[i as int]);
            }
            return false;
        }
        i += 1;
    }
    proof {
        assert(svs(p@) =~= svs(q@)) by {
            assert forall|j: int| 0 <= j < p@.len() implies svs(p@)[j] == svs(q@)[j] by {
                assert(sv(p@[j]) == sv(q@[j]));
            }
        }
    }
    true
}

/// The summary of the roots, at every fuel from the fixpoint's on.
proof fn lemma_roots(
    x: Seq<u32>,
    f: nat,
    sm: Seq<Option<(nat, nat, nat)>>,
    mk: Seq<bool>,
    nv: Seq<RefT>,
    names: Seq<Vec<u32>>,
    rts: Seq<Vec<u32>>,
    rc: Seq<Option<Trace>>,
    ra: Seq<Option<Trace>>,
    ic: Seq<Option<Vec<usize>>>,
    ia: Seq<Option<Vec<usize>>>,
    c: (nat, nat, nat),
    starts: Seq<usize>,
    ns: Seq<RefT>,
)
    requires
        desc_m(measure_at(x, f), sm, mk, nv, c),
        round_spec(sm, mk, nv, names, rts, ic, ia, c) == sm,
        tables_ok(x, names, rts, rc, ra),
        ix_ok(ic, rc, nv),
        ix_ok(ia, ra, nv),
        ix_closed(mk, nv, names, ic, ia),
        starts.len() == ns.len(),
        forall|i: int| 0 <= i < starts.len() ==> (#[trigger] starts[i] as int) < nv.len() && mk[starts[i] as int] && nv[starts[i] as int] == ns[i],
    ensures
        forall|g: nat| g >= f ==> summ_ok(of_refs(#[trigger] measure_at(x, g), ns), seq_summ(sm, starts, c), c),
{
    assert forall|g: nat| g >= f implies summ_ok(of_refs(#[trigger] measure_at(x, g), ns), seq_summ(sm, starts, c), c) by {
        lemma_fixpoint(x, f, g, sm, mk, nv, names, rts, rc, ra, ic, ia, c);
        assert forall|t: int| 0 <= t < starts.len() implies summ_ok(at_ref(measure_at(x, g), ns[t]), #[trigger] sm[starts[t] as int], c) by {
            assert(mk[starts[t] as int]);
        }
        assert forall|t: int| 0 <= t < starts.len() implies (#[trigger] starts[t] as int) < sm.len() by {}
        lemma_seq_summ(measure_at(x, g), sm, starts, ns, c);
    }
}

/// Executable: the summary of the measures of one split's roots `roots` with the internal
/// subset `x`, capped by the budget `b` (`caps_of`), at every fuel from some fuel on.
pub fn split_summary(Ghost(x): Ghost<Seq<u32>>, t: &Tables, roots: &[(bool, Vec<u32>)], b: Budget) -> (r: Sx)
    requires
        tables_ok(x, t.names@, t.rts@, t.rc@, t.ra@),
    ensures
        summ_ok(msr(x, refs_view(roots@)), sv(r), caps_of(b)),
        le_c(sv(r), caps_of(b)),
{
    let gr = build_graph(Ghost(x), t, roots);
    let ghost nv = refs_view(gr.nodes@);
    proof {
        assert forall|i: int| 0 <= i < gr.starts@.len() implies (#[trigger] gr.starts@[i] as int) < gr.g@.len() by {}
    }
    let mk = reach_idx(gr.g.as_slice(), gr.starts.as_slice());
    let ic = index_table(gr.nodes.as_slice(), t.rc.as_slice());
    let ia = index_table(gr.nodes.as_slice(), t.ra.as_slice());
    proof {
        lemma_ix_closed(x, nv, gr.g@, gr.starts@, mk@, t.names@, t.rts@, t.rc@, t.ra@, ic@, ia@);
    }
    let c: (u128, u128, u128) = (b.max_depth as u128 + 1, b.max_count as u128 + 1, b.max_size as u128 + 1);
    let ghost cc = cv(c);
    proof {
        assert(cc == caps_of(b));
    }
    let mut sm: Vec<Sx> = Vec::new();
    let mut v: usize = 0;
    while v < gr.nodes.len()
        invariant
            v <= gr.nodes@.len(),
            sm@.len() == v,
            forall|q: int| 0 <= q < v ==> #[trigger] sm@[q] is None,
        decreases gr.nodes@.len() - v,
    {
        sm.push(None);
        v += 1;
    }
    let ghost mut f: nat = 0;
    let ghost pmax = 1 + cc.0 + cc.1 + cc.2;
    proof {
        assert forall|q: int| 0 <= q < nv.len() && mk@[q] implies summ_ok(at_ref(measure_at(x, 0), nv[q]), #[trigger] svs(sm@)[q], cc) by {
            assert(svs(sm@)[q] == sv(sm@[q]));
            assert forall|m: (nat, nat, nat)| !#[trigger] at_ref(measure_at(x, 0), nv[q])(m) by {}
        }
        assert forall|q: int| 0 <= q < svs(sm@).len() implies le_c(#[trigger] svs(sm@)[q], cc) by {
            assert(svs(sm@)[q] == sv(sm@[q]));
        }
        lemma_pot_bound(svs(sm@), cc);
    }
    loop
        invariant
            nv == refs_view(gr.nodes@),
            tables_ok(x, t.names@, t.rts@, t.rc@, t.ra@),
            t.rc@.len() == t.names@.len(),
            t.ra@.len() == t.names@.len(),
            t.rts@.len() == t.names@.len(),
            ix_ok(ic@, t.rc@, nv),
            ix_ok(ia@, t.ra@, nv),
            ix_closed(mk@, nv, t.names@, ic@, ia@),
            mk@.len() == nv.len(),
            cc == cv(c),
            cc == caps_of(b),
            caps_ok(c),
            pmax == 1 + cc.0 + cc.1 + cc.2,
            sm@.len() == nv.len(),
            desc_m(measure_at(x, f), svs(sm@), mk@, nv, cc),
            all_le_c(svs(sm@), cc),
            forall|q: int| 0 <= q < nv.len() && !mk@[q] ==> #[trigger] svs(sm@)[q] is None,
            pot_sum(svs(sm@)) <= bnd(nv.len(), pmax),
        ensures
            nv == refs_view(gr.nodes@),
            desc_m(measure_at(x, f), svs(sm@), mk@, nv, cc),
            round_spec(svs(sm@), mk@, nv, t.names@, t.rts@, ic@, ia@, cc) == svs(sm@),
            all_le_c(svs(sm@), cc),
            sm@.len() == nv.len(),
        decreases bnd(nv.len(), pmax) - pot_sum(svs(sm@)),
    {
        let nxt = round_x(
            sm.as_slice(),
            mk.as_slice(),
            gr.nodes.as_slice(),
            t.names.as_slice(),
            t.rts.as_slice(),
            ic.as_slice(),
            ia.as_slice(),
            c,
            Ghost(t.rc@),
            Ghost(t.ra@),
        );
        proof {
            lemma_round(x, measure_at(x, f), svs(sm@), mk@, nv, t.names@, t.rts@, t.rc@, t.ra@, ic@, ia@, cc);
            assert(measure_at(x, f + 1) == measure_with(x, measure_at(x, f)));
            lemma_round_le(svs(sm@), mk@, nv, t.names@, t.rts@, t.rc@, t.ra@, ic@, ia@, cc);
        }
        if same_x(sm.as_slice(), nxt.as_slice()) {
            break;
        }
        proof {
            assert(svs(nxt@).len() == nv.len());
            assert forall|q: int| 0 <= q < nv.len() && !mk@[q] implies #[trigger] svs(nxt@)[q] is None by {}
            lemma_desc_mono(x, f, svs(sm@), svs(nxt@), mk@, nv, cc);
            lemma_pot_mono(svs(sm@), svs(nxt@));
            lemma_pot_bound(svs(nxt@), cc);
        }
        sm = nxt;
        proof {
            f = f + 1;
        }
    }
    let lo = seq_summ_sx(sm.as_slice(), gr.starts.as_slice(), c, Ghost(nv));
    proof {
        assert forall|i: int| 0 <= i < gr.starts@.len() implies (#[trigger] gr.starts@[i] as int) < nv.len() && mk@[gr.starts@[i] as int]
            && nv[gr.starts@[i] as int] == refs_view(roots@)[i] by {
            assert(reach_from(gr.g@, gr.starts@, gr.starts@[i] as int));
        }
        lemma_roots(x, f, svs(sm@), mk@, nv, t.names@, t.rts@, t.rc@, t.ra@, ic@, ia@, cc, gr.starts@, refs_view(roots@));
        lemma_msr_summ(x, refs_view(roots@), f, sv(lo), cc);
        lemma_summ_le_c(msr(x, refs_view(roots@)), sv(lo), cc);
    }
    lo
}

/// Executable: for one split, whether its roots exceed each limit of the budget (depth,
/// count, size).
pub fn split_limits(Ghost(x): Ghost<Seq<u32>>, t: &Tables, roots: &[(bool, Vec<u32>)], b: Budget) -> (r: (bool, bool, bool))
    requires
        tables_ok(x, t.names@, t.rts@, t.rc@, t.ra@),
    ensures
        r.0 == split_exceeds(x, refs_view(roots@), Limit::EntityExpansionDepth, b),
        r.1 == split_exceeds(x, refs_view(roots@), Limit::EntityExpansionCount, b),
        r.2 == split_exceeds(x, refs_view(roots@), Limit::EntityExpansionSize, b),
{
    let lo = split_summary(Ghost(x), t, roots, b);
    proof {
        lemma_split_exceeds_msr(x, refs_view(roots@), sv(lo), b, Limit::EntityExpansionDepth);
        lemma_split_exceeds_msr(x, refs_view(roots@), sv(lo), b, Limit::EntityExpansionCount);
        lemma_split_exceeds_msr(x, refs_view(roots@), sv(lo), b, Limit::EntityExpansionSize);
    }
    match lo {
        None => (false, false, false),
        Some(l) => (l.0 > b.max_depth as u128, l.1 > b.max_count as u128, l.2 > b.max_size as u128),
    }
}

// --- Summaries of measure sets (decision 0009) -------------------------------------------------

/// The measures of the references `ns` with the internal subset `x`, at any fuel.
pub open spec fn msr(x: Seq<u32>, ns: Seq<(bool, Seq<u32>)>) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)| exists|f: nat| #[trigger] measures_of(measure_at(x, f), ns, m)
}

/// A summary's components are within the caps.
pub proof fn lemma_summ_le_c(p: spec_fn((nat, nat, nat)) -> bool, o: Option<(nat, nat, nat)>, c: (nat, nat, nat))
    requires
        summ_ok(p, o, c),
    ensures
        le_c(o, c),
{
    if o is Some {
        assert forall|k: int| 0 <= k < 3 implies comp(o->Some_0, k) <= comp(c, k) by {
            let m = choose|m: (nat, nat, nat)| #[trigger] p(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k);
        }
        assert(comp(o->Some_0, 0) <= comp(c, 0));
        assert(comp(o->Some_0, 1) <= comp(c, 1));
        assert(comp(o->Some_0, 2) <= comp(c, 2));
    }
}

/// The summary at every fuel from `f` on is the summary at any fuel.
pub proof fn lemma_msr_summ(x: Seq<u32>, ns: Seq<(bool, Seq<u32>)>, f: nat, o: Option<(nat, nat, nat)>, c: (nat, nat, nat))
    requires
        forall|g: nat| g >= f ==> summ_ok(of_refs(#[trigger] measure_at(x, g), ns), o, c),
    ensures
        summ_ok(msr(x, ns), o, c),
{
    assert(summ_ok(of_refs(measure_at(x, f), ns), o, c));
    // A measure at any fuel is one at a fuel from `f` on.
    assert forall|m: (nat, nat, nat)| #[trigger] msr(x, ns)(m) implies exists|g: nat| g >= f && #[trigger] of_refs(measure_at(x, g), ns)(m) by {
        let f2 = choose|f2: nat| #[trigger] measures_of(measure_at(x, f2), ns, m);
        let g = if f2 >= f { f2 } else { f };
        lemma_measure_at_mono(x, f2, g);
        lemma_measures_of_mono(measure_at(x, f2), measure_at(x, g), ns, m);
        assert(of_refs(measure_at(x, g), ns)(m));
    }
    if exists|m: (nat, nat, nat)| #[trigger] msr(x, ns)(m) {
        let m = choose|m: (nat, nat, nat)| #[trigger] msr(x, ns)(m);
        let g = choose|g: nat| g >= f && #[trigger] of_refs(measure_at(x, g), ns)(m);
        assert(summ_ok(of_refs(measure_at(x, g), ns), o, c));
    }
    if o is Some {
        let m0 = choose|m: (nat, nat, nat)| #[trigger] of_refs(measure_at(x, f), ns)(m);
        assert(msr(x, ns)(m0));
        assert forall|k: int| 0 <= k < 3 implies {
            &&& forall|m: (nat, nat, nat)| #[trigger] msr(x, ns)(m) ==> cl(comp(m, k), comp(c, k)) <= comp(o->Some_0, k)
            &&& exists|m: (nat, nat, nat)| #[trigger] msr(x, ns)(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k)
        } by {
            assert forall|m: (nat, nat, nat)| #[trigger] msr(x, ns)(m) implies cl(comp(m, k), comp(c, k)) <= comp(o->Some_0, k) by {
                let g = choose|g: nat| g >= f && #[trigger] of_refs(measure_at(x, g), ns)(m);
                assert(summ_ok(of_refs(measure_at(x, g), ns), o, c));
            }
            let m = choose|m: (nat, nat, nat)| #[trigger] of_refs(measure_at(x, f), ns)(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k);
            assert(msr(x, ns)(m));
        }
    }
}

/// The measures combined from one of `p` and one of `q` (`combine2`).
pub open spec fn comb(p: spec_fn((nat, nat, nat)) -> bool, q: spec_fn((nat, nat, nat)) -> bool) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)| exists|m1: (nat, nat, nat), m2: (nat, nat, nat)| #[trigger] p(m1) && #[trigger] q(m2) && m == combine2(m1, m2)
}

/// Two summaries combined (`join`); none when either is none.
pub open spec fn join_o(a: Option<(nat, nat, nat)>, b: Option<(nat, nat, nat)>, c: (nat, nat, nat)) -> Option<(nat, nat, nat)> {
    match (a, b) {
        (Some(x), Some(y)) => Some(join(x, y, c)),
        _ => None,
    }
}

/// The summary of combined measures is the join of the summaries.
pub proof fn lemma_comb_summ(
    p: spec_fn((nat, nat, nat)) -> bool,
    q: spec_fn((nat, nat, nat)) -> bool,
    o1: Option<(nat, nat, nat)>,
    o2: Option<(nat, nat, nat)>,
    c: (nat, nat, nat),
)
    requires
        summ_ok(p, o1, c),
        summ_ok(q, o2, c),
    ensures
        summ_ok(comb(p, q), join_o(o1, o2, c), c),
{
    lemma_summ_le_c(p, o1, c);
    lemma_summ_le_c(q, o2, c);
    let r = comb(p, q);
    let o = join_o(o1, o2, c);
    if exists|m: (nat, nat, nat)| #[trigger] r(m) {
        let m = choose|m: (nat, nat, nat)| #[trigger] r(m);
        let (m1, m2) = choose|m1: (nat, nat, nat), m2: (nat, nat, nat)| #[trigger] p(m1) && #[trigger] q(m2) && m == combine2(m1, m2);
        assert(o1 is Some && o2 is Some);
    }
    if o is Some {
        let m1 = choose|m: (nat, nat, nat)| #[trigger] p(m);
        let m2 = choose|m: (nat, nat, nat)| #[trigger] q(m);
        assert(r(combine2(m1, m2)));
        let a = o1->Some_0;
        let b = o2->Some_0;
        assert forall|k: int| 0 <= k < 3 implies {
            &&& forall|m: (nat, nat, nat)| #[trigger] r(m) ==> cl(comp(m, k), comp(c, k)) <= comp(o->Some_0, k)
            &&& exists|m: (nat, nat, nat)| #[trigger] r(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k)
        } by {
            assert(comp(a, k) <= comp(c, k) && comp(b, k) <= comp(c, k)) by {
                assert(comp(a, 0) <= comp(c, 0) && comp(a, 1) <= comp(c, 1) && comp(a, 2) <= comp(c, 2));
                assert(comp(b, 0) <= comp(c, 0) && comp(b, 1) <= comp(c, 1) && comp(b, 2) <= comp(c, 2));
            }
            assert forall|m: (nat, nat, nat)| #[trigger] r(m) implies cl(comp(m, k), comp(c, k)) <= comp(o->Some_0, k) by {
                let (n1, n2) = choose|n1: (nat, nat, nat), n2: (nat, nat, nat)| #[trigger] p(n1) && #[trigger] q(n2) && m == combine2(n1, n2);
                lemma_join_cl(n1, n2, a, b, c, k);
            }
            let n1 = choose|m: (nat, nat, nat)| #[trigger] p(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(a, k);
            let n2 = choose|m: (nat, nat, nat)| #[trigger] q(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(b, k);
            lemma_join_cl(n1, n2, a, b, c, k);
            assert(r(combine2(n1, n2)));
        }
    }
}

/// A summary decides whether some measure is over the limit `l` (as `lemma_split_exceeds`).
pub proof fn lemma_summ_over(p: spec_fn((nat, nat, nat)) -> bool, o: Option<(nat, nat, nat)>, b: Budget, l: Limit)
    requires
        summ_ok(p, o, caps_of(b)),
    ensures
        (exists|m: (nat, nat, nat)| #[trigger] p(m) && over(l, m, b)) <==> (o is Some && comp(o->Some_0, limit_comp(l)) > comp(
            caps_of(b),
            limit_comp(l),
        ) - 1),
{
    let c = caps_of(b);
    let k = limit_comp(l);
    if exists|m: (nat, nat, nat)| #[trigger] p(m) && over(l, m, b) {
        let m = choose|m: (nat, nat, nat)| #[trigger] p(m) && over(l, m, b);
        lemma_over_cl(l, m, b);
    }
    if o is Some && comp(o->Some_0, k) > comp(c, k) - 1 {
        let m = choose|m: (nat, nat, nat)| #[trigger] p(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k);
        lemma_over_cl(l, m, b);
    }
}

/// `split_exceeds` from the summary of the measures at any fuel.
pub proof fn lemma_split_exceeds_msr(x: Seq<u32>, ns: Seq<(bool, Seq<u32>)>, o: Option<(nat, nat, nat)>, b: Budget, l: Limit)
    requires
        summ_ok(msr(x, ns), o, caps_of(b)),
    ensures
        split_exceeds(x, ns, l, b) <==> (o is Some && comp(o->Some_0, limit_comp(l)) > comp(caps_of(b), limit_comp(l)) - 1),
{
    reveal(split_exceeds);
    lemma_summ_over(msr(x, ns), o, b, l);
    if split_exceeds(x, ns, l, b) {
        let (f, m) = choose|f: nat, m: (nat, nat, nat)| #[trigger] measures_of(measure_at(x, f), ns, m) && over(l, m, b);
        assert(msr(x, ns)(m));
    }
    if exists|m: (nat, nat, nat)| #[trigger] msr(x, ns)(m) && over(l, m, b) {
        let m = choose|m: (nat, nat, nat)| #[trigger] msr(x, ns)(m) && over(l, m, b);
        let f = choose|f: nat| #[trigger] measures_of(measure_at(x, f), ns, m);
    }
}

/// Executable `join_o`.
pub fn join_sx(a: Sx, b: Sx, c: (u128, u128, u128)) -> (r: Sx)
    requires
        caps_ok(c),
        le_c(sv(a), cv(c)),
        le_c(sv(b), cv(c)),
    ensures
        sv(r) == join_o(sv(a), sv(b), cv(c)),
        le_c(sv(r), cv(c)),
{
    match (a, b) {
        (Some(x), Some(y)) => Some(join_x(x, y, c)),
        _ => None,
    }
}

/// `seq_summ_x` on the roots.
fn seq_summ_sx(sm: &[Sx], starts: &[usize], c: (u128, u128, u128), Ghost(nv): Ghost<Seq<RefT>>) -> (r: Sx)
    requires
        caps_ok(c),
        all_le_c(svs(sm@), cv(c)),
        sm@.len() == nv.len(),
        forall|i: int| 0 <= i < starts@.len() ==> (#[trigger] starts@[i] as int) < nv.len(),
    ensures
        sv(r) == seq_summ(svs(sm@), starts@, cv(c)),
{
    seq_summ_x(sm, starts, c)
}

} // verus!
