//! The measures of expansion (decision 0018, step 5; decision 0020, step 4; `expansion::doc_measures`):
//! each reference's measures, depth, count and size, summarized with each component capped
//! (`interp::measure::summ_ok`), as the spec's checker summarizes them. A reference to an entity
//! without a replacement text in the DTD as read measures nothing; one to an internal entity
//! measures one level more than the references of its replacement text, combined, and its
//! length (`expansion::measure_with`). Over an acyclic graph, a summary at a node is stable from
//! some fuel on, one more than its children's (`lemma_stable_node`).

use crate::badnames::Names;
#[cfg(verus_only)]
use crate::bind::NONE;
#[cfg(verus_only)]
use crate::cycles::marked_cycle;
use crate::cycles::topo_order;
#[cfg(verus_only)]
use crate::cycles::{earlier, listed, topo_ok};
use crate::entdecl::find_pos;
#[cfg(verus_only)]
use crate::entdecl::in_list;
#[cfg(verus_only)]
use crate::gebinds::{ge_bound, ge_declares};
#[cfg(verus_only)]
use crate::gerts::{rt_def, rt_ok};
use crate::getab::GeTab;
use crate::pframe::RtW;
#[cfg(verus_only)]
use crate::pframe::rtw_at;
use crate::reach::reach_marks;
use crate::rgraph::RGraph;
#[cfg(verus_only)]
use crate::rgraph::esum;
use crate::rgraph::span_nodes;
#[cfg(verus_only)]
use crate::rgraph::{edges_ok, graph_at, node_ok, path_ctx, rw};
#[cfg(verus_only)]
use crate::rgraph::{names_ok, node, tab_ok};
use crate::rtrefs::{Spans, refs_of};
#[cfg(verus_only)]
use crate::rtrefs::{spans_view, ssum};
#[cfg(verus_only)]
use crate::sortnames::clog;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{
    measure_at, measure_with, measures_of, replacement_text, rt_of, rt_refs,
};
use pruvo_xml_spec::interp::measure::{Sx, join_sx};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::measure::{all_le_c, caps_ok, cl, cv, join, le_c, sv, svs};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::measure::{
    at_ref, lemma_msr_summ, lemma_seq_summ, lemma_shift, lemma_summ_ext, msr, of_refs, seq_summ,
    shift, shifted, summ_ok,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refgraph::{graph_ok, reach_from};
use pruvo_xml_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::atoms_ok;
use vstd::prelude::*;

verus! {

/// The summary `o` of the reference `e`'s measures with the DTD as read `x` holds at every fuel
/// from `f` on.
pub open spec fn stable_at(x: Seq<u32>, e: RefT, o: Option<(nat, nat, nat)>, c: (nat, nat, nat), f: nat) -> bool {
    forall|g: nat| g >= f ==> summ_ok(at_ref(#[trigger] measure_at(x, g), e), o, c)
}

/// A reference to a name with no replacement text measures nothing, from fuel 1 on.
pub proof fn lemma_stable_none(x: Seq<u32>, e: RefT, c: (nat, nat, nat))
    requires
        !exists|r: Seq<u32>| rt_of(x, e.1, r),
    ensures
        stable_at(x, e, Some((0nat, 0nat, 0nat)), c, 1),
{
    assert forall|g: nat| g >= 1 implies summ_ok(at_ref(#[trigger] measure_at(x, g), e), Some((0nat, 0nat, 0nat)), c) by {
        let inner = measure_at(x, (g - 1) as nat);
        assert(measure_at(x, g) == measure_with(x, inner));
        let p = at_ref(measure_at(x, g), e);
        assert forall|m: (nat, nat, nat)| #[trigger] p(m) <==> m == (0nat, 0nat, 0nat) by {}
        assert(p((0nat, 0nat, 0nat)));
    }
}

/// **A node's summary from its children's**: a reference `(a, n)` to the internal entity `n`
/// with replacement text `r`, whose references `ns` have the summaries `sm[idxs[t]]` stable from
/// fuel `f` on, has `shift(seq_summ(..), |r|)` stable from `f + 1` on.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_stable_node(
    x: Seq<u32>,
    a: bool,
    n: Seq<u32>,
    r: Seq<u32>,
    ns: Seq<RefT>,
    sm: Seq<Option<(nat, nat, nat)>>,
    idxs: Seq<usize>,
    c: (nat, nat, nat),
    f: nat,
)
    requires
        rt_of(x, n, r),
        forall|r2: Seq<u32>| #[trigger] rt_of(x, n, r2) ==> r2 == r,
        rt_refs(a, r, ns),
        idxs.len() == ns.len(),
        forall|t: int| 0 <= t < idxs.len() ==> (#[trigger] idxs[t] as int) < sm.len(),
        forall|t: int| 0 <= t < idxs.len() ==> stable_at(x, ns[t], #[trigger] sm[idxs[t] as int], c, f),
    ensures
        stable_at(x, (a, n), shift(seq_summ(sm, idxs, c), r.len(), c), c, f + 1),
{
    assert forall|g: nat| g >= f + 1 implies summ_ok(at_ref(#[trigger] measure_at(x, g), (a, n)), shift(seq_summ(sm, idxs, c), r.len(), c), c) by {
        let g1 = (g - 1) as nat;
        let inner = measure_at(x, g1);
        assert(measure_at(x, g) == measure_with(x, inner));
        assert forall|t: int| 0 <= t < idxs.len() implies summ_ok(at_ref(inner, ns[t]), #[trigger] sm[idxs[t] as int], c) by {
            assert(stable_at(x, ns[t], sm[idxs[t] as int], c, f));
            assert(g1 >= f);
        }
        lemma_seq_summ(inner, sm, idxs, ns, c);
        let q = of_refs(inner, ns);
        lemma_shift(q, seq_summ(sm, idxs, c), r.len(), c);
        let p = at_ref(measure_at(x, g), (a, n));
        assert forall|m: (nat, nat, nat)| #[trigger] shifted(q, r.len())(m) <==> #[trigger] p(m) by {
            if p(m) {
                let (r2, ns2, mm) = choose|r2: Seq<u32>, ns2: Seq<RefT>, mm: (nat, nat, nat)|
                    rt_of(x, n, r2) && rt_refs(a, r2, ns2) && measures_of(inner, ns2, mm) && m == (mm.0 + 1, mm.1 + 1, mm.2 + r2.len());
                assert(r2 == r);
                crate::rgraph::lemma_refs_unique(a, r, ns, ns2);
                assert(q(mm));
            }
            if shifted(q, r.len())(m) {
                let mm = choose|mm: (nat, nat, nat)| #[trigger] q(mm) && m == (mm.0 + 1, mm.1 + 1, mm.2 + r.len());
                assert(rt_of(x, n, r) && rt_refs(a, r, ns) && measures_of(inner, ns, mm));
            }
        }
        lemma_summ_ext(shifted(q, r.len()), p, shift(seq_summ(sm, idxs, c), r.len(), c), c);
    }
}

/// In the DTD as read `o`, a name `o` declares no general entity has no replacement text.
pub proof fn lemma_no_rt(o: Seq<u32>, bs: Seq<int>, n: Seq<u32>)
    requires
        atoms_ok(o, bs),
        !ge_declares(o, n),
    ensures
        !exists|r: Seq<u32>| rt_of(o, n, r),
{
    if exists|r: Seq<u32>| rt_of(o, n, r) {
        let r = choose|r: Seq<u32>| rt_of(o, n, r);
        crate::gebinds::lemma_ge_bridge(o, bs, n, rt_def(r));
        assert(rt_def(r) == (|t: Seq<u32>| replacement_text(t, r)));
        assert(ge_bound(o, n, rt_def(r)));
        assert(ge_declares(o, n)) by {
            reveal(ge_bound);
        }
    }
}

/// An entry's replacement text is `rt_of`'s, and the only one.
pub proof fn lemma_rt_unique(rts: Seq<Option<Vec<u32>>>, g: &GeTab, o: Seq<u32>, bs: Seq<int>, i: int)
    requires
        atoms_ok(o, bs),
        rts.len() == g.gnm@.len(),
        0 <= i < g.gnm@.len(),
        rt_ok(rts, g, o, i),
    ensures
        rts[i] is Some ==> rt_of(o, g.gnm@[i], rts[i]->Some_0@),
        rts[i] is Some ==> forall|r2: Seq<u32>| #[trigger] rt_of(o, g.gnm@[i], r2) ==> r2 == rts[i]->Some_0@,
        rts[i] is None ==> !exists|r: Seq<u32>| rt_of(o, g.gnm@[i], r),
{
    if rts[i] is Some {
        crate::rgraph::lemma_rt_of(rts, g, o, bs, i, rts[i]->Some_0@);
        assert forall|r2: Seq<u32>| #[trigger] rt_of(o, g.gnm@[i], r2) implies r2 == rts[i]->Some_0@ by {
            crate::rgraph::lemma_rt_of(rts, g, o, bs, i, r2);
        }
    } else {
        if exists|r: Seq<u32>| rt_of(o, g.gnm@[i], r) {
            let r = choose|r: Seq<u32>| rt_of(o, g.gnm@[i], r);
            crate::rgraph::lemma_rt_of(rts, g, o, bs, i, r);
        }
    }
}

/// A reference to an internal entity whose replacement text has no trace in the context measures
/// nothing at all, from fuel 1 on.
pub proof fn lemma_stable_noref(x: Seq<u32>, a: bool, n: Seq<u32>, r: Seq<u32>, c: (nat, nat, nat))
    requires
        rt_of(x, n, r),
        forall|r2: Seq<u32>| #[trigger] rt_of(x, n, r2) ==> r2 == r,
        forall|ns: Seq<RefT>| !#[trigger] rt_refs(a, r, ns),
    ensures
        stable_at(x, (a, n), None, c, 1),
{
    assert forall|g: nat| g >= 1 implies summ_ok(at_ref(#[trigger] measure_at(x, g), (a, n)), None, c) by {
        let inner = measure_at(x, (g - 1) as nat);
        assert(measure_at(x, g) == measure_with(x, inner));
        let p = at_ref(measure_at(x, g), (a, n));
        assert forall|m: (nat, nat, nat)| !#[trigger] p(m) by {
            if p(m) {
                let (r2, ns2, mm) = choose|r2: Seq<u32>, ns2: Seq<RefT>, mm: (nat, nat, nat)|
                    rt_of(x, n, r2) && rt_refs(a, r2, ns2) && measures_of(inner, ns2, mm) && m == (mm.0 + 1, mm.1 + 1, mm.2 + r2.len());
                assert(r2 == r);
            }
        }
    }
}

// --- One node, executable --------------------------------------------------------------------------

/// The node index `i` stands for the reference `e` with the table `g`: that of its entity in its
/// context when `g` binds the name, else the extra index `2 * |names|`, whose summary measures
/// nothing.
pub open spec fn idx_of(g: &GeTab, e: RefT, i: usize) -> bool {
    if exists|j: int| 0 <= j < g.gnm@.len() && g.gnm@[j] == e.1 && g.gk@[j] != NONE {
        exists|j: int| 0 <= j < g.gnm@.len() && g.gnm@[j] == e.1 && g.gk@[j] != NONE && i as int == node(j, e.0)
    } else {
        i as int == 2 * g.gnm@.len()
    }
}

/// A summary shifted as `measure_with` shifts a measure (`shift`), executable.
pub fn shift_sx(o: Sx, d: usize, c: (u128, u128, u128)) -> (r: Sx)
    requires
        caps_ok(c),
        le_c(sv(o), cv(c)),
    ensures
        sv(r) == shift(sv(o), d as nat, cv(c)),
        le_c(sv(r), cv(c)),
{
    match o {
        None => None,
        Some(t) => {
            let a = if t.0 + 1 < c.0 {
                t.0 + 1
            } else {
                c.0
            };
            let b = if t.1 + 1 < c.1 {
                t.1 + 1
            } else {
                c.1
            };
            let e = if t.2 + (d as u128) < c.2 {
                t.2 + (d as u128)
            } else {
                c.2
            };
            Some((a, b, e))
        },
    }
}

/// What `node_summ` gives for the replacement text `r` in the context `a`, from the summaries `sm`.
pub open spec fn summ_of(g: &GeTab, sm: Seq<Sx>, c: (u128, u128, u128), a: bool, r: Seq<u32>, o: Sx, w: Option<(Seq<RefT>, Seq<usize>)>) -> bool {
    &&& w is None ==> o is None && forall|ns: Seq<RefT>| !#[trigger] rt_refs(a, r, ns)
    &&& w matches Some((ns, idxs)) ==> {
        &&& rt_refs(a, r, ns)
        &&& idxs.len() == ns.len()
        &&& forall|t: int| 0 <= t < idxs.len() ==> (#[trigger] idxs[t] as int) < sm.len() && idx_of(g, ns[t], idxs[t])
        &&& sv(o) == shift(seq_summ(svs(sm), idxs, cv(c)), r.len(), cv(c))
    }
    &&& le_c(sv(o), cv(c))
}

/// The summary of the references `sp` of `r`, as spans, from the summaries `sm`: each looked
/// up, last first, and its summary joined to those after it (`seq_summ`), with `res.1` the nodes
/// they stand for (`idx_of`). A lookup and three steps per reference.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
#[allow(clippy::type_complexity, clippy::too_many_arguments)]
pub fn spans_summ(r: &[u32], sp: &[(bool, usize, usize)], rs: Option<&[Option<usize>]>, sm: &[Sx], nl: &Names, ids: &[usize], g: &GeTab, c: (u128, u128, u128), Ghost(pre): Ghost<Seq<u32>>) -> (res: (
    Sx,
    Ghost<Seq<usize>>,
    Ghost<nat>,
))
    requires
        tab_ok(g, pre),
        names_ok(nl, ids@, g, pre),
        g.gnm@.len() < usize::MAX / 2,
        sm@.len() == 2 * g.gnm@.len() + 1,
        caps_ok(c),
        all_le_c(svs(sm@), cv(c)),
        forall|t: int| 0 <= t < sp@.len() ==> (#[trigger] sp@[t]).1 <= sp@[t].2 <= r@.len(),
        rs matches Some(v) ==> crate::rgraph::rs_ok(nl, r@, sp@, v@),
    ensures
        res.1@.len() == sp@.len(),
        forall|t: int| 0 <= t < sp@.len() ==> (#[trigger] res.1@[t] as int) < sm@.len() && idx_of(g, spans_view(r@, sp@)[t], res.1@[t]),
        sv(res.0) == seq_summ(svs(sm@), res.1@, cv(c)),
        le_c(sv(res.0), cv(c)),
        res.2@ <= (clog(nl.v@.len() as nat) + 1) * (ssum(sp@) + 4 * sp@.len()) + 3 * sp@.len() + 1,
{
    let ghost ns = spans_view(r@, sp@);
    let glen = g.gk.len();
    let mut acc: Sx = Some((0, 0, 0));
    let ghost mut idxs: Seq<usize> = Seq::empty();
    let ghost lg = clog(nl.v@.len() as nat);
    let ghost mut cost: int = 0;
    let mut k: usize = sp.len();
    proof {
        assert(sv(acc) == seq_summ(svs(sm@), idxs, cv(c)));
    }
    while k > 0
        invariant
            tab_ok(g, pre),
            names_ok(nl, ids@, g, pre),
            glen == g.gk@.len() == g.gnm@.len(),
            glen < usize::MAX / 2,
            sm@.len() == 2 * glen + 1,
            caps_ok(c),
            all_le_c(svs(sm@), cv(c)),
            ns == spans_view(r@, sp@),
            forall|t: int| 0 <= t < sp@.len() ==> (#[trigger] sp@[t]).1 <= sp@[t].2 <= r@.len(),
            k <= sp@.len(),
            idxs.len() == sp@.len() - k,
            forall|t: int| 0 <= t < idxs.len() ==> (#[trigger] idxs[t] as int) < sm@.len() && idx_of(g, ns[k + t], idxs[t]),
            sv(acc) == seq_summ(svs(sm@), idxs, cv(c)),
            le_c(sv(acc), cv(c)),
            lg == clog(nl.v@.len() as nat),
            rs matches Some(v) ==> crate::rgraph::rs_ok(nl, r@, sp@, v@),
            0 <= cost <= (lg + 1) * (ssum(sp@.subrange(k as int, sp@.len() as int)) + 4 * (sp@.len() - k)) + 3 * (sp@.len() - k),
        decreases k,
    {
        k -= 1;
        let (b, s, e) = sp[k];
        let ghost nm = r@.subrange(s as int, e as int);
        let ghost idxs0 = idxs;
        proof {
            assert(ns[k as int] == (b, nm));
        }
        // The reference's lookup, made once by `docroots::doc_roots` when given (`rs`).
        let (p, Ghost(c1)) = match rs {
            Some(v) => {
                proof {
                    assert(sp@[k as int] == (b, s, e));
                    assert(v@[k as int] == v@[k as int]);
                }
                (v[k], Ghost(0nat))
            },
            None => find_pos(nl.u.as_slice(), nl.v.as_slice(), nl.s.as_slice(), r, s, e),
        };
        proof {
            assert(c1 <= (lg + 1) * (e - s + 4) + 1) by (nonlinear_arith)
                requires
                    c1 == 0 || c1 <= (clog(nl.v@.len() as nat) + 1) * (e - s + 4) + 1,
                    lg == clog(nl.v@.len() as nat),
                    lg >= 0,
                    e >= s,
            ;
            match p {
                Some(x) => assert(x < nl.v@.len() && crate::atts::att_name(nl.u@, nl.v@[x as int]) == nm),
                None => assert(!in_list(nl.u@, nl.v@, nm)),
            }
        }
        let ci: usize = match p {
            Some(x) => {
                let j = ids[x];
                proof {
                    assert(ids@[x as int] < glen);
                    assert(crate::atts::att_name(nl.u@, nl.v@[x as int]) == g.gnm@[j as int]);
                    assert(j < usize::MAX / 2);
                }
                2 * j + if b {
                    1
                } else {
                    0
                }
            },
            None => 2 * glen,
        };
        proof {
            match p {
                Some(x) => {
                    let j = ids@[x as int] as int;
                    assert(g.gnm@[j] == nm && g.gk@[j] != NONE);
                    assert(ci as int == node(j, b));
                    assert(idx_of(g, (b, nm), ci));
                },
                None => {
                    assert(!in_list(nl.u@, nl.v@, nm));
                    if exists|j: int| 0 <= j < glen && g.gnm@[j] == nm && g.gk@[j] != NONE {
                        let j = choose|j: int| 0 <= j < glen && g.gnm@[j] == nm && g.gk@[j] != NONE;
                        assert(ge_declares(pre, g.gnm@[j]));
                        assert(in_list(nl.u@, nl.v@, nm));
                    }
                    assert(idx_of(g, (b, nm), ci));
                },
            }
            assert(le_c(svs(sm@)[ci as int], cv(c)));
            assert(svs(sm@)[ci as int] == sv(sm@[ci as int]));
        }
        acc = join_sx(sm[ci], acc, c);
        proof {
            let ni = seq![ci] + idxs0;
            assert(ni.subrange(1, ni.len() as int) =~= idxs0);
            assert(ni[0] == ci);
            idxs = ni;
            assert forall|t: int| 0 <= t < idxs.len() implies (#[trigger] idxs[t] as int) < sm@.len() && idx_of(g, ns[k + t], idxs[t]) by {
                if t > 0 {
                    assert(idxs[t] == idxs0[t - 1]);
                }
            }
            assert(sv(acc) == seq_summ(svs(sm@), idxs, cv(c)));
            let lo = k as int;
            let hi = sp@.len() as int;
            assert(sp@.subrange(lo, hi) =~= seq![sp@[lo]] + sp@.subrange(lo + 1, hi));
            lemma_ssum_cat(seq![sp@[lo]], sp@.subrange(lo + 1, hi));
            assert(ssum(seq![sp@[lo]]) == e - s) by {
                reveal_with_fuel(ssum, 2);
            }
            assert((lg + 1) * (e - s + 4) + (lg + 1) * (ssum(sp@.subrange(lo + 1, hi)) + 4 * (hi - lo - 1)) == (lg + 1) * (ssum(
                sp@.subrange(lo, hi),
            ) + 4 * (hi - lo))) by (nonlinear_arith)
                requires
                    ssum(sp@.subrange(lo, hi)) == (e - s) + ssum(sp@.subrange(lo + 1, hi)),
            ;
            cost = cost + c1 + 2;
        }
    }
    proof {
        assert(sp@.subrange(0, sp@.len() as int) =~= sp@);
        assert forall|t: int| 0 <= t < sp@.len() implies (#[trigger] idxs[t] as int) < sm@.len() && idx_of(g, ns[t], idxs[t]) by {
            assert(ns[0 + t] == ns[t]);
        }
    }
    (acc, Ghost(idxs), Ghost((cost + 1) as nat))
}

/// **The summary of a node with the replacement text `r`, read in the context `a`**, from the
/// summaries `sm` of the nodes its references name (`summ_of`), given it wrapped, `x`: the references read once, then each
/// looked up, last first, and its summary joined to those after it; then the shift. At most
/// `48 * |r| + 400` steps for the reading, and a lookup and two steps per reference.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
#[allow(clippy::type_complexity, clippy::too_many_arguments)]
pub fn node_summ(r: &[u32], a: bool, x: &RtW, sm: &[Sx], nl: &Names, ids: &[usize], g: &GeTab, c: (u128, u128, u128), Ghost(pre): Ghost<Seq<u32>>) -> (res: (
    Sx,
    Ghost<Option<(Seq<RefT>, Seq<usize>)>>,
    Ghost<nat>,
))
    requires
        tab_ok(g, pre),
        names_ok(nl, ids@, g, pre),
        g.gnm@.len() < usize::MAX / 2,
        sm@.len() == 2 * g.gnm@.len() + 1,
        caps_ok(c),
        all_le_c(svs(sm@), cv(c)),
        rtw_at(*x, r@),
    ensures
        summ_of(g, sm@, c, a, r@, res.0, res.1@),
        res.2@ <= 48 * r@.len() + 400 + (clog(nl.v@.len() as nat) + 1) * (5 * r@.len()) + 3 * r@.len() + 2,
{
    let (sp, Ghost(c0)) = refs_of(a, false, r, x);
    match sp {
        None => {
            (None, Ghost(None), Ghost((c0 + 1) as nat))
        },
        Some(sp) => {
            let ghost ns = spans_view(r@, sp@);
            let (acc, Ghost(idxs), Ghost(cost)) = spans_summ(r, &sp, None, sm, nl, ids, g, c, Ghost(pre));
            proof {
                assert(rt_refs(a, r@, ns));
            }
            let out = shift_sx(acc, r.len(), c);
            proof {
                let l = r@.len() as int;
                let lg = clog(nl.v@.len() as nat);
                assert((lg + 1) * (ssum(sp@) + 4 * sp@.len()) <= (lg + 1) * (5 * l)) by (nonlinear_arith)
                    requires
                        ssum(sp@) <= l,
                        sp@.len() <= l,
                        lg >= 0,
                ;
            }
            (out, Ghost(Some((ns, idxs))), Ghost((c0 + cost + 1) as nat))
        },
    }
}

/// `ssum` adds over concatenation.
pub proof fn lemma_ssum_cat(a: Seq<(bool, usize, usize)>, b: Seq<(bool, usize, usize)>)
    ensures
        ssum(a + b) == ssum(a) + ssum(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_ssum_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

// --- Every node, in a topological order ----------------------------------------------------------

/// The reference node `v` stands for.
pub open spec fn nv(g: &GeTab, v: int) -> RefT {
    (v % 2 == 1, g.gnm@[v / 2])
}

/// The length of entry `j`'s replacement text, or nothing.
pub open spec fn rl(rts: Seq<Option<Vec<u32>>>, j: int) -> int {
    match rts[j] {
        Some(r) => r@.len() as int,
        None => 0,
    }
}

/// The lengths of the replacement texts of the first `m` nodes done.
pub open spec fn wsum(rts: Seq<Option<Vec<u32>>>, done: Seq<bool>, m: int) -> int
    decreases m,
{
    if m <= 0 {
        0
    } else {
        wsum(rts, done, m - 1) + if done[m - 1] {
            rl(rts, (m - 1) / 2)
        } else {
            0
        }
    }
}

/// Marking a node done adds its replacement text's length.
pub proof fn lemma_wsum_update(rts: Seq<Option<Vec<u32>>>, done: Seq<bool>, v: int, m: int)
    requires
        0 <= v < done.len(),
        0 <= m <= done.len(),
        !done[v],
    ensures
        wsum(rts, done.update(v, true), m) == wsum(rts, done, m) + if v < m {
            rl(rts, v / 2)
        } else {
            0
        },
    decreases m,
{
    if m > 0 {
        lemma_wsum_update(rts, done, v, m - 1);
    }
}

/// The lengths of the replacement texts of the first `j` entries.
pub open spec fn rlsum(rts: Seq<Option<Vec<u32>>>, j: int) -> int
    decreases j,
{
    if j <= 0 {
        0
    } else {
        rlsum(rts, j - 1) + rl(rts, j - 1)
    }
}

/// The nodes done weigh at most twice the entries.
pub proof fn lemma_wsum_le(rts: Seq<Option<Vec<u32>>>, done: Seq<bool>, k: int)
    requires
        0 <= k,
        2 * k <= done.len(),
        k <= rts.len(),
    ensures
        0 <= wsum(rts, done, 2 * k) <= 2 * rlsum(rts, k),
    decreases k,
{
    if k > 0 {
        lemma_wsum_le(rts, done, k - 1);
        assert((2 * k - 1) / 2 == k - 1);
        assert((2 * k - 2) / 2 == k - 1);
        assert(wsum(rts, done, 2 * k) == wsum(rts, done, 2 * k - 1) + if done[2 * k - 1] {
            rl(rts, k - 1)
        } else {
            0
        });
        assert(wsum(rts, done, 2 * k - 1) == wsum(rts, done, 2 * k - 2) + if done[2 * k - 2] {
            rl(rts, k - 1)
        } else {
            0
        });
        assert(rl(rts, k - 1) >= 0);
    }
}

/// The replacement texts' lengths are within `rw`.
pub proof fn lemma_rlsum_rw(rts: Seq<Option<Vec<u32>>>, j: int)
    requires
        0 <= j <= rts.len(),
    ensures
        0 <= rlsum(rts, j) <= rw(rts, j),
    decreases j,
{
    if j > 0 {
        lemma_rlsum_rw(rts, j - 1);
    }
}

/// A stable summary stays stable from any later fuel.
proof fn lemma_stable_mono(x: Seq<u32>, e: RefT, o: Option<(nat, nat, nat)>, c: (nat, nat, nat), f: nat, f2: nat)
    requires
        stable_at(x, e, o, c, f),
        f <= f2,
    ensures
        stable_at(x, e, o, c, f2),
{
}

/// The summaries `sm` of the nodes listed before position `k` of `ord` are stable from `f` on, and
/// the extra one measures nothing.
pub open spec fn sums_at(x: Seq<u32>, g: &GeTab, ord: Seq<usize>, sm: Seq<Sx>, c: (u128, u128, u128), k: int, f: nat) -> bool {
    &&& sm.len() == 2 * g.gnm@.len() + 1
    &&& sm[2 * g.gnm@.len() as int] == Some((0u128, 0u128, 0u128))
    &&& all_le_c(svs(sm), cv(c))
    &&& forall|i: int| 0 <= i < k ==> stable_at(x, nv(g, #[trigger] ord[i] as int), sv(sm[ord[i] as int]), cv(c), f)
}

/// Each reference of node `ord[k]`'s replacement text stands for a node listed before it, or for
/// the extra one, whose summaries are stable from `f` on.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
proof fn lemma_children_stable(
    gr: &RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    x: Seq<u32>,
    bs: Seq<int>,
    marks: Seq<bool>,
    ord: Seq<usize>,
    sm: Seq<Sx>,
    c: (u128, u128, u128),
    k: int,
    f: nat,
    r: Seq<u32>,
    ns: Seq<RefT>,
    idxs: Seq<usize>,
)
    requires
        path_ctx(gr, rts, g, x, bs),
        topo_ok(gr.adj@, marks, ord),
        0 <= k < ord.len(),
        sums_at(x, g, ord, sm, c, k, f),
        f >= 1,
        rts[ord[k] as int / 2] matches Some(rr) && rr@ == r,
        rt_refs(ord[k] as int % 2 == 1, r, ns),
        idxs.len() == ns.len(),
        forall|t: int| 0 <= t < idxs.len() ==> (#[trigger] idxs[t] as int) < sm.len() && idx_of(g, ns[t], idxs[t]),
    ensures
        forall|t: int| 0 <= t < idxs.len() ==> stable_at(x, ns[t], #[trigger] svs(sm)[idxs[t] as int], cv(c), f),
{
    hide(rt_refs);
    let v = ord[k] as int;
    let j = v / 2;
    let a = v % 2 == 1;
    let n = g.gnm@.len() as int;
    assert(v < gr.adj@.len());
    assert(gr.adj@.len() == 2 * n) by {
        reveal(graph_at);
    }
    assert(v == node(j, a));
    assert(node_ok(gr, rts, g, j, a)) by {
        reveal(graph_at);
    }
    let adj = gr.adj@[v]@;
    assert(gr.ok@[v]) by {
        if !gr.ok@[v] {
            assert(!rt_refs(a, r, ns));
        }
    }
    let ns2 = choose|ns2: Seq<RefT>| #[trigger] rt_refs(a, r, ns2) && edges_ok(adj, ns2, g);
    crate::rgraph::lemma_refs_unique(a, r, ns, ns2);
    assert forall|t: int| 0 <= t < idxs.len() implies stable_at(x, ns[t], #[trigger] svs(sm)[idxs[t] as int], cv(c), f) by {
        let e = ns[t];
        let i = idxs[t];
        assert(svs(sm)[i as int] == sv(sm[i as int]));
        if exists|jj: int| 0 <= jj < n && g.gnm@[jj] == e.1 && g.gk@[jj] != NONE {
            let jj = choose|jj: int| 0 <= jj < n && g.gnm@[jj] == e.1 && g.gk@[jj] != NONE && i as int == node(jj, e.0);
            assert(adj.contains(node(jj, e.0) as usize)) by {
                assert(ns[t] == (e.0, g.gnm@[jj]));
            }
            let tt = choose|tt: int| 0 <= tt < adj.len() && adj[tt] == node(jj, e.0) as usize;
            assert(earlier(ord, k, gr.adj@[ord[k] as int]@[tt]));
            let i0 = choose|i0: int| 0 <= i0 < k && #[trigger] ord[i0] == gr.adj@[ord[k] as int]@[tt];
            assert(ord[i0] == i);
            assert(stable_at(x, nv(g, ord[i0] as int), sv(sm[ord[i0] as int]), cv(c), f));
            assert(nv(g, i as int) == e) by {
                assert((i as int) / 2 == jj);
                assert(((i as int) % 2 == 1) == e.0);
            }
        } else {
            assert(i as int == 2 * n);
            assert(!ge_declares(x, e.1)) by {
                if ge_declares(x, e.1) {
                    let jj = choose|jj: int| 0 <= jj < n && g.gnm@[jj] == e.1;
                    assert(g.gk@[jj] != NONE);
                }
            }
            lemma_no_rt(x, bs, e.1);
            lemma_stable_none(x, e, cv(c));
            lemma_stable_mono(x, e, Some((0nat, 0nat, 0nat)), cv(c), 1, f);
        }
    }
}

/// What one node's summary may cost: its replacement text's reading and lookups.
pub open spec fn node_cost(l: int, lg: int) -> int {
    48 * l + 400 + (lg + 1) * (5 * l) + 3 * l + 2
}

/// **The summaries of the marked nodes, in the topological order `ord`**: each node's from its
/// children's (`node_summ`), all stable from one fuel `res.1` on (`sums_at`). An entry without a
/// replacement text measures nothing. At most an iteration and a push per entry and the extra one, and per
/// node in the order its replacement text's reading and lookups, two steps more, and the set.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
// `gr` is read only by the contract and the proof, which normal builds erase.
#[allow(clippy::type_complexity, clippy::too_many_arguments, unused_variables)]
pub fn summaries(
    gr: &RGraph,
    rts: &[Option<Vec<u32>>],
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    ord: &[usize],
    c: (u128, u128, u128),
    Ghost(x): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(marks): Ghost<Seq<bool>>,
) -> (res: (Vec<Sx>, Ghost<nat>, Ghost<nat>))
    requires
        path_ctx(gr, rts@, g, x, bs),
        names_ok(nl, ids@, g, x),
        topo_ok(gr.adj@, marks, ord@),
        caps_ok(c),
    ensures
        sums_at(x, g, ord@, res.0@, c, ord@.len() as int, res.1@),
        res.1@ >= 1,
        res.2@ <= 4 * g.gnm@.len() + 3 + ord@.len() * 404 + (52 + 5 * (clog(nl.v@.len() as nat) + 1)) * (2 * rw(rts@, rts@.len() as int)),
{
    hide(path_ctx);
    hide(topo_ok);
    hide(node_cost);
    let n = g.gk.len();
    proof {
        reveal(path_ctx);
        assert(rts@.len() == g.gnm@.len());
        assert(g.gk@.len() == g.gnm@.len()) by {
            reveal(tab_ok);
        }
    }
    let mut sm: Vec<Sx> = Vec::new();
    let mut z: usize = 0;
    while z < 2 * n + 1
        invariant
            n < usize::MAX / 2,
            z <= 2 * n + 1,
            sm@.len() == z,
            forall|i: int| 0 <= i < z ==> #[trigger] sm@[i] == Some((0u128, 0u128, 0u128)),
        decreases 2 * n + 1 - z,
    {
        sm.push(Some((0, 0, 0)));
        z += 1;
    }
    let ghost lg = clog(nl.v@.len() as nat) as int;
    let ghost mut f: nat = 1;
    let ghost mut done: Seq<bool> = Seq::new(2 * n as nat, |_i: int| false);
    // The fill: an iteration and a push per entry.
    let ghost mut cost: int = 2 * (2 * n + 1);
    proof {
        assert(all_le_c(svs(sm@), cv(c)));
        assert(sums_at(x, g, ord@, sm@, c, 0, f));
        assert(wsum(rts@, done, 2 * n) == 0) by {
            lemma_wsum_zero(rts@, done, 2 * n);
        }
    }
    let mut k: usize = 0;
    while k < ord.len()
        invariant
            path_ctx(gr, rts@, g, x, bs),
            names_ok(nl, ids@, g, x),
            topo_ok(gr.adj@, marks, ord@),
            caps_ok(c),
            n == g.gnm@.len(),
            n == rts@.len(),
            k <= ord@.len(),
            f >= 1,
            sums_at(x, g, ord@, sm@, c, k as int, f),
            lg == clog(nl.v@.len() as nat) as int,
            done.len() == 2 * n,
            forall|v: int| 0 <= v < 2 * n ==> (#[trigger] done[v] <==> exists|i: int| 0 <= i < k && ord@[i] as int == v),
            0 <= cost <= 2 * (2 * n + 1) + k * 404 + (52 + 5 * (lg + 1)) * wsum(rts@, done, 2 * n),
        decreases ord@.len() - k,
    {
        let v = ord[k];
        proof {
            reveal(topo_ok);
            reveal(path_ctx);
            assert((v as int) < gr.adj@.len());
            assert(gr.adj@.len() == 2 * n) by {
                reveal(graph_at);
            }
            assert(!done[v as int]) by {
                if done[v as int] {
                    let i = choose|i: int| 0 <= i < k && ord@[i] as int == v as int;
                    assert(ord@[i] != ord@[k as int]);
                }
            }
        }
        let j = v / 2;
        let a = v % 2 == 1;
        let ghost sm0 = sm@;
        let ghost nm = g.gnm@[j as int];
        proof {
            assert(v as int == node(j as int, a));
            assert(nv(g, v as int) == (a, nm));
            reveal(path_ctx);
            lemma_rt_unique(rts@, g, x, bs, j as int);
        }
        let (o, Ghost(cn)) = match &rts[j] {
            None => {
                proof {
                    lemma_stable_none(x, (a, nm), cv(c));
                    lemma_stable_mono(x, (a, nm), Some((0nat, 0nat, 0nat)), cv(c), 1, f + 1);
                }
                (Some((0u128, 0u128, 0u128)), Ghost(1nat))
            },
            Some(r) => {
                proof {
                    reveal(path_ctx);
                    crate::pframe::lemma_rtx(gr.rw@, rts@, j as int);
                }
                let (o, Ghost(w), Ghost(cn)) = node_summ(r.as_slice(), a, &gr.rw[j], sm.as_slice(), nl, ids, g, c, Ghost(x));
                proof {
                    reveal(path_ctx);
                    match w {
                        None => {
                            lemma_stable_noref(x, a, nm, r@, cv(c));
                            lemma_stable_mono(x, (a, nm), None, cv(c), 1, f + 1);
                        },
                        Some((ns, idxs)) => {
                            lemma_children_stable(gr, rts@, g, x, bs, marks, ord@, sm0, c, k as int, f, r@, ns, idxs);
                            lemma_stable_node(x, a, nm, r@, ns, svs(sm0), idxs, cv(c), f);
                        },
                    }
                    assert(rl(rts@, j as int) == r@.len());
                    assert(cn <= node_cost(r@.len() as int, lg)) by {
                        reveal(node_cost);
                    }
                }
                (o, Ghost(cn))
            },
        };
        sm.set(v, o);
        proof {
            let l = rl(rts@, j as int);
            assert(l >= 0);
            assert(cn <= node_cost(l, lg)) by {
                reveal(node_cost);
            }
            assert(node_cost(l, lg) <= 402 + (52 + 5 * (lg + 1)) * l) by {
                reveal(node_cost);
                assert(48 * l + 400 + (lg + 1) * (5 * l) + 3 * l + 2 <= 402 + (52 + 5 * (lg + 1)) * l) by (nonlinear_arith)
                    requires
                        l >= 0,
                        lg >= 0,
                ;
            }
            let done0 = done;
            lemma_wsum_update(rts@, done0, v as int, 2 * n);
            done = done0.update(v as int, true);
            assert((52 + 5 * (lg + 1)) * wsum(rts@, done, 2 * n) == (52 + 5 * (lg + 1)) * wsum(rts@, done0, 2 * n) + (52 + 5 * (lg
                + 1)) * l) by (nonlinear_arith)
                requires
                    wsum(rts@, done, 2 * n) == wsum(rts@, done0, 2 * n) + l,
            ;
            cost = cost + cn + 2;
            assert forall|vv: int| 0 <= vv < 2 * n implies (#[trigger] done[vv] <==> exists|i: int| 0 <= i < k + 1 && ord@[i] as int == vv) by {
                if vv != v as int {
                    if exists|i: int| 0 <= i < k + 1 && ord@[i] as int == vv {
                        let i = choose|i: int| 0 <= i < k + 1 && ord@[i] as int == vv;
                        assert(i < k);
                    }
                } else {
                    assert(ord@[k as int] as int == vv);
                }
            }
            // The other entries keep their summaries, still stable one fuel later.
            assert(sm@.len() == 2 * n + 1);
            assert(sm@[2 * n as int] == Some((0u128, 0u128, 0u128)));
            assert(all_le_c(svs(sm@), cv(c))) by {
                assert forall|vv: int| 0 <= vv < sm@.len() implies le_c(#[trigger] svs(sm@)[vv], cv(c)) by {
                    if vv != v as int {
                        assert(svs(sm@)[vv] == svs(sm0)[vv]);
                    }
                }
            }
            assert forall|i: int| 0 <= i < k + 1 implies stable_at(x, nv(g, #[trigger] ord@[i] as int), sv(sm@[ord@[i] as int]), cv(c), f + 1) by {
                if i < k {
                    assert(ord@[i] != ord@[k as int]);
                    assert(sm@[ord@[i] as int] == sm0[ord@[i] as int]);
                    lemma_stable_mono(x, nv(g, ord@[i] as int), sv(sm0[ord@[i] as int]), cv(c), f, f + 1);
                }
            }
            f = f + 1;
        }
        k += 1;
    }
    proof {
        lemma_wsum_le(rts@, done, n as int);
        lemma_rlsum_rw(rts@, n as int);
        let w = wsum(rts@, done, 2 * n);
        assert((52 + 5 * (lg + 1)) * w <= (52 + 5 * (lg + 1)) * (2 * rw(rts@, rts@.len() as int))) by (nonlinear_arith)
            requires
                0 <= w <= 2 * rw(rts@, rts@.len() as int),
                lg >= 0,
        ;
    }
    (sm, Ghost(f), Ghost((cost + 1) as nat))
}

/// Nothing done weighs nothing.
pub proof fn lemma_wsum_zero(rts: Seq<Option<Vec<u32>>>, done: Seq<bool>, m: int)
    requires
        0 <= m <= done.len(),
        forall|v: int| 0 <= v < done.len() ==> !#[trigger] done[v],
    ensures
        wsum(rts, done, m) == 0,
    decreases m,
{
    if m > 0 {
        lemma_wsum_zero(rts, done, m - 1);
    }
}

// --- The roots -------------------------------------------------------------------------------------

/// **The summary of the roots `sp` of `r`, as spans** (the document element's references, or a
/// default value's), from the summaries of the marked nodes: of their measures at any fuel
/// (`interp::measure::msr`), the form the spec's checker decides the limits from
/// (`lemma_split_exceeds_msr`). The roots' nodes `roots` are marked, so listed in `ord`.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
#[allow(clippy::too_many_arguments)]
pub fn roots_summ(
    r: &[u32],
    sp: &[(bool, usize, usize)],
    rs: Option<&[Option<usize>]>,
    sm: &[Sx],
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    c: (u128, u128, u128),
    Ghost(x): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(f): Ghost<nat>,
    Ghost(adj): Ghost<Seq<Vec<usize>>>,
    Ghost(marks): Ghost<Seq<bool>>,
    Ghost(ord): Ghost<Seq<usize>>,
    Ghost(roots): Ghost<Seq<usize>>,
) -> (res: (Sx, Ghost<nat>))
    requires
        rs matches Some(v) ==> crate::rgraph::rs_ok(nl, r@, sp@, v@),
        tab_ok(g, x),
        atoms_ok(x, bs),
        names_ok(nl, ids@, g, x),
        g.gnm@.len() < usize::MAX / 2,
        caps_ok(c),
        sums_at(x, g, ord, sm@, c, ord.len() as int, f),
        f >= 1,
        topo_ok(adj, marks, ord),
        adj.len() == 2 * g.gnm@.len(),
        edges_ok(roots, spans_view(r@, sp@), g),
        forall|t: int| 0 <= t < roots.len() ==> marks[#[trigger] roots[t] as int],
        forall|t: int| 0 <= t < sp@.len() ==> (#[trigger] sp@[t]).1 <= sp@[t].2 <= r@.len(),
    ensures
        summ_ok(msr(x, spans_view(r@, sp@)), sv(res.0), cv(c)),
        le_c(sv(res.0), cv(c)),
        res.1@ <= (clog(nl.v@.len() as nat) + 1) * (ssum(sp@) + 4 * sp@.len()) + 3 * sp@.len() + 1,
{
    hide(topo_ok);
    let (acc, Ghost(idxs), Ghost(cost)) = spans_summ(r, sp, rs, sm, nl, ids, g, c, Ghost(x));
    proof {
        let ns = spans_view(r@, sp@);
        let n = g.gnm@.len() as int;
        assert forall|t: int| 0 <= t < idxs.len() implies stable_at(x, ns[t], #[trigger] svs(sm@)[idxs[t] as int], cv(c), f) by {
            let e = ns[t];
            let i = idxs[t];
            assert(svs(sm@)[i as int] == sv(sm@[i as int]));
            if exists|jj: int| 0 <= jj < n && g.gnm@[jj] == e.1 && g.gk@[jj] != NONE {
                let jj = choose|jj: int| 0 <= jj < n && g.gnm@[jj] == e.1 && g.gk@[jj] != NONE && i as int == node(jj, e.0);
                assert(roots.contains(node(jj, e.0) as usize)) by {
                    assert(ns[t] == (e.0, g.gnm@[jj]));
                }
                let tt = choose|tt: int| 0 <= tt < roots.len() && roots[tt] == node(jj, e.0) as usize;
                assert(marks[roots[tt] as int]);
                assert(listed(ord, i as int)) by {
                    reveal(topo_ok);
                }
                let i0 = choose|i0: int| 0 <= i0 < ord.len() && #[trigger] ord[i0] as int == i as int;
                assert(stable_at(x, nv(g, ord[i0] as int), sv(sm@[ord[i0] as int]), cv(c), f));
                assert(nv(g, i as int) == e) by {
                    assert((i as int) / 2 == jj);
                    assert(((i as int) % 2 == 1) == e.0);
                }
            } else {
                assert(i as int == 2 * n);
                assert(!ge_declares(x, e.1)) by {
                    if ge_declares(x, e.1) {
                        let jj = choose|jj: int| 0 <= jj < n && g.gnm@[jj] == e.1;
                        assert(g.gk@[jj] != NONE);
                    }
                }
                lemma_no_rt(x, bs, e.1);
                lemma_stable_none(x, e, cv(c));
                lemma_stable_mono(x, e, Some((0nat, 0nat, 0nat)), cv(c), 1, f);
            }
        }
        assert forall|gg: nat| gg >= f implies summ_ok(of_refs(#[trigger] measure_at(x, gg), ns), sv(acc), cv(c)) by {
            assert forall|t: int| 0 <= t < idxs.len() implies summ_ok(at_ref(measure_at(x, gg), ns[t]), #[trigger] svs(sm@)[idxs[t] as int], cv(c)) by {
                assert(stable_at(x, ns[t], svs(sm@)[idxs[t] as int], cv(c), f));
            }
            assert forall|t: int| 0 <= t < idxs.len() implies (#[trigger] idxs[t] as int) < svs(sm@).len() by {}
            lemma_seq_summ(measure_at(x, gg), svs(sm@), idxs, ns, cv(c));
        }
        lemma_msr_summ(x, ns, f, sv(acc), cv(c));
    }
    (acc, Ghost(cost))
}

/// What `measure_roots` may cost, for a graph of `n` entries whose replacement texts weigh `w`,
/// roots read from a text of length `l`, and lookups in `lg` steps.
pub open spec fn mr_cost(n: int, w: int, l: int, lg: int) -> int {
    2 * (lg + 1) * (5 * l) + 7 * l + 834 * n + (108 + 10 * (lg + 1)) * w + 10
}

/// **The summary of the roots `sp` of `r` over the graph `gr`**, or none when a node they reach lies
/// on a cycle: their nodes, the search from them (`reach_marks`), a topological order of what it
/// marks (`cycles::topo_order`), the nodes' summaries in that order (`summaries`), and the roots'
/// (`roots_summ`).
#[allow(clippy::too_many_arguments, clippy::type_complexity, clippy::ptr_arg)]
pub fn measure_roots(
    r: &[u32],
    sp: &Spans,
    gr: &RGraph,
    rts: &[Option<Vec<u32>>],
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    c: (u128, u128, u128),
    Ghost(x): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
) -> (res: (Option<Sx>, Ghost<Seq<usize>>, Ghost<Seq<bool>>, Ghost<nat>))
    requires
        path_ctx(gr, rts@, g, x, bs),
        names_ok(nl, ids@, g, x),
        graph_ok(gr.adj@),
        gr.adj@.len() == 2 * rts@.len(),
        esum(gr.adj@, gr.adj@.len() as int) <= 2 * rw(rts@, rts@.len() as int),
        caps_ok(c),
        forall|t: int| 0 <= t < sp@.len() ==> (#[trigger] sp@[t]).1 <= sp@[t].2 <= r@.len(),
        sp@.len() <= r@.len(),
        ssum(sp@) <= r@.len(),
    ensures
        edges_ok(res.1@, spans_view(r@, sp@), g),
        res.2@.len() == gr.adj@.len(),
        forall|v: int| 0 <= v < gr.adj@.len() ==> (#[trigger] res.2@[v] <==> reach_from(gr.adj@, res.1@, v)),
        res.0 is None ==> marked_cycle(gr.adj@, res.2@),
        res.0 matches Some(o) ==> summ_ok(msr(x, spans_view(r@, sp@)), sv(o), cv(c)) && le_c(sv(o), cv(c)),
        res.3@ <= mr_cost(rts@.len() as int, rw(rts@, rts@.len() as int), r@.len() as int, clog(nl.v@.len() as nat) as int),
{
    proof {
        reveal(path_ctx);
    }
    let (roots, _, Ghost(c1)) = span_nodes(r, sp, nl, ids, g, Ghost(x));
    measure_from(r, sp, None, roots.as_slice(), Ghost(c1), gr, rts, nl, ids, g, c, Ghost(x), Ghost(bs))
}

/// `measure_roots` from the nodes `roots` of the roots `sp`, found already at the cost `c1`
/// (`rgraph::span_nodes`): the document element's, kept in the expansion stage's graph.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
#[allow(clippy::too_many_arguments, clippy::type_complexity, clippy::ptr_arg)]
pub fn measure_from(
    r: &[u32],
    sp: &Spans,
    rs: Option<&[Option<usize>]>,
    roots: &[usize],
    Ghost(c1): Ghost<nat>,
    gr: &RGraph,
    rts: &[Option<Vec<u32>>],
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    c: (u128, u128, u128),
    Ghost(x): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
) -> (res: (Option<Sx>, Ghost<Seq<usize>>, Ghost<Seq<bool>>, Ghost<nat>))
    requires
        rs matches Some(v) ==> crate::rgraph::rs_ok(nl, r@, sp@, v@),
        path_ctx(gr, rts@, g, x, bs),
        names_ok(nl, ids@, g, x),
        graph_ok(gr.adj@),
        gr.adj@.len() == 2 * rts@.len(),
        esum(gr.adj@, gr.adj@.len() as int) <= 2 * rw(rts@, rts@.len() as int),
        caps_ok(c),
        forall|t: int| 0 <= t < sp@.len() ==> (#[trigger] sp@[t]).1 <= sp@[t].2 <= r@.len(),
        sp@.len() <= r@.len(),
        ssum(sp@) <= r@.len(),
        edges_ok(roots@, spans_view(r@, sp@), g),
        roots@.len() <= sp@.len(),
        c1 <= (clog(nl.v@.len() as nat) + 1) * (ssum(sp@) + 4 * sp@.len()) + 3 * sp@.len() + 1,
    ensures
        edges_ok(res.1@, spans_view(r@, sp@), g),
        res.2@.len() == gr.adj@.len(),
        forall|v: int| 0 <= v < gr.adj@.len() ==> (#[trigger] res.2@[v] <==> reach_from(gr.adj@, res.1@, v)),
        res.0 is None ==> marked_cycle(gr.adj@, res.2@),
        res.0 matches Some(o) ==> summ_ok(msr(x, spans_view(r@, sp@)), sv(o), cv(c)) && le_c(sv(o), cv(c)),
        res.3@ <= mr_cost(rts@.len() as int, rw(rts@, rts@.len() as int), r@.len() as int, clog(nl.v@.len() as nat) as int),
{
    hide(path_ctx);
    hide(edges_ok);
    hide(mr_cost);
    let ghost n = rts@.len() as int;
    let ghost w = rw(rts@, rts@.len() as int);
    let ghost lg = clog(nl.v@.len() as nat) as int;
    proof {
        reveal(path_ctx);
        assert(tab_ok(g, x) && g.gnm@.len() < usize::MAX / 2 && rts@.len() == g.gnm@.len());
        crate::dfltall::lemma_rw_nonneg(rts@, n);
    }
    proof {
        assert forall|q: int| 0 <= q < roots@.len() implies (#[trigger] roots@[q] as int) < gr.adj@.len() by {
            reveal(edges_ok);
        }
    }
    let (marks, Ghost(c2)) = reach_marks(gr.adj.as_slice(), roots);
    proof {
        crate::norec::lemma_marks_closed(gr.adj@, roots@, marks@);
    }
    let (ord, Ghost(c3)) = topo_order(gr.adj.as_slice(), marks.as_slice());
    let ghost mk = marks@;
    match ord {
        None => {
            proof {
                assert(c1 + c2 + c3 + 1 <= mr_cost(n, w, r@.len() as int, lg)) by {
                    reveal(mr_cost);
                    lemma_mr_parts(sp@, r@.len() as int, n, w, lg, c1 as int, c2 as int, c3 as int, 0, 0, 0);
                }
            }
            (None, Ghost(roots@), Ghost(mk), Ghost((c1 + c2 + c3 + 1) as nat))
        },
        Some(ord) => {
            let (sm, Ghost(f), Ghost(c4)) = summaries(gr, rts, nl, ids, g, &ord, c, Ghost(x), Ghost(bs), Ghost(mk));
            proof {
                reveal(path_ctx);
                assert forall|t: int| 0 <= t < roots@.len() implies mk[#[trigger] roots@[t] as int] by {
                    assert(reach_from(gr.adj@, roots@, roots@[t] as int));
                }
            }
            let (o, Ghost(c5)) = roots_summ(r, sp, rs, sm.as_slice(), nl, ids, g, c, Ghost(x), Ghost(bs), Ghost(f), Ghost(gr.adj@), Ghost(mk), Ghost(ord@), Ghost(roots@));
            proof {
                assert(c1 + c2 + c3 + c4 + c5 + 1 <= mr_cost(n, w, r@.len() as int, lg)) by {
                    reveal(mr_cost);
                    reveal(topo_ok);
                    lemma_mr_parts(sp@, r@.len() as int, n, w, lg, c1 as int, c2 as int, c3 as int, c4 as int, c5 as int, ord@.len() as int);
                }
            }
            (Some(o), Ghost(roots@), Ghost(mk), Ghost((c1 + c2 + c3 + c4 + c5 + 1) as nat))
        },
    }
}

/// The parts of `measure_roots`' cost add up within `mr_cost`.
pub proof fn lemma_mr_parts(sp: Seq<(bool, usize, usize)>, l: int, n: int, w: int, lg: int, c1: int, c2: int, c3: int, c4: int, c5: int, k: int)
    requires
        ssum(sp) <= l,
        sp.len() <= l,
        lg >= 0,
        n >= 0,
        w >= 0,
        0 <= k <= 2 * n,
        c1 <= (lg + 1) * (ssum(sp) + 4 * sp.len()) + 3 * sp.len() + 1,
        c2 <= 4 * (2 * n) + sp.len() + 2 * w + 1,
        c3 <= 7 * (2 * n) + 2 * w + 1,
        0 <= c4 <= 4 * n + 3 + k * 404 + (52 + 5 * (lg + 1)) * (2 * w),
        0 <= c5 <= (lg + 1) * (ssum(sp) + 4 * sp.len()) + 3 * sp.len() + 1,
    ensures
        c1 + c2 + c3 + c4 + c5 + 1 <= mr_cost(n, w, l, lg),
{
    assert((lg + 1) * (ssum(sp) + 4 * sp.len()) <= (lg + 1) * (5 * l)) by (nonlinear_arith)
        requires
            ssum(sp) <= l,
            sp.len() <= l,
            lg >= 0,
    ;
    assert(k * 404 <= 808 * n) by (nonlinear_arith)
        requires
            0 <= k <= 2 * n,
    ;
    assert((52 + 5 * (lg + 1)) * (2 * w) == (104 + 10 * (lg + 1)) * w) by (nonlinear_arith);
    assert((108 + 10 * (lg + 1)) * w == (104 + 10 * (lg + 1)) * w + 4 * w) by (nonlinear_arith);
    assert(2 * (lg + 1) * (5 * l) == (lg + 1) * (5 * l) + (lg + 1) * (5 * l)) by (nonlinear_arith);
}

} // verus!
