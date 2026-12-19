//! The defaults of the start tags each entity reads, measured (decision 0018, step 7: the budget
//! over the tree): each replacement text the document element reaches in content is read once,
//! as an element wrapped around it (`rtrefs::wrap_x`, `element::rec_element`), and its names trace
//! summarized (`dwalk::meas_walk`) after those of the entities it references in content, in a
//! topological order of the reference graph. What a reference reads is its replacement text's names
//! trace measured (`treesum::lemma_tm_rt`), so each entity's summary is that of `treesum::tm`.

use crate::atts::Att;
use crate::badnames::Names;
#[cfg(verus_only)]
use crate::dtag::tcap;
#[cfg(verus_only)]
use crate::dwalk::{all_read, dw_rate, qi, walk_ctx};
use crate::firstdef::BGroup;
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::nametrace::ev_seg;
#[cfg(verus_only)]
use crate::treesum::fold_ms;
use pruvo_spec::interp::measure::Sx;
#[cfg(verus_only)]
use pruvo_spec::interp::measure::{le_c, summ_ok, sv};
#[cfg(verus_only)]
use pruvo_spec::interp::treeitems::{is_names_content, names_of_content};
use vstd::prelude::*;

verus! {

/// What one replacement text may cost: its wrapping, its reading, and the walk.
pub open spec fn ent_cost(rate: nat, len: int) -> int {
    (rate + 42) * (len + 9)
}

/// **The summary of the names trace of the replacement text `r`** (`dwalk::qi`), when it is [43]
/// `content`: read as an element wrapped around it, then walked from its first event.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
pub fn ent_one(
    r: &[u32],
    o: &[u32],
    gs: &[BGroup],
    ge: &[Att],
    tots: &[(u128, u128, u128, u128)],
    sums: &[Sx],
    c: (u128, u128, u128),
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    sm: &[Sx],
    Ghost(sa): Ghost<bool>,
    Ghost(x0): Ghost<Seq<u32>>,
    Ghost(k): Ghost<nat>,
    Ghost(l): Ghost<nat>,
    Ghost(x): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>,
) -> (res: (Sx, Ghost<nat>))
    requires
        r@.len() + 9 <= l,
        walk_ctx(o@, gs@, ge@, tots@, sums@, c, sa, x0, k, nl, ids@, g, x, bs, sm@, ok),
    ensures
        pruvo_spec::element::p_content()(r@) ==> is_names_content(r@, names_of_content(r@)),
        pruvo_spec::element::p_content()(r@) && all_read(x, ok, names_of_content(r@)) ==> summ_ok(
            fold_ms(qi(sa, x0, x, c.0 as nat), names_of_content(r@)),
            sv(res.0),
            tcap(c),
        ),
        le_c(sv(res.0), tcap(c)),
        res.1@ <= ent_cost(dw_rate(l, k, nl.v@.len() as nat), r@.len() as int),
{
    hide(walk_ctx);
    hide(dw_rate);
    hide(crate::element::tiles);
    hide(crate::element::tags_atts);
    hide(pruvo_spec::element::p_content);
    hide(pruvo_spec::element::p_element);
    hide(fold_ms);
    hide(qi);
    let ghost rate = dw_rate(l, k, nl.v@.len() as nat);
    let (w, Ghost(c0)) = crate::rtrefs::wrap_x(r);
    let (e, evs, atts, Ghost(c1)) = crate::element::rec_element(w.as_slice(), 0);
    let len = w.len();
    let ok_el = match e {
        Some(j) => j == len,
        None => false,
    };
    proof {
        crate::rtrefs::lemma_wrap(r@);
        assert(w@.subrange(0, w@.len() as int) =~= w@);
        assert(ok_el == pruvo_spec::element::p_element()(w@));
        assert(w@.len() == r@.len() + 7);
        assert(c1 <= 40 * (len as int) + 56);
        assert((rate + 42) * (r@.len() + 9) >= 42 * (r@.len() + 9)) by (nonlinear_arith);
    }
    if !ok_el {
        proof {
            assert(le_c(Some((0nat, 0nat, 0nat)), tcap(c)));
        }
        return (Some((0, 0, 0)), Ghost(c0 + c1 + 1));
    }
    proof {
        crate::nametrace::lemma_rt_names(r@, evs@);
        crate::nstree::lemma_names_of_wrap(r@, evs@);
    }
    let (acc, Ghost(c2)) = crate::dwalk::meas_walk(
        w.as_slice(),
        evs.as_slice(),
        atts.as_slice(),
        1,
        o,
        gs,
        ge,
        tots,
        sums,
        c,
        nl,
        ids,
        g,
        sm,
        Ghost(0),
        Ghost(len as int),
        Ghost(sa),
        Ghost(x0),
        Ghost(k),
        Ghost(l),
        Ghost(x),
        Ghost(bs),
        Ghost(ok),
    );
    proof {
        assert(c2 <= rate * (len as int) + 1);
        assert(rate * (len as int) + 42 * (len as int) + 2 * rate + 84 <= (rate + 42) * (r@.len() + 9)) by (nonlinear_arith)
            requires
                len == r@.len() + 7,
        ;
        assert(rate >= 1) by {
            reveal(dw_rate);
        }
    }
    (acc, Ghost(c0 + c1 + c2 + 1))
}

/// The names done before position `k` of the order `ord`, and every name nothing declares.
pub open spec fn okd(x: Seq<u32>, g: &GeTab, ord: Seq<usize>, k: int) -> spec_fn(Seq<u32>) -> bool {
    |m: Seq<u32>| !crate::gebinds::ge_declares(x, m) || exists|i0: int, j2: int|
        0 <= i0 < k && 0 <= j2 < g.gnm@.len() && #[trigger] ord[i0] as int == crate::rgraph::node(j2, false) && #[trigger] g.gnm@[j2] == m
}

/// **A name the replacement text at node `ord[k]` reads in content comes earlier in the order**,
/// when something declares it.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_child_done(
    gr: &crate::rgraph::RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    x: Seq<u32>,
    bs: Seq<int>,
    marks: Seq<bool>,
    ord: Seq<usize>,
    k: int,
    j: int,
    m: Seq<u32>,
)
    requires
        crate::rgraph::path_ctx(gr, rts, g, x, bs),
        crate::cycles::topo_ok(gr.adj@, marks, ord),
        0 <= k < ord.len(),
        0 <= j < g.gnm@.len(),
        ord[k] as int == crate::rgraph::node(j, false),
        rts[j] is Some,
        is_names_content(rts[j]->Some_0@, names_of_content(rts[j]->Some_0@)),
        names_of_content(rts[j]->Some_0@).contains(m),
        pruvo_spec::interp::treeitems::is_nm(m),
        crate::gebinds::ge_declares(x, m),
    ensures
        okd(x, g, ord, k)(m),
{
    hide(crate::cycles::topo_ok);
    let r = rts[j]->Some_0@;
    let n = g.gnm@[j];
    let u = names_of_content(r);
    assert(crate::rgraph::tab_ok(g, x) && pruvo_spec::interp::unique::atoms_ok(x, bs) && rts.len() == g.gnm@.len()) by {
        reveal(crate::rgraph::path_ctx);
    }
    assert(forall|i2: int| 0 <= i2 < rts.len() ==> #[trigger] crate::gerts::rt_ok(rts, g, x, i2)) by {
        reveal(crate::rgraph::path_ctx);
    }
    crate::rgraph::lemma_rt_of(rts, g, x, bs, j, r);
    assert(pruvo_spec::expansion::rt_of(x, n, r));
    let us = |a: Seq<u32>| u;
    let ok1 = |a: Seq<u32>| a == n;
    assert(pruvo_spec::interp::treeitems::nt_tr(x, us, ok1)) by {
        assert forall|n2: Seq<u32>, r2: Seq<u32>| ok1(n2) && #[trigger] pruvo_spec::expansion::rt_of(x, n2, r2) implies exists|d: nat|
            #[trigger] pruvo_spec::interp::tracerel::g_content(
                pruvo_spec::interp::treeitems::g_names(),
                pruvo_spec::interp::tracerel::g_at(pruvo_spec::interp::treeitems::g_names(), d),
            )(r2, us(n2)) by {
            pruvo_spec::interp::entities::lemma_rt_of_unique(x, n, r, r2);
            let d = choose|d: nat|
                #[trigger] pruvo_spec::interp::tracerel::g_content(
                    pruvo_spec::interp::treeitems::g_names(),
                    pruvo_spec::interp::tracerel::g_at(pruvo_spec::interp::treeitems::g_names(), d),
                )(r, u);
            assert(us(n2) == u);
            assert(pruvo_spec::interp::tracerel::g_content(
                pruvo_spec::interp::treeitems::g_names(),
                pruvo_spec::interp::tracerel::g_at(pruvo_spec::interp::treeitems::g_names(), d),
            )(r2, us(n2)));
        }
    }
    pruvo_spec::interp::itemreach::lemma_edge(x, us, ok1, n, m);
    let q = choose|q: int| 0 <= q < u.len() && u[q] == m;
    assert(pruvo_spec::expansion::ref_edge(x, false, n, false, m));
    let (r1, ns1, k1) = choose|r1: Seq<u32>, ns1: Seq<pruvo_spec::interp::refscan::RefT>, k1: int|
        pruvo_spec::expansion::rt_of(x, n, r1) && #[trigger] pruvo_spec::expansion::rt_refs(false, r1, ns1) && 0 <= k1 < ns1.len() && #[trigger] ns1[k1] == (false, m);
    pruvo_spec::interp::entities::lemma_rt_of_unique(x, n, r, r1);
    let v = ord[k] as int;
    assert(gr.adj@.len() == 2 * rts.len() && crate::rgraph::node_ok(gr, rts, g, j, false)) by {
        reveal(crate::rgraph::path_ctx);
        reveal(crate::rgraph::graph_at);
    }
    assert(gr.ok@[v]) by {
        if !gr.ok@[v] {
            assert(!pruvo_spec::expansion::rt_refs(false, r, ns1));
        }
    }
    let ns2 = choose|ns2: Seq<pruvo_spec::interp::refscan::RefT>| #[trigger] pruvo_spec::expansion::rt_refs(false, r, ns2) && crate::rgraph::edges_ok(gr.adj@[v]@, ns2, g);
    crate::rgraph::lemma_refs_unique(false, r, ns1, ns2);
    let j2 = choose|j2: int| 0 <= j2 < g.gnm@.len() && g.gnm@[j2] == m;
    assert(g.gk@[j2] != crate::bind::NONE);
    assert(gr.adj@[v]@.contains(crate::rgraph::node(j2, false) as usize)) by {
        assert(ns2[k1] == (false, g.gnm@[j2]));
    }
    let t = choose|t: int| 0 <= t < gr.adj@[v]@.len() && gr.adj@[v]@[t] == crate::rgraph::node(j2, false) as usize;
    assert(crate::cycles::earlier(ord, k, gr.adj@[ord[k] as int]@[t])) by {
        reveal(crate::cycles::topo_ok);
    }
    let i0 = choose|i0: int| 0 <= i0 < k && #[trigger] ord[i0] == gr.adj@[ord[k] as int]@[t];
    assert(ord[i0] as int == crate::rgraph::node(j2, false));
}

} // verus!
