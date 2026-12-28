//! The defaults of the start tags each entity reads, measured (decision 0018, step 7: the budget
//! over the tree): each replacement text the document element reaches in content is read once,
//! as an element wrapped around it (`pframe::rt_one`, made once with the graph), and its names trace
//! summarized (`dwalk::meas_walk`) after those of the entities it references in content, in a
//! topological order of the reference graph. What a reference reads is its replacement text's names
//! trace measured (`treesum::lemma_tm_rt`), so each entity's summary is that of `treesum::tm`.

use crate::atts::Att;
use crate::badnames::Names;
#[cfg(verus_only)]
use crate::dtag::tcap;
#[cfg(verus_only)]
use crate::dtag::tp;
#[cfg(verus_only)]
use crate::dwalk::{all_read, dw_rate, ptag, qi, sm_ok, walk_base, walk_ctx};
use crate::firstdef::BGroup;
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::nametrace::ev_seg;
use crate::pframe::RtW;
#[cfg(verus_only)]
use crate::pframe::{rtw_at, rtx_ok};
#[cfg(verus_only)]
use crate::treesum::{fold_ms, has_any, tm};
#[cfg(verus_only)]
use pruvo_xml_spec::defaults::{ref_tags, tag_element_t, tags_at};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::itemreach::content_reach;
use pruvo_xml_spec::interp::measure::Sx;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::measure::{le_c, summ_ok, sv};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treeitems::{is_names_content, names_of_content};
use vstd::prelude::*;

verus! {

/// What one replacement text may cost: its wrapping, its reading, and the walk.
pub open spec fn ent_cost(rate: nat, len: int) -> int {
    (rate + 42) * (len + 9)
}

/// **The summary of the names trace of the replacement text `r`** (`dwalk::qi`), when it is [43]
/// `content`: `xw` is it wrapped and read as an element (`pframe::rt_one`), walked from its first
/// event.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
pub fn ent_one(
    Ghost(r): Ghost<Seq<u32>>,
    xw: &RtW,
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
        r.len() + 9 <= l,
        rtw_at(*xw, r),
        walk_ctx(o@, gs@, ge@, tots@, sums@, c, sa, x0, k, nl, ids@, g, x, bs, sm@, ok),
    ensures
        pruvo_xml_spec::element::p_content()(r) ==> is_names_content(r, names_of_content(r)),
        pruvo_xml_spec::element::p_content()(r) && all_read(x, ok, names_of_content(r)) ==> summ_ok(
            fold_ms(qi(sa, x0, x, c.0 as nat), names_of_content(r)),
            sv(res.0),
            tcap(c),
        ),
        le_c(sv(res.0), tcap(c)),
        res.1@ <= ent_cost(dw_rate(l, k, nl.v@.len() as nat), r.len() as int),
{
    hide(walk_ctx);
    hide(dw_rate);
    hide(crate::element::tiles);
    hide(crate::element::tags_atts);
    hide(pruvo_xml_spec::element::p_content);
    hide(pruvo_xml_spec::element::p_element);
    hide(fold_ms);
    hide(qi);
    let ghost rate = dw_rate(l, k, nl.v@.len() as nat);
    let (w, evs, atts, ok_el) = (&xw.w, &xw.evs, &xw.atts, xw.ok);
    let ghost len = w@.len();
    proof {
        crate::rtrefs::lemma_wrap(r);
        assert((rate + 42) * (r.len() + 9) >= 42 * (r.len() + 9)) by (nonlinear_arith);
    }
    if !ok_el {
        proof {
            assert(le_c(Some((0nat, 0nat, 0nat)), tcap(c)));
        }
        return (Some((0, 0, 0)), Ghost(1));
    }
    proof {
        crate::nametrace::lemma_rt_names(r, evs@);
        crate::nstree::lemma_names_of_wrap(r, evs@);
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
        None,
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
        assert(rate * (len as int) + 42 * (len as int) + 2 * rate + 84 <= (rate + 42) * (r.len() + 9)) by (nonlinear_arith)
            requires
                len == r.len() + 7,
        ;
        assert(rate >= 1) by {
            reveal(dw_rate);
        }
    }
    (acc, Ghost(c2 + 1))
}

/// Whether `m` is declared with a replacement text in the DTD as read `x`.
pub open spec fn has_rt(x: Seq<u32>, m: Seq<u32>) -> bool {
    crate::gebinds::ge_declares(x, m) && exists|r: Seq<u32>| pruvo_xml_spec::expansion::rt_of(x, m, r)
}

/// The names done before position `k` of the order `ord`, and every name with no replacement text.
pub open spec fn okd(x: Seq<u32>, g: &GeTab, ord: Seq<usize>, k: int) -> spec_fn(Seq<u32>) -> bool {
    |m: Seq<u32>| !has_rt(x, m) || exists|i0: int, j2: int|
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
        pruvo_xml_spec::interp::treeitems::is_nm(m),
        crate::gebinds::ge_declares(x, m),
    ensures
        okd(x, g, ord, k)(m),
{
    hide(crate::cycles::topo_ok);
    let r = rts[j]->Some_0@;
    let n = g.gnm@[j];
    let u = names_of_content(r);
    assert(crate::rgraph::tab_ok(g, x) && pruvo_xml_spec::interp::unique::atoms_ok(x, bs) && rts.len() == g.gnm@.len()) by {
        reveal(crate::rgraph::path_ctx);
    }
    assert(forall|i2: int| 0 <= i2 < rts.len() ==> #[trigger] crate::gerts::rt_ok(rts, g, x, i2)) by {
        reveal(crate::rgraph::path_ctx);
    }
    crate::rgraph::lemma_rt_of(rts, g, x, bs, j, r);
    assert(pruvo_xml_spec::expansion::rt_of(x, n, r));
    let us = |a: Seq<u32>| u;
    let ok1 = |a: Seq<u32>| a == n;
    assert(pruvo_xml_spec::interp::treeitems::nt_tr(x, us, ok1)) by {
        assert forall|n2: Seq<u32>, r2: Seq<u32>| ok1(n2) && #[trigger] pruvo_xml_spec::expansion::rt_of(x, n2, r2) implies exists|d: nat|
            #[trigger] pruvo_xml_spec::interp::tracerel::g_content(
                pruvo_xml_spec::interp::treeitems::g_names(),
                pruvo_xml_spec::interp::tracerel::g_at(pruvo_xml_spec::interp::treeitems::g_names(), d),
            )(r2, us(n2)) by {
            pruvo_xml_spec::interp::entities::lemma_rt_of_unique(x, n, r, r2);
            let d = choose|d: nat|
                #[trigger] pruvo_xml_spec::interp::tracerel::g_content(
                    pruvo_xml_spec::interp::treeitems::g_names(),
                    pruvo_xml_spec::interp::tracerel::g_at(pruvo_xml_spec::interp::treeitems::g_names(), d),
                )(r, u);
            assert(us(n2) == u);
            assert(pruvo_xml_spec::interp::tracerel::g_content(
                pruvo_xml_spec::interp::treeitems::g_names(),
                pruvo_xml_spec::interp::tracerel::g_at(pruvo_xml_spec::interp::treeitems::g_names(), d),
            )(r2, us(n2)));
        }
    }
    pruvo_xml_spec::interp::itemreach::lemma_edge(x, us, ok1, n, m);
    let q = choose|q: int| 0 <= q < u.len() && u[q] == m;
    assert(pruvo_xml_spec::expansion::ref_edge(x, false, n, false, m));
    let (r1, ns1, k1) = choose|r1: Seq<u32>, ns1: Seq<pruvo_xml_spec::interp::refscan::RefT>, k1: int|
        pruvo_xml_spec::expansion::rt_of(x, n, r1) && #[trigger] pruvo_xml_spec::expansion::rt_refs(false, r1, ns1) && 0 <= k1 < ns1.len() && #[trigger] ns1[k1] == (false, m);
    pruvo_xml_spec::interp::entities::lemma_rt_of_unique(x, n, r, r1);
    let v = ord[k] as int;
    assert(gr.adj@.len() == 2 * rts.len() && crate::rgraph::node_ok(gr, rts, g, j, false)) by {
        reveal(crate::rgraph::path_ctx);
        reveal(crate::rgraph::graph_at);
    }
    assert(gr.ok@[v]) by {
        if !gr.ok@[v] {
            assert(!pruvo_xml_spec::expansion::rt_refs(false, r, ns1));
        }
    }
    let ns2 = choose|ns2: Seq<pruvo_xml_spec::interp::refscan::RefT>| #[trigger] pruvo_xml_spec::expansion::rt_refs(false, r, ns2) && crate::rgraph::edges_ok(gr.adj@[v]@, ns2, g);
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

/// A name that reads nothing: its summary is `(0, 0, 0)`.
pub proof fn lemma_zero_entry(x: Seq<u32>, sa: bool, x0: Seq<u32>, c: (u128, u128, u128), n: Seq<u32>)
    requires
        has_any(x, n),
        !exists|r: Seq<u32>| pruvo_xml_spec::expansion::rt_of(x, n, r),
        c.0 >= 1,
    ensures
        summ_ok(tp(tm(x, ptag(sa, x0))(n), c.0 as nat), Some((0nat, 0nat, 0nat)), tcap(c)),
{
    let c0 = c.0 as nat;
    assert forall|y: (nat, nat, nat)| #[trigger] tm(x, ptag(sa, x0))(n)(y) == (y == (0nat, 0nat, 0nat)) by {
        crate::treesum::lemma_tm_none(x, ptag(sa, x0), n, y);
    }
    crate::dtag::lemma_tp_same_pub(tm(x, ptag(sa, x0))(n), |y: (nat, nat, nat)| y == (0nat, 0nat, 0nat), c0);
    assert forall|m: (nat, nat, nat)| #[trigger] tp(tm(x, ptag(sa, x0))(n), c0)(m) == (m == (0nat, 0nat, 0nat)) by {
        crate::dwalk::lemma_tp_zero(c0, m);
    }
    crate::dwalk::lemma_zero_summ(tp(tm(x, ptag(sa, x0))(n), c0), c);
}

/// **The summary of a replacement text's names trace is its entity's** (`treesum::tm`, depths as
/// flags), when every name it reads is done.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_ent_summ(
    gr: &crate::rgraph::RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    x: Seq<u32>,
    bs: Seq<int>,
    marks: Seq<bool>,
    ord: Seq<usize>,
    k: int,
    j: int,
    sa: bool,
    x0: Seq<u32>,
    c: (u128, u128, u128),
    o: Sx,
)
    requires
        crate::rgraph::path_ctx(gr, rts, g, x, bs),
        crate::cycles::topo_ok(gr.adj@, marks, ord),
        0 <= k < ord.len(),
        0 <= j < g.gnm@.len(),
        ord[k] as int == crate::rgraph::node(j, false),
        rts[j] is Some,
        pruvo_xml_spec::element::p_content()(rts[j]->Some_0@),
        is_names_content(rts[j]->Some_0@, names_of_content(rts[j]->Some_0@)),
        all_read(x, okd(x, g, ord, k), names_of_content(rts[j]->Some_0@)) ==> summ_ok(
            fold_ms(qi(sa, x0, x, c.0 as nat), names_of_content(rts[j]->Some_0@)),
            sv(o),
            tcap(c),
        ),
        has_any(x, g.gnm@[j]),
        c.0 >= 1,
    ensures
        summ_ok(tp(tm(x, ptag(sa, x0))(g.gnm@[j]), c.0 as nat), sv(o), tcap(c)),
{
    let r = rts[j]->Some_0@;
    let n = g.gnm@[j];
    let u = names_of_content(r);
    let c0 = c.0 as nat;
    let p = ptag(sa, x0);
    assert(pruvo_xml_spec::interp::unique::atoms_ok(x, bs) && rts.len() == g.gnm@.len() && crate::gerts::rt_ok(rts, g, x, j)) by {
        reveal(crate::rgraph::path_ctx);
    }
    crate::rgraph::lemma_rt_of(rts, g, x, bs, j, r);
    crate::treesum::lemma_tm_rt(x, p, n, r, u);
    assert(all_read(x, okd(x, g, ord, k), u)) by {
        assert forall|y: int| 0 <= y < u.len() && pruvo_xml_spec::interp::treeitems::is_nm(#[trigger] u[y]) implies has_any(x, u[y]) && okd(
            x,
            g,
            ord,
            k,
        )(u[y]) by {
            if crate::gebinds::ge_declares(x, u[y]) {
                assert(u.contains(u[y]));
                lemma_child_done(gr, rts, g, x, bs, marks, ord, k, j, u[y]);
            }
        }
    }
    crate::dtag::lemma_tp_same_pub(tm(x, p)(n), fold_ms(crate::treesum::nqx(x, p), u), c0);
    assert forall|m: (nat, nat, nat)| #[trigger] tp(tm(x, p)(n), c0)(m) == fold_ms(qi(sa, x0, x, c0), u)(m) by {
        crate::dtag::lemma_tp_fold(crate::treesum::nqx(x, p), u, c0, m);
        assert(qi(sa, x0, x, c0) == crate::dtag::tpi(crate::treesum::nqx(x, p), c0));
    }
    pruvo_xml_spec::interp::entities::lemma_summ_same(fold_ms(qi(sa, x0, x, c0), u), tp(tm(x, p)(n), c0), sv(o), tcap(c));
}

/// **One more node of the order done**: the summaries stay those of the names done, now one more.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_sm_step(
    g: &GeTab,
    x: Seq<u32>,
    sa: bool,
    x0: Seq<u32>,
    c: (u128, u128, u128),
    sm0: Seq<Sx>,
    sm1: Seq<Sx>,
    ord: Seq<usize>,
    k: int,
)
    requires
        crate::rgraph::tab_ok(g, x),
        sm_ok(g, x, sa, x0, c, sm0, okd(x, g, ord, k)),
        0 <= k < ord.len(),
        sm1.len() == sm0.len(),
        forall|v: int| 0 <= v < sm1.len() && v != ord[k] as int ==> sm1[v] == sm0[v],
        forall|v: int| 0 <= v < sm1.len() ==> le_c(sv(#[trigger] sm1[v]), tcap(c)),
        forall|j: int|
            0 <= j < g.gnm@.len() && crate::rgraph::node(j, false) == ord[k] as int && has_any(x, g.gnm@[j]) ==> summ_ok(
                tp(tm(x, ptag(sa, x0))(g.gnm@[j]), c.0 as nat),
                sv(#[trigger] sm1[2 * j]),
                tcap(c),
            ),
    ensures
        sm_ok(g, x, sa, x0, c, sm1, okd(x, g, ord, k + 1)),
{
    assert forall|j: int|
        0 <= j < g.gnm@.len() && #[trigger] has_any(x, g.gnm@[j]) && okd(x, g, ord, k + 1)(g.gnm@[j]) implies summ_ok(
        tp(tm(x, ptag(sa, x0))(g.gnm@[j]), c.0 as nat),
        sv(sm1[2 * j]),
        tcap(c),
    ) by {
        if crate::rgraph::node(j, false) == ord[k] as int {
        } else {
            assert(sm1[2 * j] == sm0[2 * j]);
            if has_rt(x, g.gnm@[j]) {
                let (i0, j2) = choose|i0: int, j2: int|
                    0 <= i0 < k + 1 && 0 <= j2 < g.gnm@.len() && #[trigger] ord[i0] as int == crate::rgraph::node(j2, false) && #[trigger] g.gnm@[j2]
                        == g.gnm@[j];
                assert(j2 == j);
                assert(i0 != k);
                assert(okd(x, g, ord, k)(g.gnm@[j]));
            }
        }
    }
}

/// What the topological pass may cost: the fill, a step and a call per node, the texts read.
pub open spec fn es_cost(rate: nat, n: int, no: int, w: int) -> int {
    2 * (2 * n) + 1 + no * (9 * (rate + 42) + 3) + 2 * (rate + 42) * w
}

/// **The summaries of the entities**, node by node in the topological order `ord` (`cycles::topo_ok`):
/// each content node's replacement text walked (`ent_one`) once the entities it reads in content
/// are done. Every name done, or that nothing declares, then holds its summary.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
// `gr` and `marks` are read only by the contract and the proof, which normal builds erase.
#[allow(clippy::too_many_arguments, unused_variables)]
pub fn ent_summs(
    gr: &crate::rgraph::RGraph,
    rts: &[Option<Vec<u32>>],
    ord: &[usize],
    o: &[u32],
    gs: &[BGroup],
    ge: &[Att],
    tots: &[(u128, u128, u128, u128)],
    sums: &[Sx],
    c: (u128, u128, u128),
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    Ghost(sa): Ghost<bool>,
    Ghost(x0): Ghost<Seq<u32>>,
    Ghost(k): Ghost<nat>,
    Ghost(l): Ghost<nat>,
    Ghost(x): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(marks): Ghost<Seq<bool>>,
) -> (res: (Vec<Sx>, Ghost<nat>))
    requires
        crate::rgraph::path_ctx(gr, rts@, g, x, bs),
        crate::cycles::topo_ok(gr.adj@, marks, ord@),
        forall|j: int|
            0 <= j < rts@.len() && #[trigger] marks[crate::rgraph::node(j, false)] && rts@[j] is Some ==> pruvo_xml_spec::element::p_content()(
                rts@[j]->Some_0@,
            ),
        forall|j: int| 0 <= j < rts@.len() && #[trigger] rts@[j] is Some ==> rts@[j]->Some_0@.len() + 9 <= l,
        walk_base(o@, gs@, ge@, tots@, sums@, c, sa, x0, k, nl, ids@, g, x, bs),
    ensures
        sm_ok(g, x, sa, x0, c, res.0@, okd(x, g, ord@, ord@.len() as int)),
        res.1@ <= es_cost(dw_rate(l, k, nl.v@.len() as nat), rts@.len() as int, ord@.len() as int, crate::rgraph::rw(rts@, rts@.len() as int)),
{
    hide(crate::rgraph::path_ctx);
    hide(crate::cycles::topo_ok);
    hide(walk_base);
    hide(dw_rate);
    hide(ent_cost);
    hide(es_cost);
    let ghost rate = dw_rate(l, k, nl.v@.len() as nat);
    let n = g.gk.len();
    let ghost c0 = c.0 as nat;
    proof {
        reveal(crate::rgraph::path_ctx);
        assert(g.gk@.len() == g.gnm@.len()) by {
            reveal(crate::rgraph::tab_ok);
        }
        assert(rts@.len() == n && n < usize::MAX / 2 && crate::rgraph::tab_ok(g, x) && pruvo_xml_spec::interp::unique::atoms_ok(x, bs));
        assert(c.0 >= 1 && pruvo_xml_spec::interp::measure::caps_ok(c)) by {
            reveal(walk_base);
        }
    }
    let mut sm: Vec<Sx> = Vec::new();
    let mut z: usize = 0;
    while z < 2 * n
        invariant
            n < usize::MAX / 2,
            z <= 2 * n,
            sm@.len() == z,
            forall|i: int| 0 <= i < z ==> #[trigger] sm@[i] == Some((0u128, 0u128, 0u128)),
        decreases 2 * n - z,
    {
        sm.push(Some((0, 0, 0)));
        z += 1;
    }
    proof {
        assert(sm_ok(g, x, sa, x0, c, sm@, okd(x, g, ord@, 0))) by {
            assert forall|j: int|
                0 <= j < g.gnm@.len() && #[trigger] has_any(x, g.gnm@[j]) && okd(x, g, ord@, 0)(g.gnm@[j]) implies summ_ok(
                tp(tm(x, ptag(sa, x0))(g.gnm@[j]), c0),
                sv(sm@[2 * j]),
                tcap(c),
            ) by {
                if !crate::gebinds::ge_declares(x, g.gnm@[j]) {
                    crate::measures::lemma_no_rt(x, bs, g.gnm@[j]);
                }
                lemma_zero_entry(x, sa, x0, c, g.gnm@[j]);
            }
            assert forall|v: int| 0 <= v < sm@.len() implies le_c(sv(#[trigger] sm@[v]), tcap(c)) by {
                assert(sm@[v] == Some((0u128, 0u128, 0u128)));
            }
        }
    }
    let ghost mut done: Seq<bool> = Seq::new(2 * n as nat, |_i: int| false);
    let ghost mut cost: int = 2 * (2 * n) + 1;
    proof {
        assert(crate::measures::wsum(rts@, done, 2 * n) == 0) by {
            crate::measures::lemma_wsum_zero(rts@, done, 2 * n);
        }
    }
    let mut q: usize = 0;
    while q < ord.len()
        invariant
            crate::rgraph::path_ctx(gr, rts@, g, x, bs),
            crate::cycles::topo_ok(gr.adj@, marks, ord@),
            forall|j: int|
                0 <= j < rts@.len() && #[trigger] marks[crate::rgraph::node(j, false)] && rts@[j] is Some ==> pruvo_xml_spec::element::p_content()(
                    rts@[j]->Some_0@,
                ),
            forall|j: int| 0 <= j < rts@.len() && #[trigger] rts@[j] is Some ==> rts@[j]->Some_0@.len() + 9 <= l,
            walk_base(o@, gs@, ge@, tots@, sums@, c, sa, x0, k, nl, ids@, g, x, bs),
            rate == dw_rate(l, k, nl.v@.len() as nat),
            n == g.gnm@.len(),
            n == rts@.len(),
            n < usize::MAX / 2,
            crate::rgraph::tab_ok(g, x),
            c.0 >= 1,
            c0 == c.0,
            q <= ord@.len(),
            sm_ok(g, x, sa, x0, c, sm@, okd(x, g, ord@, q as int)),
            done.len() == 2 * n,
            forall|v: int| 0 <= v < 2 * n ==> (#[trigger] done[v] <==> exists|i: int| 0 <= i < q && ord@[i] as int == v),
            0 <= cost <= 2 * (2 * n) + 1 + q * (9 * (rate + 42) + 3) + (rate + 42) * crate::measures::wsum(rts@, done, 2 * n),
        decreases ord@.len() - q,
    {
        let v = ord[q];
        proof {
            reveal(crate::cycles::topo_ok);
            reveal(crate::rgraph::path_ctx);
            assert((v as int) < gr.adj@.len() && marks[v as int]);
            assert(gr.adj@.len() == 2 * n) by {
                reveal(crate::rgraph::graph_at);
            }
            assert(!done[v as int]) by {
                if done[v as int] {
                    let i = choose|i: int| 0 <= i < q && ord@[i] as int == v as int;
                    assert(ord@[i] != ord@[q as int]);
                }
            }
        }
        let j = v / 2;
        let ghost sm0 = sm@;
        let ghost ok = okd(x, g, ord@, q as int);
        let ghost mut cn: int = 1;
        if v % 2 != 1 {
            proof {
                assert(v as int == crate::rgraph::node(j as int, false));
            }
            match &rts[j] {
                None => {
                    proof {
                        reveal(crate::rgraph::path_ctx);
                        assert(crate::gerts::rt_ok(rts@, g, x, j as int));
                        assert(!exists|r: Seq<u32>| pruvo_xml_spec::expansion::rt_of(x, g.gnm@[j as int], r)) by {
                            if exists|r: Seq<u32>| pruvo_xml_spec::expansion::rt_of(x, g.gnm@[j as int], r) {
                                let r = choose|r: Seq<u32>| pruvo_xml_spec::expansion::rt_of(x, g.gnm@[j as int], r);
                                crate::rgraph::lemma_rt_of(rts@, g, x, bs, j as int, r);
                            }
                        }
                        if has_any(x, g.gnm@[j as int]) {
                            lemma_zero_entry(x, sa, x0, c, g.gnm@[j as int]);
                        }
                        assert(le_c(Some((0nat, 0nat, 0nat)), tcap(c)));
                    }
                    sm.set(v, Some((0, 0, 0)));
                },
                Some(r) => {
                    proof {
                        assert(marks[crate::rgraph::node(j as int, false)]);
                        assert(pruvo_xml_spec::element::p_content()(r@));
                        assert(rtx_ok(gr.rw@, rts@)) by {
                            reveal(crate::rgraph::path_ctx);
                        }
                        crate::pframe::lemma_rtx(gr.rw@, rts@, j as int);
                        assert(walk_ctx(o@, gs@, ge@, tots@, sums@, c, sa, x0, k, nl, ids@, g, x, bs, sm@, ok));
                    }
                    let (e, Ghost(ce)) = ent_one(
                        Ghost(r@),
                        &gr.rw[j],
                        o,
                        gs,
                        ge,
                        tots,
                        sums,
                        c,
                        nl,
                        ids,
                        g,
                        sm.as_slice(),
                        Ghost(sa),
                        Ghost(x0),
                        Ghost(k),
                        Ghost(l),
                        Ghost(x),
                        Ghost(bs),
                        Ghost(ok),
                    );
                    proof {
                        if has_any(x, g.gnm@[j as int]) {
                            lemma_ent_summ(gr, rts@, g, x, bs, marks, ord@, q as int, j as int, sa, x0, c, e);
                        }
                        cn = ce + 1int;
                        assert(crate::measures::rl(rts@, j as int) == r@.len());
                    }
                    sm.set(v, e);
                },
            }
        }
        proof {
            let lr = crate::measures::rl(rts@, j as int);
            assert(lr >= 0);
            assert(cn <= (rate + 42) * lr + 9 * (rate + 42) + 1) by {
                reveal(ent_cost);
                assert((rate + 42) * (lr + 9) == (rate + 42) * lr + 9 * (rate + 42)) by (nonlinear_arith);
                assert((rate + 42) * lr >= 0) by (nonlinear_arith)
                    requires
                        lr >= 0,
                ;
            }
            lemma_sm_step(g, x, sa, x0, c, sm0, sm@, ord@, q as int);
            let done0 = done;
            crate::measures::lemma_wsum_update(rts@, done0, v as int, 2 * n);
            done = done0.update(v as int, true);
            assert(v as int / 2 == j as int);
            assert((rate + 42) * crate::measures::wsum(rts@, done, 2 * n) == (rate + 42) * crate::measures::wsum(rts@, done0, 2 * n) + (
            rate + 42) * lr) by (nonlinear_arith)
                requires
                    crate::measures::wsum(rts@, done, 2 * n) == crate::measures::wsum(rts@, done0, 2 * n) + lr,
            ;
            assert((q + 1) * (9 * (rate + 42) + 3) == q * (9 * (rate + 42) + 3) + 9 * (rate + 42) + 3) by (nonlinear_arith);
            cost = cost + cn + 2;
            assert forall|vv: int| 0 <= vv < 2 * n implies (#[trigger] done[vv] <==> exists|i: int| 0 <= i < q + 1 && ord@[i] as int == vv) by {
                if vv != v as int {
                    if exists|i: int| 0 <= i < q + 1 && ord@[i] as int == vv {
                        let i = choose|i: int| 0 <= i < q + 1 && ord@[i] as int == vv;
                        assert(i < q);
                    }
                } else {
                    assert(ord@[q as int] as int == vv);
                }
            }
        }
        q += 1;
    }
    proof {
        crate::measures::lemma_wsum_le(rts@, done, n as int);
        crate::measures::lemma_rlsum_rw(rts@, n as int);
        let w = crate::measures::wsum(rts@, done, 2 * n);
        assert((rate + 42) * w <= 2 * (rate + 42) * crate::rgraph::rw(rts@, rts@.len() as int)) by (nonlinear_arith)
            requires
                0 <= w <= 2 * crate::rgraph::rw(rts@, rts@.len() as int),
        ;
        reveal(es_cost);
    }
    (sm, Ghost(cost as nat))
}

/// **The summary of the document element's start tags, with what its references read**: the names
/// trace of the element's events measured (`dwalk::qi`), once every name in it is done, is that of
/// the measures of any list of start tags the spec reads of it, depths as flags.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_doc_summ(
    t: Seq<u32>,
    i: int,
    j: int,
    evs: Seq<crate::element::Event>,
    x: Seq<u32>,
    ok: spec_fn(Seq<u32>) -> bool,
    ns: Seq<RefT>,
    sa: bool,
    x0: Seq<u32>,
    c: (u128, u128, u128),
    o: Sx,
    f: nat,
    ts: Seq<Seq<u32>>,
)
    requires
        0 <= i <= j <= t.len(),
        crate::element::tiles(t, evs, i, j),
        pruvo_xml_spec::element::p_element()(t.subrange(i, j)),
        pruvo_xml_spec::expansion::element_refs()(t.subrange(i, j), ns),
        forall|n: Seq<u32>| #[trigger] content_reach(x, ns, n) ==> ok(n),
        all_read(x, ok, ev_seg(t, evs, 0, evs.len() as int)) ==> summ_ok(
            fold_ms(qi(sa, x0, x, c.0 as nat), ev_seg(t, evs, 0, evs.len() as int)),
            sv(o),
            tcap(c),
        ),
        tag_element_t(ref_tags(tags_at(x, f)))(t.subrange(i, j), ts),
        c.0 >= 1,
    ensures
        summ_ok(tp(fold_ms(ptag(sa, x0), ts), c.0 as nat), sv(o), tcap(c)),
{
    let u = ev_seg(t, evs, 0, evs.len() as int);
    let w = t.subrange(i, j);
    let d = (evs.len() + 1) as nat;
    let c0 = c.0 as nat;
    let p = ptag(sa, x0);
    crate::nametrace::lemma_events_names(t, i, j, evs);
    crate::treesum::lemma_tm_element(x, p, f, w, ts, d, u);
    pruvo_xml_spec::interp::itemreach::lemma_element_nref(w, ns, d, u);
    assert(all_read(x, ok, u)) by {
        assert forall|y: int| 0 <= y < u.len() && pruvo_xml_spec::interp::treeitems::is_nm(#[trigger] u[y]) implies has_any(x, u[y]) && ok(u[y]) by {
            let kk = choose|kk: int| 0 <= kk < ns.len() && #[trigger] ns[kk] == (false, u[y]);
            assert(content_reach(x, ns, u[y]));
        }
    }
    crate::dtag::lemma_tp_same_pub(fold_ms(p, ts), fold_ms(crate::treesum::nqx(x, p), u), c0);
    assert forall|m: (nat, nat, nat)| #[trigger] tp(fold_ms(p, ts), c0)(m) == fold_ms(qi(sa, x0, x, c0), u)(m) by {
        crate::dtag::lemma_tp_fold(crate::treesum::nqx(x, p), u, c0, m);
        assert(qi(sa, x0, x, c0) == crate::dtag::tpi(crate::treesum::nqx(x, p), c0));
    }
    pruvo_xml_spec::interp::entities::lemma_summ_same(fold_ms(qi(sa, x0, x, c0), u), tp(fold_ms(p, ts), c0), sv(o), tcap(c));
}

/// What `doc_summ` may cost on an element of length `el`, with `lg` the log of the names, `n` the
/// entries, `w` the replacement texts' weight.
pub open spec fn ds_cost(rate: nat, lg: int, el: int, n: int, w: int) -> int {
    (lg + 1) * (5 * el) + 7 * el + 22 * n + 4 * w + 5 + es_cost(rate, n, 2 * n, w) + rate * el + 1
}

/// **The summary of the start tags of the document element `t[b.el_start..b.el_end]`, with what
/// its references in content read** (`defaults::tag_element_t`), their measures' depths as flags:
/// the entities reached in content are summarized in a topological order (`ent_summs`), then the
/// element's events walked (`dwalk::meas_walk`).
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
#[allow(clippy::too_many_arguments)]
// Some parameters are read only by the proof, which normal builds erase.
#[allow(unused_variables)]
pub fn doc_summ(
    t: &[u32],
    b: &crate::skeleton::Body,
    gr: &crate::rgraph::RGraph,
    rts: &[Option<Vec<u32>>],
    o: &[u32],
    gs: &[BGroup],
    ge: &[Att],
    tots: &[(u128, u128, u128, u128)],
    sums: &[Sx],
    c: (u128, u128, u128),
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    roots: &[usize],
    sp: &[(bool, usize, usize)],
    rs: &[Option<usize>],
    Ghost(ns): Ghost<Seq<pruvo_xml_spec::interp::refscan::RefT>>,
    Ghost(sa): Ghost<bool>,
    Ghost(x0): Ghost<Seq<u32>>,
    Ghost(k): Ghost<nat>,
    Ghost(l): Ghost<nat>,
    Ghost(x): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
) -> (res: (Sx, Ghost<nat>))
    requires
        b.el_start <= b.el_end <= t@.len(),
        forall|q: int| 0 <= q < sp@.len() ==> (#[trigger] sp@[q]).1 <= sp@[q].2 <= b.el_end - b.el_start,
        crate::rgraph::rs_ok(nl, t@.subrange(b.el_start as int, b.el_end as int), sp@, rs@),
        crate::skeleton::body_ok(t@, *b),
        crate::rgraph::path_ctx(gr, rts@, g, x, bs),
        crate::rgraph::esum(gr.adj@, gr.adj@.len() as int) <= 2 * crate::rgraph::rw(rts@, rts@.len() as int),
        forall|ns: Seq<RefT>, n: Seq<u32>|
            #[trigger] pruvo_xml_spec::expansion::element_refs()(t@.subrange(b.el_start as int, b.el_end as int), ns) && #[trigger] content_reach(
                x,
                ns,
                n,
            ) ==> crate::nstree::rt_content(x)(n),
        forall|ns: Seq<RefT>|
            #[trigger] pruvo_xml_spec::expansion::element_refs()(t@.subrange(b.el_start as int, b.el_end as int), ns) ==> crate::norec::norec_all(x, ns),
        forall|j: int| 0 <= j < rts@.len() && #[trigger] rts@[j] is Some ==> rts@[j]->Some_0@.len() + 9 <= l,
        t@.len() <= l,
        walk_base(o@, gs@, ge@, tots@, sums@, c, sa, x0, k, nl, ids@, g, x, bs),
        // The element's roots, found once by `xresult::ref_checks`.
        pruvo_xml_spec::expansion::element_refs()(t@.subrange(b.el_start as int, b.el_end as int), ns),
        crate::rgraph::edges_ok(roots@, ns, g),
        roots@.len() <= b.el_end - b.el_start,
    ensures
        forall|f: nat, ts: Seq<Seq<u32>>|
            #[trigger] tag_element_t(ref_tags(tags_at(x, f)))(t@.subrange(b.el_start as int, b.el_end as int), ts) ==> summ_ok(
                tp(fold_ms(ptag(sa, x0), ts), c.0 as nat),
                sv(res.0),
                tcap(c),
            ),
        le_c(sv(res.0), tcap(c)),
        res.1@ <= ds_cost(
            dw_rate(l, k, nl.v@.len() as nat),
            crate::sortnames::clog(nl.v@.len() as nat) as int,
            b.el_end - b.el_start,
            rts@.len() as int,
            crate::rgraph::rw(rts@, rts@.len() as int),
        ),
{
    hide(crate::rgraph::path_ctx);
    hide(crate::cycles::topo_ok);
    hide(walk_base);
    hide(dw_rate);
    hide(es_cost);
    hide(content_reach);
    hide(crate::norec::norec_all);
    hide(crate::cycles::marked_cycle);
    hide(crate::element::tiles);
    hide(crate::element::tags_atts);
    hide(pruvo_xml_spec::element::p_element);
    hide(ev_seg);
    hide(fold_ms);
    hide(qi);
    let i = b.el_start;
    let j = b.el_end;
    let ghost rate = dw_rate(l, k, nl.v@.len() as nat);
    let ghost lg = crate::sortnames::clog(nl.v@.len() as nat) as int;
    let ghost n = rts@.len() as int;
    let ghost w = crate::rgraph::rw(rts@, rts@.len() as int);
    proof {
        reveal(crate::rgraph::path_ctx);
        assert(crate::rgraph::tab_ok(g, x) && g.gnm@.len() < usize::MAX / 2 && rts@.len() == g.gnm@.len());
        assert(crate::rgraph::names_ok(nl, ids@, g, x) && c.0 >= 1) by {
            reveal(walk_base);
        }
        crate::dfltall::lemma_rw_nonneg(rts@, n);
    }
    let ghost c0: nat = 0;
    proof {
        reveal(crate::rgraph::path_ctx);
        crate::docroots::lemma_graph_ok(gr, rts@, g);
        assert(gr.adj@.len() == 2 * rts@.len()) by {
            reveal(crate::rgraph::graph_at);
        }
        assert forall|q: int| 0 <= q < roots@.len() implies (#[trigger] roots@[q] as int) < gr.adj@.len() by {
            reveal(crate::rgraph::edges_ok);
        }
    }
    let (marks, Ghost(c1)) = crate::reach::reach_marks(gr.adj.as_slice(), roots);
    proof {
        crate::norec::lemma_marks_closed(gr.adj@, roots@, marks@);
    }
    let (ord0, Ghost(c2)) = crate::cycles::topo_order(gr.adj.as_slice(), marks.as_slice());
    let ord = match ord0 {
        Some(ord) => ord,
        None => {
            proof {
                crate::norec::lemma_norec(gr, rts@, g, x, bs, ns, roots@, marks@);
            }
            return (Some((0, 0, 0)), Ghost(0));
        },
    };
    proof {
        crate::nstree::lemma_marks_reach(gr, rts@, g, x, bs, ns, roots@, marks@, crate::nstree::rt_content(x));
        assert forall|n2: Seq<u32>| #[trigger] content_reach(x, ns, n2) implies crate::nstree::rt_content(x)(n2) by {}
        assert forall|jj: int| 0 <= jj < rts@.len() && #[trigger] marks@[crate::rgraph::node(jj, false)] && rts@[jj] is Some implies pruvo_xml_spec::element::p_content()(
            rts@[jj]->Some_0@,
        ) by {
            assert(crate::nstree::rt_content(x)(g.gnm@[jj]));
            crate::rgraph::lemma_rt_of(rts@, g, x, bs, jj, rts@[jj]->Some_0@);
        }
    }
    let (sm, Ghost(c3)) = ent_summs(
        gr,
        rts,
        ord.as_slice(),
        o,
        gs,
        ge,
        tots,
        sums,
        c,
        nl,
        ids,
        g,
        Ghost(sa),
        Ghost(x0),
        Ghost(k),
        Ghost(l),
        Ghost(x),
        Ghost(bs),
        Ghost(marks@),
    );
    let ghost ok = okd(x, g, ord@, ord@.len() as int);
    proof {
        let qd = ok;
        assert forall|n2: Seq<u32>| !(exists|r: Seq<u32>| #[trigger] pruvo_xml_spec::expansion::rt_of(x, n2, r)) implies #[trigger] qd(n2) by {}
        crate::nstree::lemma_marks_reach(gr, rts@, g, x, bs, ns, roots@, marks@, qd);
        assert forall|jj: int| 0 <= jj < rts@.len() && #[trigger] marks@[crate::rgraph::node(jj, false)] implies qd(g.gnm@[jj]) by {
            reveal(crate::cycles::topo_ok);
            let v = crate::rgraph::node(jj, false);
            assert(crate::cycles::listed(ord@, v));
            let i0 = choose|i0: int| 0 <= i0 < ord@.len() && #[trigger] ord@[i0] as int == v;
            assert(ord@[i0] as int == crate::rgraph::node(jj, false) && g.gnm@[jj] == g.gnm@[jj]);
        }
        assert(walk_ctx(o@, gs@, ge@, tots@, sums@, c, sa, x0, k, nl, ids@, g, x, bs, sm@, ok));
    }
    proof {
        // The element's lookups, made once by `docroots::doc_roots`, at their place in `t`.
        let el = t@.subrange(i as int, j as int);
        assert forall|q: int| 0 <= q < sp@.len() implies crate::dwalk::lk_ok(nl, t@.subrange(i + (#[trigger] sp@[q]).1, i + sp@[q].2), rs@[q]) by {
            assert(t@.subrange(i + sp@[q].1, i + sp@[q].2) =~= el.subrange(sp@[q].1 as int, sp@[q].2 as int));
        }
        assert(crate::dwalk::dr_ok(nl, t@, sp@, rs@, i));
    }
    let (acc, Ghost(c4)) = crate::dwalk::meas_walk(
        t,
        b.events.as_slice(),
        b.atts.as_slice(),
        0,
        o,
        gs,
        ge,
        tots,
        sums,
        c,
        nl,
        ids,
        g,
        sm.as_slice(),
        Some((sp, rs, i)),
        Ghost(i as int),
        Ghost(j as int),
        Ghost(sa),
        Ghost(x0),
        Ghost(k),
        Ghost(l),
        Ghost(x),
        Ghost(bs),
        Ghost(ok),
    );
    proof {
        assert forall|f: nat, ts: Seq<Seq<u32>>|
            #[trigger] tag_element_t(ref_tags(tags_at(x, f)))(t@.subrange(i as int, j as int), ts) implies summ_ok(
            tp(fold_ms(ptag(sa, x0), ts), c.0 as nat),
            sv(acc),
            tcap(c),
        ) by {
            lemma_doc_summ(t@, i as int, j as int, b.events@, x, ok, ns, sa, x0, c, acc, f, ts);
        }
        reveal(crate::cycles::topo_ok);
        let el = j - i;
        assert(c0 <= (lg + 1) * (5 * el) + 6 * el + 3);
        assert(c1 <= 8 * n + el + 2 * w + 1);
        assert(c2 <= 14 * n + 2 * w + 1);
        assert(ord@.len() <= 2 * n);
        assert(c3 <= es_cost(rate, n, 2 * n, w)) by {
            reveal(es_cost);
            assert(ord@.len() * (9 * (rate + 42) + 3) <= 2 * n * (9 * (rate + 42) + 3)) by (nonlinear_arith)
                requires
                    ord@.len() <= 2 * n,
            ;
        }
        assert(c4 <= rate * el + 1);
    }
    (acc, Ghost(c0 + c1 + c2 + c3 + c4))
}

} // verus!
