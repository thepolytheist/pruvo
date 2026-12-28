//! Which default values read an unread reference (part (B) of `OUT-OF-SCOPE-UNREAD-ENTITY`,
//! `interp::unread::bad_default`; decision 0018, step 6c). Over the graph of a default value's root
//! (`dfltchecks::RootGraph`), a node is a source when its entity has no replacement text, or when
//! its replacement text, read in its context, names an entity neither declared nor predefined. A
//! value reads an unread reference exactly when one of its references names such an entity, or
//! names a node from which a path reaches a source (`rreach::co_reach`). One search of the
//! reversed graph answers this for every value of the declaration.

use crate::badnames::Names;
use crate::declchecks::refs_declared;
#[cfg(verus_only)]
use crate::declchecks::{all_declared, dn, nodes_declared};
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::oosa::all_rt;
use crate::pframe::RtW;
#[cfg(verus_only)]
use crate::pframe::rtx_ok;
use crate::rgraph::{RGraph, span_nodes};
#[cfg(verus_only)]
use crate::rgraph::{edges_ok, esum, node, path_ctx, rw};
#[cfg(verus_only)]
use crate::rreach::co_reach;
use crate::rtrefs::{refs_of, scan_p};
#[cfg(verus_only)]
use crate::rtrefs::{spans_view, ssum};
#[cfg(verus_only)]
use crate::sortnames::clog;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::rt_refs;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refgraph::{edge, graph_ok, ipath, reach_from};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::RefT;
use pruvo_xml_spec::interp::refscan::ScX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::lemma_refs_scan;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::unread_ref;
use vstd::prelude::*;

verus! {

/// Node `(j, b)` is a source: entry `j` has no replacement text, or its replacement text, read in
/// context `b`, names an entity neither listed in `nl` nor predefined.
pub open spec fn src_at(rts: Seq<Option<Vec<u32>>>, nl: &Names, j: int, b: bool) -> bool {
    ||| rts[j] is None
    ||| exists|ns: Seq<RefT>, k: int| #[trigger] rt_refs(b, rts[j]->Some_0@, ns) && 0 <= k < ns.len() && !dn(nl, #[trigger] ns[k].1)
}

/// `src` marks the sources.
pub open spec fn src_ok(rts: Seq<Option<Vec<u32>>>, nl: &Names, src: Seq<bool>) -> bool {
    &&& src.len() == 2 * rts.len()
    &&& forall|j: int, b: bool| 0 <= j < rts.len() ==> src[#[trigger] node(j, b)] == src_at(rts, nl, j, b)
}

/// **The sources of the graph**: per entry, its two nodes; per node with a replacement text, its
/// references (`refs_of`, of the text wrapped, in `tx`) and a lookup per reference.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn node_src(rts: &[Option<Vec<u32>>], tx: &[RtW], nl: &Names) -> (res: (Vec<bool>, Ghost<nat>))
    requires
        crate::sortnames::sorted_perm(nl.u@, nl.v@, nl.s@, 0, nl.v@.len() as int),
        crate::sortnames::spans_ok(nl.u@, nl.v@, 0, nl.v@.len() as int),
        rts@.len() < usize::MAX / 2,
        rtx_ok(tx@, rts@),
    ensures
        src_ok(rts@, nl, res.0@),
        res.1@ <= (10 * clog(nl.v@.len() as nat) + 805) * rw(rts@, rts@.len() as int) + 3 * rts@.len() + 1,
{
    let n = rts.len();
    let ghost lg = clog(nl.v@.len() as nat);
    let ghost mut cost: int = 0;
    let mut src: Vec<bool> = Vec::new();
    let mut j: usize = 0;
    proof {
        lemma_refs_scan();
    }
    while j < n
        invariant
            n == rts@.len(),
            rtx_ok(tx@, rts@),
            n < usize::MAX / 2,
            crate::sortnames::sorted_perm(nl.u@, nl.v@, nl.s@, 0, nl.v@.len() as int),
            crate::sortnames::spans_ok(nl.u@, nl.v@, 0, nl.v@.len() as int),
            lg == clog(nl.v@.len() as nat),
            j <= n,
            src@.len() == 2 * j,
            forall|j2: int, b: bool| 0 <= j2 < j ==> src@[#[trigger] node(j2, b)] == src_at(rts@, nl, j2, b),
            0 <= cost <= (10 * lg + 805) * rw(rts@, j as int) + 3 * j,
        decreases n - j,
    {
        proof {
            crate::rtchecks::lemma_rw_step(rts@, j as int);
        }
        let ghost s0 = src@;
        match &rts[j] {
            None => {
                src.push(true);
                src.push(true);
                proof {
                    assert(src@.subrange(0, 2 * j as int) =~= s0);
                    assert(src@[node(j as int, false)] && src@[node(j as int, true)]);
                    // The iteration and the two pushes.
                    cost = cost + 3;
                }
            },
            Some(r) => {
                let mut b2: usize = 0;
                let ghost mut cj: int = 0;
                while b2 < 2
                    invariant
                        n == rts@.len(),
                        rtx_ok(tx@, rts@),
                        j < n,
                        rts@[j as int] == Some(*r),
                        crate::sortnames::sorted_perm(nl.u@, nl.v@, nl.s@, 0, nl.v@.len() as int),
                        crate::sortnames::spans_ok(nl.u@, nl.v@, 0, nl.v@.len() as int),
                        lg == clog(nl.v@.len() as nat),
                        b2 <= 2,
                        src@.len() == 2 * j + b2,
                        src@.subrange(0, 2 * j as int) == s0,
                        forall|b: bool| (if b { 1int } else { 0int }) < b2 ==> src@[#[trigger] node(j as int, b)] == src_at(rts@, nl, j as int, b),
                        0 <= cj <= b2 * ((5 * lg + 402) * (r@.len() + 1)),
                    decreases 2 - b2,
                {
                    let b = b2 == 1;
                    proof {
                        crate::pframe::lemma_rtx(tx@, rts@, j as int);
                    }
                    let (sp, Ghost(c0)) = refs_of(b, false, r.as_slice(), &tx[j]);
                    let ghost s1 = src@;
                    match sp {
                        Some(sp) => {
                            let (ok, Ghost(c1)) = refs_declared(r.as_slice(), &sp, nl);
                            src.push(!ok);
                            proof {
                                let l = r@.len();
                                assert((lg + 1) * (ssum(sp@) + 4 * sp@.len()) <= (lg + 1) * (5 * l)) by (nonlinear_arith)
                                    requires
                                        ssum(sp@) <= l,
                                        sp@.len() <= l,
                                        lg >= 0,
                                ;
                                assert(c0 + c1 + 1 <= (5 * lg + 402) * (l + 1)) by (nonlinear_arith)
                                    requires
                                        c0 <= 48 * l + 400,
                                        c1 <= (lg + 1) * (5 * l) + 3 * l + 1,
                                        lg >= 0,
                                        l >= 0,
                                ;
                                cj = cj + c0 + c1 + 1;
                                let ns = spans_view(r@, sp@);
                                assert(rts@[j as int]->Some_0@ == r@);
                                assert(rt_refs(b, r@, ns));
                                if ok {
                                    assert forall|ns2: Seq<RefT>, k: int| #[trigger] rt_refs(b, r@, ns2) && 0 <= k < ns2.len() implies dn(
                                        nl,
                                        #[trigger] ns2[k].1,
                                    ) by {
                                        assert(ns2 == ns);
                                    }
                                } else {
                                    let k = choose|k: int| 0 <= k < sp@.len() && !dn(nl, #[trigger] spans_view(r@, sp@)[k].1);
                                    assert(rt_refs(b, r@, ns) && 0 <= k < ns.len() && !dn(nl, ns[k].1));
                                }
                                assert(node(j as int, b) == 2 * j + b2);
                                assert(src@[node(j as int, b)] == !ok);
                                assert(src@[node(j as int, b)] == src_at(rts@, nl, j as int, b));
                            }
                        },
                        None => {
                            src.push(false);
                            proof {
                                cj = cj + c0 + 1;
                                assert(c0 + 1 <= (5 * lg + 402) * (r@.len() + 1)) by (nonlinear_arith)
                                    requires
                                        c0 <= 48 * r@.len() + 400,
                                        lg >= 0,
                                ;
                                assert(node(j as int, b) == 2 * j + b2);
                                assert(src@[node(j as int, b)] == false);
                                assert forall|ns: Seq<RefT>| !#[trigger] rt_refs(b, r@, ns) by {}
                                assert(rts@[j as int]->Some_0@ == r@);
                                assert(src@[node(j as int, b)] == src_at(rts@, nl, j as int, b));
                            }
                        },
                    }
                    proof {
                        assert(src@.subrange(0, 2 * j as int) =~= s0) by {
                            assert(src@.subrange(0, 2 * j as int) =~= s1.subrange(0, 2 * j as int));
                        }
                        assert forall|b3: bool| (if b3 { 1int } else { 0int }) < b2 + 1 implies src@[#[trigger] node(j as int, b3)]
                            == src_at(rts@, nl, j as int, b3) by {
                            if b3 != b {
                                assert(src@[node(j as int, b3)] == s1[node(j as int, b3)]);
                            }
                        }
                        assert(cj <= (b2 + 1) * ((5 * lg + 402) * (r@.len() + 1))) by (nonlinear_arith)
                            requires
                                cj <= b2 * ((5 * lg + 402) * (r@.len() + 1)) + (5 * lg + 402) * (r@.len() + 1),
                                lg >= 0,
                                b2 >= 0,
                        ;
                    }
                    b2 += 1;
                }
                proof {
                    let l = r@.len();
                    assert(cj + 1 <= (10 * lg + 805) * (l + 1)) by (nonlinear_arith)
                        requires
                            cj <= 2 * ((5 * lg + 402) * (l + 1)),
                            lg >= 0,
                    ;
                    assert((10 * lg + 805) * rw(rts@, j as int) + (10 * lg + 805) * (l + 1) == (10 * lg + 805) * (rw(rts@, j as int) + l + 1))
                        by (nonlinear_arith);
                    // The checks with their iterations, the two pushes and this iteration.
                    cost = cost + cj + 3;
                }
            },
        }
        proof {
            assert forall|j2: int, b: bool| 0 <= j2 < j + 1 implies src@[#[trigger] node(j2, b)] == src_at(rts@, nl, j2, b) by {
                if j2 < j {
                    assert(node(j2, b) < 2 * j);
                    assert(src@[node(j2, b)] == src@.subrange(0, 2 * j as int)[node(j2, b)]);
                }
            }
        }
        j += 1;
    }
    (src, Ghost((cost + 1) as nat))
}

/// The nodes a search from `roots` marks.
pub open spec fn fwd(adj: Seq<Vec<usize>>, roots: Seq<usize>, n: nat) -> Seq<bool> {
    Seq::new(n, |v: int| reach_from(adj, roots, v))
}

/// No marked node is a source exactly when the marked nodes have replacement texts whose
/// references are all declared or predefined.
proof fn lemma_marks_src(rts: Seq<Option<Vec<u32>>>, nl: &Names, src: Seq<bool>, marks: Seq<bool>)
    requires
        src_ok(rts, nl, src),
        marks.len() == 2 * rts.len(),
    ensures
        (nodes_declared(rts, marks, nl) && all_rt(rts, marks)) == !exists|w: int| 0 <= w < marks.len() && #[trigger] marks[w] && src[w],
{
    let n = rts.len() as int;
    if exists|w: int| 0 <= w < marks.len() && #[trigger] marks[w] && src[w] {
        let w = choose|w: int| 0 <= w < marks.len() && #[trigger] marks[w] && src[w];
        let j = w / 2;
        let b = w % 2 == 1;
        assert(w == node(j, b));
        assert(src_at(rts, nl, j, b));
        if rts[j] is Some {
            let (ns, k) = choose|ns: Seq<RefT>, k: int| #[trigger] rt_refs(b, rts[j]->Some_0@, ns) && 0 <= k < ns.len() && !dn(nl, #[trigger] ns[k].1);
            assert(marks[node(j, b)]);
        } else {
            assert(marks[node(j, b)]);
        }
    } else {
        assert forall|j: int, b: bool| 0 <= j < rts.len() && #[trigger] marks[node(j, b)] implies rts[j] is Some by {
            assert(!src[node(j, b)]);
        }
        assert forall|j: int, b: bool, ns: Seq<RefT>, k: int|
            0 <= j < rts.len() && #[trigger] marks[node(j, b)] && rts[j] is Some && #[trigger] rt_refs(b, rts[j]->Some_0@, ns) && 0 <= k
                < ns.len() implies dn(nl, #[trigger] ns[k].1) by {
            assert(!src[node(j, b)]);
        }
    }
}

/// A marked source is a root from which a source is reached.
proof fn lemma_marks_co(adj: Seq<Vec<usize>>, roots: Seq<usize>, src: Seq<bool>)
    requires
        graph_ok(adj),
        src.len() == adj.len(),
        forall|q: int| 0 <= q < roots.len() ==> (#[trigger] roots[q] as int) < adj.len(),
    ensures
        (exists|w: int| 0 <= w < adj.len() && #[trigger] fwd(adj, roots, adj.len())[w] && src[w]) == exists|q: int|
            0 <= q < roots.len() && #[trigger] co_reach(adj, src, roots[q] as int),
{
    let m = fwd(adj, roots, adj.len());
    if exists|w: int| 0 <= w < adj.len() && #[trigger] m[w] && src[w] {
        let w = choose|w: int| 0 <= w < adj.len() && #[trigger] m[w] && src[w];
        assert(reach_from(adj, roots, w));
        let q = choose|q: int| 0 <= q < roots.len() && (roots[q] as int == w || exists|k: int| #[trigger] ipath(adj, roots[q] as int, w, k));
        if roots[q] as int != w {
            let k = choose|k: int| #[trigger] ipath(adj, roots[q] as int, w, k);
            assert(co_reach(adj, src, roots[q] as int));
        } else {
            assert(co_reach(adj, src, roots[q] as int));
        }
    }
    if exists|q: int| 0 <= q < roots.len() && #[trigger] co_reach(adj, src, roots[q] as int) {
        let q = choose|q: int| 0 <= q < roots.len() && #[trigger] co_reach(adj, src, roots[q] as int);
        let r = roots[q] as int;
        if 0 <= r < src.len() && src[r] {
            assert(reach_from(adj, roots, r));
            assert(m[r]);
        } else {
            let (u, k) = choose|u: int, k: int| 0 <= u < src.len() && src[u] && #[trigger] ipath(adj, r, u, k);
            assert(reach_from(adj, roots, u));
            assert(m[u]);
        }
    }
}

/// `from_roots` is `docroots::root_reach`.
proof fn lemma_from_roots(y: Seq<u32>, ns: Seq<RefT>)
    ensures
        forall|a: bool, n: Seq<u32>| #[trigger] pruvo_xml_spec::interp::refgraph::from_roots(y, ns, a, n) == crate::docroots::root_reach(y, ns, a, n),
{
    assert forall|a: bool, n: Seq<u32>| #[trigger] pruvo_xml_spec::interp::refgraph::from_roots(y, ns, a, n) == crate::docroots::root_reach(y, ns, a, n) by {
        if crate::docroots::root_reach(y, ns, a, n) {
            let k = choose|k: int| 0 <= k < ns.len() && (#[trigger] ns[k] == (a, n) || exists|kk: nat| pruvo_xml_spec::expansion::ref_path(y, ns[k].0, ns[k].1, a, n, kk));
            if ns[k] != (a, n) {
                let kk = choose|kk: nat| pruvo_xml_spec::expansion::ref_path(y, ns[k].0, ns[k].1, a, n, kk);
                assert(pruvo_xml_spec::expansion::ref_path(y, ns[k].0, ns[k].1, a, n, kk));
            }
        }
        if pruvo_xml_spec::interp::refgraph::from_roots(y, ns, a, n) {
            let k = choose|k: int| 0 <= k < ns.len() && (ns[k] == (a, n) || exists|kk: nat| #[trigger] pruvo_xml_spec::expansion::ref_path(y, ns[k].0, ns[k].1, a, n, kk));
            assert(ns[k] == (a, n) || exists|kk: nat| pruvo_xml_spec::expansion::ref_path(y, ns[k].0, ns[k].1, a, n, kk));
        }
    }
}

/// **A value reads an unread reference** (as `interp::unread::lemma_bad_default` states it) exactly
/// when one of its references names an entity neither declared nor predefined, or names a node from
/// which a source is reached.
#[verifier::spinoff_prover]
pub proof fn lemma_bad_value(
    gr: &RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    y: Seq<u32>,
    bs: Seq<int>,
    ns: Seq<RefT>,
    roots: Seq<usize>,
    nl: &Names,
    ids: Seq<usize>,
    src: Seq<bool>,
)
    requires
        path_ctx(gr, rts, g, y, bs),
        crate::rgraph::names_ok(nl, ids, g, y),
        edges_ok(roots, ns, g),
        src_ok(rts, nl, src),
        graph_ok(gr.adj@),
        gr.adj@.len() == 2 * rts.len(),
    ensures
        (exists|a: bool, n: Seq<u32>| #[trigger] pruvo_xml_spec::interp::refgraph::from_roots(y, ns, a, n) && unread_ref(y, n)) == (!(forall|k: int|
            0 <= k < ns.len() ==> dn(nl, #[trigger] ns[k].1)) || exists|q: int| 0 <= q < roots.len() && #[trigger] co_reach(gr.adj@, src, roots[q] as int)),
{
    hide(path_ctx);
    hide(unread_ref);
    hide(all_declared);
    hide(nodes_declared);
    hide(all_rt);
    hide(co_reach);
    hide(reach_from);
    hide(crate::docroots::root_reach);
    hide(pruvo_xml_spec::interp::refgraph::from_roots);
    let adj = gr.adj@;
    let marks = fwd(adj, roots, adj.len());
    assert(rts.len() == g.gnm@.len()) by {
        reveal(path_ctx);
    }
    assert forall|q: int| 0 <= q < roots.len() implies (#[trigger] roots[q] as int) < adj.len() by {}
    crate::oosa::lemma_unread_a_checks(gr, rts, g, y, bs, ns, roots, marks, nl, ids);
    crate::declchecks::lemma_all_declared(gr, rts, g, y, bs, ns, roots, marks, nl);
    lemma_marks_src(rts, nl, src, marks);
    lemma_marks_co(adj, roots, src);
    lemma_from_roots(y, ns);
    let ex_a = exists|a: bool, n: Seq<u32>| #[trigger] crate::docroots::root_reach(y, ns, a, n) && unread_ref(y, n);
    let ex_b = exists|a: bool, n: Seq<u32>| #[trigger] pruvo_xml_spec::interp::refgraph::from_roots(y, ns, a, n) && unread_ref(y, n);
    if ex_a {
        let (a, n) = choose|a: bool, n: Seq<u32>| #[trigger] crate::docroots::root_reach(y, ns, a, n) && unread_ref(y, n);
        assert(pruvo_xml_spec::interp::refgraph::from_roots(y, ns, a, n));
    }
    if ex_b {
        let (a, n) = choose|a: bool, n: Seq<u32>| #[trigger] pruvo_xml_spec::interp::refgraph::from_roots(y, ns, a, n) && unread_ref(y, n);
        assert(crate::docroots::root_reach(y, ns, a, n));
    }
    assert(ex_a == ex_b);
    let rd = forall|k: int| 0 <= k < ns.len() ==> dn(nl, #[trigger] ns[k].1);
    let ms = exists|w: int| 0 <= w < marks.len() && #[trigger] marks[w] && src[w];
    let co = exists|q: int| 0 <= q < roots.len() && #[trigger] co_reach(gr.adj@, src, roots[q] as int);
    assert(ex_a == !(all_declared(y, ns, nl) && all_rt(rts, marks)));
    assert(all_declared(y, ns, nl) == (rd && nodes_declared(rts, marks, nl)));
    assert((nodes_declared(rts, marks, nl) && all_rt(rts, marks)) == !ms);
    assert(ms == co);

}

/// The cost of `value_bad` on a value of `l` characters, with `lg` the depth of the names' sort.
pub open spec fn value_cost(l: int, lg: int) -> int {
    (lg + 1) * (10 * l) + 11 * l + 6
}

/// **Whether the default value `v` reads an unread reference** over the DTD as read before its
/// root, `y` (`interp::unread::bad_default`), given the nodes from which a source is reached
/// (`co`): its references, a lookup each, and their nodes' marks.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
// `gr` is read only by the proof, which normal builds erase.
#[allow(clippy::too_many_arguments, unused_variables)]
pub fn value_bad(
    v: &[u32],
    gr: &RGraph,
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    co: &[bool],
    Ghost(rts): Ghost<Seq<Option<Vec<u32>>>>,
    Ghost(y): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(src): Ghost<Seq<bool>>,
) -> (res: (bool, Ghost<nat>))
    requires
        pruvo_xml_spec::common::p_att_value()(v@),
        path_ctx(gr, rts, g, y, bs),
        crate::rgraph::names_ok(nl, ids@, g, y),
        src_ok(rts, nl, src),
        graph_ok(gr.adj@),
        gr.adj@.len() == 2 * rts.len(),
        co@.len() == gr.adj@.len(),
        forall|w: int| 0 <= w < co@.len() ==> co@[w] == co_reach(gr.adj@, src, w),
    ensures
        res.0 == pruvo_xml_spec::interp::unread::bad_default(y, v@),
        res.1@ <= value_cost(v@.len() as int, clog(nl.v@.len() as nat) as int),
{
    hide(path_ctx);
    hide(co_reach);
    hide(pruvo_xml_spec::interp::unread::bad_default);
    proof {
        assert(crate::rgraph::tab_ok(g, y) && g.gnm@.len() < usize::MAX / 2 && rts.len() == g.gnm@.len()) by {
            reveal(path_ctx);
        }
    }
    let (sp, Ghost(c0)) = scan_p(v, ScX::Tag, false);
    let ghost ns = spans_view(v@, sp@);
    proof {
        pruvo_xml_spec::interp::refscan::lemma_att_value_refs_scan();
        assert(pruvo_xml_spec::interp::refscan::np() == pruvo_xml_spec::expansion::nothing::<RefT>());
        assert forall|ns2: Seq<RefT>| #[trigger] pruvo_xml_spec::expansion::att_value_t(
            pruvo_xml_spec::expansion::nothing(),
            pruvo_xml_spec::expansion::nothing(),
            pruvo_xml_spec::expansion::name_leaf(true),
        )(v@, ns2) <==> ns2 == ns by {}
        pruvo_xml_spec::interp::unread::lemma_bad_default(y, v@, ns);
    }
    let (rd, Ghost(c1)) = refs_declared(v, &sp, nl);
    let (roots, _, Ghost(c2)) = span_nodes(v, &sp, nl, ids, g, Ghost(y));
    proof {
        lemma_bad_value(gr, rts, g, y, bs, ns, roots@, nl, ids@, src);
        assert forall|q: int| 0 <= q < roots@.len() implies (#[trigger] roots@[q] as int) < co@.len() by {}
    }
    let mut q: usize = 0;
    let mut hit = false;
    while q < roots.len()
        invariant
            q <= roots@.len(),
            forall|q2: int| 0 <= q2 < roots@.len() ==> (#[trigger] roots@[q2] as int) < co@.len(),
            forall|w: int| 0 <= w < co@.len() ==> co@[w] == co_reach(gr.adj@, src, w),
            hit == exists|q2: int| 0 <= q2 < q && #[trigger] co_reach(gr.adj@, src, roots@[q2] as int),
        decreases roots@.len() - q,
    {
        if co[roots[q]] {
            hit = true;
        }
        proof {
            if co@[roots@[q as int] as int] {
                assert(co_reach(gr.adj@, src, roots@[q as int] as int));
            }
            if exists|q2: int| 0 <= q2 < q + 1 && #[trigger] co_reach(gr.adj@, src, roots@[q2] as int) {
                let q2 = choose|q2: int| 0 <= q2 < q + 1 && #[trigger] co_reach(gr.adj@, src, roots@[q2] as int);
                if q2 == q {
                    assert(co@[roots@[q as int] as int]);
                }
            }
        }
        q += 1;
    }
    proof {
        let l = v@.len() as int;
        let lg = clog(nl.v@.len() as nat) as int;
        assert((lg + 1) * (ssum(sp@) + 4 * sp@.len()) <= (lg + 1) * (5 * l)) by (nonlinear_arith)
            requires
                ssum(sp@) <= l,
                sp@.len() <= l,
                lg >= 0,
        ;
        assert(c0 + c1 + c2 + roots@.len() + 1 <= value_cost(l, lg)) by (nonlinear_arith)
            requires
                c0 <= 3 * l + 1,
                c1 <= (lg + 1) * (5 * l) + 3 * l + 1,
                c2 <= (lg + 1) * (5 * l) + 3 * l + 1,
                roots@.len() <= l,
                value_cost(l, lg) == (lg + 1) * (10 * l) + 11 * l + 6,
        ;
    }
    (!rd || hit, Ghost((c0 + c1 + c2 + roots@.len() + 1) as nat))
}

} // verus!
