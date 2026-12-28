//! Which definitions of an attribute-list declaration give a default value that reads an unread
//! reference (part (B) of `OUT-OF-SCOPE-UNREAD-ENTITY`, `interp::unread::bad_default`; decision
//! 0018, step 6c), over the DTD as read before the declaration. A declaration whose default values
//! hold no reference has none; otherwise its graph (`dfltchecks::root_graph`), its sources
//! (`badvals::node_src`), one search of the reversed graph (`rreach::co_reach_marks`), and a check
//! of each value (`badvals::value_bad`).

use crate::attdefs::ADef;
use crate::attdefs::def_value;
#[cfg(verus_only)]
use crate::attdefs::{def_ok, defs_ok, val_at};
use crate::badvals::{node_src, value_bad};
#[cfg(verus_only)]
use crate::badvals::{src_ok, value_cost};
use crate::bind::Tree;
use crate::dfltchecks::root_graph;
#[cfg(verus_only)]
use crate::dfltchecks::tree_at;
#[cfg(verus_only)]
use crate::dtree::lens;
#[cfg(verus_only)]
use crate::gepos::gpos_ok;
#[cfg(verus_only)]
use crate::gerts::rt_ok;
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::getab::ge_ok_s;
#[cfg(verus_only)]
use crate::rgraph::{esum, path_ctx, rw};
#[cfg(verus_only)]
use crate::rreach::co_reach;
use crate::rreach::co_reach_marks;
use crate::rtrefs::scan_p;
#[cfg(verus_only)]
use crate::rtrefs::spans_view;
#[cfg(verus_only)]
use crate::sortnames::clog;
#[cfg(verus_only)]
use crate::theorems::root_has_refs;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::attlist_default_refs;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::dfltlegal::decls;
use pruvo_xml_spec::interp::refscan::ScX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::{RefT, Sc, lemma_attlist_default_refs_scan, sc_view};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unread::bad_default;
use pruvo_xml_spec::params::DefaultRoot;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// The definition `x` ends with a default value that reads an unread reference over `y`.
pub open spec fn vbad(o: Seq<u32>, x: ADef, y: Seq<u32>) -> bool {
    exists|vs: int| #[trigger] val_at(o, x, vs) && bad_default(y, o.subrange(vs, x.end as int))
}

/// The extra cost of the marks over a root's graph: its sources, the search, and each value.
pub open spec fn mark_extra(l: nat, r: int, n: nat, d: int) -> int {
    (10 * clog(l) + 811) * r + 23 * n + (clog(l) + 1) * (10 * d) + 25 * d + 11
}

/// **The marks of the definitions `v` of the `AttlistDecl` `o[s..e]`** (from `attdefs::att_defs`):
/// whether its declaration holds a reference in a default value (`theorems::root_has_refs`), and
/// for each definition, when it does, whether its default value reads an unread reference
/// (`vbad`).
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
#[allow(clippy::too_many_arguments, clippy::len_zero)]
pub fn root_marks(
    o: &[u32],
    s: usize,
    e: usize,
    v: &[ADef],
    tr: &Tree,
    gb: &GeTab,
    g2: &[Vec<Option<usize>>],
    gend: &[usize],
    Ghost(r): Ghost<DefaultRoot>,
    Ghost(en1): Ghost<int>,
    Ghost(c): Ghost<int>,
    Ghost(gk2): Ghost<Seq<usize>>,
    Ghost(gq2): Ghost<Seq<usize>>,
    Ghost(gnm2): Ghost<Seq<Seq<u32>>>,
    Ghost(gs): Ghost<Seq<int>>,
    Ghost(ro): Ghost<Seq<Option<Vec<u32>>>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (Vec<bool>, bool, Ghost<nat>))
    requires
        s <= en1 <= c <= e <= o@.len(),
        defs_ok(o@, en1, c, v@),
        v@.len() <= e - s,
        r.0 == o@.subrange(0, s as int),
        r.3 == o@.subrange(s as int, e as int),
        pruvo_xml_spec::attlist::p_attlist_decl()(r.3),
        crate::atroots::att_at(o@, s as int, e as int),
        decls(o@),
        tree_at(tr, tv),
        crate::getab::ge_ok(tr, gb, o@, tv),
        ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
        gpos_ok(gk2, gnm2, gs, gend@, o@),
        gb.gnm@.len() < usize::MAX / 2,
        ro.len() == gb.gnm@.len(),
        forall|i: int| 0 <= i < ro.len() ==> #[trigger] rt_ok(ro, gb, o@, i),
    ensures
        res.0@.len() == v@.len(),
        res.1 == root_has_refs(r),
        forall|q: int| 0 <= q < v@.len() ==> #[trigger] res.0@[q] == (res.1 && vbad(o@, v@[q], r.0)),
        res.2@ <= 3 * (e - s) + 2 * v@.len() + 4 + if res.1 {
            crate::dfltall::root_bound(gb.gnm@.len() as nat, lens(tv), tv.len(), rw(ro, ro.len() as int), e - s) + mark_extra(
                lens(tv),
                rw(ro, ro.len() as int),
                gb.gnm@.len() as nat,
                e - s,
            )
        } else {
            0
        },
{
    hide(attlist_default_refs);
    hide(ge_ok_s);
    hide(gpos_ok);
    hide(tree_at);
    hide(decls);
    hide(crate::getab::ge_ok);
    hide(crate::atroots::att_at);
    hide(crate::dfltchecks::root_graph_ok);
    hide(crate::dfltall::root_bound);
    hide(crate::dfltchecks::root_graph_cost);
    hide(def_ok);
    let d = slice_subrange(o, s, e);
    let (sp, Ghost(c0)) = scan_p(d, ScX::Tag, false);
    let ghost ns = spans_view(d@, sp@);
    proof {
        lemma_attlist_default_refs_scan();
        assert(sc_view(ScX::Tag, d@, 0) == Sc::Tag);
        assert(d@ =~= r.3);
        assert(attlist_default_refs()(r.3, ns)) by {
            reveal(attlist_default_refs);
        }
        assert(root_has_refs(r) == (ns.len() > 0)) by {
            if root_has_refs(r) {
                let ns2 = choose|ns2: Seq<(bool, Seq<u32>)>| #[trigger] attlist_default_refs()(r.3, ns2) && ns2.len() > 0;
                crate::dfltall::lemma_one_trace(r.3, ns, ns2);
            }
        }
    }
    let m = v.len();
    let mut marks: Vec<bool> = Vec::new();
    if sp.len() == 0 {
        let mut q: usize = 0;
        while q < m
            invariant
                m == v@.len(),
                q <= m,
                marks@.len() == q,
                forall|q2: int| 0 <= q2 < q ==> !(#[trigger] marks@[q2]),
            decreases m - q,
        {
            marks.push(false);
            q += 1;
        }
        // An iteration and a push per definition.
        return (marks, false, Ghost(c0 + 2 * m as nat + 1));
    }
    let ghost y = o@.subrange(0, s as int);
    let (rg, Ghost(bs), Ghost(c1)) = root_graph(
        tr,
        gb,
        g2,
        gend,
        s,
        Ghost(o@),
        Ghost(e as int),
        Ghost(gk2),
        Ghost(gq2),
        Ghost(gnm2),
        Ghost(gs),
        Ghost(tv),
    );
    proof {
        reveal(crate::dfltchecks::root_graph_ok);
        assert(path_ctx(&rg.gr, rg.rts@, &rg.g, y, bs));
        assert(rg.rts@.len() == rg.g.gnm@.len() && rg.g.gnm@.len() < usize::MAX / 2 && crate::pframe::rtx_ok(rg.gr.rw@, rg.rts@)) by {
            reveal(path_ctx);
        }
    }
    let (src, Ghost(c2)) = node_src(rg.rts.as_slice(), rg.gr.rw.as_slice(), &rg.gn.names);
    let (co, Ghost(c3)) = co_reach_marks(rg.gr.adj.as_slice(), src.as_slice());
    let ghost lg = clog(rg.gn.names.v@.len() as nat);
    let ghost mut cost: int = 0;
    let mut q: usize = 0;
    while q < m
        invariant
            m == v@.len(),
            q <= m,
            s <= en1 <= c <= e <= o@.len(),
            defs_ok(o@, en1, c, v@),
            y == o@.subrange(0, s as int),
            path_ctx(&rg.gr, rg.rts@, &rg.g, y, bs),
            crate::rgraph::names_ok(&rg.gn.names, rg.gn.ids@, &rg.g, y),
            src_ok(rg.rts@, &rg.gn.names, src@),
            pruvo_xml_spec::interp::refgraph::graph_ok(rg.gr.adj@),
            rg.gr.adj@.len() == 2 * rg.rts@.len(),
            co@.len() == rg.gr.adj@.len(),
            forall|w: int| 0 <= w < co@.len() ==> co@[w] == co_reach(rg.gr.adj@, src@, w),
            lg == clog(rg.gn.names.v@.len() as nat),
            marks@.len() == q,
            forall|q2: int| 0 <= q2 < q ==> #[trigger] marks@[q2] == vbad(o@, v@[q2], y),
            0 <= cost <= (lg + 1) * (10 * (crate::attdefs::dpos(v@, c, q as int) - en1)) + 12 * (crate::attdefs::dpos(v@, c, q as int) - en1) + 10 * q,
        decreases m - q,
    {
        let x = v[q];
        let ghost cost0 = cost;
        proof {
            assert(def_ok(o@, x));
            assert(en1 <= x.start && x.end <= c);
            assert(x.start <= x.end) by {
                reveal(def_ok);
            }
        }
        let (vo, Ghost(cv)) = def_value(o, x);
        match vo {
            Some(vs) => {
                let ghost (vs2, _ty) = crate::attdefs::lemma_val_exists(o@, x);
                proof {
                    crate::attdefs::lemma_val_unique(o@, x, vs as int, vs2);
                    assert(x.end <= o@.len()) by {
                        reveal(def_ok);
                    }
                }
                let val = slice_subrange(o, vs, x.end);
                let (b, Ghost(cb)) = value_bad(
                    val,
                    &rg.gr,
                    &rg.gn.names,
                    rg.gn.ids.as_slice(),
                    &rg.g,
                    co.as_slice(),
                    Ghost(rg.rts@),
                    Ghost(y),
                    Ghost(bs),
                    Ghost(src@),
                );
                marks.push(b);
                proof {
                    assert(val@ == o@.subrange(vs as int, x.end as int));
                    assert(vbad(o@, x, y) == b) by {
                        if vbad(o@, x, y) {
                            let vs3 = choose|vs3: int| #[trigger] val_at(o@, x, vs3) && bad_default(y, o@.subrange(vs3, x.end as int));
                            crate::attdefs::lemma_val_unique(o@, x, vs as int, vs3);
                        }
                    }
                    let l = x.end - x.start;
                    assert(val@.len() <= l);
                    assert(value_cost(val@.len() as int, lg as int) <= (lg + 1) * (10 * l) + 11 * l + 6) by (nonlinear_arith)
                        requires
                            value_cost(val@.len() as int, lg as int) == (lg + 1) * (10 * val@.len()) + 11 * val@.len() + 6,
                            val@.len() <= l,
                            lg >= 0,
                    ;
                    cost = cost + cv + cb + 2;
                    assert(cost <= cost0 + (lg + 1) * (10 * l) + 12 * l + 9);
                }
            },
            None => {
                marks.push(false);
                proof {
                    assert(!vbad(o@, x, y)) by {
                        if vbad(o@, x, y) {
                            let vs3 = choose|vs3: int| #[trigger] val_at(o@, x, vs3) && bad_default(y, o@.subrange(vs3, x.end as int));
                        }
                    }
                    cost = cost + cv + 2;
                    let l = x.end - x.start;
                    assert((lg + 1) * (10 * l) >= 0) by (nonlinear_arith)
                        requires
                            lg >= 0,
                            l >= 0,
                    ;
                    assert(cost <= cost0 + (lg + 1) * (10 * l) + 12 * l + 9);
                }
            },
        }
        proof {
            let l = x.end - x.start;
            let p0 = crate::attdefs::dpos(v@, c, q as int);
            let p1 = crate::attdefs::dpos(v@, c, q + 1);
            assert(p0 == x.start);
            assert(p1 == x.end) by {
                if q + 1 < v@.len() {
                    assert(v@[q as int].end == v@[q + 1].start);
                } else {
                    assert(v@.last() == v@[q as int]);
                }
            }
            assert((lg + 1) * (10 * (p0 - en1)) + (lg + 1) * (10 * l) == (lg + 1) * (10 * (p1 - en1))) by (nonlinear_arith)
                requires
                    p1 - en1 == (p0 - en1) + l,
            ;
            assert(cost <= (lg + 1) * (10 * (p1 - en1)) + 12 * (p1 - en1) + 10 * (q + 1));
            assert forall|q2: int| 0 <= q2 < q + 1 implies #[trigger] marks@[q2] == vbad(o@, v@[q2], y) by {}
        }
        q += 1;
    }
    proof {
        let pm = crate::attdefs::dpos(v@, c, m as int);
        assert(pm == c);
        assert(c - en1 <= e - s);
        assert((lg + 1) * (10 * (c - en1)) <= (lg + 1) * (10 * (e - s))) by (nonlinear_arith)
            requires
                c - en1 <= e - s,
                lg >= 0,
        ;
        // The graph's sizes against the root's bound.
        crate::dfltall::lemma_rts_mask(rg.rts@, ro, &rg.g, gb, o@, s as int, e as int);
        crate::dfltall::lemma_rw_nonneg(rg.rts@, rg.rts@.len() as int);
        crate::dfltall::lemma_root_cost(&rg, gb.gnm@.len() as nat, tv, rw(ro, ro.len() as int), e - s);
        reveal(crate::dfltchecks::root_graph_cost);
        reveal(crate::dfltall::root_bound);
        let l = lens(tv);
        let rr = rw(ro, ro.len() as int);
        crate::sortnames::lemma_clog_mono(rg.gn.names.v@.len() as nat, l);
        let cl = clog(l);
        let w = rw(rg.rts@, rg.rts@.len() as int);
        assert((10 * lg + 805) * w <= (10 * cl + 805) * rr) by (nonlinear_arith)
            requires
                0 <= lg <= cl,
                0 <= w <= rr,
        ;
        assert((lg + 1) * (10 * (e - s)) <= (cl + 1) * (10 * (e - s))) by (nonlinear_arith)
            requires
                0 <= lg <= cl,
                e - s >= 0,
        ;
        assert(esum(rg.gr.adj@, rg.gr.adj@.len() as int) <= 2 * w);
        let n = gb.gnm@.len();
        assert(rg.rts@.len() == n);
        assert(crate::dfltchecks::root_checks_cost(e - s, &rg) >= 0) by {
            let lg2 = clog(rg.gn.names.v@.len() as nat);
            let wu = crate::sortnames::wrange(rg.unp.v@, 0, rg.unp.v@.len() as int);
            let wx = crate::sortnames::wrange(rg.ext.v@, 0, rg.ext.v@.len() as int);
            assert((lg2 + 1) * (5 * (e - s) + 2 * wu + 2 * wx) >= 0) by (nonlinear_arith)
                requires
                    lg2 >= 0,
                    e - s >= 0,
                    wu >= 0,
                    wx >= 0,
            ;
        }
        assert(c1 <= crate::dfltall::root_bound(n as nat, l, tv.len(), rr, e - s));
        assert(c2 + c3 <= (10 * cl + 811) * rr + 23 * n + 5) by (nonlinear_arith)
            requires
                c2 <= (10 * lg + 805) * w + 3 * n + 1,
                c3 <= 20 * n + 6 * w + 4,
                (10 * lg + 805) * w <= (10 * cl + 805) * rr,
                0 <= w <= rr,
        ;
        assert(cost <= (cl + 1) * (10 * (e - s)) + 12 * (e - s) + 10 * m);
        assert(m <= e - s);
    }
    (marks, true, Ghost((c0 + c1 + c2 + c3 + cost + 2) as nat))
}

} // verus!
