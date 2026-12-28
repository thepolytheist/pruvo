//! The constraints on the references of one attribute-list declaration's default values (decision
//! 0020, step 3): Legal Character, `content`, No `<` in Attribute Values, the `AttValue` text,
//! Parsed Entity, No External Entity References and No Recursion, over what its references reach
//! through the DTD as read before it. Bind's table masked for the declaration
//! (`rootmask::lemma_mask_ok`) is that DTD's table, so the graph, the search and the checks of the
//! document element's references serve unchanged. The references are all in an attribute value
//! (`attonly::lemma_attlist_att`), and from there every edge stays in an attribute value, so No
//! Recursion is a cycle among the nodes reached (`lemma_att_norec`).

#[cfg(verus_only)]
use crate::atroots::att_at;
use crate::badnames::{Names, bad_names};
use crate::bind::Tree;
use crate::cycles::find_cycle;
#[cfg(verus_only)]
use crate::cycles::marked_cycle;
#[cfg(verus_only)]
use crate::dtree::{info_ok, lens};
#[cfg(verus_only)]
use crate::gepos::gpos_ok;
#[cfg(verus_only)]
use crate::gerts::rt_ok;
use crate::gerts::{GeNames, ge_names, ge_rts};
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::getab::ge_ok_s;
use crate::kindflags::kind_flags;
use crate::namechecks::none_flagged_x;
#[cfg(verus_only)]
use crate::namechecks::{lemma_none_bound, none_bound};
#[cfg(verus_only)]
use crate::norec::{
    cross_rec, lemma_graph_att_closed, lemma_norec, lemma_odd_path, norec_all, nr_ctx,
};
use crate::reach::reach_marks;
use crate::rgraph::RGraph;
use crate::rgraph::build_graph;
use crate::rgraph::span_nodes;
#[cfg(verus_only)]
use crate::rgraph::{edges_ok, graph_at, node};
#[cfg(verus_only)]
use crate::rgraph::{esum, path_ctx, rw};
use crate::rootmask::mask_table;
#[cfg(verus_only)]
use crate::rootmask::{lemma_mask_ok, lemma_split_at_root};
use crate::rtchecks::text_checks;
#[cfg(verus_only)]
use crate::rtchecks::{all_ok, lemma_all_ok};
use crate::rtrefs::scan_p;
#[cfg(verus_only)]
use crate::rtrefs::{spans_view, ssum};
#[cfg(verus_only)]
use crate::sortnames::wrange;
#[cfg(verus_only)]
use crate::sortnames::{clog, sort_bound};
#[cfg(verus_only)]
use pruvo_xml_spec::attlist::p_attlist_decl;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{external_def, unparsed_def};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::attlist_default_refs;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::dfltlegal::{decls, lemma_decls_atoms};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refgraph::graph_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refgraph::{ipath, reach_from};
use pruvo_xml_spec::interp::refscan::RefT;
use pruvo_xml_spec::interp::refscan::ScX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::{Sc, lemma_attlist_default_refs_scan, sc_view, scan};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Roots for references all in an attribute value are attribute nodes.
pub proof fn lemma_att_roots(roots: Seq<usize>, ns: Seq<RefT>, g: &GeTab)
    requires
        edges_ok(roots, ns, g),
        forall|k: int| 0 <= k < ns.len() ==> (#[trigger] ns[k]).0,
    ensures
        forall|q: int| 0 <= q < roots.len() ==> (#[trigger] roots[q]) % 2 == 1,
{
    assert forall|q: int| 0 <= q < roots.len() implies (#[trigger] roots[q]) % 2 == 1 by {
        let r = roots[q] as int;
        let j = r / 2;
        let b = r % 2 == 1;
        assert(node(j, b) == r);
        reveal(edges_ok);
        assert(g.gk@[j] != crate::bind::NONE);
        assert(roots.contains(node(j, b) as usize));
        let k = choose|k: int| 0 <= k < ns.len() && #[trigger] ns[k] == (b, g.gnm@[j]);
        assert(ns[k].0);
    }
}

/// **For references all in an attribute value, No Recursion is a cycle among the nodes reached.**
pub proof fn lemma_att_norec(
    gr: &RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    o: Seq<u32>,
    bs: Seq<int>,
    ns: Seq<RefT>,
    roots: Seq<usize>,
    marks: Seq<bool>,
)
    requires
        nr_ctx(gr, rts, g, o, bs, ns, roots, marks),
        forall|k: int| 0 <= k < ns.len() ==> (#[trigger] ns[k]).0,
    ensures
        norec_all(o, ns) == !marked_cycle(gr.adj@, marks),
{
    hide(norec_all);
    hide(marked_cycle);
    hide(graph_at);
    hide(edges_ok);
    assert(rts.len() == g.gnm@.len() && graph_at(gr, rts, g, rts.len() as int) && edges_ok(roots, ns, g));
    lemma_norec(gr, rts, g, o, bs, ns, roots, marks);
    lemma_att_roots(roots, ns, g);
    lemma_graph_att_closed(gr, rts, g);
    let adj = gr.adj@;
    assert(!cross_rec(adj, marks)) by {
        if cross_rec(adj, marks) {
            let (i, k) = choose|i: int, k: int| 0 <= 2 * i && 2 * i + 1 < adj.len() && #[trigger] marks[2 * i] && #[trigger] ipath(adj, 2 * i, 2 * i + 1, k);
            assert(adj.len() == 2 * rts.len()) by {
                reveal(graph_at);
            }
            assert(reach_from(adj, roots, 2 * i));
            let q = choose|q: int| 0 <= q < roots.len() && (roots[q] as int == 2 * i || exists|kk: int| #[trigger] ipath(adj, roots[q] as int, 2 * i, kk));
            assert(roots[q] % 2 == 1);
            if roots[q] as int != 2 * i {
                let kk = choose|kk: int| #[trigger] ipath(adj, roots[q] as int, 2 * i, kk);
                lemma_odd_path(adj, roots[q] as int, 2 * i, kk);
            }
        }
    }
}

// --- The graph of a root -----------------------------------------------------------------------------

/// The graph of a root: Bind's table masked for it, its names, replacement texts and graph, and the
/// names bound to unparsed and to external entities.
pub struct RootGraph {
    pub g: GeTab,
    pub gn: GeNames,
    pub rts: Vec<Option<Vec<u32>>>,
    pub gr: RGraph,
    pub unp: Names,
    pub ext: Names,
}

/// Bind's tree, as the graph needs it.
pub open spec fn tree_at(tr: &Tree, tv: Seq<Seq<u32>>) -> bool {
    &&& tr.texts@.len() == tv.len()
    &&& forall|k: int| 0 <= k < tv.len() ==> #[trigger] tr.texts@[k]@ == tv[k]
    &&& forall|k: int| 0 <= k < tv.len() ==> info_ok(tv[k], #[trigger] tr.infos@[k], tv)
}

/// What `root_graph` ensures of its graph `rg` over the DTD as read before the root, `y`, with `bs`
/// its split into declarations and white space.
pub open spec fn root_graph_ok(tr: &Tree, rg: &RootGraph, y: Seq<u32>, bs: Seq<int>, tv: Seq<Seq<u32>>) -> bool {
    &&& crate::getab::ge_ok(tr, &rg.g, y, tv)
    &&& path_ctx(&rg.gr, rg.rts@, &rg.g, y, bs)
    &&& crate::rgraph::names_ok(&rg.gn.names, rg.gn.ids@, &rg.g, y)
    &&& crate::badnames::names_ok(&rg.unp, y, unparsed_def())
    &&& crate::badnames::names_ok(&rg.ext, y, external_def())
    &&& rg.gr.adj@.len() == 2 * rg.rts@.len()
    &&& graph_ok(rg.gr.adj@)
    &&& esum(rg.gr.adj@, rg.gr.adj@.len() as int) <= 2 * rw(rg.rts@, rg.rts@.len() as int)
}

/// The cost of `root_graph`: the mask, the names and their sort, the replacement texts, the graph,
/// and the names of the unparsed and external entities.
pub open spec fn root_graph_cost(n: nat, tv: Seq<Seq<u32>>, rg: &RootGraph) -> int {
    12 * n + 209 * lens(tv) + 3 * tv.len() + 4 * sort_bound(3 * lens(tv), lens(tv)) + (10 * clog(rg.gn.names.v@.len() as nat) + 1000)
        * rw(rg.rts@, rg.rts@.len() as int) + 12
}

/// **The graph of the `AttlistDecl` at `o[s..e]`** over the DTD as read before it, `o[..s]`: Bind's
/// table `gb` masked by the reading's record of binding declarations (`g2`, `gend`), and the graph
/// built over it as over any table.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
#[allow(clippy::too_many_arguments)]
pub fn root_graph(
    tr: &Tree,
    gb: &GeTab,
    g2: &[Vec<Option<usize>>],
    gend: &[usize],
    s: usize,
    Ghost(o): Ghost<Seq<u32>>,
    Ghost(e): Ghost<int>,
    Ghost(gk2): Ghost<Seq<usize>>,
    Ghost(gq2): Ghost<Seq<usize>>,
    Ghost(gnm2): Ghost<Seq<Seq<u32>>>,
    Ghost(gs): Ghost<Seq<int>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (RootGraph, Ghost<Seq<int>>, Ghost<nat>))
    requires
        tree_at(tr, tv),
        crate::getab::ge_ok(tr, gb, o, tv),
        ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o, tv),
        gpos_ok(gk2, gnm2, gs, gend@, o),
        decls(o),
        att_at(o, s as int, e),
        gb.gnm@.len() < usize::MAX / 2,
    ensures
        root_graph_ok(tr, &res.0, o.subrange(0, s as int), res.1@, tv),
        res.0.g.gnm@ == gb.gnm@,
        res.0.rts@.len() == gb.gnm@.len(),
        res.0.gn.names.v@.len() <= lens(tv),
        res.0.unp.v@.len() <= lens(tv) && res.0.ext.v@.len() <= lens(tv),
        wrange(res.0.unp.v@, 0, res.0.unp.v@.len() as int) <= 3 * lens(tv),
        wrange(res.0.ext.v@, 0, res.0.ext.v@.len() as int) <= 3 * lens(tv),
        res.2@ <= root_graph_cost(gb.gnm@.len() as nat, tv, &res.0),
{
    hide(ge_ok_s);
    hide(gpos_ok);
    hide(info_ok);
    hide(graph_at);
    hide(rt_ok);
    hide(path_ctx);
    let ghost y = o.subrange(0, s as int);
    proof {
        reveal(ge_ok_s);
        assert(gb.gk@.len() == gb.gnm@.len() && gb.gq@.len() == gb.gnm@.len());
        assert forall|i: int| 0 <= i < gb.gk@.len() && #[trigger] gb.gk@[i] != crate::bind::NONE implies (gb.gk@[i] as int) < g2@.len() && (gb.gq@[i]
            as int) < g2@[gb.gk@[i] as int]@.len() by {
            assert(crate::getab::gids_ok(g2@, tr.infos@, gnm2, tv));
        }
    }
    let (g, Ghost(c0)) = mask_table(gb, g2, gend, s);
    proof {
        lemma_mask_ok(tr.gids@, g2@, tr.infos@, gb.gk@, gb.gq@, gb.gnm@, gk2, gq2, gnm2, gs, gend@, o, s as int, e, g.gk@, tv);
        assert(crate::getab::ge_ok(tr, &g, y, tv));
        crate::rgraph::lemma_tab_ok(tr, &g, y, tv);
        lemma_split_at_root(o, s as int, e);
    }
    let (gn, Ghost(c1)) = ge_names(tr, &g, Ghost(y), Ghost(tv));
    let (rts, Ghost(c2)) = ge_rts(tr, &g, Ghost(y), Ghost(tv));
    let (gr, Ghost(c3)) = build_graph(rts.as_slice(), &gn.names, gn.ids.as_slice(), &g, Ghost(y));
    let (unp, ext, _lt, Ghost(c4)) = bad_names(tr, &g, Ghost(y), Ghost(tv));
    let ghost bs = lemma_decls_atoms(y);
    proof {
        reveal(rt_ok);
        reveal(path_ctx);
        assert(path_ctx(&gr, rts@, &g, y, bs));
        crate::docroots::lemma_graph_ok(&gr, rts@, &g);
        assert(gr.adj@.len() == 2 * rts@.len()) by {
            reveal(graph_at);
        }
    }
    let rg = RootGraph { g, gn, rts, gr, unp, ext };
    (rg, Ghost(bs), Ghost((c0 + c1 + c2 + c3 + c4 + 1) as nat))
}

// --- The checks of a root ----------------------------------------------------------------------------

/// The cost of `root_checks`: per character of the declaration, its scan and lookups; the search,
/// the four text checks, the two kinds' flags and the cycle search over the root's graph.
pub open spec fn root_checks_cost(d: int, rg: &RootGraph) -> int {
    let lg = clog(rg.gn.names.v@.len() as nat);
    let wu = wrange(rg.unp.v@, 0, rg.unp.v@.len() as int);
    let wx = wrange(rg.ext.v@, 0, rg.ext.v@.len() as int);
    (lg + 1) * (5 * d + 2 * wu + 2 * wx) + 7 * d + 1004 * rw(rg.rts@, rg.rts@.len() as int) + 30 * rg.rts@.len() + 2 * rg.unp.v@.len() + 2
        * rg.ext.v@.len() + 20
}

/// **The constraints on the references of the `AttlistDecl` `o[s..e]`** over the DTD as read before
/// it, `y`, with `rg` its graph (`root_graph`): `res.4` its references (`attlist_default_refs`); for
/// each of the four text checks, whether every reference reached passes it (`all_ok`); Parsed
/// Entity, No External Entity References (`none_bound`); and No Recursion (`norec_all`).
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
#[allow(clippy::too_many_arguments, clippy::type_complexity, unused_variables)]
pub fn root_checks(
    o: &[u32],
    s: usize,
    e: usize,
    tr: &Tree,
    rg: &RootGraph,
    Ghost(y): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (Vec<bool>, bool, bool, bool, Ghost<Seq<RefT>>, Ghost<nat>))
    requires
        s <= e <= o@.len(),
        p_attlist_decl()(o@.subrange(s as int, e as int)),
        y == o@.subrange(0, s as int),
        root_graph_ok(tr, rg, y, bs, tv),
    ensures
        attlist_default_refs()(o@.subrange(s as int, e as int), res.4@),
        res.0@.len() == 4,
        forall|c: int| 0 <= c < 4 ==> #[trigger] res.0@[c] == all_ok(c, y, res.4@),
        res.1 == none_bound(y, res.4@, unparsed_def(), false),
        res.2 == none_bound(y, res.4@, external_def(), true),
        res.3 == norec_all(y, res.4@),
        res.5@ <= root_checks_cost(e - s, rg),
{
    hide(root_graph_ok);
    hide(path_ctx);
    hide(graph_at);
    hide(all_ok);
    hide(none_bound);
    hide(norec_all);
    hide(marked_cycle);
    hide(reach_from);
    hide(crate::rgraph::edges_ok);
    hide(nr_ctx);
    hide(attlist_default_refs);
    hide(p_attlist_decl);
    let ghost adj = rg.gr.adj@;
    let ghost h = rg.rts@.len() as int;
    let ghost rws = rw(rg.rts@, rg.rts@.len() as int);
    proof {
        reveal(root_graph_ok);
        assert(crate::rgraph::tab_ok(&rg.g, y) && rg.g.gnm@.len() < usize::MAX / 2 && rg.rts@.len() == rg.g.gnm@.len()) by {
            reveal(path_ctx);
        }
    }
    let d = slice_subrange(o, s, e);
    let (sp, Ghost(c0)) = scan_p(d, ScX::Tag, false);
    let ghost ns = spans_view(d@, sp@);
    proof {
        lemma_attlist_default_refs_scan();
        assert(sc_view(ScX::Tag, d@, 0) == Sc::Tag);
        assert(d@ =~= o@.subrange(s as int, e as int));
        assert(attlist_default_refs()(d@, ns)) by {
            reveal(attlist_default_refs);
            reveal(p_attlist_decl);
        }
        crate::attonly::lemma_attlist_att();
        assert(forall|k: int| 0 <= k < ns.len() ==> (#[trigger] ns[k]).0);
    }
    let (roots, _, Ghost(c1)) = span_nodes(d, &sp, &rg.gn.names, rg.gn.ids.as_slice(), &rg.g, Ghost(y));
    proof {
        assert forall|q: int| 0 <= q < roots@.len() implies (#[trigger] roots@[q] as int) < adj.len() by {
            reveal(crate::rgraph::edges_ok);
        }
    }
    let (marks, Ghost(c2)) = reach_marks(rg.gr.adj.as_slice(), roots.as_slice());
    let (ok, Ghost(c3)) = text_checks(&rg.gr, rg.rts.as_slice(), marks.as_slice(), &rg.g, Ghost(y), Ghost(bs));
    proof {
        assert forall|c: int| 0 <= c < 4 implies #[trigger] ok@[c] == all_ok(c, y, ns) by {
            lemma_all_ok(&rg.gr, rg.rts@, &rg.g, y, bs, ns, roots@, marks@, c);
        }
    }
    let (fu, Ghost(c4)) = kind_flags(&rg.unp, &rg.gn.names, rg.gn.ids.as_slice(), &rg.g, Ghost(y), Ghost(unparsed_def()));
    let (fx, Ghost(c5)) = kind_flags(&rg.ext, &rg.gn.names, rg.gn.ids.as_slice(), &rg.g, Ghost(y), Ghost(external_def()));
    let (pe, Ghost(c6)) = none_flagged_x(marks.as_slice(), fu.as_slice(), false);
    let (ne, Ghost(c7)) = none_flagged_x(marks.as_slice(), fx.as_slice(), true);
    proof {
        lemma_none_bound(&rg.gr, rg.rts@, &rg.g, y, bs, ns, roots@, marks@, fu@, unparsed_def(), false);
        lemma_none_bound(&rg.gr, rg.rts@, &rg.g, y, bs, ns, roots@, marks@, fx@, external_def(), true);
        crate::norec::lemma_marks_closed(adj, roots@, marks@);
    }
    let (cyc, Ghost(c8)) = find_cycle(rg.gr.adj.as_slice(), marks.as_slice());
    proof {
        assert(nr_ctx(&rg.gr, rg.rts@, &rg.g, y, bs, ns, roots@, marks@)) by {
            reveal(nr_ctx);
        }
        lemma_att_norec(&rg.gr, rg.rts@, &rg.g, y, bs, ns, roots@, marks@);
        let lg = clog(rg.gn.names.v@.len() as nat);
        let wu = wrange(rg.unp.v@, 0, rg.unp.v@.len() as int);
        let wx = wrange(rg.ext.v@, 0, rg.ext.v@.len() as int);
        let dl = e - s;
        assert(ssum(sp@) <= dl && sp@.len() <= dl);
        assert(c1 <= (lg + 1) * (ssum(sp@) + 4 * sp@.len()) + 3 * sp@.len() + 1);
        assert((lg + 1) * (ssum(sp@) + 4 * sp@.len()) <= (lg + 1) * (5 * dl)) by (nonlinear_arith)
            requires
                ssum(sp@) <= dl,
                sp@.len() <= dl,
                lg >= 0,
        ;
        assert((lg + 1) * (5 * dl) + 2 * (lg + 1) * wu + 2 * (lg + 1) * wx == (lg + 1) * (5 * dl + 2 * wu + 2 * wx)) by (nonlinear_arith);
    }
    (ok, pe, ne, !cyc, Ghost(ns), Ghost((c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + 1) as nat))
}

} // verus!
