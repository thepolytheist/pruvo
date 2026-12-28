//! WFC Entity Declared on the references in the default values of the internal subset itself
//! (decision 0018, step 5d; decision 0020; `expansion::default_reachable_declaring`): a reference
//! in a default value, or one it reaches through the replacement texts of the subset's own
//! declarations before it, names an entity those declarations declare, or a predefined one.
//!
//! Where the WFC applies, those default values are the subset's own `AttlistDecl` items, each read
//! against the subset's own text before it (`toproots::lemma_tops_dtd`). The table of the subset as
//! written (`rawtab`), built item by item, describes exactly that text when it reaches an
//! `AttlistDecl` item, so `dflt_declared` checks each one there, against the table as it stands;
//! the graph, the search and the checks of `declchecks` serve it unchanged, and nothing is copied or
//! kept.

use crate::bind::NONE;
use crate::bind::Tree;
use crate::declchecks::{RawGraph, nodes_declared_x, refs_declared};
#[cfg(verus_only)]
use crate::declchecks::{all_declared, dn, lemma_all_declared, raw_graph_ok, tree_in};
#[cfg(verus_only)]
use crate::docroots::root_reach;
#[cfg(verus_only)]
use crate::dtree::lens;
#[cfg(verus_only)]
use crate::dtree::sub;
#[cfg(verus_only)]
use crate::gebinds::ge_declares;
#[cfg(verus_only)]
use crate::gerts::rt_ok;
use crate::gerts::{ge_names, ge_rts};
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::getab::{
    ge_ok_s, item_text, lemma_ge_known, lemma_ge_known_decl, lemma_ge_new, lemma_spaces,
};
#[cfg(verus_only)]
use crate::peids::ge_name_of;
#[cfg(verus_only)]
use crate::rawbind::{first_named, named_at};
#[cfg(verus_only)]
use crate::rawtab::{lemma_named_gid, lemma_named_numbered, root_ok};
use crate::reach::reach_marks;
use crate::rgraph::{build_graph, span_nodes};
#[cfg(verus_only)]
use crate::rgraph::{graph_at, path_ctx, rw};
use crate::rtrefs::scan_p;
#[cfg(verus_only)]
use crate::rtrefs::{spans_view, ssum};
#[cfg(verus_only)]
use crate::skeleton::Item;
use crate::skeleton::Part;
#[cfg(verus_only)]
use crate::skeleton::{items_tile, subset_kind};
#[cfg(verus_only)]
use crate::sortnames::{clog, sort_bound};
#[cfg(verus_only)]
use crate::toproots::{att_upto, own_before};
#[cfg(verus_only)]
use pruvo_xml_spec::attlist::p_attlist_decl;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::declared_names;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::attlist_default_refs;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::bind::{atoms, lemma_atoms_cat2, lemma_atoms_empty, lemma_atoms_one};
use pruvo_xml_spec::interp::refscan::ScX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::{RefT, Sc, lemma_attlist_default_refs_scan, sc_view};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::atoms_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_grammar;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// What the table `g` at item `q` describes: the subset's own text before `q` (`ge_ok_s`), which declares
/// a general entity exactly when one of the declaration items before `q` does.
pub open spec fn snap_ok(tr: &Tree, q: int, g: &GeTab, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>) -> bool {
    let t0 = tv[0];
    let v = tr.infos@[0].items@;
    let y = own_before(t0, v, q);
    &&& q < v.len()
    &&& g.gnm@ == gnm
    &&& ge_ok_s(tr.gids@, tr.infos@, g.gk@, g.gq@, gnm, y, tv)
    &&& atoms(y)
    &&& forall|n: Seq<u32>| #[trigger] ge_declares(y, n) == (p_name_grammar()(n) && exists|r: int| 0 <= r < q && #[trigger] named_at(t0, v, r, n))
    &&& forall|i: int|
        0 <= i < gnm.len() && #[trigger] g.gk@[i] != NONE ==> g.gk@[i] == 0 && first_named(t0, v, g.gq@[i] as int, gnm[i])
}

/// The table at item `q` of the loop of `dflt_declared` describes the subset's own text before `q`,
/// which declares a general entity exactly when a declaration item before `q` does.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_snap(tr: &Tree, g: &GeTab, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>, pre: Seq<u32>, q: int)
    requires
        root_ok(tr, gnm, tv),
        gnm.len() <= usize::MAX,
        0 <= q < tr.infos@[0].items@.len(),
        g.gnm@ == gnm,
        ge_ok_s(tr.gids@, tr.infos@, g.gk@, g.gq@, gnm, pre, tv),
        forall|i: int|
            0 <= i < gnm.len() && #[trigger] g.gk@[i] != NONE ==> g.gk@[i] == 0 && (g.gq@[i] as int) < q && first_named(
                tv[0],
                tr.infos@[0].items@,
                g.gq@[i] as int,
                gnm[i],
            ),
        forall|i: int, r: int|
            0 <= i < gnm.len() && 0 <= r < q && p_name_grammar()(gnm[i]) && #[trigger] g.gk@[i] == NONE ==> !#[trigger] named_at(
                tv[0],
                tr.infos@[0].items@,
                r,
                gnm[i],
            ),
    ensures
        forall|n: Seq<u32>| #[trigger] ge_declares(pre, n) == (p_name_grammar()(n) && exists|r: int|
            0 <= r < q && #[trigger] named_at(tv[0], tr.infos@[0].items@, r, n)),
{
    let t0 = tv[0];
    let v = tr.infos@[0].items@;
    assert forall|n: Seq<u32>| #[trigger] ge_declares(pre, n) == (p_name_grammar()(n) && exists|r: int|
        0 <= r < q && #[trigger] named_at(t0, v, r, n)) by {
        if ge_declares(pre, n) {
            let i = choose|i: int| 0 <= i < gnm.len() && gnm[i] == n;
            assert(g.gk@[i] != NONE);
            let r = g.gq@[i] as int;
            assert(first_named(t0, v, r, gnm[i]));
            assert(named_at(t0, v, r, n));
            assert(tr.gids@[0]@[r] == Some(i as usize));
            assert(crate::getab::gids_ok(tr.gids@, tr.infos@, gnm, tv));
            assert(ge_name_of(t0, v[r]) == Some(gnm[i]));
            assert(p_name_grammar()(n));
        }
        if p_name_grammar()(n) && exists|r: int| 0 <= r < q && #[trigger] named_at(t0, v, r, n) {
            let r = choose|r: int| 0 <= r < q && #[trigger] named_at(t0, v, r, n);
            let i = lemma_named_numbered(tr, gnm, tv, r, n);
            if g.gk@[i] == NONE {
                assert(!named_at(t0, v, r, gnm[i]));
            }
            assert(ge_declares(pre, gnm[i]));
        }
    }
}

// --- One default value -------------------------------------------------------------------------------

/// WFC Entity Declared on the default values of the `AttlistDecl` `d` read against `y`: every
/// reference in them, or one they reach through `y`'s replacement texts, names an entity `y`
/// declares, or a predefined one (`expansion::default_reachable_declaring`).
pub open spec fn decl_ok(y: Seq<u32>, d: Seq<u32>) -> bool {
    forall|ns: Seq<RefT>, a: bool, m: Seq<u32>| attlist_default_refs()(d, ns) && #[trigger] root_reach(y, ns, a, m) ==> declared_names(y)(m)
}

/// The cost of one default value's check with references: the names, the replacement texts and
/// the graph of its table, and the search and lookups over a declaration of length `l`.
pub open spec fn decl_bound(n: int, ln: nat, tl: int, w: int, l: int) -> int {
    148 * ln + 2 * tl + sort_bound(3 * ln, ln) + (20 * clog(ln) + 1807) * w + (clog(ln) + 1) * (10 * l) + 10 * l + 18 * n + 16
}

/// **WFC Entity Declared on the default values of the `AttlistDecl` at item `q`**
/// (`decl_ok`), against the subset's own text before it: `res.1` says whether they have
/// references; the graph over the table `g` there, the search from them, and the two checks, only then.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
#[allow(clippy::type_complexity, clippy::len_zero)]
pub fn att_declared(tr: &Tree, q: usize, g: &GeTab, Ghost(gnm): Ghost<Seq<Seq<u32>>>, Ghost(tv): Ghost<Seq<Seq<u32>>>) -> (res: (
    bool,
    bool,
    Ghost<Seq<Option<Vec<u32>>>>,
    Ghost<nat>,
))
    requires
        tree_in(tr, gnm, tv),
        snap_ok(tr, q as int, g, gnm, tv),
        p_attlist_decl()(sub(tv[0], tr.infos@[0].items@[q as int])),
    ensures
        res.0 == decl_ok(own_before(tv[0], tr.infos@[0].items@, q as int), sub(tv[0], tr.infos@[0].items@[q as int])),
        res.1 == exists|ns: Seq<RefT>| #[trigger] attlist_default_refs()(sub(tv[0], tr.infos@[0].items@[q as int]), ns) && ns.len() > 0,
        res.1 ==> res.2@.len() == gnm.len(),
        res.1 ==> forall|i: int| 0 <= i < gnm.len() ==> #[trigger] rt_ok(res.2@, g, own_before(tv[0], tr.infos@[0].items@, q as int), i),
        res.3@ <= 3 * (tr.infos@[0].items@[q as int].end - tr.infos@[0].items@[q as int].start) + 2 + if res.1 {
            decl_bound(
                gnm.len() as int,
                lens(tv),
                tv.len() as int,
                rw(res.2@, res.2@.len() as int),
                tr.infos@[0].items@[q as int].end - tr.infos@[0].items@[q as int].start,
            )
        } else {
            0
        },
{
    hide(crate::dtree::info_ok);
    hide(graph_at);
    hide(rt_ok);
    hide(path_ctx);
    hide(ge_ok_s);
    hide(attlist_default_refs);
    hide(root_reach);
    hide(decl_bound);
    let ghost t0 = tv[0];
    let ghost v = tr.infos@[0].items@;
    let ghost y = own_before(t0, v, q as int);
    proof {
        assert(root_ok(tr, gnm, tv));
        assert(tr.texts@[0]@ == t0);
        assert(items_tile(t0, v, 0, t0.len() as int, subset_kind())) by {
            reveal(crate::dtree::info_ok);
        }
        assert(crate::skeleton::item_ok(t0, v[q as int]));
    }
    let it = tr.infos[0].items[q];
    let d = slice_subrange(tr.texts[0].as_slice(), it.start, it.end);
    let (sp, Ghost(c0)) = scan_p(d, ScX::Tag, false);
    let ghost ns = spans_view(d@, sp@);
    let ghost dd = sub(t0, v[q as int]);
    proof {
        assert(d@ =~= dd);
        lemma_attlist_default_refs_scan();
        assert(sc_view(ScX::Tag, d@, 0) == Sc::Tag);
        assert(attlist_default_refs()(dd, ns)) by {
            reveal(attlist_default_refs);
        }
        assert forall|ns2: Seq<RefT>| #[trigger] attlist_default_refs()(dd, ns2) implies ns2 == ns by {
            crate::dfltall::lemma_one_trace(dd, ns, ns2);
        }
    }
    if sp.len() == 0 {
        proof {
            assert(decl_ok(y, dd)) by {
                assert forall|ns2: Seq<RefT>, b: bool, m: Seq<u32>| attlist_default_refs()(dd, ns2) && #[trigger] root_reach(y, ns2, b, m) implies declared_names(y)(m) by {
                    assert(ns2 == ns);
                    reveal(root_reach);
                }
            }
            assert(!exists|ns2: Seq<RefT>| #[trigger] attlist_default_refs()(dd, ns2) && ns2.len() > 0);
        }
        return (true, false, Ghost(Seq::empty()), Ghost((c0 + 1) as nat));
    }
    proof {
        assert(crate::getab::ge_ok(tr, g, y, tv));
        crate::rgraph::lemma_tab_ok(tr, g, y, tv);
    }
    let (gn, Ghost(c1)) = ge_names(tr, g, Ghost(y), Ghost(tv));
    let (rts, Ghost(c2)) = ge_rts(tr, g, Ghost(y), Ghost(tv));
    proof {
        assert(g.gnm@.len() < usize::MAX / 2);
    }
    let (gr, Ghost(c3)) = build_graph(rts.as_slice(), &gn.names, gn.ids.as_slice(), g, Ghost(y));
    let ghost bs = choose|b: Seq<int>| #[trigger] atoms_ok(y, b);
    proof {
        reveal(rt_ok);
        reveal(path_ctx);
        assert(path_ctx(&gr, rts@, g, y, bs));
        crate::docroots::lemma_graph_ok(&gr, rts@, g);
        assert(gr.adj@.len() == 2 * rts@.len()) by {
            reveal(graph_at);
        }
    }
    let (roots, _, Ghost(c4)) = span_nodes(d, &sp, &gn.names, gn.ids.as_slice(), g, Ghost(y));
    proof {
        assert forall|q: int| 0 <= q < roots@.len() implies (#[trigger] roots@[q] as int) < gr.adj@.len() by {
            reveal(path_ctx);
        }
    }
    let (marks, Ghost(c5)) = reach_marks(gr.adj.as_slice(), roots.as_slice());
    let (r0, Ghost(c6)) = refs_declared(d, &sp, &gn.names);
    let (r1, Ghost(c7)) = nodes_declared_x(gr.miss.as_slice(), rts.as_slice(), marks.as_slice(), &gn.names);
    proof {
        lemma_all_declared(&gr, rts@, g, y, bs, ns, roots@, marks@, &gn.names);
        assert(ns.len() == sp@.len());
        assert((r0 && r1) == all_declared(y, ns, &gn.names));
        assert forall|m: Seq<u32>| #[trigger] declared_names(y)(m) == dn(&gn.names, m) by {
            crate::toproots::lemma_own_declared(t0, v, q as int, m);
        }
        assert((r0 && r1) == decl_ok(y, dd)) by {
            if r0 && r1 {
                assert forall|ns2: Seq<RefT>, b: bool, m: Seq<u32>| attlist_default_refs()(dd, ns2) && #[trigger] root_reach(y, ns2, b, m) implies declared_names(y)(m) by {
                    assert(ns2 == ns);
                    assert(dn(&gn.names, m));
                }
            } else {
                let (b, m) = choose|b: bool, m: Seq<u32>| #[trigger] root_reach(y, ns, b, m) && !dn(&gn.names, m);
                assert(attlist_default_refs()(dd, ns) && root_reach(y, ns, b, m) && !declared_names(y)(m));
            }
        }
        assert(exists|ns2: Seq<RefT>| #[trigger] attlist_default_refs()(dd, ns2) && ns2.len() > 0);
        assert forall|i: int| 0 <= i < gnm.len() implies #[trigger] rt_ok(rts@, g, y, i) by {
            reveal(path_ctx);
        }
        let l = d@.len() as int;
        let ln = lens(tv);
        let lg = clog(gn.names.v@.len() as nat);
        let cl = clog(ln);
        let nn = gnm.len() as int;
        let w = rw(rts@, rts@.len() as int);
        crate::sortnames::lemma_clog_mono(gn.names.v@.len() as nat, ln);
        crate::dfltall::lemma_rw_nonneg(rts@, rts@.len() as int);
        assert(l == it.end - it.start);
        assert(rts@.len() == nn);
        assert((lg + 1) * (ssum(sp@) + 4 * sp@.len()) <= (lg + 1) * (5 * l)) by (nonlinear_arith)
            requires
                ssum(sp@) <= l,
                sp@.len() <= l,
                lg >= 0,
        ;
        assert((lg + 1) * (5 * l) + (lg + 1) * (5 * l) == (lg + 1) * (10 * l)) by (nonlinear_arith);
        assert((lg + 1) * (10 * l) <= (cl + 1) * (10 * l)) by (nonlinear_arith)
            requires
                0 <= lg <= cl,
                l >= 0,
        ;
        assert((10 * lg + 1000) * w + 4 * w <= (20 * cl + 1807) * w) by (nonlinear_arith)
            requires
                0 <= lg <= cl,
                w >= 0,
        ;
        assert(roots@.len() <= l);
        assert(c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + 1 <= 3 * l + 2 + decl_bound(nn, ln, tv.len() as int, w, l)) by {
            reveal(decl_bound);
        }
    }
    (r0 && r1, true, Ghost(rts@), Ghost((c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + 1) as nat))
}

// --- Every default value ------------------------------------------------------------------------------

/// The `AttlistDecl` `d` has a reference in its default values.
pub open spec fn att_has_refs(d: Seq<u32>) -> bool {
    exists|ns: Seq<RefT>| #[trigger] attlist_default_refs()(d, ns) && ns.len() > 0
}

/// The number of the first `k` of `s` whose declaration has a reference in its default values.
pub open spec fn atts_with_refs(s: Seq<(Seq<u32>, Seq<u32>)>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        atts_with_refs(s, k - 1) + if att_has_refs(s[k - 1].1) {
            1nat
        } else {
            0nat
        }
    }
}

/// Every `AttlistDecl` of `s` passes WFC Entity Declared on its default values.
pub open spec fn atts_ok(s: Seq<(Seq<u32>, Seq<u32>)>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> decl_ok(#[trigger] s[k].0, s[k].1)
}

/// The first text of the tree is no longer than all of them.
proof fn lemma_lens_first(tv: Seq<Seq<u32>>)
    requires
        tv.len() > 0,
    ensures
        tv[0].len() <= lens(tv),
    decreases tv.len(),
{
    if tv.len() > 1 {
        lemma_lens_first(tv.drop_last());
    }
}

/// The table's replacement texts at item `qa` are the subset's own, for the entities declared before it.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_rts_snap(
    tr: &Tree,
    qa: int,
    ga: &GeTab,
    rj: Seq<Option<Vec<u32>>>,
    rg: &RawGraph,
    x1: Seq<u32>,
    bs: Seq<int>,
    gnm: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
)
    requires
        snap_ok(tr, qa, ga, gnm, tv),
        raw_graph_ok(tr, rg, x1, bs, gnm, tv),
        rj.len() == gnm.len(),
        forall|i: int| 0 <= i < gnm.len() ==> #[trigger] rt_ok(rj, ga, own_before(tv[0], tr.infos@[0].items@, qa), i),
    ensures
        rw(rj, rj.len() as int) <= rw(rg.rts@, rg.rts@.len() as int),
{
    hide(crate::gebinds::ge_bound);
    hide(ge_declares);
    let t0 = tv[0];
    let v = tr.infos@[0].items@;
    let y = own_before(t0, v, qa);
    let g = &rg.g;
    let rr = rg.rts@;
    assert(crate::rawtab::raw_ok(tr, g, x1, gnm, tv));
    assert(path_ctx(&rg.gr, rr, g, x1, bs));
    assert forall|i: int| 0 <= i < rj.len() implies (#[trigger] rj[i] is None) || (rr[i] is Some && rj[i]->Some_0@.len()
        == rr[i]->Some_0@.len()) by {
        if rj[i] is Some {
            let o = rj[i]->Some_0@;
            let n = gnm[i];
            assert(rt_ok(rj, ga, y, i));
            assert(crate::gebinds::ge_bound(y, n, crate::gerts::rt_def(o)));
            assert(ge_declares(y, n)) by {
                reveal(crate::gebinds::ge_bound);
            }
            assert(ga.gk@[i] != NONE);
            let q = ga.gq@[i] as int;
            assert(first_named(t0, v, q, n));
            assert(tr.gids@[0]@[q] == Some(i as usize));
            assert(crate::getab::gids_ok(tr.gids@, tr.infos@, gnm, tv));
            assert(ge_name_of(t0, v[q]) == Some(gnm[i]));
            assert(p_name_grammar()(n));
            assert(g.gk@[i] != NONE);
            crate::rawbind::lemma_first_unique(t0, v, q, g.gq@[i] as int, n);
            assert(rt_ok(rr, g, x1, i));
            assert(crate::gebinds::ge_bound(x1, n, crate::gerts::rt_def(o)));
        }
    }
    crate::dfltall::lemma_rw_le(rj, rr, rj.len() as int);
}

/// One more `AttlistDecl` keeps the earlier ones' answers and counts.
proof fn lemma_atts_push(s: Seq<(Seq<u32>, Seq<u32>)>, x: (Seq<u32>, Seq<u32>))
    ensures
        atts_ok(s.push(x)) == (atts_ok(s) && decl_ok(x.0, x.1)),
        atts_with_refs(s.push(x), s.len() as int + 1) == atts_with_refs(s, s.len() as int) + if att_has_refs(x.1) {
            1nat
        } else {
            0nat
        },
{
    let s2 = s.push(x);
    assert forall|k: int| 0 <= k < s.len() implies #[trigger] s2[k] == s[k] by {}
    lemma_refs_prefix(s, s2, s.len() as int);
    if atts_ok(s2) {
        assert(decl_ok(s2[s.len() as int].0, s2[s.len() as int].1));
        assert forall|k: int| 0 <= k < s.len() implies decl_ok(#[trigger] s[k].0, s[k].1) by {
            assert(s2[k] == s[k]);
        }
    }
    if atts_ok(s) && decl_ok(x.0, x.1) {
        assert forall|k: int| 0 <= k < s2.len() implies decl_ok(#[trigger] s2[k].0, s2[k].1) by {
            if k < s.len() {
                assert(s2[k] == s[k]);
            }
        }
    }
}

/// The count over a prefix two lists share is the same.
proof fn lemma_refs_prefix(s: Seq<(Seq<u32>, Seq<u32>)>, s2: Seq<(Seq<u32>, Seq<u32>)>, k: int)
    requires
        k <= s.len(),
        k <= s2.len(),
        forall|j: int| 0 <= j < k ==> #[trigger] s2[j] == s[j],
    ensures
        atts_with_refs(s2, k) == atts_with_refs(s, k),
    decreases k,
{
    if k > 0 {
        lemma_refs_prefix(s, s2, k - 1);
        assert(s2[k - 1] == s[k - 1]);
    }
}

// --- The loop of `dflt_declared` ----------------------------------------------------------------------

/// The table `(gk, gq)` of the loop of `dflt_declared` at item `q`: it describes the subset's own
/// text before `q` (`ge_ok_s`), its entries are the first declarations of their names before `q`,
/// and the names it leaves out are declared by no item before `q`.
pub open spec fn tab_at(tr: &Tree, gk: Seq<usize>, gq: Seq<usize>, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>, q: int) -> bool {
    let t0 = tv[0];
    let v = tr.infos@[0].items@;
    let pre = own_before(t0, v, q);
    &&& 0 <= q <= v.len()
    &&& gk.len() == gnm.len()
    &&& gq.len() == gnm.len()
    &&& ge_ok_s(tr.gids@, tr.infos@, gk, gq, gnm, pre, tv)
    &&& atoms(pre)
    &&& forall|i: int|
        0 <= i < gnm.len() && #[trigger] gk[i] != NONE ==> gk[i] == 0 && (gq[i] as int) < q && first_named(
            t0,
            v,
            gq[i] as int,
            gnm[i],
        )
    &&& forall|i: int, r: int|
        0 <= i < gnm.len() && 0 <= r < q && p_name_grammar()(gnm[i]) && #[trigger] gk[i] == NONE ==> !#[trigger] named_at(
            t0,
            v,
            r,
            gnm[i],
        )
}

/// The table after item `q`: a declaration item that numbers a name the table leaves out fills
/// that name's entry; every other item leaves the table as it is.
pub open spec fn tab_next(tr: &Tree, gk: Seq<usize>, gq: Seq<usize>, q: int) -> (Seq<usize>, Seq<usize>) {
    let o = tr.gids@[0]@[q];
    if tr.infos@[0].items@[q].kind == Part::Decl && o is Some && gk[o->Some_0 as int] == NONE {
        (gk.update(o->Some_0 as int, 0), gq.update(o->Some_0 as int, q as usize))
    } else {
        (gk, gq)
    }
}

/// The bound on the cost of the loop of `dflt_declared` before item `q`: a step per item, three
/// per character of the items before it (each `AttlistDecl`'s scan), three per `AttlistDecl`, and
/// `ub` per one with references.
pub open spec fn cost_cap(t0: Seq<u32>, v: Seq<Item>, q: int, ln: nat, ub: int) -> int {
    q + 3 * crate::dtree::pos(v, q, t0.len() as int) + 3 * att_upto(t0, v, q).len() + atts_with_refs(
        att_upto(t0, v, q),
        att_upto(t0, v, q).len() as int,
    ) * ub
}

/// Item `q` spans `[pos(q), pos(q + 1))` of the subset's own text.
proof fn lemma_pos_step(tr: &Tree, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>, q: int)
    requires
        tree_in(tr, gnm, tv),
        0 <= q < tr.infos@[0].items@.len(),
    ensures
        crate::dtree::pos(tr.infos@[0].items@, q, tv[0].len() as int) == tr.infos@[0].items@[q].start,
        crate::dtree::pos(tr.infos@[0].items@, q + 1, tv[0].len() as int) == tr.infos@[0].items@[q].end,
        tr.infos@[0].items@[q].start < tr.infos@[0].items@[q].end <= tv[0].len(),
{
    let t0 = tv[0];
    let v = tr.infos@[0].items@;
    assert(root_ok(tr, gnm, tv));
    assert(items_tile(t0, v, 0, t0.len() as int, subset_kind())) by {
        reveal(crate::dtree::info_ok);
    }
    assert(crate::skeleton::item_ok(t0, v[q]));
    if q + 1 < v.len() {
        assert(v[q].end == v[q + 1].start);
    }
}

/// The tree has a root, whose text is the first.
proof fn lemma_tree_facts(tr: &Tree, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>)
    requires
        tree_in(tr, gnm, tv),
    ensures
        tr.infos@.len() > 0,
        tr.texts@.len() > 0,
        tr.gids@.len() > 0,
        tr.texts@[0]@ == tv[0],
{
    assert(root_ok(tr, gnm, tv));
}

/// What the loop of `dflt_declared` reads of item `q`: its text, and for a declaration, whether
/// it is an `AttlistDecl` and the name number it carries.
proof fn lemma_item_facts(tr: &Tree, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>, q: int)
    requires
        tree_in(tr, gnm, tv),
        0 <= q < tr.infos@[0].items@.len(),
    ensures
        tr.texts@[0]@ == tv[0],
        tr.infos@[0].items@[q].start < tr.infos@[0].items@[q].end <= tv[0].len(),
        sub(tv[0], tr.infos@[0].items@[q]) == tv[0].subrange(
            tr.infos@[0].items@[q].start as int,
            tr.infos@[0].items@[q].end as int,
        ),
        tr.gids@.len() > 0,
        tr.gids@[0]@.len() == tr.infos@[0].items@.len(),
        tr.gids@[0]@[q] is Some ==> (tr.gids@[0]@[q]->Some_0 as int) < gnm.len(),
        tr.infos@[0].items@[q].kind == Part::Decl ==> tr.infos@[0].items@[q].start + 2 < tr.infos@[0].items@[q].end && p_attlist_decl()(
            sub(tv[0], tr.infos@[0].items@[q]),
        ) == (tv[0][tr.infos@[0].items@[q].start + 1] == 0x21 && tv[0][tr.infos@[0].items@[q].start + 2] == 0x41),
{
    let t0 = tv[0];
    let v = tr.infos@[0].items@;
    let w = sub(t0, v[q]);
    assert(root_ok(tr, gnm, tv));
    assert(tr.texts@[0]@ == t0);
    assert(items_tile(t0, v, 0, t0.len() as int, subset_kind())) by {
        reveal(crate::dtree::info_ok);
    }
    assert(crate::skeleton::item_ok(t0, v[q]));
    assert(crate::getab::gids_ok(tr.gids@, tr.infos@, gnm, tv));
    assert(tr.gids@[0]@.len() == v.len());
    if v[q].kind == Part::Decl {
        crate::atroots::lemma_is_attlist(w);
        assert(w[1] == t0[v[q].start + 1] && w[2] == t0[v[q].start + 2]);
    }
}

/// The loop of `dflt_declared` starts with the empty table, before item 0.
proof fn lemma_tab_init(tr: &Tree, gk: Seq<usize>, gq: Seq<usize>, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>, ub: int)
    requires
        tree_in(tr, gnm, tv),
        gk.len() == gnm.len(),
        gq.len() == gnm.len(),
        forall|i: int| 0 <= i < gk.len() ==> #[trigger] gk[i] == NONE,
    ensures
        tab_at(tr, gk, gq, gnm, tv, 0),
        tv[0].len() <= lens(tv),
        atts_ok(att_upto(tv[0], tr.infos@[0].items@, 0)),
        cost_cap(tv[0], tr.infos@[0].items@, 0, lens(tv), ub) == 0,
{
    let t0 = tv[0];
    let v = tr.infos@[0].items@;
    assert(root_ok(tr, gnm, tv));
    crate::getab::lemma_empty_declares();
    lemma_atoms_empty();
    assert(own_before(t0, v, 0) == Seq::<u32>::empty());
    lemma_lens_first(tv);
    assert(att_upto(t0, v, 0) =~= Seq::<(Seq<u32>, Seq<u32>)>::empty());
    assert(atts_with_refs(att_upto(t0, v, 0), 0) == 0);
    assert(0 * ub == 0) by (nonlinear_arith);
    assert(items_tile(t0, v, 0, t0.len() as int, subset_kind())) by {
        reveal(crate::dtree::info_ok);
    }
    assert(crate::dtree::pos(v, 0, t0.len() as int) == 0);
}

/// The table before item `q` of the loop is what `att_declared` reads there (`snap_ok`).
proof fn lemma_tab_snap(tr: &Tree, g: &GeTab, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>, q: int)
    requires
        tree_in(tr, gnm, tv),
        0 <= q < tr.infos@[0].items@.len(),
        g.gnm@ == gnm,
        tab_at(tr, g.gk@, g.gq@, gnm, tv, q),
    ensures
        snap_ok(tr, q, g, gnm, tv),
{
    assert(root_ok(tr, gnm, tv));
    lemma_snap(tr, g, gnm, tv, own_before(tv[0], tr.infos@[0].items@, q), q);
}

/// A declaration item `q` keeps the table right, filled as `tab_next` says.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_tab_decl(tr: &Tree, gk: Seq<usize>, gq: Seq<usize>, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>, q: int, m: int)
    requires
        tree_in(tr, gnm, tv),
        0 <= q < tr.infos@[0].items@.len(),
        m == tr.infos@[0].items@.len(),
        m <= usize::MAX,
        tr.infos@[0].items@[q].kind == Part::Decl,
        tab_at(tr, gk, gq, gnm, tv, q),
    ensures
        tab_at(tr, tab_next(tr, gk, gq, q).0, tab_next(tr, gk, gq, q).1, gnm, tv, q + 1),
{
    let t0 = tv[0];
    let v = tr.infos@[0].items@;
    let pre = own_before(t0, v, q);
    let w = item_text(tr.infos@, tv, 0, q);
    let (gk1, gq1) = tab_next(tr, gk, gq, q);
    assert(root_ok(tr, gnm, tv));
    assert(items_tile(t0, v, 0, t0.len() as int, subset_kind())) by {
        reveal(crate::dtree::info_ok);
    }
    assert(crate::skeleton::item_ok(t0, v[q]));
    assert(w == sub(t0, v[q]));
    assert(crate::getab::gids_ok(tr.gids@, tr.infos@, gnm, tv));
    assert(tr.gids@[0]@.len() == v.len());
    assert(own_before(t0, v, q + 1) == pre + w) by {
        reveal_with_fuel(own_before, 2);
    }
    lemma_atoms_one(w);
    match tr.gids@[0]@[q] {
        Some(i) => {
            if gk[i as int] == NONE {
                assert(q <= NONE);
                lemma_ge_new(tr.gids@, tr.infos@, gk, gq, gnm, pre, tv, 0, q, i);
                assert(gk1 == gk.update(i as int, 0));
                assert(gq1 == gq.update(i as int, q as usize));
                assert(ge_name_of(t0, v[q]) == Some(gnm[i as int]));
                assert(p_name_grammar()(gnm[i as int]));
                lemma_named_gid(tr, gnm, tv, q, i as int);
                assert forall|r: int| 0 <= r < q implies !#[trigger] named_at(t0, v, r, gnm[i as int]) by {}
                assert(first_named(t0, v, q, gnm[i as int]));
            } else {
                lemma_ge_known_decl(tr.gids@, tr.infos@, gk, gq, gnm, pre, tv, 0, q);
            }
        },
        None => {
            lemma_ge_known_decl(tr.gids@, tr.infos@, gk, gq, gnm, pre, tv, 0, q);
        },
    }
    lemma_atoms_cat2(pre, w);
    assert forall|i: int, r: int|
        0 <= i < gnm.len() && 0 <= r < q + 1 && p_name_grammar()(gnm[i]) && #[trigger] gk1[i] == NONE implies !#[trigger] named_at(
        t0,
        v,
        r,
        gnm[i],
    ) by {
        assert(gk[i] == NONE);
        if r == q {
            lemma_named_gid(tr, gnm, tv, q, i);
        }
    }
}

/// White space or a parameter-entity reference at item `q` keeps the table right, as it is.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_tab_other(tr: &Tree, gk: Seq<usize>, gq: Seq<usize>, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>, q: int)
    requires
        tree_in(tr, gnm, tv),
        0 <= q < tr.infos@[0].items@.len(),
        tr.infos@[0].items@[q].kind != Part::Decl,
        tab_at(tr, gk, gq, gnm, tv, q),
    ensures
        tab_next(tr, gk, gq, q) == (gk, gq),
        tab_at(tr, gk, gq, gnm, tv, q + 1),
{
    let t0 = tv[0];
    let v = tr.infos@[0].items@;
    let pre = own_before(t0, v, q);
    let w = item_text(tr.infos@, tv, 0, q);
    assert(root_ok(tr, gnm, tv));
    assert(items_tile(t0, v, 0, t0.len() as int, subset_kind())) by {
        reveal(crate::dtree::info_ok);
    }
    assert(crate::skeleton::item_ok(t0, v[q]) && subset_kind()(v[q].kind));
    assert(w == sub(t0, v[q]));
    assert(crate::getab::gids_ok(tr.gids@, tr.infos@, gnm, tv));
    assert(tr.gids@[0]@.len() == v.len());
    if v[q].kind == Part::S {
        assert(own_before(t0, v, q + 1) == pre + w) by {
            reveal_with_fuel(own_before, 2);
        }
        pruvo_xml_spec::interp::grammar::lemma_plus_class(pruvo_xml_spec::common::space(), w);
        lemma_spaces(w);
        lemma_ge_known(tr.gids@, tr.infos@, gk, gq, gnm, pre, w, tv);
        lemma_atoms_cat2(pre, w);
    } else {
        assert(own_before(t0, v, q + 1) == pre) by {
            reveal_with_fuel(own_before, 2);
        }
    }
    assert forall|i: int, r: int|
        0 <= i < gnm.len() && 0 <= r < q + 1 && p_name_grammar()(gnm[i]) && #[trigger] gk[i] == NONE implies !#[trigger] named_at(
        t0,
        v,
        r,
        gnm[i],
    ) by {
        if r == q {
            lemma_named_gid(tr, gnm, tv, q, i);
            if tr.gids@[0]@[q] == Some(i as usize) {
                assert(ge_name_of(t0, v[q]) is Some);
            }
        }
    }
}

/// An item that is not an `AttlistDecl` adds no default value, and one step of cost.
proof fn lemma_not_att(t0: Seq<u32>, v: Seq<Item>, q: int, ln: nat, ub: int)
    requires
        0 <= q < v.len(),
        !(v[q].kind == Part::Decl && p_attlist_decl()(sub(t0, v[q]))),
        crate::dtree::pos(v, q, t0.len() as int) <= crate::dtree::pos(v, q + 1, t0.len() as int),
    ensures
        att_upto(t0, v, q + 1) == att_upto(t0, v, q),
        cost_cap(t0, v, q, ln, ub) + 1 <= cost_cap(t0, v, q + 1, ln, ub),
{
    assert(att_upto(t0, v, q + 1) =~= att_upto(t0, v, q));
}

/// An `AttlistDecl` at item `q`, checked by `att_declared` with answer `r` at cost `c`, adds its
/// answer and stays within the bound.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_att_step(
    tr: &Tree,
    g: &GeTab,
    rg: &RawGraph,
    x1: Seq<u32>,
    bs: Seq<int>,
    gnm: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
    q: int,
    r: bool,
    has: bool,
    rj: Seq<Option<Vec<u32>>>,
    c: nat,
)
    requires
        tree_in(tr, gnm, tv),
        raw_graph_ok(tr, rg, x1, bs, gnm, tv),
        snap_ok(tr, q, g, gnm, tv),
        0 <= q < tr.infos@[0].items@.len(),
        tr.infos@[0].items@[q].kind == Part::Decl,
        p_attlist_decl()(sub(tv[0], tr.infos@[0].items@[q])),
        r == decl_ok(own_before(tv[0], tr.infos@[0].items@, q), sub(tv[0], tr.infos@[0].items@[q])),
        has == exists|ns: Seq<RefT>| #[trigger] attlist_default_refs()(sub(tv[0], tr.infos@[0].items@[q]), ns) && ns.len() > 0,
        has ==> rj.len() == gnm.len(),
        has ==> forall|i: int| 0 <= i < gnm.len() ==> #[trigger] rt_ok(rj, g, own_before(tv[0], tr.infos@[0].items@, q), i),
        c <= 3 * (tr.infos@[0].items@[q].end - tr.infos@[0].items@[q].start) + 2 + if has {
            decl_bound(
                gnm.len() as int,
                lens(tv),
                tv.len() as int,
                rw(rj, rj.len() as int),
                tr.infos@[0].items@[q].end - tr.infos@[0].items@[q].start,
            )
        } else {
            0
        },
    ensures
        atts_ok(att_upto(tv[0], tr.infos@[0].items@, q + 1)) == (atts_ok(att_upto(tv[0], tr.infos@[0].items@, q)) && r),
        cost_cap(
            tv[0],
            tr.infos@[0].items@,
            q,
            lens(tv),
            decl_bound(gnm.len() as int, lens(tv), tv.len() as int, rw(rg.rts@, rg.rts@.len() as int), lens(tv) as int),
        ) + c + 2 <= cost_cap(
            tv[0],
            tr.infos@[0].items@,
            q + 1,
            lens(tv),
            decl_bound(gnm.len() as int, lens(tv), tv.len() as int, rw(rg.rts@, rg.rts@.len() as int), lens(tv) as int),
        ),
{
    hide(decl_ok);
    hide(decl_bound);
    hide(raw_graph_ok);
    hide(snap_ok);
    let t0 = tv[0];
    let v = tr.infos@[0].items@;
    let n = gnm.len() as int;
    let ln = lens(tv);
    let rr = rw(rg.rts@, rg.rts@.len() as int);
    let ub = decl_bound(n, ln, tv.len() as int, rr, ln as int);
    let w = sub(t0, v[q]);
    let u0 = att_upto(t0, v, q);
    let x = (own_before(t0, v, q), w);
    assert(root_ok(tr, gnm, tv));
    assert(items_tile(t0, v, 0, t0.len() as int, subset_kind())) by {
        reveal(crate::dtree::info_ok);
    }
    assert(crate::skeleton::item_ok(t0, v[q]));
    lemma_lens_first(tv);
    assert(att_upto(t0, v, q + 1) == u0.push(x));
    lemma_atts_push(u0, x);
    let l = v[q].end - v[q].start;
    assert(0 <= l <= ln);
    assert(has == att_has_refs(w));
    if has {
        lemma_rts_snap(tr, q, g, rj, rg, x1, bs, gnm, tv);
        crate::dfltall::lemma_rw_nonneg(rj, rj.len() as int);
        lemma_decl_bound_mono(n, ln, tv.len() as int, rw(rj, rj.len() as int), rr, l, ln as int);
    }
    let j = u0.len() as int;
    let kk = atts_with_refs(u0, j);
    lemma_pos_step(tr, gnm, tv, q);
    assert((kk + 1) * ub == kk * ub + ub) by (nonlinear_arith);
}

/// The cost of `dflt_declared` over Bind's tree `tr` with `n` general entities and texts `tv`,
/// when `rr` is the size of the raw graph's replacement texts: three steps per entity, a step per
/// item, three per character of the subset and per `AttlistDecl`, and `decl_bound` per
/// `AttlistDecl` with references.
pub open spec fn dflt_declared_bound(tr: &Tree, n: nat, tv: Seq<Seq<u32>>, rr: int) -> int {
    let af = crate::toproots::att_from(tv[0], tr.infos@[0].items@, 0);
    3 * n + tr.infos@[0].items@.len() + 2 + 3 * lens(tv) + 3 * af.len() + atts_with_refs(af, af.len() as int) * decl_bound(
        n as int,
        lens(tv),
        tv.len() as int,
        rr,
        lens(tv) as int,
    )
}

/// **WFC Entity Declared on the default values of the internal subset itself**: whether every
/// `AttlistDecl` item passes it against the subset's own text before it (`atts_ok`), with the graph
/// of the whole subset `rg` (`declchecks::raw_graph`) bounding each one's. The table of the subset
/// as written is built item by item, as `rawtab::raw_table` builds it, and each `AttlistDecl` item
/// is checked against it when the loop reaches it: nothing is copied or kept.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
// `has` is read only by the proof, which normal builds erase.
#[allow(unused_variables, clippy::single_match, clippy::collapsible_match)]
pub fn dflt_declared(
    tr: &Tree,
    n: usize,
    Ghost(rg): Ghost<&RawGraph>,
    Ghost(x1): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(gnm): Ghost<Seq<Seq<u32>>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (bool, Ghost<nat>))
    requires
        tree_in(tr, gnm, tv),
        n == gnm.len(),
        raw_graph_ok(tr, rg, x1, bs, gnm, tv),
    ensures
        res.0 == atts_ok(crate::toproots::att_from(tv[0], tr.infos@[0].items@, 0)),
        res.1@ <= dflt_declared_bound(tr, n as nat, tv, rw(rg.rts@, rg.rts@.len() as int)),
{
    hide(decl_ok);
    hide(decl_bound);
    hide(raw_graph_ok);
    hide(att_has_refs);
    hide(snap_ok);
    hide(tab_at);
    hide(tab_next);
    hide(cost_cap);
    hide(atts_ok);
    hide(att_upto);
    hide(own_before);
    hide(tree_in);
    let ghost ln = lens(tv);
    let ghost rr = rw(rg.rts@, rg.rts@.len() as int);
    let ghost ub = decl_bound(n as int, ln, tv.len() as int, rr, ln as int);
    let mut gk: Vec<usize> = Vec::new();
    let mut gq: Vec<usize> = Vec::new();
    let mut z: usize = 0;
    while z < n
        invariant
            z <= n,
            gk@.len() == z,
            gq@.len() == z,
            forall|i: int| 0 <= i < z ==> #[trigger] gk@[i] == NONE,
        decreases n - z,
    {
        gk.push(NONE);
        gq.push(0);
        z += 1;
    }
    let mut g = GeTab { gk, gq, gnm: Ghost(gnm) };
    let ghost t0 = tv[0];
    let ghost v = tr.infos@[0].items@;
    proof {
        lemma_tab_init(tr, g.gk@, g.gq@, gnm, tv, ub);
        lemma_tree_facts(tr, gnm, tv);
    }
    let items = &tr.infos[0].items;
    let text = &tr.texts[0];
    let m = items.len();
    let mut ok = true;
    let ghost mut cost: int = 0;
    let mut q: usize = 0;
    while q < m
        invariant
            tree_in(tr, gnm, tv),
            raw_graph_ok(tr, rg, x1, bs, gnm, tv),
            text@ == t0,
            n == gnm.len(),
            t0 == tv[0],
            v == tr.infos@[0].items@,
            items@ == v,
            m == v.len(),
            q <= m,
            g.gnm@ == gnm,
            g.gk@.len() == n,
            g.gq@.len() == n,
            tab_at(tr, g.gk@, g.gq@, gnm, tv, q as int),
            ln == lens(tv),
            t0.len() <= ln,
            rr == rw(rg.rts@, rg.rts@.len() as int),
            ub == decl_bound(n as int, ln, tv.len() as int, rr, ln as int),
            ok == atts_ok(att_upto(t0, v, q as int)),
            0 <= cost <= cost_cap(t0, v, q as int, ln, ub),
        decreases m - q,
    {
        let it = items[q];
        let ghost gk0 = g.gk@;
        let ghost gq0 = g.gq@;
        proof {
            lemma_item_facts(tr, gnm, tv, q as int);
            lemma_pos_step(tr, gnm, tv, q as int);
        }
        match it.kind {
            Part::Decl => {
                if text[it.start + 1] == 0x21 && text[it.start + 2] == 0x41 {
                    proof {
                        lemma_tab_snap(tr, &g, gnm, tv, q as int);
                    }
                    let (r, has, Ghost(rj), Ghost(c)) = att_declared(tr, q, &g, Ghost(gnm), Ghost(tv));
                    proof {
                        lemma_att_step(tr, &g, rg, x1, bs, gnm, tv, q as int, r, has, rj, c);
                        cost = cost + c + 1;
                    }
                    ok = ok && r;
                } else {
                    proof {
                        lemma_not_att(t0, v, q as int, ln, ub);
                    }
                }
                match tr.gids[0][q] {
                    Some(i) => {
                        if g.gk[i] == NONE {
                            g.gk.set(i, 0);
                            g.gq.set(i, q);
                        }
                    },
                    None => {},
                }
                proof {
                    lemma_tab_decl(tr, gk0, gq0, gnm, tv, q as int, m as int);
                    reveal(tab_next);
                    assert(g.gk@ == tab_next(tr, gk0, gq0, q as int).0);
                    assert(g.gq@ == tab_next(tr, gk0, gq0, q as int).1);
                }
            },
            _ => {
                proof {
                    lemma_not_att(t0, v, q as int, ln, ub);
                    lemma_tab_other(tr, gk0, gq0, gnm, tv, q as int);
                }
            },
        }
        proof {
            cost = cost + 1;
        }
        q += 1;
    }
    proof {
        crate::toproots::lemma_upto_from(t0, v, v.len() as int);
        assert(crate::toproots::att_from(t0, v, v.len() as int) =~= Seq::<(Seq<u32>, Seq<u32>)>::empty());
        assert(att_upto(t0, v, v.len() as int) + Seq::<(Seq<u32>, Seq<u32>)>::empty() =~= att_upto(t0, v, v.len() as int));
        reveal(cost_cap);
    }
    (ok, Ghost((3 * n + 1 + cost) as nat))
}

/// The entries of `att_upto` are `AttlistDecl`s.
proof fn lemma_upto_att(t: Seq<u32>, v: Seq<Item>, q: int, j: int)
    requires
        0 <= j < att_upto(t, v, q).len(),
    ensures
        p_attlist_decl()(att_upto(t, v, q)[j].1),
    decreases q,
{
    if q > 0 {
        let u = att_upto(t, v, q - 1);
        if j < u.len() {
            lemma_upto_att(t, v, q - 1, j);
        }
    }
}

/// `decl_bound` grows with the replacement texts and the declaration's length.
proof fn lemma_decl_bound_mono(n: int, ln: nat, tl: int, w: int, w2: int, l: int, l2: int)
    requires
        0 <= w <= w2,
        0 <= l <= l2,
    ensures
        decl_bound(n, ln, tl, w, l) <= decl_bound(n, ln, tl, w2, l2),
{
    let cl = clog(ln);
    assert((20 * cl + 1807) * w <= (20 * cl + 1807) * w2) by (nonlinear_arith)
        requires
            cl >= 0,
            0 <= w <= w2,
    ;
    assert((cl + 1) * (10 * l) <= (cl + 1) * (10 * l2)) by (nonlinear_arith)
        requires
            cl >= 0,
            0 <= l <= l2,
    ;
}

} // verus!
