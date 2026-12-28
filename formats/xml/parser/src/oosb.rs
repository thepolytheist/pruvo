//! Part (B) of `OUT-OF-SCOPE-UNREAD-ENTITY` at the document's one split (decision 0018, step 6c),
//! `interp::unread::unread_b`: the groups of the bad default values (`oosbtab::oosb_table`), then
//! the start tags of the document element and of every replacement text it reaches in content,
//! each against them (`oosbwalk`).

use crate::atts::Att;
use crate::dtdb::DtdRest;
#[cfg(verus_only)]
use crate::dtdb::rest_ok;
use crate::firstdef::BGroup;
use crate::oosbwalk::{bad_checks, bad_walk};
#[cfg(verus_only)]
use crate::oosbwalk::{bc_cost, bw_rate, cb_rate, gctx, tag_ok_b};
#[cfg(verus_only)]
use crate::rgraph::{node, path_ctx, rw};
use crate::skeleton::Skeleton;
#[cfg(verus_only)]
use crate::skeleton::{skel_subset, skeleton_ok, sub_x};
#[cfg(verus_only)]
use crate::sortnames::clog;
use crate::xresult::XGraph;
#[cfg(verus_only)]
use crate::xresult::xgraph_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::wfc_pes_in_internal_subset;
use pruvo_xml_spec::expansion::Budget;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::budget_lim;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::element_refs;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::itemreach::content_reach;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::t4a::p_doc_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unread::unread_b;
#[cfg(verus_only)]
use pruvo_xml_spec::params::dtd_roots;
use vstd::prelude::*;

verus! {

/// A replacement text weighs no more than all of them.
pub proof fn lemma_rw_elem(rts: Seq<Option<Vec<u32>>>, j: int, n: int)
    requires
        0 <= j < n <= rts.len(),
        rts[j] is Some,
    ensures
        rts[j]->Some_0@.len() + 1 <= rw(rts, n),
    decreases n,
{
    crate::rtchecks::lemma_rw_step(rts, n - 1);
    if j < n - 1 {
        lemma_rw_elem(rts, j, n - 1);
    } else {
        crate::dfltall::lemma_rw_nonneg(rts, n - 1);
    }
}

/// The element types of the groups, in order.
pub fn group_types(gs: &[BGroup]) -> (r: (Vec<Att>, Ghost<nat>))
    ensures
        r.0@.len() == gs@.len(),
        forall|i: int| 0 <= i < gs@.len() ==> #[trigger] r.0@[i] == gs@[i].e,
        r.1@ <= 2 * gs@.len() + 1,
{
    let mut ge: Vec<Att> = Vec::new();
    let mut i: usize = 0;
    while i < gs.len()
        invariant
            i <= gs@.len(),
            ge@.len() == i,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] ge@[i2] == gs@[i2].e,
        decreases gs@.len() - i,
    {
        ge.push(gs[i].e);
        i += 1;
    }
    (ge, Ghost((2 * gs.len() + 1) as nat))
}

/// The bound on the texts' lengths that the walks' rate reads: the document's and the DTD as read's
/// pieces'.
pub open spec fn len_cap(t: Seq<u32>, d: &DtdRest) -> nat {
    (t.len() + crate::dtree::lens(d.tv@) + 7) as nat
}

/// The bound on the groups and on the names in each.
pub open spec fn grp_cap(t: Seq<u32>, s: Skeleton, o: Seq<u32>, d: &DtdRest) -> nat {
    (dtd_roots(d.sa, sub_x(t, skel_subset(s))).len() + 4 * o.len()) as nat
}

/// What `unread_b_x` reads off its context for the groups and the checks.
#[verifier::spinoff_prover]
pub proof fn lemma_b_ctx(t: Seq<u32>, s: Skeleton, b: Budget, o: Seq<u32>, d: &DtdRest, xg: &XGraph, bs: Seq<int>)
    requires
        skeleton_ok(t, s),
        wfc_pes_in_internal_subset()(sub_x(t, skel_subset(s))),
        rest_ok(t, s, b, o, d),
        xgraph_ok(d, o, xg, bs),
    ensures
        pruvo_xml_spec::params::dtd_read_b(d.sa, budget_lim(b), sub_x(t, skel_subset(s))) matches pruvo_xml_spec::params::ReadB::Ok(o2, _, _) && o2 == o,
        crate::dfltchecks::tree_at(&d.tr, d.tv@),
        crate::getab::ge_ok(&d.tr, &d.ge, o, d.tv@),
        crate::getab::ge_ok_s(d.tr.gids@, d.tr.infos@, d.ge.gk@, d.ge.gq@, d.ge.gnm@, o, d.tv@),
        crate::gepos::gpos_ok(d.ge.gk@, d.ge.gnm@, d.gs@, d.gend@, o),
        d.ge.gnm@.len() < usize::MAX / 2,
        xg.rts@.len() == d.ge.gnm@.len(),
        forall|i: int| 0 <= i < xg.rts@.len() ==> #[trigger] crate::gerts::rt_ok(xg.rts@, &d.ge, o, i),
        forall|jj: int| 0 <= jj < xg.rts@.len() && #[trigger] xg.rts@[jj] is Some ==> xg.rts@[jj]->Some_0@.len() + 7 <= len_cap(t, d),
        crate::dtree::lens(d.tv@) >= 0,
        pruvo_xml_spec::interp::unique::atoms_ok(o, bs),
        crate::pframe::rtx_ok(xg.gr.rw@, xg.rts@),
{
    hide(pruvo_xml_spec::params::dtd_read_b);
    hide(crate::gepos::gpos_ok);
    reveal(crate::getab::names_within);
    reveal(path_ctx);
    assert forall|jj: int| 0 <= jj < xg.rts@.len() && #[trigger] xg.rts@[jj] is Some implies xg.rts@[jj]->Some_0@.len() + 7 <= len_cap(t, d) by {
        lemma_rw_elem(xg.rts@, jj, xg.rts@.len() as int);
    }
}

/// The replacement texts marked in content are [43] `content`, when those the document element
/// reaches in content are.
#[verifier::spinoff_prover]
pub proof fn lemma_b_marks(
    gr: &crate::rgraph::RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &crate::getab::GeTab,
    o: Seq<u32>,
    bs: Seq<int>,
    ns: Seq<pruvo_xml_spec::interp::refscan::RefT>,
    roots: Seq<usize>,
    marks: Seq<bool>,
)
    requires
        path_ctx(gr, rts, g, o, bs),
        crate::rgraph::edges_ok(roots, ns, g),
        marks.len() == 2 * rts.len(),
        forall|v: int| 0 <= v < 2 * rts.len() ==> (#[trigger] marks[v] <==> pruvo_xml_spec::interp::refgraph::reach_from(gr.adj@, roots, v)),
        forall|n: Seq<u32>| #[trigger] content_reach(o, ns, n) ==> crate::nstree::rt_content(o)(n),
    ensures
        forall|jj: int| 0 <= jj < rts.len() && #[trigger] marks[node(jj, false)] && rts[jj] is Some ==> pruvo_xml_spec::element::p_content()(rts[jj]->Some_0@),
{
    crate::nstree::lemma_marks_reach(gr, rts, g, o, bs, ns, roots, marks, crate::nstree::rt_content(o));
    assert forall|jj: int| 0 <= jj < rts.len() && #[trigger] marks[node(jj, false)] && rts[jj] is Some implies pruvo_xml_spec::element::p_content()(
        rts[jj]->Some_0@,
    ) by {
        assert(crate::nstree::rt_content(o)(g.gnm@[jj]));
        reveal(path_ctx);
        crate::rgraph::lemma_rt_of(rts, g, o, bs, jj, rts[jj]->Some_0@);
    }
}

/// Without a replacement text, the properties of the walks hold.
pub proof fn lemma_vac(o: Seq<u32>, p: spec_fn(Seq<u32>) -> bool)
    ensures
        forall|n: Seq<u32>| !(exists|r: Seq<u32>| #[trigger] pruvo_xml_spec::expansion::rt_of(o, n, r)) ==> #[trigger] crate::nstree::has_nt(o, n),
        forall|n: Seq<u32>| !(exists|r: Seq<u32>| #[trigger] pruvo_xml_spec::expansion::rt_of(o, n, r)) ==> #[trigger] crate::nstree::own_at(true, p, o, n),
{
}

/// The two walks' results are part (B).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_b_final(
    t: Seq<u32>,
    xs: Seq<u32>,
    i: int,
    j: int,
    evs: Seq<crate::element::Event>,
    gr: &crate::rgraph::RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &crate::getab::GeTab,
    o: Seq<u32>,
    bs: Seq<int>,
    ns: Seq<pruvo_xml_spec::interp::refscan::RefT>,
    roots: Seq<usize>,
    marks: Seq<bool>,
    sa: bool,
    okc: bool,
    oke: bool,
)
    requires
        path_ctx(gr, rts, g, o, bs),
        crate::rgraph::edges_ok(roots, ns, g),
        marks.len() == 2 * rts.len(),
        forall|v: int| 0 <= v < 2 * rts.len() ==> (#[trigger] marks[v] <==> pruvo_xml_spec::interp::refgraph::reach_from(gr.adj@, roots, v)),
        p_doc_ok(t),
        pruvo_xml_spec::expansion::doc_split_raw(t, xs, i, j),
        pruvo_xml_spec::element::p_element()(t.subrange(i, j)),
        0 <= i <= j <= t.len(),
        crate::element::tiles(t, evs, i, j),
        element_refs()(t.subrange(i, j), ns),
        o == pruvo_xml_spec::params::dtd_text(t, xs),
        sa == pruvo_xml_spec::params::doc_standalone(t),
        okc == forall|jj: int| 0 <= jj < rts.len() && #[trigger] marks[node(jj, false)] ==> crate::nstree::own_at(true, tag_ok_b(sa, xs), o, g.gnm@[jj]),
        forall|jj: int| 0 <= jj < rts.len() && #[trigger] marks[node(jj, false)] ==> crate::nstree::has_nt(o, g.gnm@[jj]),
        oke == pruvo_xml_spec::interp::treeitems::own_all(true, tag_ok_b(sa, xs), crate::nametrace::ev_seg(t, evs, 0, evs.len() as int)),
    ensures
        !(oke && okc) == unread_b(t, xs, i, j),
{
    hide(unread_b);
    hide(pruvo_xml_spec::interp::treeitems::own_all);
    hide(crate::nstree::own_at);
    hide(crate::nstree::has_nt);
    hide(p_doc_ok);
    hide(pruvo_xml_spec::expansion::doc_split_raw);
    hide(crate::element::tiles);
    hide(tag_ok_b);
    hide(content_reach);
    hide(pruvo_xml_spec::interp::refgraph::reach_from);
    let p = tag_ok_b(sa, xs);
    lemma_vac(o, p);
    let q1 = |n: Seq<u32>| crate::nstree::has_nt(o, n);
    let q2 = |n: Seq<u32>| crate::nstree::own_at(true, p, o, n);
    assert forall|n: Seq<u32>| !(exists|r: Seq<u32>| #[trigger] pruvo_xml_spec::expansion::rt_of(o, n, r)) implies #[trigger] q1(n) && q2(n) by {}
    crate::nstree::lemma_marks_reach(gr, rts, g, o, bs, ns, roots, marks, q1);
    crate::nstree::lemma_marks_reach(gr, rts, g, o, bs, ns, roots, marks, q2);
    crate::oosbwalk::lemma_unread_b_own(t, xs, i, j, evs, ns);
}

/// The cost of `unread_b_x`: the roots' spans, the groups and their element types, the element's
/// references and the search from them, the replacement texts' checks and the element's walk.
pub open spec fn unread_b_cost(t: Seq<u32>, s: Skeleton, o: Seq<u32>, d: &DtdRest, xg: &XGraph) -> int {
    let rs = dtd_roots(d.sa, sub_x(t, skel_subset(s)));
    let rn = rs.len();
    let lt = crate::dtree::lens(d.tv@);
    let rr = rw(xg.rts@, xg.rts@.len() as int);
    let nn = d.ge.gnm@.len() as nat;
    let ub = crate::dfltall::root_bound(nn, lt, d.tv@.len(), rr, o.len() as int) + crate::oosbroot::mark_extra(lt, rr, nn, o.len() as int);
    let el = s.body.el_end - s.body.el_start;
    let lg = clog(xg.gn.names.v@.len() as nat) as int;
    let n = xg.rts@.len() as int;
    let k = grp_cap(t, s, o, d);
    let l = len_cap(t, d);
    400 * o.len() + 1 + crate::oosbtab::oosb_cost(o.len(), rn, crate::theorems::roots_with_refs(rs, rn as int), ub) + 2 * rn + 1 + (lg + 1)
        * (5 * el) + 6 * el + 3 + 8 * n + el + 2 * rr + 1 + bc_cost(cb_rate(l, k), rr, n) + bw_rate(l, k) * el + 2
}

/// The skeleton's body: its events tile the document element.
pub proof fn lemma_body(t: Seq<u32>, s: Skeleton)
    requires
        skeleton_ok(t, s),
    ensures
        s.body.el_start <= s.body.el_end <= t.len(),
        crate::element::tiles(t, s.body.events@, s.body.el_start as int, s.body.el_end as int),
        crate::element::tags_atts(t, s.body.events@, s.body.atts@),
{
}

/// **The replacement texts the document element reaches in content are [43] `content`**, when the
/// document passes the XML 1.0 rules.
pub proof fn lemma_rt_content(t: Seq<u32>, xs: Seq<u32>, i: int, j: int, ns: Seq<pruvo_xml_spec::interp::refscan::RefT>, n: Seq<u32>)
    requires
        p_doc_ok(t),
        pruvo_xml_spec::expansion::doc_split_raw(t, xs, i, j),
        element_refs()(t.subrange(i, j), ns),
        content_reach(pruvo_xml_spec::params::dtd_text(t, xs), ns, n),
    ensures
        crate::nstree::rt_content(pruvo_xml_spec::params::dtd_text(t, xs))(n),
{
    let x = pruvo_xml_spec::params::dtd_text(t, xs);
    assert(pruvo_xml_spec::expansion::doc_split(t, x, i, j));
    let k = choose|k: int| 0 <= k < ns.len() && (#[trigger] ns[k] == (false, n) || exists|kk: nat| pruvo_xml_spec::expansion::ref_path(x, ns[k].0, ns[k].1, false, n, kk));
    assert(pruvo_xml_spec::expansion::reachable(t, x, false, n));
    assert forall|r: Seq<u32>| #[trigger] pruvo_xml_spec::expansion::rt_of(x, n, r) implies pruvo_xml_spec::element::p_content()(r) by {
        assert(pruvo_xml_spec::expansion::entities_content()(t));
    }
}

/// The steps of `unread_b_x` add up to `unread_b_cost`.
proof fn lemma_b_cost(
    t: Seq<u32>,
    s: Skeleton,
    o: Seq<u32>,
    d: &DtdRest,
    xg: &XGraph,
    c0: nat,
    c1: nat,
    c2: nat,
    c3: nat,
    c4: nat,
    c5: nat,
    c6: nat,
)
    requires
        c0 <= 400 * o.len() + 1,
        c1 <= crate::oosbtab::oosb_cost(
            o.len(),
            dtd_roots(d.sa, sub_x(t, skel_subset(s))).len(),
            crate::theorems::roots_with_refs(dtd_roots(d.sa, sub_x(t, skel_subset(s))), dtd_roots(d.sa, sub_x(t, skel_subset(s))).len() as int),
            crate::dfltall::root_bound(d.ge.gnm@.len() as nat, crate::dtree::lens(d.tv@), d.tv@.len(), rw(xg.rts@, xg.rts@.len() as int), o.len() as int)
                + crate::oosbroot::mark_extra(crate::dtree::lens(d.tv@), rw(xg.rts@, xg.rts@.len() as int), d.ge.gnm@.len() as nat, o.len() as int),
        ),
        c2 <= 2 * dtd_roots(d.sa, sub_x(t, skel_subset(s))).len() + 1,
        c3 <= (clog(xg.gn.names.v@.len() as nat) + 1) * (5 * (s.body.el_end - s.body.el_start)) + 6 * (s.body.el_end - s.body.el_start) + 3,
        c4 <= 4 * (2 * xg.rts@.len()) + (s.body.el_end - s.body.el_start) + 2 * rw(xg.rts@, xg.rts@.len() as int) + 1,
        c5 <= bc_cost(cb_rate(len_cap(t, d), grp_cap(t, s, o, d)), rw(xg.rts@, xg.rts@.len() as int), xg.rts@.len() as int),
        c6 <= bw_rate(len_cap(t, d), grp_cap(t, s, o, d)) * (s.body.el_end - s.body.el_start) + 1,
    ensures
        c0 + c1 + c2 + c3 + c4 + c5 + c6 + 1 <= unread_b_cost(t, s, o, d, xg),
{
}

/// **Part (B) of `OUT-OF-SCOPE-UNREAD-ENTITY`** (`interp::unread::unread_b`) at the document's split,
/// for a document that passes the XML 1.0 rules (`t4a::p_doc_ok`, which expansion within budget
/// gives).
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
// Some parameters are read only by the proof, which normal builds erase.
#[allow(unused_variables)]
pub fn unread_b_x(t: &[u32], s: &Skeleton, Ghost(b): Ghost<Budget>, o: &[u32], d: &DtdRest, xg: &XGraph, Ghost(bs): Ghost<Seq<int>>) -> (r: (
    bool,
    Ghost<nat>,
))
    requires
        skeleton_ok(t@, *s),
        wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
        rest_ok(t@, *s, b, o@, d),
        xgraph_ok(d, o@, xg, bs),
        crate::xresult::xroots_ok(t@, *s, d, xg),
        p_doc_ok(t@),
    ensures
        r.0 == unread_b(t@, sub_x(t@, skel_subset(*s)), s.body.el_start as int, s.body.el_end as int),
        r.1@ <= unread_b_cost(t@, *s, o@, d, xg),
{
    hide(path_ctx);
    hide(rest_ok);
    hide(xgraph_ok);
    hide(unread_b);
    hide(pruvo_xml_spec::params::dtd_read_b);
    hide(crate::dfltchecks::tree_at);
    hide(crate::getab::ge_ok);
    hide(crate::getab::ge_ok_s);
    hide(crate::gepos::gpos_ok);
    hide(crate::gerts::rt_ok);
    hide(crate::nstree::own_at);
    hide(crate::nstree::has_nt);
    hide(pruvo_xml_spec::interp::treeitems::own_all);
    hide(content_reach);
    hide(crate::oosbtab::groups_sorted);
    hide(crate::oosbtab::bad_pair);
    hide(crate::firstdef::in_groups);
    hide(crate::oosbwalk::bc_cost);
    hide(crate::oosbwalk::bw_rate);
    hide(crate::oosbtab::oosb_cost);
    hide(dtd_roots);
    hide(unread_b_cost);
    hide(skeleton_ok);
    hide(crate::dfltall::root_bound);
    hide(crate::oosbroot::mark_extra);
    hide(crate::theorems::roots_with_refs);
    hide(crate::oosbwalk::cb_rate);
    proof {
        reveal(crate::xresult::xroots_ok);
    }
    let ghost xs = sub_x(t@, skel_subset(*s));
    let ghost lim = budget_lim(b);
    let ghost tv = d.tv@;
    let ghost k = grp_cap(t@, *s, o@, d);
    let ghost l = len_cap(t@, d);
    let i = s.body.el_start;
    let j = s.body.el_end;
    proof {
        crate::oosa::lemma_unread_ctx(t@, *s, b, o@, d, xg, bs);
        crate::xresult::lemma_split_ctx(t@, *s, b, o@, d);
        lemma_body(t@, *s);
        lemma_b_ctx(t@, *s, b, o@, d, xg, bs);
    }
    let ghost c0: nat = 0;
    proof {
        crate::atroots::lemma_droots(xg.dss@, xg.des@, o@, d.sa, lim, xs);
    }
    let (ss, es) = (&xg.dss, &xg.des);
    let (groups, Ghost(c1)) = crate::oosbtab::oosb_table(
        o,
        ss.as_slice(),
        es.as_slice(),
        &d.tr,
        &d.ge,
        d.tr.gids.as_slice(),
        d.gend.as_slice(),
        Ghost(d.sa),
        Ghost(lim),
        Ghost(xs),
        Ghost(d.ge.gk@),
        Ghost(d.ge.gq@),
        d.ge.gnm,
        d.gs,
        Ghost(xg.rts@),
        Ghost(tv),
    );
    let (ge, Ghost(c2)) = group_types(groups.as_slice());
    proof {
        assert(gctx(o@, groups@, ge@, k, d.sa, xs));
    }
    let ghost c3: nat = 0;
    let roots = xg.roots.as_slice();
    let ghost ns = xg.rns@;
    let (marks, Ghost(c4)) = crate::reach::reach_marks(xg.gr.adj.as_slice(), roots);
    proof {
        assert forall|n: Seq<u32>| #[trigger] content_reach(o@, ns, n) implies crate::nstree::rt_content(o@)(n) by {
            lemma_rt_content(t@, xs, i as int, j as int, ns, n);
        }
        lemma_b_marks(&xg.gr, xg.rts@, &d.ge, o@, bs, ns, roots@, marks@);
    }
    let (okc, Ghost(c5)) = bad_checks(
        xg.rts.as_slice(),
        xg.gr.rw.as_slice(),
        marks.as_slice(),
        &d.ge,
        o,
        groups.as_slice(),
        ge.as_slice(),
        Ghost(o@),
        Ghost(bs),
        Ghost(k),
        Ghost(l),
        Ghost(d.sa),
        Ghost(xs),
    );
    let (oke, Ghost(c6)) = bad_walk(
        t,
        s.body.events.as_slice(),
        s.body.atts.as_slice(),
        0,
        o,
        groups.as_slice(),
        ge.as_slice(),
        Ghost(i as int),
        Ghost(j as int),
        Ghost(k),
        Ghost(l),
        Ghost(d.sa),
        Ghost(xs),
    );
    proof {
        assert(c4 <= 4 * (2 * xg.rts@.len()) + (j - i) + 2 * rw(xg.rts@, xg.rts@.len() as int) + 1);
        assert(groups@.len() <= ss@.len());
        assert(c0 <= 400 * o@.len() + 1);
        assert(c2 <= 2 * dtd_roots(d.sa, xs).len() + 1);
        assert(c3 <= (clog(xg.gn.names.v@.len() as nat) + 1) * (5 * (j - i)) + 6 * (j - i) + 3);
        assert(c5 <= bc_cost(cb_rate(l, k), rw(xg.rts@, xg.rts@.len() as int), xg.rts@.len() as int));
        assert(c6 <= bw_rate(l, k) * (j - i) + 1);
        lemma_b_cost(t@, *s, o@, d, xg, c0, c1, c2, c3, c4, c5, c6);
        lemma_b_final(t@, xs, i as int, j as int, s.body.events@, &xg.gr, xg.rts@, &d.ge, o@, bs, ns, roots@, marks@, d.sa, okc, oke);
    }
    (!(oke && okc), Ghost(c0 + c1 + c2 + c3 + c4 + c5 + c6 + 1))
}

/// At the document's one split, `OUT-OF-SCOPE-UNREAD-ENTITY` is part (A) or part (B) there.
#[verifier::spinoff_prover]
pub proof fn lemma_oos_split(src: Seq<u32>, xs: Seq<u32>, i: int, j: int)
    requires
        pruvo_xml_spec::expansion::doc_split_raw(pruvo_xml_spec::normalize::le_norm(src), xs, i, j),
        pruvo_xml_spec::element::p_element()(pruvo_xml_spec::normalize::le_norm(src).subrange(i, j)),
    ensures
        pruvo_xml_spec::tree::out_of_scope_unread(src) == (pruvo_xml_spec::interp::unread::unread_a(pruvo_xml_spec::normalize::le_norm(src), xs, i, j)
            || unread_b(pruvo_xml_spec::normalize::le_norm(src), xs, i, j)),
{
    hide(unread_b);
    hide(pruvo_xml_spec::interp::unread::unread_a);
    let t = pruvo_xml_spec::normalize::le_norm(src);
    pruvo_xml_spec::interp::unread::lemma_oosu_def(src);
    if pruvo_xml_spec::tree::out_of_scope_unread(src) {
        let (x2, i2, j2) = choose|x2: Seq<u32>, i2: int, j2: int|
            #[trigger] pruvo_xml_spec::expansion::doc_split_raw(t, x2, i2, j2) && (pruvo_xml_spec::interp::unread::unread_a(t, x2, i2, j2) || unread_b(
                t,
                x2,
                i2,
                j2,
            ));
        if pruvo_xml_spec::interp::unread::unread_a(t, x2, i2, j2) {
            pruvo_xml_spec::interp::unread::lemma_a_element(t, x2, i2, j2);
        } else {
            let r = pruvo_xml_spec::interp::unread::lemma_unread_b_witness(t, x2, i2, j2);
            pruvo_xml_spec::interp::unread::lemma_tags_element(pruvo_xml_spec::params::dtd_text(t, x2), r.0, t.subrange(i2, j2), r.1);
        }
        pruvo_xml_spec::interp::split::lemma_doc_split_unique(t, xs, i, j, x2, i2, j2);
    }
}

/// **`OUT-OF-SCOPE-UNREAD-ENTITY`** (`tree::out_of_scope_unread`) of the document `src`, whose
/// normalized text is `t` and passes the XML 1.0 rules: part (A), then part (B).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
#[allow(clippy::too_many_arguments)]
pub fn oos_x(
    t: &[u32],
    s: &Skeleton,
    Ghost(b): Ghost<Budget>,
    o: &[u32],
    d: &DtdRest,
    xg: &XGraph,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(src): Ghost<Seq<u32>>,
) -> (r: (bool, Ghost<nat>))
    requires
        t@ == pruvo_xml_spec::normalize::le_norm(src),
        skeleton_ok(t@, *s),
        wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
        rest_ok(t@, *s, b, o@, d),
        xgraph_ok(d, o@, xg, bs),
        crate::xresult::xroots_ok(t@, *s, d, xg),
        p_doc_ok(t@),
    ensures
        r.0 == pruvo_xml_spec::tree::out_of_scope_unread(src),
        r.1@ <= crate::oosa::unread_a_cost(
            s.body.el_end - s.body.el_start,
            xg.rts@.len() as int,
            rw(xg.rts@, xg.rts@.len() as int),
            clog(xg.gn.names.v@.len() as nat) as int,
        ) + unread_b_cost(t@, *s, o@, d, xg) + 1,
{
    hide(skeleton_ok);
    hide(rest_ok);
    hide(xgraph_ok);
    hide(path_ctx);
    hide(p_doc_ok);
    hide(unread_b);
    hide(pruvo_xml_spec::interp::unread::unread_a);
    hide(unread_b_cost);
    hide(crate::oosa::unread_a_cost);
    hide(pruvo_xml_spec::tree::out_of_scope_unread);
    proof {
        crate::xresult::lemma_split_ctx(t@, *s, b, o@, d);
        crate::oosa::lemma_unread_ctx(t@, *s, b, o@, d, xg, bs);
        lemma_oos_split(src, sub_x(t@, skel_subset(*s)), s.body.el_start as int, s.body.el_end as int);
    }
    let (a, Ghost(ca)) = crate::oosa::unread_a_x(t, s, Ghost(b), Ghost(o@), d, xg, Ghost(bs));
    // Part (B) is read whatever (A) says: its cost is in the bound either way.
    let (bb, Ghost(cb)) = unread_b_x(t, s, Ghost(b), o, d, xg, Ghost(bs));
    (a || bb, Ghost(ca + cb + 1))
}

} // verus!
