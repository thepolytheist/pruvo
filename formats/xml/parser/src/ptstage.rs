//! **The tree stage** (decision 0018, step 6: `tree::doc_tree`): once the cascade has passed the
//! document through the tree's limits, the tables the tree walk reads, from the expansion stage's
//! state, and the walk itself, which returns the document's tree.

#[cfg(verus_only)]
use crate::badnames::Names;
use crate::dtdb::DtdRest;
use crate::gerts::GeNames;
use crate::pstep::Tabs;
use crate::pwalk::Walked;
use crate::rgraph::RGraph;
use crate::skeleton::Skeleton;
#[cfg(verus_only)]
use crate::skeleton::{skel_subset, skeleton_ok, sub_x};
use crate::xoutcome::XState;
#[cfg(verus_only)]
use crate::xoutcome::xstate_ok;
use crate::xresult::XGraph;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::wfc_pes_in_internal_subset;
use pruvo_xml_spec::expansion::Budget;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::budget_lim;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::build::evs as evv;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::ser_node;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::dfltlegal::{decls, lemma_decls_atoms};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treefuel::{can_norm, covers_x};
#[cfg(verus_only)]
use pruvo_xml_spec::normalize::le_norm;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{RawNode, doc_tree, tree_ctx};
use vstd::prelude::*;

verus! {

/// The names a prefix of the DTD as read can read, up to an `AttlistDecl`, are among the whole
/// DTD's.
#[verifier::spinoff_prover]
proof fn lemma_prefix_covers(
    nl: &Names,
    ids: Seq<usize>,
    g: &crate::getab::GeTab,
    rts: Seq<Option<Vec<u32>>>,
    o: Seq<u32>,
    bs: Seq<int>,
    s: int,
    e: int,
)
    requires
        crate::anorm::nctx(nl, ids, g, rts, o, bs),
        decls(o),
        crate::atroots::att_at(o, s, e),
    ensures
        covers_x(o.subrange(0, s), crate::anorm::all_names(g)),
{
    hide(crate::gebinds::ge_declares);
    hide(decls);
    hide(crate::atroots::att_at);
    hide(pruvo_xml_spec::expansion::rt_of);
    let y = o.subrange(0, s);
    let z = o.subrange(s, o.len() as int);
    crate::rootmask::lemma_split_at_root(o, s, e);
    assert(decls(y)) by {
        reveal(crate::atroots::att_at);
    }
    assert(crate::rgraph::tab_ok(g, o)) by {
        reveal(crate::anorm::nctx);
    }
    let b1 = lemma_decls_atoms(y);
    let b2 = lemma_decls_atoms(z);
    crate::anorm::lemma_covers(nl, ids, g, rts, o, bs);
    let all = crate::anorm::all_names(g);
    assert forall|n: Seq<u32>| #[trigger] can_norm(y, n) implies all.contains(n) by {
        if exists|r: Seq<u32>| pruvo_xml_spec::expansion::rt_of(y, n, r) {
            if !crate::gebinds::ge_declares(y, n) {
                crate::measures::lemma_no_rt(y, b1, n);
            }
            crate::gebinds::lemma_ge_cat(y, b1, z, b2, n, pruvo_xml_spec::entity_decl::p_entity_def());
            assert(y + z == o);
            assert(crate::gebinds::ge_declares(o, n));
            let j = choose|j: int| 0 <= j < g.gnm@.len() && g.gnm@[j] == n;
            assert(all[j] == n);
        } else {
            assert(pruvo_xml_spec::entities::predefined_entity(n));
            let k = g.gnm@.len() as int;
            if n == pruvo_xml_spec::grammar::str("amp") {
                assert(all[k] == n);
            } else if n == pruvo_xml_spec::grammar::str("lt") {
                assert(all[k + 1] == n);
            } else if n == pruvo_xml_spec::grammar::str("gt") {
                assert(all[k + 2] == n);
            } else if n == pruvo_xml_spec::grammar::str("apos") {
                assert(all[k + 3] == n);
            } else {
                assert(all[k + 4] == n);
            }
        }
    }
}

/// Every set of declarations the tree reads attribute values over, the DTD as read and the part of
/// it before each `AttlistDecl`, is covered by the names of the DTD's table and the predefined ones.
#[verifier::spinoff_prover]
proof fn lemma_att_x(g: crate::pframe::G, tb: &Tabs, bs: Seq<int>)
    requires
        crate::anorm::nctx(&tb.nl, tb.ids@, &tb.g, tb.rts@, g.ctx.x, bs),
        pruvo_xml_spec::params::dtd_read(g.ctx.sa, g.ctx.x0) is Ok,
        pruvo_xml_spec::params::dtd_read(g.ctx.sa, g.ctx.x0)->Ok_0 == g.ctx.x,
        g.fa == crate::anorm::fa_of(&tb.g),
    ensures
        forall|x: Seq<u32>|
            #[trigger] pruvo_xml_spec::interp::treel::att_x(g.ctx, x) ==> exists|al: Seq<Seq<u32>>| covers_x(x, al) && al.len() <= g.fa,
{
    let o = g.ctx.x;
    let all = crate::anorm::all_names(&tb.g);
    crate::anorm::lemma_covers(&tb.nl, tb.ids@, &tb.g, tb.rts@, o, bs);
    crate::atroots::lemma_dtd_roots_list(g.ctx.sa, g.ctx.x0);
    let rs = pruvo_xml_spec::params::dtd_roots(g.ctx.sa, g.ctx.x0);
    assert forall|x: Seq<u32>| #[trigger] pruvo_xml_spec::interp::treel::att_x(g.ctx, x) implies exists|al: Seq<Seq<u32>>|
        covers_x(x, al) && al.len() <= g.fa by {
        if x != o {
            let k = choose|k: int| 0 <= k < rs.len() && #[trigger] rs[k].0 == x;
            assert(rs[k].0 == o.subrange(0, rs[k].0.len() as int));
            lemma_prefix_covers(&tb.nl, tb.ids@, &tb.g, tb.rts@, o, bs, rs[k].0.len() as int, (rs[k].0.len() + rs[k].3.len()) as int);
        }
        assert(covers_x(x, all) && all.len() <= g.fa);
    }
}

/// The tables give the walk's context.
#[verifier::spinoff_prover]
proof fn lemma_nctx(t: Seq<u32>, s: Skeleton, b: Budget, x: &XState)
    requires
        xstate_ok(t, s, b, *x),
    ensures
        crate::anorm::nctx(&x.xg.gn.names, x.xg.gn.ids@, &x.d.ge, x.xg.rts@, x.o@, x.bs@),
        x.xg.gn.names.v@.len() <= crate::dtree::lens(x.d.tv@),
{
    reveal(xstate_ok);
    reveal(crate::rgraph::path_ctx);
    reveal(crate::anorm::nctx);
}

/// **What the tree walk may cost** on the document `t` with the skeleton `s`, budget `b` and the
/// expansion stage's state `x` (T4b): `pwalk::rate` and twice `ptag::tag_rate`, at the walk's
/// tables' sizes, per unit of the walk's measure potential at the start (`mpot::mroot`), and 39
/// per unit of the tree's attribute weight.
pub open spec fn walk_term(t: Seq<u32>, s: Skeleton, b: Budget, x: XState) -> int {
    let kn = x.xg.gn.names.v@.len() as nat;
    let k = (pruvo_xml_spec::params::dtd_roots(x.d.sa, sub_x(t, skel_subset(s))).len() + 4 * x.o@.len()) as nat;
    (crate::pwalk::rate(kn) + 2 * crate::ptag::tag_rate(k, kn)) * (12 * t.len() + 100 * (b.max_count + b.max_size) + 7) + 39 * (3
        * t.len() + 3 * b.max_size)
}

/// The walk's bound within `walk_term`: the potential at the start within twelve per character
/// and 100 per unit of the budget's count and size, and the output's attribute weight within the
/// tree's.
proof fn lemma_walk_term(a: int, m: int, n: int, w: int, sv: int, svb: int)
    requires
        a >= 0,
        m <= 12 * n + 100 * w,
        sv <= svb,
    ensures
        a * (m + 7) + 39 * sv <= a * (12 * n + 100 * w + 7) + 39 * svb,
{
    assert(a * (m + 7) <= a * (12 * n + 100 * w + 7)) by (nonlinear_arith)
        requires
            a >= 0,
            m <= 12 * n + 100 * w,
    ;
}

/// **The walk's cost within `walk_term`**, from its bound (`pwalk::tree_walk`), given the
/// document element's references within the budget (`wcost::lemma_root_weight`) and the tree's
/// weight (`sizes::lemma_ev_weight`).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_walk_cost(
    g: crate::pframe::G,
    s0: Seq<u32>,
    b: Budget,
    t: Seq<u32>,
    s: Skeleton,
    x: XState,
    k: nat,
    cw: nat,
    out: Seq<pruvo_xml_spec::interp::build::EventX>,
    e1: pruvo_xml_spec::tree::RawElement,
)
    requires
        crate::pframe::g_ok(g),
        t == le_norm(s0),
        crate::cascade::upto_limits(s0, b) is None,
        skeleton_ok(t, s),
        wfc_pes_in_internal_subset()(sub_x(t, skel_subset(s))),
        xstate_ok(t, s, b, x),
        g.t == t,
        g.i0 == s.body.el_start,
        g.e0 == s.body.el_end,
        g.ctx.x == pruvo_xml_spec::params::dtd_text(t, sub_x(t, skel_subset(s))),
        k == pruvo_xml_spec::params::dtd_roots(x.d.sa, sub_x(t, skel_subset(s))).len() + 4 * x.o@.len(),
        crate::mpot::hroot(g) ==> cw <= crate::mpot::walk_bound(g, k, x.xg.gn.names.v@.len() as nat, crate::ptree::svw(evv(out)) as int),
        doc_tree(s0, e1),
        evv(out) == ser_node(RawNode::Element(e1)),
    ensures
        cw <= walk_term(t, s, b, x),
{
    hide(crate::mpot::mrem);
    hide(crate::readle::msum);
    hide(crate::wpot::ersum);
    hide(xstate_ok);
    hide(skeleton_ok);
    hide(doc_tree);
    hide(le_norm);
    let kn = x.xg.gn.names.v@.len() as nat;
    let ev = evv(out);
    crate::wcost::lemma_root_weight(s0, b, s, x);
    crate::mpot::lemma_mroot_le(g);
    assert(crate::mpot::hroot(g)) by {
        reveal(crate::mpot::hrefs);
    }
    crate::ptree::lemma_svw_vsz(ev, ev.len() as int);
    assert(ev.subrange(0, ev.len() as int) =~= ev);
    crate::sizes::lemma_ev_weight(s0, b, e1, ev);
    let a = crate::pwalk::rate(kn) + 2 * crate::ptag::tag_rate(k, kn);
    assert(a >= 0);
    let mw = crate::readle::msum(g.ctx.x, crate::wpot::ersum(g.t, g.evs0, 0)) as int;
    assert(100 * mw <= 100 * (b.max_count + b.max_size));
    lemma_walk_term(a, crate::mpot::mroot(g), t.len() as int, b.max_count + b.max_size, crate::ptree::svw(ev) as int, 3 * t.len() + 3 * b.max_size);
}

/// What building the walk's tables may cost on the document `t` with the skeleton `s` and the
/// expansion stage's state `x`, the default values reading `ssz` of replacement texts: the
/// default-value roots, the type table, the default table (`dntab::dnt_cost`), the groups' element
/// types and orders, and the lookups of the texts' references. The replacement texts' events come with
/// the graph (`rgraph::build_graph`).
pub open spec fn ts_cost(t: Seq<u32>, s: Skeleton, x: XState, ssz: int) -> int {
    let o = x.o@;
    let d = x.d;
    let tv = d.tv@;
    let rs = pruvo_xml_spec::params::dtd_roots(d.sa, sub_x(t, skel_subset(s)));
    let ro = x.xg.rts@;
    let lt = crate::dtree::lens(tv);
    400 * o.len() + 1 + crate::ttab::tt_cost(o.len(), rs.len()) + 2 * rs.len() + 1 + crate::dntab::dnt_cost(
        o.len(),
        rs.len(),
        crate::theorems::roots_with_refs(rs, rs.len() as int),
        crate::dfltmeas::dmeas_bound(d.ge.gnm@.len() as nat, lt, tv.len(), crate::rgraph::rw(ro, ro.len() as int), o.len() as int),
        lt,
        ssz,
    ) + 2 * rs.len() + 1 + crate::dorder::orders_cost(4 * o.len(), rs.len()) + lk_cost(t, x)
}

/// The lookups of the texts' references (`evlk::all_lks`): the document's and each wrapped
/// replacement text's characters, at a rate in the log of the names bound.
pub open spec fn lk_cost(t: Seq<u32>, x: XState) -> int {
    let ro = x.xg.rts@;
    (5 * (crate::sortnames::clog(x.xg.gn.names.v@.len() as nat) + 3) * (t.len() + crate::pframe::rsum(ro, ro.len() as int) + 7
        * ro.len()) + 3 * ro.len() + 2) as int
}

/// Sorting more groups, or longer ones, costs no less.
proof fn lemma_orders_mono(t1: nat, g1: nat, t2: nat, g2: nat)
    requires
        t1 <= t2,
        g1 <= g2,
    ensures
        crate::dorder::orders_cost(t1, g1) <= crate::dorder::orders_cost(t2, g2),
{
    crate::sortnames::lemma_clog_mono(t1, t2);
    let c1 = crate::sortnames::clog(t1);
    let c2 = crate::sortnames::clog(t2);
    assert(100 * t1 * (c1 + 1) <= 100 * t2 * (c2 + 1)) by (nonlinear_arith)
        requires
            t1 <= t2,
            0 <= c1 <= c2,
    ;
}

/// What the stage reads of the cascade's state.
#[verifier::spinoff_prover]
proof fn lemma_stage_ctx(t: Seq<u32>, s: Skeleton, b: Budget, x: &XState)
    requires
        skeleton_ok(t, s),
        wfc_pes_in_internal_subset()(sub_x(t, skel_subset(s))),
        xstate_ok(t, s, b, *x),
    ensures
        ({
            let xs = sub_x(t, skel_subset(s));
            let lim = budget_lim(b);
            let o = x.o@;
            let d = &x.d;
            &&& pruvo_xml_spec::params::dtd_read_b(d.sa, lim, xs) matches pruvo_xml_spec::params::ReadB::Ok(o2, _, _) && o2 == o
            &&& pruvo_xml_spec::params::dtd_read(d.sa, xs) is Ok
            &&& pruvo_xml_spec::params::dtd_read(d.sa, xs)->Ok_0 == o
            &&& d.sa == pruvo_xml_spec::params::doc_standalone(t)
            &&& pruvo_xml_spec::params::dtd_text(t, xs) == o
            &&& pruvo_xml_spec::expansion::doc_split_raw(t, xs, s.body.el_start as int, s.body.el_end as int)
            &&& crate::dfltchecks::tree_at(&d.tr, d.tv@)
            &&& crate::getab::ge_ok(&d.tr, &d.ge, o, d.tv@)
            &&& crate::getab::ge_ok_s(d.tr.gids@, d.tr.infos@, d.ge.gk@, d.ge.gq@, d.ge.gnm@, o, d.tv@)
            &&& crate::gepos::gpos_ok(d.ge.gk@, d.ge.gnm@, d.gs@, d.gend@, o)
            &&& d.ge.gnm@.len() < usize::MAX / 2
            &&& d.ge.gk@.len() == d.ge.gnm@.len()
            &&& crate::anorm::nctx(&x.xg.gn.names, x.xg.gn.ids@, &d.ge, x.xg.rts@, o, x.bs@)
            &&& x.xg.gn.names.v@.len() <= crate::dtree::lens(d.tv@)
            &&& s.body.el_start + 1 < s.body.el_end <= t.len()
            &&& pruvo_xml_spec::element::p_element()(t.subrange(s.body.el_start as int, s.body.el_end as int))
            &&& crate::element::tiles(t, s.body.events@, s.body.el_start as int, s.body.el_end as int)
            &&& crate::element::tags_atts(t, s.body.events@, s.body.atts@)
        }),
{
    reveal(xstate_ok);
    let xs = sub_x(t, skel_subset(s));
    crate::xresult::lemma_split_ctx(t, s, b, x.o@, &x.d);
    crate::oosb::lemma_body(t, s);
    crate::oosb::lemma_b_ctx(t, s, b, x.o@, &x.d, &x.xg, x.bs@);
    lemma_nctx(t, s, b, x);
    pruvo_xml_spec::interp::params::lemma_dtd_read_b(x.d.sa, budget_lim(b), xs);
    assert(crate::skeleton::body_ok(t, s.body)) by {
        reveal(skeleton_ok);
    }
    pruvo_xml_spec::interp::split::lemma_elem_start(t, s.body.el_start as int, s.body.el_end as int);
    assert(crate::rgraph::tab_ok(&x.d.ge, x.o@)) by {
        reveal(crate::anorm::nctx);
    }
}

/// The walk's texts are the document element's and the replacement texts'.
proof fn lemma_g_ok(g: crate::pframe::G)
    requires
        crate::element::tiles(g.t, g.evs0, g.i0, g.e0),
        crate::element::tags_atts(g.t, g.evs0, g.atts0),
        0 <= g.i0 < g.e0 <= g.t.len(),
        crate::pframe::rtw_ok(g.rw, g.rts),
    ensures
        crate::pframe::g_ok(g),
{
    if g.evs0.len() == 0 {
        assert(g.i0 == g.e0);
    }
}

/// **The document's tree** (`tree::doc_tree`), for a document the cascade passes through the tree's
/// limits: the tables of the start tags' attributes (`ttab`, `dntab`, `dorder`) and of the
/// replacement texts (`RGraph`'s `rw`), then the tree walk (`pwalk::tree_walk`) at a depth of
/// references that every name the DTD reads fits in. The document has a tree, and the walk finds
/// it. The DTD as read must be short enough for the tables' indices, which the entry point's
/// input-size check is to establish (decision 0018, step 7).
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
// `b` is read only by the proof, which normal builds erase.
#[allow(unused_variables, non_shorthand_field_patterns)]
pub fn tree_x(t: &[u32], s: &Skeleton, b: Budget, x: XState, Ghost(s0): Ghost<Seq<u32>>) -> (r: (
    Walked,
    Ghost<nat>,
    Ghost<nat>,
    Ghost<nat>,
    Ghost<int>,
))
    requires
        t@ == le_norm(s0),
        skeleton_ok(t@, *s),
        wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
        xstate_ok(t@, *s, b, x),
        pruvo_xml_spec::interp::t4a::p_doc_ok(t@),
        !pruvo_xml_spec::tree::out_of_scope_unread(s0),
        x.o@.len() < usize::MAX / 16,
    ensures
        r.0.out is Some,
        r.0.out matches Some(p) ==> doc_tree(s0, p.1@) && evv(p.0@) == ser_node(RawNode::Element(p.1@)),
        r.1@ <= ts_cost(t@, *s, x, r.4@) + crate::pwalk::rate(x.xg.gn.names.v@.len() as nat) * r.2@ + r.3@,
        r.4@ >= 0,
        forall|m: (nat, nat, nat)| #[trigger] pruvo_xml_spec::expansion::dflt_measures(t@, sub_x(t@, skel_subset(*s)), m) ==> r.4@ <= m.2,
        crate::cascade::upto_limits(s0, b) is None ==> r.1@ <= ts_cost(t@, *s, x, r.4@) + walk_term(t@, *s, b, x),
{
    hide(xstate_ok);
    hide(skeleton_ok);
    hide(pruvo_xml_spec::params::dtd_read_b);
    hide(pruvo_xml_spec::params::dtd_read);
    hide(crate::dfltchecks::tree_at);
    hide(crate::getab::ge_ok);
    hide(crate::getab::ge_ok_s);
    hide(crate::gepos::gpos_ok);
    hide(crate::anorm::nctx);
    hide(crate::element::tiles);
    hide(crate::element::tags_atts);
    hide(crate::tagatts::types_ok);
    hide(crate::dntab::dtab_ok);
    hide(crate::oosbtab::groups_sorted);
    hide(crate::pframe::g_ok);
    hide(crate::pframe::rtw_ok);
    hide(pruvo_xml_spec::element::p_element);
    hide(le_norm);
    hide(doc_tree);
    hide(walk_term);
    hide(crate::cascade::upto_limits);
    let ghost xs = sub_x(t@, skel_subset(*s));
    let ghost lim = budget_lim(b);
    let ghost bs = x.bs@;
    let ghost tv = x.d.tv@;
    let ghost d_sa = x.d.sa;
    let ghost i0 = s.body.el_start as int;
    let ghost e0 = s.body.el_end as int;
    let ghost lim_ok = crate::cascade::upto_limits(s0, b) is None;
    proof {
        lemma_stage_ctx(t@, *s, b, &x);
        if lim_ok {
            crate::wcost::lemma_root_weight(s0, b, *s, x);
        }
    }
    let ghost xx = x;
    let ghost ctx = tree_ctx(t@, xs);
    let XState { o, d, xg, bs: _, dm: _ } = x;
    let ghost c0: nat = 0;
    proof {
        assert(crate::atroots::droots_ok(xg.dss@, xg.des@, d.sa, xs)) by {
            reveal(crate::xoutcome::xstate_ok);
            reveal(crate::xresult::xroots_ok);
            assert(xx.xg == xg && xx.d == d);
            assert(crate::xresult::xroots_ok(t@, *s, &xx.d, &xx.xg));
        }
        crate::atroots::lemma_droots(xg.dss@, xg.des@, o@, d.sa, lim, xs);
    }
    let ghost ss = xg.dss;
    let ghost es = xg.des;
    let (tg, Ghost(c1)) = crate::ttab::type_table(o.as_slice(), xg.dss.as_slice(), xg.des.as_slice(), Ghost(d.sa), Ghost(lim), Ghost(xs));
    let (tge, Ghost(c2)) = crate::oosb::group_types(tg.as_slice());
    let (dg, vals, Ghost(kp), Ghost(szs), Ghost(c3)) = crate::dntab::dn_table(
        o.as_slice(),
        xg.dss.as_slice(),
        xg.des.as_slice(),
        &d.tr,
        &d.ge,
        d.tr.gids.as_slice(),
        d.gend.as_slice(),
        &xg.gn.names,
        xg.gn.ids.as_slice(),
        xg.rts.as_slice(),
        Ghost(ctx),
        Ghost(lim),
        Ghost(bs),
        Ghost(d.ge.gk@),
        Ghost(d.ge.gq@),
        Ghost(d.ge.gnm@),
        d.gs,
        Ghost(tv),
    );
    let (dge, Ghost(c4)) = crate::oosb::group_types(dg.as_slice());
    proof {
        assert(crate::dntab::ends_distinct(dg@)) by {
            reveal(crate::dntab::dtab_ok);
        }
        assert forall|i: int, x1: int, y1: int|
            0 <= i < dg@.len() && 0 <= x1 < y1 < dg@[i].atts@.len() implies (#[trigger] dg@[i].atts@[x1]).end != (
            #[trigger] dg@[i].atts@[y1]).end by {}
    }
    let (ord, Ghost(c5)) = crate::dorder::group_orders(dg.as_slice());
    let rw = &xg.gr.rw;
    proof {
        assert(crate::pframe::rtw_ok(rw@, xg.rts@)) by {
            reveal(crate::xoutcome::xstate_ok);
            reveal(crate::rgraph::path_ctx);
            reveal(crate::pframe::rtx_ok);
        }
    }
    // Each text's lookups of its references, made once: the document element's through those
    // `docroots::doc_roots` made (`XGraph`'s `spans` and `rs`).
    proof {
        reveal(crate::anorm::nctx);
        reveal(crate::rgraph::names_ok);
        reveal(crate::element::tiles);
        reveal(crate::pframe::rtw_ok);
        reveal(crate::xoutcome::xstate_ok);
        reveal(crate::xresult::xroots_ok);
        assert(xx.xg == xg);
        let el = t@.subrange(i0, e0);
        let sp = xg.spans@;
        assert(crate::rtrefs::el_spans(el, sp));
        assert(crate::rgraph::rs_ok(&xg.gn.names, el, sp, xg.rs@));
        assert forall|q: int| 0 <= q < sp.len() implies crate::dwalk::lk_ok(
            &xg.gn.names,
            t@.subrange(i0 + (#[trigger] sp[q]).1, i0 + sp[q].2),
            xg.rs@[q],
        ) by {
            assert(t@.subrange(i0 + sp[q].1, i0 + sp[q].2) =~= el.subrange(sp[q].1 as int, sp[q].2 as int));
        }
        assert(crate::dwalk::dr_ok(&xg.gn.names, t@, sp, xg.rs@, s.body.el_start));
        assert forall|j: int| 0 <= j < rw@.len() && (#[trigger] rw@[j]).ok implies crate::element::tiles(
            rw@[j].w@,
            rw@[j].evs@,
            0,
            rw@[j].w@.len() as int,
        ) by {
            assert(crate::pframe::rt_text_ok(rw@[j], xg.rts@[j]->Some_0@));
        }
    }
    let (lks, Ghost(c7)) = crate::evlk::all_lks(
        t,
        s.body.events.as_slice(),
        rw.as_slice(),
        &xg.gn.names,
        (xg.spans.as_slice(), xg.rs.as_slice(), s.body.el_start),
    );
    let f0 = d.ge.gk.len() + 5;
    let XGraph { rts, gn, gr: RGraph { adj: _, ok: _, miss: _, rw }, unp: _, ext: _, roots: _, rns: _, spans: _, rs: _, dss: _, des: _ } = xg;
    let GeNames { names, ids } = gn;
    let DtdRest { sa: _, tr: _, ge, gend: _, gs: _, tv: _ } = d;
    let tb = Tabs { o, tg, tge, dg, dge, vals, ord, nl: names, ids, g: ge, rts, lks };
    let ghost k: nat = (ss@.len() + 4 * tb.o@.len()) as nat;
    let ghost g = crate::pframe::G {
        ctx,
        t: t@,
        evs0: s.body.events@,
        atts0: s.body.atts@,
        i0,
        e0,
        rw: rw@,
        rts: tb.rts@,
        f0: f0 as nat,
        fa: f0 as nat,
    };
    proof {
        lemma_g_ok(g);
        assert(crate::tagatts::types_ok(tb.o@, g.ctx, tb.tg@)) by {
            reveal(crate::tagatts::types_ok);
        }
        assert(crate::tagatts::ge_of(tb.tge@, tb.tg@));
        assert(crate::dntab::dtab_ok(tb.o@, g.ctx, tb.dg@, tb.vals@, kp));
        assert(crate::tagatts::ge_of(tb.dge@, tb.dg@));
        assert(tb.ord@.len() == tb.dg@.len());
        assert(tb.tg@.len() <= k && tb.dg@.len() <= k);
        assert(forall|q: int| 0 <= q < tb.tg@.len() ==> (#[trigger] tb.tg@[q]).atts@.len() <= k);
        assert(forall|q: int| 0 <= q < tb.dg@.len() ==> (#[trigger] tb.dg@[q]).atts@.len() <= k);
        assert(crate::anorm::nctx(&tb.nl, tb.ids@, &tb.g, tb.rts@, g.ctx.x, bs));
        assert(crate::pstep::tabs_ok(&tb, g.ctx, bs, kp, k));
        assert(crate::pstep::lks_ok(g, &tb)) by {
            assert forall|ti: int| 0 <= ti < tb.lks@.len() && crate::pframe::tv(g, ti) implies crate::evlk::lks_of(
                &tb.nl,
                crate::pframe::tx(g, ti),
                crate::pframe::tev(g, ti),
                (#[trigger] tb.lks@[ti])@,
            ) by {
                if ti > 0 {
                    assert(rw@[ti - 1].ok);
                }
            }
        }
        assert(crate::pstep::wctx(g, t@, s.body.events@, s.body.atts@, rw@, &tb, bs, kp, k));
    }
    let (w, Ghost(cw), Ghost(work), Ghost(tw)) = crate::pwalk::tree_walk(
        t,
        s.body.events.as_slice(),
        s.body.atts.as_slice(),
        rw.as_slice(),
        &tb,
        f0,
        Ghost(g),
        Ghost(bs),
        Ghost(kp),
        Ghost(k),
    );
    proof {
        assert(crate::ptdoc::g_doc(g, s0, xs));
        if w.out is Some {
            let e1 = w.out->Some_0.1@;
            let d1 = choose|d1: nat| #[trigger] crate::pframe::elf(g.ctx, g.f0, d1)(g.t.subrange(g.i0, g.e0), seq![RawNode::Element(e1)]);
            crate::ptdoc::lemma_walk_tree(g, s0, xs, e1, d1);
        }
        reveal(le_norm);
        pruvo_xml_spec::interp::treeexists::lemma_tree_exists(s0);
        let e = choose|e: pruvo_xml_spec::tree::RawElement| #[trigger] doc_tree(s0, e);
        lemma_att_x(g, &tb, bs);
        crate::anorm::lemma_covers(&tb.nl, tb.ids@, &tb.g, tb.rts@, tb.o@, bs);
        crate::ptdoc::lemma_tree_hyp(g, s0, xs, e, crate::anorm::all_names(&tb.g));
        if lim_ok {
            assert(g.ctx.x == pruvo_xml_spec::params::dtd_text(t@, xs));
            lemma_walk_cost(g, s0, b, t@, *s, xx, k, cw, w.out->Some_0.0@, w.out->Some_0.1@);
        }
    }
    let ghost ssz = crate::firstdef::frange(szs, szs.len() as int) as int;
    proof {
        assert forall|m: (nat, nat, nat)| #[trigger] pruvo_xml_spec::expansion::dflt_measures(t@, xs, m) implies ssz <= m.2 by {
            let rs = pruvo_xml_spec::params::dtd_roots(pruvo_xml_spec::params::doc_standalone(t@), xs);
            let ms = choose|ms: Seq<(nat, nat, nat)>|
                #![trigger pruvo_xml_spec::expansion::combine_measures(ms)]
                ms.len() == rs.len() && (forall|k: int| 0 <= k < ms.len() ==> pruvo_xml_spec::expansion::root_measure(rs[k], #[trigger] ms[k]))
                    && m == pruvo_xml_spec::expansion::combine_measures(ms);
            assert(ctx.sa == pruvo_xml_spec::params::doc_standalone(t@) && ctx.x0 == xs);
        }
        lemma_orders_mono(crate::dtag::gsize(tb.dg@, tb.dg@.len() as int), tb.dg@.len() as nat, 4 * tb.o@.len(), ss@.len() as nat);
        crate::evlk::lemma_wsum_le(rw@, tb.rts@, rw@.len() as int);
        let lg = crate::sortnames::clog(tb.nl.v@.len() as nat) as int;
        assert(5 * (lg + 3) * (t@.len() + crate::evlk::wsum(rw@, rw@.len() as int)) <= 5 * (lg + 3) * (t@.len() + crate::pframe::rsum(
            tb.rts@,
            tb.rts@.len() as int,
        ) + 7 * tb.rts@.len())) by (nonlinear_arith)
            requires
                lg >= 0,
                crate::evlk::wsum(rw@, rw@.len() as int) <= crate::pframe::rsum(tb.rts@, rw@.len() as int) + 7 * rw@.len(),
                rw@.len() == tb.rts@.len(),
        ;
        assert(c7 <= lk_cost(t@, xx));
    }
    (w, Ghost(c0 + c1 + c2 + c3 + c4 + c5 + c7 + cw), Ghost(work), Ghost(tw), Ghost(ssz))
}
} // verus!
