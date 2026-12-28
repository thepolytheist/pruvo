//! The budget over the tree (decision 0018, step 7; `outcome::tree_exceeds`): whether the measures
//! of the document's tree exceed each limit, from the summary of the document's own measures that
//! the expansion stage hands on (`xoutcome::XState::dm`) and the summary of the defaults its start
//! tags receive, read with each replacement text's once (`dents::doc_summ`). Depths are read as
//! flags (`dtag::tp`): the defaults add no depth of their own, so a tree is too deep exactly when a
//! measure of its tags reaches one more than the limit.

#[cfg(verus_only)]
use crate::dtag::{tcap, tp, tsum};
#[cfg(verus_only)]
use crate::dwalk::ptag;
#[cfg(verus_only)]
use crate::dwalk::walk_base;
use crate::skeleton::Skeleton;
#[cfg(verus_only)]
use crate::skeleton::{skel_subset, skeleton_ok, sub_x};
#[cfg(verus_only)]
use crate::treesum::fold_ms;
use crate::xoutcome::XState;
#[cfg(verus_only)]
use crate::xoutcome::xstate_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::defaults::{ref_tags, tag_element_t, tags_at, tree_measures};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::wfc_pes_in_internal_subset;
use pruvo_xml_spec::expansion::Budget;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::budget_lim;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{doc_measures, doc_split_raw, over};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::itemreach::content_reach;
use pruvo_xml_spec::interp::measure::Sx;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::measure::{
    caps_of, comb, comp, cv, join_o, le_c, limit_comp, summ_ok, sv,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_xml_spec::model::Limit;
#[cfg(verus_only)]
use pruvo_xml_spec::outcome::tree_exceeds;
#[cfg(verus_only)]
use pruvo_xml_spec::params::{doc_standalone, dtd_text};
use vstd::prelude::*;

verus! {

/// The budget `b` with no depth allowed: its caps are those of measures whose depths are flags.
pub open spec fn flat_budget(b: Budget) -> Budget {
    Budget { max_depth: 0, max_count: b.max_count, max_size: b.max_size }
}

/// The caps the stage computes with, one more than each limit of `b`.
pub open spec fn caps_x(b: Budget, c: (u128, u128, u128)) -> bool {
    &&& c.0 == b.max_depth as int + 1
    &&& c.1 == b.max_count as int + 1
    &&& c.2 == b.max_size as int + 1
}

/// Whether the summary `o` (depths as flags) is over the limit `l`.
pub open spec fn flag(o: Option<(nat, nat, nat)>, c: (u128, u128, u128), l: Limit) -> bool {
    o is Some && comp(o->Some_0, limit_comp(l)) > comp(tcap(c), limit_comp(l)) - 1
}

/// **The tree's measures are the document's combined with its start tags'** (`tree_measures`), at
/// the document's one split and its one list of start tags.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_tree_comb(t: Seq<u32>, xs: Seq<u32>, i: int, j: int, f1: nat, ts1: Seq<Seq<u32>>, m: (nat, nat, nat))
    requires
        doc_split_raw(t, xs, i, j),
        pruvo_xml_spec::element::p_element()(t.subrange(i, j)),
        tag_element_t(ref_tags(tags_at(dtd_text(t, xs), f1)))(t.subrange(i, j), ts1),
    ensures
        tree_measures(t, m) <==> comb(|md: (nat, nat, nat)| doc_measures(t, md), fold_ms(ptag(doc_standalone(t), xs), ts1))(m),
{
    let sa = doc_standalone(t);
    let x = dtd_text(t, xs);
    let pd = |md: (nat, nat, nat)| doc_measures(t, md);
    let pf = fold_ms(ptag(sa, xs), ts1);
    if tree_measures(t, m) {
        let (x1, i1, j1, f, ts, md, mt) = choose|x1: Seq<u32>, i1: int, j1: int, f: nat, ts: Seq<Seq<u32>>, md: (nat, nat, nat), mt: (nat, nat, nat)|
            #![trigger doc_split_raw(t, x1, i1, j1), tags_at(dtd_text(t, x1), f), pruvo_xml_spec::defaults::tags_measure(sa, x1, ts, mt), doc_measures(t, md)]
            doc_split_raw(t, x1, i1, j1) && doc_measures(t, md) && tag_element_t(ref_tags(tags_at(dtd_text(t, x1), f)))(t.subrange(i1, j1), ts)
                && pruvo_xml_spec::defaults::tags_measure(sa, x1, ts, mt) && m == pruvo_xml_spec::expansion::combine_doc(md, mt);
        let ec2 = ref_tags(tags_at(dtd_text(t, x1), f));
        let d1 = choose|d: nat| #[trigger] pruvo_xml_spec::defaults::tag_element_t_at(ec2, d)(t.subrange(i1, j1), ts);
        pruvo_xml_spec::interp::treetags::lemma_tl_tag_at(ec2, d1);
        pruvo_xml_spec::interp::split::lemma_doc_split_unique(t, xs, i, j, x1, i1, j1);
        pruvo_xml_spec::interp::tagsuniq::lemma_tags_unique(x, f, f1, t.subrange(i, j), ts, ts1);
        let ms = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger pruvo_xml_spec::expansion::combine_measures(ms)]
            ms.len() == ts.len() && (forall|q: int| 0 <= q < ts.len() ==> pruvo_xml_spec::defaults::tag_default_measure(sa, xs, ts[q], #[trigger] ms[q]))
                && mt == pruvo_xml_spec::expansion::combine_measures(ms);
        assert(pruvo_xml_spec::interp::treemeasure::ms_for(ptag(sa, xs), ts1, ms));
        assert(pf(mt));
        assert(pd(md));
        assert(pruvo_xml_spec::expansion::combine_doc(md, mt) == pruvo_xml_spec::interp::measure::combine2(md, mt));
    }
    if comb(pd, pf)(m) {
        let (md, mt) = choose|md: (nat, nat, nat), mt: (nat, nat, nat)| #[trigger] pd(md) && #[trigger] pf(mt) && m == pruvo_xml_spec::interp::measure::combine2(md, mt);
        let ms = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger pruvo_xml_spec::expansion::combine_measures(ms)]
            pruvo_xml_spec::interp::treemeasure::ms_for(ptag(sa, xs), ts1, ms) && mt == pruvo_xml_spec::expansion::combine_measures(ms);
        assert(forall|q: int| 0 <= q < ts1.len() ==> pruvo_xml_spec::defaults::tag_default_measure(sa, xs, ts1[q], #[trigger] ms[q]));
        assert(pruvo_xml_spec::defaults::tags_measure(sa, xs, ts1, mt));
        assert(pruvo_xml_spec::expansion::combine_doc(md, mt) == pruvo_xml_spec::interp::measure::combine2(md, mt));
        assert(doc_split_raw(t, xs, i, j) && doc_measures(t, md) && tag_element_t(ref_tags(tags_at(dtd_text(t, xs), f1)))(t.subrange(i, j), ts1)
            && pruvo_xml_spec::defaults::tags_measure(sa, xs, ts1, mt) && m == pruvo_xml_spec::expansion::combine_doc(md, mt));
    }
}

/// **The limits the tree exceeds** (`tree_exceeds`) are the flags of the document's summary `od`
/// (`doc_measures`), its depths read as flags, joined with the summary `oa` of its start tags'
/// defaults (`dents::doc_summ`), for a document that passes the rules before them.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_tree_flags(
    s0: Seq<u32>,
    t: Seq<u32>,
    b: Budget,
    xs: Seq<u32>,
    i: int,
    j: int,
    c: (u128, u128, u128),
    od: Option<(nat, nat, nat)>,
    oa: Option<(nat, nat, nat)>,
)
    requires
        t == pruvo_xml_spec::normalize::le_norm(s0),
        pruvo_xml_spec::interp::t4a::p_doc_ok(t),
        !pruvo_xml_spec::tree::out_of_scope_unread(s0),
        doc_split_raw(t, xs, i, j),
        pruvo_xml_spec::element::p_element()(t.subrange(i, j)),
        caps_x(b, c),
        summ_ok(|m: (nat, nat, nat)| doc_measures(t, m), od, caps_of(b)),
        le_c(od, caps_of(b)),
        forall|f: nat, ts: Seq<Seq<u32>>|
            #[trigger] tag_element_t(ref_tags(tags_at(dtd_text(t, xs), f)))(t.subrange(i, j), ts) ==> summ_ok(
                tp(fold_ms(ptag(doc_standalone(t), xs), ts), c.0 as nat),
                oa,
                tcap(c),
            ),
    ensures
        forall|l: Limit| #[trigger] tree_exceeds(t, b, l) == flag(join_o(tsum(od, c.0 as nat), oa, tcap(c)), c, l),
{
    let sa = doc_standalone(t);
    let x = dtd_text(t, xs);
    let c0 = c.0 as nat;
    let cc = tcap(c);
    let bz = flat_budget(b);
    let pd = |m: (nat, nat, nat)| doc_measures(t, m);
    let pt = |m: (nat, nat, nat)| tree_measures(t, m);
    // The tree's one list of start tags.
    pruvo_xml_spec::interp::treeexists::lemma_tree_exists(s0);
    let e = choose|e: pruvo_xml_spec::tree::RawElement| #[trigger] pruvo_xml_spec::tree::doc_tree(s0, e);
    pruvo_xml_spec::interp::treetags::lemma_tree_tags(s0, e);
    let (x1, i1, j1, f1, ts1) = choose|x1: Seq<u32>, i1: int, j1: int, f: nat, ts: Seq<Seq<u32>>|
        #![trigger doc_split_raw(t, x1, i1, j1), tags_at(dtd_text(t, x1), f), ts.len()]
        doc_split_raw(t, x1, i1, j1) && tag_element_t(ref_tags(tags_at(dtd_text(t, x1), f)))(t.subrange(i1, j1), ts)
            && pruvo_xml_spec::interp::treetags::nrel()(seq![pruvo_xml_spec::tree::RawNode::Element(e)], ts);
    let ec1 = ref_tags(tags_at(dtd_text(t, x1), f1));
    let d1 = choose|d: nat| #[trigger] pruvo_xml_spec::defaults::tag_element_t_at(ec1, d)(t.subrange(i1, j1), ts1);
    pruvo_xml_spec::interp::treetags::lemma_tl_tag_at(ec1, d1);
    pruvo_xml_spec::interp::split::lemma_doc_split_unique(t, xs, i, j, x1, i1, j1);
    let pf = fold_ms(ptag(sa, xs), ts1);
    assert(summ_ok(tp(pf, c0), oa, cc));
    // The document's summary, its depths as flags, joined with the tags'.
    assert(cv(c) == caps_of(b));
    crate::dtag::lemma_tp_summ(pd, od, c);
    pruvo_xml_spec::interp::measure::lemma_comb_summ(tp(pd, c0), tp(pf, c0), tsum(od, c0), oa, cc);
    let tot = join_o(tsum(od, c0), oa, cc);
    let q = tp(pt, c0);
    assert forall|m0: (nat, nat, nat)| #[trigger] comb(pd, pf)(m0) == pt(m0) by {
        lemma_tree_comb(t, xs, i, j, f1, ts1, m0);
    }
    crate::dtag::lemma_tp_same_pub(comb(pd, pf), pt, c0);
    assert forall|m: (nat, nat, nat)| #[trigger] comb(tp(pd, c0), tp(pf, c0))(m) <==> #[trigger] q(m) by {
        crate::dtag::lemma_tp_comb(pd, pf, c0, m);
    }
    pruvo_xml_spec::interp::measure::lemma_summ_ext(comb(tp(pd, c0), tp(pf, c0)), q, tot, cc);
    assert(caps_of(bz) == cc);
    assert forall|l: Limit| #[trigger] tree_exceeds(t, b, l) == flag(tot, c, l) by {
        pruvo_xml_spec::interp::measure::lemma_summ_over(q, tot, bz, l);
        if tree_exceeds(t, b, l) {
            let m = choose|m: (nat, nat, nat)| #[trigger] tree_measures(t, m) && over(l, m, b);
            assert(pt(m));
            assert(q(crate::dtag::thm(m, c0)));
            assert(over(l, crate::dtag::thm(m, c0), bz));
        }
        if exists|m: (nat, nat, nat)| #[trigger] q(m) && over(l, m, bz) {
            let m = choose|m: (nat, nat, nat)| #[trigger] q(m) && over(l, m, bz);
            let m0 = choose|m0: (nat, nat, nat)| #[trigger] pt(m0) && m == crate::dtag::thm(m0, c0);
            assert(tree_measures(t, m0) && over(l, m0, b));
        }
    }
}

/// The document's summary with its depths read as flags.
#[allow(clippy::manual_map)]
fn tsum_x(o: Sx, c0: u128) -> (r: Sx)
    ensures
        sv(r) == tsum(sv(o), c0 as nat),
{
    match o {
        None => None,
        Some(v) => Some((if v.0 >= c0 { 1 } else { 0 }, v.1, v.2)),
    }
}

/// **The flags of the tree's limits** from the document's summary `dm` and its tags' `acc`.
pub fn tree_flags(dm: Sx, acc: Sx, c: (u128, u128, u128)) -> (r: (bool, bool, bool))
    requires
        pruvo_xml_spec::interp::measure::caps_ok(c),
        c.0 >= 1,
        le_c(sv(dm), cv(c)),
        le_c(sv(acc), tcap(c)),
    ensures
        r.0 == flag(join_o(tsum(sv(dm), c.0 as nat), sv(acc), tcap(c)), c, Limit::EntityExpansionDepth),
        r.1 == flag(join_o(tsum(sv(dm), c.0 as nat), sv(acc), tcap(c)), c, Limit::EntityExpansionCount),
        r.2 == flag(join_o(tsum(sv(dm), c.0 as nat), sv(acc), tcap(c)), c, Limit::EntityExpansionSize),
{
    let tc: (u128, u128, u128) = (1, c.1, c.2);
    let d = tsum_x(dm, c.0);
    proof {
        assert(cv(tc) == tcap(c));
    }
    let tot = pruvo_xml_spec::interp::measure::join_sx(d, acc, tc);
    match tot {
        None => (false, false, false),
        Some(v) => (v.0 > 0, v.1 >= c.1, v.2 >= c.2),
    }
}

/// What the stage reads off the document: the constraints the default values' and the document
/// element's references meet, as the walks need them.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_tl_ctx(t: Seq<u32>, s: Skeleton, b: Budget, x: XState)
    requires
        skeleton_ok(t, s),
        wfc_pes_in_internal_subset()(sub_x(t, skel_subset(s))),
        xstate_ok(t, s, b, x),
        pruvo_xml_spec::interp::t4a::p_doc_ok(t),
    ensures
        ({
            let xs = sub_x(t, skel_subset(s));
            let rs = pruvo_xml_spec::params::dtd_roots(x.d.sa, xs);
            let el = t.subrange(s.body.el_start as int, s.body.el_end as int);
            &&& forall|k: int| 0 <= k < rs.len() ==> crate::dfltall::root_says(6, #[trigger] rs[k])
            &&& forall|ns: Seq<RefT>| #[trigger] pruvo_xml_spec::expansion::element_refs()(el, ns) ==> crate::norec::norec_all(x.o@, ns)
            &&& forall|ns: Seq<RefT>, n: Seq<u32>|
                #[trigger] pruvo_xml_spec::expansion::element_refs()(el, ns) && #[trigger] content_reach(x.o@, ns, n) ==> crate::nstree::rt_content(x.o@)(n)
        }),
{
    let xs = sub_x(t, skel_subset(s));
    let o = x.o@;
    let i = s.body.el_start as int;
    let j = s.body.el_end as int;
    let rs = pruvo_xml_spec::params::dtd_roots(x.d.sa, xs);
    let el = t.subrange(i, j);
    assert(crate::dtdb::rest_ok(t, s, b, o, &x.d) && crate::xresult::xgraph_ok(&x.d, o, &x.xg, x.bs@)) by {
        reveal(xstate_ok);
    }
    crate::xresult::lemma_split_ctx(t, s, b, o, &x.d);
    crate::oosa::lemma_unread_ctx(t, s, b, o, &x.d, &x.xg, x.bs@);
    reveal(pruvo_xml_spec::interp::entities::constraint);
    assert(pruvo_xml_spec::interp::entities::constraint(0)(t));
    assert forall|ns: Seq<RefT>| #[trigger] pruvo_xml_spec::expansion::element_refs()(el, ns) implies crate::norec::norec_all(o, ns)
        && crate::dfltall::roots_ok(6, rs, rs.len() as int) by {
        crate::splitok::lemma_parts_ok(0, t, xs, i, j, ns);
        reveal(crate::splitok::parser_ok);
    }
    pruvo_xml_spec::interp::refscan::lemma_element_refs_iff(el);
    let ns0 = choose|ns: Seq<RefT>| #[trigger] pruvo_xml_spec::expansion::element_refs()(el, ns);
    assert(pruvo_xml_spec::expansion::element_refs()(el, ns0));
    assert(crate::dfltall::roots_ok(6, rs, rs.len() as int));
    assert forall|k: int| 0 <= k < rs.len() implies crate::dfltall::root_says(6, #[trigger] rs[k]) by {
        crate::dfltmeas::lemma_roots_ok_at(6, rs, rs.len() as int, k);
    }
    assert forall|ns: Seq<RefT>, n: Seq<u32>|
        #[trigger] pruvo_xml_spec::expansion::element_refs()(el, ns) && #[trigger] content_reach(o, ns, n) implies crate::nstree::rt_content(o)(n) by {
        crate::oosb::lemma_rt_content(t, xs, i, j, ns, n);
    }
}

/// What `tree_limits_x` may cost on the document `t` with the skeleton `s` and the expansion stage's
/// state: the default values' roots, their table and its sums, and the document element's pass
/// (`dents::ds_cost`).
pub open spec fn tl_cost(t: Seq<u32>, s: Skeleton, x: XState) -> int {
    let o = x.o@;
    let d = x.d;
    let xg = x.xg;
    let tv = d.tv@;
    let rs = pruvo_xml_spec::params::dtd_roots(d.sa, sub_x(t, skel_subset(s)));
    let ro = xg.rts@;
    let lt = crate::dtree::lens(tv);
    let rr = crate::rgraph::rw(ro, ro.len() as int);
    let nv = xg.gn.names.v@.len() as nat;
    400 * o.len() + crate::dvtab::dt_cost(
        o.len(),
        rs.len(),
        crate::theorems::roots_with_refs(rs, rs.len() as int),
        crate::dfltmeas::dmeas_bound(d.ge.gnm@.len() as nat, lt, tv.len(), rr, o.len() as int),
        crate::sortnames::clog(lt),
    ) + 4 * rs.len() + 8 * o.len() + crate::dents::ds_cost(
        crate::dwalk::dw_rate(crate::oosb::len_cap(t, &d) + 2, crate::oosb::grp_cap(t, s, o, &d), nv),
        crate::sortnames::clog(nv) as int,
        el_len(s),
        ro.len() as int,
        rr,
    ) + 4
}

/// The length of the skeleton's document element.
pub open spec fn el_len(s: Skeleton) -> int {
    if s.body.el_start <= s.body.el_end {
        s.body.el_end - s.body.el_start
    } else {
        0
    }
}

/// `tl_cost` is not negative.
pub proof fn lemma_tl_cost_nonneg(t: Seq<u32>, s: Skeleton, x: XState)
    ensures
        tl_cost(t, s, x) >= 0,
{
    let o = x.o@;
    let d = x.d;
    let tv = d.tv@;
    let rs = pruvo_xml_spec::params::dtd_roots(d.sa, sub_x(t, skel_subset(s)));
    let ro = x.xg.rts@;
    let lt = crate::dtree::lens(tv);
    let rr = crate::rgraph::rw(ro, ro.len() as int);
    let nv = x.xg.gn.names.v@.len() as nat;
    crate::dfltall::lemma_rw_nonneg(ro, ro.len() as int);
    let ub = crate::dfltmeas::dmeas_bound(d.ge.gnm@.len() as nat, lt, tv.len(), rr, o.len() as int);
    let cl = crate::sortnames::clog(lt);
    assert((20 * cl + 1128) * rr >= 0 && 2 * (cl + 1) * (5 * o.len()) >= 0) by (nonlinear_arith)
        requires
            rr >= 0,
    ;
    assert(ub >= 0);
    let dn = crate::theorems::roots_with_refs(rs, rs.len() as int);
    assert(dn * ub >= 0) by (nonlinear_arith)
        requires
            ub >= 0,
    ;
    assert((10 * (cl + 1) + 204) * o.len() >= 0) by (nonlinear_arith);
    let rate = crate::dwalk::dw_rate(crate::oosb::len_cap(t, &d) + 2, crate::oosb::grp_cap(t, s, o, &d), nv);
    let lg = crate::sortnames::clog(nv) as int;
    let el = el_len(s);
    let n = ro.len() as int;
    assert((lg + 1) * (5 * el) >= 0 && rate * el >= 0) by (nonlinear_arith)
        requires
            lg >= 0,
            el >= 0,
    ;
    assert(2 * n * (9 * (rate + 42) + 3) >= 0 && 2 * (rate + 42) * rr >= 0) by (nonlinear_arith)
        requires
            n >= 0,
            rr >= 0,
    ;
}

/// **Whether the measures of the tree of the document `s0` exceed each limit of the budget `b`**
/// (`outcome::tree_exceeds`: depth, count, size), on `t = le_norm(s0)` with the skeleton `s` and
/// the expansion stage's state `x`, for a document that passes every rule before them.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub fn tree_limits_x(t: &[u32], s: &Skeleton, b: Budget, x: &XState, Ghost(s0): Ghost<Seq<u32>>) -> (r: ((bool, bool, bool), Ghost<nat>))
    requires
        t@ == pruvo_xml_spec::normalize::le_norm(s0),
        skeleton_ok(t@, *s),
        wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
        xstate_ok(t@, *s, b, *x),
        pruvo_xml_spec::interp::t4a::p_doc_ok(t@),
        !pruvo_xml_spec::tree::out_of_scope_unread(s0),
    ensures
        r.0.0 == tree_exceeds(t@, b, Limit::EntityExpansionDepth),
        r.0.1 == tree_exceeds(t@, b, Limit::EntityExpansionCount),
        r.0.2 == tree_exceeds(t@, b, Limit::EntityExpansionSize),
        r.1@ <= tl_cost(t@, *s, *x),
{
    hide(xstate_ok);
    hide(crate::rgraph::path_ctx);
    hide(crate::dtdb::rest_ok);
    hide(crate::xresult::xgraph_ok);
    hide(pruvo_xml_spec::params::dtd_read_b);
    hide(crate::dfltchecks::tree_at);
    hide(crate::getab::ge_ok);
    hide(crate::getab::ge_ok_s);
    hide(crate::gepos::gpos_ok);
    hide(crate::gerts::rt_ok);
    hide(content_reach);
    hide(crate::oosbtab::groups_sorted);
    hide(crate::firstdef::in_groups);
    hide(pruvo_xml_spec::params::dtd_roots);
    hide(skeleton_ok);
    hide(tree_exceeds);
    hide(crate::dvtab::entry_ok);
    hide(crate::dents::ds_cost);
    hide(crate::dvtab::dt_cost);
    hide(crate::dfltmeas::dmeas_bound);
    hide(crate::theorems::roots_with_refs);
    proof {
        reveal(crate::xresult::xroots_ok);
    }
    let o = x.o.as_slice();
    let d = &x.d;
    let xg = &x.xg;
    let ghost bs = x.bs@;
    let ghost xs = sub_x(t@, skel_subset(*s));
    let ghost lim = budget_lim(b);
    let ghost tv = d.tv@;
    let ghost k = crate::oosb::grp_cap(t@, *s, o@, d);
    let ghost l = crate::oosb::len_cap(t@, d) + 2;
    let ghost i = s.body.el_start;
    let ghost j = s.body.el_end;
    proof {
        reveal(xstate_ok);
        crate::oosa::lemma_unread_ctx(t@, *s, b, o@, d, xg, bs);
        crate::xresult::lemma_split_ctx(t@, *s, b, o@, d);
        crate::oosb::lemma_body(t@, *s);
        crate::oosb::lemma_b_ctx(t@, *s, b, o@, d, xg, bs);
        lemma_tl_ctx(t@, *s, b, *x);
    }
    let c: (u128, u128, u128) = (b.max_depth as u128 + 1, b.max_count as u128 + 1, b.max_size as u128 + 1);
    let ghost c0: nat = 0;
    proof {
        crate::atroots::lemma_droots(xg.dss@, xg.des@, o@, d.sa, lim, xs);
    }
    let (ss, es) = (&xg.dss, &xg.des);
    let (groups, sums, Ghost(c1)) = crate::dvtab::dflt_table(
        o,
        ss.as_slice(),
        es.as_slice(),
        &d.tr,
        &d.ge,
        d.tr.gids.as_slice(),
        d.gend.as_slice(),
        c,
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
    let (ge, Ghost(c2)) = crate::oosb::group_types(groups.as_slice());
    proof {
        assert forall|i2: int, x2: int| 0 <= i2 < groups@.len() && 0 <= x2 < groups@[i2].atts@.len() implies (#[trigger] groups@[i2].atts@[x2]).end
            < sums@.len() && le_c(sv(sums@[groups@[i2].atts@[x2].end as int]), cv(c)) by {
            reveal(crate::dvtab::entry_ok);
            assert(crate::dvtab::entry_ok(o@, d.sa, xs, sums@, c, crate::firstdef::gname(o@, groups@[i2]), groups@[i2].atts@[x2]));
        }
    }
    let (tots, Ghost(c3)) = crate::dtag::group_totals(groups.as_slice(), sums.as_slice(), c);
    proof {
        assert(walk_base(o@, groups@, ge@, tots@, sums@, c, d.sa, xs, k, &xg.gn.names, xg.gn.ids@, &d.ge, o@, bs)) by {
            assert(groups@.len() <= ss@.len());
            assert forall|i2: int| 0 <= i2 < groups@.len() implies (#[trigger] groups@[i2]).atts@.len() <= k by {}
        }
        assert(crate::skeleton::body_ok(t@, s.body)) by {
            reveal(skeleton_ok);
        }
        assert(crate::rgraph::path_ctx(&xg.gr, xg.rts@, &d.ge, o@, bs));
        assert(crate::rgraph::esum(xg.gr.adj@, xg.gr.adj@.len() as int) <= 2 * crate::rgraph::rw(xg.rts@, xg.rts@.len() as int));
        assert(forall|jj: int| 0 <= jj < xg.rts@.len() && #[trigger] xg.rts@[jj] is Some ==> xg.rts@[jj]->Some_0@.len() + 9 <= l);
        assert(t@.len() <= l);
    }
    let (acc, Ghost(c4)) = crate::dents::doc_summ(
        t,
        &s.body,
        &xg.gr,
        xg.rts.as_slice(),
        o,
        groups.as_slice(),
        ge.as_slice(),
        tots.as_slice(),
        sums.as_slice(),
        c,
        &xg.gn.names,
        xg.gn.ids.as_slice(),
        &d.ge,
        xg.roots.as_slice(),
        xg.spans.as_slice(),
        xg.rs.as_slice(),
        Ghost(xg.rns@),
        Ghost(d.sa),
        Ghost(xs),
        Ghost(k),
        Ghost(l),
        Ghost(o@),
        Ghost(bs),
    );
    let fl = tree_flags(x.dm, acc, c);
    proof {
        assert(caps_x(b, c));
        assert(cv(c) == caps_of(b));
        lemma_tree_flags(s0, t@, b, xs, i as int, j as int, c, sv(x.dm), sv(acc));
        assert(tree_exceeds(t@, b, Limit::EntityExpansionDepth) == fl.0);
        assert(tree_exceeds(t@, b, Limit::EntityExpansionCount) == fl.1);
        assert(tree_exceeds(t@, b, Limit::EntityExpansionSize) == fl.2);
        assert(c0 <= 400 * o@.len() + 1);
        assert(groups@.len() <= ss@.len());
        assert(c2 <= 2 * ss@.len() + 1);
        assert(c3 <= 8 * o@.len() + 2 * ss@.len() + 1);
        reveal(crate::dents::ds_cost);
    }
    (fl, Ghost(c0 + c1 + c2 + c3 + c4 + 1))
}

} // verus!
