//! The outcome of expansion (decision 0018, step 5): [1] `document` is the skeleton's; the budgeted
//! reading of the internal subset decides first when it fails or meets a limit (`dtdb`); then the
//! first of the eight constraints the document breaks (`xresult::first_broken`); then the first
//! limit its expansions exceed (`docmeas::doc_limits`, over the measures of the document element
//! and of the default values). Proven to be `expansion::spec_expansion_result`.

#[cfg(verus_only)]
use crate::declchecks::RawGraph;
#[cfg(verus_only)]
use crate::dfltall::roots_ok;
use crate::dfltmeas::dmeas_all;
use crate::docmeas::{doc_limits, elem_meas};
#[cfg(verus_only)]
use crate::docroots::lemma_element_refs_unique;
use crate::dtdb::DtdRest;
use crate::dtdb::dtd_b_state;
#[cfg(verus_only)]
use crate::dtdb::{dtdb_cost, rest_ok};
#[cfg(verus_only)]
use crate::entexempt::lemma_skel_parts;
#[cfg(verus_only)]
use crate::rgraph::path_ctx;
use crate::rtitems::text_legal_vec;
use crate::skeleton::Skeleton;
#[cfg(verus_only)]
use crate::skeleton::{skel_subset, skeleton_ok, sub_x};
#[cfg(verus_only)]
use crate::splitok::lemma_parts_ok;
#[cfg(verus_only)]
use crate::theorems::tree_sum;
use crate::xresult::XGraph;
use crate::xresult::first_broken;
#[cfg(verus_only)]
use crate::xresult::{broken_cost, xgraph_ok};
#[cfg(verus_only)]
use pruvo_xml_spec::document::p_document;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::wfc_pes_in_internal_subset;
use pruvo_xml_spec::expansion::{Budget, ExpansionResult};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{
    budget_lim, doc_split_raw, dtd_fails, dtd_limit, element_refs, exceeds, spec_expansion_result,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::{constraint, constraint_rule, dflt_upto, lim_of};
use pruvo_xml_spec::interp::measure::Sx;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::measure::{caps_of, caps_ok, cv, le_c, summ_ok, sv};
use pruvo_xml_spec::interp::params::ReadBX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::params::rbx_view;
use pruvo_xml_spec::interp::refscan::RefT;
use pruvo_xml_spec::model::Limit;
#[cfg(verus_only)]
use pruvo_xml_spec::params::{ReadB, doc_standalone, dtd_read_b, dtd_roots, dtd_text};
use pruvo_xml_spec::rules::Rule;
use vstd::prelude::*;

verus! {

/// The outcome of expansion after [1] `document` and a budgeted reading that succeeds: the first
/// of the eight constraints the document breaks, else the first limit its measures exceed.
pub open spec fn after_reading(t: Seq<u32>, b: Budget) -> ExpansionResult {
    if !constraint(0)(t) {
        ExpansionResult::NotWellFormed(constraint_rule(0))
    } else if !constraint(1)(t) {
        ExpansionResult::NotWellFormed(constraint_rule(1))
    } else if !constraint(2)(t) {
        ExpansionResult::NotWellFormed(constraint_rule(2))
    } else if !constraint(3)(t) {
        ExpansionResult::NotWellFormed(constraint_rule(3))
    } else if !constraint(4)(t) {
        ExpansionResult::NotWellFormed(constraint_rule(4))
    } else if !constraint(5)(t) {
        ExpansionResult::NotWellFormed(constraint_rule(5))
    } else if !constraint(6)(t) {
        ExpansionResult::NotWellFormed(constraint_rule(6))
    } else if !constraint(7)(t) {
        ExpansionResult::NotWellFormed(constraint_rule(7))
    } else if exceeds(t, b, Limit::EntityExpansionDepth) {
        ExpansionResult::ResourceLimit(Limit::EntityExpansionDepth)
    } else if exceeds(t, b, Limit::EntityExpansionCount) {
        ExpansionResult::ResourceLimit(Limit::EntityExpansionCount)
    } else if exceeds(t, b, Limit::EntityExpansionSize) {
        ExpansionResult::ResourceLimit(Limit::EntityExpansionSize)
    } else {
        ExpansionResult::WithinBudget
    }
}

/// A document whose budgeted reading neither fails nor meets a limit has the outcome
/// `after_reading`.
proof fn lemma_after_reading(t: Seq<u32>, b: Budget)
    requires
        p_document()(t),
        forall|rule: Rule| !#[trigger] dtd_fails(t, b, rule),
        forall|l: Limit| !#[trigger] dtd_limit(t, b, l),
    ensures
        spec_expansion_result(t, b) == after_reading(t, b),
{
    reveal(constraint);
    assert(!dtd_fails(t, b, Rule::WfcNoRecursion));
    assert(!dtd_fails(t, b, Rule::WfcPeBetweenDeclarations));
    assert(!dtd_fails(t, b, Rule::WfcPEsInInternalSubset));
    assert(!dtd_limit(t, b, Limit::EntityExpansionDepth));
    assert(!dtd_limit(t, b, Limit::EntityExpansionCount));
    assert(!dtd_limit(t, b, Limit::EntityExpansionSize));
}

/// The outcome when the constraint `w` is the first broken.
proof fn lemma_broken_outcome(t: Seq<u32>, b: Budget, w: int)
    requires
        p_document()(t),
        forall|rule: Rule| !#[trigger] dtd_fails(t, b, rule),
        forall|l: Limit| !#[trigger] dtd_limit(t, b, l),
        0 <= w < 8,
        forall|v: int| 0 <= v < w ==> #[trigger] constraint(v)(t),
        !constraint(w)(t),
    ensures
        spec_expansion_result(t, b) == ExpansionResult::NotWellFormed(constraint_rule(w)),
{
    lemma_after_reading(t, b);
}

/// The outcome when no constraint is broken: the first limit exceeded, if any.
proof fn lemma_limits_outcome(t: Seq<u32>, b: Budget, fl: (bool, bool, bool))
    requires
        p_document()(t),
        forall|rule: Rule| !#[trigger] dtd_fails(t, b, rule),
        forall|l: Limit| !#[trigger] dtd_limit(t, b, l),
        forall|v: int| 0 <= v < 8 ==> #[trigger] constraint(v)(t),
        forall|l: Limit| #[trigger] lim_of(fl, l) == exceeds(t, b, l),
    ensures
        spec_expansion_result(t, b) == if fl.0 {
            ExpansionResult::ResourceLimit(Limit::EntityExpansionDepth)
        } else if fl.1 {
            ExpansionResult::ResourceLimit(Limit::EntityExpansionCount)
        } else if fl.2 {
            ExpansionResult::ResourceLimit(Limit::EntityExpansionSize)
        } else {
            ExpansionResult::WithinBudget
        },
{
    lemma_after_reading(t, b);
    assert(constraint(0)(t) && constraint(1)(t) && constraint(2)(t) && constraint(3)(t));
    assert(constraint(4)(t) && constraint(5)(t) && constraint(6)(t) && constraint(7)(t));
    assert(lim_of(fl, Limit::EntityExpansionDepth) == exceeds(t, b, Limit::EntityExpansionDepth));
    assert(lim_of(fl, Limit::EntityExpansionCount) == exceeds(t, b, Limit::EntityExpansionCount));
    assert(lim_of(fl, Limit::EntityExpansionSize) == exceeds(t, b, Limit::EntityExpansionSize));
}

/// The rule that names the constraint `w`.
fn rule_at(w: u8) -> (r: Rule)
    requires
        w < 8,
    ensures
        r == constraint_rule(w as int),
{
    if w == 0 {
        Rule::WfcNoRecursion
    } else if w == 1 {
        Rule::WfcLegalCharacter
    } else if w == 2 {
        Rule::P43Content
    } else if w == 3 {
        Rule::WfcNoLtInAttributeValues
    } else if w == 4 {
        Rule::P10AttValue
    } else if w == 5 {
        Rule::WfcEntityDeclared
    } else if w == 6 {
        Rule::WfcParsedEntity
    } else {
        Rule::WfcNoExternalEntityReferences
    }
}

/// The cost of `limits_of`: the measures of the document element and of the default values.
pub open spec fn limits_cost(t: Seq<u32>, s: Skeleton, o: Seq<u32>, d: &DtdRest, xg: &XGraph) -> int {
    let rts = xg.rts@;
    let el = s.body.el_end - s.body.el_start;
    3 * el + 2 + crate::measures::mr_cost(
        rts.len() as int,
        crate::rgraph::rw(rts, rts.len() as int),
        el,
        crate::sortnames::clog(xg.gn.names.v@.len() as nat) as int,
    ) + dflt_meas_cost(t, s, o, d, xg) + 1
}

/// At the document's one split, the spec's constraints and limits read the DTD as read `o`.
#[verifier::spinoff_prover]
proof fn lemma_limits_ctx(t: Seq<u32>, s: Skeleton, b: Budget, o: Seq<u32>, d: &DtdRest)
    requires
        skeleton_ok(t, s),
        wfc_pes_in_internal_subset()(sub_x(t, skel_subset(s))),
        rest_ok(t, s, b, o, d),
    ensures
        doc_split_raw(t, sub_x(t, skel_subset(s)), s.body.el_start as int, s.body.el_end as int),
        dtd_text(t, sub_x(t, skel_subset(s))) == o,
        d.sa == doc_standalone(t),
{
    hide(dtd_read_b);
    hide(crate::gepos::gpos_ok);
    lemma_skel_parts(t, s);
    assert(doc_split_raw(t, sub_x(t, skel_subset(s)), s.body.el_start as int, s.body.el_end as int));
}

/// The cost of `dflt_meas_of`.
pub open spec fn dflt_meas_cost(t: Seq<u32>, s: Skeleton, o: Seq<u32>, d: &DtdRest, xg: &XGraph) -> int {
    let tv = d.tv@;
    let rts = xg.rts@;
    let rs = dtd_roots(d.sa, sub_x(t, skel_subset(s)));
    403 * o.len() + 4 * rs.len() + 4 + crate::theorems::roots_with_refs(rs, rs.len() as int) * crate::dfltmeas::dmeas_bound(
        d.ge.gnm@.len() as nat,
        crate::dtree::lens(tv),
        tv.len(),
        crate::rgraph::rw(rts, rts.len() as int),
        o.len() as int,
    )
}

/// The summary of the default values' measures (`dfltmeas::dmeas_all`), none when No Recursion
/// fails on a default value's references.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
// `t`, `s` and `xg` are read only by the proof, which normal builds erase.
#[allow(unused_variables, clippy::too_many_arguments)]
pub fn dflt_meas_of(t: &[u32], s: &Skeleton, Ghost(b): Ghost<Budget>, o: &[u32], d: &DtdRest, xg: &XGraph, Ghost(bs): Ghost<Seq<int>>, c: (u128, u128, u128)) -> (r: (
    Option<Sx>,
    Ghost<nat>,
))
    requires
        rest_ok(t@, *s, b, o@, d),
        xgraph_ok(d, o@, xg, bs),
        crate::xresult::xroots_ok(t@, *s, d, xg),
        caps_ok(c),
    ensures
        r.0 is None ==> !roots_ok(6, dtd_roots(d.sa, sub_x(t@, skel_subset(*s))), dtd_roots(d.sa, sub_x(t@, skel_subset(*s))).len() as int),
        r.0 matches Some(x) ==> summ_ok(
            dflt_upto(dtd_roots(d.sa, sub_x(t@, skel_subset(*s))), dtd_roots(d.sa, sub_x(t@, skel_subset(*s))).len() as int),
            sv(x),
            cv(c),
        ) && le_c(sv(x), cv(c)),
        r.1@ <= dflt_meas_cost(t@, *s, o@, d, xg),
{
    hide(dtd_read_b);
    hide(crate::gepos::gpos_ok);
    hide(roots_ok);
    hide(summ_ok);
    hide(dflt_upto);
    hide(crate::theorems::roots_with_refs);
    hide(crate::dfltmeas::dmeas_bound);
    let ghost xs = sub_x(t@, skel_subset(*s));
    let ghost lim = budget_lim(b);
    proof {
        reveal(path_ctx);
        reveal(crate::gepos::gpos_ok);
    }
    let ghost c0: nat = 0;
    proof {
        reveal(crate::xresult::xroots_ok);
        crate::atroots::lemma_droots(xg.dss@, xg.des@, o@, d.sa, lim, xs);
    }
    let (ss, es) = (&xg.dss, &xg.des);
    let (sd, Ghost(c1)) = dmeas_all(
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
        d.tv,
    );
    proof {
        reveal(crate::theorems::roots_with_refs);
        reveal(crate::dfltmeas::dmeas_bound);
    }
    (sd, Ghost(c0 + c1 + 1))
}

/// **The limits of `b` the expansions of the document `t` exceed** (`r.0`, depth, count and size),
/// once the budgeted reading has succeeded with the DTD as read `o`, the measures `um` and the
/// tables `d`, and No Recursion holds: the measures of the document element over the graph `xg`
/// (`docmeas::elem_meas`) and of the default values (`dfltmeas::dmeas_all`), which exist without a
/// cycle, combined with the reading's (`docmeas::doc_limits`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
pub fn limits_of(
    t: &[u32],
    s: &Skeleton,
    b: Budget,
    o: &[u32],
    um: (u64, u64, u64),
    d: &DtdRest,
    xg: &XGraph,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(ns): Ghost<Seq<RefT>>,
) -> (r: ((bool, bool, bool), Sx, Ghost<nat>))
    requires
        skeleton_ok(t@, *s),
        wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
        rest_ok(t@, *s, b, o@, d),
        dtd_read_b(doc_standalone(t@), budget_lim(b), sub_x(t@, skel_subset(*s))) matches ReadB::Ok(_, _, u2) && u2
            == pruvo_xml_spec::interp::params::mv(um),
        xgraph_ok(d, o@, xg, bs),
        crate::xresult::xroots_ok(t@, *s, d, xg),
        element_refs()(t@.subrange(s.body.el_start as int, s.body.el_end as int), ns),
        constraint(0)(t@),
    ensures
        forall|l: Limit| #[trigger] lim_of(r.0, l) == exceeds(t@, b, l),
        summ_ok(|m: (nat, nat, nat)| pruvo_xml_spec::expansion::doc_measures(t@, m), sv(r.1), caps_of(b)),
        le_c(sv(r.1), caps_of(b)),
        r.2@ <= limits_cost(t@, *s, o@, d, xg),
{
    hide(dtd_read_b);
    hide(rest_ok);
    hide(dflt_meas_cost);
    hide(crate::measures::mr_cost);
    let ghost xs = sub_x(t@, skel_subset(*s));
    let i = s.body.el_start;
    let j = s.body.el_end;
    let c: (u128, u128, u128) = (b.max_depth as u128 + 1, b.max_count as u128 + 1, b.max_size as u128 + 1);
    proof {
        lemma_skel_parts(t@, *s);
        reveal(xgraph_ok);
        reveal(crate::xresult::xroots_ok);
    }
    let (se, Ghost(ns3), Ghost(c2)) = elem_meas(
        t,
        i,
        j,
        &xg.spans,
        xg.rs.as_slice(),
        xg.roots.as_slice(),
        &xg.gr,
        xg.rts.as_slice(),
        &xg.gn.names,
        xg.gn.ids.as_slice(),
        &d.ge,
        c,
        Ghost(o@),
        Ghost(bs),
    );
    let (sd, Ghost(c3)) = dflt_meas_of(t, s, Ghost(b), o, d, xg, Ghost(bs), c);
    proof {
        lemma_element_refs_unique(t@.subrange(i as int, j as int), ns, ns3);
        lemma_limits_ctx(t@, *s, b, o@, d);
        lemma_parts_ok(0, t@, xs, i as int, j as int, ns);
        reveal(crate::measures::mr_cost);
        reveal(dflt_meas_cost);
    }
    match (se, sd) {
        (Some(se), Some(sd)) => {
            let (fl, dm) = doc_limits(um, sd, se, b, Ghost(t@), Ghost(xs), Ghost(i as int), Ghost(j as int), Ghost(ns));
            (fl, dm, Ghost(c2 + c3 + 1))
        },
        _ => {
            proof {
                assert(false);
            }
            ((false, false, false), None, Ghost(0nat))
        },
    }
}

/// `limits_cost` is not negative.
/// `lemma_limits_cost_nonneg`, for the stages of other modules.
pub proof fn lemma_limits_cost_nonneg_pub(t: Seq<u32>, s: Skeleton, o: Seq<u32>, d: &DtdRest, xg: &XGraph)
    requires
        s.body.el_start <= s.body.el_end,
    ensures
        limits_cost(t, s, o, d, xg) >= 0,
{
    lemma_limits_cost_nonneg(t, s, o, d, xg);
}

proof fn lemma_limits_cost_nonneg(t: Seq<u32>, s: Skeleton, o: Seq<u32>, d: &DtdRest, xg: &XGraph)
    requires
        s.body.el_start <= s.body.el_end,
    ensures
        limits_cost(t, s, o, d, xg) >= 0,
{
    let tv = d.tv@;
    let rts = xg.rts@;
    let rs = dtd_roots(d.sa, sub_x(t, skel_subset(s)));
    let rr = crate::theorems::roots_with_refs(rs, rs.len() as int);
    let db = crate::dfltmeas::dmeas_bound(
        d.ge.gnm@.len() as nat,
        crate::dtree::lens(tv),
        tv.len(),
        crate::rgraph::rw(rts, rts.len() as int),
        o.len() as int,
    );
    let lg = crate::sortnames::clog(crate::dtree::lens(tv));
    let w = crate::rgraph::rw(rts, rts.len() as int);
    crate::dfltall::lemma_rw_nonneg(rts, rts.len() as int);
    assert((20 * lg + 1128) * w >= 0) by (nonlinear_arith)
        requires
            lg >= 0,
            w >= 0,
    ;
    assert(2 * (lg + 1) * (5 * o.len()) >= 0) by (nonlinear_arith)
        requires
            lg >= 0,
    ;
    assert(db >= 0);
    assert(rr * db >= 0) by (nonlinear_arith)
        requires
            rr >= 0,
            db >= 0,
    ;
    let el = s.body.el_end - s.body.el_start;
    let lg2 = crate::sortnames::clog(xg.gn.names.v@.len() as nat);
    assert(2 * (lg2 + 1) * (5 * el) >= 0 && (108 + 10 * (lg2 + 1)) * w >= 0) by (nonlinear_arith)
        requires
            lg2 >= 0,
            w >= 0,
            el >= 0,
    ;
}

/// The cost of `expansion_result` once the reading has succeeded with the DTD as read `o`, the
/// tables `d` and the graphs `xg` and `rg`: the reading, the eight constraints, the limits.
pub open spec fn xr_cost(t: Seq<u32>, s: Skeleton, b: Budget, o: Seq<u32>, d: &DtdRest, xg: &XGraph, rg: &RawGraph) -> int {
    dtdb_cost(t, s, b) + 414 * o.len() + 882 + broken_cost(t, s, o, d, xg, rg) + limits_cost(t, s, o, d, xg) + 1
}

/// The state the expansion stage leaves for the checks after it: the DTD as read `o`, the tables of
/// the budgeted reading `d`, and the reference graph `xg` with the split `bs` of `o`.
pub struct XState {
    pub o: Vec<u32>,
    pub d: DtdRest,
    pub xg: XGraph,
    pub bs: Ghost<Seq<int>>,
    /// The summary of the document's measures (`expansion::doc_measures`), capped by the budget.
    pub dm: Sx,
}

/// What the expansion stage's state says of the document `t` with the skeleton `s` and budget `b`.
pub open spec fn xstate_ok(t: Seq<u32>, s: Skeleton, b: Budget, x: XState) -> bool {
    &&& rest_ok(t, s, b, x.o@, &x.d)
    &&& xgraph_ok(&x.d, x.o@, &x.xg, x.bs@)
    &&& crate::xresult::xroots_ok(t, s, &x.d, &x.xg)
    &&& summ_ok(|m: (nat, nat, nat)| pruvo_xml_spec::expansion::doc_measures(t, m), sv(x.dm), caps_of(b))
    &&& le_c(sv(x.dm), caps_of(b))
}

/// **The outcome of expansion of the document `t` with the skeleton `s` and the budget `b`**
/// (`expansion::spec_expansion_result`), when its internal subset meets WFC PEs in Internal Subset
/// (the spec rejects the document before expansion otherwise): the budgeted reading's first event
/// (`dtdb::dtd_b_state`), then the first broken constraint (`xresult::first_broken`, with Legal
/// Character on the DTD as read checked in place, `rtitems::text_legal_vec`), then the limits
/// exceeded (`limits_of`). `pre` is what an earlier reading of the subset left, as in
/// `dtdb::dtd_b_state`.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
#[allow(unused_variables)]
pub fn expansion_state(t: &[u32], s: &Skeleton, b: Budget, pre: Option<crate::bind::BindOut>) -> (r: (ExpansionResult, Option<XState>, Ghost<nat>))
    requires
        skeleton_ok(t@, *s),
        wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
        crate::dtree::size_ok(tree_sum(sub_x(t@, skel_subset(*s)), true), tree_sum(sub_x(t@, skel_subset(*s)), false)),
        pre matches Some(p) ==> crate::bind::bout_ok(&p, doc_standalone(t@), sub_x(t@, skel_subset(*s))),
    ensures
        r.0 == spec_expansion_result(t@, b),
        r.2@ <= crate::xcost::xr_bound(t@, *s, b),
        r.0 is WithinBudget ==> r.1 is Some,
        r.1 matches Some(x) ==> xstate_ok(t@, *s, b, x),
{
    hide(spec_expansion_result);
    hide(dtd_read_b);
    hide(xstate_ok);
    hide(rest_ok);
    hide(xgraph_ok);
    hide(broken_cost);
    hide(dtdb_cost);
    hide(limits_cost);
    hide(xr_cost);
    let (e, rb, d, Ghost(c0)) = dtd_b_state(t, s, b, pre);
    if let Some(e) = e {
        proof {
            crate::xcost::lemma_dtdb_bound(t@, *s, b);
        }
        return (e, None, Ghost(c0 + 1));
    }
    let (mut o, um) = match rb {
        ReadBX::Ok(o, _, um) => (o, um),
        _ => {
            proof {
                assert(false);
            }
            return (ExpansionResult::WithinBudget, None, Ghost(0nat));
        },
    };
    proof {
        lemma_skel_parts(t@, *s);
    }
    let (lo, Ghost(cl)) = text_legal_vec(&mut o);
    let (w, xg, Ghost(bs), Ghost(rg), Ghost(ns), Ghost(c1), Ghost(xw)) = first_broken(t, s, Ghost(b), o.as_slice(), &d, lo);
    if w < 8 {
        let rule = rule_at(w);
        proof {
            lemma_broken_outcome(t@, b, w as int);
            lemma_limits_cost_nonneg(t@, *s, o@, &d, &xg);
            reveal(xr_cost);
            assert(xr_cost(t@, *s, b, o@, &d, &xg, &rg) >= c0 + cl + c1 + 1);
            assert(crate::declchecks::raw_graph_ok(&d.tr, &rg, xw.0, xw.1, d.ge.gnm@, d.tv@));
            crate::xcost::lemma_xr_bound(t@, *s, b, o@, &d, &xg, bs, &rg);
        }
        return (ExpansionResult::NotWellFormed(rule), None, Ghost(c0 + cl + c1 + 1));
    }
    let (fl, dm, Ghost(c2)) = limits_of(t, s, b, o.as_slice(), um, &d, &xg, Ghost(bs), Ghost(ns));
    let r = if fl.0 {
        ExpansionResult::ResourceLimit(Limit::EntityExpansionDepth)
    } else if fl.1 {
        ExpansionResult::ResourceLimit(Limit::EntityExpansionCount)
    } else if fl.2 {
        ExpansionResult::ResourceLimit(Limit::EntityExpansionSize)
    } else {
        ExpansionResult::WithinBudget
    };
    proof {
        lemma_limits_outcome(t@, b, fl);
        reveal(xr_cost);
        assert(xr_cost(t@, *s, b, o@, &d, &xg, &rg) >= c0 + cl + c1 + c2 + 1);
        assert(crate::declchecks::raw_graph_ok(&d.tr, &rg, xw.0, xw.1, d.ge.gnm@, d.tv@));
        crate::xcost::lemma_xr_bound(t@, *s, b, o@, &d, &xg, bs, &rg);
    }
    let st = XState { o, d, xg, bs: Ghost(bs), dm };
    proof {
        assert(xstate_ok(t@, *s, b, st)) by {
            reveal(xstate_ok);
        }
    }
    (r, Some(st), Ghost(c0 + cl + c1 + c2 + 1))
}


/// **The outcome of expansion** alone (`expansion_state` without its state).
pub fn expansion_result(t: &[u32], s: &Skeleton, b: Budget) -> (r: (ExpansionResult, Ghost<nat>))
    requires
        skeleton_ok(t@, *s),
        wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
        crate::dtree::size_ok(tree_sum(sub_x(t@, skel_subset(*s)), true), tree_sum(sub_x(t@, skel_subset(*s)), false)),
    ensures
        r.0 == spec_expansion_result(t@, b),
        r.1@ <= crate::xcost::xr_bound(t@, *s, b),
{
    let (e, _st, c) = expansion_state(t, s, b, None);
    (e, c)
}

} // verus!
