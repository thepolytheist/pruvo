//! The parser's cascade of checks in the order of `outcome::spec_document_result` (decision 0018,
//! sections 1 and 3): rule [1] and the skeleton (`document`), Check A (`check`, `kindwalk`), the DTD
//! as read and expansion (`xoutcome`), and Check B (`rtetm`, `nsoos`), through
//! `OUT-OF-SCOPE-UNREAD-ENTITY` (`upto_oos_x`), then the tree's depth, count and size limits
//! (`tlimits`, `upto_limits_x`). The first rule broken, or limit exceeded, is the outcome; when none
//! is, the skeleton and the expansion stage's state are handed on to the stages after.

use crate::check::{entity_declared_result, subset_result, type_match_result, unique_att_result};
use crate::document::rec_document;
use crate::kindwalk::kind_results;
use crate::skeleton::Skeleton;
#[cfg(verus_only)]
use crate::skeleton::{skel_subset, skeleton_ok, sub_x};
#[cfg(verus_only)]
use crate::theorems::tree_sum;
#[cfg(verus_only)]
use crate::xoutcome::xstate_ok;
use crate::xoutcome::{XState, expansion_state};
#[cfg(verus_only)]
use pruvo_xml_spec::document::p_document;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::spec_int_subset_result;
#[cfg(verus_only)]
use pruvo_xml_spec::element::{wfc_element_type_match, wfc_unique_att_spec};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{
    wfc_entity_declared, wfc_no_external_entity_references, wfc_no_lt_in_attribute_values,
    wfc_parsed_entity,
};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::spec_expansion_result;
use pruvo_xml_spec::expansion::{Budget, ExpansionResult};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::{cat, star};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::t4a::p_doc_ok;
use pruvo_xml_spec::model::Limit;
#[cfg(verus_only)]
use pruvo_xml_spec::model::Outcome;
#[cfg(verus_only)]
use pruvo_xml_spec::normalize::le_norm;
#[cfg(verus_only)]
use pruvo_xml_spec::outcome::{ns_ncnames, ns_qnames, spec_document_result, subset_of};
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::{p_misc, p_prolog};
use pruvo_xml_spec::rules::Rule;
use pruvo_xml_spec::rules::WfResult;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{entities_element_type_match, out_of_scope_unread};
use vstd::prelude::*;

verus! {

/// Where the cascade stops: a rule broken, something v1 does not read or a limit exceeded.
pub enum Stop {
    Rule(Rule),
    Unsupported(Rule),
    Limit(Limit),
}

/// The outcome a stop stands for.
pub open spec fn stop_view(x: Stop) -> Outcome {
    match x {
        Stop::Rule(r) => Outcome::NotWellFormed(r),
        Stop::Unsupported(r) => Outcome::Unsupported(r),
        Stop::Limit(l) => Outcome::ResourceLimit(l),
    }
}

/// **`spec_document_result` through `OUT-OF-SCOPE-UNREAD-ENTITY`**: the outcome of the document
/// `s0` under the budget `b` when one of those rules decides it, in the same order, and `None` when
/// none does (the tree's limits, the namespace constraints and the document come after).
pub open spec fn upto_oos(s0: Seq<u32>, b: Budget) -> Option<Outcome> {
    let t = le_norm(s0);
    if !p_document()(t) {
        Some(Outcome::NotWellFormed(Rule::P1Document))
    } else if spec_int_subset_result(subset_of(t)) is NotWellFormed {
        Some(Outcome::NotWellFormed(spec_int_subset_result(subset_of(t))->NotWellFormed_0))
    } else if !cat(p_prolog(), cat(wfc_element_type_match(), star(p_misc())))(t) {
        Some(Outcome::NotWellFormed(Rule::WfcElementTypeMatch))
    } else if !cat(p_prolog(), cat(wfc_unique_att_spec(), star(p_misc())))(t) {
        Some(Outcome::NotWellFormed(Rule::WfcUniqueAttSpec))
    } else if !wfc_entity_declared()(t) {
        Some(Outcome::NotWellFormed(Rule::WfcEntityDeclared))
    } else if !wfc_parsed_entity()(t) {
        Some(Outcome::NotWellFormed(Rule::WfcParsedEntity))
    } else if !wfc_no_external_entity_references()(t) {
        Some(Outcome::NotWellFormed(Rule::WfcNoExternalEntityReferences))
    } else if !wfc_no_lt_in_attribute_values()(t) {
        Some(Outcome::NotWellFormed(Rule::WfcNoLtInAttributeValues))
    } else if spec_expansion_result(t, b) is NotWellFormed {
        Some(Outcome::NotWellFormed(spec_expansion_result(t, b)->NotWellFormed_0))
    } else if spec_expansion_result(t, b) is ResourceLimit {
        Some(Outcome::ResourceLimit(spec_expansion_result(t, b)->ResourceLimit_0))
    } else if !entities_element_type_match(s0) {
        Some(Outcome::NotWellFormed(Rule::WfcElementTypeMatch))
    } else if !ns_qnames(s0) {
        Some(Outcome::NotWellFormed(Rule::NsP7QName))
    } else if !ns_ncnames(s0) {
        Some(Outcome::NotWellFormed(Rule::NsP4NcName))
    } else if out_of_scope_unread(s0) {
        Some(Outcome::Unsupported(Rule::OutOfScopeUnreadEntity))
    } else {
        None
    }
}

/// When `upto_oos` decides the document, that is the spec's outcome.
pub proof fn lemma_upto_oos(s0: Seq<u32>, b: Budget)
    ensures
        upto_oos(s0, b) matches Some(o) ==> spec_document_result(s0, b) == o,
{
    hide(p_document);
    hide(spec_int_subset_result);
    hide(cat);
    hide(star);
    hide(spec_expansion_result);
    hide(entities_element_type_match);
    hide(ns_qnames);
    hide(ns_ncnames);
    hide(out_of_scope_unread);
    hide(wfc_entity_declared);
    hide(wfc_parsed_entity);
    hide(wfc_no_external_entity_references);
    hide(wfc_no_lt_in_attribute_values);
    hide(le_norm);
    hide(pruvo_xml_spec::outcome::tree_exceeds);
    hide(pruvo_xml_spec::outcome::nsc_rule_of);
    hide(pruvo_xml_spec::outcome::document_of);
}

/// The skeleton's subset meets the size bound Bind and the budgeted reading need (decision 0019);
/// the entry point's input-size check is to establish it (decision 0018, step 7).
pub open spec fn sizes_ok(t: Seq<u32>) -> bool {
    forall|s: Skeleton|
        #[trigger] skeleton_ok(t, s) ==> crate::dtree::size_ok(tree_sum(sub_x(t, skel_subset(s)), true), tree_sum(sub_x(t, skel_subset(s)), false))
}

/// What the cascade returns: where it stopped, if it did, and the skeleton and the expansion
/// stage's state it got to.
pub struct Upto {
    pub stop: Option<Stop>,
    pub skel: Option<Skeleton>,
    pub st: Option<XState>,
}

/// What the cascade hands on when it does not stop: the skeleton, the expansion stage's state, and
/// that the document passes the XML 1.0 rules.
pub open spec fn pass_ok(t: Seq<u32>, b: Budget, u: Upto) -> bool {
    &&& u.skel is Some
    &&& u.st is Some
    &&& skeleton_ok(t, u.skel->Some_0)
    &&& xstate_ok(t, u.skel->Some_0, b, u.st->Some_0)
    &&& p_doc_ok(t)
    &&& pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(sub_x(t, skel_subset(u.skel->Some_0)))
}

/// What the cascade knows of the skeleton `s` it hands on: the document's, its internal subset
/// without a parameter-entity reference inside a markup declaration, and, with the expansion
/// stage's state `st`, that state's facts.
pub open spec fn skel_facts(t: Seq<u32>, b: Budget, s: Skeleton, st: Option<XState>) -> bool {
    &&& skeleton_ok(t, s)
    &&& pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(sub_x(t, skel_subset(s)))
    &&& st matches Some(x) ==> xstate_ok(t, s, b, x)
}

/// The cost of Check A on the document `t` with the skeleton `s`.
pub open spec fn check_a_cost(t: Seq<u32>, s: Skeleton) -> int {
    9 * t.len() + 22 + crate::uniqueatt::ua_rate(t.len()) * t.len() + 21 + 46 * t.len() + crate::sortnames::sort_bound(
        3 * t.len(),
        t.len() as nat,
    ) + crate::uniqueatt::mulc(crate::entwalk::wrate(t.len() as nat), s.body.el_end - s.body.el_start) + 156
        + crate::kindwalk::kind_cost(t, s)
}

/// The cost of Check B on the document `t` with the skeleton `s` and the expansion stage's state.
pub open spec fn check_b_cost(t: Seq<u32>, s: Skeleton, x: XState) -> int {
    crate::rtetm::etm_cost(
        s.body.el_end - s.body.el_start,
        crate::sortnames::clog(x.xg.gn.names.v@.len() as nat) as int,
        crate::rgraph::rw(x.xg.rts@, x.xg.rts@.len() as int),
        x.xg.rts@.len() as int,
    ) + crate::nsoos::ns_oos_cost(t, s, x.o@, &x.d, &x.xg)
}

/// The cost of the cascade on `t`, from the skeleton and the state it got to.
pub open spec fn upto_cost(t: Seq<u32>, b: Budget, sk: Option<Skeleton>, st: Option<XState>) -> int {
    510 * t.len() + 321 + match sk {
        None => 0,
        Some(s) => check_a_cost(t, s) + crate::xcost::xr_bound(t, s, b) + match st {
            None => 0,
            Some(x) => check_b_cost(t, s, x),
        } + 10,
    }
}

/// Check A's steps, those so far, are within its cost.
proof fn lemma_ca(t: Seq<u32>, s: Skeleton, c1: nat, c2: nat, c3: nat, c4: nat)
    requires
        c1 <= 9 * t.len() + 22,
        c2 <= crate::uniqueatt::ua_rate(t.len()) * t.len() + 21,
        c3 <= 46 * t.len() + crate::sortnames::sort_bound(3 * t.len(), t.len() as nat) + crate::uniqueatt::mulc(
            crate::entwalk::wrate(t.len() as nat),
            s.body.el_end - s.body.el_start,
        ) + 156,
        c4 <= crate::kindwalk::kind_cost(t, s),
    ensures
        c1 + c2 + c3 + c4 + 1 <= check_a_cost(t, s) + 10,
{
}

/// Check B's steps are within its cost.
proof fn lemma_cb(t: Seq<u32>, s: Skeleton, x: XState, c6: nat, c7: nat)
    requires
        c6 <= crate::rtetm::etm_cost(
            s.body.el_end - s.body.el_start,
            crate::sortnames::clog(x.xg.gn.names.v@.len() as nat) as int,
            crate::rgraph::rw(x.xg.rts@, x.xg.rts@.len() as int),
            x.xg.rts@.len() as int,
        ),
        c7 <= crate::nsoos::ns_oos_cost(t, s, x.o@, &x.d, &x.xg),
    ensures
        c6 + c7 <= check_b_cost(t, s, x),
{
}

/// **Expansion, with WFC Entity Declared** (`r.2`) on the document `t` with the skeleton `s`:
/// expansion checks the document element's references too, so a document within budget meets the
/// constraint (`xresult::lemma_declared_by_expansion`), and only one that expansion rejects, or
/// stops at a limit, is walked for it. `pre` is what the kind constraints' reading of the subset
/// left (`kindwalk::kind_results`), so that expansion need not read it again. `r.3` is expansion's cost and `r.4` the walk's.
#[verifier::spinoff_prover]
#[allow(clippy::type_complexity)]
fn expand_x(t: &[u32], s: &Skeleton, b: Budget, pre: Option<crate::bind::BindOut>) -> (r: (ExpansionResult, Option<XState>, bool, Ghost<nat>, Ghost<nat>))
    requires
        skeleton_ok(t@, *s),
        pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
        crate::dtree::size_ok(tree_sum(sub_x(t@, skel_subset(*s)), true), tree_sum(sub_x(t@, skel_subset(*s)), false)),
        pre matches Some(p) ==> crate::bind::bout_ok(&p, pruvo_xml_spec::params::doc_standalone(t@), sub_x(t@, skel_subset(*s))),
    ensures
        r.0 == spec_expansion_result(t@, b),
        r.0 is WithinBudget ==> r.1 is Some,
        r.1 matches Some(x) ==> xstate_ok(t@, *s, b, x),
        r.2 == wfc_entity_declared()(t@),
        r.3@ <= crate::xcost::xr_bound(t@, *s, b),
        r.4@ <= 46 * t@.len() + crate::sortnames::sort_bound(3 * t@.len(), t@.len() as nat) + crate::uniqueatt::mulc(
            crate::entwalk::wrate(t@.len() as nat),
            s.body.el_end - s.body.el_start,
        ) + 156,
{
    hide(spec_expansion_result);
    hide(skeleton_ok);
    hide(xstate_ok);
    hide(wfc_entity_declared);
    hide(pruvo_xml_spec::dtd::wfc_pes_in_internal_subset);
    hide(crate::dtree::size_ok);
    hide(crate::xcost::xr_bound);
    // Entity Declared, when expansion gives it.
    let (e, st, edv, Ghost(c5)) = if s.doctype.is_none() {
        crate::ndx::nodtd_expansion(t, s, b)
    } else {
        let (e, st, Ghost(c5)) = expansion_state(t, s, b, pre);
        let edv = match &e {
            ExpansionResult::WithinBudget => {
                proof {
                    lemma_within_declared(t@, *s, b);
                }
                Some(true)
            },
            _ => None,
        };
        (e, st, edv, Ghost(c5))
    };
    let (ed, Ghost(cv)) = match edv {
        Some(v) => {
            proof {
                lemma_walk_bound_nonneg(t@, *s);
            }
            (v, Ghost(0nat))
        },
        None => entity_declared_result(t, s),
    };
    (e, st, ed, Ghost(c5), Ghost(cv))
}

/// A document within budget meets WFC Entity Declared: expansion checks that constraint too.
#[verifier::spinoff_prover]
proof fn lemma_within_declared(t: Seq<u32>, s: Skeleton, b: Budget)
    requires
        skeleton_ok(t, s),
        pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(sub_x(t, skel_subset(s))),
        spec_expansion_result(t, b) is WithinBudget,
    ensures
        wfc_entity_declared()(t),
{
    hide(skeleton_ok);
    hide(wfc_entity_declared);
    hide(p_document);
    hide(pruvo_xml_spec::expansion::entities_declared);
    hide(pruvo_xml_spec::dtd::wfc_pes_in_internal_subset);
    assert(pruvo_xml_spec::expansion::entities_declared()(t));
    assert(pruvo_xml_spec::interp::entities::constraint(5) == pruvo_xml_spec::expansion::entities_declared()) by {
        reveal(pruvo_xml_spec::interp::entities::constraint);
    }
    crate::xresult::lemma_declared_by_expansion(t, s);
}

/// Entity Declared's walk has a bound that is not negative, so leaving it out is within it.
proof fn lemma_walk_bound_nonneg(t: Seq<u32>, s: Skeleton)
    requires
        skeleton_ok(t, s),
    ensures
        crate::uniqueatt::mulc(crate::entwalk::wrate(t.len() as nat), s.body.el_end - s.body.el_start) >= 0,
{
    let el = s.body.el_end - s.body.el_start;
    let a = crate::entwalk::wrate(t.len() as nat);
    assert(crate::uniqueatt::mulc(a, el) >= 0) by (nonlinear_arith)
        requires
            el >= 0,
            crate::uniqueatt::mulc(a, el) == a * el,
    ;
}

/// **The cascade through `OUT-OF-SCOPE-UNREAD-ENTITY`** on the document `s0`, whose line ends are
/// normalized in `t`, under the budget `b`: where it stops is `upto_oos`. When it does not stop, it
/// hands on the skeleton and the expansion stage's state, and the document passes the XML 1.0
/// rules (`t4a::p_doc_ok`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn upto_oos_x(t: &[u32], b: Budget, Ghost(s0): Ghost<Seq<u32>>) -> (r: (Upto, Ghost<nat>))
    requires
        t@ == le_norm(s0),
        sizes_ok(t@),
    ensures
        r.0.stop matches Some(x) ==> upto_oos(s0, b) == Some(stop_view(x)),
        r.0.stop is None ==> upto_oos(s0, b) is None,
        r.0.stop is None ==> pass_ok(t@, b, r.0),
        r.0.st is Some ==> r.0.skel is Some,
        r.0.skel is Some ==> skel_facts(t@, b, r.0.skel->Some_0, r.0.st),
        r.1@ <= upto_cost(t@, b, r.0.skel, r.0.st),
{
    hide(p_document);
    hide(spec_int_subset_result);
    hide(cat);
    hide(star);
    hide(spec_expansion_result);
    hide(entities_element_type_match);
    hide(ns_qnames);
    hide(ns_ncnames);
    hide(out_of_scope_unread);
    hide(wfc_entity_declared);
    hide(wfc_parsed_entity);
    hide(wfc_no_external_entity_references);
    hide(wfc_no_lt_in_attribute_values);
    hide(le_norm);
    hide(p_doc_ok);
    hide(skeleton_ok);
    hide(check_a_cost);
    hide(check_b_cost);
    let (sk, Ghost(c0)) = rec_document(t);
    let s = match sk {
        Some(s) => s,
        None => {
            return (Upto { stop: Some(Stop::Rule(Rule::P1Document)), skel: None, st: None }, Ghost(c0));
        },
    };
    proof {
        crate::check::lemma_subset_of(t@, s);
    }
    match subset_result(t, &s) {
        WfResult::NotWellFormed(rule) => {
            return (Upto { stop: Some(Stop::Rule(rule)), skel: None, st: None }, Ghost(c0 + 1));
        },
        WfResult::WellFormed => {},
    }
    let ghost xs = sub_x(t@, skel_subset(s));
    proof {
        assert(pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(xs)) by {
            reveal(spec_int_subset_result);
        }
        assert(crate::dtree::size_ok(tree_sum(xs, true), tree_sum(xs, false)));
    }
    // Check A's checks all run; the first that fails, in the spec's order, decides.
    let (etm, Ghost(c1)) = type_match_result(t, &s);
    let (ua, Ghost(c2)) = unique_att_result(t, &s);
    let nd = s.doctype.is_none();
    // Without a document type declaration nothing is bound, so the three kind constraints hold
    // (decision 0027): the walk that checks them is left out.
    let (pe, ne, nl, Ghost(c4), pre) = if nd {
        proof {
            crate::nodtd::lemma_kinds_nodtd(t@, s);
            let el = s.body.el_end - s.body.el_start;
            assert(el >= 0) by {
                reveal(skeleton_ok);
            }
            let a = crate::entwalk::wrate(tree_sum(xs, true));
            assert(crate::uniqueatt::mulc(a, el) >= 0) by (nonlinear_arith)
                requires
                    el >= 0,
                    crate::uniqueatt::mulc(a, el) == a * el,
            ;
            assert(crate::kindwalk::kind_cost(t@, s) >= 0);
        }
        (true, true, true, Ghost(0nat), None)
    } else {
        let (pe, ne, nl, c4, out) = kind_results(t, &s);
        (pe, ne, nl, c4, Some(out))
    };
    // Entity Declared comes next in the order, but expansion checks the same references: when the
    // three kind constraints hold it is read off expansion below, and only a document expansion
    // rejects is walked for it.
    let later = pe && ne && nl;
    let (ed, Ghost(c3)) = if later {
        proof {
            lemma_walk_bound_nonneg(t@, s);
        }
        (true, Ghost(0nat))
    } else {
        entity_declared_result(t, &s)
    };
    let ghost ca = c0 + c1 + c2 + c3 + c4 + 1;
    proof {
        lemma_ca(t@, s, c1, c2, c3, c4);
    }
    if !etm {
        return (Upto { stop: Some(Stop::Rule(Rule::WfcElementTypeMatch)), skel: Some(s), st: None }, Ghost(ca));
    }
    if !ua {
        return (Upto { stop: Some(Stop::Rule(Rule::WfcUniqueAttSpec)), skel: Some(s), st: None }, Ghost(ca));
    }
    if !ed {
        return (Upto { stop: Some(Stop::Rule(Rule::WfcEntityDeclared)), skel: Some(s), st: None }, Ghost(ca));
    }
    if !pe {
        return (Upto { stop: Some(Stop::Rule(Rule::WfcParsedEntity)), skel: Some(s), st: None }, Ghost(ca));
    }
    if !ne {
        return (Upto { stop: Some(Stop::Rule(Rule::WfcNoExternalEntityReferences)), skel: Some(s), st: None }, Ghost(ca));
    }
    if !nl {
        return (Upto { stop: Some(Stop::Rule(Rule::WfcNoLtInAttributeValues)), skel: Some(s), st: None }, Ghost(ca));
    }
    // Entity Declared comes before the three kind constraints, which hold here, and before
    // expansion's own rules and limits.
    let (e, st, edok, Ghost(c5), Ghost(cv)) = expand_x(t, &s, b, pre);
    proof {
        lemma_ca(t@, s, c1, c2, cv, c4);
    }
    if !edok {
        return (Upto { stop: Some(Stop::Rule(Rule::WfcEntityDeclared)), skel: Some(s), st: None }, Ghost(ca + cv + c5));
    }
    let ghost c5 = c5 + cv;
    match e {
        ExpansionResult::NotWellFormed(rule) => {
            return (Upto { stop: Some(Stop::Rule(rule)), skel: Some(s), st: None }, Ghost(ca + c5));
        },
        ExpansionResult::ResourceLimit(l) => {
            return (Upto { stop: Some(Stop::Limit(l)), skel: Some(s), st: None }, Ghost(ca + c5));
        },
        ExpansionResult::WithinBudget => {},
    }
    let x = match st {
        Some(x) => x,
        None => {
            proof {
                assert(false);
            }
            return (Upto { stop: None, skel: None, st: None }, Ghost(0));
        },
    };
    proof {
        pruvo_xml_spec::interp::t4a::lemma_within_not_exceeds(t@, b);
        assert(xstate_ok(t@, s, b, x));
    }
    // Without a document type declaration no replacement text is read (decision 0027).
    let (etm2, Ghost(c6)) = if nd {
        proof {
            crate::nodtd::lemma_etm_nodtd(s0, s);
            let el = s.body.el_end - s.body.el_start;
            let lg = crate::sortnames::clog(x.xg.gn.names.v@.len() as nat) as int;
            let w = crate::rgraph::rw(x.xg.rts@, x.xg.rts@.len() as int);
            crate::dfltall::lemma_rw_nonneg(x.xg.rts@, x.xg.rts@.len() as int);
            assert(el >= 0) by {
                reveal(skeleton_ok);
            }
            assert((lg + 1) * (5 * el) >= 0) by (nonlinear_arith)
                requires
                    lg >= 0,
                    el >= 0,
            ;
            assert(crate::rtetm::etm_cost(el, lg, w, x.xg.rts@.len() as int) >= 0);
        }
        (true, Ghost(0nat))
    } else {
        crate::rtetm::etm_stage(t, &s, Ghost(b), Ghost(x.o@), &x.d, &x.xg, x.bs, Ghost(s0))
    };
    // Check B's second part runs even when the first fails: its cost is in the bound either way.
    let (qn, nc, oos, Ghost(c7)) = crate::nsoos::ns_oos(t, &s, Ghost(b), x.o.as_slice(), &x.d, &x.xg, x.bs, Ghost(s0));
    proof {
        lemma_cb(t@, s, x, c6, c7);
    }
    let stop = if !etm2 {
        Some(Stop::Rule(Rule::WfcElementTypeMatch))
    } else if !qn {
        Some(Stop::Rule(Rule::NsP7QName))
    } else if !nc {
        Some(Stop::Rule(Rule::NsP4NcName))
    } else if oos {
        Some(Stop::Unsupported(Rule::OutOfScopeUnreadEntity))
    } else {
        None
    };
    (Upto { stop, skel: Some(s), st: Some(x) }, Ghost(ca + c5 + c6 + c7))
}

/// **`spec_document_result` through the tree's limits**: `upto_oos`, then whether the tree's
/// measures exceed the budget's depth, count or size (`outcome::tree_exceeds`).
pub open spec fn upto_limits(s0: Seq<u32>, b: Budget) -> Option<Outcome> {
    let t = le_norm(s0);
    if upto_oos(s0, b) is Some {
        upto_oos(s0, b)
    } else if pruvo_xml_spec::outcome::tree_exceeds(t, b, Limit::EntityExpansionDepth) {
        Some(Outcome::ResourceLimit(Limit::EntityExpansionDepth))
    } else if pruvo_xml_spec::outcome::tree_exceeds(t, b, Limit::EntityExpansionCount) {
        Some(Outcome::ResourceLimit(Limit::EntityExpansionCount))
    } else if pruvo_xml_spec::outcome::tree_exceeds(t, b, Limit::EntityExpansionSize) {
        Some(Outcome::ResourceLimit(Limit::EntityExpansionSize))
    } else {
        None
    }
}

/// When `upto_limits` decides the document, that is the spec's outcome.
pub proof fn lemma_upto_limits(s0: Seq<u32>, b: Budget)
    ensures
        upto_limits(s0, b) matches Some(o) ==> spec_document_result(s0, b) == o,
{
    hide(p_document);
    hide(spec_int_subset_result);
    hide(cat);
    hide(star);
    hide(spec_expansion_result);
    hide(entities_element_type_match);
    hide(ns_qnames);
    hide(ns_ncnames);
    hide(out_of_scope_unread);
    hide(wfc_entity_declared);
    hide(wfc_parsed_entity);
    hide(wfc_no_external_entity_references);
    hide(wfc_no_lt_in_attribute_values);
    hide(le_norm);
    hide(pruvo_xml_spec::outcome::tree_exceeds);
    hide(pruvo_xml_spec::outcome::nsc_rule_of);
    hide(pruvo_xml_spec::outcome::document_of);
    lemma_upto_oos(s0, b);
}

/// What the cascade through the tree's limits may cost: through `OUT-OF-SCOPE-UNREAD-ENTITY`, and
/// the limits' stage (`tlimits::tl_cost`) when it got that far.
pub open spec fn limits_cost(t: Seq<u32>, b: Budget, sk: Option<Skeleton>, st: Option<XState>) -> int {
    upto_cost(t, b, sk, st) + match (sk, st) {
        (Some(s), Some(x)) => crate::tlimits::tl_cost(t, s, x),
        _ => 0,
    }
}

/// **The cascade through the tree's limits** on the document `s0`, whose line ends are normalized
/// in `t`, under the budget `b`: where it stops is `upto_limits`. When it does not stop, it hands on
/// the skeleton and the expansion stage's state.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn upto_limits_x(t: &[u32], b: Budget, Ghost(s0): Ghost<Seq<u32>>) -> (r: (Upto, Ghost<nat>))
    requires
        t@ == le_norm(s0),
        sizes_ok(t@),
    ensures
        r.0.stop matches Some(x) ==> upto_limits(s0, b) == Some(stop_view(x)),
        r.0.stop is None ==> upto_limits(s0, b) is None,
        r.0.stop is None ==> pass_ok(t@, b, r.0),
        r.0.st is Some ==> r.0.skel is Some,
        r.0.skel is Some ==> skel_facts(t@, b, r.0.skel->Some_0, r.0.st),
        r.1@ <= limits_cost(t@, b, r.0.skel, r.0.st),
{
    hide(upto_oos);
    hide(upto_limits);
    hide(pruvo_xml_spec::outcome::tree_exceeds);
    hide(upto_cost);
    hide(limits_cost);
    hide(crate::tlimits::tl_cost);
    hide(pass_ok);
    hide(le_norm);
    hide(sizes_ok);
    hide(skeleton_ok);
    hide(xstate_ok);
    hide(p_doc_ok);
    let (u, Ghost(c0)) = upto_oos_x(t, b, Ghost(s0));
    proof {
        if u.skel is Some && u.st is Some {
            crate::tlimits::lemma_tl_cost_nonneg(t@, u.skel->Some_0, u.st->Some_0);
        }
    }
    if u.stop.is_some() {
        proof {
            reveal(upto_limits);
            reveal(limits_cost);
        }
        return (u, Ghost(c0));
    }
    let (s, x) = match (&u.skel, &u.st) {
        (Some(s), Some(x)) => (s, x),
        _ => {
            proof {
                reveal(pass_ok);
                assert(false);
            }
            return (u, Ghost(c0));
        },
    };
    proof {
        reveal(pass_ok);
        lemma_oos_passed(s0, b);
    }
    // Without a document type declaration no start tag gets a default and nothing is expanded,
    // so the tree exceeds no limit (decision 0027): its measures are not summed.
    let (fl, Ghost(c1)) = if s.doctype.is_none() {
        proof {
            assert(skeleton_ok(t@, *s)) by {
                reveal(pass_ok);
                reveal(skel_facts);
            }
            crate::nodtd::lemma_no_tree_exceeds(t@, *s, b);
        }
        ((false, false, false), Ghost(0nat))
    } else {
        crate::tlimits::tree_limits_x(t, s, b, x, Ghost(s0))
    };
    let stop = if fl.0 {
        Some(Stop::Limit(Limit::EntityExpansionDepth))
    } else if fl.1 {
        Some(Stop::Limit(Limit::EntityExpansionCount))
    } else if fl.2 {
        Some(Stop::Limit(Limit::EntityExpansionSize))
    } else {
        None
    };
    proof {
        reveal(upto_limits);
        reveal(limits_cost);
    }
    (Upto { stop, skel: u.skel, st: u.st }, Ghost(c0 + c1))
}

/// A document `upto_oos` does not decide meets `OUT-OF-SCOPE-UNREAD-ENTITY`'s condition.
pub proof fn lemma_oos_passed(s0: Seq<u32>, b: Budget)
    requires
        upto_oos(s0, b) is None,
    ensures
        !out_of_scope_unread(s0),
{
    hide(p_document);
    hide(spec_int_subset_result);
    hide(cat);
    hide(star);
    hide(spec_expansion_result);
    hide(entities_element_type_match);
    hide(ns_qnames);
    hide(ns_ncnames);
    hide(out_of_scope_unread);
    hide(wfc_entity_declared);
    hide(wfc_parsed_entity);
    hide(wfc_no_external_entity_references);
    hide(wfc_no_lt_in_attribute_values);
    hide(le_norm);
}

/// **After the tree's limits**: a document `upto_limits` does not decide has its names as `QName`s
/// and reads no unread reference, and its outcome is its first namespace constraint broken, else
/// its model.
pub proof fn lemma_limits_passed(s0: Seq<u32>, b: Budget)
    requires
        upto_limits(s0, b) is None,
    ensures
        !out_of_scope_unread(s0),
        ns_qnames(s0),
        spec_document_result(s0, b) == if pruvo_xml_spec::outcome::nsc_rule_of(s0) is Some {
            Outcome::NotWellFormed(pruvo_xml_spec::outcome::nsc_rule_of(s0)->Some_0)
        } else {
            Outcome::Accepted(pruvo_xml_spec::outcome::document_of(s0))
        },
{
    hide(p_document);
    hide(spec_int_subset_result);
    hide(cat);
    hide(star);
    hide(spec_expansion_result);
    hide(entities_element_type_match);
    hide(ns_qnames);
    hide(ns_ncnames);
    hide(out_of_scope_unread);
    hide(wfc_entity_declared);
    hide(wfc_parsed_entity);
    hide(wfc_no_external_entity_references);
    hide(wfc_no_lt_in_attribute_values);
    hide(le_norm);
    hide(pruvo_xml_spec::outcome::tree_exceeds);
    hide(pruvo_xml_spec::outcome::nsc_rule_of);
    hide(pruvo_xml_spec::outcome::document_of);
}

} // verus!
