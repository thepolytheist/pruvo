//! **The outcome of a whole document** in the parser (decision 0018: the cascade, then the tree's
//! stages): the cascade through the tree's limits (`cascade::upto_limits_x`); when nothing there
//! decides the document, its tree (`ptstage::tree_x`), the first namespace constraint the tree
//! breaks (`nsx::nsc_violation_of`), and otherwise the document's model (`docmodelx`). Proven to be
//! `outcome::spec_document_result`, given the sizes the stages need (`stage_sizes_ok`), which the
//! entry point is to establish (decision 0018, step 7).

use crate::cascade::{Stop, Upto, upto_limits_x};
#[cfg(verus_only)]
use crate::cascade::{limits_cost, pass_ok, sizes_ok, stop_view, upto_limits};
use crate::skeleton::Skeleton;
#[cfg(verus_only)]
use crate::skeleton::skeleton_ok;
use crate::xoutcome::XState;
#[cfg(verus_only)]
use crate::xoutcome::xstate_ok;
use pruvo_xml_spec::expansion::Budget;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::build::evs as evv;
use pruvo_xml_spec::interp::content::Event as TEvent;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::ser_node;
use pruvo_xml_spec::interp::outcome::OutcomeX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::outcome::outcome_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::normalize::le_norm;
#[cfg(verus_only)]
use pruvo_xml_spec::outcome::{document_of, nsc_rule_of, spec_document_result};
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{RawElement, RawNode, doc_tree};
use vstd::prelude::*;

verus! {

/// The sizes the stages after the cascade need, on the document `s0` whose line ends are normalized
/// in `t`: the cascade's own (`cascade::sizes_ok`), the subset as read short enough for the tree's
/// walk, and the tree's events, when the cascade passes, light enough for the namespace stages' keys.
/// `sizes::lemma_stage_sizes` proves them for every text and budget within `sizes::MAX_INPUT`
/// (decision 0022).
pub open spec fn stage_sizes_ok(t: Seq<u32>, b: Budget, s0: Seq<u32>) -> bool {
    &&& sizes_ok(t)
    &&& forall|s: Skeleton, x: XState| skeleton_ok(t, s) && #[trigger] xstate_ok(t, s, b, x) ==> x.o@.len() < usize::MAX / 16
    &&& forall|e: RawElement|
        #[trigger] doc_tree(s0, e) && crate::cascade::upto_limits(s0, b) is None ==> crate::nsptab::vsz(
            ser_node(RawNode::Element(e)),
            ser_node(RawNode::Element(e)).len() as int,
        ) + 64 < crate::nsuniq::UMAX
}

/// What the stages after the cascade went through: the skeleton and the expansion stage's state
/// the cascade handed on, the budget, the tree's events, and the sizes of the namespace stages'
/// tables.
pub struct Tail {
    pub skel: Option<Skeleton>,
    pub st: Option<XState>,
    pub ssz: int,
    pub bud: Budget,
    pub evs: Seq<TEvent>,
    pub m1: nat,
    pub mu1: nat,
    pub m2: nat,
    pub mu2: nat,
    pub ran: bool,
    pub model: bool,
    pub rs: nat,
}

/// What the stages after the cascade may cost, when they ran: the walk (`ptstage::ts_cost` and
/// `ptstage::walk_term`, under the budget `bud`) and the namespace constraints (`nsx`), and, when
/// it ran, the document's model (`docmodelx`).
pub open spec fn tail_cost(t: Seq<u32>, d: Tail) -> int {
    if d.ran && d.skel is Some && d.st is Some {
        let x = d.st->Some_0;
        let w = crate::nsptab::vsz(d.evs, d.evs.len() as int);
        crate::ptstage::ts_cost(t, d.skel->Some_0, x, d.ssz) + crate::ptstage::walk_term(t, d.skel->Some_0, d.bud, x)
            + crate::nsx::setup_cost(w) + crate::nsx::wk(d.m1, d.mu1, d.evs, d.evs.len() as int) + 1 + if d.model {
            crate::docmodelx::model_cost(t.len()) + crate::nsx::setup_cost(w) + crate::nsproc::pk(d.m2, d.mu2, d.evs, d.evs.len() as int)
                + 50 * d.rs + 3
        } else {
            0
        }
    } else {
        0
    }
}

/// What the stages after the cascade say of what they went through, when the tree ran: the default
/// values' reads are within every measure of the default values (`expansion::dflt_measures`), the
/// events are the document's tree's, and the namespace stages' tables are within the events'
/// weight.
pub open spec fn tail_ok(t: Seq<u32>, s0: Seq<u32>, d: Tail) -> bool {
    let w = crate::nsptab::vsz(d.evs, d.evs.len() as int);
    &&& d.ssz >= 0
    &&& (d.ran && d.skel is Some) ==> forall|m: (nat, nat, nat)|
        #[trigger] pruvo_xml_spec::expansion::dflt_measures(t, crate::skeleton::sub_x(t, crate::skeleton::skel_subset(d.skel->Some_0)), m) ==> d.ssz <= m.2
    &&& d.ran ==> exists|e: RawElement| #[trigger] doc_tree(s0, e) && d.evs == ser_node(RawNode::Element(e))
    &&& d.ran ==> d.m1 <= w + 1 && d.mu1 <= w + 1
    &&& d.model ==> d.ran && d.m2 <= w + 1 && d.mu2 <= w + 1
}

/// The namespace constraint the document breaks first is its tree's.
proof fn lemma_nsc_rule(s0: Seq<u32>, e: RawElement)
    requires
        doc_tree(s0, e),
    ensures
        nsc_rule_of(s0) == pruvo_xml_spec::namespaces::nsc_violation(e),
{
    let e2 = choose|e2: RawElement| #[trigger] doc_tree(s0, e2);
    pruvo_xml_spec::interp::doctree::lemma_doc_tree_unique(s0, e, e2);
}

/// The outcome after the cascade: the first namespace constraint the document breaks, else its
/// model.
pub open spec fn after_outcome(s0: Seq<u32>) -> pruvo_xml_spec::model::Outcome {
    if nsc_rule_of(s0) is Some {
        pruvo_xml_spec::model::Outcome::NotWellFormed(nsc_rule_of(s0)->Some_0)
    } else {
        pruvo_xml_spec::model::Outcome::Accepted(document_of(s0))
    }
}

/// **The stages after the cascade**, on a document it passes with the skeleton `sk` and the
/// expansion stage's state `x`: the tree, the namespace constraints, and the document's model.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub fn after_cascade(t: &[u32], sk: Skeleton, b: Budget, x: XState, Ghost(s0): Ghost<Seq<u32>>) -> (r: (OutcomeX, Ghost<nat>, Ghost<Tail>))
    requires
        t@ == le_norm(s0),
        pass_ok(t@, b, Upto { stop: None, skel: Some(sk), st: Some(x) }),
        !pruvo_xml_spec::tree::out_of_scope_unread(s0),
        pruvo_xml_spec::outcome::ns_qnames(s0),
        crate::cascade::upto_limits(s0, b) is None,
        stage_sizes_ok(t@, b, s0),
    ensures
        outcome_ok(s0, r.0, after_outcome(s0)),
        r.1@ <= tail_cost(t@, r.2@),
        r.2@.skel == Some(sk) && r.2@.st == Some(x),
        r.2@.bud == b,
        r.2@.ran,
        r.2@.model ==> r.0 is Accepted && r.2@.rs == crate::theorems::mevs_size(pruvo_xml_spec::interp::namespaces::mevs(r.0->Accepted_0.root@)),
        !r.2@.model ==> r.2@.rs == 0,
        tail_ok(t@, s0, r.2@),
{
    hide(skeleton_ok);
    hide(xstate_ok);
    hide(sizes_ok);
    hide(doc_tree);
    hide(nsc_rule_of);
    hide(document_of);
    hide(pruvo_xml_spec::docmodel::doc_model);
    hide(pruvo_xml_spec::outcome::ns_qnames);
    hide(tail_cost);
    hide(stage_sizes_ok);
    hide(le_norm);
    hide(crate::ptstage::ts_cost);
    hide(crate::ptstage::walk_term);
    hide(crate::nsx::setup_cost);
    hide(crate::nsx::wk);
    hide(crate::nsproc::pk);
    hide(crate::docmodelx::model_cost);
    hide(crate::nsptab::vsz);
    hide(pruvo_xml_spec::namespaces::nsc_violation);
    hide(pruvo_xml_spec::namespaces::tree_qnames);
    hide(pruvo_xml_spec::tree::out_of_scope_unread);
    hide(pruvo_xml_spec::interp::t4a::p_doc_ok);
    let ghost xv = x;
    let ghost no_tail = Tail {
        skel: Some(sk),
        st: Some(x),
        ssz: 0,
        bud: b,
        evs: Seq::empty(),
        m1: 0,
        mu1: 0,
        m2: 0,
        mu2: 0,
        ran: false,
        model: false,
        rs: 0,
    };
    proof {
        reveal(pass_ok);
        reveal(tail_cost);
        assert(x.o@.len() < usize::MAX / 16) by {
            reveal(stage_sizes_ok);
        }
    }
    let (w, Ghost(c1), Ghost(_work), Ghost(_tw), Ghost(ssz)) = crate::ptstage::tree_x(t, &sk, b, x, Ghost(s0));
    let (evs, Ghost(e)) = match w.out {
        Some(p) => p,
        None => {
            proof {
                assert(false);
            }
            return (OutcomeX::NotWellFormed(pruvo_xml_spec::rules::Rule::P1Document), Ghost(0), Ghost(no_tail));
        },
    };
    let ghost ev = evv(evs@);
    proof {
        reveal(pruvo_xml_spec::outcome::ns_qnames);
        assert(pruvo_xml_spec::namespaces::tree_qnames(e));
        assert(ev == ser_node(RawNode::Element(e)));
        assert(evs@.len() == ev.len());
        assert(crate::nsptab::vsz(ev, evs@.len() as int) + 64 < crate::nsuniq::UMAX) by {
            reveal(stage_sizes_ok);
        }
    }
    // The namespace stages' tables, built once and read by both (decision 0029's follow-up).
    let (tabs, Ghost(ct)) = crate::nsx::ns_tables(evs.as_slice());
    let (v, Ghost(c2), Ghost(m1), Ghost(mu1)) = crate::nsx::nsc_violation_of(evs.as_slice(), &tabs, Ghost(e));
    proof {
        lemma_nsc_rule(s0, e);
    }
    if let Some(rule) = v {
        let ghost tl = Tail { skel: Some(sk), st: Some(xv), ssz, bud: b, evs: ev, m1, mu1, m2: 0, mu2: 0, ran: true, model: false, rs: 0 };
        return (OutcomeX::NotWellFormed(rule), Ghost(c1 + ct + c2), Ghost(tl));
    }
    let (d, Ghost(c3), Ghost(m2), Ghost(mu2)) = crate::docmodelx::doc_model_of(t, &sk, evs, &tabs, Ghost(e), Ghost(s0));
    let ghost rs = crate::theorems::mevs_size(pruvo_xml_spec::interp::namespaces::mevs(d.root@));
    let ghost tl = Tail { skel: Some(sk), st: Some(xv), ssz, bud: b, evs: ev, m1, mu1, m2, mu2, ran: true, model: true, rs };
    proof {
        reveal(document_of);
        let dm = choose|dd: pruvo_xml_spec::model::Document| #[trigger] pruvo_xml_spec::docmodel::doc_model(s0, dd);
        assert(pruvo_xml_spec::docmodel::doc_model(s0, dm));
    }
    (OutcomeX::Accepted(d), Ghost(c1 + ct + c2 + c3), Ghost(tl))
}

/// **The outcome of the document `s0`** under the budget `b`, from its line-end-normalized text
/// `t`: `outcome::spec_document_result`, with the cascade's cost (`cascade::limits_cost`) and the
/// stages' after it (`tail_cost`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(non_shorthand_field_patterns)]
pub fn document_x(t: &[u32], b: Budget, Ghost(s0): Ghost<Seq<u32>>) -> (r: (OutcomeX, Ghost<nat>, Ghost<Upto>, Ghost<Tail>))
    requires
        t@ == le_norm(s0),
        stage_sizes_ok(t@, b, s0),
    ensures
        outcome_ok(s0, r.0, spec_document_result(s0, b)),
        r.1@ <= limits_cost(t@, b, r.2@.skel, r.2@.st) + tail_cost(t@, r.3@),
        r.3@.skel == r.2@.skel && r.3@.st == r.2@.st,
        r.2@.st is Some ==> r.2@.skel is Some,
        r.3@.bud == b,
        tail_ok(t@, s0, r.3@),
        r.2@.skel is Some ==> crate::cascade::skel_facts(t@, b, r.2@.skel->Some_0, r.2@.st),
        r.3@.ran ==> upto_limits(s0, b) is None,
        r.3@.model ==> r.0 is Accepted && r.3@.rs == crate::theorems::mevs_size(pruvo_xml_spec::interp::namespaces::mevs(r.0->Accepted_0.root@)),
        !r.3@.model ==> r.3@.rs == 0,
{
    hide(upto_limits);
    hide(spec_document_result);
    hide(pass_ok);
    hide(sizes_ok);
    hide(nsc_rule_of);
    hide(document_of);
    hide(tail_cost);
    hide(limits_cost);
    hide(stage_sizes_ok);
    hide(le_norm);
    hide(pruvo_xml_spec::outcome::ns_qnames);
    hide(pruvo_xml_spec::tree::out_of_scope_unread);
    proof {
        assert(sizes_ok(t@)) by {
            reveal(stage_sizes_ok);
        }
    }
    let (up, Ghost(c0)) = upto_limits_x(t, b, Ghost(s0));
    let ghost upv = up;
    proof {
        crate::cascade::lemma_upto_limits(s0, b);
        reveal(tail_cost);
    }
    let ghost tl0 = Tail {
        skel: upv.skel,
        st: upv.st,
        ssz: 0,
        bud: b,
        evs: Seq::empty(),
        m1: 0,
        mu1: 0,
        m2: 0,
        mu2: 0,
        ran: false,
        model: false,
        rs: 0,
    };
    if let Some(stop) = up.stop {
        let r = match stop {
            Stop::Rule(rule) => OutcomeX::NotWellFormed(rule),
            Stop::Unsupported(rule) => OutcomeX::Unsupported(rule),
            Stop::Limit(l) => OutcomeX::ResourceLimit(l),
        };
        return (r, Ghost(c0), Ghost(upv), Ghost(tl0));
    }
    let Upto { stop: _, skel: skel, st: st } = up;
    let (sk, x) = match (skel, st) {
        (Some(sk), Some(x)) => (sk, x),
        _ => {
            proof {
                reveal(pass_ok);
                assert(false);
            }
            return (OutcomeX::NotWellFormed(pruvo_xml_spec::rules::Rule::P1Document), Ghost(c0), Ghost(upv), Ghost(tl0));
        },
    };
    proof {
        crate::cascade::lemma_limits_passed(s0, b);
        assert(pass_ok(t@, b, Upto { stop: None, skel: Some(sk), st: Some(x) })) by {
            reveal(pass_ok);
        }
    }
    let (r, Ghost(c1), Ghost(tl)) = after_cascade(t, sk, b, x, Ghost(s0));
    proof {
        reveal(spec_document_result);
        assert(spec_document_result(s0, b) == after_outcome(s0));
    }
    (r, Ghost(c0 + c1), Ghost(upv), Ghost(tl))
}

} // verus!
