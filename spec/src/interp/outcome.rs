//! Proofs about the outcome of a whole document (`crate::outcome`): its choices and quantifiers
//! are those of the document's one split and one tree, so a checker can compute it from the parts
//! the tree builder finds (`interp::doctree::doc_tree_parts`). `ns_names_x` decides the two
//! namespace name rules, `NS-P-7-QNAME` and `NS-P-4-NCNAME`, on a whole document, and
//! `document_result` decides the whole outcome, `outcome::spec_document_result`.

#[cfg(verus_only)]
use crate::docmodel::doc_model;
#[cfg(verus_only)]
use crate::document::p_document;
#[cfg(verus_only)]
use crate::element::p_element;
use crate::expansion::{Budget, ExpansionResult};
#[cfg(verus_only)]
use crate::expansion::{budget_lim, doc_split_raw, dtd_fails, dtd_limit, spec_expansion_result};
#[cfg(verus_only)]
use crate::interp::build::evs;
#[cfg(verus_only)]
use crate::interp::content::ser_node;
use crate::interp::docmodel::DocumentX;
#[cfg(verus_only)]
use crate::interp::docmodel::{doc_ok, miscs_xv};
use crate::interp::docmodel::{document_model, misc_pi_targets_x};
#[cfg(verus_only)]
use crate::interp::doctree::doc_tree_l;
use crate::interp::doctree::doc_tree_parts;
#[cfg(verus_only)]
use crate::interp::doctree::lemma_doc_tree_unique;
use crate::interp::document::{is_document, is_document_type_match, is_document_unique_att_spec};
use crate::interp::dtd::check_int_subset;
use crate::interp::entities::{
    check_expansion, is_entity_declared, is_no_external_entity_references,
    is_no_lt_in_attribute_values, is_parsed_entity,
};
use crate::interp::entities::{dtd_text_of, is_doc_standalone};
use crate::interp::namespaces::nsc_violation_x;
use crate::interp::namespaces::{tree_pi_targets_x, tree_qnames_x};
use crate::interp::normalize::le_norm_of;
use crate::interp::nsnames::{dtd_ncnames_x, dtd_qnames_x};
use crate::interp::split::document_split;
#[cfg(verus_only)]
use crate::interp::split::lemma_doc_split_unique;
use crate::interp::treefuel::tree_fuels;
use crate::interp::treelimits::tree_guard;
#[cfg(verus_only)]
use crate::interp::treelimits::{tags_checkable, tree_lims};
use crate::interp::unread::out_of_scope_unread_x;
use crate::model::Limit;
#[cfg(verus_only)]
use crate::model::Outcome;
#[cfg(verus_only)]
use crate::namespaces::misc_pi_targets;
#[cfg(verus_only)]
use crate::namespaces::{nsc_violation, tree_pi_targets, tree_qnames};
#[cfg(verus_only)]
use crate::normalize::le_norm;
#[cfg(verus_only)]
use crate::nsnames::{dtd_ncnames, dtd_qnames};
#[cfg(verus_only)]
use crate::outcome::*;
#[cfg(verus_only)]
use crate::params::{ReadB, doc_standalone, dtd_read_b, dtd_text};
use crate::rules::{Rule, WfResult};
#[cfg(verus_only)]
use crate::tree::RawNode;
#[cfg(verus_only)]
use crate::tree::{RawElement, doc_tree};
use vstd::prelude::*;

verus! {

/// The internal subset of a document is the one of its split.
pub proof fn lemma_subset_of(s: Seq<u32>, x: Seq<u32>, i: int, j: int)
    requires
        split_at(s, x, i, j),
    ensures
        subset_of(s) == x,
{
    let (x2, i2, j2) = choose|x2: Seq<u32>, i2: int, j2: int| #[trigger] split_at(s, x2, i2, j2);
    lemma_doc_split_unique(s, x, i, j, x2, i2, j2);
}

/// `NS-P-7-QNAME` on a document is the check on its one split and its one tree.
pub proof fn lemma_ns_qnames_at(s: Seq<u32>, x: Seq<u32>, i: int, j: int, e: RawElement)
    requires
        split_at(le_norm(s), x, i, j),
        doc_tree(s, e),
    ensures
        ns_qnames(s) == (dtd_qnames(le_norm(s), x, i) && tree_qnames(e)),
{
    let t = le_norm(s);
    assert forall|x2: Seq<u32>, i2: int, j2: int| #[trigger] split_at(t, x2, i2, j2) implies x2 == x && i2 == i && j2 == j by {
        lemma_doc_split_unique(t, x, i, j, x2, i2, j2);
    }
    assert forall|e2: RawElement| #[trigger] doc_tree(s, e2) implies e2 == e by {
        lemma_doc_tree_unique(s, e, e2);
    }
}

/// `NS-P-4-NCNAME` on a document is the check on its one split and its one tree, with the PI
/// targets around its document element.
pub proof fn lemma_ns_ncnames_at(s: Seq<u32>, x: Seq<u32>, i: int, j: int, e: RawElement)
    requires
        split_at(le_norm(s), x, i, j),
        doc_tree(s, e),
    ensures
        ns_ncnames(s) == (dtd_ncnames(le_norm(s), x, i, j) && tree_pi_targets(e) && forall|d: crate::model::Document|
            #[trigger] crate::docmodel::doc_model(s, d) ==> crate::namespaces::misc_pi_targets(d.misc_before_root)
                && crate::namespaces::misc_pi_targets(d.misc_after_root)),
{
    let t = le_norm(s);
    assert forall|x2: Seq<u32>, i2: int, j2: int| #[trigger] split_at(t, x2, i2, j2) implies x2 == x && i2 == i && j2 == j by {
        lemma_doc_split_unique(t, x, i, j, x2, i2, j2);
    }
    assert forall|e2: RawElement| #[trigger] doc_tree(s, e2) implies e2 == e by {
        lemma_doc_tree_unique(s, e, e2);
    }
}

/// The namespace constraint a document breaks is the one its tree breaks.
pub proof fn lemma_nsc_rule_of(s: Seq<u32>, e: RawElement)
    requires
        doc_tree(s, e),
    ensures
        nsc_rule_of(s) == nsc_violation(e),
{
    let e2 = choose|e2: RawElement| #[trigger] doc_tree(s, e2);
    lemma_doc_tree_unique(s, e, e2);
}

// --- The two name rules, checked ---------------------------------------------------------------

/// The DTD side of the two name rules: `dtd_qnames` and `dtd_ncnames` at every split of `t` whose
/// middle is an element.
pub open spec fn dtd_sides(t: Seq<u32>) -> (bool, bool) {
    (
        forall|x: Seq<u32>, i: int, j: int| #[trigger] split_at(t, x, i, j) ==> dtd_qnames(t, x, i),
        forall|x: Seq<u32>, i: int, j: int| #[trigger] split_at(t, x, i, j) ==> dtd_ncnames(t, x, i, j),
    )
}

/// Executable: `dtd_sides(le_norm(s))`, at the document's one split.
fn dtd_sides_x(s: &[u32]) -> (r: (bool, bool))
    ensures
        r == dtd_sides(le_norm(s@)),
{
    let t = le_norm_of(s);
    match document_split(t.as_slice()) {
        None => {
            proof {
                assert forall|x: Seq<u32>, i: int, j: int| !#[trigger] split_at(t@, x, i, j) by {}
            }
            (true, true)
        },
        Some((x0, i, j)) => {
            let sa = is_doc_standalone(t.as_slice());
            let d = dtd_text_of(sa, x0.as_slice(), Ghost(t@));
            let a = dtd_qnames_x(t.as_slice(), x0.as_slice(), d.as_slice(), i);
            let b = dtd_ncnames_x(t.as_slice(), x0.as_slice(), d.as_slice(), i, j);
            proof {
                assert(split_at(t@, x0@, i as int, j as int));
                assert forall|x: Seq<u32>, i2: int, j2: int| #[trigger] split_at(t@, x, i2, j2) implies x == x0@ && i2 == i && j2 == j by {
                    lemma_doc_split_unique(t@, x0@, i as int, j as int, x, i2, j2);
                }
            }
            (a, b)
        },
    }
}

/// The tree side of the two name rules: `tree_qnames`, and `tree_pi_targets` with the PI targets
/// around the document element, for every tree and every `model::Document` of `s`.
pub open spec fn tree_sides(s: Seq<u32>) -> (bool, bool) {
    (
        forall|e: RawElement| #[trigger] doc_tree(s, e) ==> tree_qnames(e),
        (forall|e: RawElement| #[trigger] doc_tree(s, e) ==> tree_pi_targets(e)) && forall|d: crate::model::Document|
            #[trigger] doc_model(s, d) ==> misc_pi_targets(d.misc_before_root) && misc_pi_targets(d.misc_after_root),
    )
}

/// A document with no tree has no `model::Document`.
proof fn lemma_no_model(s: Seq<u32>)
    requires
        forall|e: RawElement| !#[trigger] doc_tree(s, e),
    ensures
        forall|d: crate::model::Document| !#[trigger] doc_model(s, d),
{
}

/// Executable: `tree_sides(s)`, from the one tree, read at the fuel bounds of
/// `treefuel::tree_fuels`.
#[verifier::spinoff_prover]
fn tree_sides_x(s: &[u32]) -> (r: (bool, bool))
    ensures
        r == tree_sides(s@),
{
    let (f, fa) = match tree_fuels(s) {
        Some(p) => p,
        None => {
            proof {
                lemma_no_model(s@);
            }
            return (true, true);
        },
    };
    let ev = match doc_tree_parts(s, f, fa) {
        Some(p) => p.4,
        None => {
            proof {
                assert forall|e: RawElement| !#[trigger] doc_tree(s@, e) by {
                    if doc_tree(s@, e) {
                        assert(doc_tree_l(s@, f as nat, fa as nat, e));
                    }
                }
                lemma_no_model(s@);
            }
            return (true, true);
        },
    };
    let ghost e = choose|e: RawElement| #[trigger] doc_tree(s@, e) && evs(ev@) == ser_node(RawNode::Element(e));
    let q = tree_qnames_x(ev.as_slice());
    let p = tree_pi_targets_x(ev.as_slice());
    proof {
        assert forall|e2: RawElement| #[trigger] doc_tree(s@, e2) implies e2 == e by {
            lemma_doc_tree_unique(s@, e, e2);
        }
        assert(q == tree_qnames(e));
        assert(p == tree_pi_targets(e));
    }
    let m = match document_model(s, f, fa) {
        Some(dx) => misc_pi_targets_x(dx.misc_before.as_slice()) && misc_pi_targets_x(dx.misc_after.as_slice()),
        None => {
            proof {
                assert(doc_tree_l(s@, f as nat, fa as nat, e));
            }
            true
        },
    };
    (q, p && m)
}

/// Executable: rules `NS-P-7-QNAME` (`outcome::ns_qnames`) and `NS-P-4-NCNAME`
/// (`outcome::ns_ncnames`) on the document `s`: the DTD side at its one split, the tree side on its
/// one tree. Like the tree's builder, it is for a document whose expansion is within budget
/// (decision 0012, point 7).
pub fn ns_names_x(s: &[u32]) -> (r: (bool, bool))
    ensures
        r.0 == ns_qnames(s@),
        r.1 == ns_ncnames(s@),
{
    let (dq, dn) = dtd_sides_x(s);
    let (tq, tn) = tree_sides_x(s);
    (dq && tq, dn && tn)
}

// --- The whole outcome -------------------------------------------------------------------------

/// The executable outcome of a document: as `model::Outcome`, with the document as `DocumentX`
/// when the document has a `model::Document`.
pub enum OutcomeX {
    Accepted(Option<DocumentX>),
    NotWellFormed(Rule),
    ResourceLimit(Limit),
}

/// `r` is the outcome `o` of the document `s`. An accepted document carries its
/// `model::Document`; `None` only when `s` has none, where `outcome::document_of` names no
/// particular document.
pub open spec fn outcome_ok(s: Seq<u32>, r: OutcomeX, o: Outcome) -> bool {
    match r {
        OutcomeX::Accepted(d) => o is Accepted && match d {
            Some(dx) => doc_ok(dx, o->Accepted_0),
            None => forall|dd: crate::model::Document| !#[trigger] doc_model(s, dd),
        },
        OutcomeX::NotWellFormed(rule) => o == Outcome::NotWellFormed(rule),
        OutcomeX::ResourceLimit(l) => o == Outcome::ResourceLimit(l),
    }
}

/// An expansion within the budget: the budgeted reading of the internal subset neither fails nor
/// exceeds a limit.
proof fn lemma_within(t: Seq<u32>, b: Budget)
    requires
        spec_expansion_result(t, b) is WithinBudget,
    ensures
        p_document()(t),
        forall|rule: Rule| crate::interp::params::read_rule(rule) ==> !#[trigger] dtd_fails(t, b, rule),
        forall|l: Limit| !#[trigger] dtd_limit(t, b, l),
{
    hide(dtd_fails);
    hide(dtd_limit);
    assert forall|l: Limit| !#[trigger] dtd_limit(t, b, l) by {
        match l {
            Limit::EntityExpansionDepth => {},
            Limit::EntityExpansionCount => {},
            Limit::EntityExpansionSize => {},
        }
    }
}

/// A [1] `document` whose expansion is within the budget has a split whose middle is an element,
/// and the budgeted reading of its internal subset there succeeds: `tree_guard` gives flags.
#[verifier::spinoff_prover]
proof fn lemma_checkable(s: Seq<u32>, b: Budget)
    requires
        spec_expansion_result(le_norm(s), b) is WithinBudget,
    ensures
        tags_checkable(s, b),
{
    hide(p_element);
    hide(p_document);
    hide(dtd_read_b);
    hide(spec_expansion_result);
    let t = le_norm(s);
    lemma_within(t, b);
    let (x, i, j) = crate::interp::t4a::lemma_doc_split_exists(t);
    let x0 = choose|x0: Seq<u32>| #[trigger] doc_split_raw(t, x0, i, j) && x == dtd_text(t, x0);
    let sa = doc_standalone(t);
    let lim = budget_lim(b);
    crate::interp::params::lemma_dtd_read_b_cases(sa, lim, x0);
    assert(doc_split_raw(t, x0, i, j) && p_element()(t.subrange(i, j)));
    match dtd_read_b(sa, lim, x0) {
        ReadB::Fail(rule) => {
            assert(crate::interp::params::read_rule(rule));
            assert(dtd_fails(t, b, rule));
        },
        ReadB::Limit(l) => {
            assert(dtd_limit(t, b, l));
        },
        _ => {},
    }
    assert forall|x1: Seq<u32>, i1: int, j1: int|
        #[trigger] doc_split_raw(t, x1, i1, j1) && p_element()(t.subrange(i1, j1)) implies dtd_read_b(sa, lim, x1) is Ok by {
        lemma_doc_split_unique(t, x0, i, j, x1, i1, j1);
    }
}

/// The internal subset at the document's one split, or empty with none: `outcome::subset_of`.
fn subset_x(t: &[u32]) -> (r: Vec<u32>)
    ensures
        r@ == subset_of(t@),
{
    match document_split(t) {
        Some((x0, _i, _j)) => {
            proof {
                assert(split_at(t@, x0@, _i as int, _j as int));
                lemma_subset_of(t@, x0@, _i as int, _j as int);
            }
            x0
        },
        None => {
            proof {
                assert(!exists|x: Seq<u32>, i: int, j: int| #[trigger] split_at(t@, x, i, j));
            }
            Vec::new()
        },
    }
}

/// Executable: the steps of `spec_document_result` after the budget over the tree: the
/// namespace constraints over the one tree, then the document.
#[verifier::spinoff_prover]
fn tree_steps(s: &[u32]) -> (r: OutcomeX)
    ensures
        match r {
            OutcomeX::NotWellFormed(rule) => nsc_rule_of(s@) == Some(rule),
            OutcomeX::Accepted(d) => nsc_rule_of(s@) is None && match d {
                Some(dx) => forall|dd: crate::model::Document| #[trigger] doc_model(s@, dd) ==> doc_ok(dx, dd),
                None => forall|dd: crate::model::Document| !#[trigger] doc_model(s@, dd),
            } && (d is Some ==> exists|dd: crate::model::Document| #[trigger] doc_model(s@, dd)),
            OutcomeX::ResourceLimit(_) => false,
        },
{
    let (f, fa) = match tree_fuels(s) {
        Some(p) => p,
        None => {
            proof {
                lemma_no_model(s@);
            }
            return OutcomeX::Accepted(None);
        },
    };
    let ev = match doc_tree_parts(s, f, fa) {
        Some(p) => p.4,
        None => {
            proof {
                assert forall|e: RawElement| !#[trigger] doc_tree(s@, e) by {
                    if doc_tree(s@, e) {
                        assert(doc_tree_l(s@, f as nat, fa as nat, e));
                    }
                }
                lemma_no_model(s@);
            }
            return OutcomeX::Accepted(None);
        },
    };
    let ghost e = choose|e: RawElement| #[trigger] doc_tree(s@, e) && evs(ev@) == ser_node(RawNode::Element(e));
    proof {
        lemma_nsc_rule_of(s@, e);
    }
    if let Some(rule) = nsc_violation_x(ev.as_slice()) {
        return OutcomeX::NotWellFormed(rule);
    }
    match document_model(s, f, fa) {
        Some(dx) => OutcomeX::Accepted(Some(dx)),
        None => {
            proof {
                assert(doc_tree_l(s@, f as nat, fa as nat, e));
            }
            OutcomeX::Accepted(None)
        },
    }
}

/// Executable: the outcome of the document `s` with the budget `b`
/// (`outcome::spec_document_result`): each rule in order, by its checker.
#[verifier::spinoff_prover]
pub fn document_result(s: &[u32], b: Budget) -> (r: OutcomeX)
    ensures
        outcome_ok(s@, r, spec_document_result(s@, b)),
{
    let t = le_norm_of(s);
    if !is_document(t.as_slice()) {
        return OutcomeX::NotWellFormed(Rule::P1Document);
    }
    let x = subset_x(t.as_slice());
    if let WfResult::NotWellFormed(rule) = check_int_subset(x.as_slice()) {
        return OutcomeX::NotWellFormed(rule);
    }
    if !is_document_type_match(t.as_slice()) {
        return OutcomeX::NotWellFormed(Rule::WfcElementTypeMatch);
    }
    if !is_document_unique_att_spec(t.as_slice()) {
        return OutcomeX::NotWellFormed(Rule::WfcUniqueAttSpec);
    }
    if !is_entity_declared(t.as_slice()) {
        return OutcomeX::NotWellFormed(Rule::WfcEntityDeclared);
    }
    if !is_parsed_entity(t.as_slice()) {
        return OutcomeX::NotWellFormed(Rule::WfcParsedEntity);
    }
    if !is_no_external_entity_references(t.as_slice()) {
        return OutcomeX::NotWellFormed(Rule::WfcNoExternalEntityReferences);
    }
    if !is_no_lt_in_attribute_values(t.as_slice()) {
        return OutcomeX::NotWellFormed(Rule::WfcNoLtInAttributeValues);
    }
    match check_expansion(t.as_slice(), b) {
        ExpansionResult::NotWellFormed(rule) => {
            return OutcomeX::NotWellFormed(rule);
        },
        ExpansionResult::ResourceLimit(l) => {
            return OutcomeX::ResourceLimit(l);
        },
        ExpansionResult::WithinBudget => {},
    }
    let (q, n) = ns_names_x(s);
    if !q {
        return OutcomeX::NotWellFormed(Rule::NsP7QName);
    }
    if !n {
        return OutcomeX::NotWellFormed(Rule::NsP4NcName);
    }
    if out_of_scope_unread_x(s) {
        return OutcomeX::NotWellFormed(Rule::OutOfScopeUnreadEntity);
    }
    proof {
        lemma_checkable(s@, b);
    }
    let lims = match tree_guard(s, b) {
        Some(v) => v,
        None => {
            proof {
                assert(false);
            }
            return OutcomeX::Accepted(None);
        },
    };
    if lims.0 {
        return OutcomeX::ResourceLimit(Limit::EntityExpansionDepth);
    }
    if lims.1 {
        return OutcomeX::ResourceLimit(Limit::EntityExpansionCount);
    }
    if lims.2 {
        return OutcomeX::ResourceLimit(Limit::EntityExpansionSize);
    }
    tree_steps(s)
}

} // verus!
