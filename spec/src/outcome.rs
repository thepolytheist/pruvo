//! The outcome of a whole document (decision 0012, point 7): every rule of the spec, in order,
//! and the document as a `model::Document` when none fails.
//!
//! Every rule reads the document with its line ends normalized, `le_norm(s)`: XML 1.0 (Fifth
//! Edition) §2.11, "as if it normalized all line breaks ... on input, before parsing" (ledger 0029,
//! amending decision 0012, point 1). The tree, its names and the namespace constraints read it
//! there too, as `tree::doc_tree` and `docmodel::doc_model` do.

#[cfg(verus_only)]
use crate::defaults::tree_measures;
#[cfg(verus_only)]
use crate::docmodel::doc_model;
#[cfg(verus_only)]
use crate::document::p_document;
#[cfg(verus_only)]
use crate::dtd::spec_int_subset_result;
#[cfg(verus_only)]
use crate::element::{p_element, wfc_element_type_match, wfc_unique_att_spec};
#[cfg(verus_only)]
use crate::encoding::bytes_chars;
#[cfg(verus_only)]
use crate::entities::{
    wfc_entity_declared, wfc_no_external_entity_references, wfc_no_lt_in_attribute_values,
    wfc_parsed_entity,
};
#[cfg(verus_only)]
use crate::expansion::{Budget, doc_split_raw, over, spec_expansion_result};
#[cfg(verus_only)]
use crate::grammar::{cat, star};
#[cfg(verus_only)]
use crate::model::{Document, Limit, Outcome};
#[cfg(verus_only)]
use crate::namespaces::{misc_pi_targets, nsc_violation, tree_pi_targets, tree_qnames};
#[cfg(verus_only)]
use crate::normalize::le_norm;
#[cfg(verus_only)]
use crate::nsnames::{dtd_ncnames, dtd_qnames};
#[cfg(verus_only)]
use crate::prolog::{p_misc, p_prolog};
#[cfg(verus_only)]
use crate::rules::Rule;
#[cfg(verus_only)]
use crate::tree::{RawElement, doc_tree, entities_element_type_match, out_of_scope_unread};
use vstd::prelude::*;

verus! {

// --- The parts of a document --------------------------------------------------------------------

/// The document `s` splits at its document element `s[i..j]`, with the internal subset `x`
/// (`expansion::doc_split_raw`, XML 1.0 (Fifth Edition) §2.1, production [1]). There is at most one
/// such split (`interp::split::lemma_doc_split_unique`).
pub open spec fn split_at(s: Seq<u32>, x: Seq<u32>, i: int, j: int) -> bool {
    doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j))
}

/// The internal subset of the document `s` (empty when it has none, or when `s` is not a
/// [1] `document`).
pub open spec fn subset_of(s: Seq<u32>) -> Seq<u32> {
    if exists|x: Seq<u32>, i: int, j: int| #[trigger] split_at(s, x, i, j) {
        let (x, i, j) = choose|x: Seq<u32>, i: int, j: int| #[trigger] split_at(s, x, i, j);
        x
    } else {
        Seq::empty()
    }
}

// --- The two name rules on the whole document (NS §7, decision 0011, point 2) ----------------------

/// `NS-P-7-QNAME` on the document `s`: on `le_norm(s)`, the `doctypedecl` name and the element and
/// attribute names of the DTD, as written and as read (`nsnames::dtd_qnames`), and those of its
/// tree (`namespaces::tree_qnames`), match [7] `QName`.
pub open spec fn ns_qnames(s: Seq<u32>) -> bool {
    let t = le_norm(s);
    &&& forall|x: Seq<u32>, i: int, j: int| #[trigger] split_at(t, x, i, j) ==> dtd_qnames(t, x, i)
    &&& forall|e: RawElement| #[trigger] doc_tree(s, e) ==> tree_qnames(e)
}

/// `NS-P-4-NCNAME` on the document `s`: on `le_norm(s)`, the other names of the DTD and the
/// names of the references (`nsnames::dtd_ncnames`), and the PI targets in its tree and around its
/// document element (`namespaces::tree_pi_targets`, `misc_pi_targets`), match [4] `NCName`.
pub open spec fn ns_ncnames(s: Seq<u32>) -> bool {
    let t = le_norm(s);
    &&& forall|x: Seq<u32>, i: int, j: int| #[trigger] split_at(t, x, i, j) ==> dtd_ncnames(t, x, i, j)
    &&& forall|e: RawElement| #[trigger] doc_tree(s, e) ==> tree_pi_targets(e)
    &&& forall|d: Document| #[trigger] doc_model(s, d) ==> misc_pi_targets(d.misc_before_root) && misc_pi_targets(
        d.misc_after_root,
    )
}

// --- The budget over the tree (decision 0012, point 3) -------------------------------------------

/// The measures of the tree of the document `s` (`defaults::tree_measures`) exceed the budget's
/// limit `l`.
pub open spec fn tree_exceeds(s: Seq<u32>, b: Budget, l: Limit) -> bool {
    exists|m: (nat, nat, nat)| #[trigger] tree_measures(s, m) && over(l, m, b)
}

// --- The outcome -----------------------------------------------------------------------------------

/// The first of the four namespace constraints the tree of `s` breaks (`namespaces::nsc_violation`),
/// in the order of decision 0011, point 4.
pub open spec fn nsc_rule_of(s: Seq<u32>) -> Option<Rule> {
    if exists|e: RawElement| #[trigger] doc_tree(s, e) {
        nsc_violation(choose|e: RawElement| #[trigger] doc_tree(s, e))
    } else {
        None
    }
}

/// The document `s` as a `model::Document` (`docmodel::doc_model`), if it has one.
pub open spec fn document_of(s: Seq<u32>) -> Document {
    choose|d: Document| #[trigger] doc_model(s, d)
}

/// The outcome of a document stopped by the rule `r`: `Unsupported` for the two `OUT-OF-SCOPE` rules,
/// which are not well-formedness rules (decision 0031), and `NotWellFormed` for every other.
pub open spec fn rejected(r: Rule) -> Outcome {
    if r == Rule::OutOfScopeUnreadEntity || r == Rule::OutOfScopeEncoding {
        Outcome::Unsupported(r)
    } else {
        Outcome::NotWellFormed(r)
    }
}

/// The outcome of the document `s` with the budget `b` (decision 0012, point 7), read with its line
/// ends normalized, `t = le_norm(s)` (§2.11, ledger 0029). In order:
///
/// 1. the XML 1.0 rules on `t` as the W3C suite harness checks them: [1] `document`; the internal
///    subset (`dtd::spec_int_subset_result`: [28b], WFC PEs in Internal Subset); WFC Element Type
///    Match and Unique Att Spec on the document element, read as [22] `prolog`, the element,
///    `Misc*` (as `interp::document::is_document_type_match` and `is_document_unique_att_spec`
///    check them); Entity Declared, Parsed Entity, No External Entity References and No < in
///    Attribute Values on the document element; then the expansion of the document's entities
///    with the budget (`expansion::spec_expansion_result`); then WFC Element Type Match in the
///    replacement texts read in content (`tree::entities_element_type_match`, ledger 0042);
/// 2. Namespaces in XML 1.0 (Third Edition) §7: `NS-P-7-QNAME` (`ns_qnames`), then
///    `NS-P-4-NCNAME` (`ns_ncnames`), decision 0011, point 4;
/// 3. `OUT-OF-SCOPE-UNREAD-ENTITY` (`tree::out_of_scope_unread`, decision 0012, point 5), whose
///    outcome is `Unsupported` (decision 0031);
/// 4. the budget over the tree's measures on `t` (`tree_exceeds`): depth, count, size;
/// 5. the namespace constraints (`nsc_rule_of`);
/// 6. the document (`document_of`).
///
/// A document that passes steps 1 to 4 has exactly one tree (decision 0012, point 8), so step 6
/// names a document: `interp::doctree::lemma_doc_tree_unique` proves there is at most one; that
/// there is one is the completeness proof of the tree builder (decision 0012, PR 4b.4c).
pub open spec fn spec_document_result(s: Seq<u32>, b: Budget) -> Outcome {
    let t = le_norm(s);
    if !p_document()(t) {
        Outcome::NotWellFormed(Rule::P1Document)
    } else if spec_int_subset_result(subset_of(t)) is NotWellFormed {
        Outcome::NotWellFormed(spec_int_subset_result(subset_of(t))->NotWellFormed_0)
    } else if !cat(p_prolog(), cat(wfc_element_type_match(), star(p_misc())))(t) {
        Outcome::NotWellFormed(Rule::WfcElementTypeMatch)
    } else if !cat(p_prolog(), cat(wfc_unique_att_spec(), star(p_misc())))(t) {
        Outcome::NotWellFormed(Rule::WfcUniqueAttSpec)
    } else if !wfc_entity_declared()(t) {
        Outcome::NotWellFormed(Rule::WfcEntityDeclared)
    } else if !wfc_parsed_entity()(t) {
        Outcome::NotWellFormed(Rule::WfcParsedEntity)
    } else if !wfc_no_external_entity_references()(t) {
        Outcome::NotWellFormed(Rule::WfcNoExternalEntityReferences)
    } else if !wfc_no_lt_in_attribute_values()(t) {
        Outcome::NotWellFormed(Rule::WfcNoLtInAttributeValues)
    } else if spec_expansion_result(t, b) is NotWellFormed {
        Outcome::NotWellFormed(spec_expansion_result(t, b)->NotWellFormed_0)
    } else if spec_expansion_result(t, b) is ResourceLimit {
        Outcome::ResourceLimit(spec_expansion_result(t, b)->ResourceLimit_0)
    } else if !entities_element_type_match(s) {
        Outcome::NotWellFormed(Rule::WfcElementTypeMatch)
    } else if !ns_qnames(s) {
        Outcome::NotWellFormed(Rule::NsP7QName)
    } else if !ns_ncnames(s) {
        Outcome::NotWellFormed(Rule::NsP4NcName)
    } else if out_of_scope_unread(s) {
        Outcome::Unsupported(Rule::OutOfScopeUnreadEntity)
    } else if tree_exceeds(t, b, Limit::EntityExpansionDepth) {
        Outcome::ResourceLimit(Limit::EntityExpansionDepth)
    } else if tree_exceeds(t, b, Limit::EntityExpansionCount) {
        Outcome::ResourceLimit(Limit::EntityExpansionCount)
    } else if tree_exceeds(t, b, Limit::EntityExpansionSize) {
        Outcome::ResourceLimit(Limit::EntityExpansionSize)
    } else if nsc_rule_of(s) is Some {
        Outcome::NotWellFormed(nsc_rule_of(s)->Some_0)
    } else {
        Outcome::Accepted(document_of(s))
    }
}

/// The outcome of a document given as bytes, XML 1.0 (Fifth Edition) §4.3.3 (decision 0014,
/// point 1): the rule of the encoding layer it breaks (`encoding::bytes_chars`), `Unsupported` when
/// that is `OUT-OF-SCOPE-ENCODING` (`rejected`, decision 0031), else the outcome of its characters
/// (`spec_document_result`).
pub open spec fn spec_bytes_result(x: Seq<u8>, b: Budget) -> Outcome {
    match bytes_chars(x) {
        Err(rule) => rejected(rule),
        Ok(s) => spec_document_result(s, b),
    }
}

} // verus!
