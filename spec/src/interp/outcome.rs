//! Proofs about the outcome of a whole document (`crate::outcome`): its choices and quantifiers
//! are those of the document's one split and one tree, so a checker can compute it from the parts
//! the tree builder finds (`interp::doctree::doc_tree_parts`).

#[cfg(verus_only)]
use crate::interp::doctree::lemma_doc_tree_unique;
#[cfg(verus_only)]
use crate::interp::split::lemma_doc_split_unique;
#[cfg(verus_only)]
use crate::namespaces::{nsc_violation, tree_pi_targets, tree_qnames};
#[cfg(verus_only)]
use crate::normalize::le_norm;
#[cfg(verus_only)]
use crate::nsnames::{dtd_ncnames, dtd_qnames};
#[cfg(verus_only)]
use crate::outcome::*;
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

} // verus!
