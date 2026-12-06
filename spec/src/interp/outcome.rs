//! Proofs about the outcome of a whole document (`crate::outcome`): its choices and quantifiers
//! are those of the document's one split and one tree, so a checker can compute it from the parts
//! the tree builder finds (`interp::doctree::doc_tree_parts`). `ns_names_x` decides the two
//! namespace name rules, `NS-P-7-QNAME` and `NS-P-4-NCNAME`, on a whole document.

#[cfg(verus_only)]
use crate::docmodel::doc_model;
#[cfg(verus_only)]
use crate::interp::build::evs;
#[cfg(verus_only)]
use crate::interp::content::ser_node;
#[cfg(verus_only)]
use crate::interp::docmodel::{doc_ok, miscs_xv};
use crate::interp::docmodel::{document_model, misc_pi_targets_x};
#[cfg(verus_only)]
use crate::interp::doctree::doc_tree_l;
use crate::interp::doctree::doc_tree_parts;
#[cfg(verus_only)]
use crate::interp::doctree::lemma_doc_tree_unique;
use crate::interp::entities::{dtd_text_of, is_doc_standalone};
use crate::interp::namespaces::{tree_pi_targets_x, tree_qnames_x};
use crate::interp::normalize::le_norm_of;
use crate::interp::nsnames::{dtd_ncnames_x, dtd_qnames_x};
use crate::interp::split::document_split;
#[cfg(verus_only)]
use crate::interp::split::lemma_doc_split_unique;
use crate::interp::treefuel::tree_fuels;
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

} // verus!
