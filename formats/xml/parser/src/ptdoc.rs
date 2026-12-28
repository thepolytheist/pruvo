//! **The document's tree** (decision 0018, step 6: `tree::doc_tree`): what the tree walk
//! (`pwalk::tree_walk`) returns at the document's one split is the document's tree, and the walk
//! finds it whenever the document has one.

#[cfg(verus_only)]
use crate::pframe::G;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::doc_split_raw;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treefuel::{covers, covers_x};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treel::att_x;
#[cfg(verus_only)]
use pruvo_xml_spec::normalize::le_norm;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{RawElement, RawNode, doc_tree, tree_ctx};
use vstd::prelude::*;

verus! {

/// The walk's texts are those of the document `s0` at its split `(x0, i0, e0)`.
pub open spec fn g_doc(g: G, s0: Seq<u32>, x0: Seq<u32>) -> bool {
    &&& g.t == le_norm(s0)
    &&& g.ctx == tree_ctx(g.t, x0)
    &&& doc_split_raw(g.t, x0, g.i0, g.e0)
    &&& pruvo_xml_spec::element::p_element()(g.t.subrange(g.i0, g.e0))
}

/// **What the walk returns is the document's tree**: an element node its document element reads as
/// at the walk's depth of references.
pub proof fn lemma_walk_tree(g: G, s0: Seq<u32>, x0: Seq<u32>, e: RawElement, d: nat)
    requires
        g_doc(g, s0, x0),
        crate::pframe::elf(g.ctx, g.f0, d)(g.t.subrange(g.i0, g.e0), seq![RawNode::Element(e)]),
    ensures
        doc_tree(s0, e),
{
    let t = g.t;
    assert(pruvo_xml_spec::tree::tree_element_t(g.ctx, crate::pframe::ecf(g.ctx, g.f0))(t.subrange(g.i0, g.e0), seq![RawNode::Element(e)]));
    assert(doc_split_raw(t, x0, g.i0, g.e0) && pruvo_xml_spec::tree::nodes_at(tree_ctx(t, x0), g.f0) == pruvo_xml_spec::tree::nodes_at(
        tree_ctx(t, x0),
        g.f0,
    ));
}

/// **The walk's trace exists when the document has a tree**, at a depth of references covering
/// every name that reads nodes, and a depth of attribute values covering the names every value is
/// read over.
pub proof fn lemma_tree_hyp(g: G, s0: Seq<u32>, x0: Seq<u32>, e: RawElement, all: Seq<Seq<u32>>)
    requires
        g_doc(g, s0, x0),
        doc_tree(s0, e),
        covers(g.ctx, all),
        all.len() <= g.f0,
        forall|x: Seq<u32>| #[trigger] att_x(g.ctx, x) ==> exists|al: Seq<Seq<u32>>| covers_x(x, al) && al.len() <= g.fa,
    ensures
        crate::pcomp::tree_hyp(g),
{
    let t = g.t;
    pruvo_xml_spec::interp::treefuel::lemma_doc_tree_complete(s0, e, x0, g.i0, g.e0, all, g.f0, g.fa);
    let (x1, i1, j1, d) = choose|x1: Seq<u32>, i1: int, j1: int, d: nat|
        doc_split_raw(t, x1, i1, j1) && pruvo_xml_spec::interp::build::elf(tree_ctx(t, x1), g.fa, g.f0, d)(
            t.subrange(i1, j1),
            seq![RawNode::Element(e)],
        );
    pruvo_xml_spec::interp::build::lemma_l_langs(tree_ctx(t, x1), g.fa, g.f0, d);
    assert(pruvo_xml_spec::element::element_at(d)(t.subrange(i1, j1)));
    assert(pruvo_xml_spec::element::p_element()(t.subrange(i1, j1)));
    pruvo_xml_spec::interp::split::lemma_doc_split_unique(t, x0, g.i0, g.e0, x1, i1, j1);
    assert(pruvo_xml_spec::interp::build::elf(g.ctx, g.fa, g.f0, d)(g.t.subrange(g.i0, g.e0), seq![RawNode::Element(e)]));
}

} // verus!
