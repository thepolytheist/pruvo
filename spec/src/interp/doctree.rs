//! The raw tree of a document (decision 0012, PR 4b.4b): a document has at most one
//! (`lemma_doc_tree_unique`), and `doc_tree_events` builds it, as the events of its document
//! element.
//!
//! A tree read through references nested at most `f1` deep is read at any `f2 >= f1`
//! (`lemma_nodes_mono`), so two trees of one document can be compared at one fuel bound, where
//! #72's uniqueness applies; and the document splits one way (`split::lemma_doc_split_unique`).

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::element::{element_at, p_element, p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::expansion::{doc_split_raw, nothing, reference_t};
use crate::interp::build::{EventX, element_events};
#[cfg(verus_only)]
use crate::interp::build::{elf, evs, lemma_l_langs};
#[cfg(verus_only)]
use crate::interp::content::ser_node;
#[cfg(verus_only)]
use crate::interp::content::{lemma_nodes_fun, lemma_ref_nodes, lemma_tu, lemma_tu_element_at, tu};
use crate::interp::entities::{dtd_text_of, is_doc_standalone};
use crate::interp::normalize::le_norm_of;
use crate::interp::split::document_split;
#[cfg(verus_only)]
use crate::interp::traced::*;
#[cfg(verus_only)]
use crate::interp::unique::{anything, lemma_starts};
#[cfg(verus_only)]
use crate::normalize::le_norm;
#[cfg(verus_only)]
use crate::references::p_char_ref;
#[cfg(verus_only)]
use crate::traced::*;
#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- More references read, more trees ----------------------------------------------------------

/// One level of [39] and [43] with more references read.
proof fn lemma_with_ec_sub(ctx: TreeCtx, ec1: Traced<RawNode>, ec2: Traced<RawNode>, el1: Traced<RawNode>, el2: Traced<RawNode>)
    requires
        t_sub(ec1, ec2),
        t_sub(el1, el2),
    ensures
        t_sub(tree_content_with(ec1, el1), tree_content_with(ec2, el2)),
        t_sub(tree_element_with(ctx, ec1, el1), tree_element_with(ctx, ec2, el2)),
{
    let cd = t_opt(t_lang(p_char_data(), text_leaf()));
    let cr = t_lang(p_char_ref(), char_leaf());
    assert(t_sub(cr, cr));
    lemma_t_sub_alt(ec1, cr, ec2, cr);
    let leaves = t_alt(t_lang(p_cd_sect(), cdata_leaf()), t_alt(pi_leaf(), t_lang(p_comment(), comment_leaf())));
    assert(t_sub(leaves, leaves));
    lemma_t_sub_alt(reference_t(char_leaf(), ec1), leaves, reference_t(char_leaf(), ec2), leaves);
    let r1 = t_alt(reference_t(char_leaf(), ec1), leaves);
    let r2 = t_alt(reference_t(char_leaf(), ec2), leaves);
    lemma_t_sub_alt(el1, r1, el2, r2);
    assert(t_sub(cd, cd));
    lemma_t_sub_cat(t_alt(el1, r1), cd, t_alt(el2, r2), cd);
    lemma_t_sub_star(t_cat(t_alt(el1, r1), cd), t_cat(t_alt(el2, r2), cd));
    lemma_t_sub_cat(cd, t_star(t_cat(t_alt(el1, r1), cd)), cd, t_star(t_cat(t_alt(el2, r2), cd)));
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let et = t_lang(p_etag(), nothing::<RawNode>());
    assert(t_sub(st, st));
    assert(t_sub(et, et));
    lemma_t_sub_cat(tree_content_with(ec1, el1), et, tree_content_with(ec2, el2), et);
    lemma_t_sub_cat(st, t_cat(tree_content_with(ec1, el1), et), st, t_cat(tree_content_with(ec2, el2), et));
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    assert(t_sub(a1, a1));
    lemma_t_sub_wrap(a1, a1, w1);
    lemma_t_sub_wrap(t_cat(st, t_cat(tree_content_with(ec1, el1), et)), t_cat(st, t_cat(tree_content_with(ec2, el2), et)), w2);
    lemma_t_sub_alt(
        t_wrap(a1, w1),
        t_wrap(t_cat(st, t_cat(tree_content_with(ec1, el1), et)), w2),
        t_wrap(a1, w1),
        t_wrap(t_cat(st, t_cat(tree_content_with(ec2, el2), et)), w2),
    );
}

/// [39] and [43], at each depth, with more references read.
pub proof fn lemma_ec_sub(ctx: TreeCtx, ec1: Traced<RawNode>, ec2: Traced<RawNode>, d: nat)
    requires
        t_sub(ec1, ec2),
    ensures
        t_sub(tree_element_at(ctx, ec1, d), tree_element_at(ctx, ec2, d)),
        t_sub(tree_content_with(ec1, tree_element_at(ctx, ec1, d)), tree_content_with(ec2, tree_element_at(ctx, ec2, d))),
    decreases d,
{
    if d > 0 {
        let d1 = (d - 1) as nat;
        lemma_ec_sub(ctx, ec1, ec2, d1);
        lemma_with_ec_sub(ctx, ec1, ec2, tree_element_at(ctx, ec1, d1), tree_element_at(ctx, ec2, d1));
        assert(tree_element_at(ctx, ec1, d) == tree_element_with(ctx, ec1, tree_element_at(ctx, ec1, d1)));
        assert(tree_element_at(ctx, ec2, d) == tree_element_with(ctx, ec2, tree_element_at(ctx, ec2, d1)));
    } else {
        assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] tree_element_at(ctx, ec1, d)(s, o) implies tree_element_at(ctx, ec2, d)(s, o) by {}
    }
    lemma_with_ec_sub(ctx, ec1, ec2, tree_element_at(ctx, ec1, d), tree_element_at(ctx, ec2, d));
}

/// The nodes read through references nested at most `f1` deep are read at `f2 >= f1`.
pub proof fn lemma_nodes_mono(ctx: TreeCtx, f1: nat, f2: nat)
    requires
        f1 <= f2,
    ensures
        forall|n: Seq<u32>, ns: Seq<RawNode>| #[trigger] nodes_at(ctx, f1)(n, ns) ==> nodes_at(ctx, f2)(n, ns),
        t_sub(ref_nodes(nodes_at(ctx, f1)), ref_nodes(nodes_at(ctx, f2))),
    decreases f1,
{
    if f1 > 0 {
        let g1 = (f1 - 1) as nat;
        let g2 = (f2 - 1) as nat;
        lemma_nodes_mono(ctx, g1, g2);
        let ec1 = ref_nodes(nodes_at(ctx, g1));
        let ec2 = ref_nodes(nodes_at(ctx, g2));
        assert(nodes_at(ctx, f1) == nodes_with(ctx, nodes_at(ctx, g1)));
        assert(nodes_at(ctx, f2) == nodes_with(ctx, nodes_at(ctx, g2)));
        assert forall|n: Seq<u32>, ns: Seq<RawNode>| #[trigger] nodes_at(ctx, f1)(n, ns) implies nodes_at(ctx, f2)(n, ns) by {
            if exists|r: Seq<u32>| crate::expansion::rt_of(ctx.x, n, r) {
                let r = choose|r: Seq<u32>| crate::expansion::rt_of(ctx.x, n, r) && tree_content_t(ctx, ec1)(r, ns);
                let d = choose|d: nat| #[trigger] tree_content_with(ec1, tree_element_at(ctx, ec1, d))(r, ns);
                lemma_ec_sub(ctx, ec1, ec2, d);
                assert(tree_content_with(ec2, tree_element_at(ctx, ec2, d))(r, ns));
            }
        }
    }
}

// --- One tree -----------------------------------------------------------------------------------

/// The element of a split, as [39] traced to nodes with references read at most `f` deep, is a
/// [39] `element`.
pub(crate) proof fn lemma_tree_is_element(ctx: TreeCtx, f: nat, w: Seq<u32>, o: Seq<RawNode>) -> (d: nat)
    requires
        tree_element_t(ctx, ref_nodes(nodes_at(ctx, f)))(w, o),
    ensures
        tree_element_at(ctx, ref_nodes(nodes_at(ctx, f)), d)(w, o),
        p_element()(w),
{
    let ec = ref_nodes(nodes_at(ctx, f));
    let d = choose|d: nat| #[trigger] tree_element_at(ctx, ec, d)(w, o);
    lemma_nodes_fun(ctx, f);
    lemma_ref_nodes(nodes_at(ctx, f));
    lemma_tu_element_at(ctx, ec, d);
    assert(element_at(d)(w));
    d
}

/// Two element nodes of one string, read at two fuel bounds and two depths, are the same.
pub(crate) proof fn lemma_tree_one(ctx: TreeCtx, w: Seq<u32>, f1: nat, d1: nat, x1: RawNode, f2: nat, d2: nat, x2: RawNode)
    requires
        tree_element_at(ctx, ref_nodes(nodes_at(ctx, f1)), d1)(w, seq![x1]),
        tree_element_at(ctx, ref_nodes(nodes_at(ctx, f2)), d2)(w, seq![x2]),
        x1 is Element,
        x2 is Element,
    ensures
        x1 == x2,
{
    let f: nat = if f1 <= f2 { f2 } else { f1 };
    let d: nat = if d1 <= d2 { d2 } else { d1 };
    let ec = ref_nodes(nodes_at(ctx, f));
    lemma_nodes_mono(ctx, f1, f);
    lemma_nodes_mono(ctx, f2, f);
    lemma_ec_sub(ctx, ref_nodes(nodes_at(ctx, f1)), ec, d1);
    lemma_ec_sub(ctx, ref_nodes(nodes_at(ctx, f2)), ec, d2);
    crate::interp::tree::lemma_tree_at_mono(ctx, ec, d1, d);
    crate::interp::tree::lemma_tree_at_mono(ctx, ec, d2, d);
    let a = tree_element_at(ctx, ec, d);
    assert(a(w, seq![x1]));
    assert(a(w, seq![x2]));
    lemma_nodes_fun(ctx, f);
    lemma_ref_nodes(nodes_at(ctx, f));
    lemma_tu_element_at(ctx, ec, d);
    assert(tu(a, anything()));
    assert(w.subrange(0, w.len() as int) =~= w);
    lemma_starts(anything(), w, w.len() as int, w.len() as int);
    lemma_tu(a, anything(), w, 0, w.len() as int, w.len() as int, seq![x1], seq![x2]);
    crate::interp::build::lemma_mt_one(x1);
    crate::interp::build::lemma_mt_one(x2);
    assert(seq![x1][0] == x1);
}

/// A document has at most one raw tree (decision 0012, point 8).
pub proof fn lemma_doc_tree_unique(s: Seq<u32>, e1: RawElement, e2: RawElement)
    requires
        doc_tree(s, e1),
        doc_tree(s, e2),
    ensures
        e1 == e2,
{
    let t = crate::normalize::le_norm(s);
    let (x1, i1, j1, f1) = choose|x0: Seq<u32>, i: int, j: int, f: nat|
        #![trigger doc_split_raw(t, x0, i, j), nodes_at(tree_ctx(t, x0), f)]
        doc_split_raw(t, x0, i, j) && tree_element_t(tree_ctx(t, x0), ref_nodes(nodes_at(tree_ctx(t, x0), f)))(
            t.subrange(i, j),
            seq![RawNode::Element(e1)],
        );
    let (x2, i2, j2, f2) = choose|x0: Seq<u32>, i: int, j: int, f: nat|
        #![trigger doc_split_raw(t, x0, i, j), nodes_at(tree_ctx(t, x0), f)]
        doc_split_raw(t, x0, i, j) && tree_element_t(tree_ctx(t, x0), ref_nodes(nodes_at(tree_ctx(t, x0), f)))(
            t.subrange(i, j),
            seq![RawNode::Element(e2)],
        );
    let d1 = lemma_tree_is_element(tree_ctx(t, x1), f1, t.subrange(i1, j1), seq![RawNode::Element(e1)]);
    let d2 = lemma_tree_is_element(tree_ctx(t, x2), f2, t.subrange(i2, j2), seq![RawNode::Element(e2)]);
    crate::interp::split::lemma_doc_split_unique(t, x1, i1, j1, x2, i2, j2);
    lemma_tree_one(tree_ctx(t, x1), t.subrange(i1, j1), f1, d1, RawNode::Element(e1), f2, d2, RawNode::Element(e2));
}

// --- The executable ----------------------------------------------------------------------------

/// `doc_tree` as the builder reads it: the element of the document's split in the builder grammar,
/// with references nested at most `f` deep and attribute values normalized within the fuel bound
/// `fa` (`build::elf`).
pub open spec fn doc_tree_l(s: Seq<u32>, f: nat, fa: nat, e: RawElement) -> bool {
    let t = le_norm(s);
    exists|x0: Seq<u32>, i: int, j: int, d: nat|
        #![trigger doc_split_raw(t, x0, i, j), elf(tree_ctx(t, x0), fa, f, d)]
        doc_split_raw(t, x0, i, j) && elf(tree_ctx(t, x0), fa, f, d)(t.subrange(i, j), seq![RawNode::Element(e)])
}

/// A trace of [39] is one element node.
pub(crate) proof fn lemma_tree_node(ctx: TreeCtx, ec: Traced<RawNode>, d: nat, w: Seq<u32>, o: Seq<RawNode>)
    requires
        tree_element_at(ctx, ec, d)(w, o),
    ensures
        o.len() == 1,
        o[0] is Element,
{
    assert(d > 0);
    assert(tree_element_at(ctx, ec, d) == tree_element_with(ctx, ec, tree_element_at(ctx, ec, (d - 1) as nat)));
}

/// The builder grammar's element at `w` is the tree's, and a [39] `element`.
proof fn lemma_elf_tree(ctx: TreeCtx, fa: nat, f: nat, d: nat, w: Seq<u32>, o: Seq<RawNode>)
    requires
        elf(ctx, fa, f, d)(w, o),
    ensures
        tree_element_t(ctx, ref_nodes(nodes_at(ctx, f)))(w, o),
        tree_element_at(ctx, ref_nodes(nodes_at(ctx, f)), d)(w, o),
        p_element()(w),
        o.len() == 1,
        o[0] is Element,
{
    let ec2 = ref_nodes(nodes_at(ctx, f));
    crate::interp::treel::lemma_nodes_l_sub(ctx, fa, f);
    crate::interp::treel::lemma_element_l_sub(ctx, fa, crate::interp::treel::ecl(ctx, fa, f), ec2, d);
    assert(tree_element_at(ctx, ec2, d)(w, o));
    lemma_tree_node(ctx, ec2, d, w, o);
    lemma_l_langs(ctx, fa, f, d);
    assert(element_at(d)(w));
}

/// Executable: the raw tree of the document `s` (`tree::doc_tree`), as the events of its document
/// element (`content::ser_node`), with references read through references nested at most `f`
/// deep and attribute values normalized within the fuel bound `fa`.
///
/// The tree is read from the line-end-normalized document (`le_norm`), as `doc_tree` reads it.
/// When it returns events, they are those of the document's only tree; it returns `None` exactly
/// when the builder grammar finds no tree within the fuel bounds (`doc_tree_l`). Like
/// `build::element_events`, it is for a document whose expansion is within budget
/// (`spec_expansion_result`, decision 0012, point 7).
#[allow(clippy::manual_map)]
pub fn doc_tree_events(s: &[u32], f: usize, fa: usize) -> (r: Option<Vec<EventX>>)
    ensures
        r.is_some() ==> exists|e: RawElement|
            #[trigger] doc_tree(s@, e) && doc_tree_l(s@, f as nat, fa as nat, e) && evs(r.unwrap()@) == ser_node(RawNode::Element(e)),
        r.is_some() ==> forall|e: RawElement| #[trigger] doc_tree(s@, e) ==> evs(r.unwrap()@) == ser_node(RawNode::Element(e)),
        r.is_none() ==> forall|e: RawElement| !#[trigger] doc_tree_l(s@, f as nat, fa as nat, e),
{
    match doc_tree_parts(s, f, fa) {
        Some((_, _, _, _, ev)) => Some(ev),
        None => None,
    }
}

/// The line-end-normalized document, its internal subset, the bounds of its document element and
/// the element's events (`doc_tree_parts`).
pub type TreeParts = (Vec<u32>, Vec<u32>, usize, usize, Vec<EventX>);

/// `t` is the line-end-normalized document `s`, split at its document element `t[i..j]` with the
/// internal subset `x` (`expansion::doc_split_raw`).
#[verifier::opaque]
pub open spec fn split_at_element(s: Seq<u32>, t: Seq<u32>, x: Seq<u32>, i: int, j: int) -> bool {
    &&& t == le_norm(s)
    &&& 0 <= i <= j <= t.len()
    &&& doc_split_raw(t, x, i, j)
    &&& p_element()(t.subrange(i, j))
}

/// `doc_tree_events`, with the line-end-normalized document and its split at the document element
/// (`expansion::doc_split_raw`), for callers that read the rest of the document.
#[allow(clippy::manual_map)]
pub(crate) fn doc_tree_parts(s: &[u32], f: usize, fa: usize) -> (res: Option<TreeParts>)
    ensures
        res.is_some() ==> split_at_element(s@, res.unwrap().0@, res.unwrap().1@, res.unwrap().2 as int, res.unwrap().3 as int),
        res.is_some() ==> exists|e: RawElement|
            #[trigger] doc_tree(s@, e) && doc_tree_l(s@, f as nat, fa as nat, e) && evs(res.unwrap().4@) == ser_node(RawNode::Element(e)),
        res.is_some() ==> forall|e: RawElement| #[trigger] doc_tree(s@, e) ==> evs(res.unwrap().4@) == ser_node(RawNode::Element(e)),
        res.is_none() ==> forall|e: RawElement| !#[trigger] doc_tree_l(s@, f as nat, fa as nat, e),
{
    let t = le_norm_of(s);
    let (x0, i, j) = match document_split(t.as_slice()) {
        Some(p) => p,
        None => {
            proof {
                assert forall|e: RawElement| !#[trigger] doc_tree_l(s@, f as nat, fa as nat, e) by {
                    if doc_tree_l(s@, f as nat, fa as nat, e) {
                        let (x2, i2, j2, d) = choose|x2: Seq<u32>, i2: int, j2: int, d: nat|
                            #![trigger doc_split_raw(t@, x2, i2, j2), elf(tree_ctx(t@, x2), fa as nat, f as nat, d)]
                            doc_split_raw(t@, x2, i2, j2) && elf(tree_ctx(t@, x2), fa as nat, f as nat, d)(
                                t@.subrange(i2, j2),
                                seq![RawNode::Element(e)],
                            );
                        lemma_elf_tree(tree_ctx(t@, x2), fa as nat, f as nat, d, t@.subrange(i2, j2), seq![RawNode::Element(e)]);
                    }
                }
            }
            return None;
        },
    };
    let sa = is_doc_standalone(t.as_slice());
    let x = dtd_text_of(sa, x0.as_slice(), Ghost(t@));
    let ghost ctx = tree_ctx(t@, x0@);
    let w = slice_subrange(t.as_slice(), i, j);
    let r = element_events(sa, x0.as_slice(), x.as_slice(), w, f, fa);
    let ghost tv = t@;
    proof {
        assert(ctx == TreeCtx { sa, x0: x0@, x: x@ });
        assert(w@ == t@.subrange(i as int, j as int));
        if r.is_some() {
            let xn = choose|xn: RawNode| #[trigger] elf(ctx, fa as nat, f as nat, w@.len())(w@, seq![xn]) && evs(r.unwrap()@) == ser_node(xn);
            lemma_elf_tree(ctx, fa as nat, f as nat, w@.len(), w@, seq![xn]);
            assert(seq![xn][0] == xn);
            let e = xn->Element_0;
            assert(xn == RawNode::Element(e));
            assert(doc_tree_l(s@, f as nat, fa as nat, e));
            assert(nodes_at(tree_ctx(t@, x0@), f as nat) == nodes_at(ctx, f as nat));
            assert(doc_tree(s@, e));
            assert forall|e2: RawElement| #[trigger] doc_tree(s@, e2) implies evs(r.unwrap()@) == ser_node(RawNode::Element(e2)) by {
                lemma_doc_tree_unique(s@, e, e2);
            }
        } else {
            assert forall|e: RawElement| !#[trigger] doc_tree_l(s@, f as nat, fa as nat, e) by {
                if doc_tree_l(s@, f as nat, fa as nat, e) {
                    let (x2, i2, j2, d) = choose|x2: Seq<u32>, i2: int, j2: int, d: nat|
                        #![trigger doc_split_raw(t@, x2, i2, j2), elf(tree_ctx(t@, x2), fa as nat, f as nat, d)]
                        doc_split_raw(t@, x2, i2, j2) && elf(tree_ctx(t@, x2), fa as nat, f as nat, d)(
                            t@.subrange(i2, j2),
                            seq![RawNode::Element(e)],
                        );
                    lemma_elf_tree(tree_ctx(t@, x2), fa as nat, f as nat, d, t@.subrange(i2, j2), seq![RawNode::Element(e)]);
                    crate::interp::split::lemma_doc_split_unique(t@, x0@, i as int, j as int, x2, i2, j2);
                    assert(elf(ctx, fa as nat, f as nat, d)(w@, seq![RawNode::Element(e)]));
                }
            }
        }
    }
    proof {
        reveal(split_at_element);
    }
    match r {
        Some(ev) => Some((t, x0, i, j, ev)),
        None => None,
    }
}

} // verus!
