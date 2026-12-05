//! The tree grammar as the builder reads it (decision 0012, PR 4b.3b): `tree::tree_element_with`
//! and `tree::tree_content_with` with attribute values normalized within a fuel bound `fa`
//! (`attrs::tag_attributes_l`) and only legal character references (WFC Legal Character, §4.1).
//!
//! The builder (`interp::build`) decides exactly these traces. Each of them is a trace of the
//! tree grammar (`lemma_element_l_sub`, `lemma_nodes_l_sub`), so it is the one tree
//! (`interp::content`).

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::entities::{ge_declared_in, predefined_entity};
#[cfg(verus_only)]
use crate::expansion::{nothing, predefined_char, reference_t, rt_of};
#[cfg(verus_only)]
use crate::interp::attrs::{lemma_ta_body_l_sub, ta_body_l, tag_attributes_l};
#[cfg(verus_only)]
use crate::interp::content::item_t;
#[cfg(verus_only)]
use crate::interp::traced::*;
#[cfg(verus_only)]
use crate::interp::tree::{rest_item, tree_item};
#[cfg(verus_only)]
use crate::references::{p_char_ref, wfc_legal_character};
#[cfg(verus_only)]
use crate::traced::*;
#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;

verus! {

// --- The grammar ---------------------------------------------------------------------------------

/// `tree::element_node`, with the attributes' values normalized within the fuel bound `fa`.
pub open spec fn element_node_l(ctx: TreeCtx, fa: nat, s: Seq<u32>, inner: Seq<RawNode>, x: RawNode) -> bool {
    exists|e: RawElement|
        #![trigger tag_attributes_l(ctx, fa, s, e.name, e.attributes)]
        x == RawNode::Element(e) && tag_attributes_l(ctx, fa, s, e.name, e.attributes) && e.children == merge_text(inner)
}

/// A [66] `CharRef` to a legal character as a text node.
pub open spec fn char_leaf_l() -> Traced<RawNode> {
    |s: Seq<u32>, o: Seq<RawNode>| p_char_ref()(s) && wfc_legal_character(s) && o == char_leaf()(s)
}

/// The items of [43], with only legal character references.
pub open spec fn item_l(ec: Traced<RawNode>, el: Traced<RawNode>) -> Traced<RawNode> {
    t_alt(
        el,
        t_alt(
            t_alt(ec, char_leaf_l()),
            t_alt(t_lang(p_cd_sect(), cdata_leaf()), t_alt(pi_leaf(), t_lang(p_comment(), comment_leaf()))),
        ),
    )
}

/// An item and `CharData?` after it.
pub open spec fn tree_item_l(ec: Traced<RawNode>, el: Traced<RawNode>) -> Traced<RawNode> {
    t_cat(item_l(ec, el), t_opt(t_lang(p_char_data(), text_leaf())))
}

/// `tree::tree_content_with`, with only legal character references.
pub open spec fn content_l(ec: Traced<RawNode>, el: Traced<RawNode>) -> Traced<RawNode> {
    t_cat(t_opt(t_lang(p_char_data(), text_leaf())), t_star(tree_item_l(ec, el)))
}

/// The wrapper of an empty-element tag.
pub open spec fn wrap1_l(ctx: TreeCtx, fa: nat) -> spec_fn(Seq<u32>, Seq<RawNode>, RawNode) -> bool {
    |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node_l(ctx, fa, s, inner, x)
}

/// The wrapper of a start tag, content and end tag.
pub open spec fn wrap2_l(ctx: TreeCtx, fa: nat) -> spec_fn(Seq<u32>, Seq<RawNode>, RawNode) -> bool {
    |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node_l(ctx, fa, s.subrange(0, i), inner, x)
}

/// `tree::tree_element_with`, read as the builder reads it.
pub open spec fn element_with_l(ctx: TreeCtx, fa: nat, ec: Traced<RawNode>, el: Traced<RawNode>) -> Traced<RawNode> {
    t_alt(
        t_wrap(t_lang(p_empty_elem_tag(), nothing()), wrap1_l(ctx, fa)),
        t_wrap(t_cat(t_lang(p_stag(), nothing()), t_cat(content_l(ec, el), t_lang(p_etag(), nothing()))), wrap2_l(ctx, fa)),
    )
}

/// Elements nested at most `d` deep.
pub open spec fn element_at_l(ctx: TreeCtx, fa: nat, ec: Traced<RawNode>, d: nat) -> Traced<RawNode>
    decreases d,
{
    if d == 0 {
        |s: Seq<u32>, o: Seq<RawNode>| false
    } else {
        element_with_l(ctx, fa, ec, element_at_l(ctx, fa, ec, (d - 1) as nat))
    }
}

/// [43] at any depth.
pub open spec fn content_t_l(ctx: TreeCtx, fa: nat, ec: Traced<RawNode>) -> Traced<RawNode> {
    |s: Seq<u32>, o: Seq<RawNode>| exists|d: nat| #[trigger] content_l(ec, element_at_l(ctx, fa, ec, d))(s, o)
}

/// `tree::nodes_with`, read as the builder reads it.
pub open spec fn nodes_with_l(ctx: TreeCtx, fa: nat, inner: spec_fn(Seq<u32>, Seq<RawNode>) -> bool) -> spec_fn(
    Seq<u32>,
    Seq<RawNode>,
) -> bool {
    |n: Seq<u32>, ns: Seq<RawNode>|
        if exists|r: Seq<u32>| rt_of(ctx.x, n, r) {
            exists|r: Seq<u32>| rt_of(ctx.x, n, r) && content_t_l(ctx, fa, ref_nodes(inner))(r, ns)
        } else {
            predefined_entity(n) && !ge_declared_in(ctx.x, n) && ns == seq![RawNode::Text(seq![predefined_char(n)])]
        }
}

/// References nested at most `f` deep.
pub open spec fn nodes_at_l(ctx: TreeCtx, fa: nat, f: nat) -> spec_fn(Seq<u32>, Seq<RawNode>) -> bool
    decreases f,
{
    if f == 0 {
        |n: Seq<u32>, ns: Seq<RawNode>| false
    } else {
        nodes_with_l(ctx, fa, nodes_at_l(ctx, fa, (f - 1) as nat))
    }
}

/// References read through references nested at most `f` deep.
pub open spec fn ecl(ctx: TreeCtx, fa: nat, f: nat) -> Traced<RawNode> {
    ref_nodes(nodes_at_l(ctx, fa, f))
}

/// Elements nested at most `d` deep, with such references.
pub open spec fn ell(ctx: TreeCtx, fa: nat, f: nat, d: nat) -> Traced<RawNode> {
    element_at_l(ctx, fa, ecl(ctx, fa, f), d)
}

// --- Deeper is more ---------------------------------------------------------------------------------

/// `content_l` and `element_with_l` are monotone in their inner `element`.
pub proof fn lemma_with_l_mono(ctx: TreeCtx, fa: nat, ec: Traced<RawNode>, el1: Traced<RawNode>, el2: Traced<RawNode>)
    requires
        t_sub(el1, el2),
    ensures
        t_sub(item_l(ec, el1), item_l(ec, el2)),
        t_sub(tree_item_l(ec, el1), tree_item_l(ec, el2)),
        t_sub(content_l(ec, el1), content_l(ec, el2)),
        t_sub(element_with_l(ctx, fa, ec, el1), element_with_l(ctx, fa, ec, el2)),
{
    let cd = t_opt(t_lang(p_char_data(), text_leaf()));
    let rest = t_alt(
        t_alt(ec, char_leaf_l()),
        t_alt(t_lang(p_cd_sect(), cdata_leaf()), t_alt(pi_leaf(), t_lang(p_comment(), comment_leaf()))),
    );
    assert(t_sub(rest, rest));
    assert(t_sub(cd, cd));
    lemma_t_sub_alt(el1, rest, el2, rest);
    lemma_t_sub_cat(item_l(ec, el1), cd, item_l(ec, el2), cd);
    lemma_t_sub_star(tree_item_l(ec, el1), tree_item_l(ec, el2));
    lemma_t_sub_cat(cd, t_star(tree_item_l(ec, el1)), cd, t_star(tree_item_l(ec, el2)));
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let et = t_lang(p_etag(), nothing::<RawNode>());
    assert(t_sub(st, st));
    assert(t_sub(et, et));
    lemma_t_sub_cat(content_l(ec, el1), et, content_l(ec, el2), et);
    lemma_t_sub_cat(st, t_cat(content_l(ec, el1), et), st, t_cat(content_l(ec, el2), et));
    lemma_t_sub_wrap(t_cat(st, t_cat(content_l(ec, el1), et)), t_cat(st, t_cat(content_l(ec, el2), et)), wrap2_l(ctx, fa));
    let e1 = t_wrap(t_lang(p_empty_elem_tag(), nothing()), wrap1_l(ctx, fa));
    assert(t_sub(e1, e1));
    lemma_t_sub_alt(
        e1,
        t_wrap(t_cat(st, t_cat(content_l(ec, el1), et)), wrap2_l(ctx, fa)),
        e1,
        t_wrap(t_cat(st, t_cat(content_l(ec, el2), et)), wrap2_l(ctx, fa)),
    );
}

/// Deeper nesting keeps every element.
pub proof fn lemma_at_l_mono(ctx: TreeCtx, fa: nat, ec: Traced<RawNode>, d1: nat, d2: nat)
    requires
        d1 <= d2,
    ensures
        t_sub(element_at_l(ctx, fa, ec, d1), element_at_l(ctx, fa, ec, d2)),
    decreases d2,
{
    if d1 < d2 {
        let dm = (d2 - 1) as nat;
        lemma_at_l_mono(ctx, fa, ec, d1, dm);
        if dm == 0 {
            assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] element_at_l(ctx, fa, ec, d1)(s, o) implies element_at_l(
                ctx,
                fa,
                ec,
                d2,
            )(s, o) by {
                assert(!element_at_l(ctx, fa, ec, 0)(s, o));
            }
        } else {
            lemma_at_l_mono(ctx, fa, ec, (dm - 1) as nat, dm);
            lemma_with_l_mono(ctx, fa, ec, element_at_l(ctx, fa, ec, (dm - 1) as nat), element_at_l(ctx, fa, ec, dm));
            assert(element_at_l(ctx, fa, ec, dm) == element_with_l(ctx, fa, ec, element_at_l(ctx, fa, ec, (dm - 1) as nat)));
            assert(element_at_l(ctx, fa, ec, d2) == element_with_l(ctx, fa, ec, element_at_l(ctx, fa, ec, dm)));
        }
    }
}

/// Lifting items and content to a greater depth.
pub proof fn lemma_lift_l(ctx: TreeCtx, fa: nat, ec: Traced<RawNode>, d1: nat, d2: nat)
    requires
        d1 <= d2,
    ensures
        t_sub(item_l(ec, element_at_l(ctx, fa, ec, d1)), item_l(ec, element_at_l(ctx, fa, ec, d2))),
        t_sub(tree_item_l(ec, element_at_l(ctx, fa, ec, d1)), tree_item_l(ec, element_at_l(ctx, fa, ec, d2))),
        t_sub(content_l(ec, element_at_l(ctx, fa, ec, d1)), content_l(ec, element_at_l(ctx, fa, ec, d2))),
{
    lemma_at_l_mono(ctx, fa, ec, d1, d2);
    lemma_with_l_mono(ctx, fa, ec, element_at_l(ctx, fa, ec, d1), element_at_l(ctx, fa, ec, d2));
}

// --- The builder's traces are traces of the tree -----------------------------------------------------

/// A wrapper that keeps every node of another.
pub open spec fn w_sub(w1: spec_fn(Seq<u32>, Seq<RawNode>, RawNode) -> bool, w2: spec_fn(Seq<u32>, Seq<RawNode>, RawNode) -> bool) -> bool {
    forall|s: Seq<u32>, i: Seq<RawNode>, x: RawNode| #[trigger] w1(s, i, x) ==> w2(s, i, x)
}

/// `t_wrap` with a smaller part and a smaller wrapper.
proof fn lemma_t_sub_wrap2(
    a1: Traced<RawNode>,
    a2: Traced<RawNode>,
    w1: spec_fn(Seq<u32>, Seq<RawNode>, RawNode) -> bool,
    w2: spec_fn(Seq<u32>, Seq<RawNode>, RawNode) -> bool,
)
    requires
        t_sub(a1, a2),
        w_sub(w1, w2),
    ensures
        t_sub(t_wrap(a1, w1), t_wrap(a2, w2)),
{
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] t_wrap(a1, w1)(s, o) implies t_wrap(a2, w2)(s, o) by {
        let (inner, x) = choose|inner: Seq<RawNode>, x: RawNode| #[trigger] a1(s, inner) && #[trigger] w1(s, inner, x) && o == seq![x];
        assert(a2(s, inner));
        assert(w2(s, inner, x));
    }
}

/// Attributes within a fuel bound are attributes.
proof fn lemma_ta_l_sub(ctx: TreeCtx, fa: nat, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>)
    requires
        tag_attributes_l(ctx, fa, tag, n, ats),
    ensures
        tag_attributes(ctx, tag, n, ats),
{
    let (ps, ks, pos) = choose|ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>|
        #![trigger tag_parts_t()(tag, ps), ks.len(), pos.len()]
        ta_body_l(ctx, fa, tag, n, ats, ps, ks, pos);
    lemma_ta_body_l_sub(ctx, fa, tag, n, ats, ps, ks, pos);
}

/// The builder's wrappers give element nodes of the tree.
proof fn lemma_wraps_sub(ctx: TreeCtx, fa: nat)
    ensures
        w_sub(wrap1_l(ctx, fa), |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x)),
        w_sub(
            wrap2_l(ctx, fa),
            |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
        ),
{
    assert forall|s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| #[trigger] wrap1_l(ctx, fa)(s, inner, x) implies element_node(ctx, s, inner, x) by {
        let e = choose|e: RawElement|
            #![trigger tag_attributes_l(ctx, fa, s, e.name, e.attributes)]
            x == RawNode::Element(e) && tag_attributes_l(ctx, fa, s, e.name, e.attributes) && e.children == merge_text(inner);
        lemma_ta_l_sub(ctx, fa, s, e.name, e.attributes);
    }
    assert forall|s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| #[trigger] wrap2_l(ctx, fa)(s, inner, x) implies exists|i: int|
        0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x) by {
        let i = choose|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node_l(ctx, fa, s.subrange(0, i), inner, x);
        let e = choose|e: RawElement|
            #![trigger tag_attributes_l(ctx, fa, s.subrange(0, i), e.name, e.attributes)]
            x == RawNode::Element(e) && tag_attributes_l(ctx, fa, s.subrange(0, i), e.name, e.attributes) && e.children == merge_text(inner);
        lemma_ta_l_sub(ctx, fa, s.subrange(0, i), e.name, e.attributes);
    }
}

/// The builder's grammar, one level, inside the tree's.
proof fn lemma_with_l_sub(ctx: TreeCtx, fa: nat, ec1: Traced<RawNode>, ec2: Traced<RawNode>, el1: Traced<RawNode>, el2: Traced<RawNode>)
    requires
        t_sub(ec1, ec2),
        t_sub(el1, el2),
    ensures
        t_sub(item_l(ec1, el1), item_t(ec2, el2)),
        t_sub(content_l(ec1, el1), tree_content_with(ec2, el2)),
        t_sub(element_with_l(ctx, fa, ec1, el1), tree_element_with(ctx, ec2, el2)),
{
    let cd = t_opt(t_lang(p_char_data(), text_leaf()));
    let cr = t_lang(p_char_ref(), char_leaf());
    assert(t_sub(char_leaf_l(), cr));
    lemma_t_sub_alt(ec1, char_leaf_l(), ec2, cr);
    let leaves = t_alt(t_lang(p_cd_sect(), cdata_leaf()), t_alt(pi_leaf(), t_lang(p_comment(), comment_leaf())));
    assert(t_sub(leaves, leaves));
    lemma_t_sub_alt(t_alt(ec1, char_leaf_l()), leaves, reference_t(char_leaf(), ec2), leaves);
    lemma_t_sub_alt(el1, t_alt(t_alt(ec1, char_leaf_l()), leaves), el2, t_alt(reference_t(char_leaf(), ec2), leaves));
    assert(t_sub(cd, cd));
    lemma_t_sub_cat(item_l(ec1, el1), cd, t_alt(el2, rest_item(ec2)), cd);
    lemma_t_sub_star(tree_item_l(ec1, el1), tree_item(ec2, el2));
    lemma_t_sub_cat(cd, t_star(tree_item_l(ec1, el1)), cd, t_star(tree_item(ec2, el2)));
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let et = t_lang(p_etag(), nothing::<RawNode>());
    assert(t_sub(st, st));
    assert(t_sub(et, et));
    lemma_t_sub_cat(content_l(ec1, el1), et, tree_content_with(ec2, el2), et);
    lemma_t_sub_cat(st, t_cat(content_l(ec1, el1), et), st, t_cat(tree_content_with(ec2, el2), et));
    lemma_wraps_sub(ctx, fa);
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    assert(t_sub(a1, a1));
    lemma_t_sub_wrap2(a1, a1, wrap1_l(ctx, fa), w1);
    lemma_t_sub_wrap2(t_cat(st, t_cat(content_l(ec1, el1), et)), t_cat(st, t_cat(tree_content_with(ec2, el2), et)), wrap2_l(ctx, fa), w2);
    lemma_t_sub_alt(
        t_wrap(a1, wrap1_l(ctx, fa)),
        t_wrap(t_cat(st, t_cat(content_l(ec1, el1), et)), wrap2_l(ctx, fa)),
        t_wrap(a1, w1),
        t_wrap(t_cat(st, t_cat(tree_content_with(ec2, el2), et)), w2),
    );
}

/// The builder's elements, at each depth, are elements of the tree.
pub proof fn lemma_element_l_sub(ctx: TreeCtx, fa: nat, ec1: Traced<RawNode>, ec2: Traced<RawNode>, d: nat)
    requires
        t_sub(ec1, ec2),
    ensures
        t_sub(element_at_l(ctx, fa, ec1, d), tree_element_at(ctx, ec2, d)),
        t_sub(content_l(ec1, element_at_l(ctx, fa, ec1, d)), tree_content_with(ec2, tree_element_at(ctx, ec2, d))),
        t_sub(item_l(ec1, element_at_l(ctx, fa, ec1, d)), item_t(ec2, tree_element_at(ctx, ec2, d))),
    decreases d,
{
    if d == 0 {
        assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] element_at_l(ctx, fa, ec1, d)(s, o) implies tree_element_at(ctx, ec2, d)(
            s,
            o,
        ) by {}
    } else {
        lemma_element_l_sub(ctx, fa, ec1, ec2, (d - 1) as nat);
        lemma_with_l_sub(ctx, fa, ec1, ec2, element_at_l(ctx, fa, ec1, (d - 1) as nat), tree_element_at(ctx, ec2, (d - 1) as nat));
        assert(element_at_l(ctx, fa, ec1, d) == element_with_l(ctx, fa, ec1, element_at_l(ctx, fa, ec1, (d - 1) as nat)));
        assert(tree_element_at(ctx, ec2, d) == tree_element_with(ctx, ec2, tree_element_at(ctx, ec2, (d - 1) as nat)));
    }
    lemma_with_l_sub(ctx, fa, ec1, ec2, element_at_l(ctx, fa, ec1, d), tree_element_at(ctx, ec2, d));
}

/// The nodes the builder reads for a reference are those of the tree.
pub proof fn lemma_nodes_l_sub(ctx: TreeCtx, fa: nat, f: nat)
    ensures
        forall|n: Seq<u32>, ns: Seq<RawNode>| #[trigger] nodes_at_l(ctx, fa, f)(n, ns) ==> nodes_at(ctx, f)(n, ns),
        t_sub(ecl(ctx, fa, f), ref_nodes(nodes_at(ctx, f))),
    decreases f,
{
    if f > 0 {
        let f1 = (f - 1) as nat;
        lemma_nodes_l_sub(ctx, fa, f1);
        let ec1 = ecl(ctx, fa, f1);
        let ec2 = ref_nodes(nodes_at(ctx, f1));
        assert(nodes_at_l(ctx, fa, f) == nodes_with_l(ctx, fa, nodes_at_l(ctx, fa, f1)));
        assert(nodes_at(ctx, f) == nodes_with(ctx, nodes_at(ctx, f1)));
        assert forall|n: Seq<u32>, ns: Seq<RawNode>| #[trigger] nodes_at_l(ctx, fa, f)(n, ns) implies nodes_at(ctx, f)(n, ns) by {
            if exists|r: Seq<u32>| rt_of(ctx.x, n, r) {
                let r = choose|r: Seq<u32>| rt_of(ctx.x, n, r) && content_t_l(ctx, fa, ec1)(r, ns);
                let d = choose|d: nat| #[trigger] content_l(ec1, element_at_l(ctx, fa, ec1, d))(r, ns);
                lemma_element_l_sub(ctx, fa, ec1, ec2, d);
                assert(tree_content_with(ec2, tree_element_at(ctx, ec2, d))(r, ns));
                assert(tree_content_t(ctx, ec2)(r, ns));
            }
        }
    }
}

} // verus!
