//! The tree grammar as the builder reads it (decision 0012, PR 4b.3b): `tree::tree_element_with`
//! and `tree::tree_content_with` with attribute values normalized within a fuel bound `fa`
//! (`attrs::tag_attributes_l`). It reads only legal character references, as the tree grammar does
//! (`char_leaf_l`; ledger 0030).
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
use crate::defaults::att_default_of;
#[cfg(verus_only)]
use crate::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::entities::{ge_declared_in, predefined_entity};
#[cfg(verus_only)]
use crate::expansion::{legal_char_ref, nothing, predefined_char, ref_name, reference_t, rt_of};
#[cfg(verus_only)]
use crate::grammar::str;
#[cfg(verus_only)]
use crate::interp::attrs::{
    defaulted_att_l, lemma_ta_body_l_sub, lemma_ta_witness, specified_att_l, ta_body, ta_body_l,
    tag_attributes_l,
};
#[cfg(verus_only)]
use crate::interp::content::item_t;
#[cfg(verus_only)]
use crate::interp::normalize::{att_norm_l, att_value_norm_l};
#[cfg(verus_only)]
use crate::interp::traced::*;
#[cfg(verus_only)]
use crate::interp::tree::{rest_item, tree_item};
#[cfg(verus_only)]
use crate::normalize::{att_collapse, att_norm, att_type_of, att_value_norm};
#[cfg(verus_only)]
use crate::params::dtd_roots;
#[cfg(verus_only)]
use crate::references::p_char_ref;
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
    t_lang(legal_char_ref(), char_leaf())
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
pub proof fn lemma_ta_l_sub(ctx: TreeCtx, fa: nat, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>)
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
    let cr = char_leaf_l();
    assert(t_sub(cr, cr));
    lemma_t_sub_alt(ec1, cr, ec2, cr);
    let leaves = t_alt(t_lang(p_cd_sect(), cdata_leaf()), t_alt(pi_leaf(), t_lang(p_comment(), comment_leaf())));
    assert(t_sub(leaves, leaves));
    lemma_t_sub_alt(t_alt(ec1, char_leaf_l()), leaves, t_alt(ec2, char_leaf_l()), leaves);
    lemma_t_sub_alt(el1, t_alt(t_alt(ec1, char_leaf_l()), leaves), el2, t_alt(t_alt(ec2, char_leaf_l()), leaves));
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

// --- The tree's traces are the builder's, when its attribute values are --------------------------------
//
// The converse of the lemmas above (decision 0012, PR 4b.4c): every trace of the tree grammar is a
// trace of the builder grammar, once every attribute value the tree normalizes is normalized
// within the builder's fuel bound `fa` (`fa_ok`). The character references are the same in both
// (ledger 0030).

/// The declarations the tree reads an attribute value over: the DTD as read (a specified value),
/// or the declarations read before an `AttlistDecl` (a default value, `tree::defaulted_att`).
pub open spec fn att_x(ctx: TreeCtx, x: Seq<u32>) -> bool {
    x == ctx.x || exists|k: int| 0 <= k < dtd_roots(ctx.sa, ctx.x0).len() && #[trigger] dtd_roots(ctx.sa, ctx.x0)[k].0 == x
}

/// Every attribute value the tree normalizes is normalized within the fuel bound `fa`.
pub open spec fn fa_ok(ctx: TreeCtx, fa: nat) -> bool {
    forall|x: Seq<u32>, v: Seq<u32>, u: Seq<u32>| #[trigger] att_value_norm(x, v, u) && att_x(ctx, x) ==> att_value_norm_l(x, fa, v, u)
}

proof fn lemma_att_norm_sup(ctx: TreeCtx, fa: nat, x: Seq<u32>, ty: Seq<u32>, v: Seq<u32>, o: Seq<u32>)
    requires
        fa_ok(ctx, fa),
        att_x(ctx, x),
        att_norm(x, ty, v, o),
    ensures
        att_norm_l(x, fa, ty, v, o),
{
    let u = choose|u: Seq<u32>| #[trigger] att_value_norm(x, v, u) && o == if ty == str("CDATA") {
        u
    } else {
        att_collapse(u)
    };
    assert(att_value_norm_l(x, fa, v, u));
}

/// The tree's attributes are the builder's.
proof fn lemma_ta_sup(ctx: TreeCtx, fa: nat, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>)
    requires
        fa_ok(ctx, fa),
        tag_attributes(ctx, tag, n, ats),
    ensures
        tag_attributes_l(ctx, fa, tag, n, ats),
{
    let (ps, ks, pos) = lemma_ta_witness(ctx, tag, n, ats);
    assert(ta_body(ctx, tag, n, ats, ps, ks, pos));
    let m = (ps.len() - 1) / 2;
    assert forall|i: int| 0 <= i < m implies specified_att_l(ctx, fa, n, ps[1 + 2 * i], ps[2 + 2 * i], #[trigger] ats[i]) by {
        assert(specified_att(ctx, n, ps[1 + 2 * i], ps[2 + 2 * i], ats[i]));
        let t = choose|t: Seq<u32>| #[trigger] att_type_of(ctx.sa, ctx.x0, n, ps[1 + 2 * i], t) && att_norm(ctx.x, t, ps[2 + 2 * i], ats[i].value);
        lemma_att_norm_sup(ctx, fa, ctx.x, t, ps[2 + 2 * i], ats[i].value);
    }
    assert forall|i: int| 0 <= i < ks.len() implies #[trigger] defaulted_att_l(ctx, fa, n, ats[m + i].name, ks[i], ats[m + i]) by {
        assert(defaulted_att(ctx, n, ats[m + i].name, ks[i], ats[m + i]));
        let a = ats[m + i].name;
        let (v, t) = choose|v: Seq<u32>, t: Seq<u32>|
            #![trigger att_default_of(ctx.sa, ctx.x0, n, a, ks[i], v), att_type_of(ctx.sa, ctx.x0, n, a, t)]
            att_default_of(ctx.sa, ctx.x0, n, a, ks[i], v) && att_type_of(ctx.sa, ctx.x0, n, a, t) && att_norm(
                dtd_roots(ctx.sa, ctx.x0)[ks[i]].0,
                t,
                v,
                ats[m + i].value,
            );
        let x = dtd_roots(ctx.sa, ctx.x0)[ks[i]].0;
        assert(att_x(ctx, x));
        lemma_att_norm_sup(ctx, fa, x, t, v, ats[m + i].value);
    }
    assert forall|i: int| 0 <= i < ks.len() implies #[trigger] defaulted_att_l(ctx, fa, n, ats[m + i].name, ks[i], ats[m + i]) && default_at(
        ctx,
        n,
        ats[m + i].name,
        ks[i],
        pos[i],
    ) by {
        assert(defaulted_att(ctx, n, ats[m + i].name, ks[i], ats[m + i]));
    }
    assert(ta_body_l(ctx, fa, tag, n, ats, ps, ks, pos));
}

/// The tree's wrappers give the builder's element nodes.
proof fn lemma_wraps_sup(ctx: TreeCtx, fa: nat)
    requires
        fa_ok(ctx, fa),
    ensures
        w_sub(|s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x), wrap1_l(ctx, fa)),
        w_sub(
            |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
            wrap2_l(ctx, fa),
        ),
{
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    assert forall|s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| #[trigger] w1(s, inner, x) implies wrap1_l(ctx, fa)(s, inner, x) by {
        let e = choose|e: RawElement|
            #![trigger tag_attributes(ctx, s, e.name, e.attributes)]
            x == RawNode::Element(e) && tag_attributes(ctx, s, e.name, e.attributes) && e.children == merge_text(inner);
        lemma_ta_sup(ctx, fa, s, e.name, e.attributes);
        assert(element_node_l(ctx, fa, s, inner, x));
    }
    assert forall|s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| #[trigger] w2(s, inner, x) implies wrap2_l(ctx, fa)(s, inner, x) by {
        let i = choose|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
        let tag = s.subrange(0, i);
        let e = choose|e: RawElement|
            #![trigger tag_attributes(ctx, tag, e.name, e.attributes)]
            x == RawNode::Element(e) && tag_attributes(ctx, tag, e.name, e.attributes) && e.children == merge_text(inner);
        lemma_ta_sup(ctx, fa, tag, e.name, e.attributes);
        assert(element_node_l(ctx, fa, tag, inner, x));
    }
}

/// The tree's grammar, one level, inside the builder's.
proof fn lemma_with_sup(ctx: TreeCtx, fa: nat, ec1: Traced<RawNode>, ec2: Traced<RawNode>, el1: Traced<RawNode>, el2: Traced<RawNode>)
    requires
        fa_ok(ctx, fa),
        t_sub(ec1, ec2),
        t_sub(el1, el2),
    ensures
        t_sub(tree_content_with(ec1, el1), content_l(ec2, el2)),
        t_sub(tree_element_with(ctx, ec1, el1), element_with_l(ctx, fa, ec2, el2)),
{
    let cd = t_opt(t_lang(p_char_data(), text_leaf()));
    let cr = char_leaf_l();
    assert(t_sub(cr, cr));
    lemma_t_sub_alt(ec1, cr, ec2, cr);
    let leaves = t_alt(t_lang(p_cd_sect(), cdata_leaf()), t_alt(pi_leaf(), t_lang(p_comment(), comment_leaf())));
    assert(t_sub(leaves, leaves));
    lemma_t_sub_alt(t_alt(ec1, cr), leaves, t_alt(ec2, cr), leaves);
    lemma_t_sub_alt(el1, t_alt(t_alt(ec1, cr), leaves), el2, t_alt(t_alt(ec2, cr), leaves));
    assert(t_sub(cd, cd));
    lemma_t_sub_cat(t_alt(el1, t_alt(t_alt(ec1, cr), leaves)), cd, item_l(ec2, el2), cd);
    lemma_t_sub_star(t_cat(t_alt(el1, t_alt(t_alt(ec1, cr), leaves)), cd), tree_item_l(ec2, el2));
    lemma_t_sub_cat(cd, t_star(t_cat(t_alt(el1, t_alt(t_alt(ec1, cr), leaves)), cd)), cd, t_star(tree_item_l(ec2, el2)));
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let et = t_lang(p_etag(), nothing::<RawNode>());
    assert(t_sub(st, st));
    assert(t_sub(et, et));
    lemma_t_sub_cat(tree_content_with(ec1, el1), et, content_l(ec2, el2), et);
    lemma_t_sub_cat(st, t_cat(tree_content_with(ec1, el1), et), st, t_cat(content_l(ec2, el2), et));
    lemma_wraps_sup(ctx, fa);
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    assert(t_sub(a1, a1));
    lemma_t_sub_wrap2(a1, a1, w1, wrap1_l(ctx, fa));
    lemma_t_sub_wrap2(t_cat(st, t_cat(tree_content_with(ec1, el1), et)), t_cat(st, t_cat(content_l(ec2, el2), et)), w2, wrap2_l(ctx, fa));
    lemma_t_sub_alt(
        t_wrap(a1, w1),
        t_wrap(t_cat(st, t_cat(tree_content_with(ec1, el1), et)), w2),
        t_wrap(a1, wrap1_l(ctx, fa)),
        t_wrap(t_cat(st, t_cat(content_l(ec2, el2), et)), wrap2_l(ctx, fa)),
    );
}

/// The tree's elements, at each depth, are the builder's.
pub proof fn lemma_element_sup(ctx: TreeCtx, fa: nat, ec1: Traced<RawNode>, ec2: Traced<RawNode>, d: nat)
    requires
        fa_ok(ctx, fa),
        t_sub(ec1, ec2),
    ensures
        t_sub(tree_element_at(ctx, ec1, d), element_at_l(ctx, fa, ec2, d)),
        t_sub(tree_content_with(ec1, tree_element_at(ctx, ec1, d)), content_l(ec2, element_at_l(ctx, fa, ec2, d))),
    decreases d,
{
    if d == 0 {
        assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] tree_element_at(ctx, ec1, d)(s, o) implies element_at_l(ctx, fa, ec2, d)(
            s,
            o,
        ) by {}
    } else {
        lemma_element_sup(ctx, fa, ec1, ec2, (d - 1) as nat);
        lemma_with_sup(ctx, fa, ec1, ec2, tree_element_at(ctx, ec1, (d - 1) as nat), element_at_l(ctx, fa, ec2, (d - 1) as nat));
        assert(element_at_l(ctx, fa, ec2, d) == element_with_l(ctx, fa, ec2, element_at_l(ctx, fa, ec2, (d - 1) as nat)));
        assert(tree_element_at(ctx, ec1, d) == tree_element_with(ctx, ec1, tree_element_at(ctx, ec1, (d - 1) as nat)));
    }
    lemma_with_sup(ctx, fa, ec1, ec2, tree_element_at(ctx, ec1, d), element_at_l(ctx, fa, ec2, d));
}

/// The nodes the tree reads for a reference are the builder's.
pub proof fn lemma_nodes_sup(ctx: TreeCtx, fa: nat, f: nat)
    requires
        fa_ok(ctx, fa),
    ensures
        forall|n: Seq<u32>, ns: Seq<RawNode>| #[trigger] nodes_at(ctx, f)(n, ns) ==> nodes_at_l(ctx, fa, f)(n, ns),
        t_sub(ref_nodes(nodes_at(ctx, f)), ecl(ctx, fa, f)),
    decreases f,
{
    if f > 0 {
        let f1 = (f - 1) as nat;
        lemma_nodes_sup(ctx, fa, f1);
        let ec1 = ref_nodes(nodes_at(ctx, f1));
        let ec2 = ecl(ctx, fa, f1);
        assert(nodes_at_l(ctx, fa, f) == nodes_with_l(ctx, fa, nodes_at_l(ctx, fa, f1)));
        assert(nodes_at(ctx, f) == nodes_with(ctx, nodes_at(ctx, f1)));
        assert forall|n: Seq<u32>, ns: Seq<RawNode>| #[trigger] nodes_at(ctx, f)(n, ns) implies nodes_at_l(ctx, fa, f)(n, ns) by {
            if exists|r: Seq<u32>| rt_of(ctx.x, n, r) {
                let r = choose|r: Seq<u32>| rt_of(ctx.x, n, r) && tree_content_t(ctx, ec1)(r, ns);
                let d = choose|d: nat| #[trigger] tree_content_with(ec1, tree_element_at(ctx, ec1, d))(r, ns);
                lemma_element_sup(ctx, fa, ec1, ec2, d);
                assert(content_l(ec2, element_at_l(ctx, fa, ec2, d))(r, ns));
                assert(content_t_l(ctx, fa, ec2)(r, ns));
            }
        }
    }
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] ref_nodes(nodes_at(ctx, f))(s, o) implies ecl(ctx, fa, f)(s, o) by {
        assert(nodes_at(ctx, f)(ref_name(s), o));
    }
}

} // verus!
