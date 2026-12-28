//! The traces the tree builder composes (decision 0018, step 6: the tree; `tree::tree_content_with`,
//! `tree::tree_element_with`): content from its first text and its items, and an element from its
//! tags and content. The interp's `content_l`, `item_l` and `tree_item_l` (`interp::treel`) are the
//! tree's own combinators, so their names are used here for the tree's content.

#[cfg(verus_only)]
use pruvo_xml_spec::cdata::p_cd_sect;
#[cfg(verus_only)]
use pruvo_xml_spec::chardata::p_char_data;
#[cfg(verus_only)]
use pruvo_xml_spec::comment::p_comment;
#[cfg(verus_only)]
use pruvo_xml_spec::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{legal_char_ref, nothing};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::traced::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treel::{char_leaf_l, content_l, item_l, tree_item_l};
#[cfg(verus_only)]
use pruvo_xml_spec::traced::*;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::*;
use vstd::prelude::*;

verus! {

/// `tree::tree_content_with` is the interp's `content_l`.
pub proof fn lemma_content_is(ec: Traced<RawNode>, el: Traced<RawNode>)
    ensures
        tree_content_with(ec, el) == content_l(ec, el),
{
    assert(char_leaf_l() == t_lang(legal_char_ref(), char_leaf()));
}

/// Content and elements are monotone in their inner `element`.
pub proof fn lemma_with_mono(ctx: TreeCtx, ec: Traced<RawNode>, el1: Traced<RawNode>, el2: Traced<RawNode>)
    requires
        t_sub(el1, el2),
    ensures
        t_sub(item_l(ec, el1), item_l(ec, el2)),
        t_sub(tree_item_l(ec, el1), tree_item_l(ec, el2)),
        t_sub(content_l(ec, el1), content_l(ec, el2)),
        t_sub(tree_element_with(ctx, ec, el1), tree_element_with(ctx, ec, el2)),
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
    lemma_content_is(ec, el1);
    lemma_content_is(ec, el2);
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let et = t_lang(p_etag(), nothing::<RawNode>());
    assert(t_sub(st, st));
    assert(t_sub(et, et));
    lemma_t_sub_cat(content_l(ec, el1), et, content_l(ec, el2), et);
    lemma_t_sub_cat(st, t_cat(content_l(ec, el1), et), st, t_cat(content_l(ec, el2), et));
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    lemma_t_sub_wrap(t_cat(st, t_cat(content_l(ec, el1), et)), t_cat(st, t_cat(content_l(ec, el2), et)), w2);
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let e1 = t_wrap(t_lang(p_empty_elem_tag(), nothing()), w1);
    assert(t_sub(e1, e1));
    lemma_t_sub_alt(e1, t_wrap(t_cat(st, t_cat(content_l(ec, el1), et)), w2), e1, t_wrap(t_cat(st, t_cat(content_l(ec, el2), et)), w2));
    assert(tree_element_with(ctx, ec, el1) == t_alt(e1, t_wrap(t_cat(st, t_cat(content_l(ec, el1), et)), w2)));
    assert(tree_element_with(ctx, ec, el2) == t_alt(e1, t_wrap(t_cat(st, t_cat(content_l(ec, el2), et)), w2)));
}

/// Deeper nesting keeps every element.
pub proof fn lemma_at_mono(ctx: TreeCtx, ec: Traced<RawNode>, d1: nat, d2: nat)
    requires
        d1 <= d2,
    ensures
        t_sub(tree_element_at(ctx, ec, d1), tree_element_at(ctx, ec, d2)),
    decreases d2,
{
    if d1 < d2 {
        let dm = (d2 - 1) as nat;
        lemma_at_mono(ctx, ec, d1, dm);
        if dm == 0 {
            assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] tree_element_at(ctx, ec, d1)(s, o) implies tree_element_at(ctx, ec, d2)(s, o) by {
                assert(!tree_element_at(ctx, ec, 0)(s, o));
            }
        } else {
            lemma_at_mono(ctx, ec, (dm - 1) as nat, dm);
            lemma_with_mono(ctx, ec, tree_element_at(ctx, ec, (dm - 1) as nat), tree_element_at(ctx, ec, dm));
            assert(tree_element_at(ctx, ec, dm) == tree_element_with(ctx, ec, tree_element_at(ctx, ec, (dm - 1) as nat)));
            assert(tree_element_at(ctx, ec, d2) == tree_element_with(ctx, ec, tree_element_at(ctx, ec, dm)));
        }
    }
}

/// One more item, and the text after it, in the content.
pub proof fn lemma_cs_step(ec: Traced<RawNode>, el: Traced<RawNode>, s: Seq<u32>, j0: int, i: int, k: int, j: int, os: Seq<RawNode>, oi: Seq<RawNode>, oc: Seq<RawNode>)
    requires
        0 <= j0 <= i < k <= j <= s.len(),
        in_t_star(tree_item_l(ec, el), s.subrange(j0, i), os),
        item_l(ec, el)(s.subrange(i, k), oi),
        t_opt(t_lang(p_char_data(), text_leaf()))(s.subrange(k, j), oc),
    ensures
        in_t_star(tree_item_l(ec, el), s.subrange(j0, j), os + (oi + oc)),
{
    let ict = tree_item_l(ec, el);
    let piece = s.subrange(i, j);
    assert(piece.subrange(0, k - i) =~= s.subrange(i, k));
    assert(piece.subrange(k - i, piece.len() as int) =~= s.subrange(k, j));
    assert((oi + oc).subrange(0, oi.len() as int) =~= oi);
    assert((oi + oc).subrange(oi.len() as int, (oi + oc).len() as int) =~= oc);
    assert(ict(piece, oi + oc));
    lemma_t_star_append(ict, s.subrange(j0, i), os, piece, oi + oc);
    assert(s.subrange(j0, i) + piece =~= s.subrange(j0, j));
}

/// The text before the first item, then the items: the content.
pub proof fn lemma_cs_done(ec: Traced<RawNode>, el: Traced<RawNode>, s: Seq<u32>, lo: int, j0: int, hi: int, o0: Seq<RawNode>, os: Seq<RawNode>)
    requires
        0 <= lo <= j0 <= hi <= s.len(),
        t_opt(t_lang(p_char_data(), text_leaf()))(s.subrange(lo, j0), o0),
        in_t_star(tree_item_l(ec, el), s.subrange(j0, hi), os),
    ensures
        content_l(ec, el)(s.subrange(lo, hi), o0 + os),
{
    let w = s.subrange(lo, hi);
    let o = o0 + os;
    assert(w.subrange(0, j0 - lo) =~= s.subrange(lo, j0));
    assert(w.subrange(j0 - lo, w.len() as int) =~= s.subrange(j0, hi));
    assert(o.subrange(0, o0.len() as int) =~= o0);
    assert(o.subrange(o0.len() as int, o.len() as int) =~= os);
}

/// **A start tag, content and an end tag**: an element node, its children the content's nodes
/// merged.
pub proof fn lemma_el_full(ctx: TreeCtx, ec: Traced<RawNode>, d: nat, s: Seq<u32>, a: int, k1: int, k2: int, k3: int, n: Seq<u32>, ats: Seq<RawAttribute>, inner: Seq<RawNode>)
    requires
        d >= 1,
        0 <= a <= k1 <= k2 <= k3 <= s.len(),
        p_stag()(s.subrange(a, k1)),
        content_l(ec, tree_element_at(ctx, ec, (d - 1) as nat))(s.subrange(k1, k2), inner),
        p_etag()(s.subrange(k2, k3)),
        tag_attributes(ctx, s.subrange(a, k1), n, ats),
    ensures
        tree_element_at(ctx, ec, d)(
            s.subrange(a, k3),
            seq![RawNode::Element(RawElement { name: n, attributes: ats, children: merge_text(inner) })],
        ),
{
    let el = tree_element_at(ctx, ec, (d - 1) as nat);
    let e = RawElement { name: n, attributes: ats, children: merge_text(inner) };
    let x = RawNode::Element(e);
    let w = s.subrange(a, k3);
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let et = t_lang(p_etag(), nothing::<RawNode>());
    lemma_content_is(ec, el);
    let em = Seq::<RawNode>::empty();
    let w2 = w.subrange(k1 - a, w.len() as int);
    assert(w2.subrange(0, k2 - k1) =~= s.subrange(k1, k2));
    assert(w2.subrange(k2 - k1, w2.len() as int) =~= s.subrange(k2, k3));
    assert(inner.subrange(0, inner.len() as int) =~= inner);
    assert(inner.subrange(inner.len() as int, inner.len() as int) =~= em);
    assert(t_cat(content_l(ec, el), et)(w2, inner));
    assert(w.subrange(0, k1 - a) =~= s.subrange(a, k1));
    assert(inner.subrange(0, 0) =~= em);
    let body = t_cat(st, t_cat(content_l(ec, el), et));
    assert(body(w, inner));
    assert(tag_attributes(ctx, w.subrange(0, k1 - a), e.name, e.attributes));
    assert(element_node(ctx, w.subrange(0, k1 - a), inner, x));
    assert(p_stag()(w.subrange(0, k1 - a)));
    let w2f = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    assert(w2f(w, inner, x));
    assert(t_wrap(body, w2f)(w, seq![x]));
    let w1f = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let e1 = t_wrap(t_lang(p_empty_elem_tag(), nothing()), w1f);
    assert(tree_element_with(ctx, ec, el) == t_alt(e1, t_wrap(body, w2f)));
    assert(tree_element_at(ctx, ec, d) == tree_element_with(ctx, ec, el));
}

/// **An empty-element tag**: an element node without children.
pub proof fn lemma_el_empty(ctx: TreeCtx, ec: Traced<RawNode>, d: nat, s: Seq<u32>, a: int, k: int, n: Seq<u32>, ats: Seq<RawAttribute>)
    requires
        d >= 1,
        0 <= a <= k <= s.len(),
        p_empty_elem_tag()(s.subrange(a, k)),
        tag_attributes(ctx, s.subrange(a, k), n, ats),
    ensures
        tree_element_at(ctx, ec, d)(
            s.subrange(a, k),
            seq![RawNode::Element(RawElement { name: n, attributes: ats, children: merge_text(Seq::<RawNode>::empty()) })],
        ),
{
    let el = tree_element_at(ctx, ec, (d - 1) as nat);
    let e = RawElement { name: n, attributes: ats, children: merge_text(Seq::<RawNode>::empty()) };
    let x = RawNode::Element(e);
    let w = s.subrange(a, k);
    assert(tag_attributes(ctx, w, e.name, e.attributes));
    assert(element_node(ctx, w, Seq::<RawNode>::empty(), x));
    let lf = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    assert(lf(w, Seq::<RawNode>::empty()));
    let w1f = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    assert(w1f(w, Seq::<RawNode>::empty(), x));
    assert(t_wrap(lf, w1f)(w, seq![x]));
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let et = t_lang(p_etag(), nothing::<RawNode>());
    let body = t_cat(st, t_cat(tree_content_with(ec, el), et));
    let w2f = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    assert(tree_element_with(ctx, ec, el) == t_alt(t_wrap(lf, w1f), t_wrap(body, w2f)));
    assert(tree_element_at(ctx, ec, d) == tree_element_with(ctx, ec, el));
}

} // verus!
