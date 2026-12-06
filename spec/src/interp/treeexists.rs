//! A document that passes the rules has a tree (decision 0012, point 8, the existence half,
//! step 3).
//!
//! A `ctrace::c_element` trace in which every start tag has its attributes, every character
//! reference is legal and every entity reference reads nodes (`cg`) gives a trace of the tree
//! grammar (`lemma_c_tree_at`, a simulation): each tag wraps the nodes of its content into an
//! element node. By induction on the depth of references, every reference the document element
//! reaches in content reads nodes (`lemma_nodes_exist`): its replacement text has a start-tag
//! reading within the document's, so a `c_content` trace, whose references are reached in turn.
//! So the document has a tree (`lemma_tree_exists`).

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::p_s;
#[cfg(verus_only)]
use crate::defaults::{ref_tags, tag_content_t, tag_element_t, tags_at, tags_with};
#[cfg(verus_only)]
use crate::element::p_element;
#[cfg(verus_only)]
use crate::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::expansion::{content_t_with, legal_char_ref, nothing, ref_name, reference_t};
#[cfg(verus_only)]
use crate::expansion::{
    doc_split, doc_split_raw, element_char_refs, element_refs, reachable, ref_edge, ref_path,
    rt_char_refs, rt_of, rt_refs,
};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::ctrace::*;
#[cfg(verus_only)]
use crate::interp::normexists::{lemma_reached_att_norm, no_unread_from};
#[cfg(verus_only)]
use crate::interp::notree::good_a;
#[cfg(verus_only)]
use crate::interp::notree::has_attrs;
#[cfg(verus_only)]
use crate::interp::refscan::RefT;
#[cfg(verus_only)]
use crate::interp::simtrace::{
    Rel, lemma_g_sub, lemma_sim_alt, lemma_sim_cat, lemma_sim_lang, lemma_sim_opt, lemma_sim_star,
    rel_ok, sim,
};
#[cfg(verus_only)]
use crate::interp::t4a::p_doc_ok;
#[cfg(verus_only)]
use crate::interp::tagsok::{att_refs_good, chars_legal};
#[cfg(verus_only)]
use crate::interp::unread::{unread_a, unread_b};
#[cfg(verus_only)]
use crate::normalize::le_norm;
#[cfg(verus_only)]
use crate::params::dtd_text;
#[cfg(verus_only)]
use crate::pi::{p_pi, p_pi_target, pi_content};
#[cfg(verus_only)]
use crate::references::{p_char_ref, wfc_legal_character};
#[cfg(verus_only)]
use crate::traced::*;
#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;

verus! {

// --- Processing instructions -----------------------------------------------------------------------

/// The rest of a `PI`'s content is `PI` content.
proof fn lemma_pi_content_suffix(y: Seq<u32>, k: int)
    requires
        pi_content()(y),
        0 <= k <= y.len(),
    ensures
        pi_content()(y.subrange(k, y.len() as int)),
{
    let ch = class(crate::cdata::any_char());
    let c = y.subrange(k, y.len() as int);
    crate::interp::grammar::lemma_star_class(crate::cdata::any_char(), y);
    crate::interp::grammar::lemma_star_class(crate::cdata::any_char(), c);
    assert forall|i: int| 0 <= i < c.len() implies crate::cdata::any_char()(#[trigger] c[i]) by {
        assert(c[i] == y[k + i]);
    }
    let bad = cat(star(ch), cat(lit(str("?>")), star(ch)));
    if bad(c) {
        assert(c.subrange(0, c.len() as int) =~= c);
        let m = crate::interp::entities::lemma_mid(star(ch), cat(lit(str("?>")), star(ch)), c, 0, c.len() as int);
        let a = c.subrange(0, m);
        crate::interp::grammar::lemma_star_class(crate::cdata::any_char(), a);
        let za = y.subrange(0, k + m);
        crate::interp::grammar::lemma_star_class(crate::cdata::any_char(), za);
        assert forall|i: int| 0 <= i < za.len() implies crate::cdata::any_char()(#[trigger] za[i]) by {
            assert(za[i] == y[i]);
        }
        assert(c.subrange(m, c.len() as int) =~= y.subrange(k + m, y.len() as int));
        crate::interp::entities::lemma_cat_in(star(ch), cat(lit(str("?>")), star(ch)), y, 0, k + m, y.len() as int);
        assert(y.subrange(0, y.len() as int) =~= y);
    }
}

/// **A `PI` has its target and content** (`tree::pi_parts`).
pub proof fn lemma_pi_parts_exist(s: Seq<u32>) -> (r: (Seq<u32>, Seq<u32>))
    requires
        p_pi()(s),
    ensures
        pi_parts(s, r.0, r.1),
{
    reveal_strlit("<?");
    reveal_strlit("?>");
    let len = s.len() as int;
    let body = cat(cat(p_pi_target(), opt(cat(p_s(), pi_content()))), lit(str("?>")));
    assert(s.subrange(0, len) =~= s);
    let a = crate::interp::entities::lemma_mid(lit(str("<?")), body, s, 0, len);
    assert(s.subrange(0, a) == str("<?"));
    assert(str("<?").len() == 2);
    assert(a == 2);
    let e = crate::interp::entities::lemma_mid(cat(p_pi_target(), opt(cat(p_s(), pi_content()))), lit(str("?>")), s, a, len);
    assert(s.subrange(e, len) == str("?>"));
    assert(str("?>").len() == 2);
    assert(e == len - 2);
    let i = crate::interp::entities::lemma_mid(p_pi_target(), opt(cat(p_s(), pi_content())), s, a, e);
    let t = s.subrange(2, i);
    if i == e {
        let c = s.subrange(i, len - 2);
        assert(pi_parts(s, t, c));
        (t, c)
    } else {
        let m = crate::interp::entities::lemma_mid(p_s(), pi_content(), s, i, e);
        crate::interp::grammar::lemma_plus_class(crate::common::space(), s.subrange(i, m));
        let y = s.subrange(m, e);
        let k = lemma_skip_space(s, m, e);
        assert(y.subrange(k - m, y.len() as int) =~= s.subrange(k, e));
        lemma_pi_content_suffix(y, k - m);
        let c = s.subrange(k, len - 2);
        assert forall|q: int| 0 <= q < s.subrange(i, k).len() implies crate::common::space()(#[trigger] s.subrange(i, k)[q]) by {
            if i + q < m {
                assert(s.subrange(i, m)[q] == s[i + q]);
            }
        }
        crate::interp::grammar::lemma_plus_class(crate::common::space(), s.subrange(i, k));
        assert(pi_parts(s, t, c));
        (t, c)
    }
}

/// The first position from `p` before `e` that is not white space.
proof fn lemma_skip_space(s: Seq<u32>, p: int, e: int) -> (k: int)
    requires
        0 <= p <= e <= s.len(),
    ensures
        p <= k <= e,
        forall|q: int| p <= q < k ==> crate::common::space()(#[trigger] s[q]),
        k == e || !crate::common::space()(s[k]),
    decreases e - p,
{
    if p == e || !crate::common::space()(s[p]) {
        p
    } else {
        lemma_skip_space(s, p + 1, e)
    }
}

// --- From `c_element` to the tree -------------------------------------------------------------------

/// The item `it` can be put in the tree: a tag has its attributes, a character reference is legal,
/// and a reference reads nodes at fuel `f`.
pub open spec fn c_ok(ctx: TreeCtx, f: nat, it: CItem) -> bool {
    if it is Tag {
        has_attrs(ctx, it->Tag_0)
    } else if it is Chr {
        wfc_legal_character(it->Chr_0)
    } else {
        exists|ns: Seq<RawNode>| #[trigger] nodes_at(ctx, f)(it->Ref_0, ns)
    }
}

/// Every item of a trace can be put in the tree.
pub open spec fn cg(ctx: TreeCtx, f: nat) -> spec_fn(Seq<CItem>) -> bool {
    |o: Seq<CItem>| forall|k: int| 0 <= k < o.len() ==> c_ok(ctx, f, #[trigger] o[k])
}

/// Any pair of traces.
pub open spec fn any_ct() -> Rel<CItem, RawNode> {
    |s: Seq<u32>, o: Seq<CItem>, o2: Seq<RawNode>| true
}

proof fn lemma_ct_ok(ctx: TreeCtx, f: nat)
    ensures
        rel_ok(any_ct(), cg(ctx, f)),
{
    reveal(rel_ok);
    assert forall|o: Seq<CItem>, i: int, j: int| cg(ctx, f)(o) && 0 <= i <= j <= o.len() implies #[trigger] cg(ctx, f)(o.subrange(i, j)) by {
        assert forall|k: int| 0 <= k < o.subrange(i, j).len() implies c_ok(ctx, f, #[trigger] o.subrange(i, j)[k]) by {
            assert(o.subrange(i, j)[k] == o[i + k]);
        }
    }
}

/// The leaves of content.
proof fn lemma_ct_leaves(ctx: TreeCtx, f: nat)
    ensures
        sim(t_lang(p_char_data(), nothing::<CItem>()), t_lang(p_char_data(), text_leaf()), any_ct(), cg(ctx, f)),
        sim(
            reference_t(c_chr(), c_ref()),
            t_alt(ref_nodes(nodes_at(ctx, f)), t_lang(legal_char_ref(), crate::tree::char_leaf())),
            any_ct(),
            cg(ctx, f),
        ),
        sim(t_lang(p_cd_sect(), nothing::<CItem>()), t_lang(p_cd_sect(), cdata_leaf()), any_ct(), cg(ctx, f)),
        sim(t_lang(p_pi(), nothing::<CItem>()), pi_leaf(), any_ct(), cg(ctx, f)),
        sim(t_lang(p_comment(), nothing::<CItem>()), t_lang(p_comment(), comment_leaf()), any_ct(), cg(ctx, f)),
        sim(t_lang(p_etag(), nothing::<CItem>()), t_lang(p_etag(), nothing::<RawNode>()), any_ct(), cg(ctx, f)),
{
    let r = any_ct();
    let g = cg(ctx, f);
    lemma_sim_lang(p_char_data(), nothing::<CItem>(), text_leaf(), r, g);
    lemma_sim_lang(p_cd_sect(), nothing::<CItem>(), cdata_leaf(), r, g);
    lemma_sim_lang(p_comment(), nothing::<CItem>(), comment_leaf(), r, g);
    lemma_sim_lang(p_etag(), nothing::<CItem>(), nothing::<RawNode>(), r, g);
    let ec = ref_nodes(nodes_at(ctx, f));
    assert(sim(c_ref(), ec, r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<CItem>| #[trigger] c_ref()(s, o) && g(o) implies exists|o2: Seq<RawNode>| #[trigger] ec(s, o2) && r(s, o, o2) by {
            assert(c_ok(ctx, f, o[0]));
            let ns = choose|ns: Seq<RawNode>| #[trigger] nodes_at(ctx, f)(ref_name(s), ns);
            assert(ec(s, ns));
        }
    }
    let c1 = t_lang(p_char_ref(), c_chr());
    let c2 = t_lang(legal_char_ref(), crate::tree::char_leaf());
    assert(sim(c1, c2, r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<CItem>| #[trigger] c1(s, o) && g(o) implies exists|o2: Seq<RawNode>| #[trigger] c2(s, o2) && r(s, o, o2) by {
            assert(c_ok(ctx, f, o[0]));
            assert(o[0]->Chr_0 == s);
            assert(c2(s, crate::tree::char_leaf()(s)));
        }
    }
    lemma_sim_alt(c_ref(), c1, ec, c2, r, g);
    assert(sim(t_lang(p_pi(), nothing::<CItem>()), pi_leaf(), r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<CItem>| #[trigger] t_lang(p_pi(), nothing::<CItem>())(s, o) && g(o) implies exists|o2: Seq<RawNode>|
            #[trigger] pi_leaf()(s, o2) && r(s, o, o2) by {
            let (t, c) = lemma_pi_parts_exist(s);
            assert(pi_leaf()(s, seq![RawNode::Pi(t, c)]));
        }
    }
}

/// **Content in `c_content` with items that can be put in the tree has a tree trace**, given
/// elements that do.
proof fn lemma_ct_content(ctx: TreeCtx, f: nat, el1: Traced<CItem>, el2: Traced<RawNode>)
    requires
        sim(el1, el2, any_ct(), cg(ctx, f)),
    ensures
        sim(content_t_with(nothing::<CItem>(), c_chr(), c_ref(), el1), tree_content_with(ref_nodes(nodes_at(ctx, f)), el2), any_ct(), cg(ctx, f)),
{
    let r = any_ct();
    let g = cg(ctx, f);
    lemma_ct_ok(ctx, f);
    lemma_ct_leaves(ctx, f);
    let p = nothing::<CItem>();
    let cd1 = t_lang(p_char_data(), p);
    let cd2 = t_lang(p_char_data(), text_leaf());
    let rf1 = reference_t(c_chr(), c_ref());
    let rf2 = t_alt(ref_nodes(nodes_at(ctx, f)), t_lang(legal_char_ref(), crate::tree::char_leaf()));
    let cs1 = t_lang(p_cd_sect(), p);
    let cs2 = t_lang(p_cd_sect(), cdata_leaf());
    let pi1 = t_lang(p_pi(), p);
    let pi2 = pi_leaf();
    let cm1 = t_lang(p_comment(), p);
    let cm2 = t_lang(p_comment(), comment_leaf());
    lemma_sim_alt(pi1, cm1, pi2, cm2, r, g);
    lemma_sim_alt(cs1, t_alt(pi1, cm1), cs2, t_alt(pi2, cm2), r, g);
    lemma_sim_alt(rf1, t_alt(cs1, t_alt(pi1, cm1)), rf2, t_alt(cs2, t_alt(pi2, cm2)), r, g);
    lemma_sim_alt(el1, t_alt(rf1, t_alt(cs1, t_alt(pi1, cm1))), el2, t_alt(rf2, t_alt(cs2, t_alt(pi2, cm2))), r, g);
    lemma_sim_opt(cd1, cd2, r, g);
    let it1 = t_alt(el1, t_alt(rf1, t_alt(cs1, t_alt(pi1, cm1))));
    let it2 = t_alt(el2, t_alt(rf2, t_alt(cs2, t_alt(pi2, cm2))));
    lemma_sim_cat(it1, t_opt(cd1), it2, t_opt(cd2), r, g);
    lemma_sim_star(t_cat(it1, t_opt(cd1)), t_cat(it2, t_opt(cd2)), r, g);
    lemma_sim_cat(t_opt(cd1), t_star(t_cat(it1, t_opt(cd1))), t_opt(cd2), t_star(t_cat(it2, t_opt(cd2))), r, g);
}

/// The element node of a tag with attributes, whose content's nodes are `inner`.
pub open spec fn node_of(ctx: TreeCtx, w: Seq<u32>, inner: Seq<RawNode>) -> RawNode {
    let (n, ats) = choose|n: Seq<u32>, ats: Seq<RawAttribute>| #[trigger] tag_attributes(ctx, w, n, ats);
    RawNode::Element(RawElement { name: n, attributes: ats, children: merge_text(inner) })
}

/// A tag with attributes has its element node.
proof fn lemma_node_of(ctx: TreeCtx, w: Seq<u32>, inner: Seq<RawNode>)
    requires
        has_attrs(ctx, w),
    ensures
        element_node(ctx, w, inner, node_of(ctx, w, inner)),
        node_of(ctx, w, inner) is Element,
{
    let (n, ats) = choose|n: Seq<u32>, ats: Seq<RawAttribute>| #[trigger] tag_attributes(ctx, w, n, ats);
    let e = RawElement { name: n, attributes: ats, children: merge_text(inner) };
    assert(tag_attributes(ctx, w, e.name, e.attributes));
}

/// An empty-element tag gives an element node.
proof fn lemma_ct_empty(ctx: TreeCtx, f: nat)
    ensures
        sim(
            t_lang(p_empty_elem_tag(), c_tag()),
            t_wrap(t_lang(p_empty_elem_tag(), nothing::<RawNode>()), |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x)),
            any_ct(),
            cg(ctx, f),
        ),
{
    let w = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let a = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    assert forall|s: Seq<u32>, o: Seq<CItem>| #[trigger] t_lang(p_empty_elem_tag(), c_tag())(s, o) && cg(ctx, f)(o) implies exists|o2: Seq<RawNode>|
        #[trigger] t_wrap(a, w)(s, o2) && any_ct()(s, o, o2) by {
        assert(c_ok(ctx, f, o[0]));
        let inner = Seq::<RawNode>::empty();
        lemma_node_of(ctx, s, inner);
        let x = node_of(ctx, s, inner);
        assert(a(s, inner));
        assert(w(s, inner, x));
        assert(t_wrap(a, w)(s, seq![x]));
    }
}

/// A start tag, content and end tag give an element node.
proof fn lemma_ct_stag(ctx: TreeCtx, f: nat, b1: Traced<CItem>, b2: Traced<RawNode>)
    requires
        sim(b1, b2, any_ct(), cg(ctx, f)),
    ensures
        sim(
            t_cat(t_lang(p_stag(), c_tag()), b1),
            t_wrap(
                t_cat(t_lang(p_stag(), nothing::<RawNode>()), b2),
                |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                    exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
            ),
            any_ct(),
            cg(ctx, f),
        ),
{
    let w = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let a = t_cat(t_lang(p_stag(), nothing::<RawNode>()), b2);
    lemma_ct_ok(ctx, f);
    assert forall|s: Seq<u32>, o: Seq<CItem>| #[trigger] t_cat(t_lang(p_stag(), c_tag()), b1)(s, o) && cg(ctx, f)(o) implies exists|o2: Seq<RawNode>|
        #[trigger] t_wrap(a, w)(s, o2) && any_ct()(s, o, o2) by {
        let (i, j) = choose|i: int, j: int|
            0 <= i <= s.len() && 0 <= j <= o.len() && t_lang(p_stag(), c_tag())(s.subrange(0, i), o.subrange(0, j)) && b1(
                s.subrange(i, s.len() as int),
                o.subrange(j, o.len() as int),
            );
        let tag = s.subrange(0, i);
        assert(o.subrange(0, j) == seq![CItem::Tag(tag)]);
        assert(o[0] == o.subrange(0, j)[0]);
        assert(c_ok(ctx, f, o[0]));
        lemma_g_sub(any_ct(), cg(ctx, f), o, j, o.len() as int);
        let inner = choose|inner: Seq<RawNode>| #[trigger] b2(s.subrange(i, s.len() as int), inner) && any_ct()(s.subrange(i, s.len() as int), o.subrange(j, o.len() as int), inner);
        assert(t_lang(p_stag(), nothing::<RawNode>())(s.subrange(0, i), Seq::<RawNode>::empty()));
        assert(inner.subrange(0, 0) =~= Seq::<RawNode>::empty());
        assert(inner.subrange(0, inner.len() as int) =~= inner);
        assert(a(s, inner));
        lemma_node_of(ctx, tag, inner);
        let x = node_of(ctx, tag, inner);
        assert(w(s, inner, x));
        assert(t_wrap(a, w)(s, seq![x]));
    }
}

/// **A `c_element` trace whose items can be put in the tree gives a tree trace**, at the same
/// depth; so does content.
pub proof fn lemma_c_tree_at(ctx: TreeCtx, f: nat, d: nat)
    ensures
        sim(c_element_at(d), tree_element_at(ctx, ref_nodes(nodes_at(ctx, f)), d), any_ct(), cg(ctx, f)),
        sim(c_content_at(d), tree_content_with(ref_nodes(nodes_at(ctx, f)), tree_element_at(ctx, ref_nodes(nodes_at(ctx, f)), d)), any_ct(), cg(ctx, f)),
    decreases d,
{
    let ec = ref_nodes(nodes_at(ctx, f));
    let r = any_ct();
    let g = cg(ctx, f);
    if d == 0 {
        assert forall|s: Seq<u32>, o: Seq<CItem>| #[trigger] c_element_at(0)(s, o) && g(o) implies exists|o2: Seq<RawNode>|
            #[trigger] tree_element_at(ctx, ec, 0)(s, o2) && r(s, o, o2) by {}
    } else {
        let dm = (d - 1) as nat;
        lemma_c_tree_at(ctx, f, dm);
        lemma_ct_ok(ctx, f);
        lemma_ct_leaves(ctx, f);
        let in1 = c_element_at(dm);
        let in2 = tree_element_at(ctx, ec, dm);
        let ct1 = content_t_with(nothing::<CItem>(), c_chr(), c_ref(), in1);
        let ct2 = tree_content_with(ec, in2);
        let et1 = t_lang(p_etag(), nothing::<CItem>());
        let et2 = t_lang(p_etag(), nothing::<RawNode>());
        lemma_sim_cat(ct1, et1, ct2, et2, r, g);
        lemma_ct_stag(ctx, f, t_cat(ct1, et1), t_cat(ct2, et2));
        lemma_ct_empty(ctx, f);
        lemma_sim_alt(
            t_lang(p_empty_elem_tag(), c_tag()),
            t_cat(t_lang(p_stag(), c_tag()), t_cat(ct1, et1)),
            t_wrap(t_lang(p_empty_elem_tag(), nothing::<RawNode>()), |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x)),
            t_wrap(
                t_cat(t_lang(p_stag(), nothing::<RawNode>()), t_cat(ct2, et2)),
                |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                    exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
            ),
            r,
            g,
        );
        assert(c_element_at(d) == c_element_with(in1));
        assert(tree_element_at(ctx, ec, d) == tree_element_with(ctx, ec, in2));
    }
    lemma_ct_content(ctx, f, c_element_at(d), tree_element_at(ctx, ec, d));
}

// --- References the document element reaches ------------------------------------------------------

/// The reference `(a, m)` is reached, over the DTD as read, from a reference of the document
/// element `t[i..j]`.
pub open spec fn dr(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, a: bool, m: Seq<u32>) -> bool {
    exists|ns: Seq<RefT>, k: int|
        #![trigger element_refs()(t.subrange(i, j), ns), ns[k]]
        element_refs()(t.subrange(i, j), ns) && 0 <= k < ns.len() && reaches(dtd_text(t, x0), ns[k].0, ns[k].1, a, m)
}

/// One edge further is still reached.
proof fn lemma_dr_edge(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, a: bool, m: Seq<u32>, b: bool, mm: Seq<u32>)
    requires
        dr(t, x0, i, j, a, m),
        ref_edge(dtd_text(t, x0), a, m, b, mm),
    ensures
        dr(t, x0, i, j, b, mm),
{
    let x = dtd_text(t, x0);
    let (ns, k) = choose|ns: Seq<RefT>, k: int|
        #![trigger element_refs()(t.subrange(i, j), ns), ns[k]]
        element_refs()(t.subrange(i, j), ns) && 0 <= k < ns.len() && reaches(x, ns[k].0, ns[k].1, a, m);
    if (ns[k].0, ns[k].1) == (a, m) {
        assert(ref_path(x, ns[k].0, ns[k].1, b, mm, 1));
    } else {
        let kk = choose|kk: nat| #[trigger] ref_path(x, ns[k].0, ns[k].1, a, m, kk);
        crate::interp::t4a::lemma_ref_path_snoc(x, ns[k].0, ns[k].1, a, m, b, mm, kk);
        assert(ref_path(x, ns[k].0, ns[k].1, b, mm, kk + 1));
    }
    assert(reaches(x, ns[k].0, ns[k].1, b, mm));
}

/// A path further is still reached.
proof fn lemma_dr_path(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, a: bool, m: Seq<u32>, b: bool, mm: Seq<u32>, k: nat)
    requires
        dr(t, x0, i, j, a, m),
        ref_path(dtd_text(t, x0), a, m, b, mm, k),
    ensures
        dr(t, x0, i, j, b, mm),
    decreases k,
{
    let x = dtd_text(t, x0);
    if k <= 1 {
        lemma_dr_edge(t, x0, i, j, a, m, b, mm);
    } else {
        let (a2, n2) = choose|a2: bool, n2: Seq<u32>| ref_edge(x, a, m, a2, n2) && ref_path(x, a2, n2, b, mm, (k - 1) as nat);
        lemma_dr_edge(t, x0, i, j, a, m, a2, n2);
        lemma_dr_path(t, x0, i, j, a2, n2, b, mm, (k - 1) as nat);
    }
}

/// A reached reference reaches no unread one, when part (A) does not hold.
proof fn lemma_dr_read(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, a: bool, m: Seq<u32>)
    requires
        dr(t, x0, i, j, a, m),
        !unread_a(t, x0, i, j),
    ensures
        no_unread_from(dtd_text(t, x0), a, m),
{
    let x = dtd_text(t, x0);
    assert forall|b: bool, mm: Seq<u32>| #[trigger] reaches(x, a, m, b, mm) implies !unread_ref(x, mm) by {
        if (a, m) != (b, mm) {
            let k = choose|k: nat| #[trigger] ref_path(x, a, m, b, mm, k);
            lemma_dr_path(t, x0, i, j, a, m, b, mm, k);
        }
        let (ns, k) = choose|ns: Seq<RefT>, k: int|
            #![trigger element_refs()(t.subrange(i, j), ns), ns[k]]
            element_refs()(t.subrange(i, j), ns) && 0 <= k < ns.len() && reaches(x, ns[k].0, ns[k].1, b, mm);
        if unread_ref(x, mm) {
            assert(unread_a(t, x0, i, j));
        }
    }
}

/// A reached reference is `reachable` (where the rules apply).
proof fn lemma_dr_reachable(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, a: bool, m: Seq<u32>)
    requires
        dr(t, x0, i, j, a, m),
        doc_split_raw(t, x0, i, j),
    ensures
        reachable(t, dtd_text(t, x0), a, m),
{
    let x = dtd_text(t, x0);
    let (ns, k) = choose|ns: Seq<RefT>, k: int|
        #![trigger element_refs()(t.subrange(i, j), ns), ns[k]]
        element_refs()(t.subrange(i, j), ns) && 0 <= k < ns.len() && reaches(x, ns[k].0, ns[k].1, a, m);
    assert(doc_split(t, x, i, j));
}

/// A reached reference in an attribute value has a normalized text.
proof fn lemma_dr_good(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, m: Seq<u32>)
    requires
        p_doc_ok(t),
        doc_split_raw(t, x0, i, j),
        !unread_a(t, x0, i, j),
        dr(t, x0, i, j, true, m),
    ensures
        good_a(dtd_text(t, x0), m),
{
    lemma_dr_reachable(t, x0, i, j, true, m);
    lemma_dr_read(t, x0, i, j, true, m);
    lemma_reached_att_norm(t, dtd_text(t, x0), m);
}

// --- The tree ---------------------------------------------------------------------------------------

/// What the induction assumes of the document `t` at its split `x0`, `i`, `j`, with the reading
/// `ts` of its start tags at fuel `ff`: the XML 1.0 rules, and `OUT-OF-SCOPE-UNREAD-ENTITY` does
/// not hold there.
pub open spec fn ex_hyp(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, ff: nat, ts: Seq<Seq<u32>>) -> bool {
    &&& p_doc_ok(t)
    &&& doc_split_raw(t, x0, i, j)
    &&& p_element()(t.subrange(i, j))
    &&& !unread_a(t, x0, i, j)
    &&& !unread_b(t, x0, i, j)
    &&& tag_element_t(ref_tags(tags_at(dtd_text(t, x0), ff)))(t.subrange(i, j), ts)
}

/// A tag of the reading whose references are good has its attributes.
#[verifier::spinoff_prover]
proof fn lemma_tag_ok(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, ff: nat, ts: Seq<Seq<u32>>, w: Seq<u32>, ns: Seq<RefT>, cs: Seq<RefT>)
    requires
        ex_hyp(t, x0, i, j, ff, ts),
        ts.contains(w),
        p_stag()(w) || p_empty_elem_tag()(w),
        within(tag_out(false, w), ns),
        within(tag_out(true, w), cs),
        att_refs_good(dtd_text(t, x0), ns),
        chars_legal(cs),
    ensures
        has_attrs(tree_ctx(t, x0), w),
{
    hide(p_doc_ok);
    hide(tag_element_t);
    hide(unread_a);
    hide(unread_b);
    let ctx = tree_ctx(t, x0);
    let ps = crate::interp::tagsok::lemma_parts_exist(w);
    crate::interp::notree::lemma_parts_layout(w, ps);
    let q = choose|q: int| 0 <= q < ts.len() && ts[q] == w;
    crate::interp::tagsok::lemma_defaults_ok(t, x0, i, j, ff, ts, q, ps);
    crate::interp::tagsok::lemma_spec_ok(ctx, w, ps, ns, cs);
    let ats = crate::interp::attrsexist::lemma_tag_attributes_exist(ctx, w, ps);
    assert(tag_attributes(ctx, w, ps[0], ats));
}

/// The items of a level (the document element, or a replacement text read in content) can be put
/// in the tree, given that the references it holds read nodes.
#[verifier::spinoff_prover]
proof fn lemma_level_ok(
    t: Seq<u32>,
    x0: Seq<u32>,
    i: int,
    j: int,
    ff: nat,
    ts: Seq<Seq<u32>>,
    g: nat,
    z: Seq<u32>,
    co: Seq<CItem>,
    tz: Seq<Seq<u32>>,
    ns: Seq<RefT>,
    cs: Seq<RefT>,
)
    requires
        ex_hyp(t, x0, i, j, ff, ts),
        tr(tags_at(dtd_text(t, x0), g))(z, tz, co),
        within(tz, ts),
        pr(false)(z, co, ns),
        pr(true)(z, co, cs),
        att_refs_good(dtd_text(t, x0), ns),
        chars_legal(cs),
        forall|k: int| 0 <= k < ns.len() && !(#[trigger] ns[k]).0 ==> dr(t, x0, i, j, false, ns[k].1),
        forall|mm: Seq<u32>, tmm: Seq<Seq<u32>>|
            dr(t, x0, i, j, false, mm) && #[trigger] tags_at(dtd_text(t, x0), g)(mm, tmm) && within(tmm, ts) ==> exists|nn: Seq<RawNode>|
                #[trigger] nodes_at(tree_ctx(t, x0), g)(mm, nn),
    ensures
        cg(tree_ctx(t, x0), g)(co),
{
    hide(ex_hyp);
    hide(dr);
    hide(nodes_at);
    hide(tags_at);
    let ctx = tree_ctx(t, x0);
    let x = dtd_text(t, x0);
    assert forall|k: int| 0 <= k < co.len() implies c_ok(ctx, g, #[trigger] co[k]) by {
        let it = co[k];
        assert(item_in(tags_at(x, g), tz, it));
        assert(item_out(false, it, ns));
        assert(item_out(true, it, cs));
        if it is Tag {
            let w = it->Tag_0;
            let i2 = choose|i2: int| 0 <= i2 < tz.len() && tz[i2] == w;
            assert(ts.contains(tz[i2]));
            lemma_tag_ok(t, x0, i, j, ff, ts, w, ns, cs);
        } else if it is Chr {
            let i2 = choose|i2: int| 0 <= i2 < cs.len() && cs[i2] == (false, it->Chr_0);
            assert(wfc_legal_character(cs[i2].1));
        } else {
            let mm = it->Ref_0;
            let tmm = choose|tmm: Seq<Seq<u32>>| #[trigger] tags_at(x, g)(mm, tmm) && within(tmm, tz);
            assert forall|q: int| 0 <= q < tmm.len() implies ts.contains(#[trigger] tmm[q]) by {
                let i3 = choose|i3: int| 0 <= i3 < tz.len() && tz[i3] == tmm[q];
                assert(ts.contains(tz[i3]));
            }
            let i2 = choose|i2: int| 0 <= i2 < ns.len() && ns[i2] == (false, mm);
            assert(!ns[i2].0);
            assert(dr(t, x0, i, j, false, ns[i2].1));
        }
    }
}

/// The references of a replacement text read from a reached reference are reached, and good.
#[verifier::spinoff_prover]
proof fn lemma_rt_level(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, m: Seq<u32>, r: Seq<u32>, ns: Seq<RefT>, cs: Seq<RefT>)
    requires
        p_doc_ok(t),
        doc_split_raw(t, x0, i, j),
        !unread_a(t, x0, i, j),
        dr(t, x0, i, j, false, m),
        rt_of(dtd_text(t, x0), m, r),
        rt_refs(false, r, ns),
        rt_char_refs(false, r, cs),
    ensures
        forall|k: int| 0 <= k < ns.len() ==> dr(t, x0, i, j, (#[trigger] ns[k]).0, ns[k].1),
        att_refs_good(dtd_text(t, x0), ns),
        chars_legal(cs),
{
    hide(p_doc_ok);
    let x = dtd_text(t, x0);
    assert forall|k: int| 0 <= k < ns.len() implies dr(t, x0, i, j, (#[trigger] ns[k]).0, ns[k].1) by {
        assert(ns[k] == (ns[k].0, ns[k].1));
        assert(ref_edge(x, false, m, ns[k].0, ns[k].1));
        lemma_dr_edge(t, x0, i, j, false, m, ns[k].0, ns[k].1);
    }
    assert forall|k: int| 0 <= k < ns.len() && (#[trigger] ns[k]).0 implies good_a(x, ns[k].1) by {
        lemma_dr_good(t, x0, i, j, ns[k].1);
    }
    lemma_dr_reachable(t, x0, i, j, false, m);
    reveal(p_doc_ok);
    assert(crate::expansion::entities_legal_characters()(t));
    assert forall|k: int| 0 <= k < cs.len() implies wfc_legal_character((#[trigger] cs[k]).1) by {
        assert(reachable(t, x, false, m) && rt_of(x, m, r) && rt_char_refs(false, r, cs));
    }
}

/// **Every reference the document element reaches in content reads nodes**, at the fuel of its
/// start-tag reading.
pub proof fn lemma_nodes_exist(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, ff: nat, ts: Seq<Seq<u32>>, f: nat, m: Seq<u32>, tm: Seq<Seq<u32>>)
    requires
        ex_hyp(t, x0, i, j, ff, ts),
        dr(t, x0, i, j, false, m),
        tags_at(dtd_text(t, x0), f)(m, tm),
        within(tm, ts),
    ensures
        exists|nn: Seq<RawNode>| #[trigger] nodes_at(tree_ctx(t, x0), f)(m, nn),
    decreases f,
{
    let ctx = tree_ctx(t, x0);
    let x = dtd_text(t, x0);
    assert(f > 0);
    let g = (f - 1) as nat;
    assert(tags_at(x, f) == tags_with(x, tags_at(x, g)));
    assert(nodes_at(ctx, f) == nodes_with(ctx, nodes_at(ctx, g)));
    if exists|r: Seq<u32>| rt_of(x, m, r) {
        let r = choose|r: Seq<u32>| rt_of(x, m, r) && tag_content_t(ref_tags(tags_at(x, g)))(r, tm);
        let co = lemma_tags_c_content(tags_at(x, g), r, tm);
        let (ns, cs) = lemma_c_content_refs(r, co);
        lemma_rt_level(t, x0, i, j, m, r, ns, cs);
        assert forall|mm: Seq<u32>, tmm: Seq<Seq<u32>>|
            dr(t, x0, i, j, false, mm) && #[trigger] tags_at(x, g)(mm, tmm) && within(tmm, ts) implies exists|nn: Seq<RawNode>|
            #[trigger] nodes_at(ctx, g)(mm, nn) by {
            lemma_nodes_exist(t, x0, i, j, ff, ts, g, mm, tmm);
        }
        assert forall|k: int| 0 <= k < ns.len() && !(#[trigger] ns[k]).0 implies dr(t, x0, i, j, false, ns[k].1) by {
            assert(dr(t, x0, i, j, ns[k].0, ns[k].1));
        }
        lemma_level_ok(t, x0, i, j, ff, ts, g, r, co, tm, ns, cs);
        let d = choose|d: nat| #[trigger] c_content_at(d)(r, co);
        lemma_c_tree_at(ctx, g, d);
        let nn = choose|nn: Seq<RawNode>|
            #[trigger] tree_content_with(ref_nodes(nodes_at(ctx, g)), tree_element_at(ctx, ref_nodes(nodes_at(ctx, g)), d))(r, nn) && any_ct()(r, co, nn);
        assert(tree_content_t(ctx, ref_nodes(nodes_at(ctx, g)))(r, nn));
        assert(nodes_at(ctx, f)(m, nn));
    } else {
        lemma_dr_read(t, x0, i, j, false, m);
        assert(reaches(x, false, m, false, m));
        assert(!unread_ref(x, m));
        assert(nodes_at(ctx, f)(m, seq![RawNode::Text(seq![crate::expansion::predefined_char(m)])]));
    }
}

/// A trace of the tree grammar of an element is one element node.
proof fn lemma_one_element(ctx: TreeCtx, ec: Traced<RawNode>, d: nat, u: Seq<u32>, o: Seq<RawNode>) -> (e: RawElement)
    requires
        tree_element_at(ctx, ec, d)(u, o),
    ensures
        o == seq![RawNode::Element(e)],
{
    assert(d > 0);
    let el = tree_element_at(ctx, ec, (d - 1) as nat);
    assert(tree_element_at(ctx, ec, d) == tree_element_with(ctx, ec, el));
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let a2 = t_cat(t_lang(p_stag(), nothing::<RawNode>()), t_cat(tree_content_with(ec, el), t_lang(p_etag(), nothing::<RawNode>())));
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    if t_wrap(a1, w1)(u, o) {
        let (inner, x) = choose|inner: Seq<RawNode>, x: RawNode| #[trigger] a1(u, inner) && #[trigger] w1(u, inner, x) && o == seq![x];
        let e = choose|e: RawElement| #![trigger tag_attributes(ctx, u, e.name, e.attributes)] x == RawNode::Element(e) && tag_attributes(ctx, u, e.name, e.attributes) && e.children == merge_text(inner);
        e
    } else {
        assert(t_wrap(a2, w2)(u, o));
        let (inner, x) = choose|inner: Seq<RawNode>, x: RawNode| #[trigger] a2(u, inner) && #[trigger] w2(u, inner, x) && o == seq![x];
        let i = choose|i: int| 0 <= i <= u.len() && #[trigger] p_stag()(u.subrange(0, i)) && element_node(ctx, u.subrange(0, i), inner, x);
        let tag = u.subrange(0, i);
        let e = choose|e: RawElement| #![trigger tag_attributes(ctx, tag, e.name, e.attributes)] x == RawNode::Element(e) && tag_attributes(ctx, tag, e.name, e.attributes) && e.children == merge_text(inner);
        e
    }
}

/// **A document that passes the XML 1.0 rules and does not break `OUT-OF-SCOPE-UNREAD-ENTITY`
/// has a tree** (decision 0012, point 8, the existence half).
pub proof fn lemma_tree_exists(s: Seq<u32>)
    requires
        p_doc_ok(le_norm(s)),
        !out_of_scope_unread(s),
    ensures
        exists|e: RawElement| #[trigger] doc_tree(s, e),
{
    let t = le_norm(s);
    let (x, i, j) = crate::interp::t4a::lemma_doc_split_exists(t);
    let x0 = choose|x0: Seq<u32>| #[trigger] doc_split_raw(t, x0, i, j) && x == dtd_text(t, x0);
    crate::interp::unread::lemma_oosu_def(s);
    assert(!unread_a(t, x0, i, j) && !unread_b(t, x0, i, j));
    let u = t.subrange(i, j);
    let (ff, ts) = crate::interp::tagsexist::lemma_doc_tags_exist(t, x0, i, j);
    assert(ex_hyp(t, x0, i, j, ff, ts));
    let ctx = tree_ctx(t, x0);
    let co = lemma_tags_c(tags_at(x, ff), u, ts);
    let (ns, cs) = lemma_c_refs(u, co);
    assert forall|k: int| 0 <= k < ns.len() implies dr(t, x0, i, j, (#[trigger] ns[k]).0, ns[k].1) by {
        assert(reaches(x, ns[k].0, ns[k].1, ns[k].0, ns[k].1));
    }
    assert forall|k: int| 0 <= k < ns.len() && !(#[trigger] ns[k]).0 implies dr(t, x0, i, j, false, ns[k].1) by {
        assert(dr(t, x0, i, j, ns[k].0, ns[k].1));
    }
    assert forall|k: int| 0 <= k < ns.len() && (#[trigger] ns[k]).0 implies good_a(x, ns[k].1) by {
        assert(dr(t, x0, i, j, ns[k].0, ns[k].1));
        lemma_dr_good(t, x0, i, j, ns[k].1);
    }
    assert(crate::expansion::entities_legal_characters()(t));
    assert forall|k: int| 0 <= k < cs.len() implies wfc_legal_character((#[trigger] cs[k]).1) by {
        assert(doc_split_raw(t, x0, i, j) && element_char_refs()(u, cs));
    }
    assert forall|q: int| 0 <= q < ts.len() implies ts.contains(#[trigger] ts[q]) by {}
    assert forall|mm: Seq<u32>, tmm: Seq<Seq<u32>>|
        dr(t, x0, i, j, false, mm) && #[trigger] tags_at(x, ff)(mm, tmm) && within(tmm, ts) implies exists|nn: Seq<RawNode>|
        #[trigger] nodes_at(ctx, ff)(mm, nn) by {
        lemma_nodes_exist(t, x0, i, j, ff, ts, ff, mm, tmm);
    }
    lemma_level_ok(t, x0, i, j, ff, ts, ff, u, co, ts, ns, cs);
    let d = choose|d: nat| #[trigger] c_element_at(d)(u, co);
    lemma_c_tree_at(ctx, ff, d);
    let o = choose|o: Seq<RawNode>| #[trigger] tree_element_at(ctx, ref_nodes(nodes_at(ctx, ff)), d)(u, o) && any_ct()(u, co, o);
    let e = lemma_one_element(ctx, ref_nodes(nodes_at(ctx, ff)), d, u, o);
    assert(tree_element_t(ctx, ref_nodes(nodes_at(ctx, ff)))(u, seq![RawNode::Element(e)]));
    assert(doc_tree(s, e));
}

} // verus!
