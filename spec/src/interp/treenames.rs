//! The names of the tree, from the start tags (decision 0012, point 7; the names-only pass of the
//! memory fix for `document_result`).
//!
//! Rule `NS-P-7-QNAME` asks that every element and attribute name in the tree be a [7] `QName`
//! (`namespaces::tree_qnames`). An element's attributes are those its start tag specifies, then the
//! defaults of its type that the tag does not specify (`tree::tag_attributes`). So the tree's
//! names are a matter of the start tags' names (`lemma_tree_qnames_tags`): every start event of a
//! tree has the attributes of some tag (`lemma_tree_ta`), and the tree's start events name what
//! the start-tag reading names (`treetags::lemma_tree_tags`). No tree need be built.

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::defaults::{has_default, ref_tags, tag_element_t, tags_at};
#[cfg(verus_only)]
use crate::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::expansion::{legal_char_ref, nothing, rt_of};
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::attrs::{defaults_for_roots, dtd_roots_of};
#[cfg(verus_only)]
use crate::interp::content::{Event, ser_node};
use crate::interp::entities::seq_eq;
use crate::interp::namespaces::is_qname_by_parts;
#[cfg(verus_only)]
use crate::interp::namespaces::{ev_all, lemma_ev_all_cat};
#[cfg(verus_only)]
use crate::interp::simtrace::{
    Rel, lemma_sim_alt, lemma_sim_cat, lemma_sim_lang, lemma_sim_opt, lemma_sim_star, rel_ok, sim,
};
#[cfg(verus_only)]
use crate::interp::tags::vv;
#[cfg(verus_only)]
use crate::interp::treelimits::vvv;
#[cfg(verus_only)]
use crate::interp::treetags::{
    ev_names, lemma_ser_children, lemma_ser_one, lemma_ser_seq_app, ser_seq, spec_names,
};
#[cfg(verus_only)]
use crate::namespaces::ns_p_qname;
#[cfg(verus_only)]
use crate::normalize::le_norm;
#[cfg(verus_only)]
use crate::params::{doc_standalone, dtd_text};
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::traced::*;
#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;

verus! {

// --- Every start event has the attributes of a tag ----------------------------------------------------

/// A start event has the attributes of some start tag (`tree::tag_attributes`).
pub open spec fn ta_ev(ctx: TreeCtx) -> spec_fn(Event) -> bool {
    |ev: Event| ev is Start ==> exists|tag: Seq<u32>| #[trigger] tag_attributes(ctx, tag, ev->Start_0, ev->Start_1)
}

/// Every start event of the nodes has the attributes of some start tag.
pub open spec fn nodes_ta(ctx: TreeCtx, ns: Seq<RawNode>) -> bool {
    ev_all(ta_ev(ctx), ser_seq(ns))
}

/// The same trace, every start event of which has the attributes of a tag.
pub open spec fn tr_ta(ctx: TreeCtx) -> Rel<RawNode, RawNode> {
    |s: Seq<u32>, o: Seq<RawNode>, o2: Seq<RawNode>| o2 == o && nodes_ta(ctx, o)
}

/// Any trace.
pub open spec fn any_n() -> spec_fn(Seq<RawNode>) -> bool {
    |o: Seq<RawNode>| true
}

proof fn lemma_tr_ta_ok(ctx: TreeCtx)
    ensures
        rel_ok(tr_ta(ctx), any_n()),
{
    reveal(rel_ok);
    assert(nodes_ta(ctx, Seq::<RawNode>::empty())) by {
        assert(ser_seq(Seq::<RawNode>::empty()) =~= Seq::<Event>::empty());
    }
    assert forall|s1: Seq<u32>, o1: Seq<RawNode>, p1: Seq<RawNode>, s2: Seq<u32>, o2: Seq<RawNode>, p2: Seq<RawNode>|
        #![trigger tr_ta(ctx)(s1 + s2, o1 + o2, p1 + p2)]
        tr_ta(ctx)(s1, o1, p1) && tr_ta(ctx)(s2, o2, p2) implies tr_ta(ctx)(s1 + s2, o1 + o2, p1 + p2) by {
        lemma_ser_seq_app(o1, o2);
        lemma_ev_all_cat(ta_ev(ctx), ser_seq(o1), ser_seq(o2));
    }
}

/// One node with no start event.
proof fn lemma_leaf_ta(ctx: TreeCtx, x: RawNode)
    requires
        !(x is Element),
    ensures
        nodes_ta(ctx, seq![x]),
{
    lemma_ser_one(x);
    assert(ser_node(x).len() == 1);
    assert(ev_all(ta_ev(ctx), ser_node(x))) by {
        assert forall|i: int| 0 <= i < ser_node(x).len() implies ta_ev(ctx)(#[trigger] ser_node(x)[i]) by {
            assert(!(ser_node(x)[i] is Start));
        }
    }
}

/// Merging text keeps the start events.
proof fn lemma_mt_ta(ctx: TreeCtx, ns: Seq<RawNode>)
    requires
        nodes_ta(ctx, ns),
    ensures
        nodes_ta(ctx, merge_text(ns)),
    decreases ns.len(),
{
    if ns.len() > 0 {
        let rest = ns.subrange(1, ns.len() as int);
        assert(ns =~= seq![ns[0]] + rest);
        lemma_ser_seq_app(seq![ns[0]], rest);
        lemma_ev_all_cat(ta_ev(ctx), ser_seq(seq![ns[0]]), ser_seq(rest));
        lemma_mt_ta(ctx, rest);
        let mr = merge_text(rest);
        match ns[0] {
            RawNode::Text(t) => {
                if t.len() == 0 {
                } else if mr.len() > 0 && mr[0] is Text {
                    let tail = mr.subrange(1, mr.len() as int);
                    assert(mr =~= seq![mr[0]] + tail);
                    lemma_ser_seq_app(seq![mr[0]], tail);
                    lemma_ev_all_cat(ta_ev(ctx), ser_seq(seq![mr[0]]), ser_seq(tail));
                    let x = RawNode::Text(t + mr[0]->Text_0);
                    lemma_leaf_ta(ctx, x);
                    lemma_ser_seq_app(seq![x], tail);
                    lemma_ev_all_cat(ta_ev(ctx), ser_seq(seq![x]), ser_seq(tail));
                } else {
                    lemma_ser_seq_app(seq![ns[0]], mr);
                    lemma_ev_all_cat(ta_ev(ctx), ser_seq(seq![ns[0]]), ser_seq(mr));
                }
            },
            _ => {
                lemma_ser_seq_app(seq![ns[0]], mr);
                lemma_ev_all_cat(ta_ev(ctx), ser_seq(seq![ns[0]]), ser_seq(mr));
            },
        }
    }
}

/// An element node with the attributes of its tag, whose content's start events have them.
proof fn lemma_element_ta(ctx: TreeCtx, tag: Seq<u32>, inner: Seq<RawNode>, x: RawNode)
    requires
        element_node(ctx, tag, inner, x),
        nodes_ta(ctx, inner),
    ensures
        nodes_ta(ctx, seq![x]),
{
    let e = choose|e: RawElement|
        #![trigger tag_attributes(ctx, tag, e.name, e.attributes)]
        x == RawNode::Element(e) && tag_attributes(ctx, tag, e.name, e.attributes) && e.children == merge_text(inner);
    lemma_mt_ta(ctx, inner);
    lemma_ser_children(e, e.children.len());
    assert(e.children.subrange(0, e.children.len() as int) =~= e.children);
    lemma_ser_one(x);
    let st = seq![Event::Start(e.name, e.attributes)];
    let body = crate::interp::content::ser_children(x, e.children.len());
    assert(ser_node(x) == st + body + seq![Event::End]);
    lemma_ev_all_cat(ta_ev(ctx), st + body, seq![Event::End]);
    lemma_ev_all_cat(ta_ev(ctx), st, body);
    assert(st[0]->Start_0 == e.name && st[0]->Start_1 == e.attributes);
    assert(tag_attributes(ctx, tag, st[0]->Start_0, st[0]->Start_1));
    assert(ta_ev(ctx)(st[0]));
    assert(ev_all(ta_ev(ctx), seq![Event::End])) by {
        assert(ta_ev(ctx)(seq![Event::End][0]));
    }
}

/// Every name's nodes have the attributes of tags.
pub open spec fn inner_ta(ctx: TreeCtx, inner: spec_fn(Seq<u32>, Seq<RawNode>) -> bool) -> bool {
    forall|n: Seq<u32>, ns: Seq<RawNode>| #[trigger] inner(n, ns) ==> nodes_ta(ctx, ns)
}

/// The leaves of the tree grammar keep their traces, with the attributes of tags.
proof fn lemma_ta_leaves(ctx: TreeCtx, inner: spec_fn(Seq<u32>, Seq<RawNode>) -> bool)
    requires
        inner_ta(ctx, inner),
    ensures
        sim(t_lang(p_char_data(), text_leaf()), t_lang(p_char_data(), text_leaf()), tr_ta(ctx), any_n()),
        sim(ref_nodes(inner), ref_nodes(inner), tr_ta(ctx), any_n()),
        sim(t_lang(legal_char_ref(), char_leaf()), t_lang(legal_char_ref(), char_leaf()), tr_ta(ctx), any_n()),
        sim(t_lang(p_cd_sect(), cdata_leaf()), t_lang(p_cd_sect(), cdata_leaf()), tr_ta(ctx), any_n()),
        sim(pi_leaf(), pi_leaf(), tr_ta(ctx), any_n()),
        sim(t_lang(p_comment(), comment_leaf()), t_lang(p_comment(), comment_leaf()), tr_ta(ctx), any_n()),
        sim(t_lang(p_etag(), nothing::<RawNode>()), t_lang(p_etag(), nothing::<RawNode>()), tr_ta(ctx), any_n()),
{
    let r = tr_ta(ctx);
    let g = any_n();
    assert forall|s: Seq<u32>| p_char_data()(s) implies #[trigger] r(s, text_leaf()(s), text_leaf()(s)) by {
        lemma_leaf_ta(ctx, text_leaf()(s)[0]);
        assert(text_leaf()(s) == seq![text_leaf()(s)[0]]);
    }
    lemma_sim_lang(p_char_data(), text_leaf(), text_leaf(), r, g);
    assert forall|s: Seq<u32>| legal_char_ref()(s) implies #[trigger] r(s, char_leaf()(s), char_leaf()(s)) by {
        lemma_leaf_ta(ctx, char_leaf()(s)[0]);
        assert(char_leaf()(s) == seq![char_leaf()(s)[0]]);
    }
    lemma_sim_lang(legal_char_ref(), char_leaf(), char_leaf(), r, g);
    assert forall|s: Seq<u32>| p_cd_sect()(s) implies #[trigger] r(s, cdata_leaf()(s), cdata_leaf()(s)) by {
        lemma_leaf_ta(ctx, cdata_leaf()(s)[0]);
        assert(cdata_leaf()(s) == seq![cdata_leaf()(s)[0]]);
    }
    lemma_sim_lang(p_cd_sect(), cdata_leaf(), cdata_leaf(), r, g);
    assert forall|s: Seq<u32>| p_comment()(s) implies #[trigger] r(s, comment_leaf()(s), comment_leaf()(s)) by {
        lemma_leaf_ta(ctx, comment_leaf()(s)[0]);
        assert(comment_leaf()(s) == seq![comment_leaf()(s)[0]]);
    }
    lemma_sim_lang(p_comment(), comment_leaf(), comment_leaf(), r, g);
    assert forall|s: Seq<u32>| p_etag()(s) implies #[trigger] r(s, nothing::<RawNode>()(s), nothing::<RawNode>()(s)) by {
        assert(ser_seq(Seq::<RawNode>::empty()) =~= Seq::<Event>::empty());
    }
    lemma_sim_lang(p_etag(), nothing::<RawNode>(), nothing::<RawNode>(), r, g);
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] pi_leaf()(s, o) && g(o) implies exists|o2: Seq<RawNode>| #[trigger] pi_leaf()(s, o2) && r(s, o, o2) by {
        let (t, c) = choose|t: Seq<u32>, c: Seq<u32>| #[trigger] pi_parts(s, t, c) && o == seq![RawNode::Pi(t, c)];
        lemma_leaf_ta(ctx, RawNode::Pi(t, c));
    }
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] ref_nodes(inner)(s, o) && g(o) implies exists|o2: Seq<RawNode>| #[trigger] ref_nodes(inner)(s, o2) && r(s, o, o2) by {
        assert(inner(crate::expansion::ref_name(s), o));
    }
}

/// Content keeps its trace, with the attributes of tags, given elements that do.
proof fn lemma_ta_content(ctx: TreeCtx, inner: spec_fn(Seq<u32>, Seq<RawNode>) -> bool, el: Traced<RawNode>)
    requires
        inner_ta(ctx, inner),
        sim(el, el, tr_ta(ctx), any_n()),
    ensures
        sim(tree_content_with(ref_nodes(inner), el), tree_content_with(ref_nodes(inner), el), tr_ta(ctx), any_n()),
{
    let r = tr_ta(ctx);
    let g = any_n();
    lemma_tr_ta_ok(ctx);
    lemma_ta_leaves(ctx, inner);
    let cd = t_lang(p_char_data(), text_leaf());
    let rf = t_alt(ref_nodes(inner), t_lang(legal_char_ref(), char_leaf()));
    let cs = t_lang(p_cd_sect(), cdata_leaf());
    let pi = pi_leaf();
    let cm = t_lang(p_comment(), comment_leaf());
    lemma_sim_alt(ref_nodes(inner), t_lang(legal_char_ref(), char_leaf()), ref_nodes(inner), t_lang(legal_char_ref(), char_leaf()), r, g);
    lemma_sim_alt(pi, cm, pi, cm, r, g);
    lemma_sim_alt(cs, t_alt(pi, cm), cs, t_alt(pi, cm), r, g);
    lemma_sim_alt(rf, t_alt(cs, t_alt(pi, cm)), rf, t_alt(cs, t_alt(pi, cm)), r, g);
    let it = t_alt(el, t_alt(rf, t_alt(cs, t_alt(pi, cm))));
    lemma_sim_alt(el, t_alt(rf, t_alt(cs, t_alt(pi, cm))), el, t_alt(rf, t_alt(cs, t_alt(pi, cm))), r, g);
    lemma_sim_opt(cd, cd, r, g);
    lemma_sim_cat(it, t_opt(cd), it, t_opt(cd), r, g);
    lemma_sim_star(t_cat(it, t_opt(cd)), t_cat(it, t_opt(cd)), r, g);
    lemma_sim_cat(t_opt(cd), t_star(t_cat(it, t_opt(cd))), t_opt(cd), t_star(t_cat(it, t_opt(cd))), r, g);
}

/// An element keeps its trace, with the attributes of tags, at every depth; so does content.
proof fn lemma_ta_at(ctx: TreeCtx, inner: spec_fn(Seq<u32>, Seq<RawNode>) -> bool, d: nat)
    requires
        inner_ta(ctx, inner),
    ensures
        sim(tree_element_at(ctx, ref_nodes(inner), d), tree_element_at(ctx, ref_nodes(inner), d), tr_ta(ctx), any_n()),
        sim(
            tree_content_with(ref_nodes(inner), tree_element_at(ctx, ref_nodes(inner), d)),
            tree_content_with(ref_nodes(inner), tree_element_at(ctx, ref_nodes(inner), d)),
            tr_ta(ctx),
            any_n(),
        ),
    decreases d,
{
    let ec = ref_nodes(inner);
    let r = tr_ta(ctx);
    let g = any_n();
    if d == 0 {
        assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] tree_element_at(ctx, ec, 0)(s, o) && g(o) implies exists|o2: Seq<RawNode>|
            #[trigger] tree_element_at(ctx, ec, 0)(s, o2) && r(s, o, o2) by {}
    } else {
        let dm = (d - 1) as nat;
        lemma_ta_at(ctx, inner, dm);
        let el = tree_element_at(ctx, ec, dm);
        assert(tree_element_at(ctx, ec, d) == tree_element_with(ctx, ec, el));
        let w1 = |s: Seq<u32>, inn: Seq<RawNode>, x: RawNode| element_node(ctx, s, inn, x);
        let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
        let a2 = t_cat(t_lang(p_stag(), nothing::<RawNode>()), t_cat(tree_content_with(ec, el), t_lang(p_etag(), nothing::<RawNode>())));
        let w2 = |s: Seq<u32>, inn: Seq<RawNode>, x: RawNode|
            exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inn, x);
        lemma_tr_ta_ok(ctx);
        lemma_ta_leaves(ctx, inner);
        lemma_sim_lang(p_empty_elem_tag(), nothing::<RawNode>(), nothing::<RawNode>(), r, g);
        lemma_sim_lang(p_stag(), nothing::<RawNode>(), nothing::<RawNode>(), r, g);
        let ct = tree_content_with(ec, el);
        let et = t_lang(p_etag(), nothing::<RawNode>());
        lemma_sim_cat(ct, et, ct, et, r, g);
        lemma_sim_cat(t_lang(p_stag(), nothing::<RawNode>()), t_cat(ct, et), t_lang(p_stag(), nothing::<RawNode>()), t_cat(ct, et), r, g);
        assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] t_wrap(a1, w1)(s, o) && g(o) implies exists|o2: Seq<RawNode>|
            #[trigger] t_wrap(a1, w1)(s, o2) && r(s, o, o2) by {
            let (inn, x) = choose|inn: Seq<RawNode>, x: RawNode| #[trigger] a1(s, inn) && #[trigger] w1(s, inn, x) && o == seq![x];
            assert(inn =~= Seq::<RawNode>::empty());
            assert(nodes_ta(ctx, inn)) by {
                assert(ser_seq(inn) =~= Seq::<Event>::empty());
            }
            lemma_element_ta(ctx, s, inn, x);
        }
        assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] t_wrap(a2, w2)(s, o) && g(o) implies exists|o2: Seq<RawNode>|
            #[trigger] t_wrap(a2, w2)(s, o2) && r(s, o, o2) by {
            let (inn, x) = choose|inn: Seq<RawNode>, x: RawNode| #[trigger] a2(s, inn) && #[trigger] w2(s, inn, x) && o == seq![x];
            let inn2 = choose|inn2: Seq<RawNode>| #[trigger] a2(s, inn2) && r(s, inn, inn2);
            let i = choose|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inn, x);
            lemma_element_ta(ctx, s.subrange(0, i), inn, x);
        }
        lemma_sim_alt(t_wrap(a1, w1), t_wrap(a2, w2), t_wrap(a1, w1), t_wrap(a2, w2), r, g);
    }
    lemma_ta_content(ctx, inner, tree_element_at(ctx, ec, d));
}

/// **The nodes read through references at any fuel have the attributes of tags.**
pub proof fn lemma_nodes_ta(ctx: TreeCtx, f: nat)
    ensures
        inner_ta(ctx, nodes_at(ctx, f)),
    decreases f,
{
    if f > 0 {
        let g = (f - 1) as nat;
        lemma_nodes_ta(ctx, g);
        assert(nodes_at(ctx, f) == nodes_with(ctx, nodes_at(ctx, g)));
        assert forall|n: Seq<u32>, ns: Seq<RawNode>| #[trigger] nodes_at(ctx, f)(n, ns) implies nodes_ta(ctx, ns) by {
            if exists|r: Seq<u32>| rt_of(ctx.x, n, r) {
                let r = choose|r: Seq<u32>| rt_of(ctx.x, n, r) && tree_content_t(ctx, ref_nodes(nodes_at(ctx, g)))(r, ns);
                let d = choose|d: nat| #[trigger] tree_content_with(ref_nodes(nodes_at(ctx, g)), tree_element_at(ctx, ref_nodes(nodes_at(ctx, g)), d))(r, ns);
                lemma_ta_at(ctx, nodes_at(ctx, g), d);
                let ns2 = choose|ns2: Seq<RawNode>|
                    #[trigger] tree_content_with(ref_nodes(nodes_at(ctx, g)), tree_element_at(ctx, ref_nodes(nodes_at(ctx, g)), d))(r, ns2) && tr_ta(ctx)(r, ns, ns2);
            } else {
                lemma_leaf_ta(ctx, ns[0]);
                assert(ns == seq![ns[0]]);
            }
        }
    }
}

/// **Every start event of a tree has the attributes of some start tag.**
pub proof fn lemma_tree_ta(ctx: TreeCtx, f: nat, w: Seq<u32>, o: Seq<RawNode>)
    requires
        tree_element_t(ctx, ref_nodes(nodes_at(ctx, f)))(w, o),
    ensures
        nodes_ta(ctx, o),
{
    let d = choose|d: nat| #[trigger] tree_element_at(ctx, ref_nodes(nodes_at(ctx, f)), d)(w, o);
    lemma_nodes_ta(ctx, f);
    lemma_ta_at(ctx, nodes_at(ctx, f), d);
    let o2 = choose|o2: Seq<RawNode>| #[trigger] tree_element_at(ctx, ref_nodes(nodes_at(ctx, f)), d)(w, o2) && tr_ta(ctx)(w, o, o2);
}

// --- Names from the start tags ------------------------------------------------------------------------

/// The names `names` of a start tag (its element type, then the attributes it specifies) give
/// `QName`s, and so do the attributes that have defaults for its element type and that it does not
/// specify.
pub open spec fn tag_qnames(sa: bool, x0: Seq<u32>, names: Seq<Seq<u32>>) -> bool {
    &&& names.len() >= 1
    &&& forall|i: int| 0 <= i < names.len() ==> ns_p_qname()(#[trigger] names[i])
    &&& forall|a: Seq<u32>|
        #[trigger] has_default(sa, x0, names[0], a) && !names.subrange(1, names.len() as int).contains(a) ==> ns_p_qname()(a)
}

/// The names of the specified attributes are those of the attributes marked specified.
proof fn lemma_spec_names_mem(ats: Seq<RawAttribute>, x: Seq<u32>)
    ensures
        spec_names(ats).contains(x) <==> exists|i: int| 0 <= i < ats.len() && (#[trigger] ats[i]).specified && ats[i].name == x,
    decreases ats.len(),
{
    if ats.len() > 0 {
        let rest = ats.subrange(1, ats.len() as int);
        lemma_spec_names_mem(rest, x);
        let h: Seq<Seq<u32>> = if ats[0].specified {
            seq![ats[0].name]
        } else {
            Seq::empty()
        };
        assert(spec_names(ats) == h + spec_names(rest));
        if spec_names(ats).contains(x) {
            let k = choose|k: int| 0 <= k < spec_names(ats).len() && spec_names(ats)[k] == x;
            if k < h.len() {
                assert(ats[0].specified && ats[0].name == x);
            } else {
                assert(spec_names(rest)[k - h.len()] == x);
                let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).specified && rest[i].name == x;
                assert(ats[i + 1] == rest[i]);
            }
        }
        if exists|i: int| 0 <= i < ats.len() && (#[trigger] ats[i]).specified && ats[i].name == x {
            let i = choose|i: int| 0 <= i < ats.len() && (#[trigger] ats[i]).specified && ats[i].name == x;
            if i == 0 {
                assert((h + spec_names(rest))[0] == x);
            } else {
                assert(rest[i - 1] == ats[i]);
                assert(spec_names(rest).contains(x));
                let k = choose|k: int| 0 <= k < spec_names(rest).len() && spec_names(rest)[k] == x;
                assert((h + spec_names(rest))[h.len() + k] == x);
            }
        }
    } else {
        assert(spec_names(ats) =~= Seq::<Seq<u32>>::empty());
    }
}

/// The shape of an element's attributes: the first `m` are specified, the rest are defaults of its
/// type, each one the tag does not specify, and every such default is among them.
pub open spec fn ats_shape(sa: bool, x0: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, m: int) -> bool {
    &&& 0 <= m <= ats.len()
    &&& forall|i: int| 0 <= i < m ==> (#[trigger] ats[i]).specified
    &&& forall|i: int| m <= i < ats.len() ==> !(#[trigger] ats[i]).specified && has_default(sa, x0, n, ats[i].name)
    &&& forall|a: Seq<u32>| #[trigger] has_default(sa, x0, n, a) && !spec_names(ats).contains(a) ==> exists|i: int| m <= i < ats.len() && ats[i].name == a
}

/// A defaulted attribute has a default.
proof fn lemma_defaulted_has(ctx: TreeCtx, n: Seq<u32>, a: Seq<u32>, k: int, at: RawAttribute)
    requires
        defaulted_att(ctx, n, a, k, at),
    ensures
        !at.specified,
        at.name == a,
        has_default(ctx.sa, ctx.x0, n, a),
{
    let (v, t) = choose|v: Seq<u32>, t: Seq<u32>|
        #![trigger crate::defaults::att_default_of(ctx.sa, ctx.x0, n, a, k, v), crate::normalize::att_type_of(ctx.sa, ctx.x0, n, a, t)]
        crate::defaults::att_default_of(ctx.sa, ctx.x0, n, a, k, v) && crate::normalize::att_type_of(ctx.sa, ctx.x0, n, a, t) && crate::normalize::att_norm(
            crate::params::dtd_roots(ctx.sa, ctx.x0)[k].0,
            t,
            v,
            at.value,
        );
}

/// The attributes of a tag have that shape.
#[verifier::spinoff_prover]
proof fn lemma_ats_shape(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>) -> (m: int)
    requires
        tag_attributes(ctx, tag, n, ats),
    ensures
        ats_shape(ctx.sa, ctx.x0, n, ats, m),
{
    hide(specified_att);
    hide(defaulted_att);
    hide(default_at);
    hide(tag_parts_t);
    let (ps, ks, pos) = crate::interp::attrs::lemma_ta_witness(ctx, tag, n, ats);
    let m = ((ps.len() - 1) / 2) as int;
    let specified = Seq::new(m as nat, |i: int| ps[1 + 2 * i]);
    assert forall|i: int| 0 <= i < m implies (#[trigger] ats[i]).specified && ats[i].name == specified[i] by {
        reveal(specified_att);
        assert(specified_att(ctx, n, ps[1 + 2 * i], ps[2 + 2 * i], ats[i]));
    }
    assert forall|i: int| m <= i < ats.len() implies !(#[trigger] ats[i]).specified && has_default(ctx.sa, ctx.x0, n, ats[i].name) by {
        assert(defaulted_att(ctx, n, ats[m + (i - m)].name, ks[i - m], ats[m + (i - m)]));
        lemma_defaulted_has(ctx, n, ats[i].name, ks[i - m], ats[i]);
    }
    assert forall|a: Seq<u32>| #[trigger] has_default(ctx.sa, ctx.x0, n, a) && !spec_names(ats).contains(a) implies exists|i: int|
        m <= i < ats.len() && ats[i].name == a by {
        if specified.contains(a) {
            let i = choose|i: int| 0 <= i < specified.len() && specified[i] == a;
            lemma_spec_names_mem(ats, a);
            assert(ats[i].specified && ats[i].name == a);
        }
        let i = choose|i: int| 0 <= i < ks.len() && #[trigger] ats[m + i].name == a;
        assert(ats[m + i].name == a);
    }
    m
}

/// **The names of an element with the attributes of a tag are `QName`s exactly when the tag's
/// names, and the defaults it does not specify, are.**
pub proof fn lemma_event_qnames(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, env: Seq<crate::namespaces::Binding>)
    requires
        tag_attributes(ctx, tag, n, ats),
    ensures
        crate::namespaces::qnames_at(env, n, ats) == tag_qnames(ctx.sa, ctx.x0, seq![n] + spec_names(ats)),
{
    let m = lemma_ats_shape(ctx, tag, n, ats);
    lemma_shape_qnames(ctx.sa, ctx.x0, n, ats, m, env);
}

/// `lemma_event_qnames` from the shape alone, one way.
#[verifier::spinoff_prover]
proof fn lemma_shape_fwd(sa: bool, x0: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, m: int, env: Seq<crate::namespaces::Binding>)
    requires
        ats_shape(sa, x0, n, ats, m),
        crate::namespaces::qnames_at(env, n, ats),
    ensures
        tag_qnames(sa, x0, seq![n] + spec_names(ats)),
{
    hide(ns_p_qname);
    hide(has_default);
    let names = seq![n] + spec_names(ats);
    assert(names.subrange(1, names.len() as int) =~= spec_names(ats));
    assert forall|i: int| 0 <= i < names.len() implies ns_p_qname()(#[trigger] names[i]) by {
        if i > 0 {
            assert(spec_names(ats)[i - 1] == names[i]);
            lemma_spec_names_mem(ats, names[i]);
            let j = choose|j: int| 0 <= j < ats.len() && (#[trigger] ats[j]).specified && ats[j].name == names[i];
        }
    }
    assert forall|a: Seq<u32>|
        #[trigger] has_default(sa, x0, names[0], a) && !names.subrange(1, names.len() as int).contains(a) implies ns_p_qname()(a) by {
        let i = choose|i: int| m <= i < ats.len() && ats[i].name == a;
    }
}

/// `lemma_event_qnames` from the shape alone, the other way.
#[verifier::spinoff_prover]
proof fn lemma_shape_bwd(sa: bool, x0: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, m: int, env: Seq<crate::namespaces::Binding>)
    requires
        ats_shape(sa, x0, n, ats, m),
        tag_qnames(sa, x0, seq![n] + spec_names(ats)),
    ensures
        crate::namespaces::qnames_at(env, n, ats),
{
    hide(ns_p_qname);
    hide(has_default);
    let names = seq![n] + spec_names(ats);
    assert(names.subrange(1, names.len() as int) =~= spec_names(ats));
    assert(ns_p_qname()(names[0]));
    assert forall|i: int| 0 <= i < ats.len() implies ns_p_qname()(#[trigger] ats[i].name) by {
        lemma_spec_names_mem(ats, ats[i].name);
        if spec_names(ats).contains(ats[i].name) {
            let k = choose|k: int| 0 <= k < spec_names(ats).len() && spec_names(ats)[k] == ats[i].name;
            assert(names[k + 1] == ats[i].name);
        } else {
            assert(i >= m);
            assert(has_default(sa, x0, names[0], ats[i].name));
        }
    }
}

/// `lemma_event_qnames` from the shape alone.
proof fn lemma_shape_qnames(sa: bool, x0: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, m: int, env: Seq<crate::namespaces::Binding>)
    requires
        ats_shape(sa, x0, n, ats, m),
    ensures
        crate::namespaces::qnames_at(env, n, ats) == tag_qnames(sa, x0, seq![n] + spec_names(ats)),
{
    if crate::namespaces::qnames_at(env, n, ats) {
        lemma_shape_fwd(sa, x0, n, ats, m, env);
    }
    if tag_qnames(sa, x0, seq![n] + spec_names(ats)) {
        lemma_shape_bwd(sa, x0, n, ats, m, env);
    }
}

/// Over events whose start events have the attributes of tags, `qn_ev` holds of all of them exactly
/// when `tag_qnames` holds of the names of each start event.
#[verifier::spinoff_prover]
proof fn lemma_events_qnames(ctx: TreeCtx, evs: Seq<Event>)
    requires
        ev_all(ta_ev(ctx), evs),
    ensures
        ev_all(crate::interp::namespaces::qn_ev(), evs) == (forall|k: int|
            0 <= k < ev_names(evs).len() ==> tag_qnames(ctx.sa, ctx.x0, #[trigger] ev_names(evs)[k])),
    decreases evs.len(),
{
    let qn = crate::interp::namespaces::qn_ev();
    if evs.len() == 0 {
        assert(ev_names(evs) =~= Seq::<Seq<Seq<u32>>>::empty());
    } else {
        let rest = evs.subrange(1, evs.len() as int);
        assert(evs =~= seq![evs[0]] + rest);
        lemma_ev_all_cat(ta_ev(ctx), seq![evs[0]], rest);
        lemma_ev_all_cat(qn, seq![evs[0]], rest);
        lemma_events_qnames(ctx, rest);
        assert(ev_all(qn, seq![evs[0]]) == qn(evs[0])) by {
            assert(seq![evs[0]][0] == evs[0]);
        }
        let h: Seq<Seq<Seq<u32>>> = match evs[0] {
            Event::Start(n, ats) => seq![seq![n] + spec_names(ats)],
            _ => Seq::empty(),
        };
        assert(ev_names(evs) == h + ev_names(rest));
        if evs[0] is Start {
            assert(ta_ev(ctx)(seq![evs[0]][0]));
            let tag = choose|tag: Seq<u32>| #[trigger] tag_attributes(ctx, tag, evs[0]->Start_0, evs[0]->Start_1);
            lemma_event_qnames(ctx, tag, evs[0]->Start_0, evs[0]->Start_1, Seq::empty());
        }
        let all = forall|k: int| 0 <= k < ev_names(evs).len() ==> tag_qnames(ctx.sa, ctx.x0, #[trigger] ev_names(evs)[k]);
        let all_r = forall|k: int| 0 <= k < ev_names(rest).len() ==> tag_qnames(ctx.sa, ctx.x0, #[trigger] ev_names(rest)[k]);
        if all {
            assert forall|k: int| 0 <= k < ev_names(rest).len() implies tag_qnames(ctx.sa, ctx.x0, #[trigger] ev_names(rest)[k]) by {
                assert(ev_names(evs)[h.len() + k] == ev_names(rest)[k]);
            }
            if evs[0] is Start {
                assert(ev_names(evs)[0] == h[0]);
            }
        }
        if qn(evs[0]) && all_r {
            assert forall|k: int| 0 <= k < ev_names(evs).len() implies tag_qnames(ctx.sa, ctx.x0, #[trigger] ev_names(evs)[k]) by {
                if k < h.len() {
                    assert(ev_names(evs)[k] == h[k]);
                } else {
                    assert(ev_names(evs)[k] == ev_names(rest)[k - h.len()]);
                }
            }
        }
    }
}

/// The split and fuel of the document's tree, whose middle is an element.
pub(crate) proof fn lemma_tree_split(s: Seq<u32>, e: RawElement) -> (r: (Seq<u32>, int, int, nat))
    requires
        doc_tree(s, e),
    ensures
        crate::expansion::doc_split_raw(le_norm(s), r.0, r.1, r.2),
        crate::element::p_element()(le_norm(s).subrange(r.1, r.2)),
        tree_element_t(tree_ctx(le_norm(s), r.0), ref_nodes(nodes_at(tree_ctx(le_norm(s), r.0), r.3)))(
            le_norm(s).subrange(r.1, r.2),
            seq![RawNode::Element(e)],
        ),
{
    let t = le_norm(s);
    let (x1, i1, j1, f1) = choose|x1: Seq<u32>, i1: int, j1: int, f1: nat|
        #![trigger crate::expansion::doc_split_raw(t, x1, i1, j1), nodes_at(tree_ctx(t, x1), f1)]
        crate::expansion::doc_split_raw(t, x1, i1, j1) && tree_element_t(tree_ctx(t, x1), ref_nodes(nodes_at(tree_ctx(t, x1), f1)))(
            t.subrange(i1, j1),
            seq![RawNode::Element(e)],
        );
    let ctx = tree_ctx(t, x1);
    let ec = ref_nodes(nodes_at(ctx, f1));
    let d = choose|d: nat| #[trigger] tree_element_at(ctx, ec, d)(t.subrange(i1, j1), seq![RawNode::Element(e)]);
    assert(crate::interp::content::tl(ec, crate::references::p_entity_ref()));
    crate::interp::treetags::lemma_tl_tree_at(ctx, ec, d);
    (x1, i1, j1, f1)
}

/// The start events of the document's tree have the attributes of tags.
#[verifier::spinoff_prover]
proof fn lemma_doc_tree_ta(s: Seq<u32>, e: RawElement, x0: Seq<u32>, i: int, j: int)
    requires
        doc_tree(s, e),
        crate::expansion::doc_split_raw(le_norm(s), x0, i, j),
        crate::element::p_element()(le_norm(s).subrange(i, j)),
    ensures
        ev_all(ta_ev(tree_ctx(le_norm(s), x0)), ser_node(RawNode::Element(e))),
{
    hide(tree_element_t);
    hide(doc_tree);
    let t = le_norm(s);
    let (x1, i1, j1, f1) = lemma_tree_split(s, e);
    crate::interp::split::lemma_doc_split_unique(t, x0, i, j, x1, i1, j1);
    lemma_tree_ta(tree_ctx(t, x0), f1, t.subrange(i, j), seq![RawNode::Element(e)]);
    lemma_ser_one(RawNode::Element(e));
}

/// `tag_qnames` of every name list, from the events or from the start tags.
proof fn lemma_tn_all(sa: bool, x0: Seq<u32>, ts: Seq<Seq<u32>>, evs: Seq<Event>)
    requires
        ev_names(evs) == crate::interp::treetags::tn(ts),
    ensures
        (forall|k: int| 0 <= k < ev_names(evs).len() ==> tag_qnames(sa, x0, #[trigger] ev_names(evs)[k])) == (forall|q: int|
            0 <= q < ts.len() ==> tag_qnames(sa, x0, crate::interp::treetags::tag_nm(#[trigger] ts[q]))),
{
    hide(tag_qnames);
    let nm = crate::interp::treetags::tn(ts);
    if forall|k: int| 0 <= k < ev_names(evs).len() ==> tag_qnames(sa, x0, #[trigger] ev_names(evs)[k]) {
        assert forall|q: int| 0 <= q < ts.len() implies tag_qnames(sa, x0, crate::interp::treetags::tag_nm(#[trigger] ts[q])) by {
            assert(nm[q] == crate::interp::treetags::tag_nm(ts[q]));
        }
    }
    if forall|q: int| 0 <= q < ts.len() ==> tag_qnames(sa, x0, crate::interp::treetags::tag_nm(#[trigger] ts[q])) {
        assert forall|k: int| 0 <= k < nm.len() implies tag_qnames(sa, x0, #[trigger] nm[k]) by {
            assert(nm[k] == crate::interp::treetags::tag_nm(ts[k]));
        }
    }
}

/// **The tree's names are `QName`s exactly when the start tags' are** (with the defaults each tag
/// does not specify), for the document's tree `e` and any reading `ts` of its start tags.
#[verifier::spinoff_prover]
pub proof fn lemma_tree_qnames_tags(s: Seq<u32>, e: RawElement, x0: Seq<u32>, i: int, j: int, f: nat, ts: Seq<Seq<u32>>)
    requires
        doc_tree(s, e),
        crate::expansion::doc_split_raw(le_norm(s), x0, i, j),
        crate::element::p_element()(le_norm(s).subrange(i, j)),
        tag_element_t(ref_tags(tags_at(dtd_text(le_norm(s), x0), f)))(le_norm(s).subrange(i, j), ts),
    ensures
        crate::namespaces::tree_qnames(e) == (forall|q: int|
            0 <= q < ts.len() ==> tag_qnames(doc_standalone(le_norm(s)), x0, crate::interp::treetags::tag_nm(#[trigger] ts[q]))),
{
    hide(tag_element_t);
    hide(tag_qnames);
    hide(doc_tree);
    let t = le_norm(s);
    let ctx = tree_ctx(t, x0);
    let evs = ser_node(RawNode::Element(e));
    lemma_doc_tree_ta(s, e, x0, i, j);
    crate::interp::treetags::lemma_tree_tags(s, e);
    assert(crate::interp::treetags::nrel()(seq![RawNode::Element(e)], ts));
    lemma_ser_one(RawNode::Element(e));
    assert(ev_names(evs) == crate::interp::treetags::tn(ts));
    crate::interp::namespaces::lemma_qn_elem(crate::namespaces::root_env(), e);
    lemma_events_qnames(ctx, evs);
    lemma_tn_all(ctx.sa, x0, ts, evs);
}

// --- Executable: the names-only check --------------------------------------------------------------

/// Executable: `a` is one of `names[1..]`, the names a tag specifies.
fn names_has(names: &[Vec<u32>], a: &[u32]) -> (r: bool)
    requires
        names@.len() >= 1,
    ensures
        r == vv(names@).subrange(1, names@.len() as int).contains(a@),
{
    let ghost sp = vv(names@).subrange(1, names@.len() as int);
    let mut k: usize = 1;
    while k < names.len()
        invariant
            1 <= k <= names@.len(),
            sp == vv(names@).subrange(1, names@.len() as int),
            forall|q: int| 0 <= q < k - 1 ==> sp[q] != a@,
        decreases names@.len() - k,
    {
        if seq_eq(names[k].as_slice(), a) {
            proof {
                assert(sp[k - 1] == a@);
            }
            return true;
        }
        proof {
            assert(sp[k - 1] == names@[k as int]@);
        }
        k += 1;
    }
    false
}

/// Executable: `tag_qnames` of the names of one tag: its names, and the names of the defaults of
/// its type that it does not specify, are [7] `QName`s.
#[verifier::spinoff_prover]
pub fn tag_qnames_x(sa: bool, x0: &[u32], roots: &[crate::interp::params::RootX], names: &[Vec<u32>]) -> (r: bool)
    requires
        crate::interp::attrs::roots_match(sa, x0@, roots@),
    ensures
        r == tag_qnames(sa, x0@, vv(names@)),
{
    hide(has_default);
    hide(crate::defaults::att_default_of);
    hide(default_at);
    let ghost nm = vv(names@);
    if names.is_empty() {
        return false;
    }
    let mut k: usize = 0;
    while k < names.len()
        invariant
            k <= names@.len(),
            nm == vv(names@),
            crate::interp::attrs::roots_match(sa, x0@, roots@),
            forall|q: int| 0 <= q < k ==> ns_p_qname()(#[trigger] nm[q]),
        decreases names@.len() - k,
    {
        if !is_qname_by_parts(names[k].as_slice()) {
            proof {
                assert(nm[k as int] == names@[k as int]@);
            }
            return false;
        }
        proof {
            assert(nm[k as int] == names@[k as int]@);
        }
        k += 1;
    }
    let ghost ctx = TreeCtx { sa, x0: x0@, x: Seq::empty() };
    let n = names[0].as_slice();
    proof {
        assert(n@ == nm[0]);
    }
    proof {
        assert(crate::interp::attrs::roots_match(sa, x0@, roots@));
    }
    let defs = defaults_for_roots(sa, x0, n, roots, Ghost(ctx));
    proof {
        assert(forall|q: int|
            0 <= q < defs@.len() ==> #[trigger] default_at(ctx, n@, defs@[q].0@, defs@[q].1 as int, defs@[q].2 as int)
                && crate::defaults::att_default_of(sa, x0@, n@, defs@[q].0@, defs@[q].1 as int, defs@[q].3@));
    }
    let ghost sp = nm.subrange(1, nm.len() as int);
    let mut d: usize = 0;
    while d < defs.len()
        invariant
            d <= defs@.len(),
            n@ == nm[0],
            nm == vv(names@),
            names@.len() >= 1,
            sp == nm.subrange(1, nm.len() as int),
            ctx == (TreeCtx { sa, x0: x0@, x: Seq::empty() }),
            forall|q: int| 0 <= q < d ==> sp.contains(#[trigger] defs@[q].0@) || ns_p_qname()(defs@[q].0@),
            forall|q: int|
                0 <= q < defs@.len() ==> #[trigger] default_at(ctx, n@, defs@[q].0@, defs@[q].1 as int, defs@[q].2 as int)
                    && crate::defaults::att_default_of(sa, x0@, n@, defs@[q].0@, defs@[q].1 as int, defs@[q].3@),
        decreases defs@.len() - d,
    {
        let a = defs[d].0.as_slice();
        if !names_has(names, a) && !is_qname_by_parts(a) {
            proof {
                assert(default_at(ctx, n@, defs@[d as int].0@, defs@[d as int].1 as int, defs@[d as int].2 as int));
                assert(crate::defaults::att_default_of(sa, x0@, n@, a@, defs@[d as int].1 as int, defs@[d as int].3@));
                reveal(has_default);
                assert(has_default(sa, x0@, nm[0], a@));
            }
            return false;
        }
        d += 1;
    }
    proof {
        assert forall|a: Seq<u32>| #[trigger] has_default(sa, x0@, nm[0], a) && !sp.contains(a) implies ns_p_qname()(a) by {
            reveal(has_default);
            let (kk, v) = choose|kk: int, v: Seq<u32>| #[trigger] crate::defaults::att_default_of(sa, x0@, nm[0], a, kk, v);
            let p = crate::interp::attrs::lemma_has_default_at(ctx, n@, a, kk, v);
            let q = choose|q: int| 0 <= q < defs@.len() && defs@[q].0@ == a && defs@[q].1 == kk && defs@[q].2 == p;
        }
    }
    true
}

/// Executable: the names of one tag are at least one, and each is a [7] `QName` (the first two
/// parts of `tag_qnames`, which need no defaults).
fn names_qnames_x(names: &[Vec<u32>]) -> (r: bool)
    ensures
        r == (names@.len() >= 1 && forall|i: int| 0 <= i < names@.len() ==> ns_p_qname()(#[trigger] vv(names@)[i])),
{
    let ghost nm = vv(names@);
    if names.is_empty() {
        return false;
    }
    let mut k: usize = 0;
    while k < names.len()
        invariant
            k <= names@.len(),
            nm == vv(names@),
            forall|q: int| 0 <= q < k ==> ns_p_qname()(#[trigger] nm[q]),
        decreases names@.len() - k,
    {
        proof {
            assert(nm[k as int] == names@[k as int]@);
        }
        if !is_qname_by_parts(names[k].as_slice()) {
            return false;
        }
        k += 1;
    }
    true
}

/// Executable: every tag, with names `nss[q]`, satisfies `tag_qnames`.
pub fn tags_qnames_x(sa: bool, x0: &[u32], nss: &[Vec<Vec<u32>>]) -> (r: bool)
    ensures
        r == (forall|q: int| 0 <= q < nss@.len() ==> tag_qnames(sa, x0@, #[trigger] vvv(nss@)[q])),
{
    hide(tag_qnames);
    let ghost w = vvv(nss@);
    let mut have = false;
    let mut roots: Vec<crate::interp::params::RootX> = Vec::new();
    let mut k: usize = 0;
    while k < nss.len()
        invariant
            k <= nss@.len(),
            w == vvv(nss@),
            have ==> crate::interp::attrs::roots_match(sa, x0@, roots@),
            forall|q: int| 0 <= q < k ==> tag_qnames(sa, x0@, #[trigger] w[q]),
        decreases nss@.len() - k,
    {
        // A tag whose own names fail needs no defaults, and so no read of the DTD.
        if !names_qnames_x(nss[k].as_slice()) {
            proof {
                assert(w[k as int] == vv(nss@[k as int]@));
                reveal(tag_qnames);
            }
            return false;
        }
        if !have {
            roots = dtd_roots_of(sa, x0);
            have = true;
        }
        if !tag_qnames_x(sa, x0, roots.as_slice(), nss[k].as_slice()) {
            proof {
                assert(w[k as int] == vv(nss@[k as int]@));
            }
            return false;
        }
        proof {
            assert(w[k as int] == vv(nss@[k as int]@));
        }
        k += 1;
    }
    true
}

/// Executable: rule `NS-P-7-QNAME` over the tree (`namespaces::tree_qnames`), from the names `nss`
/// of the reading `ts` of the document's start tags, without building the tree. `x0` is the
/// internal subset of the document's one split.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
pub fn tree_qnames_x(
    Ghost(s): Ghost<Seq<u32>>,
    x0: &[u32],
    Ghost(i): Ghost<int>,
    Ghost(j): Ghost<int>,
    sa: bool,
    Ghost(ts): Ghost<Seq<Seq<u32>>>,
    Ghost(f): Ghost<nat>,
    nss: &[Vec<Vec<u32>>],
) -> (r: bool)
    requires
        crate::expansion::doc_split_raw(le_norm(s), x0@, i, j),
        crate::element::p_element()(le_norm(s).subrange(i, j)),
        tag_element_t(ref_tags(tags_at(dtd_text(le_norm(s), x0@), f)))(le_norm(s).subrange(i, j), ts),
        sa == doc_standalone(le_norm(s)),
        vvv(nss@) == crate::interp::treetags::tn(ts),
    ensures
        forall|e: RawElement| #[trigger] doc_tree(s, e) ==> crate::namespaces::tree_qnames(e) == r,
{
    hide(tag_element_t);
    hide(doc_tree);
    hide(tag_qnames);
    hide(crate::namespaces::tree_qnames);
    let r = tags_qnames_x(sa, x0, nss);
    proof {
        assert forall|e: RawElement| #[trigger] doc_tree(s, e) implies crate::namespaces::tree_qnames(e) == r by {
            lemma_tree_qnames_tags(s, e, x0@, i, j, f, ts);
            let w = vvv(nss@);
            assert(w.len() == ts.len());
            let sa2 = doc_standalone(le_norm(s));
            if r {
                assert forall|q: int| 0 <= q < ts.len() implies tag_qnames(sa2, x0@, crate::interp::treetags::tag_nm(#[trigger] ts[q])) by {
                    assert(crate::interp::treetags::tn(ts)[q] == crate::interp::treetags::tag_nm(ts[q]));
                    assert(tag_qnames(sa, x0@, w[q]));
                }
            } else {
                let q = choose|q: int| 0 <= q < nss@.len() && !tag_qnames(sa, x0@, #[trigger] w[q]);
                assert(crate::interp::treetags::tn(ts)[q] == crate::interp::treetags::tag_nm(ts[q]));
                assert(!tag_qnames(sa2, x0@, crate::interp::treetags::tag_nm(ts[q])));
            }
        }
    }
    r
}

} // verus!
