//! The PIs of the tree, from the content (decision 0012, point 7; the names-only pass of the
//! memory fix for `document_result`).
//!
//! Rule `NS-P-4-NCNAME` asks that the target of every PI in the tree be a [4] `NCName`
//! (`namespaces::tree_pi_targets`). The tree's PIs are those of the content of its document
//! element, with those of each replacement text a reference in content reads in its place. This
//! file reads them without the tree: [39] `element` and [43] `content` as a traced grammar whose
//! trace is the [16] `PI`s, in document order (`pi_element_t`, a proof device: it says nothing the
//! spec does not), as `defaults::tag_element_t` reads the start tags. Then, as `treetags.rs` does
//! for start tags:
//!
//! - **Uniqueness** (`treetags::tu2`): any trace as nodes and any trace as PIs, whatever their
//!   depths and fuels, agree on whether every PI target is an `NCName` (`prel`,
//!   `lemma_pi_element_rel`).
//! - **Existence** (`simtrace::sim`): a trace as nodes gives a trace as PIs at the same depth and
//!   fuel (`lemma_psim_refs`).
//!
//! Together, `lemma_tree_pis`.

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::{not_lt_amp, p_char_data};
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::defaults::whole;
#[cfg(verus_only)]
use crate::element::{
    content_with, element_at, element_with, p_element, p_empty_elem_tag, p_etag, p_stag,
};
#[cfg(verus_only)]
use crate::expansion::{nothing, ref_name, reference_t, rt_of};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::content::*;
#[cfg(verus_only)]
use crate::interp::namespaces::{ev_all, lemma_ev_all_cat, pi_ev};
#[cfg(verus_only)]
use crate::interp::simtrace::*;
#[cfg(verus_only)]
use crate::interp::tags::lemma_t_mid;
#[cfg(verus_only)]
use crate::interp::treetags::{
    Rel2, lemma_element_like, lemma_rc_cat, lemma_rc_empty, lemma_ser_children, lemma_ser_one,
    lemma_ser_seq_app, lemma_tl_alt, lemma_tl_cat, lemma_tl_opt, lemma_tl_star, lemma_tl_tree_at,
    lemma_tl_tree_content, lemma_tl_wrap, lemma_u2, lemma_u2_alt, lemma_u2_cat, lemma_u2_leaf,
    lemma_u2_opt, lemma_u2_star, rcat, ser_seq, tu2,
};
#[cfg(verus_only)]
use crate::interp::unique::*;
#[cfg(verus_only)]
use crate::namespaces::ns_p_nc_name;
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::references::{p_char_ref, p_entity_ref, p_reference};
#[cfg(verus_only)]
use crate::traced::*;
#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;

verus! {

// --- The content as PIs -----------------------------------------------------------------------------

/// Emits the PIs of the replacement text of a [68] `EntityRef` in content, given those of names,
/// `inner`.
pub open spec fn ref_pis(inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool) -> Traced<Seq<u32>> {
    |s: Seq<u32>, o: Seq<Seq<u32>>| p_entity_ref()(s) && inner(ref_name(s), o)
}

/// The items of [43] `content`, XML 1.0 (Fifth Edition) §3.1, with each [16] `PI` as one item:
/// `element | Reference | CDSect | PI | Comment`.
pub open spec fn pi_it(ec: Traced<Seq<u32>>, el: Traced<Seq<u32>>) -> Traced<Seq<u32>> {
    t_alt(
        el,
        t_alt(
            reference_t(nothing(), ec),
            t_alt(t_lang(p_cd_sect(), nothing()), t_alt(t_lang(p_pi(), whole()), t_lang(p_comment(), nothing()))),
        ),
    )
}

/// Production [43] `content`, §3.1, with its PIs as items and the inner `element` as `el`.
pub open spec fn pi_content_with(ec: Traced<Seq<u32>>, el: Traced<Seq<u32>>) -> Traced<Seq<u32>> {
    t_cat(t_opt(t_lang(p_char_data(), nothing())), t_star(t_cat(pi_it(ec, el), t_opt(t_lang(p_char_data(), nothing())))))
}

/// Production [39] `element`, §3, with the PIs of its content as items and the inner `element` as
/// `el` (decision 0004).
pub open spec fn pi_element_with(ec: Traced<Seq<u32>>, el: Traced<Seq<u32>>) -> Traced<Seq<u32>> {
    t_alt(
        t_lang(p_empty_elem_tag(), nothing()),
        t_cat(t_lang(p_stag(), nothing()), t_cat(pi_content_with(ec, el), t_lang(p_etag(), nothing()))),
    )
}

/// Production [39], with PIs as items, nested at most `d` deep.
pub open spec fn pi_element_at(ec: Traced<Seq<u32>>, d: nat) -> Traced<Seq<u32>>
    decreases d,
{
    if d == 0 {
        |s: Seq<u32>, o: Seq<Seq<u32>>| false
    } else {
        pi_element_with(ec, pi_element_at(ec, (d - 1) as nat))
    }
}

/// Production [39], with PIs as items, nested to any depth.
pub open spec fn pi_element_t(ec: Traced<Seq<u32>>) -> Traced<Seq<u32>> {
    |s: Seq<u32>, o: Seq<Seq<u32>>| exists|d: nat| #[trigger] pi_element_at(ec, d)(s, o)
}

/// Production [43], with PIs as items, elements nested to any depth.
pub open spec fn pi_content_t(ec: Traced<Seq<u32>>) -> Traced<Seq<u32>> {
    |s: Seq<u32>, o: Seq<Seq<u32>>| exists|d: nat| #[trigger] pi_content_with(ec, pi_element_at(ec, d))(s, o)
}

/// One level: the PIs `ps` that a reference in content to `n` reads, given those of the
/// references in replacement texts, `inner`. An internal entity reads the PIs of its replacement
/// text, as [43] `content`; any other reference reads none (as `defaults::tags_with`).
pub open spec fn pis_with(x: Seq<u32>, inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool) -> spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool {
    |n: Seq<u32>, ps: Seq<Seq<u32>>|
        if exists|r: Seq<u32>| rt_of(x, n, r) {
            exists|r: Seq<u32>| rt_of(x, n, r) && pi_content_t(ref_pis(inner))(r, ps)
        } else {
            ps.len() == 0
        }
}

/// The PIs read through references nested at most `f` deep.
pub open spec fn pis_at(x: Seq<u32>, f: nat) -> spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool
    decreases f,
{
    if f == 0 {
        |n: Seq<u32>, ps: Seq<Seq<u32>>| false
    } else {
        pis_with(x, pis_at(x, (f - 1) as nat))
    }
}

// --- PI targets -------------------------------------------------------------------------------------

/// `t` is the target of the [16] `PI` `s` (`tree::pi_parts`).
pub open spec fn has_target(s: Seq<u32>, t: Seq<u32>) -> bool {
    exists|c: Seq<u32>| #[trigger] pi_parts(s, t, c)
}

/// The target of the [16] `PI` `s`.
pub open spec fn pt(s: Seq<u32>) -> Seq<u32> {
    choose|t: Seq<u32>| #[trigger] has_target(s, t)
}

/// The [16] `PI` `p` has a target, and it is a [4] `NCName`.
pub open spec fn pi_ok(p: Seq<u32>) -> bool {
    has_target(p, pt(p)) && ns_p_nc_name()(pt(p))
}

/// The target of every PI among `ps` is a [4] `NCName`.
pub open spec fn pis_ok(ps: Seq<Seq<u32>>) -> bool {
    forall|q: int| 0 <= q < ps.len() ==> pi_ok(#[trigger] ps[q])
}

/// The target of every PI among the nodes `o` and their descendants is a [4] `NCName`.
pub open spec fn pv(o: Seq<RawNode>) -> bool {
    ev_all(pi_ev(), ser_seq(o))
}

/// Nodes and PIs that agree on the targets.
pub open spec fn prel() -> Rel2<RawNode, Seq<u32>> {
    |o: Seq<RawNode>, ps: Seq<Seq<u32>>| pv(o) == pis_ok(ps)
}

pub proof fn lemma_pv_app(a: Seq<RawNode>, b: Seq<RawNode>)
    ensures
        pv(a + b) == (pv(a) && pv(b)),
{
    lemma_ser_seq_app(a, b);
    lemma_ev_all_cat(pi_ev(), ser_seq(a), ser_seq(b));
}

/// Text and comments hold no PI.
pub proof fn lemma_pv_leaf(x: RawNode)
    requires
        !(x is Element),
        !(x is Pi),
    ensures
        pv(seq![x]),
{
    lemma_ser_one(x);
    assert(ser_node(x).len() == 1);
    assert(pi_ev()(ser_node(x)[0]));
}

/// A PI node.
pub proof fn lemma_pv_pi(t: Seq<u32>, c: Seq<u32>)
    ensures
        pv(seq![RawNode::Pi(t, c)]) == ns_p_nc_name()(t),
{
    lemma_ser_one(RawNode::Pi(t, c));
    assert(ser_node(RawNode::Pi(t, c)) =~= seq![Event::Pi(t, c)]);
    assert(seq![Event::Pi(t, c)][0] == Event::Pi(t, c));
}

/// An element holds the PIs of its children.
pub proof fn lemma_pv_element(e: RawElement)
    ensures
        pv(seq![RawNode::Element(e)]) == pv(e.children),
{
    let x = RawNode::Element(e);
    lemma_ser_one(x);
    lemma_ser_children(e, e.children.len());
    assert(e.children.subrange(0, e.children.len() as int) =~= e.children);
    let st = seq![Event::Start(e.name, e.attributes)];
    let en = seq![Event::End];
    let cs = ser_seq(e.children);
    assert(ser_node(x) == st + cs + en);
    lemma_ev_all_cat(pi_ev(), st + cs, en);
    lemma_ev_all_cat(pi_ev(), st, cs);
    assert(pi_ev()(st[0]));
    assert(pi_ev()(en[0]));
}

/// Merging text keeps the PIs.
pub proof fn lemma_pv_mt(ns: Seq<RawNode>)
    ensures
        pv(merge_text(ns)) == pv(ns),
    decreases ns.len(),
{
    if ns.len() > 0 {
        let tl1 = ns.subrange(1, ns.len() as int);
        let rest = merge_text(tl1);
        lemma_pv_mt(tl1);
        lemma_mt_unfold(ns);
        assert(ns =~= seq![ns[0]] + tl1);
        lemma_pv_app(seq![ns[0]], tl1);
        match ns[0] {
            RawNode::Text(t) => {
                lemma_pv_leaf(ns[0]);
                if t.len() == 0 {
                } else if rest.len() > 0 && rest[0] is Text {
                    let r1 = rest.subrange(1, rest.len() as int);
                    let x = RawNode::Text(t + rest[0]->Text_0);
                    assert(rest =~= seq![rest[0]] + r1);
                    lemma_pv_app(seq![rest[0]], r1);
                    lemma_pv_leaf(rest[0]);
                    lemma_pv_app(seq![x], r1);
                    lemma_pv_leaf(x);
                } else {
                    lemma_pv_app(seq![ns[0]], rest);
                }
            },
            _ => {
                lemma_pv_app(seq![ns[0]], rest);
            },
        }
    } else {
        assert(ser_seq(ns) =~= Seq::<Event>::empty());
    }
}

pub proof fn lemma_pis_ok_app(a: Seq<Seq<u32>>, b: Seq<Seq<u32>>)
    ensures
        pis_ok(a + b) == (pis_ok(a) && pis_ok(b)),
{
    if pis_ok(a + b) {
        assert forall|q: int| 0 <= q < a.len() implies pi_ok(#[trigger] a[q]) by {
            assert((a + b)[q] == a[q]);
        }
        assert forall|q: int| 0 <= q < b.len() implies pi_ok(#[trigger] b[q]) by {
            assert((a + b)[q + a.len()] == b[q]);
        }
    }
    if pis_ok(a) && pis_ok(b) {
        assert forall|q: int| 0 <= q < (a + b).len() implies pi_ok(#[trigger] (a + b)[q]) by {
            if q < a.len() {
                assert((a + b)[q] == a[q]);
            } else {
                assert((a + b)[q] == b[q - a.len()]);
            }
        }
    }
}

/// Targets side by side.
pub proof fn lemma_rcat_prel()
    ensures
        rcat(prel()),
{
    reveal(rcat);
    let r = prel();
    assert(ser_seq(Seq::<RawNode>::empty()) =~= Seq::<Event>::empty());
    assert(r(Seq::empty(), Seq::empty()));
    assert forall|o1: Seq<RawNode>, p1: Seq<Seq<u32>>, o2: Seq<RawNode>, p2: Seq<Seq<u32>>|
        #![trigger r(o1 + o2, p1 + p2)]
        r(o1, p1) && r(o2, p2) implies r(o1 + o2, p1 + p2) by {
        lemma_pv_app(o1, o2);
        lemma_pis_ok_app(p1, p2);
    }
}

/// The PI node of a [16] `PI` and the PI itself agree.
proof fn lemma_pi_node_rel(s: Seq<u32>, o1: Seq<RawNode>)
    requires
        pi_leaf()(s, o1),
    ensures
        prel()(o1, seq![s]),
{
    let (t, c) = choose|t: Seq<u32>, c: Seq<u32>| #[trigger] pi_parts(s, t, c) && o1 == seq![RawNode::Pi(t, c)];
    assert(has_target(s, t));
    let t2 = pt(s);
    let c2 = choose|c2: Seq<u32>| #[trigger] pi_parts(s, t2, c2);
    crate::interp::tree::lemma_pi_parts_unique(s, t, c, t2, c2);
    lemma_pv_pi(t, c);
    assert(seq![s][0] == s);
    assert(pi_ok(s) == ns_p_nc_name()(t));
}

/// The element node `x` of a start tag and the content nodes `inn` holds the PIs of `inn`.
proof fn lemma_node_prel(ctx: TreeCtx, tag: Seq<u32>, inn: Seq<RawNode>, x: RawNode, rest: Seq<Seq<u32>>)
    requires
        element_node(ctx, tag, inn, x),
        prel()(inn, rest),
    ensures
        prel()(seq![x], rest),
{
    hide(tag_attributes);
    hide(merge_text);
    let ee = choose|ee: RawElement|
        #![trigger tag_attributes(ctx, tag, ee.name, ee.attributes)]
        x == RawNode::Element(ee) && tag_attributes(ctx, tag, ee.name, ee.attributes) && ee.children == merge_text(inn);
    lemma_pv_element(ee);
    lemma_pv_mt(inn);
}

// --- The strings of the PI grammar -------------------------------------------------------------------

/// [43] as PIs: its strings.
pub proof fn lemma_tl_pi_content(ec: Traced<Seq<u32>>, el: Traced<Seq<u32>>, e: Lang)
    requires
        tl(ec, p_entity_ref()),
        tl(el, e),
    ensures
        tl(pi_it(ec, el), item_with(e)),
        tl(t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>())), opt(p_char_data())),
        tl(pi_content_with(ec, el), content_with(e)),
{
    let crt = t_lang(p_char_ref(), nothing::<Seq<u32>>());
    let cdt = t_lang(p_cd_sect(), nothing::<Seq<u32>>());
    let pit = t_lang(p_pi(), whole());
    let cmt = t_lang(p_comment(), nothing::<Seq<u32>>());
    let cd = t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()));
    lemma_tl_alt(ec, crt, p_entity_ref(), p_char_ref());
    assert(reference_t(nothing(), ec) == t_alt(ec, crt));
    lemma_tl_alt(pit, cmt, p_pi(), p_comment());
    lemma_tl_alt(cdt, t_alt(pit, cmt), p_cd_sect(), alt(p_pi(), p_comment()));
    lemma_tl_alt(t_alt(ec, crt), t_alt(cdt, t_alt(pit, cmt)), p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())));
    lemma_tl_alt(el, t_alt(t_alt(ec, crt), t_alt(cdt, t_alt(pit, cmt))), e, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment()))));
    lemma_tl_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()), p_char_data());
    lemma_tl_cat(pi_it(ec, el), cd, item_with(e), opt(p_char_data()));
    lemma_tl_star(t_cat(pi_it(ec, el), cd), cat(item_with(e), opt(p_char_data())));
    lemma_tl_cat(cd, t_star(t_cat(pi_it(ec, el), cd)), opt(p_char_data()), star(cat(item_with(e), opt(p_char_data()))));
}

/// [39] as PIs: its strings.
pub proof fn lemma_tl_pi_with(ec: Traced<Seq<u32>>, el: Traced<Seq<u32>>, e: Lang)
    requires
        tl(ec, p_entity_ref()),
        tl(el, e),
    ensures
        tl(pi_element_with(ec, el), element_with(e)),
{
    let st = t_lang(p_stag(), nothing::<Seq<u32>>());
    let et = t_lang(p_etag(), nothing::<Seq<u32>>());
    let ct = pi_content_with(ec, el);
    lemma_tl_pi_content(ec, el, e);
    lemma_tl_cat(ct, et, content_with(e), p_etag());
    lemma_tl_cat(st, t_cat(ct, et), p_stag(), cat(content_with(e), p_etag()));
    lemma_tl_alt(t_lang(p_empty_elem_tag(), nothing::<Seq<u32>>()), t_cat(st, t_cat(ct, et)), p_empty_elem_tag(), cat(p_stag(), cat(content_with(e), p_etag())));
}

/// [39] as PIs, nested at most `d` deep: its strings.
pub proof fn lemma_tl_pi_at(ec: Traced<Seq<u32>>, d: nat)
    requires
        tl(ec, p_entity_ref()),
    ensures
        tl(pi_element_at(ec, d), element_at(d)),
        tl(pi_element_at(ec, d), p_element()),
    decreases d,
{
    if d > 0 {
        lemma_tl_pi_at(ec, (d - 1) as nat);
        lemma_tl_pi_with(ec, pi_element_at(ec, (d - 1) as nat), element_at((d - 1) as nat));
        assert(pi_element_at(ec, d) == pi_element_with(ec, pi_element_at(ec, (d - 1) as nat)));
        assert(element_at(d) == element_with(element_at((d - 1) as nat)));
    }
    assert forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] pi_element_at(ec, d)(s, o) implies p_element()(s) by {
        assert(element_at(d)(s));
    }
}

// --- Nodes and PIs agree -------------------------------------------------------------------------------

/// The nodes and the PIs that `in1` and `in2` give a reference agree.
pub open spec fn prel_n(in1: spec_fn(Seq<u32>, Seq<RawNode>) -> bool, in2: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool) -> bool {
    forall|n: Seq<u32>, ns: Seq<RawNode>, ps: Seq<Seq<u32>>| #[trigger] in1(n, ns) && #[trigger] in2(n, ps) ==> prel()(ns, ps)
}

/// Leaves that hold no element and no PI, with no PIs.
proof fn lemma_u2_flat(a: Traced<RawNode>, b: Traced<Seq<u32>>, l: Lang, f: Lang)
    requires
        tl(a, l),
        tl(b, l),
        det(l, f),
        forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] a(s, o) ==> o.len() <= 1 && (o.len() == 1 ==> !(o[0] is Element) && !(o[0] is Pi)),
        forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] b(s, o) ==> o.len() == 0,
    ensures
        tu2(a, b, f, prel()),
{
    assert forall|s: Seq<u32>, o1: Seq<RawNode>, o2: Seq<Seq<u32>>| #[trigger] a(s, o1) && #[trigger] b(s, o2) implies prel()(o1, o2) by {
        if o1.len() == 1 {
            assert(o1 =~= seq![o1[0]]);
            lemma_pv_leaf(o1[0]);
        } else {
            assert(o1 =~= Seq::<RawNode>::empty());
            assert(ser_seq(o1) =~= Seq::<Event>::empty());
        }
    }
    lemma_u2_leaf(a, b, l, l, f, prel());
}

/// A [16] `PI`: one node, one PI.
proof fn lemma_u2_pi(f: Lang)
    requires
        det(p_pi(), f),
    ensures
        tu2(pi_leaf(), t_lang(p_pi(), whole()), f, prel()),
{
    lemma_pi_leaf();
    assert forall|s: Seq<u32>, o1: Seq<RawNode>, o2: Seq<Seq<u32>>| #[trigger] pi_leaf()(s, o1) && #[trigger] t_lang(p_pi(), whole())(s, o2) implies prel()(
        o1,
        o2,
    ) by {
        lemma_pi_node_rel(s, o1);
    }
    lemma_u2_leaf(pi_leaf(), t_lang(p_pi(), whole()), p_pi(), p_pi(), f, prel());
}

/// A [68] `EntityRef` in content.
pub proof fn lemma_u2_ref(in1: spec_fn(Seq<u32>, Seq<RawNode>) -> bool, in2: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool, f: Lang)
    requires
        prel_n(in1, in2),
    ensures
        tu2(ref_nodes(in1), ref_pis(in2), f, prel()),
        tl(ref_nodes(in1), p_entity_ref()),
        tl(ref_pis(in2), p_entity_ref()),
{
    lemma_reference_det(f);
    lemma_det_sub(p_entity_ref(), p_reference(), f);
    lemma_u2_leaf(ref_nodes(in1), ref_pis(in2), p_entity_ref(), p_entity_ref(), f, prel());
}

/// Optional [14] `CharData` before a string that starts with `<` or `&`.
proof fn lemma_u2_char_data(f: Lang)
    requires
        firsts(f, lt_amp_c()),
    ensures
        tu2(t_opt(t_lang(p_char_data(), text_leaf())), t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>())), f, prel()),
{
    let cd = opt(p_char_data());
    lemma_char_data_run();
    assert forall|t: Seq<u32>| #[trigger] f(t) implies t.len() > 0 && !not_lt_amp()(t[0]) by {}
    lemma_det_run(cd, cd, not_lt_amp(), f);
    lemma_tl_opt(t_lang(p_char_data(), text_leaf()), p_char_data());
    lemma_tl_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()), p_char_data());
    lemma_u2_flat(t_opt(t_lang(p_char_data(), text_leaf())), t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>())), cd, f);
}

/// The items of [43].
pub proof fn lemma_u2_item(ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, el1: Traced<RawNode>, el2: Traced<Seq<u32>>, e: Lang, f: Lang)
    requires
        tl(ec1, p_entity_ref()),
        tl(ec2, p_entity_ref()),
        tu2(ec1, ec2, f, prel()),
        tl(el1, e),
        tl(el2, e),
        tu2(el1, el2, f, prel()),
        elem_like(e),
    ensures
        tu2(item_t(ec1, el1), pi_it(ec2, el2), f, prel()),
{
    let crt = crate::interp::treel::char_leaf_l();
    let cdt = t_lang(p_cd_sect(), cdata_leaf());
    let cmt = t_lang(p_comment(), comment_leaf());
    let crt2 = t_lang(p_char_ref(), nothing::<Seq<u32>>());
    let cdt2 = t_lang(p_cd_sect(), nothing::<Seq<u32>>());
    let pit2 = t_lang(p_pi(), whole());
    let cmt2 = t_lang(p_comment(), nothing::<Seq<u32>>());
    lemma_reference_det(f);
    lemma_det_sub(p_entity_ref(), p_reference(), f);
    lemma_det_sub(p_char_ref(), p_reference(), f);
    lemma_cd_sect_det(f);
    lemma_pi_det(f);
    lemma_comment_det(f);
    lemma_pi_leaf();
    assert(tl(crt, p_char_ref()));
    lemma_u2_flat(crt, crt2, p_char_ref(), f);
    lemma_u2_flat(cdt, cdt2, p_cd_sect(), f);
    lemma_u2_pi(f);
    lemma_u2_flat(cmt, cmt2, p_comment(), f);
    lemma_refs_excl();
    lemma_items_excl(e);
    lemma_tl_alt(ec1, crt, p_entity_ref(), p_char_ref());
    lemma_tl_alt(ec2, crt2, p_entity_ref(), p_char_ref());
    lemma_tl_alt(pi_leaf(), cmt, p_pi(), p_comment());
    lemma_tl_alt(pit2, cmt2, p_pi(), p_comment());
    lemma_tl_alt(cdt, t_alt(pi_leaf(), cmt), p_cd_sect(), alt(p_pi(), p_comment()));
    lemma_tl_alt(cdt2, t_alt(pit2, cmt2), p_cd_sect(), alt(p_pi(), p_comment()));
    lemma_tl_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pi_leaf(), cmt)), p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())));
    lemma_tl_alt(t_alt(ec2, crt2), t_alt(cdt2, t_alt(pit2, cmt2)), p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())));
    lemma_u2_alt(ec1, crt, ec2, crt2, p_entity_ref(), p_char_ref(), f, prel());
    lemma_u2_alt(pi_leaf(), cmt, pit2, cmt2, p_pi(), p_comment(), f, prel());
    lemma_u2_alt(cdt, t_alt(pi_leaf(), cmt), cdt2, t_alt(pit2, cmt2), p_cd_sect(), alt(p_pi(), p_comment()), f, prel());
    lemma_u2_alt(
        t_alt(ec1, crt),
        t_alt(cdt, t_alt(pi_leaf(), cmt)),
        t_alt(ec2, crt2),
        t_alt(cdt2, t_alt(pit2, cmt2)),
        p_reference(),
        alt(p_cd_sect(), alt(p_pi(), p_comment())),
        f,
        prel(),
    );
    lemma_u2_alt(
        el1,
        t_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pi_leaf(), cmt))),
        el2,
        t_alt(t_alt(ec2, crt2), t_alt(cdt2, t_alt(pit2, cmt2))),
        e,
        alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment()))),
        f,
        prel(),
    );
    assert(reference_t(nothing(), ec2) == t_alt(ec2, crt2));
}

/// [43] `content` before a string that starts with `</`.
pub proof fn lemma_u2_content(ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, el1: Traced<RawNode>, el2: Traced<Seq<u32>>, e: Lang, h: Lang)
    requires
        tl(ec1, p_entity_ref()),
        tl(ec2, p_entity_ref()),
        forall|f: Lang| #[trigger] tu2(ec1, ec2, f, prel()),
        tl(el1, e),
        tl(el2, e),
        forall|f: Lang| #[trigger] tu2(el1, el2, f, prel()),
        elem_like(e),
        lt_slash(h),
    ensures
        tu2(tree_content_with(ec1, el1), pi_content_with(ec2, el2), h, prel()),
{
    let cdl = opt(p_char_data());
    let cdt = t_opt(t_lang(p_char_data(), text_leaf()));
    let cdt2 = t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()));
    let it = item_t(ec1, el1);
    let it2 = pi_it(ec2, el2);
    let ict = t_cat(it, cdt);
    let ict2 = t_cat(it2, cdt2);
    let lic = cat(item_with(e), cdl);
    let g = cat(star(lic), h);
    lemma_rcat_prel();
    lemma_tl_tree_content(ec1, el1, e);
    lemma_tl_pi_content(ec2, el2, e);
    lemma_tl_cat(it, cdt, item_with(e), cdl);
    lemma_tl_cat(it2, cdt2, item_with(e), cdl);
    lemma_tl_star(ict, lic);
    lemma_tl_star(ict2, lic);
    lemma_item_vs_etag(e, h);
    lemma_excl_cat_left(item_with(e), cdl, h);
    lemma_firsts_cat(item_with(e), cdl, lt_amp_c());
    assert(firsts(h, lt_amp_c()));
    lemma_firsts_star_cat(lic, h, lt_amp_c(), lt_amp_c(), lt_amp_c());
    lemma_u2_char_data(g);
    assert(tu2(ec1, ec2, cat(cdl, g), prel()));
    assert(tu2(el1, el2, cat(cdl, g), prel()));
    lemma_u2_item(ec1, ec2, el1, el2, e, cat(cdl, g));
    lemma_u2_cat(it, cdt, it2, cdt2, item_with(e), cdl, g, prel());
    lemma_u2_star(ict, ict2, lic, h, prel());
    lemma_u2_cat(cdt, t_star(ict), cdt2, t_star(ict2), cdl, star(lic), h, prel());
}

/// The node of an empty-element tag holds no PI.
proof fn lemma_empty_node_prel(ctx: TreeCtx, s: Seq<u32>, o1: Seq<RawNode>)
    requires
        t_wrap(t_lang(p_empty_elem_tag(), nothing::<RawNode>()), |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x))(
            s,
            o1,
        ),
    ensures
        prel()(o1, Seq::empty()),
{
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    let (inner, x) = choose|inner: Seq<RawNode>, x: RawNode| #[trigger] a1(s, inner) && #[trigger] w1(s, inner, x) && o1 == seq![x];
    assert(inner =~= Seq::<RawNode>::empty());
    lemma_rcat_prel();
    lemma_rc_empty(prel());
    lemma_node_prel(ctx, s, inner, x, Seq::empty());
}

/// The empty-element tag: one node, no PI.
proof fn lemma_u2_empty_tag(ctx: TreeCtx, f: Lang)
    ensures
        tu2(
            t_wrap(t_lang(p_empty_elem_tag(), nothing::<RawNode>()), |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x)),
            t_lang(p_empty_elem_tag(), nothing::<Seq<u32>>()),
            f,
            prel(),
        ),
{
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    let b1 = t_lang(p_empty_elem_tag(), nothing::<Seq<u32>>());
    lemma_tags_det(f);
    lemma_tl_wrap(a1, w1, p_empty_elem_tag());
    assert forall|s: Seq<u32>, o1: Seq<RawNode>, o2: Seq<Seq<u32>>| #[trigger] t_wrap(a1, w1)(s, o1) && #[trigger] b1(s, o2) implies prel()(o1, o2) by {
        lemma_empty_node_prel(ctx, s, o1);
        assert(o2 =~= Seq::<Seq<u32>>::empty());
    }
    lemma_u2_leaf(t_wrap(a1, w1), b1, p_empty_elem_tag(), p_empty_elem_tag(), f, prel());
}

/// One instance of `lemma_u2_stag`.
#[verifier::spinoff_prover]
proof fn lemma_u2_stag_at(
    ctx: TreeCtx,
    cn: Traced<RawNode>,
    cg: Traced<Seq<u32>>,
    ce: Lang,
    f: Lang,
    s: Seq<u32>,
    i: int,
    j: int,
    k: int,
    o1: Seq<RawNode>,
    o2: Seq<Seq<u32>>,
)
    requires
        tl(cn, ce),
        tl(cg, ce),
        tu2(cn, cg, f, prel()),
        0 <= i <= j <= s.len(),
        i <= k <= s.len(),
        t_wrap(
            t_cat(t_lang(p_stag(), nothing::<RawNode>()), cn),
            |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
        )(s.subrange(i, j), o1),
        t_cat(t_lang(p_stag(), nothing::<Seq<u32>>()), cg)(s.subrange(i, k), o2),
        starts(f, s, j),
        starts(f, s, k),
    ensures
        j == k,
        prel()(o1, o2),
{
    hide(tag_attributes);
    hide(merge_text);
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let st2 = t_lang(p_stag(), nothing::<Seq<u32>>());
    let inner2 = t_cat(st, cn);
    let w = s.subrange(i, j);
    let (inn, x) = choose|inn: Seq<RawNode>, x: RawNode| #[trigger] inner2(w, inn) && #[trigger] w2(w, inn, x) && o1 == seq![x];
    let (m1, q1) = lemma_t_mid(st, cn, s, i, j, inn);
    let (m2, q2) = lemma_t_mid(st2, cg, s, i, k, o2);
    let rest1 = inn.subrange(q1, inn.len() as int);
    let rest2 = o2.subrange(q2, o2.len() as int);
    assert(ce(s.subrange(m1, j)));
    assert(ce(s.subrange(m2, k)));
    lemma_starts_cat(ce, f, s, m1, j);
    lemma_starts_cat(ce, f, s, m2, k);
    lemma_tags_det(cat(ce, f));
    lemma_det2(p_stag(), p_stag(), cat(ce, f), s, i, m1, m2);
    lemma_u2(cn, cg, f, prel(), s, m1, j, k, rest1, rest2);
    let tag = s.subrange(i, m1);
    assert(inn.subrange(0, q1) == nothing::<RawNode>()(s.subrange(i, m1)));
    assert(inn.subrange(0, q1).len() == 0);
    assert(inn =~= rest1);
    assert(o2.subrange(0, q2) == nothing::<Seq<u32>>()(tag));
    assert(o2.subrange(0, q2).len() == 0);
    assert(q2 == 0);
    assert(o2 =~= rest2);
    let a = choose|a: int| 0 <= a <= w.len() && #[trigger] p_stag()(w.subrange(0, a)) && element_node(ctx, w.subrange(0, a), inn, x);
    lemma_node_prel(ctx, w.subrange(0, a), inn, x, rest2);
}

/// A start tag, then `cn` as nodes or `cg` as PIs (content and end tag, strings of `ce`): one
/// node, and the PIs of `cg`.
#[verifier::spinoff_prover]
proof fn lemma_u2_stag(ctx: TreeCtx, cn: Traced<RawNode>, cg: Traced<Seq<u32>>, ce: Lang, f: Lang)
    requires
        tl(cn, ce),
        tl(cg, ce),
        tu2(cn, cg, f, prel()),
    ensures
        tu2(
            t_wrap(
                t_cat(t_lang(p_stag(), nothing::<RawNode>()), cn),
                |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                    exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
            ),
            t_cat(t_lang(p_stag(), nothing::<Seq<u32>>()), cg),
            f,
            prel(),
        ),
{
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let st2 = t_lang(p_stag(), nothing::<Seq<u32>>());
    let inner2 = t_cat(st, cn);
    let tg2 = t_cat(st2, cg);
    reveal(tu2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int, o1: Seq<RawNode>, o2: Seq<Seq<u32>>|
        #![trigger t_wrap(inner2, w2)(s.subrange(i, j), o1), tg2(s.subrange(i, k), o2), starts(f, s, j), starts(f, s, k)]
        0 <= i <= j <= s.len() && i <= k <= s.len() && t_wrap(inner2, w2)(s.subrange(i, j), o1) && tg2(s.subrange(i, k), o2)
            && starts(f, s, j) && starts(f, s, k) implies j == k && prel()(o1, o2) by {
        lemma_u2_stag_at(ctx, cn, cg, ce, f, s, i, j, k, o1, o2);
    }
}

/// [39] as one element node and as its PIs, followed by `f`.
#[verifier::spinoff_prover]
proof fn lemma_u2_element_f(ctx: TreeCtx, ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, el1: Traced<RawNode>, el2: Traced<Seq<u32>>, e: Lang, f: Lang)
    requires
        tl(ec1, p_entity_ref()),
        tl(ec2, p_entity_ref()),
        forall|f: Lang| #[trigger] tu2(ec1, ec2, f, prel()),
        tl(el1, e),
        tl(el2, e),
        forall|f: Lang| #[trigger] tu2(el1, el2, f, prel()),
        elem_like(e),
    ensures
        tu2(tree_element_with(ctx, ec1, el1), pi_element_with(ec2, el2), f, prel()),
{
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    let b1 = t_lang(p_empty_elem_tag(), nothing::<Seq<u32>>());
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let st2 = t_lang(p_stag(), nothing::<Seq<u32>>());
    let et = t_lang(p_etag(), nothing::<RawNode>());
    let et2 = t_lang(p_etag(), nothing::<Seq<u32>>());
    let ct = tree_content_with(ec1, el1);
    let ct2 = pi_content_with(ec2, el2);
    let ce = cat(content_with(e), p_etag());
    let inner2 = t_cat(st, t_cat(ct, et));
    let tg2 = t_cat(st2, t_cat(ct2, et2));
    let h = cat(p_etag(), f);
    lemma_rcat_prel();
    lemma_etag_lt_slash();
    lemma_lt_slash_cat(p_etag(), f);
    lemma_u2_content(ec1, ec2, el1, el2, e, h);
    lemma_tl_tree_content(ec1, el1, e);
    lemma_tl_pi_content(ec2, el2, e);
    lemma_tags_det(f);
    lemma_u2_flat(et, et2, p_etag(), f);
    lemma_u2_cat(ct, et, ct2, et2, content_with(e), p_etag(), f, prel());
    lemma_tl_cat(ct, et, content_with(e), p_etag());
    lemma_tl_cat(ct2, et2, content_with(e), p_etag());
    lemma_tl_cat(st, t_cat(ct, et), p_stag(), ce);
    lemma_tl_cat(st2, t_cat(ct2, et2), p_stag(), ce);
    lemma_tl_wrap(a1, w1, p_empty_elem_tag());
    lemma_tl_wrap(inner2, w2, cat(p_stag(), ce));
    lemma_u2_empty_tag(ctx, f);
    lemma_u2_stag(ctx, t_cat(ct, et), t_cat(ct2, et2), ce, f);
    lemma_empty_vs_stag(ce);
    lemma_u2_alt(t_wrap(a1, w1), t_wrap(inner2, w2), b1, tg2, p_empty_elem_tag(), cat(p_stag(), ce), f, prel());
}

/// [39] as nodes and as PIs, nested at most `d1` and `d2` deep.
pub proof fn lemma_u2_element_at(ctx: TreeCtx, ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, d1: nat, d2: nat)
    requires
        tl(ec1, p_entity_ref()),
        tl(ec2, p_entity_ref()),
        forall|f: Lang| #[trigger] tu2(ec1, ec2, f, prel()),
    ensures
        forall|f: Lang| #[trigger] tu2(tree_element_at(ctx, ec1, d1), pi_element_at(ec2, d2), f, prel()),
    decreases d1,
{
    if d1 == 0 || d2 == 0 {
        assert forall|f: Lang| #[trigger] tu2(tree_element_at(ctx, ec1, d1), pi_element_at(ec2, d2), f, prel()) by {
            reveal(tu2);
        }
    } else {
        let el1 = tree_element_at(ctx, ec1, (d1 - 1) as nat);
        let el2 = pi_element_at(ec2, (d2 - 1) as nat);
        lemma_u2_element_at(ctx, ec1, ec2, (d1 - 1) as nat, (d2 - 1) as nat);
        lemma_tl_tree_at(ctx, ec1, (d1 - 1) as nat);
        lemma_tl_pi_at(ec2, (d2 - 1) as nat);
        lemma_element_like();
        assert(tree_element_at(ctx, ec1, d1) == tree_element_with(ctx, ec1, el1));
        assert(pi_element_at(ec2, d2) == pi_element_with(ec2, el2));
        assert forall|f: Lang| #[trigger] tu2(tree_element_at(ctx, ec1, d1), pi_element_at(ec2, d2), f, prel()) by {
            lemma_u2_element_f(ctx, ec1, ec2, el1, el2, p_element(), f);
        }
    }
}

/// The content of a whole string, as nodes and as PIs, agree.
pub proof fn lemma_content_prel(ctx: TreeCtx, ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, d1: nat, d2: nat, r: Seq<u32>, o1: Seq<RawNode>, o2: Seq<Seq<u32>>)
    requires
        tl(ec1, p_entity_ref()),
        tl(ec2, p_entity_ref()),
        forall|f: Lang| #[trigger] tu2(ec1, ec2, f, prel()),
        tree_content_with(ec1, tree_element_at(ctx, ec1, d1))(r, o1),
        pi_content_with(ec2, pi_element_at(ec2, d2))(r, o2),
    ensures
        prel()(o1, o2),
{
    reveal_strlit("</");
    let h = lit(str("</"));
    let s = r + str("</");
    assert(lt_slash(h));
    let el1 = tree_element_at(ctx, ec1, d1);
    let el2 = pi_element_at(ec2, d2);
    lemma_u2_element_at(ctx, ec1, ec2, d1, d2);
    lemma_tl_tree_at(ctx, ec1, d1);
    lemma_tl_pi_at(ec2, d2);
    lemma_element_like();
    lemma_u2_content(ec1, ec2, el1, el2, p_element(), h);
    assert(s.subrange(0, r.len() as int) =~= r);
    assert(s.subrange(r.len() as int, r.len() as int + 2) =~= str("</"));
    lemma_starts(h, s, r.len() as int, r.len() as int + 2);
    lemma_u2(tree_content_with(ec1, el1), pi_content_with(ec2, el2), h, prel(), s, 0, r.len() as int, r.len() as int, o1, o2);
}

/// The nodes and the PIs a reference reads, through references nested at most `f1` and `f2`
/// deep, agree.
pub proof fn lemma_prel_refs(ctx: TreeCtx, f1: nat, f2: nat)
    ensures
        prel_n(nodes_at(ctx, f1), pis_at(ctx.x, f2)),
    decreases f1,
{
    if f1 == 0 || f2 == 0 {
        assert forall|n: Seq<u32>, ns: Seq<RawNode>, ps: Seq<Seq<u32>>|
            #[trigger] nodes_at(ctx, f1)(n, ns) && #[trigger] pis_at(ctx.x, f2)(n, ps) implies prel()(ns, ps) by {}
    } else {
        let in1 = nodes_at(ctx, (f1 - 1) as nat);
        let in2 = pis_at(ctx.x, (f2 - 1) as nat);
        let ec1 = ref_nodes(in1);
        let ec2 = ref_pis(in2);
        lemma_prel_refs(ctx, (f1 - 1) as nat, (f2 - 1) as nat);
        assert forall|f: Lang| #[trigger] tu2(ec1, ec2, f, prel()) by {
            lemma_u2_ref(in1, in2, f);
        }
        lemma_u2_ref(in1, in2, anything());
        assert(nodes_at(ctx, f1) == nodes_with(ctx, in1));
        assert(pis_at(ctx.x, f2) == pis_with(ctx.x, in2));
        assert forall|n: Seq<u32>, ns: Seq<RawNode>, ps: Seq<Seq<u32>>|
            #[trigger] nodes_at(ctx, f1)(n, ns) && #[trigger] pis_at(ctx.x, f2)(n, ps) implies prel()(ns, ps) by {
            if exists|r: Seq<u32>| rt_of(ctx.x, n, r) {
                let r1 = choose|r: Seq<u32>| rt_of(ctx.x, n, r) && tree_content_t(ctx, ec1)(r, ns);
                let r2 = choose|r: Seq<u32>| rt_of(ctx.x, n, r) && pi_content_t(ec2)(r, ps);
                crate::interp::entities::lemma_rt_of_unique(ctx.x, n, r1, r2);
                let d1 = choose|d: nat| #[trigger] tree_content_with(ec1, tree_element_at(ctx, ec1, d))(r1, ns);
                let d2 = choose|d: nat| #[trigger] pi_content_with(ec2, pi_element_at(ec2, d))(r1, ps);
                lemma_content_prel(ctx, ec1, ec2, d1, d2, r1, ns, ps);
            } else {
                assert(ns =~= seq![ns[0]]);
                lemma_pv_leaf(ns[0]);
                assert(ps =~= Seq::<Seq<u32>>::empty());
            }
        }
    }
}

/// Production [39], as nodes and as PIs, agree, whatever the depths and the fuels.
pub proof fn lemma_pi_element_rel(ctx: TreeCtx, f1: nat, f2: nat, w: Seq<u32>, o1: Seq<RawNode>, o2: Seq<Seq<u32>>)
    requires
        tree_element_t(ctx, ref_nodes(nodes_at(ctx, f1)))(w, o1),
        pi_element_t(ref_pis(pis_at(ctx.x, f2)))(w, o2),
    ensures
        prel()(o1, o2),
{
    let in1 = nodes_at(ctx, f1);
    let in2 = pis_at(ctx.x, f2);
    let ec1 = ref_nodes(in1);
    let ec2 = ref_pis(in2);
    lemma_prel_refs(ctx, f1, f2);
    assert forall|f: Lang| #[trigger] tu2(ec1, ec2, f, prel()) by {
        lemma_u2_ref(in1, in2, f);
    }
    lemma_u2_ref(in1, in2, anything());
    let d1 = choose|d: nat| #[trigger] tree_element_at(ctx, ec1, d)(w, o1);
    let d2 = choose|d: nat| #[trigger] pi_element_at(ec2, d)(w, o2);
    lemma_u2_element_at(ctx, ec1, ec2, d1, d2);
    assert(tu2(tree_element_at(ctx, ec1, d1), pi_element_at(ec2, d2), anything(), prel()));
    let len = w.len() as int;
    assert(w.subrange(0, len) =~= w);
    lemma_starts(anything(), w, len, len);
    lemma_u2(tree_element_at(ctx, ec1, d1), pi_element_at(ec2, d2), anything(), prel(), w, 0, len, len, o1, o2);
}

// --- A trace as nodes gives a trace as PIs ----------------------------------------------------------------

/// `prel`, as a relation of `simtrace` (which also sees the string).
pub open spec fn psrel() -> Rel<RawNode, Seq<u32>> {
    |s: Seq<u32>, o: Seq<RawNode>, o2: Seq<Seq<u32>>| prel()(o, o2)
}

/// Every trace.
pub open spec fn pall() -> spec_fn(Seq<RawNode>) -> bool {
    |o: Seq<RawNode>| true
}

/// Each node list `in1` gives a name, `in2` gives it PIs that agree.
pub open spec fn psim(in1: spec_fn(Seq<u32>, Seq<RawNode>) -> bool, in2: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool) -> bool {
    forall|n: Seq<u32>, ns: Seq<RawNode>| #[trigger] in1(n, ns) ==> exists|ps: Seq<Seq<u32>>| #[trigger] in2(n, ps) && prel()(ns, ps)
}

pub proof fn lemma_psrel_ok()
    ensures
        rel_ok(psrel(), pall()),
{
    reveal(rel_ok);
    lemma_rcat_prel();
    lemma_rc_empty(prel());
    assert forall|s1: Seq<u32>, o1: Seq<RawNode>, p1: Seq<Seq<u32>>, s2: Seq<u32>, o2: Seq<RawNode>, p2: Seq<Seq<u32>>|
        #![trigger psrel()(s1 + s2, o1 + o2, p1 + p2)]
        psrel()(s1, o1, p1) && psrel()(s2, o2, p2) implies psrel()(s1 + s2, o1 + o2, p1 + p2) by {
        lemma_rc_cat(prel(), o1, p1, o2, p2);
    }
}

/// Leaves that hold no element and no PI, as PIs: none.
proof fn lemma_sim_flat(a: Traced<RawNode>, l: Lang)
    requires
        forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] a(s, o) ==> l(s) && o.len() <= 1 && (o.len() == 1 ==> !(o[0] is Element) && !(o[0] is Pi)),
    ensures
        sim(a, t_lang(l, nothing::<Seq<u32>>()), psrel(), pall()),
{
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] a(s, o) && pall()(o) implies exists|o2: Seq<Seq<u32>>|
        #[trigger] t_lang(l, nothing::<Seq<u32>>())(s, o2) && psrel()(s, o, o2) by {
        let e: Seq<Seq<u32>> = Seq::empty();
        if o.len() == 1 {
            assert(o =~= seq![o[0]]);
            lemma_pv_leaf(o[0]);
        } else {
            assert(o =~= Seq::<RawNode>::empty());
            assert(ser_seq(o) =~= Seq::<Event>::empty());
        }
        assert(t_lang(l, nothing::<Seq<u32>>())(s, e));
    }
}

/// A [16] `PI`, as PIs: itself.
proof fn lemma_sim_pi()
    ensures
        sim(pi_leaf(), t_lang(p_pi(), whole()), psrel(), pall()),
{
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] pi_leaf()(s, o) && pall()(o) implies exists|o2: Seq<Seq<u32>>|
        #[trigger] t_lang(p_pi(), whole())(s, o2) && psrel()(s, o, o2) by {
        lemma_pi_node_rel(s, o);
        assert(t_lang(p_pi(), whole())(s, seq![s]));
    }
}

/// A [68] `EntityRef` in content.
proof fn lemma_sim_ref(in1: spec_fn(Seq<u32>, Seq<RawNode>) -> bool, in2: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool)
    requires
        psim(in1, in2),
    ensures
        sim(ref_nodes(in1), ref_pis(in2), psrel(), pall()),
{
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] ref_nodes(in1)(s, o) && pall()(o) implies exists|o2: Seq<Seq<u32>>|
        #[trigger] ref_pis(in2)(s, o2) && psrel()(s, o, o2) by {
        let ps = choose|ps: Seq<Seq<u32>>| #[trigger] in2(ref_name(s), ps) && prel()(o, ps);
        assert(ref_pis(in2)(s, ps));
    }
}

/// [43] `content`.
proof fn lemma_sim_content(ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, el1: Traced<RawNode>, el2: Traced<Seq<u32>>)
    requires
        sim(ec1, ec2, psrel(), pall()),
        sim(el1, el2, psrel(), pall()),
    ensures
        sim(tree_content_with(ec1, el1), pi_content_with(ec2, el2), psrel(), pall()),
{
    let (r, g) = (psrel(), pall());
    let crt = crate::interp::treel::char_leaf_l();
    let cdt = t_lang(p_cd_sect(), cdata_leaf());
    let cmt = t_lang(p_comment(), comment_leaf());
    let crt2 = t_lang(p_char_ref(), nothing::<Seq<u32>>());
    let cdt2 = t_lang(p_cd_sect(), nothing::<Seq<u32>>());
    let pit2 = t_lang(p_pi(), whole());
    let cmt2 = t_lang(p_comment(), nothing::<Seq<u32>>());
    let cd = t_lang(p_char_data(), text_leaf());
    let cd2 = t_lang(p_char_data(), nothing::<Seq<u32>>());
    lemma_psrel_ok();
    lemma_sim_flat(crt, p_char_ref());
    lemma_sim_flat(cdt, p_cd_sect());
    lemma_sim_pi();
    lemma_sim_flat(cmt, p_comment());
    lemma_sim_flat(cd, p_char_data());
    lemma_sim_opt(cd, cd2, r, g);
    lemma_sim_alt(ec1, crt, ec2, crt2, r, g);
    lemma_sim_alt(pi_leaf(), cmt, pit2, cmt2, r, g);
    lemma_sim_alt(cdt, t_alt(pi_leaf(), cmt), cdt2, t_alt(pit2, cmt2), r, g);
    lemma_sim_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pi_leaf(), cmt)), t_alt(ec2, crt2), t_alt(cdt2, t_alt(pit2, cmt2)), r, g);
    lemma_sim_alt(
        el1,
        t_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pi_leaf(), cmt))),
        el2,
        t_alt(t_alt(ec2, crt2), t_alt(cdt2, t_alt(pit2, cmt2))),
        r,
        g,
    );
    assert(reference_t(nothing(), ec2) == t_alt(ec2, crt2));
    lemma_sim_cat(item_t(ec1, el1), t_opt(cd), pi_it(ec2, el2), t_opt(cd2), r, g);
    lemma_sim_star(t_cat(item_t(ec1, el1), t_opt(cd)), t_cat(pi_it(ec2, el2), t_opt(cd2)), r, g);
    lemma_sim_cat(t_opt(cd), t_star(t_cat(item_t(ec1, el1), t_opt(cd))), t_opt(cd2), t_star(t_cat(pi_it(ec2, el2), t_opt(cd2))), r, g);
}

/// One instance of `lemma_sim_stag`.
#[verifier::spinoff_prover]
proof fn lemma_sim_stag_at(ctx: TreeCtx, cn: Traced<RawNode>, cg: Traced<Seq<u32>>, s: Seq<u32>, o: Seq<RawNode>)
    requires
        sim(cn, cg, psrel(), pall()),
        t_wrap(
            t_cat(t_lang(p_stag(), nothing::<RawNode>()), cn),
            |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
        )(s, o),
    ensures
        exists|o2: Seq<Seq<u32>>| #[trigger] t_cat(t_lang(p_stag(), nothing::<Seq<u32>>()), cg)(s, o2) && psrel()(s, o, o2),
{
    hide(tag_attributes);
    hide(element_node);
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let st2 = t_lang(p_stag(), nothing::<Seq<u32>>());
    let inner2 = t_cat(st, cn);
    let tg2 = t_cat(st2, cg);
    let len = s.len() as int;
    let (inn, x) = choose|inn: Seq<RawNode>, x: RawNode| #[trigger] inner2(s, inn) && #[trigger] w2(s, inn, x) && o == seq![x];
    assert(s.subrange(0, len) =~= s);
    let (m, q) = lemma_t_mid(st, cn, s, 0, len, inn);
    assert(inn.subrange(0, q) == nothing::<RawNode>()(s.subrange(0, m)));
    assert(inn.subrange(0, q).len() == 0);
    assert(inn =~= inn.subrange(q, inn.len() as int));
    assert(cn(s.subrange(m, len), inn));
    let rest = choose|o2: Seq<Seq<u32>>| #[trigger] cg(s.subrange(m, len), o2) && psrel()(s.subrange(m, len), inn, o2);
    let a = choose|a: int| 0 <= a <= s.len() && #[trigger] p_stag()(s.subrange(0, a)) && element_node(ctx, s.subrange(0, a), inn, x);
    lemma_node_prel(ctx, s.subrange(0, a), inn, x, rest);
    assert(rest.subrange(0, 0) =~= Seq::<Seq<u32>>::empty());
    assert(rest.subrange(0, rest.len() as int) =~= rest);
    assert(st2(s.subrange(0, m), rest.subrange(0, 0)));
    assert(cg(s.subrange(m, len), rest.subrange(0, rest.len() as int)));
    assert(tg2(s, rest));
}

/// The start tag, content and end tag of one element node.
#[verifier::spinoff_prover]
proof fn lemma_sim_stag(ctx: TreeCtx, cn: Traced<RawNode>, cg: Traced<Seq<u32>>)
    requires
        sim(cn, cg, psrel(), pall()),
    ensures
        sim(
            t_wrap(
                t_cat(t_lang(p_stag(), nothing::<RawNode>()), cn),
                |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                    exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
            ),
            t_cat(t_lang(p_stag(), nothing::<Seq<u32>>()), cg),
            psrel(),
            pall(),
        ),
{
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let st2 = t_lang(p_stag(), nothing::<Seq<u32>>());
    let inner2 = t_cat(st, cn);
    let tg2 = t_cat(st2, cg);
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] t_wrap(inner2, w2)(s, o) && pall()(o) implies exists|o2: Seq<Seq<u32>>|
        #[trigger] tg2(s, o2) && psrel()(s, o, o2) by {
        lemma_sim_stag_at(ctx, cn, cg, s, o);
    }
}

/// [39] at one level.
proof fn lemma_sim_element_with(ctx: TreeCtx, ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, el1: Traced<RawNode>, el2: Traced<Seq<u32>>)
    requires
        sim(ec1, ec2, psrel(), pall()),
        sim(el1, el2, psrel(), pall()),
    ensures
        sim(tree_element_with(ctx, ec1, el1), pi_element_with(ec2, el2), psrel(), pall()),
{
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    let b1 = t_lang(p_empty_elem_tag(), nothing::<Seq<u32>>());
    let et = t_lang(p_etag(), nothing::<RawNode>());
    let et2 = t_lang(p_etag(), nothing::<Seq<u32>>());
    let ct = tree_content_with(ec1, el1);
    let ct2 = pi_content_with(ec2, el2);
    lemma_psrel_ok();
    lemma_sim_content(ec1, ec2, el1, el2);
    lemma_sim_flat(et, p_etag());
    lemma_sim_cat(ct, et, ct2, et2, psrel(), pall());
    lemma_sim_stag(ctx, t_cat(ct, et), t_cat(ct2, et2));
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] t_wrap(a1, w1)(s, o) && pall()(o) implies exists|o2: Seq<Seq<u32>>|
        #[trigger] b1(s, o2) && psrel()(s, o, o2) by {
        lemma_empty_node_prel(ctx, s, o);
        assert(b1(s, Seq::empty()));
    }
    lemma_sim_alt(
        t_wrap(a1, w1),
        t_wrap(
            t_cat(t_lang(p_stag(), nothing::<RawNode>()), t_cat(ct, et)),
            |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
        ),
        b1,
        t_cat(t_lang(p_stag(), nothing::<Seq<u32>>()), t_cat(ct2, et2)),
        psrel(),
        pall(),
    );
}

/// [39], nested at most `d` deep.
proof fn lemma_sim_element_at(ctx: TreeCtx, ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, d: nat)
    requires
        sim(ec1, ec2, psrel(), pall()),
    ensures
        sim(tree_element_at(ctx, ec1, d), pi_element_at(ec2, d), psrel(), pall()),
    decreases d,
{
    if d > 0 {
        lemma_sim_element_at(ctx, ec1, ec2, (d - 1) as nat);
        lemma_sim_element_with(ctx, ec1, ec2, tree_element_at(ctx, ec1, (d - 1) as nat), pi_element_at(ec2, (d - 1) as nat));
        assert(tree_element_at(ctx, ec1, d) == tree_element_with(ctx, ec1, tree_element_at(ctx, ec1, (d - 1) as nat)));
        assert(pi_element_at(ec2, d) == pi_element_with(ec2, pi_element_at(ec2, (d - 1) as nat)));
    }
}

/// The nodes a reference reads, through references nested at most `f` deep, have PIs that agree,
/// at the same fuel.
pub proof fn lemma_psim_refs(ctx: TreeCtx, f: nat)
    ensures
        psim(nodes_at(ctx, f), pis_at(ctx.x, f)),
    decreases f,
{
    if f > 0 {
        let in1 = nodes_at(ctx, (f - 1) as nat);
        let in2 = pis_at(ctx.x, (f - 1) as nat);
        let ec1 = ref_nodes(in1);
        let ec2 = ref_pis(in2);
        lemma_psim_refs(ctx, (f - 1) as nat);
        lemma_sim_ref(in1, in2);
        assert(nodes_at(ctx, f) == nodes_with(ctx, in1));
        assert(pis_at(ctx.x, f) == pis_with(ctx.x, in2));
        assert forall|n: Seq<u32>, ns: Seq<RawNode>| #[trigger] nodes_at(ctx, f)(n, ns) implies exists|ps: Seq<Seq<u32>>|
            #[trigger] pis_at(ctx.x, f)(n, ps) && prel()(ns, ps) by {
            if exists|r: Seq<u32>| rt_of(ctx.x, n, r) {
                let r = choose|r: Seq<u32>| rt_of(ctx.x, n, r) && tree_content_t(ctx, ec1)(r, ns);
                let d = choose|d: nat| #[trigger] tree_content_with(ec1, tree_element_at(ctx, ec1, d))(r, ns);
                lemma_sim_element_at(ctx, ec1, ec2, d);
                lemma_sim_content(ec1, ec2, tree_element_at(ctx, ec1, d), pi_element_at(ec2, d));
                let ps = choose|ps: Seq<Seq<u32>>| #[trigger] pi_content_with(ec2, pi_element_at(ec2, d))(r, ps) && psrel()(r, ns, ps);
                assert(pi_content_t(ec2)(r, ps));
                assert(pis_with(ctx.x, in2)(n, ps));
            } else {
                let e: Seq<Seq<u32>> = Seq::empty();
                assert(ns =~= seq![ns[0]]);
                lemma_pv_leaf(ns[0]);
                assert(pis_with(ctx.x, in2)(n, e));
            }
        }
    }
}

// --- The document element ---------------------------------------------------------------------------------

/// `ps` is a reading of the PIs of the document element `t[i..j]` (XML 1.0 (Fifth Edition) §3,
/// production [39]) of the document `t` at its split `x0`, `i`, `j` (§2.8, production [22], the
/// split of `expansion::doc_split_raw`), through references nested at most `f` deep. Opaque:
/// unfolding the split loops the solver; reveal it where its parts are needed.
///
/// A reading is not evidence of a tree: it reads any [66] `CharRef` by its syntax, while the tree
/// takes only references to legal characters (ledger 0030), so `<r>&#0;</r>` has a reading and no
/// tree. `lemma_tree_pis` relates the two only for a document that has a tree.
#[verifier::opaque]
pub open spec fn pis_read(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, f: nat, ps: Seq<Seq<u32>>) -> bool {
    &&& crate::expansion::doc_split_raw(t, x0, i, j)
    &&& pi_element_t(ref_pis(pis_at(crate::params::dtd_text(t, x0), f)))(t.subrange(i, j), ps)
}

/// **The tree's PI targets are `NCName`s exactly when the PIs of the content are**: for the tree
/// `e` of the document `s`, there is a reading of the PIs of its document element at some fuel,
/// and any reading of them, at the document's one split and any fuel, holds only `NCName` targets
/// exactly when `e` does (`namespaces::tree_pi_targets`).
#[verifier::spinoff_prover]
pub proof fn lemma_tree_pis(s: Seq<u32>, e: RawElement)
    requires
        doc_tree(s, e),
    ensures
        exists|x0: Seq<u32>, i: int, j: int, f: nat, ps: Seq<Seq<u32>>| #[trigger] pis_read(crate::normalize::le_norm(s), x0, i, j, f, ps),
        forall|x0: Seq<u32>, i: int, j: int, f: nat, ps: Seq<Seq<u32>>|
            #[trigger] pis_read(crate::normalize::le_norm(s), x0, i, j, f, ps) ==> (crate::namespaces::tree_pi_targets(e) == pis_ok(ps)),
{
    hide(pis_ok);
    hide(pv);
    hide(crate::namespaces::tree_pi_targets);
    hide(doc_tree);
    hide(tree_element_t);
    hide(pi_element_t);
    hide(pis_at);
    hide(nodes_at);
    hide(ref_pis);
    hide(p_element);
    hide(crate::params::dtd_read);
    hide(crate::params::dtd_text);
    let t = crate::normalize::le_norm(s);
    let (x0, i, j, f) = crate::interp::treenames::lemma_tree_split(s, e);
    let ps = lemma_pis_exist(tree_ctx(t, x0), f, t.subrange(i, j), seq![RawNode::Element(e)]);
    assert(tree_ctx(t, x0).x == crate::params::dtd_text(t, x0));
    reveal(pis_read);
    assert(pis_read(t, x0, i, j, f, ps));
    assert forall|x1: Seq<u32>, i1: int, j1: int, f1: nat, ps1: Seq<Seq<u32>>|
        #[trigger] pis_read(t, x1, i1, j1, f1, ps1) implies (crate::namespaces::tree_pi_targets(e) == pis_ok(ps1)) by {
        lemma_tree_pis_any(s, e, x0, i, j, f, x1, i1, j1, f1, ps1);
    }
}

/// One instance of the second half of `lemma_tree_pis`.
#[verifier::spinoff_prover]
proof fn lemma_tree_pis_any(
    s: Seq<u32>,
    e: RawElement,
    x0: Seq<u32>,
    i: int,
    j: int,
    f: nat,
    x1: Seq<u32>,
    i1: int,
    j1: int,
    f1: nat,
    ps1: Seq<Seq<u32>>,
)
    requires
        crate::expansion::doc_split_raw(crate::normalize::le_norm(s), x0, i, j),
        p_element()(crate::normalize::le_norm(s).subrange(i, j)),
        tree_element_t(tree_ctx(crate::normalize::le_norm(s), x0), ref_nodes(nodes_at(tree_ctx(crate::normalize::le_norm(s), x0), f)))(
            crate::normalize::le_norm(s).subrange(i, j),
            seq![RawNode::Element(e)],
        ),
        pis_read(crate::normalize::le_norm(s), x1, i1, j1, f1, ps1),
    ensures
        crate::namespaces::tree_pi_targets(e) == pis_ok(ps1),
{
    hide(pis_ok);
    hide(pv);
    hide(crate::namespaces::tree_pi_targets);
    hide(tree_element_t);
    hide(pi_element_t);
    reveal(pis_read);
    let t = crate::normalize::le_norm(s);
    let ctx = tree_ctx(t, x0);
    let ec2 = ref_pis(pis_at(crate::params::dtd_text(t, x1), f1));
    reveal(pi_element_t);
    let d1 = choose|d: nat| #[trigger] pi_element_at(ec2, d)(t.subrange(i1, j1), ps1);
    lemma_tl_pi_at(ec2, d1);
    crate::interp::split::lemma_doc_split_unique(t, x0, i, j, x1, i1, j1);
    lemma_pi_element_rel(ctx, f, f1, t.subrange(i, j), seq![RawNode::Element(e)], ps1);
    lemma_tree_pv(e);
}

/// The tree's PI targets, as `pv`.
proof fn lemma_tree_pv(e: RawElement)
    ensures
        crate::namespaces::tree_pi_targets(e) == pv(seq![RawNode::Element(e)]),
{
    crate::interp::namespaces::lemma_pi_elem(e);
    lemma_ser_one(RawNode::Element(e));
}

/// A trace of [39] as nodes gives one as PIs, at the same fuel, that agrees.
pub(crate) proof fn lemma_pis_exist(ctx: TreeCtx, f: nat, w: Seq<u32>, o1: Seq<RawNode>) -> (ps: Seq<Seq<u32>>)
    requires
        tree_element_t(ctx, ref_nodes(nodes_at(ctx, f)))(w, o1),
    ensures
        pi_element_t(ref_pis(pis_at(ctx.x, f)))(w, ps),
        prel()(o1, ps),
{
    lemma_psim_refs(ctx, f);
    lemma_sim_ref(nodes_at(ctx, f), pis_at(ctx.x, f));
    let d = choose|d: nat| #[trigger] tree_element_at(ctx, ref_nodes(nodes_at(ctx, f)), d)(w, o1);
    lemma_sim_element_at(ctx, ref_nodes(nodes_at(ctx, f)), ref_pis(pis_at(ctx.x, f)), d);
    let ps = choose|ps: Seq<Seq<u32>>| #[trigger] pi_element_at(ref_pis(pis_at(ctx.x, f)), d)(w, ps) && psrel()(w, o1, ps);
    assert(pi_element_t(ref_pis(pis_at(ctx.x, f)))(w, ps));
    ps
}

} // verus!
