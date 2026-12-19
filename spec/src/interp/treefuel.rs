//! The fuel bound of the tree's references (decision 0012, PR 4b.4c, part 1): a document's tree is
//! read with references nested at most `L` deep, where `L` counts the names that can read nodes.
//!
//! Whether a string has a trace depends on its references only through which names read *some*
//! nodes (`t_dsub`, `lemma_ec_dsub`). So the names that read nodes at fuel `f`, `ndom(ctx, f)`,
//! grow with `f` and each step depends only on the one before (`lemma_ndom_step`): once two steps
//! agree, all later ones do. They lie in a finite set of size `L` (the names with a replacement
//! text and the predefined ones), so they stop growing by `L` (`lemma_ndom_bound`), and a tree read
//! at any fuel is read at `L` (`lemma_tree_at_bound`).

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::element::p_element;
#[cfg(verus_only)]
use crate::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::entities::{ge_declared_in, predefined_entity};
#[cfg(verus_only)]
use crate::expansion::char_of_ref;
#[cfg(verus_only)]
use crate::expansion::doc_split_raw;
#[cfg(verus_only)]
use crate::expansion::{nothing, ref_name, reference_t, rt_of};
#[cfg(verus_only)]
use crate::grammar::class;
#[cfg(verus_only)]
use crate::grammar::str;
use crate::interp::build::EventX;
#[cfg(verus_only)]
use crate::interp::build::elf;
#[cfg(verus_only)]
use crate::interp::build::evs;
#[cfg(verus_only)]
use crate::interp::content::ser_node;
#[cfg(verus_only)]
use crate::interp::doctree::doc_tree_l;
use crate::interp::doctree::doc_tree_parts;
#[cfg(verus_only)]
use crate::interp::doctree::{
    lemma_nodes_mono, lemma_tree_is_element, lemma_tree_node, lemma_tree_one,
};
use crate::interp::entities::{dtd_text_of, internal_entities_of, is_doc_standalone};
#[cfg(verus_only)]
use crate::interp::normalize::att_value_norm_l;
use crate::interp::normalize::le_norm_of;
#[cfg(verus_only)]
use crate::interp::normalize::lemma_att_value_norm_unique;
#[cfg(verus_only)]
use crate::interp::params::roots_ok;
use crate::interp::params::{ReadX, dtd_roots_x};
use crate::interp::split::document_split;
#[cfg(verus_only)]
use crate::interp::split::lemma_doc_split_unique;
#[cfg(verus_only)]
use crate::interp::traced::t_sub;
#[cfg(verus_only)]
use crate::interp::treel::{att_x, ecl, fa_ok, lemma_element_sup, lemma_nodes_sup};
#[cfg(verus_only)]
use crate::normalize::le_norm;
#[cfg(verus_only)]
use crate::normalize::{att_char, att_item, att_value_norm, norm_at, norm_leaf, norm_with};
#[cfg(verus_only)]
use crate::params::dtd_roots;
#[cfg(verus_only)]
use crate::references::p_char_ref;
#[cfg(verus_only)]
use crate::traced::*;
#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- Traces that exist, whatever they emit -------------------------------------------------------

/// Every string `a` traces, `b` traces too, perhaps to another trace.
pub open spec fn t_dsub<A>(a: Traced<A>, b: Traced<A>) -> bool {
    forall|s: Seq<u32>, o: Seq<A>| #[trigger] a(s, o) ==> exists|o2: Seq<A>| #[trigger] b(s, o2)
}

pub proof fn lemma_t_dsub_refl<A>(a: Traced<A>)
    ensures
        t_dsub(a, a),
{
    assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] a(s, o) implies exists|o2: Seq<A>| #[trigger] a(s, o2) by {}
}

pub proof fn lemma_t_dsub_alt<A>(a1: Traced<A>, b1: Traced<A>, a2: Traced<A>, b2: Traced<A>)
    requires
        t_dsub(a1, a2),
        t_dsub(b1, b2),
    ensures
        t_dsub(t_alt(a1, b1), t_alt(a2, b2)),
{
    assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] t_alt(a1, b1)(s, o) implies exists|o2: Seq<A>| #[trigger] t_alt(a2, b2)(s, o2) by {
        if a1(s, o) {
            let o2 = choose|o2: Seq<A>| #[trigger] a2(s, o2);
            assert(t_alt(a2, b2)(s, o2));
        } else {
            let o2 = choose|o2: Seq<A>| #[trigger] b2(s, o2);
            assert(t_alt(a2, b2)(s, o2));
        }
    }
}

pub proof fn lemma_t_dsub_cat<A>(a1: Traced<A>, b1: Traced<A>, a2: Traced<A>, b2: Traced<A>)
    requires
        t_dsub(a1, a2),
        t_dsub(b1, b2),
    ensures
        t_dsub(t_cat(a1, b1), t_cat(a2, b2)),
{
    assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] t_cat(a1, b1)(s, o) implies exists|o2: Seq<A>| #[trigger] t_cat(a2, b2)(s, o2) by {
        let (i, j) = choose|i: int, j: int|
            0 <= i <= s.len() && 0 <= j <= o.len() && a1(s.subrange(0, i), o.subrange(0, j)) && b1(
                s.subrange(i, s.len() as int),
                o.subrange(j, o.len() as int),
            );
        let s1 = s.subrange(0, i);
        let s2 = s.subrange(i, s.len() as int);
        assert(a1(s1, o.subrange(0, j)));
        assert(b1(s2, o.subrange(j, o.len() as int)));
        let p1 = choose|p: Seq<A>| #[trigger] a2(s1, p);
        let p2 = choose|p: Seq<A>| #[trigger] b2(s2, p);
        let o2 = p1 + p2;
        assert(o2.subrange(0, p1.len() as int) =~= p1);
        assert(o2.subrange(p1.len() as int, o2.len() as int) =~= p2);
        assert(t_cat(a2, b2)(s, o2));
    }
}

pub proof fn lemma_t_dsub_opt<A>(a1: Traced<A>, a2: Traced<A>)
    requires
        t_dsub(a1, a2),
    ensures
        t_dsub(t_opt(a1), t_opt(a2)),
{
    assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] t_opt(a1)(s, o) implies exists|o2: Seq<A>| #[trigger] t_opt(a2)(s, o2) by {
        if a1(s, o) {
            let o2 = choose|o2: Seq<A>| #[trigger] a2(s, o2);
            assert(t_opt(a2)(s, o2));
        } else {
            assert(t_opt(a2)(s, o));
        }
    }
}

proof fn lemma_t_dsub_in_star<A>(a1: Traced<A>, a2: Traced<A>, s: Seq<u32>, o: Seq<A>) -> (o2: Seq<A>)
    requires
        t_dsub(a1, a2),
        in_t_star(a1, s, o),
    ensures
        in_t_star(a2, s, o2),
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        let (i, j) = choose|i: int, j: int|
            1 <= i <= s.len() && 0 <= j <= o.len() && #[trigger] a1(s.subrange(0, i), o.subrange(0, j))
                && in_t_star(a1, s.subrange(i, s.len() as int), o.subrange(j, o.len() as int));
        let s1 = s.subrange(0, i);
        let rest = lemma_t_dsub_in_star(a1, a2, s.subrange(i, s.len() as int), o.subrange(j, o.len() as int));
        let p1 = choose|p: Seq<A>| #[trigger] a2(s1, p);
        let o2 = p1 + rest;
        assert(o2.subrange(0, p1.len() as int) =~= p1);
        assert(o2.subrange(p1.len() as int, o2.len() as int) =~= rest);
        assert(a2(s.subrange(0, i), o2.subrange(0, p1.len() as int)));
        o2
    }
}

pub proof fn lemma_t_dsub_star<A>(a1: Traced<A>, a2: Traced<A>)
    requires
        t_dsub(a1, a2),
    ensures
        t_dsub(t_star(a1), t_star(a2)),
{
    assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] t_star(a1)(s, o) implies exists|o2: Seq<A>| #[trigger] t_star(a2)(s, o2) by {
        let o2 = lemma_t_dsub_in_star(a1, a2, s, o);
        assert(t_star(a2)(s, o2));
    }
}

/// The wrapper `w` relates the string `s` with the inner trace `i` to some item.
pub open spec fn w_has<A>(w: spec_fn(Seq<u32>, Seq<A>, A) -> bool, s: Seq<u32>, i: Seq<A>) -> bool {
    exists|x: A| #[trigger] w(s, i, x)
}

/// The wrapper `w` relates a string to some item, whatever the inner trace.
pub open spec fn w_any<A>(w: spec_fn(Seq<u32>, Seq<A>, A) -> bool) -> bool {
    forall|s: Seq<u32>, i1: Seq<A>, i2: Seq<A>| #![trigger w_has(w, s, i1), w_has(w, s, i2)] w_has(w, s, i1) ==> w_has(w, s, i2)
}

pub proof fn lemma_t_dsub_wrap<A>(a1: Traced<A>, a2: Traced<A>, w: spec_fn(Seq<u32>, Seq<A>, A) -> bool)
    requires
        t_dsub(a1, a2),
        w_any(w),
    ensures
        t_dsub(t_wrap(a1, w), t_wrap(a2, w)),
{
    assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] t_wrap(a1, w)(s, o) implies exists|o2: Seq<A>| #[trigger] t_wrap(a2, w)(s, o2) by {
        let (inner, x) = choose|inner: Seq<A>, x: A| #[trigger] a1(s, inner) && #[trigger] w(s, inner, x) && o == seq![x];
        let i2 = choose|p: Seq<A>| #[trigger] a2(s, p);
        assert(w_has(w, s, inner));
        assert(w_has(w, s, i2));
        let x2 = choose|x2: A| #[trigger] w(s, i2, x2);
        assert(t_wrap(a2, w)(s, seq![x2]));
    }
}

// --- The tree grammar keeps its strings when the references keep theirs --------------------------

/// The two element wrappers accept any content.
proof fn lemma_element_wrappers(ctx: TreeCtx)
    ensures
        w_any(|s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x)),
        w_any(
            |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
        ),
{
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    assert forall|s: Seq<u32>, i1: Seq<RawNode>, i2: Seq<RawNode>| #![trigger w_has(w1, s, i1), w_has(w1, s, i2)] w_has(w1, s, i1) implies w_has(
        w1,
        s,
        i2,
    ) by {
        let x = choose|x: RawNode| #[trigger] w1(s, i1, x);
        let e = choose|e: RawElement|
            #![trigger tag_attributes(ctx, s, e.name, e.attributes)]
            x == RawNode::Element(e) && tag_attributes(ctx, s, e.name, e.attributes) && e.children == merge_text(i1);
        let e2 = RawElement { name: e.name, attributes: e.attributes, children: merge_text(i2) };
        assert(tag_attributes(ctx, s, e2.name, e2.attributes));
        assert(element_node(ctx, s, i2, RawNode::Element(e2)));
        assert(w1(s, i2, RawNode::Element(e2)));
    }
    assert forall|s: Seq<u32>, i1: Seq<RawNode>, i2: Seq<RawNode>| #![trigger w_has(w2, s, i1), w_has(w2, s, i2)] w_has(w2, s, i1) implies w_has(
        w2,
        s,
        i2,
    ) by {
        let x = choose|x: RawNode| #[trigger] w2(s, i1, x);
        let i = choose|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), i1, x);
        let tag = s.subrange(0, i);
        let e = choose|e: RawElement|
            #![trigger tag_attributes(ctx, tag, e.name, e.attributes)]
            x == RawNode::Element(e) && tag_attributes(ctx, tag, e.name, e.attributes) && e.children == merge_text(i1);
        let e2 = RawElement { name: e.name, attributes: e.attributes, children: merge_text(i2) };
        assert(tag_attributes(ctx, tag, e2.name, e2.attributes));
        assert(element_node(ctx, tag, i2, RawNode::Element(e2)));
        assert(w2(s, i2, RawNode::Element(e2)));
    }
}

/// One level of [39] and [43], with references that keep their strings.
proof fn lemma_with_ec_dsub(ctx: TreeCtx, ec1: Traced<RawNode>, ec2: Traced<RawNode>, el1: Traced<RawNode>, el2: Traced<RawNode>)
    requires
        t_dsub(ec1, ec2),
        t_dsub(el1, el2),
    ensures
        t_dsub(tree_content_with(ec1, el1), tree_content_with(ec2, el2)),
        t_dsub(tree_element_with(ctx, ec1, el1), tree_element_with(ctx, ec2, el2)),
{
    let cd = t_opt(t_lang(p_char_data(), text_leaf()));
    let cr = crate::interp::treel::char_leaf_l();
    lemma_t_dsub_refl(cr);
    lemma_t_dsub_alt(ec1, cr, ec2, cr);
    let leaves = t_alt(t_lang(p_cd_sect(), cdata_leaf()), t_alt(pi_leaf(), t_lang(p_comment(), comment_leaf())));
    lemma_t_dsub_refl(leaves);
    lemma_t_dsub_alt(t_alt(ec1, cr), leaves, t_alt(ec2, cr), leaves);
    let r1 = t_alt(t_alt(ec1, cr), leaves);
    let r2 = t_alt(t_alt(ec2, cr), leaves);
    lemma_t_dsub_alt(el1, r1, el2, r2);
    lemma_t_dsub_refl(cd);
    lemma_t_dsub_cat(t_alt(el1, r1), cd, t_alt(el2, r2), cd);
    lemma_t_dsub_star(t_cat(t_alt(el1, r1), cd), t_cat(t_alt(el2, r2), cd));
    lemma_t_dsub_cat(cd, t_star(t_cat(t_alt(el1, r1), cd)), cd, t_star(t_cat(t_alt(el2, r2), cd)));
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let et = t_lang(p_etag(), nothing::<RawNode>());
    lemma_t_dsub_refl(st);
    lemma_t_dsub_refl(et);
    lemma_t_dsub_cat(tree_content_with(ec1, el1), et, tree_content_with(ec2, el2), et);
    lemma_t_dsub_cat(st, t_cat(tree_content_with(ec1, el1), et), st, t_cat(tree_content_with(ec2, el2), et));
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    lemma_element_wrappers(ctx);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    lemma_t_dsub_refl(a1);
    lemma_t_dsub_wrap(a1, a1, w1);
    lemma_t_dsub_wrap(t_cat(st, t_cat(tree_content_with(ec1, el1), et)), t_cat(st, t_cat(tree_content_with(ec2, el2), et)), w2);
    lemma_t_dsub_alt(
        t_wrap(a1, w1),
        t_wrap(t_cat(st, t_cat(tree_content_with(ec1, el1), et)), w2),
        t_wrap(a1, w1),
        t_wrap(t_cat(st, t_cat(tree_content_with(ec2, el2), et)), w2),
    );
}

/// [39] and [43], at each depth, with references that keep their strings.
pub proof fn lemma_ec_dsub(ctx: TreeCtx, ec1: Traced<RawNode>, ec2: Traced<RawNode>, d: nat)
    requires
        t_dsub(ec1, ec2),
    ensures
        t_dsub(tree_element_at(ctx, ec1, d), tree_element_at(ctx, ec2, d)),
        t_dsub(tree_content_with(ec1, tree_element_at(ctx, ec1, d)), tree_content_with(ec2, tree_element_at(ctx, ec2, d))),
    decreases d,
{
    if d > 0 {
        let d1 = (d - 1) as nat;
        lemma_ec_dsub(ctx, ec1, ec2, d1);
        lemma_with_ec_dsub(ctx, ec1, ec2, tree_element_at(ctx, ec1, d1), tree_element_at(ctx, ec2, d1));
        assert(tree_element_at(ctx, ec1, d) == tree_element_with(ctx, ec1, tree_element_at(ctx, ec1, d1)));
        assert(tree_element_at(ctx, ec2, d) == tree_element_with(ctx, ec2, tree_element_at(ctx, ec2, d1)));
    } else {
        assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] tree_element_at(ctx, ec1, d)(s, o) implies exists|o2: Seq<RawNode>|
            #[trigger] tree_element_at(ctx, ec2, d)(s, o2) by {}
    }
    lemma_with_ec_dsub(ctx, ec1, ec2, tree_element_at(ctx, ec1, d), tree_element_at(ctx, ec2, d));
}

// --- The names that read nodes ---------------------------------------------------------------------

/// The name `n` reads some nodes through references nested at most `f` deep.
pub open spec fn in_ndom(ctx: TreeCtx, f: nat, n: Seq<u32>) -> bool {
    exists|ns: Seq<RawNode>| #[trigger] nodes_at(ctx, f)(n, ns)
}

/// Every name that reads nodes at `f1` reads nodes at `f2`.
pub open spec fn nsub(ctx: TreeCtx, f1: nat, f2: nat) -> bool {
    forall|n: Seq<u32>| #[trigger] in_ndom(ctx, f1, n) ==> in_ndom(ctx, f2, n)
}

/// The names that can read nodes at all: those with a replacement text, and the predefined ones the
/// DTD does not declare (`tree::nodes_with`).
pub open spec fn can_read(ctx: TreeCtx, n: Seq<u32>) -> bool {
    can_norm(ctx.x, n)
}

/// References whose names read nodes keep their strings.
proof fn lemma_ref_dsub(ctx: TreeCtx, f1: nat, f2: nat)
    requires
        nsub(ctx, f1, f2),
    ensures
        t_dsub(ref_nodes(nodes_at(ctx, f1)), ref_nodes(nodes_at(ctx, f2))),
{
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] ref_nodes(nodes_at(ctx, f1))(s, o) implies exists|o2: Seq<RawNode>|
        #[trigger] ref_nodes(nodes_at(ctx, f2))(s, o2) by {
        let n = ref_name(s);
        assert(nodes_at(ctx, f1)(n, o));
        assert(in_ndom(ctx, f1, n));
        assert(in_ndom(ctx, f2, n));
        let o2 = choose|o2: Seq<RawNode>| #[trigger] nodes_at(ctx, f2)(n, o2);
        assert(ref_nodes(nodes_at(ctx, f2))(s, o2));
    }
}

/// One more level keeps the inclusion: the names that read nodes at `g + 1` depend only on those at
/// `g`.
pub proof fn lemma_ndom_step(ctx: TreeCtx, g1: nat, g2: nat)
    requires
        nsub(ctx, g1, g2),
    ensures
        nsub(ctx, g1 + 1, g2 + 1),
{
    lemma_ref_dsub(ctx, g1, g2);
    let ec1 = ref_nodes(nodes_at(ctx, g1));
    let ec2 = ref_nodes(nodes_at(ctx, g2));
    assert(nodes_at(ctx, g1 + 1) == nodes_with(ctx, nodes_at(ctx, g1)));
    assert(nodes_at(ctx, g2 + 1) == nodes_with(ctx, nodes_at(ctx, g2)));
    assert forall|n: Seq<u32>| #[trigger] in_ndom(ctx, g1 + 1, n) implies in_ndom(ctx, g2 + 1, n) by {
        let ns = choose|ns: Seq<RawNode>| #[trigger] nodes_at(ctx, g1 + 1)(n, ns);
        if exists|r: Seq<u32>| rt_of(ctx.x, n, r) {
            let r = choose|r: Seq<u32>| rt_of(ctx.x, n, r) && tree_content_t(ctx, ec1)(r, ns);
            let d = choose|d: nat| #[trigger] tree_content_with(ec1, tree_element_at(ctx, ec1, d))(r, ns);
            lemma_ec_dsub(ctx, ec1, ec2, d);
            let ns2 = choose|ns2: Seq<RawNode>| #[trigger] tree_content_with(ec2, tree_element_at(ctx, ec2, d))(r, ns2);
            assert(tree_content_t(ctx, ec2)(r, ns2));
            assert(nodes_at(ctx, g2 + 1)(n, ns2));
        } else {
            assert(nodes_at(ctx, g2 + 1)(n, ns));
        }
    }
}

/// The names that read nodes can read nodes.
proof fn lemma_ndom_can_read(ctx: TreeCtx, f: nat)
    ensures
        forall|n: Seq<u32>| #[trigger] in_ndom(ctx, f, n) ==> can_read(ctx, n),
{
    assert forall|n: Seq<u32>| #[trigger] in_ndom(ctx, f, n) implies can_read(ctx, n) by {
        let ns = choose|ns: Seq<RawNode>| #[trigger] nodes_at(ctx, f)(n, ns);
        assert(f > 0);
        assert(nodes_at(ctx, f) == nodes_with(ctx, nodes_at(ctx, (f - 1) as nat)));
    }
}

/// More fuel, more names.
proof fn lemma_ndom_mono(ctx: TreeCtx, f1: nat, f2: nat)
    requires
        f1 <= f2,
    ensures
        nsub(ctx, f1, f2),
{
    lemma_nodes_mono(ctx, f1, f2);
    assert forall|n: Seq<u32>| #[trigger] in_ndom(ctx, f1, n) implies in_ndom(ctx, f2, n) by {
        let ns = choose|ns: Seq<RawNode>| #[trigger] nodes_at(ctx, f1)(n, ns);
        assert(nodes_at(ctx, f2)(n, ns));
    }
}

/// Once a step adds no name, no later step does.
proof fn lemma_ndom_stable(ctx: TreeCtx, g: nat, h: nat)
    requires
        nsub(ctx, g + 1, g),
        g <= h,
    ensures
        nsub(ctx, h, g),
    decreases h - g,
{
    if h > g {
        let hm = (h - 1) as nat;
        lemma_ndom_stable(ctx, g, hm);
        // ndom(hm) is in ndom(g), so ndom(h) is in ndom(g + 1), which is in ndom(g).
        lemma_ndom_step(ctx, hm, g);
        assert forall|n: Seq<u32>| #[trigger] in_ndom(ctx, h, n) implies in_ndom(ctx, g, n) by {
            assert(in_ndom(ctx, hm + 1, n));
            assert(in_ndom(ctx, g + 1, n));
        }
    }
}

/// `all` lists every name that can read nodes.
pub open spec fn covers(ctx: TreeCtx, all: Seq<Seq<u32>>) -> bool {
    forall|n: Seq<u32>| #[trigger] can_read(ctx, n) ==> all.contains(n)
}

/// The names of `all` that read nodes at `f`: all of them that do, when `all` covers them.
pub open spec fn dset(ctx: TreeCtx, all: Seq<Seq<u32>>, f: nat) -> Set<Seq<u32>> {
    all.to_set().filter(|n: Seq<u32>| in_ndom(ctx, f, n))
}

/// Either a step before `g` added no name, or the first `g` steps found at least `g` names.
proof fn lemma_ndom_grows(ctx: TreeCtx, all: Seq<Seq<u32>>, g: nat)
    requires
        covers(ctx, all),
    ensures
        (exists|k: nat| k < g && #[trigger] nsub(ctx, k + 1, k)) || dset(ctx, all, g).len() >= g,
    decreases g,
{
    broadcast use vstd::set::lemma_set_filter, vstd::set::lemma_set_remove_len, vstd::seq_lib::group_seq_lib_default;
    if g > 0 {
        let gm = (g - 1) as nat;
        lemma_ndom_grows(ctx, all, gm);
        if !(exists|k: nat| k < g && #[trigger] nsub(ctx, k + 1, k)) {
            assert(!nsub(ctx, gm + 1, gm));
            lemma_ndom_mono(ctx, gm, g);
            lemma_ndom_can_read(ctx, g);
            let e = choose|e: Seq<u32>| #[trigger] in_ndom(ctx, gm + 1, e) && !in_ndom(ctx, gm, e);
            assert(can_read(ctx, e));
            assert(dset(ctx, all, g).contains(e));
            assert(dset(ctx, all, gm).subset_of(dset(ctx, all, g).remove(e)));
            vstd::set_lib::lemma_len_subset(dset(ctx, all, gm), dset(ctx, all, g).remove(e));
        }
    }
}

/// **The fuel bound**: every name that reads nodes at some fuel reads nodes at `all.len()`, when
/// `all` lists every name that can read nodes.
pub proof fn lemma_ndom_bound(ctx: TreeCtx, all: Seq<Seq<u32>>, f: nat)
    requires
        covers(ctx, all),
    ensures
        nsub(ctx, f, all.len()),
{
    broadcast use vstd::set::lemma_set_filter, vstd::seq_lib::group_seq_lib_default;
    let l = all.len();
    lemma_ndom_grows(ctx, all, l + 1);
    all.lemma_cardinality_of_set();
    assert(dset(ctx, all, l + 1).subset_of(all.to_set()));
    vstd::set_lib::lemma_len_subset(dset(ctx, all, l + 1), all.to_set());
    let k = choose|k: nat| k < l + 1 && #[trigger] nsub(ctx, k + 1, k);
    if f <= l {
        lemma_ndom_mono(ctx, f, l);
    } else {
        lemma_ndom_stable(ctx, k, f);
        lemma_ndom_mono(ctx, k, l);
        assert forall|n: Seq<u32>| #[trigger] in_ndom(ctx, f, n) implies in_ndom(ctx, l, n) by {
            assert(in_ndom(ctx, k, n));
        }
    }
}

// --- The document's tree -----------------------------------------------------------------------------

/// **A document's tree is read at the fuel bound** `all.len()`, when `all` lists every name that can
/// read nodes over its DTD as read (decision 0012, PR 4b.4c, part 1).
pub proof fn lemma_tree_at_bound(s: Seq<u32>, e: RawElement, x0: Seq<u32>, i: int, j: int, all: Seq<Seq<u32>>)
    requires
        doc_tree(s, e),
        doc_split_raw(le_norm(s), x0, i, j),
        p_element()(le_norm(s).subrange(i, j)),
        covers(tree_ctx(le_norm(s), x0), all),
    ensures
        tree_element_t(tree_ctx(le_norm(s), x0), ref_nodes(nodes_at(tree_ctx(le_norm(s), x0), all.len())))(
            le_norm(s).subrange(i, j),
            seq![RawNode::Element(e)],
        ),
{
    let t = le_norm(s);
    let (x1, i1, j1, f) = choose|x1: Seq<u32>, i1: int, j1: int, f: nat|
        #![trigger doc_split_raw(t, x1, i1, j1), nodes_at(tree_ctx(t, x1), f)]
        doc_split_raw(t, x1, i1, j1) && tree_element_t(tree_ctx(t, x1), ref_nodes(nodes_at(tree_ctx(t, x1), f)))(
            t.subrange(i1, j1),
            seq![RawNode::Element(e)],
        );
    let ctx = tree_ctx(t, x0);
    let w = t.subrange(i, j);
    let d = lemma_tree_is_element(tree_ctx(t, x1), f, t.subrange(i1, j1), seq![RawNode::Element(e)]);
    lemma_doc_split_unique(t, x0, i, j, x1, i1, j1);
    let l = all.len();
    let ec1 = ref_nodes(nodes_at(ctx, f));
    let ec2 = ref_nodes(nodes_at(ctx, l));
    lemma_ndom_bound(ctx, all, f);
    lemma_ref_dsub(ctx, f, l);
    lemma_ec_dsub(ctx, ec1, ec2, d);
    let o2 = choose|o2: Seq<RawNode>| #[trigger] tree_element_at(ctx, ec2, d)(w, o2);
    lemma_tree_node(ctx, ec2, d, w, o2);
    assert(o2 =~= seq![o2[0]]);
    lemma_tree_one(ctx, w, f, d, RawNode::Element(e), l, d, o2[0]);
    assert(tree_element_at(ctx, ec2, d)(w, seq![RawNode::Element(e)]));
}

// --- Attribute values (decision 0012, PR 4b.4c, part 2) ----------------------------------------------
//
// The same argument for the texts of references in attribute values (`normalize::norm_at`), over
// any declarations `x`.

/// The name `n` has a normalized text through references nested at most `f` deep, over `x`.
pub open spec fn in_tdom(x: Seq<u32>, f: nat, n: Seq<u32>) -> bool {
    exists|t: Seq<u32>| #[trigger] norm_at(x, f)(n, t)
}

/// Every name with a text at `f1` has one at `f2`.
pub open spec fn tsub(x: Seq<u32>, f1: nat, f2: nat) -> bool {
    forall|n: Seq<u32>| #[trigger] in_tdom(x, f1, n) ==> in_tdom(x, f2, n)
}

/// The names that can have a text over `x`: those with a replacement text, and the predefined ones
/// `x` does not declare (`normalize::norm_with`).
pub open spec fn can_norm(x: Seq<u32>, n: Seq<u32>) -> bool {
    (exists|r: Seq<u32>| rt_of(x, n, r)) || (predefined_entity(n) && !ge_declared_in(x, n))
}

/// `all` lists every name that can have a text over `x`.
pub open spec fn covers_x(x: Seq<u32>, all: Seq<Seq<u32>>) -> bool {
    forall|n: Seq<u32>| #[trigger] can_norm(x, n) ==> all.contains(n)
}

/// The text of an attribute value keeps its string when its references keep theirs.
proof fn lemma_att_text_dsub(x: Seq<u32>, f1: nat, f2: nat)
    requires
        tsub(x, f1, f2),
    ensures
        t_dsub(
            t_star(att_item(norm_at(x, f1))),
            t_star(att_item(norm_at(x, f2))),
        ),
{
    let e1 = norm_leaf(norm_at(x, f1));
    let e2 = norm_leaf(norm_at(x, f2));
    assert forall|s: Seq<u32>, o: Seq<u32>| #[trigger] e1(s, o) implies exists|o2: Seq<u32>| #[trigger] e2(s, o2) by {
        let n = ref_name(s);
        assert(norm_at(x, f1)(n, o));
        assert(in_tdom(x, f1, n));
        let o2 = choose|o2: Seq<u32>| #[trigger] norm_at(x, f2)(n, o2);
        assert(e2(s, o2));
    }
    let ch = t_lang(class(crate::expansion::att_text_char()), att_char());
    let cr = t_lang(crate::expansion::legal_char_ref(), char_of_ref());
    lemma_t_dsub_refl(ch);
    lemma_t_dsub_refl(cr);
    lemma_t_dsub_alt(e1, cr, e2, cr);
    lemma_t_dsub_alt(ch, t_alt(e1, cr), ch, t_alt(e2, cr));
    lemma_t_dsub_star(att_item(norm_at(x, f1)), att_item(norm_at(x, f2)));
}

/// One more level keeps the inclusion.
proof fn lemma_tdom_step(x: Seq<u32>, g1: nat, g2: nat)
    requires
        tsub(x, g1, g2),
    ensures
        tsub(x, g1 + 1, g2 + 1),
{
    lemma_att_text_dsub(x, g1, g2);
    let a1 = t_star(att_item(norm_at(x, g1)));
    let a2 = t_star(att_item(norm_at(x, g2)));
    assert(norm_at(x, g1 + 1) == norm_with(x, norm_at(x, g1)));
    assert(norm_at(x, g2 + 1) == norm_with(x, norm_at(x, g2)));
    assert forall|n: Seq<u32>| #[trigger] in_tdom(x, g1 + 1, n) implies in_tdom(x, g2 + 1, n) by {
        let t = choose|t: Seq<u32>| #[trigger] norm_at(x, g1 + 1)(n, t);
        if exists|r: Seq<u32>| rt_of(x, n, r) {
            let r = choose|r: Seq<u32>| rt_of(x, n, r) && a1(r, t);
            let t2 = choose|t2: Seq<u32>| #[trigger] a2(r, t2);
            assert(norm_at(x, g2 + 1)(n, t2));
        } else {
            assert(norm_at(x, g2 + 1)(n, t));
        }
    }
}

proof fn lemma_tdom_can_norm(x: Seq<u32>, f: nat)
    ensures
        forall|n: Seq<u32>| #[trigger] in_tdom(x, f, n) ==> can_norm(x, n),
{
    assert forall|n: Seq<u32>| #[trigger] in_tdom(x, f, n) implies can_norm(x, n) by {
        assert(f > 0);
        assert(norm_at(x, f) == norm_with(x, norm_at(x, (f - 1) as nat)));
    }
}

/// More fuel, more texts.
pub(crate) proof fn lemma_norm_mono(x: Seq<u32>, f1: nat, f2: nat)
    requires
        f1 <= f2,
    ensures
        forall|n: Seq<u32>, t: Seq<u32>| #[trigger] norm_at(x, f1)(n, t) ==> norm_at(x, f2)(n, t),
    decreases f1,
{
    if f1 > 0 {
        let g1 = (f1 - 1) as nat;
        let g2 = (f2 - 1) as nat;
        lemma_norm_mono(x, g1, g2);
        let i1 = norm_at(x, g1);
        let i2 = norm_at(x, g2);
        assert(norm_at(x, f1) == norm_with(x, i1));
        assert(norm_at(x, f2) == norm_with(x, i2));
        assert(t_sub(norm_leaf(i1), norm_leaf(i2)));
        let ch = t_lang(class(crate::expansion::att_text_char()), att_char());
        let cr = t_lang(crate::expansion::legal_char_ref(), char_of_ref());
        assert(t_sub(ch, ch));
        assert(t_sub(cr, cr));
        crate::interp::traced::lemma_t_sub_alt(norm_leaf(i1), cr, norm_leaf(i2), cr);
        crate::interp::traced::lemma_t_sub_alt(ch, t_alt(norm_leaf(i1), cr), ch, t_alt(norm_leaf(i2), cr));
        crate::interp::traced::lemma_t_sub_star(att_item(i1), att_item(i2));
    }
}

proof fn lemma_tdom_mono(x: Seq<u32>, f1: nat, f2: nat)
    requires
        f1 <= f2,
    ensures
        tsub(x, f1, f2),
{
    lemma_norm_mono(x, f1, f2);
    assert forall|n: Seq<u32>| #[trigger] in_tdom(x, f1, n) implies in_tdom(x, f2, n) by {
        let t = choose|t: Seq<u32>| #[trigger] norm_at(x, f1)(n, t);
        assert(norm_at(x, f2)(n, t));
    }
}

proof fn lemma_tdom_stable(x: Seq<u32>, g: nat, h: nat)
    requires
        tsub(x, g + 1, g),
        g <= h,
    ensures
        tsub(x, h, g),
    decreases h - g,
{
    if h > g {
        let hm = (h - 1) as nat;
        lemma_tdom_stable(x, g, hm);
        lemma_tdom_step(x, hm, g);
        assert forall|n: Seq<u32>| #[trigger] in_tdom(x, h, n) implies in_tdom(x, g, n) by {
            assert(in_tdom(x, hm + 1, n));
            assert(in_tdom(x, g + 1, n));
        }
    }
}

pub open spec fn tset(x: Seq<u32>, all: Seq<Seq<u32>>, f: nat) -> Set<Seq<u32>> {
    all.to_set().filter(|n: Seq<u32>| in_tdom(x, f, n))
}

proof fn lemma_tdom_grows(x: Seq<u32>, all: Seq<Seq<u32>>, g: nat)
    requires
        covers_x(x, all),
    ensures
        (exists|k: nat| k < g && #[trigger] tsub(x, k + 1, k)) || tset(x, all, g).len() >= g,
    decreases g,
{
    broadcast use vstd::set::lemma_set_filter, vstd::set::lemma_set_remove_len, vstd::seq_lib::group_seq_lib_default;
    if g > 0 {
        let gm = (g - 1) as nat;
        lemma_tdom_grows(x, all, gm);
        if !(exists|k: nat| k < g && #[trigger] tsub(x, k + 1, k)) {
            assert(!tsub(x, gm + 1, gm));
            lemma_tdom_mono(x, gm, g);
            lemma_tdom_can_norm(x, g);
            let e = choose|e: Seq<u32>| #[trigger] in_tdom(x, gm + 1, e) && !in_tdom(x, gm, e);
            assert(can_norm(x, e));
            assert(tset(x, all, g).contains(e));
            assert(tset(x, all, gm).subset_of(tset(x, all, g).remove(e)));
            vstd::set_lib::lemma_len_subset(tset(x, all, gm), tset(x, all, g).remove(e));
        }
    }
}

/// **The fuel bound of attribute values**: every name with a text at some fuel has one at
/// `all.len()`.
pub proof fn lemma_tdom_bound(x: Seq<u32>, all: Seq<Seq<u32>>, f: nat)
    requires
        covers_x(x, all),
    ensures
        tsub(x, f, all.len()),
{
    broadcast use vstd::set::lemma_set_filter, vstd::seq_lib::group_seq_lib_default;
    let l = all.len();
    lemma_tdom_grows(x, all, l + 1);
    all.lemma_cardinality_of_set();
    assert(tset(x, all, l + 1).subset_of(all.to_set()));
    vstd::set_lib::lemma_len_subset(tset(x, all, l + 1), all.to_set());
    let k = choose|k: nat| k < l + 1 && #[trigger] tsub(x, k + 1, k);
    if f <= l {
        lemma_tdom_mono(x, f, l);
    } else {
        lemma_tdom_stable(x, k, f);
        lemma_tdom_mono(x, k, l);
        assert forall|n: Seq<u32>| #[trigger] in_tdom(x, f, n) implies in_tdom(x, l, n) by {
            assert(in_tdom(x, k, n));
        }
    }
}

/// **An attribute value is normalized at the fuel bound** `all.len()`, to the same value.
pub proof fn lemma_att_value_at_bound(x: Seq<u32>, all: Seq<Seq<u32>>, v: Seq<u32>, o: Seq<u32>)
    requires
        covers_x(x, all),
        att_value_norm(x, v, o),
    ensures
        t_star(att_item(norm_at(x, all.len())))(v.subrange(1, v.len() - 1), o),
{
    let u = v.subrange(1, v.len() - 1);
    let f = choose|f: nat| #![trigger norm_at(x, f)] t_star(att_item(norm_at(x, f)))(u, o);
    let l = all.len();
    lemma_tdom_bound(x, all, f);
    lemma_att_text_dsub(x, f, l);
    let a2 = t_star(att_item(norm_at(x, l)));
    let o2 = choose|o2: Seq<u32>| #[trigger] a2(u, o2);
    assert(att_value_norm(x, v, o2));
    lemma_att_value_norm_unique(x, v, o, o2);
}

// --- The builder finds the tree (decision 0012, PR 4b.4c) -----------------------------------------------

/// Every attribute value read over `x` at some fuel is read by the builder's scanner at `fa`, when a
/// list of at most `fa` names covers `x`.
pub proof fn lemma_att_value_builder(x: Seq<u32>, all: Seq<Seq<u32>>, fa: nat, v: Seq<u32>, u: Seq<u32>)
    requires
        covers_x(x, all),
        all.len() <= fa,
        att_value_norm(x, v, u),
    ensures
        att_value_norm_l(x, fa, v, u),
{
    let inside = v.subrange(1, v.len() - 1);
    lemma_att_value_at_bound(x, all, v, u);
    lemma_norm_mono(x, all.len(), fa);
    crate::interp::normalize::lemma_items_mono(norm_at(x, all.len()), norm_at(x, fa));
    assert(in_t_star(crate::interp::normalize::item_l(norm_at(x, all.len())), inside, u));
    assert(in_t_star(crate::interp::normalize::item_l(norm_at(x, fa)), inside, u));
    crate::interp::normalize::lemma_norm_nl(x, fa);
    crate::interp::normalize::lemma_items_mono(norm_at(x, fa), crate::interp::normalize::nl_at(x, fa));
}

/// The attribute values of the tree are the builder's at `fa`, when every set of declarations the
/// tree reads them over is covered by a list of at most `fa` names.
pub proof fn lemma_fa_ok(ctx: TreeCtx, fa: nat)
    requires
        forall|x: Seq<u32>| #[trigger] att_x(ctx, x) ==> exists|all: Seq<Seq<u32>>| covers_x(x, all) && all.len() <= fa,
    ensures
        fa_ok(ctx, fa),
{
    assert forall|x: Seq<u32>, v: Seq<u32>, u: Seq<u32>| #[trigger] att_value_norm(x, v, u) && att_x(ctx, x) implies att_value_norm_l(
        x,
        fa,
        v,
        u,
    ) by {
        let all = choose|all: Seq<Seq<u32>>| covers_x(x, all) && all.len() <= fa;
        lemma_att_value_builder(x, all, fa, v, u);
    }
}

/// **The builder grammar holds the document's tree** (decision 0012, PR 4b.4c): a document's raw
/// tree is `doc_tree_l` at the reference fuel `f` and the attribute fuel `fa`, when a list of at
/// most `f` names covers the names that can read nodes, and every set of declarations attribute
/// values are read over is covered by at most `fa` names.
pub proof fn lemma_doc_tree_complete(s: Seq<u32>, e: RawElement, x0: Seq<u32>, i: int, j: int, all: Seq<Seq<u32>>, f: nat, fa: nat)
    requires
        doc_tree(s, e),
        doc_split_raw(le_norm(s), x0, i, j),
        p_element()(le_norm(s).subrange(i, j)),
        covers(tree_ctx(le_norm(s), x0), all),
        all.len() <= f,
        forall|x: Seq<u32>| #[trigger] att_x(tree_ctx(le_norm(s), x0), x) ==> exists|al: Seq<Seq<u32>>| covers_x(x, al) && al.len() <= fa,
    ensures
        doc_tree_l(s, f, fa, e),
{
    let t = le_norm(s);
    let ctx = tree_ctx(t, x0);
    let w = t.subrange(i, j);
    let o = seq![RawNode::Element(e)];
    lemma_tree_at_bound(s, e, x0, i, j, all);
    let l = all.len();
    let d = choose|d: nat| #[trigger] tree_element_at(ctx, ref_nodes(nodes_at(ctx, l)), d)(w, o);
    lemma_nodes_mono(ctx, l, f);
    crate::interp::doctree::lemma_ec_sub(ctx, ref_nodes(nodes_at(ctx, l)), ref_nodes(nodes_at(ctx, f)), d);
    assert(tree_element_at(ctx, ref_nodes(nodes_at(ctx, f)), d)(w, o));
    lemma_fa_ok(ctx, fa);
    lemma_nodes_sup(ctx, fa, f);
    lemma_element_sup(ctx, fa, ref_nodes(nodes_at(ctx, f)), ecl(ctx, fa, f), d);
    assert(elf(ctx, fa, f, d)(w, o));
    assert(doc_split_raw(t, x0, i, j));
}

// --- The executable fuel bounds and the complete builder ---------------------------------------------

/// Executable: the number of names in a list that covers every name that can have a text over `x`
/// (`covers_x`): those with a replacement text (`entities::internal_entities_of`), and the five
/// predefined ones.
pub fn covering_len(x: &[u32]) -> (r: usize)
    ensures
        exists|al: Seq<Seq<u32>>| covers_x(x@, al) && al.len() == r,
        exists|rl: Seq<Seq<u32>>| crate::interp::tagfuel::rt_covered(x@, rl) && rl.len() + 1 <= r,
{
    let (mut names, _rts) = internal_entities_of(x);
    let ghost n0 = names@.len();
    let amp: Vec<u32> = vec![0x61, 0x6D, 0x70];
    let lt: Vec<u32> = vec![0x6C, 0x74];
    let gt: Vec<u32> = vec![0x67, 0x74];
    let apos: Vec<u32> = vec![0x61, 0x70, 0x6F, 0x73];
    let quot: Vec<u32> = vec![0x71, 0x75, 0x6F, 0x74];
    proof {
        reveal_strlit("amp");
        reveal_strlit("lt");
        reveal_strlit("gt");
        reveal_strlit("apos");
        reveal_strlit("quot");
        assert(amp@ =~= str("amp"));
        assert(lt@ =~= str("lt"));
        assert(gt@ =~= str("gt"));
        assert(apos@ =~= str("apos"));
        assert(quot@ =~= str("quot"));
    }
    let ghost old_names = names@;
    names.push(amp);
    names.push(lt);
    names.push(gt);
    names.push(apos);
    names.push(quot);
    let ghost al = names@.map_values(|v: Vec<u32>| v@);
    proof {
        assert forall|n: Seq<u32>| #[trigger] can_norm(x@, n) implies al.contains(n) by {
            if exists|r: Seq<u32>| rt_of(x@, n, r) {
                let r = choose|r: Seq<u32>| rt_of(x@, n, r);
                let k = choose|k: int| 0 <= k < old_names.len() && old_names[k]@ == n && _rts@[k]@ == r;
                assert(names@[k] == old_names[k]);
                assert(al[k] == n);
            } else {
                assert(predefined_entity(n));
                if n == str("amp") {
                    assert(al[n0 as int] == n);
                } else if n == str("lt") {
                    assert(al[n0 as int + 1] == n);
                } else if n == str("gt") {
                    assert(al[n0 as int + 2] == n);
                } else if n == str("apos") {
                    assert(al[n0 as int + 3] == n);
                } else {
                    assert(al[n0 as int + 4] == n);
                }
            }
        }
        assert(covers_x(x@, al));
        assert(al.len() == names@.len());
        assert(covers_x(x@, al) && al.len() == names@.len());
        let rl = old_names.map_values(|v: Vec<u32>| v@);
        assert forall|n: Seq<u32>, r: Seq<u32>| #[trigger] rt_of(x@, n, r) implies rl.contains(n) by {
            let k = choose|k: int| 0 <= k < old_names.len() && old_names[k]@ == n && _rts@[k]@ == r;
            assert(rl[k] == n);
        }
        assert(crate::interp::tagfuel::rt_covered(x@, rl) && rl.len() + 1 <= names@.len());
    }
    names.len()
}

/// A list of at most `n` names covers the names that can have a text over `x`.
pub open spec fn cov_le(x: Seq<u32>, n: nat) -> bool {
    exists|al: Seq<Seq<u32>>| covers_x(x, al) && al.len() <= n
}

proof fn lemma_cov_le_mono(x: Seq<u32>, a: nat, b: nat)
    requires
        cov_le(x, a),
        a <= b,
    ensures
        cov_le(x, b),
{
    let al = choose|al: Seq<Seq<u32>>| covers_x(x, al) && al.len() <= a;
    assert(covers_x(x, al) && al.len() <= b);
}

/// Executable: the larger of two numbers.
fn max_usize(a: usize, b: usize) -> (r: usize)
    ensures
        a <= r,
        b <= r,
{
    if a < b {
        b
    } else {
        a
    }
}

/// Executable: an attribute fuel of at least `f` that covers, for every default root of the internal
/// subset `x0`, the names that can have a text over its declarations.
fn att_fuel(sa: bool, x0: &[u32], f: usize) -> (fa: usize)
    ensures
        f <= fa,
        forall|k: int| 0 <= k < dtd_roots(sa, x0@).len() ==> cov_le(#[trigger] dtd_roots(sa, x0@)[k].0, fa as nat),
{
    hide(crate::params::dtd_read);
    hide(dtd_roots);
    let mut fa = f;
    let (rx, roots, _w) = dtd_roots_x(sa, x0);
    let ghost rs = dtd_roots(sa, x0@);
    match rx {
        ReadX::Ok(o, _) => {
            let mut k: usize = 0;
            while k < roots.len()
                invariant
                    k <= roots@.len(),
                    roots_ok(roots@, rs, o@, _w@),
                    rs == dtd_roots(sa, x0@),
                    f <= fa,
                    forall|k2: int| 0 <= k2 < k ==> cov_le(#[trigger] rs[k2].0, fa as nat),
                decreases roots@.len() - k,
            {
                let p = roots[k].0;
                let pre = slice_subrange(o.as_slice(), 0, p);
                proof {
                    assert(rs[k as int].0 == o@.subrange(0, p as int));
                }
                let c = covering_len(pre);
                let fa2 = max_usize(fa, c);
                proof {
                    assert(cov_le(pre@, c as nat));
                    lemma_cov_le_mono(pre@, c as nat, fa2 as nat);
                    assert forall|k2: int| 0 <= k2 < k + 1 implies cov_le(#[trigger] rs[k2].0, fa2 as nat) by {
                        if k2 < k {
                            lemma_cov_le_mono(rs[k2].0, fa as nat, fa2 as nat);
                        } else {
                            assert(rs[k2].0 == pre@);
                        }
                    }
                }
                fa = fa2;
                k += 1;
            }
            fa
        },
        _ => fa,
    }
}

/// Executable: fuel bounds `(f, fa)` at which the tree builder reads every tree of the document `s`
/// (`doctree::doc_tree_l`): the reference fuel of the names that can read nodes over the DTD as
/// read, and the attribute fuel of the largest set of declarations an attribute value is read over
/// (`lemma_doc_tree_complete`). `None` when `le_norm(s)` has no split, so no tree.
#[verifier::spinoff_prover]
pub fn tree_fuels(s: &[u32]) -> (r: Option<(usize, usize)>)
    ensures
        r.is_some() ==> forall|e: RawElement| #[trigger] doc_tree(s@, e) ==> doc_tree_l(s@, r.unwrap().0 as nat, r.unwrap().1 as nat, e),
        r.is_none() ==> forall|e: RawElement| !#[trigger] doc_tree(s@, e),
{
    let t = le_norm_of(s);
    let (x0, _i0, _j0) = match document_split(t.as_slice()) {
        Some(p) => p,
        None => {
            proof {
                assert forall|e: RawElement| !#[trigger] doc_tree(s@, e) by {
                    if doc_tree(s@, e) {
                        let (x1, i1, j1, f1) = choose|x1: Seq<u32>, i1: int, j1: int, f1: nat|
                            #![trigger doc_split_raw(t@, x1, i1, j1), nodes_at(tree_ctx(t@, x1), f1)]
                            doc_split_raw(t@, x1, i1, j1) && tree_element_t(tree_ctx(t@, x1), ref_nodes(nodes_at(tree_ctx(t@, x1), f1)))(
                                t@.subrange(i1, j1),
                                seq![RawNode::Element(e)],
                            );
                        lemma_tree_is_element(tree_ctx(t@, x1), f1, t@.subrange(i1, j1), seq![RawNode::Element(e)]);
                    }
                }
            }
            return None;
        },
    };
    let sa = is_doc_standalone(t.as_slice());
    let x = dtd_text_of(sa, x0.as_slice(), Ghost(t@));
    let ghost ctx = tree_ctx(t@, x0@);
    let f = covering_len(x.as_slice());
    let fa = att_fuel(sa, x0.as_slice(), f);
    let ghost rs = dtd_roots(sa, x0@);
    proof {
        assert(ctx == TreeCtx { sa, x0: x0@, x: x@ });
    }
    proof {
        let al = choose|al: Seq<Seq<u32>>| covers_x(x@, al) && al.len() == f;
        assert(covers(ctx, al)) by {
            assert forall|n: Seq<u32>| #[trigger] can_read(ctx, n) implies al.contains(n) by {
                assert(can_norm(x@, n));
            }
        }
        assert forall|x2: Seq<u32>| #[trigger] att_x(ctx, x2) implies exists|al2: Seq<Seq<u32>>| covers_x(x2, al2) && al2.len() <= fa by {
            if x2 == ctx.x {
                assert(covers_x(x2, al) && al.len() <= fa);
            } else {
                let k2 = choose|k2: int| 0 <= k2 < rs.len() && #[trigger] rs[k2].0 == x2;
                assert(cov_le(rs[k2].0, fa as nat));
            }
        }
    }
    proof {
        assert forall|e: RawElement| #[trigger] doc_tree(s@, e) implies doc_tree_l(s@, f as nat, fa as nat, e) by {
            let al = choose|al: Seq<Seq<u32>>| covers_x(x@, al) && al.len() == f;
            lemma_doc_tree_complete(s@, e, x0@, _i0 as int, _j0 as int, al, f as nat, fa as nat);
        }
    }
    Some((f, fa))
}

/// Executable: the raw tree of the document `s`, as the events of its document element, if it has
/// one (`tree::doc_tree`); `None` exactly when it has none. The builder (`doctree::doc_tree_parts`)
/// runs at the fuel bounds of `tree_fuels`.
pub fn doc_tree_full(s: &[u32]) -> (r: Option<Vec<EventX>>)
    ensures
        r.is_some() ==> exists|e: RawElement| #[trigger] doc_tree(s@, e) && evs(r.unwrap()@) == ser_node(RawNode::Element(e)),
        r.is_some() ==> forall|e: RawElement| #[trigger] doc_tree(s@, e) ==> evs(r.unwrap()@) == ser_node(RawNode::Element(e)),
        r.is_none() ==> forall|e: RawElement| !#[trigger] doc_tree(s@, e),
{
    let (f, fa) = tree_fuels(s)?;
    match doc_tree_parts(s, f, fa) {
        Some(parts) => Some(parts.4),
        None => None,
    }
}

} // verus!
