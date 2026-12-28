//! Proofs about the raw tree (`formats/xml/spec/src/tree.rs`, decision 0012, point 4).
//!
//! So far: [39] traced to nodes holds as written (`lemma_tree_element_fixpoint`, decision 0004).

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::{p_s, space};
#[cfg(verus_only)]
use crate::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::expansion::{nothing, reference_t};
use crate::interp::common::is_space;
use crate::interp::entities::copy_slice;
#[cfg(verus_only)]
use crate::interp::grammar::lemma_plus_class;
use crate::interp::names::is_name_char;
#[cfg(verus_only)]
use crate::interp::names::lemma_name_grammar;
use crate::interp::pi::{is_pi_content, is_pi_target};
#[cfg(verus_only)]
use crate::interp::traced::*;
#[cfg(verus_only)]
use crate::names::{p_name, p_name_char};
#[cfg(verus_only)]
use crate::pi::{p_pi_target, pi_content};
#[cfg(verus_only)]
use crate::traced::*;
#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// The part of an item of [43] `content` other than an element.
pub open spec fn rest_item(ec: Traced<RawNode>) -> Traced<RawNode> {
    t_alt(t_alt(ec, crate::interp::treel::char_leaf_l()), t_alt(t_lang(p_cd_sect(), cdata_leaf()), t_alt(pi_leaf(), t_lang(p_comment(), comment_leaf()))))
}

/// An item of [43] `content` with the inner `element` `el`, and `CharData?` after it.
pub open spec fn tree_item(ec: Traced<RawNode>, el: Traced<RawNode>) -> Traced<RawNode> {
    t_cat(t_alt(el, rest_item(ec)), t_opt(t_lang(p_char_data(), text_leaf())))
}

/// `tree_content_with` and `tree_element_with` are monotone in their inner `element`.
pub proof fn lemma_tree_with_mono(ctx: TreeCtx, ec: Traced<RawNode>, el1: Traced<RawNode>, el2: Traced<RawNode>)
    requires
        t_sub(el1, el2),
    ensures
        t_sub(tree_content_with(ec, el1), tree_content_with(ec, el2)),
        t_sub(tree_element_with(ctx, ec, el1), tree_element_with(ctx, ec, el2)),
{
    let cd = t_opt(t_lang(p_char_data(), text_leaf()));
    let rest = rest_item(ec);
    assert(t_sub(rest, rest));
    assert(t_sub(cd, cd));
    lemma_t_sub_alt(el1, rest, el2, rest);
    lemma_t_sub_cat(t_alt(el1, rest), cd, t_alt(el2, rest), cd);
    lemma_t_sub_star(tree_item(ec, el1), tree_item(ec, el2));
    lemma_t_sub_cat(cd, t_star(tree_item(ec, el1)), cd, t_star(tree_item(ec, el2)));
    assert(t_sub(tree_content_with(ec, el1), tree_content_with(ec, el2)));
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let et = t_lang(p_etag(), nothing::<RawNode>());
    assert(t_sub(st, st));
    assert(t_sub(et, et));
    lemma_t_sub_cat(tree_content_with(ec, el1), et, tree_content_with(ec, el2), et);
    lemma_t_sub_cat(st, t_cat(tree_content_with(ec, el1), et), st, t_cat(tree_content_with(ec, el2), et));
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    lemma_t_sub_wrap(t_cat(st, t_cat(tree_content_with(ec, el1), et)), t_cat(st, t_cat(tree_content_with(ec, el2), et)), w2);
    let e1 = t_wrap(t_lang(p_empty_elem_tag(), nothing()), |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x));
    assert(t_sub(e1, e1));
    lemma_t_sub_alt(e1, t_wrap(t_cat(st, t_cat(tree_content_with(ec, el1), et)), w2), e1, t_wrap(t_cat(st, t_cat(tree_content_with(ec, el2), et)), w2));
}

/// Deeper nesting keeps every element.
pub proof fn lemma_tree_at_mono(ctx: TreeCtx, ec: Traced<RawNode>, d1: nat, d2: nat)
    requires
        d1 <= d2,
    ensures
        t_sub(tree_element_at(ctx, ec, d1), tree_element_at(ctx, ec, d2)),
    decreases d2,
{
    if d1 < d2 {
        let dm = (d2 - 1) as nat;
        lemma_tree_at_mono(ctx, ec, d1, dm);
        if dm == 0 {
            assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] tree_element_at(ctx, ec, d1)(s, o) implies tree_element_at(ctx, ec, d2)(s, o) by {
                assert(!tree_element_at(ctx, ec, 0)(s, o));
            }
        } else {
            lemma_tree_at_mono(ctx, ec, (dm - 1) as nat, dm);
            lemma_tree_with_mono(ctx, ec, tree_element_at(ctx, ec, (dm - 1) as nat), tree_element_at(ctx, ec, dm));
            assert(tree_element_at(ctx, ec, dm) == tree_element_with(ctx, ec, tree_element_at(ctx, ec, (dm - 1) as nat)));
            assert(tree_element_at(ctx, ec, d2) == tree_element_with(ctx, ec, tree_element_at(ctx, ec, dm)));
        }
    }
}

/// The items of `content` read with elements of any depth are read with elements of one depth.
proof fn lemma_tree_items_lift(ctx: TreeCtx, ec: Traced<RawNode>, s: Seq<u32>, o: Seq<RawNode>) -> (d: nat)
    requires
        in_t_star(tree_item(ec, tree_element_t(ctx, ec)), s, o),
    ensures
        in_t_star(tree_item(ec, tree_element_at(ctx, ec, d)), s, o),
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        let u = tree_element_t(ctx, ec);
        let (i, j) = choose|i: int, j: int|
            1 <= i <= s.len() && 0 <= j <= o.len() && #[trigger] tree_item(ec, u)(s.subrange(0, i), o.subrange(0, j))
                && in_t_star(tree_item(ec, u), s.subrange(i, s.len() as int), o.subrange(j, o.len() as int));
        let s1 = s.subrange(0, i);
        let o1 = o.subrange(0, j);
        let d2 = lemma_tree_items_lift(ctx, ec, s.subrange(i, s.len() as int), o.subrange(j, o.len() as int));
        let rest = rest_item(ec);
        let cd = t_opt(t_lang(p_char_data(), text_leaf()));
        let (k, l) = choose|k: int, l: int|
            0 <= k <= s1.len() && 0 <= l <= o1.len() && t_alt(u, rest)(s1.subrange(0, k), o1.subrange(0, l)) && cd(
                s1.subrange(k, s1.len() as int),
                o1.subrange(l, o1.len() as int),
            );
        let d1: nat = if u(s1.subrange(0, k), o1.subrange(0, l)) {
            choose|d: nat| #[trigger] tree_element_at(ctx, ec, d)(s1.subrange(0, k), o1.subrange(0, l))
        } else {
            0
        };
        let d: nat = if d1 >= d2 {
            d1
        } else {
            d2
        };
        lemma_tree_at_mono(ctx, ec, d1, d);
        lemma_tree_at_mono(ctx, ec, d2, d);
        assert(tree_item(ec, tree_element_at(ctx, ec, d))(s1, o1));
        assert(t_sub(rest, rest));
        assert(t_sub(cd, cd));
        lemma_t_sub_alt(tree_element_at(ctx, ec, d2), rest, tree_element_at(ctx, ec, d), rest);
        lemma_t_sub_cat(t_alt(tree_element_at(ctx, ec, d2), rest), cd, t_alt(tree_element_at(ctx, ec, d), rest), cd);
        lemma_t_sub_star(tree_item(ec, tree_element_at(ctx, ec, d2)), tree_item(ec, tree_element_at(ctx, ec, d)));
        assert(t_star(tree_item(ec, tree_element_at(ctx, ec, d2)))(s.subrange(i, s.len() as int), o.subrange(j, o.len() as int)));
        assert(in_t_star(tree_item(ec, tree_element_at(ctx, ec, d)), s.subrange(i, s.len() as int), o.subrange(j, o.len() as int)));
        d
    }
}

/// **[39] traced to nodes holds as written**: the elements of any depth are exactly those of
/// `tree_element_with` with elements of any depth inside (decision 0004).
pub proof fn lemma_tree_element_fixpoint(ctx: TreeCtx, ec: Traced<RawNode>, s: Seq<u32>, o: Seq<RawNode>)
    ensures
        tree_element_t(ctx, ec)(s, o) == tree_element_with(ctx, ec, tree_element_t(ctx, ec))(s, o),
{
    let u = tree_element_t(ctx, ec);
    if u(s, o) {
        let d = choose|d: nat| #[trigger] tree_element_at(ctx, ec, d)(s, o);
        assert(d > 0);
        let dm = (d - 1) as nat;
        assert forall|s2: Seq<u32>, o2: Seq<RawNode>| #[trigger] tree_element_at(ctx, ec, dm)(s2, o2) implies u(s2, o2) by {}
        lemma_tree_with_mono(ctx, ec, tree_element_at(ctx, ec, dm), u);
        assert(tree_element_at(ctx, ec, d) == tree_element_with(ctx, ec, tree_element_at(ctx, ec, dm)));
    }
    if tree_element_with(ctx, ec, u)(s, o) {
        let st = t_lang(p_stag(), nothing::<RawNode>());
        let et = t_lang(p_etag(), nothing::<RawNode>());
        let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
        let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
            exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
        if t_wrap(t_lang(p_empty_elem_tag(), nothing()), w1)(s, o) {
            assert(tree_element_at(ctx, ec, 1) == tree_element_with(ctx, ec, tree_element_at(ctx, ec, 0)));
            assert(tree_element_at(ctx, ec, 1)(s, o));
        } else {
            let c = tree_content_with(ec, u);
            assert(t_wrap(t_cat(st, t_cat(c, et)), w2)(s, o));
            let (inner, x) = choose|inner: Seq<RawNode>, x: RawNode| #[trigger] t_cat(st, t_cat(c, et))(s, inner) && #[trigger] w2(s, inner, x) && o == seq![x];
            let (i, j) = choose|i: int, j: int|
                0 <= i <= s.len() && 0 <= j <= inner.len() && st(s.subrange(0, i), inner.subrange(0, j)) && t_cat(c, et)(
                    s.subrange(i, s.len() as int),
                    inner.subrange(j, inner.len() as int),
                );
            let s2 = s.subrange(i, s.len() as int);
            let o2 = inner.subrange(j, inner.len() as int);
            let (k, l) = choose|k: int, l: int|
                0 <= k <= s2.len() && 0 <= l <= o2.len() && c(s2.subrange(0, k), o2.subrange(0, l)) && et(
                    s2.subrange(k, s2.len() as int),
                    o2.subrange(l, o2.len() as int),
                );
            let s3 = s2.subrange(0, k);
            let o3 = o2.subrange(0, l);
            let cd = t_opt(t_lang(p_char_data(), text_leaf()));
            let (a, b) = choose|a: int, b: int|
                0 <= a <= s3.len() && 0 <= b <= o3.len() && cd(s3.subrange(0, a), o3.subrange(0, b)) && t_star(tree_item(ec, u))(
                    s3.subrange(a, s3.len() as int),
                    o3.subrange(b, o3.len() as int),
                );
            let d = lemma_tree_items_lift(ctx, ec, s3.subrange(a, s3.len() as int), o3.subrange(b, o3.len() as int));
            let cdd = tree_content_with(ec, tree_element_at(ctx, ec, d));
            assert(cdd(s3, o3));
            assert(t_cat(cdd, et)(s2, o2));
            assert(t_cat(st, t_cat(cdd, et))(s, inner));
            assert(t_wrap(t_cat(st, t_cat(cdd, et)), w2)(s, o));
            assert(tree_element_with(ctx, ec, tree_element_at(ctx, ec, d))(s, o));
            assert(tree_element_at(ctx, ec, d + 1) == tree_element_with(ctx, ec, tree_element_at(ctx, ec, d)));
            assert(tree_element_at(ctx, ec, d + 1)(s, o));
        }
    }
}

// --- Leaves ----------------------------------------------------------------------------------------

/// The characters of a [17] `PITarget` are name characters, none of them white space.
pub proof fn lemma_target_chars(t: Seq<u32>)
    requires
        p_pi_target()(t),
    ensures
        t.len() > 0,
        forall|q: int| 0 <= q < t.len() ==> p_name_char(#[trigger] t[q]) && !space()(t[q]),
{
    lemma_name_grammar(t);
    assert(p_name(t));
}

/// Executable: the target and content of a [16] `PI` (`pi_parts`), the only ones.
pub fn pi_parts_of(s: &[u32]) -> (res: Option<(Vec<u32>, Vec<u32>)>)
    ensures
        forall|t: Seq<u32>, c: Seq<u32>| #[trigger] pi_parts(s@, t, c) <==> (res.is_some() && t == res.unwrap().0@ && c == res.unwrap().1@),
{
    if s.len() < 4 {
        return None;
    }
    let end = s.len() - 2;
    let mut i: usize = 2;
    while i < end && is_name_char(s[i])
        invariant
            2 <= i <= end,
            end == s@.len() - 2,
            forall|q: int| 2 <= q < i ==> p_name_char(#[trigger] s@[q]),
        decreases end - i,
    {
        i += 1;
    }
    let mut j: usize = i;
    while j < end && is_space(s[j])
        invariant
            i <= j <= end,
            end == s@.len() - 2,
            forall|q: int| i <= q < j ==> space()(#[trigger] s@[q]),
        decreases end - j,
    {
        j += 1;
    }
    let t = slice_subrange(s, 2, i);
    let c = slice_subrange(s, j, end);
    let ok = is_pi_target(t) && (i == end || (j > i && is_pi_content(c)));
    let ghost x = s@;
    proof {
        // Any parts are these.
        assert forall|t2: Seq<u32>, c2: Seq<u32>| #[trigger] pi_parts(x, t2, c2) implies ok && t2 == t@ && c2 == c@ by {
            let (i2, j2) = choose|i2: int, j2: int|
                #![trigger x.subrange(2, i2), x.subrange(j2, x.len() - 2)]
                2 <= i2 <= j2 <= x.len() - 2 && t2 == x.subrange(2, i2) && c2 == x.subrange(j2, x.len() - 2) && p_pi_target()(t2) && (
                (i2 == j2 && j2 == x.len() - 2) || (p_s()(x.subrange(i2, j2)) && pi_content()(c2) && (j2 == x.len() - 2 || !space()(x[j2]))));
            lemma_target_chars(t2);
            assert forall|q: int| 2 <= q < i2 implies p_name_char(#[trigger] x[q]) && !space()(x[q]) by {
                assert(x[q] == t2[q - 2]);
            }
            let case1 = i2 == j2 && j2 == x.len() - 2;
            if !case1 {
                lemma_plus_class(space(), x.subrange(i2, j2));
                assert(x.subrange(i2, j2)[0] == x[i2]);
                assert forall|q: int| i2 <= q < j2 implies space()(#[trigger] x[q]) by {
                    assert(x.subrange(i2, j2)[q - i2] == x[q]);
                }
            }
            if i2 > i as int {
                assert(p_name_char(x[i as int]));
            }
            if i2 < i as int {
                assert(p_name_char(x[i2]));
            }
            assert(i2 == i);
            if !case1 {
                if j2 < j as int {
                    assert(space()(x[j2]));
                }
                if j2 > j as int {
                    assert(space()(x[j as int]));
                }
            }
            assert(j2 == j);
            assert(t2 =~= t@);
            assert(c2 =~= c@);
        }
        if ok {
            if i < end {
                lemma_plus_class(space(), x.subrange(i as int, j as int));
                assert forall|q: int| 0 <= q < j - i implies space()(#[trigger] x.subrange(i as int, j as int)[q]) by {
                    assert(x.subrange(i as int, j as int)[q] == x[i + q]);
                }
            }
            assert(t@ == x.subrange(2, i as int));
            assert(c@ == x.subrange(j as int, x.len() - 2));
            assert(pi_parts(x, t@, c@));
        }
    }
    if ok {
        Some((copy_slice(t), copy_slice(c)))
    } else {
        None
    }
}

/// A [16] `PI` has one target and one content (`pi_parts`).
pub proof fn lemma_pi_parts_unique(x: Seq<u32>, t1: Seq<u32>, c1: Seq<u32>, t2: Seq<u32>, c2: Seq<u32>)
    requires
        pi_parts(x, t1, c1),
        pi_parts(x, t2, c2),
    ensures
        t1 == t2,
        c1 == c2,
{
    let (i1, j1) = choose|i: int, j: int|
        #![trigger x.subrange(2, i), x.subrange(j, x.len() - 2)]
        2 <= i <= j <= x.len() - 2 && t1 == x.subrange(2, i) && c1 == x.subrange(j, x.len() - 2) && p_pi_target()(t1) && (
        (i == j && j == x.len() - 2) || (p_s()(x.subrange(i, j)) && pi_content()(c1) && (j == x.len() - 2 || !space()(x[j]))));
    let (i2, j2) = choose|i: int, j: int|
        #![trigger x.subrange(2, i), x.subrange(j, x.len() - 2)]
        2 <= i <= j <= x.len() - 2 && t2 == x.subrange(2, i) && c2 == x.subrange(j, x.len() - 2) && p_pi_target()(t2) && (
        (i == j && j == x.len() - 2) || (p_s()(x.subrange(i, j)) && pi_content()(c2) && (j == x.len() - 2 || !space()(x[j]))));
    lemma_target_chars(t1);
    lemma_target_chars(t2);
    assert forall|q: int| 2 <= q < i1 implies p_name_char(#[trigger] x[q]) && !space()(x[q]) by {
        assert(x[q] == t1[q - 2]);
    }
    assert forall|q: int| 2 <= q < i2 implies p_name_char(#[trigger] x[q]) && !space()(x[q]) by {
        assert(x[q] == t2[q - 2]);
    }
    let case1 = i1 == j1 && j1 == x.len() - 2;
    let case2 = i2 == j2 && j2 == x.len() - 2;
    if !case1 {
        lemma_plus_class(space(), x.subrange(i1, j1));
        assert forall|q: int| i1 <= q < j1 implies space()(#[trigger] x[q]) by {
            assert(x.subrange(i1, j1)[q - i1] == x[q]);
        }
        assert(x.subrange(i1, j1)[0] == x[i1]);
    }
    if !case2 {
        lemma_plus_class(space(), x.subrange(i2, j2));
        assert forall|q: int| i2 <= q < j2 implies space()(#[trigger] x[q]) by {
            assert(x.subrange(i2, j2)[q - i2] == x[q]);
        }
        assert(x.subrange(i2, j2)[0] == x[i2]);
    }
    if i1 < i2 {
        assert(!space()(x[i1]));
    }
    if i2 < i1 {
        assert(!space()(x[i2]));
    }
    assert(i1 == i2);
    if !case1 && !case2 {
        if j1 < j2 {
            assert(space()(x[j1]));
        }
        if j2 < j1 {
            assert(space()(x[j2]));
        }
    }
    assert(j1 == j2);
}

} // verus!
