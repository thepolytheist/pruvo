//! The content of an element as nodes (decision 0012, PR 4b.3): the traces of [43] `content` and
//! [39] `element` in the tree grammar (`tree::tree_content_with`, `tree::tree_element_with`).
//!
//! A trace of content is unique only up to `merge_text`: an empty [14] `CharData` may be read as
//! an empty text node or as nothing, and a character reference gives a text node next to the
//! text around it. So the uniqueness here is of `merge_text` of the traces, which is what an
//! element keeps of its content (`tree::element_node`). `mt_join` says how `merge_text` of a
//! concatenation is made from the parts' (`lemma_mt_append`), so traces with the same
//! `merge_text` stay so when concatenated (`lemma_mt_cong`).

#[cfg(verus_only)]
use crate::cdata::{any_char, p_cd_end, p_cd_sect, p_cd_start, p_cdata};
#[cfg(verus_only)]
use crate::chardata::{not_lt_amp, p_char_data};
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::{p_att_value, p_s, space};
#[cfg(verus_only)]
use crate::element::{
    content_with, element_at, element_with, p_attribute, p_empty_elem_tag, p_etag, p_stag,
};
#[cfg(verus_only)]
use crate::expansion::{nothing, ref_name, reference_t, rt_of};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::entities::lemma_mid;
#[cfg(verus_only)]
use crate::interp::grammar::{contains, lemma_contains, lemma_delimited};
#[cfg(verus_only)]
use crate::interp::references::{lemma_reference_shape, ref_shape};
#[cfg(verus_only)]
use crate::interp::tags::lemma_t_mid;
#[cfg(verus_only)]
use crate::interp::traced::lemma_t_star_first;
#[cfg(verus_only)]
use crate::interp::traced::t_sub;
#[cfg(verus_only)]
use crate::interp::tree::{lemma_tree_at_mono, lemma_tree_with_mono};
#[cfg(verus_only)]
use crate::interp::unique::*;
#[cfg(verus_only)]
use crate::names::{name_char, name_start_char, p_name_grammar};
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::prolog::p_eq;
#[cfg(verus_only)]
use crate::references::{p_char_ref, p_entity_ref, p_reference};
#[cfg(verus_only)]
use crate::traced::*;
#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;

verus! {

// --- `merge_text` of a concatenation -------------------------------------------------------------

/// What `merge_text` does with the first node `h` before the merged rest `rest`.
pub open spec fn mt_step(h: RawNode, rest: Seq<RawNode>) -> Seq<RawNode> {
    match h {
        RawNode::Text(t) => if t.len() == 0 {
            rest
        } else if rest.len() > 0 && rest[0] is Text {
            seq![RawNode::Text(t + rest[0]->Text_0)] + rest.subrange(1, rest.len() as int)
        } else {
            seq![RawNode::Text(t)] + rest
        },
        _ => seq![h] + rest,
    }
}

/// Two merged lists, one after the other: the text at the end of `a` and the text at the start
/// of `b`, if both are there, become one.
pub open spec fn mt_join(a: Seq<RawNode>, b: Seq<RawNode>) -> Seq<RawNode> {
    if a.len() > 0 && b.len() > 0 && a[a.len() - 1] is Text && b[0] is Text {
        a.subrange(0, a.len() - 1) + seq![RawNode::Text(a[a.len() - 1]->Text_0 + b[0]->Text_0)] + b.subrange(1, b.len() as int)
    } else {
        a + b
    }
}

/// `merge_text` takes the first node, then the rest.
pub proof fn lemma_mt_unfold(ns: Seq<RawNode>)
    requires
        ns.len() > 0,
    ensures
        merge_text(ns) == mt_step(ns[0], merge_text(ns.subrange(1, ns.len() as int))),
{
}

/// The first node of a join is a text when the first node of `a`, or of `b` when `a` is empty,
/// is one.
proof fn lemma_join_first(a: Seq<RawNode>, b: Seq<RawNode>)
    ensures
        mt_join(a, b).len() > 0 <==> (a.len() > 0 || b.len() > 0),
        a.len() > 0 ==> (mt_join(a, b)[0] is Text <==> a[0] is Text),
        a.len() == 0 ==> mt_join(a, b) == b,
        a.len() > 1 ==> mt_join(a, b)[0] == a[0],
        a.len() == 1 && !(b.len() > 0 && a[0] is Text && b[0] is Text) ==> mt_join(a, b)[0] == a[0],
        a.len() == 1 && b.len() > 0 && a[0] is Text && b[0] is Text ==> mt_join(a, b) == seq![
            RawNode::Text(a[0]->Text_0 + b[0]->Text_0),
        ] + b.subrange(1, b.len() as int),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    }
    if a.len() == 1 && b.len() > 0 && a[0] is Text && b[0] is Text {
        assert(a.subrange(0, 0) + seq![RawNode::Text(a[0]->Text_0 + b[0]->Text_0)] + b.subrange(1, b.len() as int) =~= seq![
            RawNode::Text(a[0]->Text_0 + b[0]->Text_0),
        ] + b.subrange(1, b.len() as int));
    }
}

/// The rest of a join after its first node, when `a` has more than one node.
proof fn lemma_join_rest(a: Seq<RawNode>, b: Seq<RawNode>)
    requires
        a.len() > 1,
    ensures
        mt_join(a, b).subrange(1, mt_join(a, b).len() as int) == mt_join(a.subrange(1, a.len() as int), b),
{
    let a1 = a.subrange(1, a.len() as int);
    if b.len() > 0 && a[a.len() - 1] is Text && b[0] is Text {
        assert(a1[a1.len() - 1] == a[a.len() - 1]);
        assert(mt_join(a, b).subrange(1, mt_join(a, b).len() as int) =~= a1.subrange(0, a1.len() - 1) + seq![
            RawNode::Text(a[a.len() - 1]->Text_0 + b[0]->Text_0),
        ] + b.subrange(1, b.len() as int));
    } else {
        assert(a1[a1.len() - 1] == a[a.len() - 1]);
        assert(mt_join(a, b).subrange(1, mt_join(a, b).len() as int) =~= a1 + b);
    }
}

/// Taking one more node first commutes with joining.
proof fn lemma_step_join(h: RawNode, a: Seq<RawNode>, b: Seq<RawNode>)
    ensures
        mt_step(h, mt_join(a, b)) == mt_join(mt_step(h, a), b),
{
    lemma_join_first(a, b);
    match h {
        RawNode::Text(t) => {
            if t.len() == 0 {
            } else if a.len() == 0 {
                assert(mt_step(h, a) == seq![RawNode::Text(t)]);
                if b.len() > 0 && b[0] is Text {
                    lemma_join_first(seq![RawNode::Text(t)], b);
                } else {
                    assert(mt_join(seq![RawNode::Text(t)], b) =~= seq![RawNode::Text(t)] + b);
                }
            } else if a[0] is Text {
                let a1 = a.subrange(1, a.len() as int);
                let sa = mt_step(h, a);
                assert(sa == seq![RawNode::Text(t + a[0]->Text_0)] + a1);
                if a.len() == 1 {
                    assert(a1.len() == 0);
                    if b.len() > 0 && b[0] is Text {
                        lemma_join_first(sa, b);
                        assert(t + a[0]->Text_0 + b[0]->Text_0 =~= t + (a[0]->Text_0 + b[0]->Text_0));
                    } else {
                        assert(mt_join(a, b) =~= a + b);
                        assert(mt_join(sa, b) =~= sa + b);
                        assert(mt_join(a, b).subrange(1, mt_join(a, b).len() as int) =~= b);
                        assert(mt_step(h, mt_join(a, b)) =~= mt_join(sa, b));
                    }
                } else {
                    lemma_join_rest(a, b);
                    lemma_join_rest(sa, b);
                    assert(sa.subrange(1, sa.len() as int) =~= a1);
                    let j = mt_join(a, b);
                    let js = mt_join(sa, b);
                    assert(js[0] == sa[0]);
                    assert(j[0] == a[0]);
                    assert(mt_step(h, j) =~= seq![RawNode::Text(t + a[0]->Text_0)] + j.subrange(1, j.len() as int));
                    assert(js =~= seq![js[0]] + js.subrange(1, js.len() as int));
                }
            } else {
                let sa = mt_step(h, a);
                assert(sa == seq![RawNode::Text(t)] + a);
                lemma_join_first(sa, b);
                lemma_join_rest(sa, b);
                assert(sa.subrange(1, sa.len() as int) =~= a);
                let js = mt_join(sa, b);
                assert(js =~= seq![js[0]] + js.subrange(1, js.len() as int));
            }
        },
        _ => {
            let sa = seq![h] + a;
            assert(mt_step(h, a) == sa);
            if a.len() == 0 {
                assert(mt_join(sa, b) =~= sa + b);
                assert(sa + b =~= seq![h] + b);
            } else {
                lemma_join_rest(sa, b);
                lemma_join_first(sa, b);
                assert(sa.subrange(1, sa.len() as int) =~= a);
                let js = mt_join(sa, b);
                assert(js =~= seq![js[0]] + js.subrange(1, js.len() as int));
            }
        },
    }
}

/// `merge_text` of a concatenation joins the parts' (`mt_join`).
pub proof fn lemma_mt_append(a: Seq<RawNode>, b: Seq<RawNode>)
    ensures
        merge_text(a + b) == mt_join(merge_text(a), merge_text(b)),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        lemma_join_first(merge_text(a), merge_text(b));
    } else {
        let a1 = a.subrange(1, a.len() as int);
        lemma_mt_append(a1, b);
        lemma_mt_unfold(a + b);
        lemma_mt_unfold(a);
        assert((a + b).subrange(1, (a + b).len() as int) =~= a1 + b);
        assert((a + b)[0] == a[0]);
        lemma_step_join(a[0], merge_text(a1), merge_text(b));
    }
}

/// Lists with the same `merge_text`, concatenated, have the same `merge_text`.
pub proof fn lemma_mt_cong(a1: Seq<RawNode>, a2: Seq<RawNode>, b1: Seq<RawNode>, b2: Seq<RawNode>)
    requires
        merge_text(a1) == merge_text(a2),
        merge_text(b1) == merge_text(b2),
    ensures
        merge_text(a1 + b1) == merge_text(a2 + b2),
{
    lemma_mt_append(a1, b1);
    lemma_mt_append(a2, b2);
}

// --- Tags end at one place ----------------------------------------------------------------------

/// `/` or `>`.
pub open spec fn slash_gt_c() -> spec_fn(u32) -> bool {
    |x: u32| x == 0x2F || x == 0x3E
}

/// White space, `/` or `>`.
pub open spec fn sp_slash_gt_c() -> spec_fn(u32) -> bool {
    |x: u32| space()(x) || x == 0x2F || x == 0x3E
}

/// White space or `=`.
pub open spec fn sp_eq_c() -> spec_fn(u32) -> bool {
    |x: u32| space()(x) || x == 0x3D
}

/// `S Attribute`, the repeated part of [40] and [44].
pub open spec fn s_attr() -> Lang {
    cat(p_s(), p_attribute())
}

/// `S? '/>'`, the end of [44].
pub open spec fn close_slash() -> Lang {
    cat(opt(p_s()), lit(str("/>")))
}

/// `ws_then` with a larger class.
proof fn lemma_ws_weaken(l: Lang, p: spec_fn(u32) -> bool, q: spec_fn(u32) -> bool)
    requires
        ws_then(l, p),
        forall|x: u32| #[trigger] p(x) ==> q(x),
    ensures
        ws_then(l, q),
{
    assert forall|t: Seq<u32>| #[trigger] l(t) implies exists|r: int| ws_at(t, r) && q(t[r]) by {
        let r = choose|r: int| ws_at(t, r) && p(t[r]);
    }
}

/// `Eq AttValue` ends at one place and starts with white space or `=`.
proof fn lemma_eq_value_det(f: Lang)
    ensures
        det(cat(p_eq(), p_att_value()), f),
        firsts(cat(p_eq(), p_att_value()), sp_eq_c()),
{
    reveal_strlit("=");
    lemma_runs();
    lemma_literals_det(f);
    let av = p_att_value();
    let g = cat(av, f);
    let eqc = |x: u32| x == 0x3D;
    lemma_firsts_cat(av, f, quote_c());
    lemma_literals_det(cat(opt(p_s()), cat(lit(str("=")), opt(p_s()))));
    // `S?` before the value, then `=` before that, then `S?` before `=`.
    lemma_det_run(opt(p_s()), opt(p_s()), space(), g);
    lemma_det_cat_lit(str("="), opt(p_s()), g);
    lemma_firsts_lit(str("="), eqc);
    lemma_firsts_cat(lit(str("=")), opt(p_s()), eqc);
    lemma_det_cat_run(opt(p_s()), cat(lit(str("=")), opt(p_s())), g, space(), eqc);
    lemma_det_cat(p_eq(), av, f);
    lemma_firsts_cat_run(opt(p_s()), cat(lit(str("=")), opt(p_s())), space(), eqc, sp_eq_c());
    lemma_firsts_cat(p_eq(), av, sp_eq_c());
}

/// [41] `Attribute` and `S Attribute` end at one place; an attribute starts with a name.
pub proof fn lemma_attribute_det(f: Lang)
    ensures
        det(p_attribute(), f),
        firsts(p_attribute(), name_start_char()),
        det(s_attr(), f),
        firsts(s_attr(), space()),
        ws_then(s_attr(), name_start_char()),
{
    lemma_runs();
    lemma_firsts_basic();
    lemma_eq_value_det(f);
    lemma_det_cat_run(p_name_grammar(), cat(p_eq(), p_att_value()), f, name_char(), sp_eq_c());
    lemma_firsts_cat(p_name_grammar(), cat(p_eq(), p_att_value()), name_start_char());
    lemma_det_cat_run(p_s(), p_attribute(), f, space(), name_start_char());
    lemma_firsts_cat(p_s(), p_attribute(), space());
    lemma_ws_of_firsts(p_attribute(), name_start_char());
    lemma_ws_cat_run(p_s(), p_attribute(), name_start_char());
}

/// `(S Attribute)*` ends at one place before anything that starts, after white space, with `/`
/// or `>`.
pub proof fn lemma_attrs_det(g: Lang)
    requires
        ws_then(g, slash_gt_c()),
    ensures
        det(star(s_attr()), g),
{
    lemma_attribute_det(cat(star(s_attr()), g));
    lemma_excl_ws(s_attr(), g, name_start_char(), slash_gt_c());
    lemma_det_star(s_attr(), g);
}

/// `S? '/>'` ends at one place, and starts with white space or `/`.
pub proof fn lemma_close_slash_det(f: Lang)
    ensures
        det(close_slash(), f),
        ws_then(cat(close_slash(), f), slash_gt_c()),
        firsts(close_slash(), sp_slash_gt_c()),
{
    reveal_strlit("/>");
    lemma_runs();
    let sl = |x: u32| x == 0x2F;
    lemma_firsts_lit(str("/>"), sl);
    lemma_det_lit(str("/>"), f);
    lemma_det_cat_run(opt(p_s()), lit(str("/>")), f, space(), sl);
    lemma_ws_of_firsts(lit(str("/>")), sl);
    lemma_ws_cat_run(opt(p_s()), lit(str("/>")), sl);
    lemma_ws_cat(close_slash(), f, sl);
    lemma_ws_weaken(cat(close_slash(), f), sl, slash_gt_c());
    lemma_firsts_cat_run(opt(p_s()), lit(str("/>")), space(), sl, sp_slash_gt_c());
}

/// A tag's `'<' Name (S Attribute)* X` ends at one place when `X` does and starts with white
/// space, `/` or `>`.
proof fn lemma_tag_det(x: Lang, f: Lang)
    requires
        det(x, f),
        ws_then(cat(x, f), slash_gt_c()),
        firsts(x, sp_slash_gt_c()),
    ensures
        det(cat(lit(str("<")), cat(p_name_grammar(), cat(star(s_attr()), x))), f),
{
    lemma_runs();
    lemma_attribute_det(f);
    lemma_attrs_det(cat(x, f));
    lemma_det_cat(star(s_attr()), x, f);
    lemma_firsts_star_cat(s_attr(), x, space(), sp_slash_gt_c(), sp_slash_gt_c());
    lemma_det_cat_run(p_name_grammar(), cat(star(s_attr()), x), f, name_char(), sp_slash_gt_c());
    lemma_det_cat_lit(str("<"), cat(p_name_grammar(), cat(star(s_attr()), x)), f);
}

/// [40] `STag`, [44] `EmptyElemTag` and [42] `ETag` end at one place.
pub proof fn lemma_tags_det(f: Lang)
    ensures
        det(p_stag(), f),
        det(p_empty_elem_tag(), f),
        det(p_etag(), f),
{
    let close = cat(opt(p_s()), lit(str(">")));
    lemma_close_det(f);
    lemma_ws_weaken(cat(close, f), gt_c(), slash_gt_c());
    assert forall|x: u32| #[trigger] sp_gt_c()(x) implies sp_slash_gt_c()(x) by {}
    assert(firsts(close, sp_slash_gt_c()));
    lemma_tag_det(close, f);
    lemma_close_slash_det(f);
    lemma_tag_det(close_slash(), f);
    lemma_runs();
    lemma_det_cat_run(p_name_grammar(), close, f, name_char(), sp_gt_c());
    lemma_det_cat_lit(str("</"), cat(p_name_grammar(), close), f);
}

// --- The other items end at one place ---------------------------------------------------------

/// [67] `Reference` ends at one place: at its only `;`.
pub proof fn lemma_reference_det(f: Lang)
    ensures
        det(p_reference(), f),
{
    assert forall|t: Seq<u32>| #[trigger] p_reference()(t) implies t.len() >= 1 && t[t.len() - 1] == 0x3B && forall|q: int|
        0 < q < t.len() - 1 ==> t[q] != 0x3B by {
        lemma_reference_shape(t);
    }
    assert forall|t: Seq<u32>| #[trigger] p_reference()(t) implies t.len() >= 2 by {
        lemma_reference_shape(t);
    }
    lemma_det_ends_with(p_reference(), 0x3B, f);
}

/// A [18] `CDSect`: `<![CDATA[`, then characters without `]]>`, then `]]>`.
proof fn lemma_cd_sect_shape(t: Seq<u32>)
    requires
        p_cd_sect()(t),
    ensures
        t.len() >= 12,
        t.subrange(t.len() - 3, t.len() as int) == str("]]>"),
        !contains(t.subrange(9, t.len() - 3), str("]]>")),
{
    reveal_strlit("<![CDATA[");
    reveal_strlit("]]>");
    lemma_delimited(str("<![CDATA["), p_cdata(), str("]]>"), t);
    let w = t.subrange(9, t.len() - 3);
    lemma_contains(any_char(), str("]]>"), w);
    crate::interp::grammar::lemma_star_class(any_char(), w);
}

/// [18] `CDSect` ends at one place: at its first `]]>` after `<![CDATA[`.
pub proof fn lemma_cd_sect_det(f: Lang)
    ensures
        det(p_cd_sect(), f),
{
    reveal(det2);
    reveal_strlit("]]>");
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && p_cd_sect()(s.subrange(i, j)) && p_cd_sect()(s.subrange(i, k)) && starts(
            f,
            s,
            j,
        ) && starts(f, s, k) implies j == k by {
        if j != k {
            let (a, b) = if j < k {
                (j, k)
            } else {
                (k, j)
            };
            let ta = s.subrange(i, a);
            let tb = s.subrange(i, b);
            lemma_cd_sect_shape(ta);
            lemma_cd_sect_shape(tb);
            assert(ta.subrange(ta.len() - 3, ta.len() as int)[0] == s[a - 3]);
            assert(ta.subrange(ta.len() - 3, ta.len() as int)[1] == s[a - 2]);
            assert(ta.subrange(ta.len() - 3, ta.len() as int)[2] == s[a - 1]);
            assert(tb.subrange(tb.len() - 3, tb.len() as int)[0] == s[b - 3]);
            assert(tb.subrange(tb.len() - 3, tb.len() as int)[1] == s[b - 2]);
            assert(tb.subrange(tb.len() - 3, tb.len() as int)[2] == s[b - 1]);
            if a <= b - 3 {
                let w = tb.subrange(9, tb.len() - 3);
                assert(w.subrange(a - 3 - i - 9, a - i - 9) =~= s.subrange(a - 3, a));
                assert(s.subrange(a - 3, a) =~= str("]]>"));
                let kk = a - 3 - i - 9;
                assert(w.subrange(kk, kk + str("]]>").len()) == str("]]>"));
                assert(contains(w, str("]]>")));
            }
        }
    }
}

// --- Kinds of item ------------------------------------------------------------------------------

/// Every string of `e` starts with `<` and a name start character: a tag.
pub open spec fn elem_like(e: Lang) -> bool {
    forall|t: Seq<u32>| #[trigger] e(t) ==> t.len() >= 2 && t[0] == 0x3C && name_start_char()(t[1])
}

/// An item of [43] `content` other than CharData: `element | Reference | CDSect | PI | Comment`.
pub open spec fn item_with(e: Lang) -> Lang {
    alt(e, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment()))))
}

/// The first characters of the items: what tells them apart.
proof fn lemma_item_starts(t: Seq<u32>)
    ensures
        p_reference()(t) ==> t.len() >= 2 && t[0] == 0x26,
        p_cd_sect()(t) ==> t.len() >= 3 && t[0] == 0x3C && t[1] == 0x21 && t[2] == 0x5B,
        p_pi()(t) ==> t.len() >= 2 && t[0] == 0x3C && t[1] == 0x3F,
        p_comment()(t) ==> t.len() >= 3 && t[0] == 0x3C && t[1] == 0x21 && t[2] == 0x2D,
{
    reveal_strlit("<![CDATA[");
    reveal_strlit("<?");
    reveal_strlit("<!--");
    if p_reference()(t) {
        lemma_reference_shape(t);
    }
    if p_cd_sect()(t) {
        lemma_prefix(str("<![CDATA["), cat(p_cdata(), p_cd_end()), t, 0);
        lemma_prefix(str("<![CDATA["), cat(p_cdata(), p_cd_end()), t, 1);
        lemma_prefix(str("<![CDATA["), cat(p_cdata(), p_cd_end()), t, 2);
    }
    if p_pi()(t) {
        lemma_prefix(
            str("<?"),
            cat(cat(crate::pi::p_pi_target(), opt(cat(p_s(), crate::pi::pi_content()))), lit(str("?>"))),
            t,
            0,
        );
        lemma_prefix(
            str("<?"),
            cat(cat(crate::pi::p_pi_target(), opt(cat(p_s(), crate::pi::pi_content()))), lit(str("?>"))),
            t,
            1,
        );
    }
    if p_comment()(t) {
        let b = cat(star(crate::comment::comment_piece()), lit(str("-->")));
        lemma_prefix(str("<!--"), b, t, 0);
        lemma_prefix(str("<!--"), b, t, 1);
        lemma_prefix(str("<!--"), b, t, 2);
    }
}

/// `excl` of an `alt` on the right.
proof fn lemma_excl_alt_right(a: Lang, b: Lang, c: Lang)
    requires
        excl(a, b),
        excl(a, c),
    ensures
        excl(a, alt(b, c)),
{
    reveal(excl);
}

/// `excl` of an `alt` on the left.
proof fn lemma_excl_alt_left(a: Lang, b: Lang, c: Lang)
    requires
        excl(a, c),
        excl(b, c),
    ensures
        excl(alt(a, b), c),
{
    reveal(excl);
}

/// An item ends at one place, whatever follows it.
pub proof fn lemma_item_det(e: Lang, f: Lang)
    requires
        det(e, f),
        elem_like(e),
    ensures
        det(item_with(e), f),
{
    let (r, cd, pi, cm) = (p_reference(), p_cd_sect(), p_pi(), p_comment());
    assert forall|t: Seq<u32>| r(t) || cd(t) || pi(t) || cm(t) implies #[trigger] t.len() >= 2 by {
        lemma_item_starts(t);
    }
    let lt = |x: u32| x == 0x3C;
    let amp = |x: u32| x == 0x26;
    let ns = name_start_char();
    let bang = |x: u32| x == 0x21;
    let qm = |x: u32| x == 0x3F;
    let lsq = |x: u32| x == 0x5B;
    let dash = |x: u32| x == 0x2D;
    assert forall|t: Seq<u32>| #[trigger] r(t) implies t.len() > 0 && amp(t[0]) by {
        lemma_item_starts(t);
    }
    assert forall|t: Seq<u32>| #[trigger] cd(t) implies t.len() > 2 && lt(t[0]) && bang(t[1]) && lsq(t[2]) by {
        lemma_item_starts(t);
    }
    assert forall|t: Seq<u32>| #[trigger] pi(t) implies t.len() > 1 && lt(t[0]) && qm(t[1]) by {
        lemma_item_starts(t);
    }
    assert forall|t: Seq<u32>| #[trigger] cm(t) implies t.len() > 2 && lt(t[0]) && bang(t[1]) && dash(t[2]) by {
        lemma_item_starts(t);
    }
    assert forall|t: Seq<u32>| #[trigger] e(t) implies t.len() > 1 && lt(t[0]) && ns(t[1]) by {}
    // Pairwise apart.
    lemma_excl_at(e, r, 0, lt, amp);
    lemma_excl_at(e, cd, 1, ns, bang);
    lemma_excl_at(e, pi, 1, ns, qm);
    lemma_excl_at(e, cm, 1, ns, bang);
    lemma_excl_at(r, cd, 0, amp, lt);
    lemma_excl_at(r, pi, 0, amp, lt);
    lemma_excl_at(r, cm, 0, amp, lt);
    lemma_excl_at(cd, pi, 1, bang, qm);
    lemma_excl_at(cd, cm, 2, lsq, dash);
    lemma_excl_at(pi, cm, 1, qm, bang);
    lemma_excl_alt_right(pi, cm, cm);
    lemma_excl_alt_right(cd, pi, cm);
    lemma_excl_alt_right(r, pi, cm);
    lemma_excl_alt_right(r, cd, alt(pi, cm));
    lemma_excl_alt_right(e, pi, cm);
    lemma_excl_alt_right(e, cd, alt(pi, cm));
    lemma_excl_alt_right(e, r, alt(cd, alt(pi, cm)));
    // Each ends at one place.
    lemma_reference_det(f);
    lemma_cd_sect_det(f);
    lemma_pi_det(f);
    lemma_comment_det(f);
    lemma_det2_of_excl(pi, cm, f);
    lemma_det_alt(pi, cm, f);
    lemma_det2_of_excl(cd, alt(pi, cm), f);
    lemma_det_alt(cd, alt(pi, cm), f);
    lemma_det2_of_excl(r, alt(cd, alt(pi, cm)), f);
    lemma_det_alt(r, alt(cd, alt(pi, cm)), f);
    lemma_det2_of_excl(e, alt(r, alt(cd, alt(pi, cm))), f);
    lemma_det_alt(e, alt(r, alt(cd, alt(pi, cm))), f);
}


// --- Content and elements end at one place ------------------------------------------------------

/// Every string of `h` starts with `</`: what follows the content of an element.
pub open spec fn lt_slash(h: Lang) -> bool {
    forall|t: Seq<u32>| #[trigger] h(t) ==> t.len() >= 2 && t[0] == 0x3C && t[1] == 0x2F
}

/// `<` or `&`.
pub open spec fn lt_amp_c() -> spec_fn(u32) -> bool {
    |x: u32| x == 0x3C || x == 0x26
}

/// `excl` of a concatenation from its first part.
proof fn lemma_excl_cat_left(a: Lang, b: Lang, h: Lang)
    requires
        excl(a, h),
    ensures
        excl(cat(a, b), h),
{
    reveal(excl);
    assert forall|s: Seq<u32>, i: int, j: int, e: int|
        0 <= i <= j <= s.len() && i <= e <= s.len() && cat(a, b)(s.subrange(i, j)) && h(s.subrange(i, e)) implies false by {
        let m = lemma_mid(a, b, s, i, j);
        lemma_excl_use(a, h, s, i, m, e);
    }
}

/// An item starts with `<` or `&`, and cannot start where a string of `h` does.
proof fn lemma_item_vs_etag(e: Lang, h: Lang)
    requires
        elem_like(e),
        lt_slash(h),
    ensures
        firsts(item_with(e), lt_amp_c()),
        excl(item_with(e), h),
{
    let (r, cd, pi, cm) = (p_reference(), p_cd_sect(), p_pi(), p_comment());
    let lt = |x: u32| x == 0x3C;
    let amp = |x: u32| x == 0x26;
    let sl = |x: u32| x == 0x2F;
    let ns = name_start_char();
    let bang = |x: u32| x == 0x21;
    let qm = |x: u32| x == 0x3F;
    assert forall|t: Seq<u32>| #[trigger] item_with(e)(t) implies t.len() > 0 && lt_amp_c()(t[0]) by {
        lemma_item_starts(t);
    }
    assert forall|t: Seq<u32>| #[trigger] h(t) implies t.len() > 1 && lt(t[0]) && sl(t[1]) by {}
    assert forall|t: Seq<u32>| #[trigger] r(t) implies t.len() > 0 && amp(t[0]) by {
        lemma_item_starts(t);
    }
    assert forall|t: Seq<u32>| #[trigger] cd(t) implies t.len() > 1 && bang(t[1]) by {
        lemma_item_starts(t);
    }
    assert forall|t: Seq<u32>| #[trigger] pi(t) implies t.len() > 1 && qm(t[1]) by {
        lemma_item_starts(t);
    }
    assert forall|t: Seq<u32>| #[trigger] cm(t) implies t.len() > 1 && bang(t[1]) by {
        lemma_item_starts(t);
    }
    assert forall|t: Seq<u32>| #[trigger] e(t) implies t.len() > 1 && ns(t[1]) by {}
    lemma_excl_at(e, h, 1, ns, sl);
    lemma_excl_at(r, h, 0, amp, lt);
    lemma_excl_at(cd, h, 1, bang, sl);
    lemma_excl_at(pi, h, 1, qm, sl);
    lemma_excl_at(cm, h, 1, bang, sl);
    lemma_excl_alt_left(pi, cm, h);
    lemma_excl_alt_left(cd, alt(pi, cm), h);
    lemma_excl_alt_left(r, alt(cd, alt(pi, cm)), h);
    lemma_excl_alt_left(e, alt(r, alt(cd, alt(pi, cm))), h);
}

/// `CharData?` is a run of characters that are not `<` or `&`.
proof fn lemma_char_data_run()
    ensures
        run_of(opt(p_char_data()), not_lt_amp()),
{
    assert forall|t: Seq<u32>, q: int| opt(p_char_data())(t) && 0 <= q < t.len() implies not_lt_amp()(#[trigger] t[q]) by {
        crate::interp::grammar::lemma_star_class(not_lt_amp(), t);
    }
}

/// [43] `content` ends at one place before a string that starts with `</`.
pub proof fn lemma_content_det(e: Lang, h: Lang)
    requires
        forall|f: Lang| #[trigger] det(e, f),
        elem_like(e),
        lt_slash(h),
    ensures
        det(content_with(e), h),
{
    let cd = opt(p_char_data());
    let it = item_with(e);
    let ic = cat(it, cd);
    let g = cat(star(ic), h);
    lemma_item_vs_etag(e, h);
    lemma_excl_cat_left(it, cd, h);
    lemma_firsts_cat(it, cd, lt_amp_c());
    assert(firsts(h, lt_amp_c()));
    lemma_firsts_star_cat(ic, h, lt_amp_c(), lt_amp_c(), lt_amp_c());
    lemma_char_data_run();
    assert forall|t: Seq<u32>| #[trigger] g(t) implies t.len() > 0 && !not_lt_amp()(t[0]) by {}
    lemma_det_run(cd, cd, not_lt_amp(), g);
    assert(det(e, cat(cd, g)));
    lemma_item_det(e, cat(cd, g));
    lemma_det_cat(it, cd, g);
    lemma_det_star(ic, h);
    lemma_det_cat(cd, star(ic), h);
}

/// Strings of a concatenation whose first part starts with `</` start with `</`.
proof fn lemma_lt_slash_cat(a: Lang, b: Lang)
    requires
        lt_slash(a),
    ensures
        lt_slash(cat(a, b)),
{
    assert forall|t: Seq<u32>| #[trigger] cat(a, b)(t) implies t.len() >= 2 && t[0] == 0x3C && t[1] == 0x2F by {
        assert(t.subrange(0, t.len() as int) =~= t);
        let m = lemma_mid(a, b, t, 0, t.len() as int);
        assert(t.subrange(0, m)[0] == t[0]);
        assert(t.subrange(0, m)[1] == t[1]);
    }
}

/// A name followed by a string that starts with white space, `/` or `>` ends at one place.
proof fn lemma_name_same(s: Seq<u32>, a: int, n1: int, j: int, x1: Lang, n2: int, m: int, x2: Lang)
    requires
        0 <= a <= n1 <= j <= s.len(),
        a <= n2 <= m <= s.len(),
        p_name_grammar()(s.subrange(a, n1)),
        x1(s.subrange(n1, j)),
        firsts(x1, sp_slash_gt_c()),
        p_name_grammar()(s.subrange(a, n2)),
        x2(s.subrange(n2, m)),
        firsts(x2, sp_slash_gt_c()),
    ensures
        n1 == n2,
{
    lemma_runs();
    assert forall|q: int| a <= q < n1 implies name_char()(#[trigger] s[q]) by {
        assert(s.subrange(a, n1)[q - a] == s[q]);
    }
    assert forall|q: int| a <= q < n2 implies name_char()(#[trigger] s[q]) by {
        assert(s.subrange(a, n2)[q - a] == s[q]);
    }
    assert(s.subrange(n1, j)[0] == s[n1]);
    assert(s.subrange(n2, m)[0] == s[n2]);
    crate::interp::tags::lemma_run_max(s, a, n1, n2, name_char());
}

/// After the same attributes, `S? '/>'` and `S? '>'` cannot both follow.
proof fn lemma_attrs_then_ends(s: Seq<u32>, n: int, t1: int, j: int, t2: int, m: int)
    requires
        0 <= n <= t1 <= j <= s.len(),
        n <= t2 <= m <= s.len(),
        star(s_attr())(s.subrange(n, t1)),
        close_slash()(s.subrange(t1, j)),
        star(s_attr())(s.subrange(n, t2)),
        cat(opt(p_s()), lit(str(">")))(s.subrange(t2, m)),
    ensures
        false,
{
    let close = cat(opt(p_s()), lit(str(">")));
    let ends = alt(close_slash(), close);
    let sl = |x: u32| x == 0x2F;
    reveal_strlit("/>");
    lemma_runs();
    lemma_firsts_lit(str("/>"), sl);
    lemma_ws_of_firsts(lit(str("/>")), sl);
    lemma_ws_cat_run(opt(p_s()), lit(str("/>")), sl);
    lemma_close_det(anything());
    lemma_ws_weaken(close_slash(), sl, slash_gt_c());
    lemma_ws_weaken(close, gt_c(), slash_gt_c());
    assert forall|t: Seq<u32>| #[trigger] ends(t) implies exists|q: int| ws_at(t, q) && slash_gt_c()(t[q]) by {
        if close_slash()(t) {
        } else {
        }
    }
    lemma_attrs_det(ends);
    lemma_starts(ends, s, t1, j);
    lemma_starts(ends, s, t2, m);
    lemma_det2(star(s_attr()), star(s_attr()), ends, s, n, t1, t2);
    lemma_excl(close_slash(), close, sl, gt_c(), s, t1, j, m);
}

/// An `EmptyElemTag` and an `STag` that start at one place: impossible.
proof fn lemma_empty_stag_at(s: Seq<u32>, i: int, j: int, m: int)
    requires
        0 <= i <= j <= s.len(),
        i <= m <= s.len(),
        p_empty_elem_tag()(s.subrange(i, j)),
        p_stag()(s.subrange(i, m)),
    ensures
        false,
{
    reveal_strlit("<");
    let close = cat(opt(p_s()), lit(str(">")));
    let tail1 = cat(star(s_attr()), close_slash());
    let tail2 = cat(star(s_attr()), close);
    let a1 = lemma_mid(lit(str("<")), cat(p_name_grammar(), tail1), s, i, j);
    let a2 = lemma_mid(lit(str("<")), cat(p_name_grammar(), tail2), s, i, m);
    assert(s.subrange(i, a1).len() == 1 && s.subrange(i, a2).len() == 1);
    let n1 = lemma_mid(p_name_grammar(), tail1, s, a1, j);
    let n2 = lemma_mid(p_name_grammar(), tail2, s, a2, m);
    lemma_close_slash_det(anything());
    lemma_close_det(anything());
    lemma_attribute_det(anything());
    lemma_firsts_star_cat(s_attr(), close_slash(), space(), sp_slash_gt_c(), sp_slash_gt_c());
    assert forall|x: u32| #[trigger] sp_gt_c()(x) implies sp_slash_gt_c()(x) by {}
    lemma_firsts_star_cat(s_attr(), close, space(), sp_slash_gt_c(), sp_slash_gt_c());
    lemma_name_same(s, a1, n1, j, tail1, n2, m, tail2);
    let t1 = lemma_mid(star(s_attr()), close_slash(), s, n1, j);
    let t2 = lemma_mid(star(s_attr()), close, s, n2, m);
    lemma_attrs_then_ends(s, n1, t1, j, t2, m);
}

/// An `EmptyElemTag` and an `STag` cannot start at one place.
proof fn lemma_empty_vs_stag(r: Lang)
    ensures
        excl(p_empty_elem_tag(), cat(p_stag(), r)),
{
    reveal(excl);
    assert forall|s: Seq<u32>, i: int, j: int, e: int|
        0 <= i <= j <= s.len() && i <= e <= s.len() && p_empty_elem_tag()(s.subrange(i, j)) && cat(p_stag(), r)(
            s.subrange(i, e),
        ) implies false by {
        let m = lemma_mid(p_stag(), r, s, i, e);
        lemma_empty_stag_at(s, i, j, m);
    }
}

/// A string of `'<' X` where `X` starts with a name starts with `<` and a name start character.
proof fn lemma_lt_name(x: Lang, b: Lang, t: Seq<u32>)
    requires
        cat(lit(str("<")), cat(p_name_grammar(), x))(t),
    ensures
        t.len() >= 2 && t[0] == 0x3C && name_start_char()(t[1]),
{
    reveal_strlit("<");
    lemma_firsts_basic();
    lemma_firsts_cat(p_name_grammar(), x, name_start_char());
    crate::interp::grammar::lemma_cat_lit_left(str("<"), cat(p_name_grammar(), x), t);
    let u = t.subrange(1, t.len() as int);
    assert(u[0] == t[1]);
    assert(t.subrange(0, 1)[0] == t[0]);
}

/// Every string of [39] (with any inner `element`) starts with a tag.
proof fn lemma_element_with_like(e: Lang)
    ensures
        elem_like(element_with(e)),
{
    assert forall|t: Seq<u32>| #[trigger] element_with(e)(t) implies t.len() >= 2 && t[0] == 0x3C && name_start_char()(t[1]) by {
        if p_empty_elem_tag()(t) {
            lemma_lt_name(cat(star(s_attr()), close_slash()), anything(), t);
        } else {
            assert(t.subrange(0, t.len() as int) =~= t);
            let m = lemma_mid(p_stag(), cat(content_with(e), p_etag()), t, 0, t.len() as int);
            let tag = t.subrange(0, m);
            lemma_lt_name(cat(star(s_attr()), cat(opt(p_s()), lit(str(">")))), anything(), tag);
            assert(tag[0] == t[0] && tag[1] == t[1]);
        }
    }
}

/// [42] `ETag` strings start with `</`.
proof fn lemma_etag_lt_slash()
    ensures
        lt_slash(p_etag()),
{
    reveal_strlit("</");
    assert forall|t: Seq<u32>| #[trigger] p_etag()(t) implies t.len() >= 2 && t[0] == 0x3C && t[1] == 0x2F by {
        let b = cat(p_name_grammar(), cat(opt(p_s()), lit(str(">"))));
        lemma_prefix(str("</"), b, t, 0);
        lemma_prefix(str("</"), b, t, 1);
    }
}

/// [39] ends at one place when its inner elements do.
pub proof fn lemma_element_with_det(e: Lang)
    requires
        forall|f: Lang| #[trigger] det(e, f),
        elem_like(e),
    ensures
        forall|f: Lang| #[trigger] det(element_with(e), f),
        elem_like(element_with(e)),
{
    lemma_element_with_like(e);
    assert forall|f: Lang| #[trigger] det(element_with(e), f) by {
        let ce = cat(content_with(e), p_etag());
        let h = cat(p_etag(), f);
        lemma_etag_lt_slash();
        lemma_lt_slash_cat(p_etag(), f);
        lemma_content_det(e, h);
        lemma_tags_det(f);
        lemma_det_cat(content_with(e), p_etag(), f);
        lemma_tags_det(cat(ce, f));
        lemma_det_cat(p_stag(), ce, f);
        lemma_empty_vs_stag(ce);
        lemma_det2_of_excl(p_empty_elem_tag(), cat(p_stag(), ce), f);
        lemma_det_alt(p_empty_elem_tag(), cat(p_stag(), ce), f);
    }
}

/// [39] `element`, nested at most `d` deep, ends at one place, whatever follows it, and starts
/// with a tag.
pub proof fn lemma_element_at_det(d: nat)
    ensures
        forall|f: Lang| #[trigger] det(element_at(d), f),
        elem_like(element_at(d)),
    decreases d,
{
    if d == 0 {
        assert forall|f: Lang| #[trigger] det(element_at(d), f) by {
            reveal(det2);
        }
    } else {
        lemma_element_at_det((d - 1) as nat);
        lemma_element_with_det(element_at((d - 1) as nat));
        assert(element_at(d) == element_with(element_at((d - 1) as nat)));
    }
}

// --- Traces that end at one place, up to `merge_text` --------------------------------------------

/// A trace of `a` that starts at one place, followed by a string of `f`, ends at one place, and
/// any two such traces have the same `merge_text`.
#[verifier::opaque]
pub open spec fn tu(a: Traced<RawNode>, f: Lang) -> bool {
    forall|s: Seq<u32>, i: int, j: int, k: int, o1: Seq<RawNode>, o2: Seq<RawNode>|
        #![trigger a(s.subrange(i, j), o1), a(s.subrange(i, k), o2), starts(f, s, j), starts(f, s, k)]
        0 <= i <= j <= s.len() && i <= k <= s.len() && a(s.subrange(i, j), o1) && a(s.subrange(i, k), o2) && starts(f, s, j)
            && starts(f, s, k) ==> j == k && merge_text(o1) == merge_text(o2)
}

/// The strings of `a` are in `l`.
pub open spec fn tl(a: Traced<RawNode>, l: Lang) -> bool {
    forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] a(s, o) ==> l(s)
}

/// Any two traces of `a` of one string have the same `merge_text`.
pub open spec fn tfun(a: Traced<RawNode>) -> bool {
    forall|s: Seq<u32>, o1: Seq<RawNode>, o2: Seq<RawNode>| #[trigger] a(s, o1) && #[trigger] a(s, o2) ==> merge_text(o1) == merge_text(o2)
}

pub proof fn lemma_tu(a: Traced<RawNode>, f: Lang, s: Seq<u32>, i: int, j: int, k: int, o1: Seq<RawNode>, o2: Seq<RawNode>)
    requires
        tu(a, f),
        0 <= i <= j <= s.len(),
        i <= k <= s.len(),
        a(s.subrange(i, j), o1),
        a(s.subrange(i, k), o2),
        starts(f, s, j),
        starts(f, s, k),
    ensures
        j == k,
        merge_text(o1) == merge_text(o2),
{
    reveal(tu);
}

/// A traced language whose language ends at one place and whose traces of a string agree.
pub proof fn lemma_tu_of_det(a: Traced<RawNode>, l: Lang, f: Lang)
    requires
        tl(a, l),
        det(l, f),
        tfun(a),
    ensures
        tu(a, f),
{
    reveal(tu);
    assert forall|s: Seq<u32>, i: int, j: int, k: int, o1: Seq<RawNode>, o2: Seq<RawNode>|
        #![trigger a(s.subrange(i, j), o1), a(s.subrange(i, k), o2), starts(f, s, j), starts(f, s, k)]
        0 <= i <= j <= s.len() && i <= k <= s.len() && a(s.subrange(i, j), o1) && a(s.subrange(i, k), o2) && starts(f, s, j)
            && starts(f, s, k) implies j == k && merge_text(o1) == merge_text(o2) by {
        lemma_det2(l, l, f, s, i, j, k);
    }
}

/// `t_lang`.
pub proof fn lemma_tl_lang(l: Lang, out: spec_fn(Seq<u32>) -> Seq<RawNode>)
    ensures
        tl(t_lang(l, out), l),
        tfun(t_lang(l, out)),
{
}

/// `t_cat`.
pub proof fn lemma_tu_cat(a: Traced<RawNode>, b: Traced<RawNode>, la: Lang, lb: Lang, f: Lang)
    requires
        tl(a, la),
        tl(b, lb),
        tu(a, cat(lb, f)),
        tu(b, f),
    ensures
        tu(t_cat(a, b), f),
        tl(t_cat(a, b), cat(la, lb)),
{
    reveal(tu);
    assert forall|s: Seq<u32>, i: int, j: int, k: int, o1: Seq<RawNode>, o2: Seq<RawNode>|
        #![trigger t_cat(a, b)(s.subrange(i, j), o1), t_cat(a, b)(s.subrange(i, k), o2), starts(f, s, j), starts(f, s, k)]
        0 <= i <= j <= s.len() && i <= k <= s.len() && t_cat(a, b)(s.subrange(i, j), o1) && t_cat(a, b)(s.subrange(i, k), o2)
            && starts(f, s, j) && starts(f, s, k) implies j == k && merge_text(o1) == merge_text(o2) by {
        let (m1, q1) = lemma_t_mid(a, b, s, i, j, o1);
        let (m2, q2) = lemma_t_mid(a, b, s, i, k, o2);
        lemma_starts_cat(lb, f, s, m1, j);
        lemma_starts_cat(lb, f, s, m2, k);
        lemma_tu(a, cat(lb, f), s, i, m1, m2, o1.subrange(0, q1), o2.subrange(0, q2));
        lemma_tu(b, f, s, m1, j, k, o1.subrange(q1, o1.len() as int), o2.subrange(q2, o2.len() as int));
        assert(o1 =~= o1.subrange(0, q1) + o1.subrange(q1, o1.len() as int));
        assert(o2 =~= o2.subrange(0, q2) + o2.subrange(q2, o2.len() as int));
        lemma_mt_cong(o1.subrange(0, q1), o2.subrange(0, q2), o1.subrange(q1, o1.len() as int), o2.subrange(q2, o2.len() as int));
    }
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] t_cat(a, b)(s, o) implies cat(la, lb)(s) by {
        assert(s.subrange(0, s.len() as int) =~= s);
        let (m, q) = lemma_t_mid(a, b, s, 0, s.len() as int, o);
    }
}

/// `t_alt`.
pub proof fn lemma_tu_alt(a: Traced<RawNode>, b: Traced<RawNode>, la: Lang, lb: Lang, f: Lang)
    requires
        tl(a, la),
        tl(b, lb),
        tu(a, f),
        tu(b, f),
        excl(la, lb),
    ensures
        tu(t_alt(a, b), f),
        tl(t_alt(a, b), alt(la, lb)),
{
    reveal(tu);
    assert forall|s: Seq<u32>, i: int, j: int, k: int, o1: Seq<RawNode>, o2: Seq<RawNode>|
        #![trigger t_alt(a, b)(s.subrange(i, j), o1), t_alt(a, b)(s.subrange(i, k), o2), starts(f, s, j), starts(f, s, k)]
        0 <= i <= j <= s.len() && i <= k <= s.len() && t_alt(a, b)(s.subrange(i, j), o1) && t_alt(a, b)(s.subrange(i, k), o2)
            && starts(f, s, j) && starts(f, s, k) implies j == k && merge_text(o1) == merge_text(o2) by {
        if a(s.subrange(i, j), o1) && a(s.subrange(i, k), o2) {
        } else if b(s.subrange(i, j), o1) && b(s.subrange(i, k), o2) {
        } else if a(s.subrange(i, j), o1) {
            lemma_excl_use(la, lb, s, i, j, k);
        } else {
            lemma_excl_use(la, lb, s, i, k, j);
        }
    }
}

/// `t_opt`.
pub proof fn lemma_tu_opt(a: Traced<RawNode>, la: Lang, f: Lang)
    requires
        tl(a, la),
        tu(a, f),
        excl(la, f),
    ensures
        tu(t_opt(a), f),
        tl(t_opt(a), opt(la)),
{
    reveal(tu);
    assert forall|s: Seq<u32>, i: int, j: int, k: int, o1: Seq<RawNode>, o2: Seq<RawNode>|
        #![trigger t_opt(a)(s.subrange(i, j), o1), t_opt(a)(s.subrange(i, k), o2), starts(f, s, j), starts(f, s, k)]
        0 <= i <= j <= s.len() && i <= k <= s.len() && t_opt(a)(s.subrange(i, j), o1) && t_opt(a)(s.subrange(i, k), o2)
            && starts(f, s, j) && starts(f, s, k) implies j == k && merge_text(o1) == merge_text(o2) by {
        if a(s.subrange(i, j), o1) && a(s.subrange(i, k), o2) {
        } else if a(s.subrange(i, k), o2) {
            let e = choose|e: int| j <= e <= s.len() && #[trigger] f(s.subrange(j, e));
            lemma_excl_use(la, f, s, i, k, e);
        } else if a(s.subrange(i, j), o1) {
            let e = choose|e: int| k <= e <= s.len() && #[trigger] f(s.subrange(k, e));
            lemma_excl_use(la, f, s, i, j, e);
        } else {
            assert(o1 =~= o2);
        }
    }
}

/// The strings of `t_star(a)` are in `star(la)`.
proof fn lemma_tl_star_at(a: Traced<RawNode>, la: Lang, s: Seq<u32>, o: Seq<RawNode>)
    requires
        tl(a, la),
        in_t_star(a, s, o),
    ensures
        in_star(la, s),
    decreases s.len(),
{
    if s.len() > 0 {
        let (i, j) = choose|i: int, j: int|
            1 <= i <= s.len() && 0 <= j <= o.len() && #[trigger] a(s.subrange(0, i), o.subrange(0, j)) && in_t_star(
                a,
                s.subrange(i, s.len() as int),
                o.subrange(j, o.len() as int),
            );
        lemma_tl_star_at(a, la, s.subrange(i, s.len() as int), o.subrange(j, o.len() as int));
        assert(la(s.subrange(0, i)));
    }
}

/// The first piece of a `t_star` match of `s[i..j]`.
proof fn lemma_star_piece(a: Traced<RawNode>, s: Seq<u32>, i: int, j: int, o: Seq<RawNode>) -> (res: (int, Seq<RawNode>))
    requires
        0 <= i < j <= s.len(),
        in_t_star(a, s.subrange(i, j), o),
    ensures
        i < res.0 <= j,
        a(s.subrange(i, res.0), res.1),
        res.1.len() <= o.len(),
        o.subrange(0, res.1.len() as int) == res.1,
        in_t_star(a, s.subrange(res.0, j), o.subrange(res.1.len() as int, o.len() as int)),
{
    let u = s.subrange(0, j);
    assert(u.subrange(i, u.len() as int) =~= s.subrange(i, j));
    let (p, oo) = lemma_t_star_first(a, u, i, o);
    assert(u.subrange(i, p) =~= s.subrange(i, p));
    assert(u.subrange(p, u.len() as int) =~= s.subrange(p, j));
    (p, oo)
}

/// The induction of `lemma_tu_star`.
proof fn lemma_tu_star_at(
    a: Traced<RawNode>,
    la: Lang,
    f: Lang,
    s: Seq<u32>,
    i: int,
    j: int,
    k: int,
    o1: Seq<RawNode>,
    o2: Seq<RawNode>,
)
    requires
        tl(a, la),
        tu(a, cat(star(la), f)),
        excl(la, f),
        0 <= i <= j <= s.len(),
        i <= k <= s.len(),
        in_t_star(a, s.subrange(i, j), o1),
        in_t_star(a, s.subrange(i, k), o2),
        starts(f, s, j),
        starts(f, s, k),
    ensures
        j == k,
        merge_text(o1) == merge_text(o2),
    decreases j - i + k - i,
{
    if j == i && k == i {
    } else if j == i {
        let (p, oo) = lemma_star_piece(a, s, i, k, o2);
        let e = choose|e: int| j <= e <= s.len() && #[trigger] f(s.subrange(j, e));
        lemma_excl_use(la, f, s, i, p, e);
    } else if k == i {
        let (p, oo) = lemma_star_piece(a, s, i, j, o1);
        let e = choose|e: int| k <= e <= s.len() && #[trigger] f(s.subrange(k, e));
        lemma_excl_use(la, f, s, i, p, e);
    } else {
        let (p1, a1) = lemma_star_piece(a, s, i, j, o1);
        let (p2, a2) = lemma_star_piece(a, s, i, k, o2);
        let r1 = o1.subrange(a1.len() as int, o1.len() as int);
        let r2 = o2.subrange(a2.len() as int, o2.len() as int);
        lemma_tl_star_at(a, la, s.subrange(p1, j), r1);
        lemma_tl_star_at(a, la, s.subrange(p2, k), r2);
        lemma_starts_cat(star(la), f, s, p1, j);
        lemma_starts_cat(star(la), f, s, p2, k);
        lemma_tu(a, cat(star(la), f), s, i, p1, p2, a1, a2);
        lemma_tu_star_at(a, la, f, s, p1, j, k, r1, r2);
        assert(o1 =~= a1 + r1);
        assert(o2 =~= a2 + r2);
        lemma_mt_cong(a1, a2, r1, r2);
    }
}

/// `t_star`.
pub proof fn lemma_tu_star(a: Traced<RawNode>, la: Lang, f: Lang)
    requires
        tl(a, la),
        tu(a, cat(star(la), f)),
        excl(la, f),
    ensures
        tu(t_star(a), f),
        tl(t_star(a), star(la)),
{
    reveal(tu);
    assert forall|s: Seq<u32>, i: int, j: int, k: int, o1: Seq<RawNode>, o2: Seq<RawNode>|
        #![trigger t_star(a)(s.subrange(i, j), o1), t_star(a)(s.subrange(i, k), o2), starts(f, s, j), starts(f, s, k)]
        0 <= i <= j <= s.len() && i <= k <= s.len() && t_star(a)(s.subrange(i, j), o1) && t_star(a)(s.subrange(i, k), o2)
            && starts(f, s, j) && starts(f, s, k) implies j == k && merge_text(o1) == merge_text(o2) by {
        lemma_tu_star_at(a, la, f, s, i, j, k, o1, o2);
    }
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] t_star(a)(s, o) implies star(la)(s) by {
        lemma_tl_star_at(a, la, s, o);
    }
}

/// A wrapper that gives one node for inner traces with the same `merge_text`.
pub open spec fn wfun(w: spec_fn(Seq<u32>, Seq<RawNode>, RawNode) -> bool) -> bool {
    forall|s: Seq<u32>, i1: Seq<RawNode>, i2: Seq<RawNode>, x1: RawNode, x2: RawNode|
        #[trigger] w(s, i1, x1) && #[trigger] w(s, i2, x2) && merge_text(i1) == merge_text(i2) ==> x1 == x2
}

/// `t_wrap`.
pub proof fn lemma_tu_wrap(a: Traced<RawNode>, la: Lang, w: spec_fn(Seq<u32>, Seq<RawNode>, RawNode) -> bool, f: Lang)
    requires
        tl(a, la),
        tu(a, f),
        wfun(w),
    ensures
        tu(t_wrap(a, w), f),
        tl(t_wrap(a, w), la),
{
    reveal(tu);
    assert forall|s: Seq<u32>, i: int, j: int, k: int, o1: Seq<RawNode>, o2: Seq<RawNode>|
        #![trigger t_wrap(a, w)(s.subrange(i, j), o1), t_wrap(a, w)(s.subrange(i, k), o2), starts(f, s, j), starts(f, s, k)]
        0 <= i <= j <= s.len() && i <= k <= s.len() && t_wrap(a, w)(s.subrange(i, j), o1) && t_wrap(a, w)(s.subrange(i, k), o2)
            && starts(f, s, j) && starts(f, s, k) implies j == k && merge_text(o1) == merge_text(o2) by {
        let (n1, x1) = choose|n1: Seq<RawNode>, x1: RawNode| #[trigger] a(s.subrange(i, j), n1) && #[trigger] w(s.subrange(i, j), n1, x1) && o1 == seq![x1];
        let (n2, x2) = choose|n2: Seq<RawNode>, x2: RawNode| #[trigger] a(s.subrange(i, k), n2) && #[trigger] w(s.subrange(i, k), n2, x2) && o2 == seq![x2];
        lemma_tu(a, f, s, i, j, k, n1, n2);
    }
}

/// `t_opt(t_lang(CharData, text_leaf))` before a string that starts with `<` or `&`.
pub proof fn lemma_tu_char_data(f: Lang)
    requires
        firsts(f, lt_amp_c()),
    ensures
        tu(t_opt(t_lang(p_char_data(), text_leaf())), f),
        tl(t_opt(t_lang(p_char_data(), text_leaf())), opt(p_char_data())),
{
    let cd = opt(p_char_data());
    let a = t_opt(t_lang(p_char_data(), text_leaf()));
    lemma_char_data_run();
    assert forall|t: Seq<u32>| #[trigger] f(t) implies t.len() > 0 && !not_lt_amp()(t[0]) by {}
    lemma_det_run(cd, cd, not_lt_amp(), f);
    reveal(tu);
    assert forall|s: Seq<u32>, i: int, j: int, k: int, o1: Seq<RawNode>, o2: Seq<RawNode>|
        #![trigger a(s.subrange(i, j), o1), a(s.subrange(i, k), o2), starts(f, s, j), starts(f, s, k)]
        0 <= i <= j <= s.len() && i <= k <= s.len() && a(s.subrange(i, j), o1) && a(s.subrange(i, k), o2) && starts(f, s, j)
            && starts(f, s, k) implies j == k && merge_text(o1) == merge_text(o2) by {
        lemma_det2(cd, cd, f, s, i, j, k);
        let w = s.subrange(i, j);
        lemma_mt_unfold(seq![RawNode::Text(w)]);
        assert(seq![RawNode::Text(w)].subrange(1, 1) =~= Seq::<RawNode>::empty());
        if o1.len() == 0 {
            assert(o1 =~= Seq::<RawNode>::empty());
        }
        if o2.len() == 0 {
            assert(o2 =~= Seq::<RawNode>::empty());
        }
    }
}

// --- Items as nodes ------------------------------------------------------------------------------

/// The items of [43] traced to nodes, as in `tree::tree_content_with`, with `ec` for a reference to
/// an entity and `el` for an element.
pub open spec fn item_t(ec: Traced<RawNode>, el: Traced<RawNode>) -> Traced<RawNode> {
    t_alt(
        el,
        t_alt(
            reference_t(char_leaf(), ec),
            t_alt(t_lang(p_cd_sect(), cdata_leaf()), t_alt(pi_leaf(), t_lang(p_comment(), comment_leaf()))),
        ),
    )
}

/// The items cannot start at one place.
proof fn lemma_items_excl(e: Lang)
    requires
        elem_like(e),
    ensures
        excl(p_pi(), p_comment()),
        excl(p_cd_sect(), alt(p_pi(), p_comment())),
        excl(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment()))),
        excl(e, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
{
    let (r, cd, pi, cm) = (p_reference(), p_cd_sect(), p_pi(), p_comment());
    let lt = |x: u32| x == 0x3C;
    let amp = |x: u32| x == 0x26;
    let ns = name_start_char();
    let bang = |x: u32| x == 0x21;
    let qm = |x: u32| x == 0x3F;
    let lsq = |x: u32| x == 0x5B;
    let dash = |x: u32| x == 0x2D;
    assert forall|t: Seq<u32>| #[trigger] r(t) implies t.len() > 0 && amp(t[0]) by {
        lemma_item_starts(t);
    }
    assert forall|t: Seq<u32>| #[trigger] cd(t) implies t.len() > 2 && lt(t[0]) && bang(t[1]) && lsq(t[2]) by {
        lemma_item_starts(t);
    }
    assert forall|t: Seq<u32>| #[trigger] pi(t) implies t.len() > 1 && lt(t[0]) && qm(t[1]) by {
        lemma_item_starts(t);
    }
    assert forall|t: Seq<u32>| #[trigger] cm(t) implies t.len() > 2 && lt(t[0]) && bang(t[1]) && dash(t[2]) by {
        lemma_item_starts(t);
    }
    assert forall|t: Seq<u32>| #[trigger] e(t) implies t.len() > 1 && lt(t[0]) && ns(t[1]) by {}
    lemma_excl_at(e, r, 0, lt, amp);
    lemma_excl_at(e, cd, 1, ns, bang);
    lemma_excl_at(e, pi, 1, ns, qm);
    lemma_excl_at(e, cm, 1, ns, bang);
    lemma_excl_at(r, cd, 0, amp, lt);
    lemma_excl_at(r, pi, 0, amp, lt);
    lemma_excl_at(r, cm, 0, amp, lt);
    lemma_excl_at(cd, pi, 1, bang, qm);
    lemma_excl_at(cd, cm, 2, lsq, dash);
    lemma_excl_at(pi, cm, 1, qm, bang);
    lemma_excl_alt_right(cd, pi, cm);
    lemma_excl_alt_right(r, pi, cm);
    lemma_excl_alt_right(r, cd, alt(pi, cm));
    lemma_excl_alt_right(e, pi, cm);
    lemma_excl_alt_right(e, cd, alt(pi, cm));
    lemma_excl_alt_right(e, r, alt(cd, alt(pi, cm)));
}

/// A sublanguage of one that ends at one place ends at one place.
pub proof fn lemma_det_sub(l1: Lang, l2: Lang, f: Lang)
    requires
        forall|t: Seq<u32>| #[trigger] l1(t) ==> l2(t),
        det(l2, f),
    ensures
        det(l1, f),
{
    reveal(det2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && l1(s.subrange(i, j)) && l1(s.subrange(i, k)) && starts(f, s, j) && starts(
            f,
            s,
            k,
        ) implies j == k by {
        lemma_det2(l2, l2, f, s, i, j, k);
    }
}

/// An entity reference and a character reference cannot start at one place.
proof fn lemma_refs_excl()
    ensures
        excl(p_entity_ref(), p_char_ref()),
{
    reveal_strlit("&");
    reveal_strlit("&#");
    reveal_strlit("&#x");
    lemma_firsts_basic();
    let ns = name_start_char();
    let hash = |x: u32| x == 0x23;
    assert forall|t: Seq<u32>| #[trigger] p_entity_ref()(t) implies t.len() > 1 && ns(t[1]) by {
        let b = cat(p_name_grammar(), lit(str(";")));
        lemma_firsts_cat(p_name_grammar(), lit(str(";")), ns);
        crate::interp::grammar::lemma_cat_lit_left(str("&"), b, t);
        assert(t.subrange(1, t.len() as int)[0] == t[1]);
    }
    assert forall|t: Seq<u32>| #[trigger] p_char_ref()(t) implies t.len() > 1 && hash(t[1]) by {
        let b1 = cat(plus(class(crate::prolog::digit())), lit(str(";")));
        let b2 = cat(plus(class(crate::references::hex_digit())), lit(str(";")));
        if cat(lit(str("&#")), b1)(t) {
            lemma_prefix(str("&#"), b1, t, 1);
        } else {
            lemma_prefix(str("&#x"), b2, t, 1);
        }
    }
    lemma_excl_at(p_entity_ref(), p_char_ref(), 1, ns, hash);
}

/// A PI's node is its parts.
proof fn lemma_pi_leaf()
    ensures
        tl(pi_leaf(), p_pi()),
        tfun(pi_leaf()),
{
    assert forall|s: Seq<u32>, o1: Seq<RawNode>, o2: Seq<RawNode>| #[trigger] pi_leaf()(s, o1) && #[trigger] pi_leaf()(s, o2) implies merge_text(
        o1,
    ) == merge_text(o2) by {
        let (t1, c1) = choose|t: Seq<u32>, c: Seq<u32>| #[trigger] pi_parts(s, t, c) && o1 == seq![RawNode::Pi(t, c)];
        let (t2, c2) = choose|t: Seq<u32>, c: Seq<u32>| #[trigger] pi_parts(s, t, c) && o2 == seq![RawNode::Pi(t, c)];
        crate::interp::tree::lemma_pi_parts_unique(s, t1, c1, t2, c2);
    }
}

/// An item ends at one place, and its traces have the same `merge_text`.
pub proof fn lemma_tu_item(ec: Traced<RawNode>, el: Traced<RawNode>, e: Lang, f: Lang)
    requires
        tl(ec, p_entity_ref()),
        tfun(ec),
        tl(el, e),
        tu(el, f),
        elem_like(e),
    ensures
        tu(item_t(ec, el), f),
        tl(item_t(ec, el), item_with(e)),
{
    let crt = t_lang(p_char_ref(), char_leaf());
    let cdt = t_lang(p_cd_sect(), cdata_leaf());
    let cmt = t_lang(p_comment(), comment_leaf());
    lemma_reference_det(f);
    lemma_det_sub(p_entity_ref(), p_reference(), f);
    lemma_det_sub(p_char_ref(), p_reference(), f);
    lemma_cd_sect_det(f);
    lemma_pi_det(f);
    lemma_comment_det(f);
    lemma_tl_lang(p_char_ref(), char_leaf());
    lemma_tl_lang(p_cd_sect(), cdata_leaf());
    lemma_tl_lang(p_comment(), comment_leaf());
    lemma_pi_leaf();
    lemma_tu_of_det(ec, p_entity_ref(), f);
    lemma_tu_of_det(crt, p_char_ref(), f);
    lemma_tu_of_det(cdt, p_cd_sect(), f);
    lemma_tu_of_det(cmt, p_comment(), f);
    lemma_tu_of_det(pi_leaf(), p_pi(), f);
    lemma_refs_excl();
    lemma_items_excl(e);
    lemma_tu_alt(ec, crt, p_entity_ref(), p_char_ref(), f);
    lemma_tu_alt(pi_leaf(), cmt, p_pi(), p_comment(), f);
    lemma_tu_alt(cdt, t_alt(pi_leaf(), cmt), p_cd_sect(), alt(p_pi(), p_comment()), f);
    lemma_tu_alt(
        reference_t(char_leaf(), ec),
        t_alt(cdt, t_alt(pi_leaf(), cmt)),
        p_reference(),
        alt(p_cd_sect(), alt(p_pi(), p_comment())),
        f,
    );
    lemma_tu_alt(
        el,
        t_alt(reference_t(char_leaf(), ec), t_alt(cdt, t_alt(pi_leaf(), cmt))),
        e,
        alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment()))),
        f,
    );
}

// --- Content and elements as nodes ---------------------------------------------------------------

/// [43] `content` traced to nodes ends at one place before a string that starts with `</`, and
/// its traces have the same `merge_text`.
pub proof fn lemma_tu_content(ec: Traced<RawNode>, el: Traced<RawNode>, e: Lang, h: Lang)
    requires
        tl(ec, p_entity_ref()),
        tfun(ec),
        tl(el, e),
        forall|f: Lang| #[trigger] tu(el, f),
        elem_like(e),
        lt_slash(h),
    ensures
        tu(tree_content_with(ec, el), h),
        tl(tree_content_with(ec, el), content_with(e)),
{
    let cdl = opt(p_char_data());
    let cdt = t_opt(t_lang(p_char_data(), text_leaf()));
    let it = item_t(ec, el);
    let ict = t_cat(it, cdt);
    let lic = cat(item_with(e), cdl);
    let g = cat(star(lic), h);
    lemma_item_vs_etag(e, h);
    lemma_excl_cat_left(item_with(e), cdl, h);
    lemma_firsts_cat(item_with(e), cdl, lt_amp_c());
    assert(firsts(h, lt_amp_c()));
    lemma_firsts_star_cat(lic, h, lt_amp_c(), lt_amp_c(), lt_amp_c());
    lemma_tu_char_data(g);
    assert(tu(el, cat(cdl, g)));
    lemma_tu_item(ec, el, e, cat(cdl, g));
    lemma_tu_cat(it, cdt, item_with(e), cdl, g);
    lemma_tu_star(ict, lic, h);
    lemma_tu_cat(cdt, t_star(ict), cdl, star(lic), h);
}

/// The element node of a start tag's attributes and merged content is one node.
proof fn lemma_element_node_fun(ctx: TreeCtx, s: Seq<u32>, i1: Seq<RawNode>, i2: Seq<RawNode>, x1: RawNode, x2: RawNode)
    requires
        element_node(ctx, s, i1, x1),
        element_node(ctx, s, i2, x2),
        merge_text(i1) == merge_text(i2),
    ensures
        x1 == x2,
{
    let e1 = choose|e: RawElement|
        #![trigger tag_attributes(ctx, s, e.name, e.attributes)]
        x1 == RawNode::Element(e) && tag_attributes(ctx, s, e.name, e.attributes) && e.children == merge_text(i1);
    let e2 = choose|e: RawElement|
        #![trigger tag_attributes(ctx, s, e.name, e.attributes)]
        x2 == RawNode::Element(e) && tag_attributes(ctx, s, e.name, e.attributes) && e.children == merge_text(i2);
    crate::interp::attrs::lemma_tag_attributes_unique(ctx, s, e1.name, e1.attributes, e2.name, e2.attributes);
    assert(e1 == e2);
}

/// The two wrappers of `tree::tree_element_with` give one node.
proof fn lemma_element_wrappers(ctx: TreeCtx)
    ensures
        wfun(|s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x)),
        wfun(
            |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
        ),
{
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    assert forall|s: Seq<u32>, i1: Seq<RawNode>, i2: Seq<RawNode>, x1: RawNode, x2: RawNode|
        #[trigger] w1(s, i1, x1) && #[trigger] w1(s, i2, x2) && merge_text(i1) == merge_text(i2) implies x1 == x2 by {
        lemma_element_node_fun(ctx, s, i1, i2, x1, x2);
    }
    assert forall|s: Seq<u32>, i1: Seq<RawNode>, i2: Seq<RawNode>, x1: RawNode, x2: RawNode|
        #[trigger] w2(s, i1, x1) && #[trigger] w2(s, i2, x2) && merge_text(i1) == merge_text(i2) implies x1 == x2 by {
        let a = choose|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), i1, x1);
        let b = choose|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), i2, x2);
        lemma_tags_det(anything());
        lemma_starts(anything(), s, a, a);
        lemma_starts(anything(), s, b, b);
        lemma_det2(p_stag(), p_stag(), anything(), s, 0, a, b);
        lemma_element_node_fun(ctx, s.subrange(0, a), i1, i2, x1, x2);
    }
}

/// [39] traced to one node ends at one place, whatever follows it, and has one trace.
pub proof fn lemma_tu_element_with(ctx: TreeCtx, ec: Traced<RawNode>, el: Traced<RawNode>, e: Lang)
    requires
        tl(ec, p_entity_ref()),
        tfun(ec),
        tl(el, e),
        forall|f: Lang| #[trigger] tu(el, f),
        elem_like(e),
    ensures
        forall|f: Lang| #[trigger] tu(tree_element_with(ctx, ec, el), f),
        tl(tree_element_with(ctx, ec, el), element_with(e)),
{
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    lemma_element_wrappers(ctx);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let et = t_lang(p_etag(), nothing::<RawNode>());
    let ct = tree_content_with(ec, el);
    let ce = cat(content_with(e), p_etag());
    let inner2 = t_cat(st, t_cat(ct, et));
    lemma_tl_lang(p_empty_elem_tag(), nothing::<RawNode>());
    lemma_tl_lang(p_stag(), nothing::<RawNode>());
    lemma_tl_lang(p_etag(), nothing::<RawNode>());
    lemma_empty_vs_stag(ce);
    lemma_etag_lt_slash();
    assert forall|f: Lang| #[trigger] tu(tree_element_with(ctx, ec, el), f) by {
        let h = cat(p_etag(), f);
        lemma_lt_slash_cat(p_etag(), f);
        lemma_tu_content(ec, el, e, h);
        lemma_tags_det(f);
        lemma_tags_det(cat(ce, f));
        lemma_tu_of_det(a1, p_empty_elem_tag(), f);
        lemma_tu_of_det(et, p_etag(), f);
        lemma_tu_of_det(st, p_stag(), cat(ce, f));
        lemma_tu_cat(ct, et, content_with(e), p_etag(), f);
        lemma_tu_cat(st, t_cat(ct, et), p_stag(), ce, f);
        lemma_tu_wrap(a1, p_empty_elem_tag(), w1, f);
        lemma_tu_wrap(inner2, cat(p_stag(), ce), w2, f);
        lemma_tu_alt(t_wrap(a1, w1), t_wrap(inner2, w2), p_empty_elem_tag(), cat(p_stag(), ce), f);
    }
    let f = anything();
    let h = cat(p_etag(), f);
    lemma_lt_slash_cat(p_etag(), f);
    lemma_tu_content(ec, el, e, h);
    lemma_tags_det(f);
    lemma_tags_det(cat(ce, f));
    lemma_tu_of_det(a1, p_empty_elem_tag(), f);
    lemma_tu_of_det(et, p_etag(), f);
    lemma_tu_of_det(st, p_stag(), cat(ce, f));
    lemma_tu_cat(ct, et, content_with(e), p_etag(), f);
    lemma_tu_cat(st, t_cat(ct, et), p_stag(), ce, f);
    lemma_tu_wrap(a1, p_empty_elem_tag(), w1, f);
    lemma_tu_wrap(inner2, cat(p_stag(), ce), w2, f);
    lemma_tu_alt(t_wrap(a1, w1), t_wrap(inner2, w2), p_empty_elem_tag(), cat(p_stag(), ce), f);
}

/// [39] traced to nodes, nested at most `d` deep, ends at one place and has one trace, when the
/// references in it do.
pub proof fn lemma_tu_element_at(ctx: TreeCtx, ec: Traced<RawNode>, d: nat)
    requires
        tl(ec, p_entity_ref()),
        tfun(ec),
    ensures
        forall|f: Lang| #[trigger] tu(tree_element_at(ctx, ec, d), f),
        tl(tree_element_at(ctx, ec, d), element_at(d)),
    decreases d,
{
    if d == 0 {
        assert forall|f: Lang| #[trigger] tu(tree_element_at(ctx, ec, d), f) by {
            reveal(tu);
        }
    } else {
        lemma_tu_element_at(ctx, ec, (d - 1) as nat);
        lemma_element_at_det((d - 1) as nat);
        lemma_tu_element_with(ctx, ec, tree_element_at(ctx, ec, (d - 1) as nat), element_at((d - 1) as nat));
        assert(tree_element_at(ctx, ec, d) == tree_element_with(ctx, ec, tree_element_at(ctx, ec, (d - 1) as nat)));
        assert(element_at(d) == element_with(element_at((d - 1) as nat)));
    }
}

// --- Replacement texts and references ------------------------------------------------------------

/// The content of a whole string, read with elements nested at most `d` deep, has one trace up
/// to `merge_text`.
pub proof fn lemma_content_whole(ctx: TreeCtx, ec: Traced<RawNode>, d: nat, r: Seq<u32>, o1: Seq<RawNode>, o2: Seq<RawNode>)
    requires
        tl(ec, p_entity_ref()),
        tfun(ec),
        tree_content_with(ec, tree_element_at(ctx, ec, d))(r, o1),
        tree_content_with(ec, tree_element_at(ctx, ec, d))(r, o2),
    ensures
        merge_text(o1) == merge_text(o2),
{
    reveal_strlit("</");
    let h = lit(str("</"));
    let s = r + str("</");
    assert(lt_slash(h));
    lemma_tu_element_at(ctx, ec, d);
    lemma_element_at_det(d);
    lemma_tu_content(ec, tree_element_at(ctx, ec, d), element_at(d), h);
    assert(s.subrange(0, r.len() as int) =~= r);
    assert(s.subrange(r.len() as int, r.len() as int + 2) =~= str("</"));
    lemma_starts(h, s, r.len() as int, r.len() as int + 2);
    lemma_tu(tree_content_with(ec, tree_element_at(ctx, ec, d)), h, s, 0, r.len() as int, r.len() as int, o1, o2);
}

/// [43] traced to nodes, at any depth, has one trace of a string up to `merge_text`.
pub proof fn lemma_content_t_fun(ctx: TreeCtx, ec: Traced<RawNode>)
    requires
        tl(ec, p_entity_ref()),
        tfun(ec),
    ensures
        tfun(tree_content_t(ctx, ec)),
{
    assert forall|r: Seq<u32>, o1: Seq<RawNode>, o2: Seq<RawNode>|
        #[trigger] tree_content_t(ctx, ec)(r, o1) && #[trigger] tree_content_t(ctx, ec)(r, o2) implies merge_text(o1) == merge_text(o2) by {
        let d1 = choose|d: nat| #[trigger] tree_content_with(ec, tree_element_at(ctx, ec, d))(r, o1);
        let d2 = choose|d: nat| #[trigger] tree_content_with(ec, tree_element_at(ctx, ec, d))(r, o2);
        let d: nat = if d1 >= d2 {
            d1
        } else {
            d2
        };
        lemma_tree_at_mono(ctx, ec, d1, d);
        lemma_tree_at_mono(ctx, ec, d2, d);
        lemma_tree_with_mono(ctx, ec, tree_element_at(ctx, ec, d1), tree_element_at(ctx, ec, d));
        lemma_tree_with_mono(ctx, ec, tree_element_at(ctx, ec, d2), tree_element_at(ctx, ec, d));
        lemma_content_whole(ctx, ec, d, r, o1, o2);
    }
}

/// Any two node lists `inner` gives a name have the same `merge_text`.
pub open spec fn nfun(inner: spec_fn(Seq<u32>, Seq<RawNode>) -> bool) -> bool {
    forall|n: Seq<u32>, ns1: Seq<RawNode>, ns2: Seq<RawNode>| #[trigger] inner(n, ns1) && #[trigger] inner(n, ns2) ==> merge_text(ns1) == merge_text(ns2)
}

/// The references whose nodes `inner` gives.
pub proof fn lemma_ref_nodes(inner: spec_fn(Seq<u32>, Seq<RawNode>) -> bool)
    requires
        nfun(inner),
    ensures
        tl(ref_nodes(inner), p_entity_ref()),
        tfun(ref_nodes(inner)),
{
}

/// The nodes a reference reads, through references nested at most `f` deep, are one list up to
/// `merge_text`.
pub proof fn lemma_nodes_fun(ctx: TreeCtx, f: nat)
    ensures
        nfun(nodes_at(ctx, f)),
    decreases f,
{
    if f > 0 {
        let inner = nodes_at(ctx, (f - 1) as nat);
        lemma_nodes_fun(ctx, (f - 1) as nat);
        lemma_ref_nodes(inner);
        lemma_content_t_fun(ctx, ref_nodes(inner));
        assert(nodes_at(ctx, f) == nodes_with(ctx, inner));
        assert forall|n: Seq<u32>, ns1: Seq<RawNode>, ns2: Seq<RawNode>|
            #[trigger] nodes_at(ctx, f)(n, ns1) && #[trigger] nodes_at(ctx, f)(n, ns2) implies merge_text(ns1) == merge_text(ns2) by {
            if exists|r: Seq<u32>| rt_of(ctx.x, n, r) {
                let r1 = choose|r: Seq<u32>| rt_of(ctx.x, n, r) && tree_content_t(ctx, ref_nodes(inner))(r, ns1);
                let r2 = choose|r: Seq<u32>| rt_of(ctx.x, n, r) && tree_content_t(ctx, ref_nodes(inner))(r, ns2);
                crate::interp::entities::lemma_rt_of_unique(ctx.x, n, r1, r2);
            }
        }
    }
}

} // verus!
