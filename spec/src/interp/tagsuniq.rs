//! The start tags of an element have one reading (decision 0012, points 3 and 5): two traces of
//! it as start tags (`defaults::tag_element_t`), read through references nested at most `f1` and
//! `f2` deep, are equal (`lemma_tags_unique`). With `interp::treetags`'s framework for two
//! grammars (`tu2`), the relation here being equality.

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::{not_lt_amp, p_char_data};
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::defaults::*;
#[cfg(verus_only)]
use crate::element::{content_with, p_element, p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::expansion::{content_t_with, nothing, reference_t, rt_of};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::content::*;
#[cfg(verus_only)]
use crate::interp::treetags::*;
#[cfg(verus_only)]
use crate::interp::unique::*;
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::references::{p_char_ref, p_entity_ref, p_reference};
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;

verus! {

/// Equal traces.
pub open spec fn eq2() -> Rel2<Seq<u32>, Seq<u32>> {
    |o1: Seq<Seq<u32>>, o2: Seq<Seq<u32>>| o1 == o2
}

pub proof fn lemma_rcat_eq2()
    ensures
        rcat(eq2()),
{
    reveal(rcat);
}

/// The references whose start tags `in1` and `in2` give have one list of them.
pub open spec fn eq_n(in1: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool, in2: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool) -> bool {
    forall|n: Seq<u32>, t1: Seq<Seq<u32>>, t2: Seq<Seq<u32>>| #[trigger] in1(n, t1) && #[trigger] in2(n, t2) ==> t1 == t2
}

/// Leaves with no start tags.
proof fn lemma_v_flat(a: Traced<Seq<u32>>, b: Traced<Seq<u32>>, l: Lang, f: Lang)
    requires
        tl(a, l),
        tl(b, l),
        det(l, f),
        forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] a(s, o) ==> o.len() == 0,
        forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] b(s, o) ==> o.len() == 0,
    ensures
        tu2(a, b, f, eq2()),
{
    assert forall|s: Seq<u32>, o1: Seq<Seq<u32>>, o2: Seq<Seq<u32>>| #[trigger] a(s, o1) && #[trigger] b(s, o2) implies eq2()(o1, o2) by {
        assert(o1 =~= o2);
    }
    lemma_u2_leaf(a, b, l, l, f, eq2());
}

/// A [68] `EntityRef` in content.
proof fn lemma_v_ref(in1: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool, in2: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool, f: Lang)
    requires
        eq_n(in1, in2),
    ensures
        tu2(ref_tags(in1), ref_tags(in2), f, eq2()),
        tl(ref_tags(in1), p_entity_ref()),
        tl(ref_tags(in2), p_entity_ref()),
{
    lemma_reference_det(f);
    lemma_det_sub(p_entity_ref(), p_reference(), f);
    lemma_u2_leaf(ref_tags(in1), ref_tags(in2), p_entity_ref(), p_entity_ref(), f, eq2());
}

/// The items of [43].
proof fn lemma_v_item(ec1: Traced<Seq<u32>>, ec2: Traced<Seq<u32>>, el1: Traced<Seq<u32>>, el2: Traced<Seq<u32>>, e: Lang, f: Lang)
    requires
        tl(ec1, p_entity_ref()),
        tl(ec2, p_entity_ref()),
        tu2(ec1, ec2, f, eq2()),
        tl(el1, e),
        tl(el2, e),
        tu2(el1, el2, f, eq2()),
        elem_like(e),
    ensures
        tu2(tag_it(ec1, el1), tag_it(ec2, el2), f, eq2()),
{
    let crt = t_lang(p_char_ref(), nothing::<Seq<u32>>());
    let cdt = t_lang(p_cd_sect(), nothing::<Seq<u32>>());
    let pit = t_lang(p_pi(), nothing::<Seq<u32>>());
    let cmt = t_lang(p_comment(), nothing::<Seq<u32>>());
    lemma_reference_det(f);
    lemma_det_sub(p_entity_ref(), p_reference(), f);
    lemma_det_sub(p_char_ref(), p_reference(), f);
    lemma_cd_sect_det(f);
    lemma_pi_det(f);
    lemma_comment_det(f);
    lemma_v_flat(crt, crt, p_char_ref(), f);
    lemma_v_flat(cdt, cdt, p_cd_sect(), f);
    lemma_v_flat(pit, pit, p_pi(), f);
    lemma_v_flat(cmt, cmt, p_comment(), f);
    lemma_refs_excl();
    lemma_items_excl(e);
    lemma_tl_alt(ec1, crt, p_entity_ref(), p_char_ref());
    lemma_tl_alt(ec2, crt, p_entity_ref(), p_char_ref());
    lemma_tl_alt(pit, cmt, p_pi(), p_comment());
    lemma_tl_alt(cdt, t_alt(pit, cmt), p_cd_sect(), alt(p_pi(), p_comment()));
    lemma_tl_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pit, cmt)), p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())));
    lemma_tl_alt(t_alt(ec2, crt), t_alt(cdt, t_alt(pit, cmt)), p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())));
    lemma_u2_alt(ec1, crt, ec2, crt, p_entity_ref(), p_char_ref(), f, eq2());
    lemma_u2_alt(pit, cmt, pit, cmt, p_pi(), p_comment(), f, eq2());
    lemma_u2_alt(cdt, t_alt(pit, cmt), cdt, t_alt(pit, cmt), p_cd_sect(), alt(p_pi(), p_comment()), f, eq2());
    lemma_u2_alt(
        t_alt(ec1, crt),
        t_alt(cdt, t_alt(pit, cmt)),
        t_alt(ec2, crt),
        t_alt(cdt, t_alt(pit, cmt)),
        p_reference(),
        alt(p_cd_sect(), alt(p_pi(), p_comment())),
        f,
        eq2(),
    );
    lemma_u2_alt(
        el1,
        t_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pit, cmt))),
        el2,
        t_alt(t_alt(ec2, crt), t_alt(cdt, t_alt(pit, cmt))),
        e,
        alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment()))),
        f,
        eq2(),
    );
    assert(reference_t(nothing(), ec1) == t_alt(ec1, crt));
    assert(reference_t(nothing(), ec2) == t_alt(ec2, crt));
}

/// Optional [14] `CharData` before a string that starts with `<` or `&`.
proof fn lemma_v_char_data(f: Lang)
    requires
        firsts(f, lt_amp_c()),
    ensures
        tu2(t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>())), t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>())), f, eq2()),
{
    let cd = opt(p_char_data());
    let a = t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()));
    lemma_char_data_run();
    assert forall|t: Seq<u32>| #[trigger] f(t) implies t.len() > 0 && !not_lt_amp()(t[0]) by {}
    lemma_det_run(cd, cd, not_lt_amp(), f);
    lemma_tl_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()), p_char_data());
    lemma_v_flat(a, a, cd, f);
}

/// [43] `content` before a string that starts with `</`.
proof fn lemma_v_content(ec1: Traced<Seq<u32>>, ec2: Traced<Seq<u32>>, el1: Traced<Seq<u32>>, el2: Traced<Seq<u32>>, e: Lang, h: Lang)
    requires
        tl(ec1, p_entity_ref()),
        tl(ec2, p_entity_ref()),
        forall|f: Lang| #[trigger] tu2(ec1, ec2, f, eq2()),
        tl(el1, e),
        tl(el2, e),
        forall|f: Lang| #[trigger] tu2(el1, el2, f, eq2()),
        elem_like(e),
        lt_slash(h),
    ensures
        tu2(content_t_with(nothing(), nothing(), ec1, el1), content_t_with(nothing(), nothing(), ec2, el2), h, eq2()),
{
    let cdl = opt(p_char_data());
    let cdt = t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()));
    let it1 = tag_it(ec1, el1);
    let it2 = tag_it(ec2, el2);
    let ict1 = t_cat(it1, cdt);
    let ict2 = t_cat(it2, cdt);
    let lic = cat(item_with(e), cdl);
    let g = cat(star(lic), h);
    lemma_rcat_eq2();
    lemma_tl_tag_content(ec1, el1, e);
    lemma_tl_tag_content(ec2, el2, e);
    lemma_tl_cat(it1, cdt, item_with(e), cdl);
    lemma_tl_cat(it2, cdt, item_with(e), cdl);
    lemma_tl_star(ict1, lic);
    lemma_tl_star(ict2, lic);
    lemma_item_vs_etag(e, h);
    lemma_excl_cat_left(item_with(e), cdl, h);
    lemma_firsts_cat(item_with(e), cdl, lt_amp_c());
    assert(firsts(h, lt_amp_c()));
    lemma_firsts_star_cat(lic, h, lt_amp_c(), lt_amp_c(), lt_amp_c());
    lemma_v_char_data(g);
    assert(tu2(ec1, ec2, cat(cdl, g), eq2()));
    assert(tu2(el1, el2, cat(cdl, g), eq2()));
    lemma_v_item(ec1, ec2, el1, el2, e, cat(cdl, g));
    lemma_u2_cat(it1, cdt, it2, cdt, item_with(e), cdl, g, eq2());
    lemma_u2_star(ict1, ict2, lic, h, eq2());
    lemma_u2_cat(cdt, t_star(ict1), cdt, t_star(ict2), cdl, star(lic), h, eq2());
    assert(content_t_with(nothing(), nothing(), ec1, el1) == t_cat(cdt, t_star(ict1)));
    assert(content_t_with(nothing(), nothing(), ec2, el2) == t_cat(cdt, t_star(ict2)));
}

/// [39] as start tags at one level, followed by `f`.
#[verifier::spinoff_prover]
proof fn lemma_v_element_f(ec1: Traced<Seq<u32>>, ec2: Traced<Seq<u32>>, el1: Traced<Seq<u32>>, el2: Traced<Seq<u32>>, e: Lang, f: Lang)
    requires
        tl(ec1, p_entity_ref()),
        tl(ec2, p_entity_ref()),
        forall|f: Lang| #[trigger] tu2(ec1, ec2, f, eq2()),
        tl(el1, e),
        tl(el2, e),
        forall|f: Lang| #[trigger] tu2(el1, el2, f, eq2()),
        elem_like(e),
    ensures
        tu2(tag_element_t_with(ec1, el1), tag_element_t_with(ec2, el2), f, eq2()),
{
    let et = t_lang(p_etag(), nothing::<Seq<u32>>());
    let st = t_lang(p_stag(), whole());
    let em = t_lang(p_empty_elem_tag(), whole());
    let ct1 = content_t_with(nothing(), nothing(), ec1, el1);
    let ct2 = content_t_with(nothing(), nothing(), ec2, el2);
    let ce = cat(content_with(e), p_etag());
    let h = cat(p_etag(), f);
    lemma_rcat_eq2();
    lemma_etag_lt_slash();
    lemma_lt_slash_cat(p_etag(), f);
    lemma_v_content(ec1, ec2, el1, el2, e, h);
    lemma_tl_tag_content(ec1, el1, e);
    lemma_tl_tag_content(ec2, el2, e);
    lemma_tags_det(f);
    lemma_tags_det(cat(ce, f));
    lemma_v_flat(et, et, p_etag(), f);
    lemma_u2_cat(ct1, et, ct2, et, content_with(e), p_etag(), f, eq2());
    lemma_tl_cat(ct1, et, content_with(e), p_etag());
    lemma_tl_cat(ct2, et, content_with(e), p_etag());
    lemma_u2_leaf(em, em, p_empty_elem_tag(), p_empty_elem_tag(), f, eq2());
    lemma_u2_leaf(st, st, p_stag(), p_stag(), cat(ce, f), eq2());
    lemma_u2_cat(st, t_cat(ct1, et), st, t_cat(ct2, et), p_stag(), ce, f, eq2());
    lemma_tl_cat(st, t_cat(ct1, et), p_stag(), ce);
    lemma_tl_cat(st, t_cat(ct2, et), p_stag(), ce);
    lemma_empty_vs_stag(ce);
    lemma_u2_alt(em, t_cat(st, t_cat(ct1, et)), em, t_cat(st, t_cat(ct2, et)), p_empty_elem_tag(), cat(p_stag(), ce), f, eq2());
}

/// [39] as start tags, nested at most `d1` and `d2` deep.
proof fn lemma_v_element_at(ec1: Traced<Seq<u32>>, ec2: Traced<Seq<u32>>, d1: nat, d2: nat)
    requires
        tl(ec1, p_entity_ref()),
        tl(ec2, p_entity_ref()),
        forall|f: Lang| #[trigger] tu2(ec1, ec2, f, eq2()),
    ensures
        forall|f: Lang| #[trigger] tu2(tag_element_t_at(ec1, d1), tag_element_t_at(ec2, d2), f, eq2()),
    decreases d1,
{
    if d1 == 0 || d2 == 0 {
        assert forall|f: Lang| #[trigger] tu2(tag_element_t_at(ec1, d1), tag_element_t_at(ec2, d2), f, eq2()) by {
            reveal(tu2);
        }
    } else {
        let el1 = tag_element_t_at(ec1, (d1 - 1) as nat);
        let el2 = tag_element_t_at(ec2, (d2 - 1) as nat);
        lemma_v_element_at(ec1, ec2, (d1 - 1) as nat, (d2 - 1) as nat);
        lemma_tl_tag_at(ec1, (d1 - 1) as nat);
        lemma_tl_tag_at(ec2, (d2 - 1) as nat);
        lemma_element_like();
        assert(tag_element_t_at(ec1, d1) == tag_element_t_with(ec1, el1));
        assert(tag_element_t_at(ec2, d2) == tag_element_t_with(ec2, el2));
        assert forall|f: Lang| #[trigger] tu2(tag_element_t_at(ec1, d1), tag_element_t_at(ec2, d2), f, eq2()) by {
            lemma_v_element_f(ec1, ec2, el1, el2, p_element(), f);
        }
    }
}

/// The content of a whole string has one list of start tags.
proof fn lemma_v_content_whole(ec1: Traced<Seq<u32>>, ec2: Traced<Seq<u32>>, d1: nat, d2: nat, r: Seq<u32>, o1: Seq<Seq<u32>>, o2: Seq<Seq<u32>>)
    requires
        tl(ec1, p_entity_ref()),
        tl(ec2, p_entity_ref()),
        forall|f: Lang| #[trigger] tu2(ec1, ec2, f, eq2()),
        content_t_with(nothing(), nothing(), ec1, tag_element_t_at(ec1, d1))(r, o1),
        content_t_with(nothing(), nothing(), ec2, tag_element_t_at(ec2, d2))(r, o2),
    ensures
        o1 == o2,
{
    reveal_strlit("</");
    let h = lit(str("</"));
    let s = r + str("</");
    assert(lt_slash(h));
    let el1 = tag_element_t_at(ec1, d1);
    let el2 = tag_element_t_at(ec2, d2);
    lemma_v_element_at(ec1, ec2, d1, d2);
    lemma_tl_tag_at(ec1, d1);
    lemma_tl_tag_at(ec2, d2);
    lemma_element_like();
    lemma_v_content(ec1, ec2, el1, el2, p_element(), h);
    assert(s.subrange(0, r.len() as int) =~= r);
    assert(s.subrange(r.len() as int, r.len() as int + 2) =~= str("</"));
    lemma_starts(h, s, r.len() as int, r.len() as int + 2);
    lemma_u2(
        content_t_with(nothing(), nothing(), ec1, el1),
        content_t_with(nothing(), nothing(), ec2, el2),
        h,
        eq2(),
        s,
        0,
        r.len() as int,
        r.len() as int,
        o1,
        o2,
    );
}

/// The start tags a reference reads, through references nested at most `f1` and `f2` deep, are
/// one list.
pub proof fn lemma_tags_at_unique(x: Seq<u32>, f1: nat, f2: nat)
    ensures
        eq_n(tags_at(x, f1), tags_at(x, f2)),
    decreases f1,
{
    if f1 == 0 || f2 == 0 {
        assert forall|n: Seq<u32>, t1: Seq<Seq<u32>>, t2: Seq<Seq<u32>>|
            #[trigger] tags_at(x, f1)(n, t1) && #[trigger] tags_at(x, f2)(n, t2) implies t1 == t2 by {}
    } else {
        let in1 = tags_at(x, (f1 - 1) as nat);
        let in2 = tags_at(x, (f2 - 1) as nat);
        let ec1 = ref_tags(in1);
        let ec2 = ref_tags(in2);
        lemma_tags_at_unique(x, (f1 - 1) as nat, (f2 - 1) as nat);
        assert forall|f: Lang| #[trigger] tu2(ec1, ec2, f, eq2()) by {
            lemma_v_ref(in1, in2, f);
        }
        lemma_v_ref(in1, in2, anything());
        assert(tags_at(x, f1) == tags_with(x, in1));
        assert(tags_at(x, f2) == tags_with(x, in2));
        assert forall|n: Seq<u32>, t1: Seq<Seq<u32>>, t2: Seq<Seq<u32>>|
            #[trigger] tags_at(x, f1)(n, t1) && #[trigger] tags_at(x, f2)(n, t2) implies t1 == t2 by {
            if exists|r: Seq<u32>| rt_of(x, n, r) {
                let r1 = choose|r: Seq<u32>| rt_of(x, n, r) && tag_content_t(ec1)(r, t1);
                let r2 = choose|r: Seq<u32>| rt_of(x, n, r) && tag_content_t(ec2)(r, t2);
                crate::interp::entities::lemma_rt_of_unique(x, n, r1, r2);
                let d1 = choose|d: nat| #[trigger] content_t_with(nothing(), nothing(), ec1, tag_element_t_at(ec1, d))(r1, t1);
                let d2 = choose|d: nat| #[trigger] content_t_with(nothing(), nothing(), ec2, tag_element_t_at(ec2, d))(r1, t2);
                lemma_v_content_whole(ec1, ec2, d1, d2, r1, t1, t2);
            } else {
                assert(t1 =~= t2);
            }
        }
    }
}

/// The start tags of an element are one list, whatever the fuels.
pub proof fn lemma_tags_unique(x: Seq<u32>, f1: nat, f2: nat, w: Seq<u32>, t1: Seq<Seq<u32>>, t2: Seq<Seq<u32>>)
    requires
        tag_element_t(ref_tags(tags_at(x, f1)))(w, t1),
        tag_element_t(ref_tags(tags_at(x, f2)))(w, t2),
    ensures
        t1 == t2,
{
    let in1 = tags_at(x, f1);
    let in2 = tags_at(x, f2);
    let ec1 = ref_tags(in1);
    let ec2 = ref_tags(in2);
    lemma_tags_at_unique(x, f1, f2);
    assert forall|f: Lang| #[trigger] tu2(ec1, ec2, f, eq2()) by {
        lemma_v_ref(in1, in2, f);
    }
    lemma_v_ref(in1, in2, anything());
    let d1 = choose|d: nat| #[trigger] tag_element_t_at(ec1, d)(w, t1);
    let d2 = choose|d: nat| #[trigger] tag_element_t_at(ec2, d)(w, t2);
    lemma_v_element_at(ec1, ec2, d1, d2);
    assert(tu2(tag_element_t_at(ec1, d1), tag_element_t_at(ec2, d2), anything(), eq2()));
    let len = w.len() as int;
    assert(w.subrange(0, len) =~= w);
    lemma_starts(anything(), w, len, len);
    lemma_u2(tag_element_t_at(ec1, d1), tag_element_t_at(ec2, d2), anything(), eq2(), w, 0, len, len, t1, t2);
}

} // verus!
