//! Two traces of one element, in traced grammars of the same shape, are related (decision 0018,
//! step 6: the tree side of the namespace name rules).
//!
//! `defaults::tag_element_t` reads an element as its start tags, `treepis::pi_element_t` as its
//! PIs, and `expansion::element_t` as its references: three traced grammars of production [39]
//! that differ only in what their leaves emit. `g_with` is that shape with the leaves as
//! parameters (`G`): the empty-element tag, the start tag, the plain leaves (character data,
//! CDATA sections, comments and the end tag), the PIs, the character references and the entity
//! references in content. Each of the three grammars is an instance (`lemma_g_tags_at`,
//! `lemma_g_pis_at`, `lemma_g_refs_at`).
//!
//! `lemma_g_at` is `interp::tagsuniq`'s uniqueness with any relation `r` that holds of the empty
//! traces and is closed under concatenation: if the leaves of two such grammars relate their
//! traces by `r` (`g_ok`), then any trace of an element in one, and any trace of it in the other,
//! at any depths, are related by `r`. The framework for two grammars is `interp::treetags`'s
//! `tu2`.

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::{not_lt_amp, p_char_data};
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::defaults::*;
#[cfg(verus_only)]
use crate::element::{
    content_with, element_at, element_with, p_element, p_empty_elem_tag, p_etag, p_stag,
};
#[cfg(verus_only)]
use crate::expansion::{
    content_t_with, element_t_at, element_t_with, empty_elem_tag_t, nothing, reference_t, stag_t,
};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::content::*;
#[cfg(verus_only)]
use crate::interp::treepis::{pi_element_at, pi_element_with};
#[cfg(verus_only)]
use crate::interp::treetags::*;
#[cfg(verus_only)]
use crate::interp::unique::*;
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::references::{p_char_ref, p_entity_ref, p_reference};
use crate::traced::Traced;
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;

verus! {

/// An emitter of a leaf.
pub type Em<A> = spec_fn(Seq<u32>) -> Seq<A>;

/// The leaves of an element-shaped grammar: the empty-element tag, the start tag, the plain
/// leaves, the PIs, the character references and the entity references in content.
pub type G<A> = (Traced<A>, Traced<A>, Em<A>, Em<A>, Em<A>, Traced<A>);

/// The items of [43] `content`: `element | Reference | CDSect | PI | Comment`.
pub open spec fn g_item<A>(g: G<A>, el: Traced<A>) -> Traced<A> {
    t_alt(el, t_alt(reference_t(g.4, g.5), t_alt(t_lang(p_cd_sect(), g.2), t_alt(t_lang(p_pi(), g.3), t_lang(p_comment(), g.2)))))
}

/// Production [43] `content`, XML 1.0 (Fifth Edition) §3.1, with the leaves of `g` and the inner
/// `element` as `el`.
pub open spec fn g_content<A>(g: G<A>, el: Traced<A>) -> Traced<A> {
    t_cat(t_opt(t_lang(p_char_data(), g.2)), t_star(t_cat(g_item(g, el), t_opt(t_lang(p_char_data(), g.2)))))
}

/// Production [39] `element`, §3, with the leaves of `g` and the inner `element` as `el`.
pub open spec fn g_with<A>(g: G<A>, el: Traced<A>) -> Traced<A> {
    t_alt(g.0, t_cat(g.1, t_cat(g_content(g, el), t_lang(p_etag(), g.2))))
}

/// Production [39] with the leaves of `g`, nested at most `d` deep.
pub open spec fn g_at<A>(g: G<A>, d: nat) -> Traced<A>
    decreases d,
{
    if d == 0 {
        |s: Seq<u32>, o: Seq<A>| false
    } else {
        g_with(g, g_at(g, (d - 1) as nat))
    }
}

// --- The three grammars are instances ----------------------------------------------------------------

/// The start tags, as `defaults::tag_element_t_with` reads them.
pub open spec fn g_tags(ec: Traced<Seq<u32>>) -> G<Seq<u32>> {
    (t_lang(p_empty_elem_tag(), whole()), t_lang(p_stag(), whole()), nothing(), nothing(), nothing(), ec)
}

/// The PIs, as `treepis::pi_element_with` reads them.
pub open spec fn g_pis(ec: Traced<Seq<u32>>) -> G<Seq<u32>> {
    (t_lang(p_empty_elem_tag(), nothing()), t_lang(p_stag(), nothing()), nothing(), whole(), nothing(), ec)
}

/// The references, as `expansion::element_t_with` reads them.
pub open spec fn g_refs<A>(p: Em<A>, c: Em<A>, ec: Traced<A>, ea: Traced<A>) -> G<A> {
    (empty_elem_tag_t(p, c, ea), stag_t(p, c, ea), p, p, c, ec)
}

pub proof fn lemma_g_tags_at(ec: Traced<Seq<u32>>, d: nat)
    ensures
        tag_element_t_at(ec, d) == g_at(g_tags(ec), d),
        tag_element_t_with(ec, g_at(g_tags(ec), d)) == g_with(g_tags(ec), g_at(g_tags(ec), d)),
    decreases d,
{
    if d > 0 {
        lemma_g_tags_at(ec, (d - 1) as nat);
    }
    let el = g_at(g_tags(ec), d);
    assert(content_t_with(nothing(), nothing(), ec, el) == g_content(g_tags(ec), el));
}

pub proof fn lemma_g_tags_content(ec: Traced<Seq<u32>>, el: Traced<Seq<u32>>)
    ensures
        content_t_with(nothing(), nothing(), ec, el) == g_content(g_tags(ec), el),
{
}

pub proof fn lemma_g_pis_at(ec: Traced<Seq<u32>>, d: nat)
    ensures
        pi_element_at(ec, d) == g_at(g_pis(ec), d),
    decreases d,
{
    if d > 0 {
        lemma_g_pis_at(ec, (d - 1) as nat);
    }
}

pub proof fn lemma_g_refs_at<A>(p: Em<A>, c: Em<A>, ec: Traced<A>, ea: Traced<A>, d: nat)
    ensures
        element_t_at(p, c, ec, ea, d) == g_at(g_refs(p, c, ec, ea), d),
    decreases d,
{
    if d > 0 {
        lemma_g_refs_at(p, c, ec, ea, (d - 1) as nat);
    }
}

// --- Leaves that relate their traces ------------------------------------------------------------------

/// The leaves of `g1` and `g2` relate their traces by `r`, which holds of the empty traces and is
/// closed under concatenation; the tags and the entity references are what they say, and
/// character data emits nothing.
pub open spec fn g_ok<A, B>(g1: G<A>, g2: G<B>, r: Rel2<A, B>) -> bool {
    &&& rcat(r)
    &&& tl(g1.0, p_empty_elem_tag())
    &&& tl(g2.0, p_empty_elem_tag())
    &&& tl(g1.1, p_stag())
    &&& tl(g2.1, p_stag())
    &&& tl(g1.5, p_entity_ref())
    &&& tl(g2.5, p_entity_ref())
    &&& forall|f: Lang| #[trigger] tu2(g1.0, g2.0, f, r)
    &&& forall|f: Lang| #[trigger] tu2(g1.1, g2.1, f, r)
    &&& forall|f: Lang| #[trigger] tu2(g1.5, g2.5, f, r)
    &&& forall|s: Seq<u32>|
        (p_char_data()(s) || p_cd_sect()(s) || p_comment()(s) || p_etag()(s)) ==> #[trigger] r(g1.2(s), g2.2(s))
    &&& forall|s: Seq<u32>| p_char_data()(s) ==> (#[trigger] g1.2(s)).len() == 0 && g2.2(s).len() == 0
    &&& forall|s: Seq<u32>| p_pi()(s) ==> #[trigger] r(g1.3(s), g2.3(s))
    &&& forall|s: Seq<u32>| p_char_ref()(s) ==> #[trigger] r(g1.4(s), g2.4(s))
}

/// A leaf of a language that ends at one place, whose emitters relate their traces.
pub proof fn lemma_g_leaf<A, B>(l: Lang, e1: Em<A>, e2: Em<B>, f: Lang, r: Rel2<A, B>)
    requires
        det(l, f),
        forall|s: Seq<u32>| l(s) ==> #[trigger] r(e1(s), e2(s)),
    ensures
        tu2(t_lang(l, e1), t_lang(l, e2), f, r),
        tl(t_lang(l, e1), l),
        tl(t_lang(l, e2), l),
{
    lemma_u2_leaf(t_lang(l, e1), t_lang(l, e2), l, l, f, r);
}

/// The strings of the items, of content and of an element.
pub proof fn lemma_g_tl_content<A>(g: G<A>, el: Traced<A>, e: Lang)
    requires
        tl(g.5, p_entity_ref()),
        tl(el, e),
    ensures
        tl(g_item(g, el), item_with(e)),
        tl(t_opt(t_lang(p_char_data(), g.2)), opt(p_char_data())),
        tl(g_content(g, el), content_with(e)),
{
    let crt = t_lang(p_char_ref(), g.4);
    let cdt = t_lang(p_cd_sect(), g.2);
    let pit = t_lang(p_pi(), g.3);
    let cmt = t_lang(p_comment(), g.2);
    let cd = t_opt(t_lang(p_char_data(), g.2));
    lemma_tl_alt(g.5, crt, p_entity_ref(), p_char_ref());
    assert(reference_t(g.4, g.5) == t_alt(g.5, crt));
    lemma_tl_alt(pit, cmt, p_pi(), p_comment());
    lemma_tl_alt(cdt, t_alt(pit, cmt), p_cd_sect(), alt(p_pi(), p_comment()));
    lemma_tl_alt(t_alt(g.5, crt), t_alt(cdt, t_alt(pit, cmt)), p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())));
    lemma_tl_alt(el, t_alt(t_alt(g.5, crt), t_alt(cdt, t_alt(pit, cmt))), e, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment()))));
    lemma_tl_opt(t_lang(p_char_data(), g.2), p_char_data());
    lemma_tl_cat(g_item(g, el), cd, item_with(e), opt(p_char_data()));
    lemma_tl_star(t_cat(g_item(g, el), cd), cat(item_with(e), opt(p_char_data())));
    lemma_tl_cat(cd, t_star(t_cat(g_item(g, el), cd)), opt(p_char_data()), star(cat(item_with(e), opt(p_char_data()))));
}

pub proof fn lemma_g_tl_with<A>(g: G<A>, el: Traced<A>, e: Lang)
    requires
        tl(g.0, p_empty_elem_tag()),
        tl(g.1, p_stag()),
        tl(g.5, p_entity_ref()),
        tl(el, e),
    ensures
        tl(g_with(g, el), element_with(e)),
{
    let et = t_lang(p_etag(), g.2);
    let ct = g_content(g, el);
    lemma_g_tl_content(g, el, e);
    lemma_tl_cat(ct, et, content_with(e), p_etag());
    lemma_tl_cat(g.1, t_cat(ct, et), p_stag(), cat(content_with(e), p_etag()));
    lemma_tl_alt(g.0, t_cat(g.1, t_cat(ct, et)), p_empty_elem_tag(), cat(p_stag(), cat(content_with(e), p_etag())));
}

pub proof fn lemma_g_tl_at<A>(g: G<A>, d: nat)
    requires
        tl(g.0, p_empty_elem_tag()),
        tl(g.1, p_stag()),
        tl(g.5, p_entity_ref()),
    ensures
        tl(g_at(g, d), element_at(d)),
        tl(g_at(g, d), p_element()),
    decreases d,
{
    if d > 0 {
        lemma_g_tl_at(g, (d - 1) as nat);
        lemma_g_tl_with(g, g_at(g, (d - 1) as nat), element_at((d - 1) as nat));
        assert(element_at(d) == element_with(element_at((d - 1) as nat)));
    }
    assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] g_at(g, d)(s, o) implies p_element()(s) by {
        assert(element_at(d)(s));
    }
}

// --- Related traces, production by production ---------------------------------------------------------

/// The items of [43].
proof fn lemma_g_item<A, B>(g1: G<A>, g2: G<B>, el1: Traced<A>, el2: Traced<B>, e: Lang, f: Lang, r: Rel2<A, B>)
    requires
        g_ok(g1, g2, r),
        tl(el1, e),
        tl(el2, e),
        tu2(el1, el2, f, r),
        elem_like(e),
    ensures
        tu2(g_item(g1, el1), g_item(g2, el2), f, r),
{
    let crt1 = t_lang(p_char_ref(), g1.4);
    let cdt1 = t_lang(p_cd_sect(), g1.2);
    let pit1 = t_lang(p_pi(), g1.3);
    let cmt1 = t_lang(p_comment(), g1.2);
    let crt2 = t_lang(p_char_ref(), g2.4);
    let cdt2 = t_lang(p_cd_sect(), g2.2);
    let pit2 = t_lang(p_pi(), g2.3);
    let cmt2 = t_lang(p_comment(), g2.2);
    lemma_reference_det(f);
    lemma_det_sub(p_entity_ref(), p_reference(), f);
    lemma_det_sub(p_char_ref(), p_reference(), f);
    lemma_cd_sect_det(f);
    lemma_pi_det(f);
    lemma_comment_det(f);
    assert(tu2(g1.5, g2.5, f, r));
    lemma_g_leaf(p_char_ref(), g1.4, g2.4, f, r);
    lemma_g_leaf(p_cd_sect(), g1.2, g2.2, f, r);
    lemma_g_leaf(p_pi(), g1.3, g2.3, f, r);
    lemma_g_leaf(p_comment(), g1.2, g2.2, f, r);
    lemma_refs_excl();
    lemma_items_excl(e);
    lemma_tl_alt(g1.5, crt1, p_entity_ref(), p_char_ref());
    lemma_tl_alt(g2.5, crt2, p_entity_ref(), p_char_ref());
    lemma_tl_alt(pit1, cmt1, p_pi(), p_comment());
    lemma_tl_alt(pit2, cmt2, p_pi(), p_comment());
    lemma_tl_alt(cdt1, t_alt(pit1, cmt1), p_cd_sect(), alt(p_pi(), p_comment()));
    lemma_tl_alt(cdt2, t_alt(pit2, cmt2), p_cd_sect(), alt(p_pi(), p_comment()));
    lemma_tl_alt(t_alt(g1.5, crt1), t_alt(cdt1, t_alt(pit1, cmt1)), p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())));
    lemma_tl_alt(t_alt(g2.5, crt2), t_alt(cdt2, t_alt(pit2, cmt2)), p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())));
    lemma_u2_alt(g1.5, crt1, g2.5, crt2, p_entity_ref(), p_char_ref(), f, r);
    lemma_u2_alt(pit1, cmt1, pit2, cmt2, p_pi(), p_comment(), f, r);
    lemma_u2_alt(cdt1, t_alt(pit1, cmt1), cdt2, t_alt(pit2, cmt2), p_cd_sect(), alt(p_pi(), p_comment()), f, r);
    lemma_u2_alt(
        t_alt(g1.5, crt1),
        t_alt(cdt1, t_alt(pit1, cmt1)),
        t_alt(g2.5, crt2),
        t_alt(cdt2, t_alt(pit2, cmt2)),
        p_reference(),
        alt(p_cd_sect(), alt(p_pi(), p_comment())),
        f,
        r,
    );
    lemma_u2_alt(
        el1,
        t_alt(t_alt(g1.5, crt1), t_alt(cdt1, t_alt(pit1, cmt1))),
        el2,
        t_alt(t_alt(g2.5, crt2), t_alt(cdt2, t_alt(pit2, cmt2))),
        e,
        alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment()))),
        f,
        r,
    );
    assert(reference_t(g1.4, g1.5) == t_alt(g1.5, crt1));
    assert(reference_t(g2.4, g2.5) == t_alt(g2.5, crt2));
}

/// Optional [14] `CharData` before a string that starts with `<` or `&`.
proof fn lemma_g_char_data<A, B>(g1: G<A>, g2: G<B>, f: Lang, r: Rel2<A, B>)
    requires
        g_ok(g1, g2, r),
        firsts(f, lt_amp_c()),
    ensures
        tu2(t_opt(t_lang(p_char_data(), g1.2)), t_opt(t_lang(p_char_data(), g2.2)), f, r),
{
    let cd = opt(p_char_data());
    let a = t_opt(t_lang(p_char_data(), g1.2));
    let b = t_opt(t_lang(p_char_data(), g2.2));
    lemma_char_data_run();
    assert forall|t: Seq<u32>| #[trigger] f(t) implies t.len() > 0 && !not_lt_amp()(t[0]) by {}
    lemma_det_run(cd, cd, not_lt_amp(), f);
    lemma_tl_opt(t_lang(p_char_data(), g1.2), p_char_data());
    lemma_tl_opt(t_lang(p_char_data(), g2.2), p_char_data());
    lemma_rc_empty(r);
    assert forall|s: Seq<u32>, o1: Seq<A>, o2: Seq<B>| #[trigger] a(s, o1) && #[trigger] b(s, o2) implies r(o1, o2) by {
        if t_lang(p_char_data(), g1.2)(s, o1) {
            assert(g1.2(s).len() == 0);
        }
        if t_lang(p_char_data(), g2.2)(s, o2) {
            assert(g2.2(s).len() == 0);
        }
        assert(o1 =~= Seq::<A>::empty());
        assert(o2 =~= Seq::<B>::empty());
    }
    lemma_u2_leaf(a, b, cd, cd, f, r);
}

/// [43] `content` before a string that starts with `</`.
proof fn lemma_g_content<A, B>(g1: G<A>, g2: G<B>, el1: Traced<A>, el2: Traced<B>, e: Lang, h: Lang, r: Rel2<A, B>)
    requires
        g_ok(g1, g2, r),
        tl(el1, e),
        tl(el2, e),
        forall|f: Lang| #[trigger] tu2(el1, el2, f, r),
        elem_like(e),
        lt_slash(h),
    ensures
        tu2(g_content(g1, el1), g_content(g2, el2), h, r),
{
    let cdl = opt(p_char_data());
    let cdt1 = t_opt(t_lang(p_char_data(), g1.2));
    let cdt2 = t_opt(t_lang(p_char_data(), g2.2));
    let it1 = g_item(g1, el1);
    let it2 = g_item(g2, el2);
    let ict1 = t_cat(it1, cdt1);
    let ict2 = t_cat(it2, cdt2);
    let lic = cat(item_with(e), cdl);
    let g = cat(star(lic), h);
    lemma_g_tl_content(g1, el1, e);
    lemma_g_tl_content(g2, el2, e);
    lemma_tl_cat(it1, cdt1, item_with(e), cdl);
    lemma_tl_cat(it2, cdt2, item_with(e), cdl);
    lemma_tl_star(ict1, lic);
    lemma_tl_star(ict2, lic);
    lemma_item_vs_etag(e, h);
    lemma_excl_cat_left(item_with(e), cdl, h);
    lemma_firsts_cat(item_with(e), cdl, lt_amp_c());
    assert(firsts(h, lt_amp_c()));
    lemma_firsts_star_cat(lic, h, lt_amp_c(), lt_amp_c(), lt_amp_c());
    lemma_g_char_data(g1, g2, g, r);
    assert(tu2(el1, el2, cat(cdl, g), r));
    lemma_g_item(g1, g2, el1, el2, e, cat(cdl, g), r);
    lemma_u2_cat(it1, cdt1, it2, cdt2, item_with(e), cdl, g, r);
    lemma_u2_star(ict1, ict2, lic, h, r);
    lemma_u2_cat(cdt1, t_star(ict1), cdt2, t_star(ict2), cdl, star(lic), h, r);
}

/// [39] at one level, followed by `f`.
#[verifier::spinoff_prover]
proof fn lemma_g_with<A, B>(g1: G<A>, g2: G<B>, el1: Traced<A>, el2: Traced<B>, e: Lang, f: Lang, r: Rel2<A, B>)
    requires
        g_ok(g1, g2, r),
        tl(el1, e),
        tl(el2, e),
        forall|f: Lang| #[trigger] tu2(el1, el2, f, r),
        elem_like(e),
    ensures
        tu2(g_with(g1, el1), g_with(g2, el2), f, r),
{
    let et1 = t_lang(p_etag(), g1.2);
    let et2 = t_lang(p_etag(), g2.2);
    let ct1 = g_content(g1, el1);
    let ct2 = g_content(g2, el2);
    let ce = cat(content_with(e), p_etag());
    let h = cat(p_etag(), f);
    lemma_etag_lt_slash();
    lemma_lt_slash_cat(p_etag(), f);
    lemma_g_content(g1, g2, el1, el2, e, h, r);
    lemma_g_tl_content(g1, el1, e);
    lemma_g_tl_content(g2, el2, e);
    lemma_tags_det(f);
    lemma_g_leaf(p_etag(), g1.2, g2.2, f, r);
    lemma_u2_cat(ct1, et1, ct2, et2, content_with(e), p_etag(), f, r);
    lemma_tl_cat(ct1, et1, content_with(e), p_etag());
    lemma_tl_cat(ct2, et2, content_with(e), p_etag());
    assert(tu2(g1.0, g2.0, f, r));
    assert(tu2(g1.1, g2.1, cat(ce, f), r));
    lemma_u2_cat(g1.1, t_cat(ct1, et1), g2.1, t_cat(ct2, et2), p_stag(), ce, f, r);
    lemma_tl_cat(g1.1, t_cat(ct1, et1), p_stag(), ce);
    lemma_tl_cat(g2.1, t_cat(ct2, et2), p_stag(), ce);
    lemma_empty_vs_stag(ce);
    lemma_u2_alt(g1.0, t_cat(g1.1, t_cat(ct1, et1)), g2.0, t_cat(g2.1, t_cat(ct2, et2)), p_empty_elem_tag(), cat(p_stag(), ce), f, r);
}

/// [39], nested at most `d1` and `d2` deep.
pub proof fn lemma_g_at<A, B>(g1: G<A>, g2: G<B>, r: Rel2<A, B>, d1: nat, d2: nat)
    requires
        g_ok(g1, g2, r),
    ensures
        forall|f: Lang| #[trigger] tu2(g_at(g1, d1), g_at(g2, d2), f, r),
    decreases d1,
{
    if d1 == 0 || d2 == 0 {
        assert forall|f: Lang| #[trigger] tu2(g_at(g1, d1), g_at(g2, d2), f, r) by {
            reveal(tu2);
        }
    } else {
        let el1 = g_at(g1, (d1 - 1) as nat);
        let el2 = g_at(g2, (d2 - 1) as nat);
        lemma_g_at(g1, g2, r, (d1 - 1) as nat, (d2 - 1) as nat);
        lemma_g_tl_at(g1, (d1 - 1) as nat);
        lemma_g_tl_at(g2, (d2 - 1) as nat);
        lemma_element_like();
        assert forall|f: Lang| #[trigger] tu2(g_at(g1, d1), g_at(g2, d2), f, r) by {
            lemma_g_with(g1, g2, el1, el2, p_element(), f, r);
        }
    }
}

/// An element, whole: its two traces are related.
pub proof fn lemma_g_element<A, B>(g1: G<A>, g2: G<B>, r: Rel2<A, B>, d1: nat, d2: nat, w: Seq<u32>, o1: Seq<A>, o2: Seq<B>)
    requires
        g_ok(g1, g2, r),
        g_at(g1, d1)(w, o1),
        g_at(g2, d2)(w, o2),
    ensures
        r(o1, o2),
{
    lemma_g_at(g1, g2, r, d1, d2);
    assert(tu2(g_at(g1, d1), g_at(g2, d2), anything(), r));
    let len = w.len() as int;
    assert(w.subrange(0, len) =~= w);
    lemma_starts(anything(), w, len, len);
    lemma_u2(g_at(g1, d1), g_at(g2, d2), anything(), r, w, 0, len, len, o1, o2);
}

/// [43] `content`, whole: its two traces are related.
pub proof fn lemma_g_content_whole<A, B>(g1: G<A>, g2: G<B>, r: Rel2<A, B>, d1: nat, d2: nat, w: Seq<u32>, o1: Seq<A>, o2: Seq<B>)
    requires
        g_ok(g1, g2, r),
        g_content(g1, g_at(g1, d1))(w, o1),
        g_content(g2, g_at(g2, d2))(w, o2),
    ensures
        r(o1, o2),
{
    reveal_strlit("</");
    let h = lit(str("</"));
    let s = w + str("</");
    assert(lt_slash(h));
    let el1 = g_at(g1, d1);
    let el2 = g_at(g2, d2);
    lemma_g_at(g1, g2, r, d1, d2);
    lemma_g_tl_at(g1, d1);
    lemma_g_tl_at(g2, d2);
    lemma_element_like();
    lemma_g_content(g1, g2, el1, el2, p_element(), h, r);
    assert(s.subrange(0, w.len() as int) =~= w);
    assert(s.subrange(w.len() as int, w.len() as int + 2) =~= str("</"));
    lemma_starts(h, s, w.len() as int, w.len() as int + 2);
    lemma_u2(g_content(g1, el1), g_content(g2, el2), h, r, s, 0, w.len() as int, w.len() as int, o1, o2);
}

} // verus!
