//! The start tags and PIs of the tree, entity by entity (decision 0018, step 6: the tree side of
//! the namespace name rules).
//!
//! The start tags of the document element (`defaults::tag_element_t` over `tags_at`) and its PIs
//! (`treepis::pi_element_t` over `pis_at`) include those of every replacement text a reference in
//! content reads, at every depth. A parser does not expand: it reads each replacement text once.
//! This file shows that a property of every start tag (or every PI) can be checked that way.
//!
//! The **names trace** of a string (`g_names`) is its own start tags and PIs, whole, and the
//! names of its entity references in content, in document order: it reads no replacement text.
//! With the relation `rk`, `interp::tracerel` relates a trace as start tags (or PIs) to the names
//! trace of the same string: every item has the property `p` exactly when the own items do and,
//! for every name, every trace of what the reference reads does (`lemma_rk_ok`). By induction
//! on the depth of the references (`lemma_okc_closed`), that is: the own items of the string, and
//! the own items of the replacement text of every entity reached from it through references in
//! content, have the property (`lemma_items_closed`).

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::defaults::*;
#[cfg(verus_only)]
use crate::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::expansion::{content_t_with, nothing, ref_name, rt_of};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::content::*;
#[cfg(verus_only)]
use crate::interp::tagsuniq::{eq2, lemma_rcat_eq2};
#[cfg(verus_only)]
use crate::interp::tracerel::*;
#[cfg(verus_only)]
use crate::interp::treepis::{pi_content_t, pis_at, ref_pis};
#[cfg(verus_only)]
use crate::interp::treetags::*;
#[cfg(verus_only)]
use crate::interp::unique::*;
#[cfg(verus_only)]
use crate::names::{name_start_char, p_name_grammar};
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::references::{p_char_ref, p_entity_ref, p_reference};
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;

verus! {

/// What a reference to a name reads, as a list of items.
pub type Inner = spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool;

/// An item of a names trace that is a name: it starts with a name start character (start tags and
/// PIs start with `<`).
pub open spec fn is_nm(u: Seq<u32>) -> bool {
    u.len() > 0 && name_start_char()(u[0])
}

/// An item that is a PI: `<?` (a start tag has a name start character after its `<`).
pub open spec fn is_pi_item(u: Seq<u32>) -> bool {
    u.len() >= 2 && u[1] == 0x3F
}

/// Every item of `o` has the property `p`.
pub open spec fn all_of(p: spec_fn(Seq<u32>) -> bool, o: Seq<Seq<u32>>) -> bool {
    forall|q: int| 0 <= q < o.len() ==> p(#[trigger] o[q])
}

/// An own item of a names trace, start tag or PI, has `p` when it is of the kind `k` (`true` for
/// start tags, `false` for PIs).
pub open spec fn own_item(k: bool, p: spec_fn(Seq<u32>) -> bool, u: Seq<u32>) -> bool {
    if is_pi_item(u) {
        k || p(u)
    } else {
        !k || p(u)
    }
}

/// Every own item of the names trace `o` is fine.
pub open spec fn own_all(k: bool, p: spec_fn(Seq<u32>) -> bool, o: Seq<Seq<u32>>) -> bool {
    forall|q: int| 0 <= q < o.len() && !is_nm(#[trigger] o[q]) ==> own_item(k, p, o[q])
}

/// Every list of items a reference to `n` reads has `p`.
pub open spec fn okc(p: spec_fn(Seq<u32>) -> bool, inner: Inner) -> spec_fn(Seq<u32>) -> bool {
    |n: Seq<u32>| forall|t: Seq<Seq<u32>>| #[trigger] inner(n, t) ==> all_of(p, t)
}

/// A reference to `n` reads some list of items.
pub open spec fn has(inner: Inner, n: Seq<u32>) -> bool {
    exists|t: Seq<Seq<u32>>| #[trigger] inner(n, t)
}

/// The property of an item of a names trace that `p` of the items read gives.
pub open spec fn nb(k: bool, p: spec_fn(Seq<u32>) -> bool, inner: Inner) -> spec_fn(Seq<u32>) -> bool {
    |u: Seq<u32>| if is_nm(u) { okc(p, inner)(u) } else { own_item(k, p, u) }
}

/// A trace as items and a names trace of one string: the first has `p` throughout exactly when
/// the second has `nb`, and every name in the second reads something.
pub open spec fn rk(k: bool, p: spec_fn(Seq<u32>) -> bool, inner: Inner) -> Rel2<Seq<u32>, Seq<u32>> {
    |o1: Seq<Seq<u32>>, o2: Seq<Seq<u32>>|
        (all_of(p, o1) == all_of(nb(k, p, inner), o2)) && forall|q: int| 0 <= q < o2.len() && is_nm(#[trigger] o2[q]) ==> has(inner, o2[q])
}

/// A reference reads one list of items.
pub open spec fn uniq(inner: Inner) -> bool {
    forall|n: Seq<u32>, t1: Seq<Seq<u32>>, t2: Seq<Seq<u32>>| #[trigger] inner(n, t1) && #[trigger] inner(n, t2) ==> t1 == t2
}

/// The grammar of start tags (`k`) or of PIs, with `inner` for references in content.
pub open spec fn gk(k: bool, inner: Inner) -> G<Seq<u32>> {
    if k {
        g_tags(ref_tags(inner))
    } else {
        g_pis(ref_pis(inner))
    }
}

/// A reference reads its name.
pub open spec fn nm_inner() -> Inner {
    |n: Seq<u32>, o: Seq<Seq<u32>>| o == seq![n]
}

/// The names trace: start tags and PIs whole, references in content as their names.
pub open spec fn g_names() -> G<Seq<u32>> {
    (t_lang(p_empty_elem_tag(), whole()), t_lang(p_stag(), whole()), nothing(), whole(), nothing(), ref_tags(nm_inner()))
}

// --- Items ------------------------------------------------------------------------------------------

proof fn lemma_lt_not_name()
    ensures
        !name_start_char()(0x3C),
        !name_start_char()(0x3F),
{
}

/// A start tag or an empty-element tag starts with `<` and a name start character.
pub proof fn lemma_tag_starts(s: Seq<u32>)
    requires
        p_stag()(s) || p_empty_elem_tag()(s),
    ensures
        s.len() >= 2 && s[0] == 0x3C && name_start_char()(s[1]),
{
    if p_empty_elem_tag()(s) {
        lemma_lt_name(cat(star(s_attr()), close_slash()), anything(), s);
    } else {
        lemma_lt_name(cat(star(s_attr()), cat(opt(crate::common::p_s()), lit(str(">")))), anything(), s);
    }
}

/// A tag starts with `<` and a name start character.
pub proof fn lemma_tag_item(s: Seq<u32>)
    requires
        p_stag()(s) || p_empty_elem_tag()(s),
    ensures
        s.len() >= 2,
        !is_nm(s),
        !is_pi_item(s),
{
    lemma_tag_starts(s);
    lemma_lt_not_name();
}

/// A PI starts with `<?`.
pub proof fn lemma_pi_item(s: Seq<u32>)
    requires
        p_pi()(s),
    ensures
        !is_nm(s),
        is_pi_item(s),
{
    lemma_item_starts(s);
    lemma_lt_not_name();
}

/// The name of an entity reference is a name.
pub proof fn lemma_ref_item(s: Seq<u32>)
    requires
        p_entity_ref()(s),
    ensures
        is_nm(ref_name(s)),
{
    reveal_strlit("&");
    reveal_strlit(";");
    crate::interp::grammar::lemma_delimited(str("&"), p_name_grammar(), str(";"), s);
    lemma_firsts_basic();
}

pub proof fn lemma_all_of_cat(p: spec_fn(Seq<u32>) -> bool, a: Seq<Seq<u32>>, b: Seq<Seq<u32>>)
    ensures
        all_of(p, a + b) == (all_of(p, a) && all_of(p, b)),
{
    if all_of(p, a) && all_of(p, b) {
        assert forall|q: int| 0 <= q < (a + b).len() implies p(#[trigger] (a + b)[q]) by {
            if q < a.len() {
                assert((a + b)[q] == a[q]);
            } else {
                assert((a + b)[q] == b[q - a.len()]);
            }
        }
    }
    if all_of(p, a + b) {
        assert forall|q: int| 0 <= q < a.len() implies p(#[trigger] a[q]) by {
            assert((a + b)[q] == a[q]);
        }
        assert forall|q: int| 0 <= q < b.len() implies p(#[trigger] b[q]) by {
            assert((a + b)[a.len() + q] == b[q]);
        }
    }
}

proof fn lemma_rcat_rk(k: bool, p: spec_fn(Seq<u32>) -> bool, inner: Inner)
    ensures
        rcat(rk(k, p, inner)),
{
    reveal(rcat);
    let r = rk(k, p, inner);
    assert(r(Seq::empty(), Seq::empty()));
    assert forall|o1: Seq<Seq<u32>>, p1: Seq<Seq<u32>>, o2: Seq<Seq<u32>>, p2: Seq<Seq<u32>>|
        #![trigger r(o1 + o2, p1 + p2)]
        r(o1, p1) && r(o2, p2) implies r(o1 + o2, p1 + p2) by {
        lemma_all_of_cat(p, o1, o2);
        lemma_all_of_cat(nb(k, p, inner), p1, p2);
        assert forall|q: int| 0 <= q < (p1 + p2).len() && is_nm(#[trigger] (p1 + p2)[q]) implies has(inner, (p1 + p2)[q]) by {
            if q < p1.len() {
                assert((p1 + p2)[q] == p1[q]);
            } else {
                assert((p1 + p2)[q] == p2[q - p1.len()]);
            }
        }
    }
}

/// One item on each side.
proof fn lemma_rk_one(k: bool, p: spec_fn(Seq<u32>) -> bool, inner: Inner, u1: Seq<Seq<u32>>, s: Seq<u32>)
    requires
        !is_nm(s),
        u1 == seq![s] || u1.len() == 0,
        u1.len() == 0 ==> own_item(k, p, s),
        u1 == seq![s] ==> (own_item(k, p, s) == p(s)),
    ensures
        rk(k, p, inner)(u1, seq![s]),
{
    assert(seq![s][0] == s);
}

/// The leaves of the two grammars relate their traces.
pub proof fn lemma_rk_ok(k: bool, p: spec_fn(Seq<u32>) -> bool, inner: Inner)
    requires
        uniq(inner),
    ensures
        g_ok(gk(k, inner), g_names(), rk(k, p, inner)),
{
    let g1 = gk(k, inner);
    let g2 = g_names();
    let r = rk(k, p, inner);
    let e1 = if k { whole() } else { nothing::<Seq<u32>>() };
    assert(g1.0 == t_lang(p_empty_elem_tag(), e1));
    assert(g1.1 == t_lang(p_stag(), e1));
    lemma_rcat_rk(k, p, inner);
    lemma_rc_empty(r);
    assert(g1.2 == nothing::<Seq<u32>>() && g1.4 == nothing::<Seq<u32>>());
    assert forall|s: Seq<u32>| (p_char_data()(s) || p_cd_sect()(s) || p_comment()(s) || p_etag()(s)) implies #[trigger] r(g1.2(s), g2.2(s)) by {
        assert(g1.2(s) =~= Seq::<Seq<u32>>::empty());
        assert(g2.2(s) =~= Seq::<Seq<u32>>::empty());
    }
    assert forall|s: Seq<u32>| p_char_ref()(s) implies #[trigger] r(g1.4(s), g2.4(s)) by {
        assert(g1.4(s) =~= Seq::<Seq<u32>>::empty());
        assert(g2.4(s) =~= Seq::<Seq<u32>>::empty());
    }
    assert forall|s: Seq<u32>| p_pi()(s) implies #[trigger] r(g1.3(s), g2.3(s)) by {
        lemma_pi_item(s);
        if k {
            assert(g1.3(s) =~= Seq::<Seq<u32>>::empty());
        }
        lemma_rk_one(k, p, inner, g1.3(s), s);
    }
    assert forall|s: Seq<u32>| p_char_data()(s) implies (#[trigger] g1.2(s)).len() == 0 && g2.2(s).len() == 0 by {}
    // The tags.
    assert forall|f: Lang| #[trigger] tu2(g1.0, g2.0, f, r) by {
        lemma_tags_det(f);
        assert forall|s: Seq<u32>| p_empty_elem_tag()(s) implies #[trigger] r(e1(s), whole()(s)) by {
            lemma_tag_item(s);
            if !k {
                assert(nothing::<Seq<u32>>()(s) =~= Seq::<Seq<u32>>::empty());
            }
            lemma_rk_one(k, p, inner, e1(s), s);
        }
        lemma_g_leaf(p_empty_elem_tag(), e1, whole(), f, r);
    }
    assert forall|f: Lang| #[trigger] tu2(g1.1, g2.1, f, r) by {
        lemma_tags_det(f);
        assert forall|s: Seq<u32>| p_stag()(s) implies #[trigger] r(e1(s), whole()(s)) by {
            lemma_tag_item(s);
            if !k {
                assert(nothing::<Seq<u32>>()(s) =~= Seq::<Seq<u32>>::empty());
            }
            lemma_rk_one(k, p, inner, e1(s), s);
        }
        lemma_g_leaf(p_stag(), e1, whole(), f, r);
    }
        // The references.
    assert forall|s: Seq<u32>, o1: Seq<Seq<u32>>, o2: Seq<Seq<u32>>| #[trigger] g1.5(s, o1) && #[trigger] g2.5(s, o2) implies r(o1, o2) by {
        let n = ref_name(s);
        lemma_ref_item(s);
        assert(inner(n, o1));
        assert(o2 == seq![n]);
        assert(o2[0] == n);
        assert(has(inner, n));
        if all_of(p, o1) {
            assert forall|t: Seq<Seq<u32>>| #[trigger] inner(n, t) implies all_of(p, t) by {}
        }
        assert(all_of(nb(k, p, inner), o2) == nb(k, p, inner)(n));
    }
    assert forall|f: Lang| #[trigger] tu2(g1.5, g2.5, f, r) by {
        lemma_reference_det(f);
        lemma_det_sub(p_entity_ref(), p_reference(), f);
        lemma_u2_leaf(g1.5, g2.5, p_entity_ref(), p_entity_ref(), f, r);
    }
}

// --- One reading of what a reference reads ------------------------------------------------------------

/// Equal traces relate the leaves of a grammar to themselves, when references read one list.
proof fn lemma_eq_ok(k: bool, inner: Inner)
    requires
        uniq(inner),
    ensures
        g_ok(gk(k, inner), gk(k, inner), eq2()),
{
    let g = gk(k, inner);
    let r = eq2();
    let e1 = if k { whole() } else { nothing::<Seq<u32>>() };
    assert(g.0 == t_lang(p_empty_elem_tag(), e1));
    assert(g.1 == t_lang(p_stag(), e1));
    lemma_rcat_eq2();
    assert forall|f: Lang| #[trigger] tu2(g.0, g.0, f, r) by {
        lemma_tags_det(f);
        lemma_g_leaf(p_empty_elem_tag(), e1, e1, f, r);
    }
    assert forall|f: Lang| #[trigger] tu2(g.1, g.1, f, r) by {
        lemma_tags_det(f);
        lemma_g_leaf(p_stag(), e1, e1, f, r);
    }
    assert forall|s: Seq<u32>, o1: Seq<Seq<u32>>, o2: Seq<Seq<u32>>| #[trigger] g.5(s, o1) && #[trigger] g.5(s, o2) implies r(o1, o2) by {
        assert(inner(ref_name(s), o1) && inner(ref_name(s), o2));
    }
    assert forall|f: Lang| #[trigger] tu2(g.5, g.5, f, r) by {
        lemma_reference_det(f);
        lemma_det_sub(p_entity_ref(), p_reference(), f);
        lemma_u2_leaf(g.5, g.5, p_entity_ref(), p_entity_ref(), f, r);
    }
    assert(g.2 == nothing::<Seq<u32>>());
}

/// `fam` is what references read through references nested at most `f` deep, over `x`: start
/// tags (`k`) or PIs, as `defaults::tags_at` and `treepis::pis_at` are (`lemma_fam_tags`,
/// `lemma_fam_pis`).
pub open spec fn fam_ok(k: bool, x: Seq<u32>, fam: spec_fn(nat) -> Inner) -> bool {
    forall|f: nat, n: Seq<u32>, t: Seq<Seq<u32>>|
        #[trigger] fam(f)(n, t) == (f > 0 && if exists|r: Seq<u32>| rt_of(x, n, r) {
            exists|r: Seq<u32>, d: nat|
                rt_of(x, n, r) && #[trigger] g_content(gk(k, fam((f - 1) as nat)), g_at(gk(k, fam((f - 1) as nat)), d))(r, t)
        } else {
            t.len() == 0
        })
}

pub proof fn lemma_fam_tags(x: Seq<u32>)
    ensures
        fam_ok(true, x, |f: nat| tags_at(x, f)),
{
    let fam = |f: nat| tags_at(x, f);
    assert forall|f: nat, n: Seq<u32>, t: Seq<Seq<u32>>| #[trigger] fam(f)(n, t) == (f > 0 && if exists|r: Seq<u32>| rt_of(x, n, r) {
        exists|r: Seq<u32>, d: nat|
            rt_of(x, n, r) && #[trigger] g_content(gk(true, fam((f - 1) as nat)), g_at(gk(true, fam((f - 1) as nat)), d))(r, t)
    } else {
        t.len() == 0
    }) by {
        if f > 0 {
            let inner = tags_at(x, (f - 1) as nat);
            let ec = ref_tags(inner);
            assert(fam((f - 1) as nat) == inner);
            assert(tags_at(x, f) == tags_with(x, inner));
            assert forall|d: nat| #[trigger] g_at(g_tags(ec), d) == tag_element_t_at(ec, d) by {
                lemma_g_tags_at(ec, d);
            }
            assert forall|d: nat, r: Seq<u32>|
                #[trigger] g_content(g_tags(ec), g_at(g_tags(ec), d))(r, t) == content_t_with(nothing(), nothing(), ec, tag_element_t_at(ec, d))(r, t) by {
                lemma_g_tags_content(ec, g_at(g_tags(ec), d));
            }
            if exists|r: Seq<u32>| rt_of(x, n, r) {
                if fam(f)(n, t) {
                    let r = choose|r: Seq<u32>| rt_of(x, n, r) && tag_content_t(ec)(r, t);
                    let d = choose|d: nat| #[trigger] content_t_with(nothing(), nothing(), ec, tag_element_t_at(ec, d))(r, t);
                    assert(g_content(gk(true, fam((f - 1) as nat)), g_at(gk(true, fam((f - 1) as nat)), d))(r, t));
                }
                if exists|r: Seq<u32>, d: nat|
                    rt_of(x, n, r) && #[trigger] g_content(gk(true, fam((f - 1) as nat)), g_at(gk(true, fam((f - 1) as nat)), d))(r, t) {
                    let (r, d) = choose|r: Seq<u32>, d: nat|
                        rt_of(x, n, r) && #[trigger] g_content(gk(true, fam((f - 1) as nat)), g_at(gk(true, fam((f - 1) as nat)), d))(r, t);
                    assert(tag_content_t(ec)(r, t));
                }
            }
        }
    }
}

pub proof fn lemma_g_pis_content(ec: Traced<Seq<u32>>, el: Traced<Seq<u32>>)
    ensures
        crate::interp::treepis::pi_content_with(ec, el) == g_content(g_pis(ec), el),
{
}

pub proof fn lemma_fam_pis(x: Seq<u32>)
    ensures
        fam_ok(false, x, |f: nat| pis_at(x, f)),
{
    let fam = |f: nat| pis_at(x, f);
    assert forall|f: nat, n: Seq<u32>, t: Seq<Seq<u32>>| #[trigger] fam(f)(n, t) == (f > 0 && if exists|r: Seq<u32>| rt_of(x, n, r) {
        exists|r: Seq<u32>, d: nat|
            rt_of(x, n, r) && #[trigger] g_content(gk(false, fam((f - 1) as nat)), g_at(gk(false, fam((f - 1) as nat)), d))(r, t)
    } else {
        t.len() == 0
    }) by {
        if f > 0 {
            let inner = pis_at(x, (f - 1) as nat);
            let ec = ref_pis(inner);
            assert(fam((f - 1) as nat) == inner);
            assert(pis_at(x, f) == crate::interp::treepis::pis_with(x, inner));
            assert forall|d: nat| #[trigger] g_at(g_pis(ec), d) == crate::interp::treepis::pi_element_at(ec, d) by {
                lemma_g_pis_at(ec, d);
            }
            assert forall|d: nat, r: Seq<u32>|
                #[trigger] g_content(g_pis(ec), g_at(g_pis(ec), d))(r, t) == crate::interp::treepis::pi_content_with(
                    ec,
                    crate::interp::treepis::pi_element_at(ec, d),
                )(r, t) by {
                lemma_g_pis_content(ec, g_at(g_pis(ec), d));
            }
            if exists|r: Seq<u32>| rt_of(x, n, r) {
                if fam(f)(n, t) {
                    let r = choose|r: Seq<u32>| rt_of(x, n, r) && pi_content_t(ec)(r, t);
                    let d = choose|d: nat|
                        #[trigger] crate::interp::treepis::pi_content_with(ec, crate::interp::treepis::pi_element_at(ec, d))(r, t);
                    assert(g_content(gk(false, fam((f - 1) as nat)), g_at(gk(false, fam((f - 1) as nat)), d))(r, t));
                }
                if exists|r: Seq<u32>, d: nat|
                    rt_of(x, n, r) && #[trigger] g_content(gk(false, fam((f - 1) as nat)), g_at(gk(false, fam((f - 1) as nat)), d))(r, t) {
                    let (r, d) = choose|r: Seq<u32>, d: nat|
                        rt_of(x, n, r) && #[trigger] g_content(gk(false, fam((f - 1) as nat)), g_at(gk(false, fam((f - 1) as nat)), d))(r, t);
                    assert(pi_content_t(ec)(r, t));
                }
            }
        }
    }
}

/// A reference reads one list of items, at any depth.
pub proof fn lemma_fam_uniq(k: bool, x: Seq<u32>, fam: spec_fn(nat) -> Inner, f: nat)
    requires
        fam_ok(k, x, fam),
    ensures
        uniq(fam(f)),
    decreases f,
{
    assert forall|n: Seq<u32>, t1: Seq<Seq<u32>>, t2: Seq<Seq<u32>>| #[trigger] fam(f)(n, t1) && #[trigger] fam(f)(n, t2) implies t1 == t2 by {
        if exists|r: Seq<u32>| rt_of(x, n, r) {
            let g = gk(k, fam((f - 1) as nat));
            let (r1, d1) = choose|r: Seq<u32>, d: nat| rt_of(x, n, r) && #[trigger] g_content(g, g_at(g, d))(r, t1);
            let (r2, d2) = choose|r: Seq<u32>, d: nat| rt_of(x, n, r) && #[trigger] g_content(g, g_at(g, d))(r, t2);
            crate::interp::entities::lemma_rt_of_unique(x, n, r1, r2);
            lemma_fam_uniq(k, x, fam, (f - 1) as nat);
            lemma_eq_ok(k, fam((f - 1) as nat));
            lemma_g_content_whole(g, g, eq2(), d1, d2, r1, t1, t2);
        } else {
            assert(t1 =~= t2);
        }
    }
}

// --- Entity by entity --------------------------------------------------------------------------------------

/// `us` gives the names trace of the replacement text of every entity in `ok` that has one, over
/// `x`.
pub open spec fn nt_tr(x: Seq<u32>, us: spec_fn(Seq<u32>) -> Seq<Seq<u32>>, ok: spec_fn(Seq<u32>) -> bool) -> bool {
    forall|n: Seq<u32>, r: Seq<u32>| ok(n) && #[trigger] rt_of(x, n, r) ==> exists|d: nat| #[trigger] g_content(g_names(), g_at(g_names(), d))(r, us(n))
}

/// The names in the names traces of the entities in `ok` are in `ok`.
pub open spec fn nt_cl(x: Seq<u32>, us: spec_fn(Seq<u32>) -> Seq<Seq<u32>>, ok: spec_fn(Seq<u32>) -> bool) -> bool {
    forall|n: Seq<u32>, r: Seq<u32>, q: int|
        ok(n) && #[trigger] rt_of(x, n, r) && 0 <= q < us(n).len() && is_nm(#[trigger] us(n)[q]) ==> ok(us(n)[q])
}

/// `us` gives the names traces of the entities in `ok`, and `ok` holds the names they read.
pub open spec fn nt_ok(x: Seq<u32>, us: spec_fn(Seq<u32>) -> Seq<Seq<u32>>, ok: spec_fn(Seq<u32>) -> bool) -> bool {
    nt_tr(x, us, ok) && nt_cl(x, us, ok)
}

/// From `a`, `j` references in content reach `b`: each from an entity with a replacement text, to
/// a name in its names trace.
pub open spec fn npath(x: Seq<u32>, us: spec_fn(Seq<u32>) -> Seq<Seq<u32>>, a: Seq<u32>, b: Seq<u32>, j: nat) -> bool
    decreases j,
{
    if j == 0 {
        a == b
    } else {
        (exists|r: Seq<u32>| rt_of(x, a, r)) && exists|q: int|
            0 <= q < us(a).len() && is_nm(#[trigger] us(a)[q]) && npath(x, us, us(a)[q], b, (j - 1) as nat)
    }
}

/// Every entity with a replacement text reached from `a` (`a` included) has its own items fine.
pub open spec fn closed(k: bool, p: spec_fn(Seq<u32>) -> bool, x: Seq<u32>, us: spec_fn(Seq<u32>) -> Seq<Seq<u32>>, a: Seq<u32>) -> bool {
    forall|b: Seq<u32>, j: nat| #[trigger] npath(x, us, a, b, j) && (exists|r: Seq<u32>| rt_of(x, b, r)) ==> own_all(k, p, us(b))
}

/// From an entity without a replacement text, nothing further is reached.
proof fn lemma_closed_no_rt(k: bool, p: spec_fn(Seq<u32>) -> bool, x: Seq<u32>, us: spec_fn(Seq<u32>) -> Seq<Seq<u32>>, n: Seq<u32>)
    requires
        !exists|r: Seq<u32>| rt_of(x, n, r),
    ensures
        closed(k, p, x, us, n),
{
    assert forall|b: Seq<u32>, j: nat| #[trigger] npath(x, us, n, b, j) && (exists|r: Seq<u32>| rt_of(x, b, r)) implies own_all(
        k,
        p,
        us(b),
    ) by {
        if j > 0 {
        }
    }
}

/// From an entity with a replacement text: its own items, then what its names reach.
proof fn lemma_closed_rt(k: bool, p: spec_fn(Seq<u32>) -> bool, x: Seq<u32>, us: spec_fn(Seq<u32>) -> Seq<Seq<u32>>, n: Seq<u32>)
    requires
        exists|r: Seq<u32>| rt_of(x, n, r),
    ensures
        closed(k, p, x, us, n) == (own_all(k, p, us(n)) && forall|q: int|
            0 <= q < us(n).len() && is_nm(#[trigger] us(n)[q]) ==> closed(k, p, x, us, us(n)[q])),
{
    let u = us(n);
    if closed(k, p, x, us, n) {
        assert(npath(x, us, n, n, 0));
        assert forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) implies closed(k, p, x, us, u[q]) by {
            assert forall|b: Seq<u32>, j: nat| #[trigger] npath(x, us, u[q], b, j) && (exists|r: Seq<u32>| rt_of(x, b, r)) implies own_all(
                k,
                p,
                us(b),
            ) by {
                assert(npath(x, us, n, b, j + 1));
            }
        }
    }
    if own_all(k, p, u) && forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) ==> closed(k, p, x, us, u[q]) {
        assert forall|b: Seq<u32>, j: nat| #[trigger] npath(x, us, n, b, j) && (exists|r: Seq<u32>| rt_of(x, b, r)) implies own_all(
            k,
            p,
            us(b),
        ) by {
            if j > 0 {
                let q = choose|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) && npath(x, us, u[q], b, (j - 1) as nat);
                assert(closed(k, p, x, us, u[q]));
            }
        }
    }
}

/// `nb` over a names trace: its own items, and `okc` of its names.
proof fn lemma_all_nb(k: bool, p: spec_fn(Seq<u32>) -> bool, inner: Inner, u: Seq<Seq<u32>>, c: spec_fn(Seq<u32>) -> bool)
    requires
        forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) ==> okc(p, inner)(u[q]) == c(u[q]),
    ensures
        all_of(nb(k, p, inner), u) == (own_all(k, p, u) && forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) ==> c(u[q])),
{
    if all_of(nb(k, p, inner), u) {
        assert forall|q: int| 0 <= q < u.len() && !is_nm(#[trigger] u[q]) implies own_item(k, p, u[q]) by {
            assert(nb(k, p, inner)(u[q]));
        }
        assert forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) implies c(u[q]) by {
            assert(nb(k, p, inner)(u[q]));
        }
    }
    if own_all(k, p, u) && forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) ==> c(u[q]) {
        assert forall|q: int| 0 <= q < u.len() implies #[trigger] nb(k, p, inner)(u[q]) by {}
    }
}

/// The items a reference to `n` reads all have `p` exactly when the entities reached from `n` have
/// their own items fine.
pub proof fn lemma_okc_closed(
    k: bool,
    p: spec_fn(Seq<u32>) -> bool,
    x: Seq<u32>,
    fam: spec_fn(nat) -> Inner,
    us: spec_fn(Seq<u32>) -> Seq<Seq<u32>>,
    ok: spec_fn(Seq<u32>) -> bool,
    f: nat,
    n: Seq<u32>,
)
    requires
        fam_ok(k, x, fam),
        nt_ok(x, us, ok),
        ok(n),
        has(fam(f), n),
    ensures
        okc(p, fam(f))(n) == closed(k, p, x, us, n),
    decreases f,
{
    let t = choose|t: Seq<Seq<u32>>| #[trigger] fam(f)(n, t);
    lemma_fam_uniq(k, x, fam, f);
    if !exists|r: Seq<u32>| rt_of(x, n, r) {
        assert forall|t2: Seq<Seq<u32>>| #[trigger] fam(f)(n, t2) implies all_of(p, t2) by {}
        lemma_closed_no_rt(k, p, x, us, n);
    } else {
        let fm = fam((f - 1) as nat);
        let g = gk(k, fm);
        let (r, d1) = choose|r: Seq<u32>, d: nat| rt_of(x, n, r) && #[trigger] g_content(g, g_at(g, d))(r, t);
        let d2 = choose|d: nat| #[trigger] g_content(g_names(), g_at(g_names(), d))(r, us(n));
        lemma_fam_uniq(k, x, fam, (f - 1) as nat);
        lemma_rk_ok(k, p, fm);
        lemma_g_content_whole(g, g_names(), rk(k, p, fm), d1, d2, r, t, us(n));
        let u = us(n);
        assert(okc(p, fam(f))(n) == all_of(p, t));
        let c = |m: Seq<u32>| closed(k, p, x, us, m);
        assert forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) implies okc(p, fm)(u[q]) == c(u[q]) by {
            assert(has(fm, u[q]));
            assert(ok(u[q]));
            lemma_okc_closed(k, p, x, fam, us, ok, (f - 1) as nat, u[q]);
        }
        lemma_all_nb(k, p, fm, u, c);
        lemma_closed_rt(k, p, x, us, n);
    }
}

/// The items of an element, through every reference in content, all have `p` exactly when its own
/// items do and every entity reached from its names has its own items fine.
pub proof fn lemma_items_closed(
    k: bool,
    p: spec_fn(Seq<u32>) -> bool,
    x: Seq<u32>,
    fam: spec_fn(nat) -> Inner,
    us: spec_fn(Seq<u32>) -> Seq<Seq<u32>>,
    ok: spec_fn(Seq<u32>) -> bool,
    f: nat,
    d1: nat,
    d2: nat,
    w: Seq<u32>,
    ts: Seq<Seq<u32>>,
    u: Seq<Seq<u32>>,
)
    requires
        fam_ok(k, x, fam),
        nt_ok(x, us, ok),
        forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) ==> ok(u[q]),
        g_at(gk(k, fam(f)), d1)(w, ts),
        g_at(g_names(), d2)(w, u),
    ensures
        all_of(p, ts) == (own_all(k, p, u) && forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) ==> closed(k, p, x, us, u[q])),
{
    let fm = fam(f);
    lemma_fam_uniq(k, x, fam, f);
    lemma_rk_ok(k, p, fm);
    lemma_g_element(gk(k, fm), g_names(), rk(k, p, fm), d1, d2, w, ts, u);
    let c = |m: Seq<u32>| closed(k, p, x, us, m);
    assert forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) implies okc(p, fm)(u[q]) == c(u[q]) by {
        assert(has(fm, u[q]));
        lemma_okc_closed(k, p, x, fam, us, ok, f, u[q]);
    }
    lemma_all_nb(k, p, fm, u, c);
}

// --- One names trace --------------------------------------------------------------------------------------

/// Equal traces relate the leaves of the names grammar to themselves.
pub proof fn lemma_eq_names_ok()
    ensures
        g_ok(g_names(), g_names(), eq2()),
{
    let g = g_names();
    let r = eq2();
    lemma_rcat_eq2();
    assert forall|f: Lang| #[trigger] tu2(g.0, g.0, f, r) by {
        lemma_tags_det(f);
        lemma_g_leaf(p_empty_elem_tag(), whole(), whole(), f, r);
    }
    assert forall|f: Lang| #[trigger] tu2(g.1, g.1, f, r) by {
        lemma_tags_det(f);
        lemma_g_leaf(p_stag(), whole(), whole(), f, r);
    }
    assert forall|f: Lang| #[trigger] tu2(g.5, g.5, f, r) by {
        lemma_reference_det(f);
        lemma_det_sub(p_entity_ref(), p_reference(), f);
        lemma_u2_leaf(g.5, g.5, p_entity_ref(), p_entity_ref(), f, r);
    }
}

/// A string has one names trace as content, whatever the depths.
pub proof fn lemma_names_content_unique(d1: nat, d2: nat, w: Seq<u32>, u1: Seq<Seq<u32>>, u2: Seq<Seq<u32>>)
    requires
        g_content(g_names(), g_at(g_names(), d1))(w, u1),
        g_content(g_names(), g_at(g_names(), d2))(w, u2),
    ensures
        u1 == u2,
{
    lemma_eq_names_ok();
    lemma_g_content_whole(g_names(), g_names(), eq2(), d1, d2, w, u1, u2);
}

/// A string has one names trace as an element, whatever the depths.
pub proof fn lemma_names_element_unique(d1: nat, d2: nat, w: Seq<u32>, u1: Seq<Seq<u32>>, u2: Seq<Seq<u32>>)
    requires
        g_at(g_names(), d1)(w, u1),
        g_at(g_names(), d2)(w, u2),
    ensures
        u1 == u2,
{
    lemma_eq_names_ok();
    lemma_g_element(g_names(), g_names(), eq2(), d1, d2, w, u1, u2);
}

/// The names trace of `r` as content, if it has one.
pub open spec fn names_of_content(r: Seq<u32>) -> Seq<Seq<u32>> {
    choose|u: Seq<Seq<u32>>| #[trigger] is_names_content(r, u)
}

/// `u` is a names trace of `r` as content.
pub open spec fn is_names_content(r: Seq<u32>, u: Seq<Seq<u32>>) -> bool {
    exists|d: nat| #[trigger] g_content(g_names(), g_at(g_names(), d))(r, u)
}

/// The names trace of the replacement text of `n` over `x`, if it has one.
pub open spec fn rt_names(x: Seq<u32>) -> spec_fn(Seq<u32>) -> Seq<Seq<u32>> {
    |n: Seq<u32>| names_of_content(choose|r: Seq<u32>| #[trigger] rt_of(x, n, r))
}

} // verus!
