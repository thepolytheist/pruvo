//! The measures of the defaults of the tree, entity by entity (decision 0018, step 7: the budget
//! over the tree, `outcome::tree_exceeds`).
//!
//! The tree's measures (`defaults::tree_measures`) combine the document's with those of the
//! defaults every element receives (`defaults::tags_measure`), the elements read through
//! references in content included: the start tags of the document element as `tag_element_t`
//! over `tags_at` reads them, every replacement text expanded in place. A parser does not expand.
//! Combining measures (`expansion::combine_measures`) takes the greatest depth and adds counts and
//! sizes, so it does not depend on the order or the grouping of the items: the measure of the
//! expanded start tags is that of the element's **names trace** (`interp::treeitems::g_names`: its
//! own start tags whole, its PIs whole, and the names of its references in content), each own
//! start tag measured as its defaults are, each PI as nothing, and each name as what the reference
//! reads (`nq`). `rm_rel` relates the two traces; `lemma_rm_ok` shows that it relates the leaves
//! of the two grammars (`interp::tracerel::g_ok`), so it relates any two traces of one element
//! (`lemma_tm_element`) or of one replacement text read as [43] `content` (`lemma_tm_rt`).

#[cfg(verus_only)]
use pruvo_xml_spec::defaults::whole;
#[cfg(verus_only)]
use pruvo_xml_spec::defaults::{
    ref_tags, tag_content_t, tag_element_t, tag_element_t_at, tags_at, tags_with,
};
#[cfg(verus_only)]
use pruvo_xml_spec::element::{p_empty_elem_tag, p_stag};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{combine_measures, content_t_with, nothing, ref_name, rt_of};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::Lang;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::{lemma_det_sub, lemma_reference_det, lemma_tags_det};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_rt_of_unique;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::measure::{comb, combine2};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::tracerel::{
    g_at, g_content, g_ok, g_tags, lemma_g_content_whole, lemma_g_element, lemma_g_tags_at,
    lemma_g_tags_content,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treeitems::{
    Inner, g_names, gk, has, is_names_content, is_nm, is_pi_item, lemma_pi_item, lemma_ref_item,
    lemma_tag_item, uniq,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treemeasure::ms_for;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treetags::{Rel2, lemma_u2_leaf, rcat, tu2};
#[cfg(verus_only)]
use pruvo_xml_spec::pi::p_pi;
#[cfg(verus_only)]
use pruvo_xml_spec::references::{p_entity_ref, p_reference};
use vstd::prelude::*;

verus! {

/// A set of measures.
pub type MRel = spec_fn((nat, nat, nat)) -> bool;

/// The measures of each item.
pub type PItem = spec_fn(Seq<u32>) -> MRel;

/// The measures of the items of `o`, one for each, combined (`expansion::combine_measures`).
pub open spec fn fold_ms(p: PItem, o: Seq<Seq<u32>>) -> MRel {
    |m: (nat, nat, nat)| exists|ms: Seq<(nat, nat, nat)>| #![trigger combine_measures(ms)] ms_for(p, o, ms) && m == combine_measures(ms)
}

/// Combining two runs of measures is combining what each combines to.
pub proof fn lemma_combine_cat(a: Seq<(nat, nat, nat)>, b: Seq<(nat, nat, nat)>)
    ensures
        combine_measures(a + b) == combine2(combine_measures(a), combine_measures(b)),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        reveal_with_fuel(combine_measures, 1);
    } else {
        let ra = a.subrange(1, a.len() as int);
        lemma_combine_cat(ra, b);
        assert((a + b).subrange(1, (a + b).len() as int) =~= ra + b);
        assert((a + b)[0] == a[0]);
    }
}

/// No items: the measure of nothing.
pub proof fn lemma_fold_empty(p: PItem, m: (nat, nat, nat))
    ensures
        fold_ms(p, Seq::empty())(m) <==> m == (0nat, 0nat, 0nat),
{
    let e = Seq::<(nat, nat, nat)>::empty();
    reveal_with_fuel(combine_measures, 1);
    if fold_ms(p, Seq::empty())(m) {
        let ms = choose|ms: Seq<(nat, nat, nat)>| #![trigger combine_measures(ms)] ms_for(p, Seq::empty(), ms) && m == combine_measures(ms);
        assert(ms =~= e);
    }
    if m == (0nat, 0nat, 0nat) {
        assert(ms_for(p, Seq::empty(), e));
        assert(m == combine_measures(e));
    }
}

/// One item: its measures.
pub proof fn lemma_fold_one(p: PItem, u: Seq<u32>, m: (nat, nat, nat))
    ensures
        fold_ms(p, seq![u])(m) <==> p(u)(m),
{
    reveal_with_fuel(combine_measures, 2);
    if fold_ms(p, seq![u])(m) {
        let ms = choose|ms: Seq<(nat, nat, nat)>| #![trigger combine_measures(ms)] ms_for(p, seq![u], ms) && m == combine_measures(ms);
        assert(seq![u][0] == u);
        assert(ms.subrange(1, 1) =~= Seq::<(nat, nat, nat)>::empty());
        assert(p(u)(ms[0]));
    }
    if p(u)(m) {
        let ms = seq![m];
        assert(ms.subrange(1, 1) =~= Seq::<(nat, nat, nat)>::empty());
        assert(seq![u][0] == u);
        assert(ms_for(p, seq![u], ms));
        assert(m == combine_measures(ms));
    }
}

/// Two runs of items: their measures combined.
pub proof fn lemma_fold_cat(p: PItem, a: Seq<Seq<u32>>, b: Seq<Seq<u32>>, m: (nat, nat, nat))
    ensures
        fold_ms(p, a + b)(m) <==> comb(fold_ms(p, a), fold_ms(p, b))(m),
{
    if fold_ms(p, a + b)(m) {
        let ms = choose|ms: Seq<(nat, nat, nat)>| #![trigger combine_measures(ms)] ms_for(p, a + b, ms) && m == combine_measures(ms);
        let m1 = ms.subrange(0, a.len() as int);
        let m2 = ms.subrange(a.len() as int, ms.len() as int);
        assert(ms =~= m1 + m2);
        assert forall|i: int| 0 <= i < a.len() implies p(a[i])(#[trigger] m1[i]) by {
            assert((a + b)[i] == a[i]);
        }
        assert forall|i: int| 0 <= i < b.len() implies p(b[i])(#[trigger] m2[i]) by {
            assert((a + b)[a.len() + i] == b[i]);
        }
        lemma_combine_cat(m1, m2);
        assert(fold_ms(p, a)(combine_measures(m1)));
        assert(fold_ms(p, b)(combine_measures(m2)));
    }
    if comb(fold_ms(p, a), fold_ms(p, b))(m) {
        let (x1, x2) = choose|x1: (nat, nat, nat), x2: (nat, nat, nat)|
            #[trigger] fold_ms(p, a)(x1) && #[trigger] fold_ms(p, b)(x2) && m == combine2(x1, x2);
        let m1 = choose|ms: Seq<(nat, nat, nat)>| #![trigger combine_measures(ms)] ms_for(p, a, ms) && x1 == combine_measures(ms);
        let m2 = choose|ms: Seq<(nat, nat, nat)>| #![trigger combine_measures(ms)] ms_for(p, b, ms) && x2 == combine_measures(ms);
        let ms = m1 + m2;
        assert forall|i: int| 0 <= i < (a + b).len() implies p((a + b)[i])(#[trigger] ms[i]) by {
            if i < a.len() {
                assert((a + b)[i] == a[i] && ms[i] == m1[i]);
            } else {
                assert((a + b)[i] == b[i - a.len()] && ms[i] == m2[i - a.len()]);
            }
        }
        lemma_combine_cat(m1, m2);
    }
}

/// Combining is the same over sets with the same measures.
pub proof fn lemma_comb_ext(p1: MRel, q1: MRel, p2: MRel, q2: MRel, m: (nat, nat, nat))
    requires
        forall|x: (nat, nat, nat)| #[trigger] p1(x) == p2(x),
        forall|x: (nat, nat, nat)| #[trigger] q1(x) == q2(x),
    ensures
        comb(p1, q1)(m) == comb(p2, q2)(m),
{
    if comb(p1, q1)(m) {
        let (x1, x2) = choose|x1: (nat, nat, nat), x2: (nat, nat, nat)| #[trigger] p1(x1) && #[trigger] q1(x2) && m == combine2(x1, x2);
        assert(p2(x1) && q2(x2));
    }
    if comb(p2, q2)(m) {
        let (x1, x2) = choose|x1: (nat, nat, nat), x2: (nat, nat, nat)| #[trigger] p2(x1) && #[trigger] q2(x2) && m == combine2(x1, x2);
        assert(p1(x1) && q1(x2));
    }
}

// --- The two traces ------------------------------------------------------------------------------

/// The measures of an item of a names trace: a name, those of what the reference reads; a PI,
/// nothing; a start tag, `p`'s.
pub open spec fn nq(p: PItem, inner: Inner) -> PItem {
    |u: Seq<u32>|
        if is_nm(u) {
            |m: (nat, nat, nat)| exists|t: Seq<Seq<u32>>| #[trigger] inner(u, t) && fold_ms(p, t)(m)
        } else if is_pi_item(u) {
            |m: (nat, nat, nat)| m == (0nat, 0nat, 0nat)
        } else {
            p(u)
        }
}

/// A trace as start tags and a names trace of one string have the same measures.
pub open spec fn rm_rel(p: PItem, inner: Inner) -> Rel2<Seq<u32>, Seq<u32>> {
    |o1: Seq<Seq<u32>>, o2: Seq<Seq<u32>>|
        (forall|m: (nat, nat, nat)| #[trigger] fold_ms(p, o1)(m) == fold_ms(nq(p, inner), o2)(m)) && forall|q: int|
            0 <= q < o2.len() && is_nm(#[trigger] o2[q]) ==> has(inner, o2[q])
}

proof fn lemma_rcat_rm(p: PItem, inner: Inner)
    ensures
        rcat(rm_rel(p, inner)),
{
    reveal(rcat);
    let r = rm_rel(p, inner);
    let q = nq(p, inner);
    assert forall|m: (nat, nat, nat)| #[trigger] fold_ms(p, Seq::empty())(m) == fold_ms(q, Seq::empty())(m) by {
        lemma_fold_empty(p, m);
        lemma_fold_empty(q, m);
    }
    assert(r(Seq::empty(), Seq::empty()));
    assert forall|o1: Seq<Seq<u32>>, p1: Seq<Seq<u32>>, o2: Seq<Seq<u32>>, p2: Seq<Seq<u32>>|
        #![trigger r(o1 + o2, p1 + p2)]
        r(o1, p1) && r(o2, p2) implies r(o1 + o2, p1 + p2) by {
        assert forall|m: (nat, nat, nat)| #[trigger] fold_ms(p, o1 + o2)(m) == fold_ms(q, p1 + p2)(m) by {
            lemma_fold_cat(p, o1, o2, m);
            lemma_fold_cat(q, p1, p2, m);
            lemma_comb_ext(fold_ms(p, o1), fold_ms(p, o2), fold_ms(q, p1), fold_ms(q, p2), m);
        }
        assert forall|k: int| 0 <= k < (p1 + p2).len() && is_nm(#[trigger] (p1 + p2)[k]) implies has(inner, (p1 + p2)[k]) by {
            if k < p1.len() {
                assert((p1 + p2)[k] == p1[k]);
            } else {
                assert((p1 + p2)[k] == p2[k - p1.len()]);
            }
        }
    }
}

/// One own item, a start tag or a PI, on each side.
proof fn lemma_rm_one(p: PItem, inner: Inner, u1: Seq<Seq<u32>>, s: Seq<u32>)
    requires
        !is_nm(s),
        u1 == seq![s] || u1.len() == 0,
        u1.len() == 0 ==> is_pi_item(s),
        u1 == seq![s] ==> !is_pi_item(s),
    ensures
        rm_rel(p, inner)(u1, seq![s]),
{
    let q = nq(p, inner);
    assert forall|m: (nat, nat, nat)| #[trigger] fold_ms(p, u1)(m) == fold_ms(q, seq![s])(m) by {
        lemma_fold_one(q, s, m);
        if u1.len() == 0 {
            assert(u1 =~= Seq::<Seq<u32>>::empty());
            lemma_fold_empty(p, m);
        } else {
            lemma_fold_one(p, s, m);
        }
    }
}

/// The leaves of the two grammars relate their traces, when a reference reads one list.
pub proof fn lemma_rm_ok(p: PItem, inner: Inner)
    requires
        uniq(inner),
    ensures
        g_ok(gk(true, inner), g_names(), rm_rel(p, inner)),
{
    let g1 = gk(true, inner);
    let g2 = g_names();
    let r = rm_rel(p, inner);
    let q = nq(p, inner);
    assert(g1 == g_tags(ref_tags(inner)));
    lemma_rcat_rm(p, inner);
    reveal(rcat);
    assert forall|s: Seq<u32>|
        (pruvo_xml_spec::chardata::p_char_data()(s) || pruvo_xml_spec::cdata::p_cd_sect()(s) || pruvo_xml_spec::comment::p_comment()(s)
            || pruvo_xml_spec::element::p_etag()(s)) implies #[trigger] r(g1.2(s), g2.2(s)) by {
        assert(g1.2(s) =~= Seq::<Seq<u32>>::empty());
        assert(g2.2(s) =~= Seq::<Seq<u32>>::empty());
    }
    assert forall|s: Seq<u32>| pruvo_xml_spec::references::p_char_ref()(s) implies #[trigger] r(g1.4(s), g2.4(s)) by {
        assert(g1.4(s) =~= Seq::<Seq<u32>>::empty());
        assert(g2.4(s) =~= Seq::<Seq<u32>>::empty());
    }
    assert forall|s: Seq<u32>| p_pi()(s) implies #[trigger] r(g1.3(s), g2.3(s)) by {
        lemma_pi_item(s);
        assert(g1.3(s) =~= Seq::<Seq<u32>>::empty());
        assert(g2.3(s) == seq![s]);
        lemma_rm_one(p, inner, g1.3(s), s);
    }
    assert forall|s: Seq<u32>| pruvo_xml_spec::chardata::p_char_data()(s) implies (#[trigger] g1.2(s)).len() == 0 && g2.2(s).len() == 0 by {}
    assert forall|f: Lang| #[trigger] tu2(g1.0, g2.0, f, r) by {
        lemma_tags_det(f);
        assert forall|s: Seq<u32>| p_empty_elem_tag()(s) implies #[trigger] r(whole()(s), whole()(s)) by {
            lemma_tag_item(s);
            lemma_rm_one(p, inner, whole()(s), s);
        }
        pruvo_xml_spec::interp::tracerel::lemma_g_leaf(p_empty_elem_tag(), whole(), whole(), f, r);
    }
    assert forall|f: Lang| #[trigger] tu2(g1.1, g2.1, f, r) by {
        lemma_tags_det(f);
        assert forall|s: Seq<u32>| p_stag()(s) implies #[trigger] r(whole()(s), whole()(s)) by {
            lemma_tag_item(s);
            lemma_rm_one(p, inner, whole()(s), s);
        }
        pruvo_xml_spec::interp::tracerel::lemma_g_leaf(p_stag(), whole(), whole(), f, r);
    }
    assert forall|s: Seq<u32>, o1: Seq<Seq<u32>>, o2: Seq<Seq<u32>>| #[trigger] g1.5(s, o1) && #[trigger] g2.5(s, o2) implies r(o1, o2) by {
        let n = ref_name(s);
        lemma_ref_item(s);
        assert(inner(n, o1));
        assert(o2 == seq![n]);
        assert(o2[0] == n);
        assert(has(inner, n));
        assert forall|m: (nat, nat, nat)| #[trigger] fold_ms(p, o1)(m) == fold_ms(q, o2)(m) by {
            lemma_fold_one(q, n, m);
            if q(n)(m) {
                let t = choose|t: Seq<Seq<u32>>| #[trigger] inner(n, t) && fold_ms(p, t)(m);
                assert(t == o1);
            }
        }
    }
    assert forall|f: Lang| #[trigger] tu2(g1.5, g2.5, f, r) by {
        lemma_reference_det(f);
        lemma_det_sub(p_entity_ref(), p_reference(), f);
        lemma_u2_leaf(g1.5, g2.5, p_entity_ref(), p_entity_ref(), f, r);
    }
}

// --- Fuel-free ---------------------------------------------------------------------------------------

/// The measures of the start tags a reference to `n` reads, at any fuel.
pub open spec fn tm(x: Seq<u32>, p: PItem) -> spec_fn(Seq<u32>) -> MRel {
    |n: Seq<u32>| |m: (nat, nat, nat)| exists|f: nat, t: Seq<Seq<u32>>| #[trigger] tags_at(x, f)(n, t) && fold_ms(p, t)(m)
}

/// A reference to `n` reads a list of start tags at some fuel.
pub open spec fn has_any(x: Seq<u32>, n: Seq<u32>) -> bool {
    exists|f: nat, t: Seq<Seq<u32>>| #[trigger] tags_at(x, f)(n, t)
}

/// The measures of an item of a names trace, each name's at any fuel.
pub open spec fn nqx(x: Seq<u32>, p: PItem) -> PItem {
    |u: Seq<u32>|
        if is_nm(u) {
            tm(x, p)(u)
        } else if is_pi_item(u) {
            |m: (nat, nat, nat)| m == (0nat, 0nat, 0nat)
        } else {
            p(u)
        }
}

/// Folding is the same over item measures that agree on the items.
pub proof fn lemma_fold_ext(p1: PItem, p2: PItem, o: Seq<Seq<u32>>, m: (nat, nat, nat))
    requires
        forall|q: int, x: (nat, nat, nat)| 0 <= q < o.len() ==> #[trigger] p1(o[q])(x) == p2(o[q])(x),
    ensures
        fold_ms(p1, o)(m) == fold_ms(p2, o)(m),
{
    if fold_ms(p1, o)(m) {
        let ms = choose|ms: Seq<(nat, nat, nat)>| #![trigger combine_measures(ms)] ms_for(p1, o, ms) && m == combine_measures(ms);
        assert forall|i: int| 0 <= i < o.len() implies p2(o[i])(#[trigger] ms[i]) by {
            assert(p1(o[i])(ms[i]));
        }
        assert(ms_for(p2, o, ms));
    }
    if fold_ms(p2, o)(m) {
        let ms = choose|ms: Seq<(nat, nat, nat)>| #![trigger combine_measures(ms)] ms_for(p2, o, ms) && m == combine_measures(ms);
        assert forall|i: int| 0 <= i < o.len() implies p1(o[i])(#[trigger] ms[i]) by {
            assert(p2(o[i])(ms[i]));
        }
        assert(ms_for(p1, o, ms));
    }
}

/// When every name of `u` reads something at fuel `f`, what each reads is what it reads at any fuel.
proof fn lemma_nq_x(x: Seq<u32>, p: PItem, f: nat, u: Seq<Seq<u32>>, m: (nat, nat, nat))
    requires
        forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) ==> has(tags_at(x, f), u[q]),
    ensures
        fold_ms(nq(p, tags_at(x, f)), u)(m) == fold_ms(nqx(x, p), u)(m),
{
    let in1 = tags_at(x, f);
    assert forall|q: int, y: (nat, nat, nat)| 0 <= q < u.len() implies #[trigger] nq(p, in1)(u[q])(y) == nqx(x, p)(u[q])(y) by {
        let n = u[q];
        if is_nm(n) {
            if nq(p, in1)(n)(y) {
                let t = choose|t: Seq<Seq<u32>>| #[trigger] in1(n, t) && fold_ms(p, t)(y);
                assert(tags_at(x, f)(n, t));
            }
            if tm(x, p)(n)(y) {
                let (g, t2) = choose|g: nat, t2: Seq<Seq<u32>>| #[trigger] tags_at(x, g)(n, t2) && fold_ms(p, t2)(y);
                let t = choose|t: Seq<Seq<u32>>| #[trigger] in1(n, t);
                pruvo_xml_spec::interp::tagsuniq::lemma_tags_at_unique(x, f, g);
                assert(t == t2);
            }
        }
    }
    lemma_fold_ext(nq(p, in1), nqx(x, p), u, m);
}

/// The start tags `ts` of an element and its names trace `u` have the same measures, and every name
/// in `u` reads something.
pub proof fn lemma_tm_element(x: Seq<u32>, p: PItem, f: nat, w: Seq<u32>, ts: Seq<Seq<u32>>, d2: nat, u: Seq<Seq<u32>>)
    requires
        tag_element_t(ref_tags(tags_at(x, f)))(w, ts),
        g_at(g_names(), d2)(w, u),
    ensures
        forall|m: (nat, nat, nat)| #[trigger] fold_ms(p, ts)(m) == fold_ms(nqx(x, p), u)(m),
        forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) ==> has_any(x, u[q]),
{
    let inner = tags_at(x, f);
    let ec = ref_tags(inner);
    let d1 = choose|d: nat| #[trigger] tag_element_t_at(ec, d)(w, ts);
    lemma_g_tags_at(ec, d1);
    pruvo_xml_spec::interp::tagsuniq::lemma_tags_at_unique(x, f, f);
    lemma_rm_ok(p, inner);
    assert(gk(true, inner) == g_tags(ec));
    lemma_g_element(gk(true, inner), g_names(), rm_rel(p, inner), d1, d2, w, ts, u);
    assert forall|m: (nat, nat, nat)| #[trigger] fold_ms(p, ts)(m) == fold_ms(nqx(x, p), u)(m) by {
        lemma_nq_x(x, p, f, u, m);
    }
    assert forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) implies has_any(x, u[q]) by {
        assert(has(inner, u[q]));
        let t = choose|t: Seq<Seq<u32>>| #[trigger] inner(u[q], t);
        assert(tags_at(x, f)(u[q], t));
    }
}

/// What a reference to `n` reads, when it reads something: the measures of the names trace `u` of
/// its replacement text `r`, every name in which reads something; with no replacement text,
/// nothing.
pub proof fn lemma_tm_rt(x: Seq<u32>, p: PItem, n: Seq<u32>, r: Seq<u32>, u: Seq<Seq<u32>>)
    requires
        has_any(x, n),
        rt_of(x, n, r),
        is_names_content(r, u),
    ensures
        forall|m: (nat, nat, nat)| #[trigger] tm(x, p)(n)(m) == fold_ms(nqx(x, p), u)(m),
        forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) ==> has_any(x, u[q]),
{
    let (f, t) = choose|f: nat, t: Seq<Seq<u32>>| #[trigger] tags_at(x, f)(n, t);
    assert(f > 0);
    let inner = tags_at(x, (f - 1) as nat);
    let ec = ref_tags(inner);
    assert(tags_at(x, f) == tags_with(x, inner));
    let r1 = choose|r1: Seq<u32>| rt_of(x, n, r1) && tag_content_t(ec)(r1, t);
    lemma_rt_of_unique(x, n, r, r1);
    let d1 = choose|d: nat| #[trigger] content_t_with(nothing(), nothing(), ec, tag_element_t_at(ec, d))(r, t);
    let d2 = choose|d: nat| #[trigger] g_content(g_names(), g_at(g_names(), d))(r, u);
    lemma_g_tags_at(ec, d1);
    lemma_g_tags_content(ec, g_at(g_tags(ec), d1));
    pruvo_xml_spec::interp::tagsuniq::lemma_tags_at_unique(x, (f - 1) as nat, (f - 1) as nat);
    lemma_rm_ok(p, inner);
    assert(gk(true, inner) == g_tags(ec));
    lemma_g_content_whole(gk(true, inner), g_names(), rm_rel(p, inner), d1, d2, r, t, u);
    assert forall|m: (nat, nat, nat)| #[trigger] tm(x, p)(n)(m) == fold_ms(nqx(x, p), u)(m) by {
        lemma_nq_x(x, p, (f - 1) as nat, u, m);
        if tm(x, p)(n)(m) {
            let (g, t2) = choose|g: nat, t2: Seq<Seq<u32>>| #[trigger] tags_at(x, g)(n, t2) && fold_ms(p, t2)(m);
            pruvo_xml_spec::interp::tagsuniq::lemma_tags_at_unique(x, f, g);
            assert(t == t2);
        }
    }
    assert forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) implies has_any(x, u[q]) by {
        assert(has(inner, u[q]));
        let t3 = choose|t3: Seq<Seq<u32>>| #[trigger] inner(u[q], t3);
        assert(tags_at(x, (f - 1) as nat)(u[q], t3));
    }
}

/// A reference to `n` with no replacement text reads no start tags.
pub proof fn lemma_tm_none(x: Seq<u32>, p: PItem, n: Seq<u32>, m: (nat, nat, nat))
    requires
        has_any(x, n),
        !exists|r: Seq<u32>| rt_of(x, n, r),
    ensures
        tm(x, p)(n)(m) <==> m == (0nat, 0nat, 0nat),
{
    let (f, t) = choose|f: nat, t: Seq<Seq<u32>>| #[trigger] tags_at(x, f)(n, t);
    assert(f > 0);
    assert(tags_at(x, f) == tags_with(x, tags_at(x, (f - 1) as nat)));
    assert(t.len() == 0);
    assert(t =~= Seq::<Seq<u32>>::empty());
    lemma_fold_empty(p, m);
    if tm(x, p)(n)(m) {
        let (g, t2) = choose|g: nat, t2: Seq<Seq<u32>>| #[trigger] tags_at(x, g)(n, t2) && fold_ms(p, t2)(m);
        pruvo_xml_spec::interp::tagsuniq::lemma_tags_at_unique(x, f, g);
        assert(t == t2);
    }
}

} // verus!
