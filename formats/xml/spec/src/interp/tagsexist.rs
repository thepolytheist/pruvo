//! A document that passes the XML 1.0 rules has a reading of its start tags (decision 0012,
//! point 8, the existence half, step 3).
//!
//! T4a gives the document element an expansion (`t4a::lemma_doc_expansion_exists`). The
//! expansion's trace gives a trace of the element's references in which each expands one level
//! down (`lemma_exp_refs_c`), and a trace of references whose content references all have
//! readings gives a reading of the start tags (`lemma_refs_tags_at`). By induction on the depth of
//! expansion, every reference that expands has a reading (`lemma_tags_of_exp`), and so does the
//! document element (`lemma_doc_tags_exist`).

#[cfg(verus_only)]
use crate::defaults::{
    ref_tags, tag_content_t, tag_element_t, tag_element_t_at, tag_element_t_with, tags_at,
    tags_with, whole,
};
#[cfg(verus_only)]
use crate::element::{p_element, p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::expansion::{
    char_of_ref, content_t, content_t_with, copy, doc_expansion, doc_split, doc_split_raw,
    element_refs, element_t, element_t_at, empty_elem_tag_t, exp_at, exp_leaf, exp_with, name_leaf,
    nothing, ref_name, rt_of, rt_refs, stag_t,
};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::refscan::{RefT, cleaf, eleaf, lemma_tagree_tags, np};
#[cfg(verus_only)]
use crate::interp::simtrace::{
    Rel, emit_ok, lemma_sim_alt, lemma_sim_cat, lemma_sim_content, lemma_sim_content_with,
    lemma_sim_element, lemma_sim_lang, rel_ok, sim,
};
#[cfg(verus_only)]
use crate::interp::t4a::{all_expand_at, has_exp, p_doc_ok};
#[cfg(verus_only)]
use crate::params::dtd_text;
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;

verus! {

// --- From an expansion to references -----------------------------------------------------------------

/// The references of an expanded string all expand by `inner`.
pub open spec fn ae(inner: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool) -> Rel<u32, RefT> {
    |s: Seq<u32>, o: Seq<u32>, ns: Seq<RefT>| all_expand_at(inner, ns)
}

/// Any trace.
pub open spec fn any_g<A>() -> spec_fn(Seq<A>) -> bool {
    |o: Seq<A>| true
}

proof fn lemma_ae_leaf(inner: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool, a: bool)
    ensures
        sim(exp_leaf(inner, a), name_leaf(a), ae(inner), any_g::<u32>()),
{
    assert forall|s: Seq<u32>, o: Seq<u32>| #[trigger] exp_leaf(inner, a)(s, o) && any_g::<u32>()(o) implies exists|o2: Seq<RefT>|
        #[trigger] name_leaf(a)(s, o2) && ae(inner)(s, o, o2) by {
        let o2 = seq![(a, ref_name(s))];
        assert(name_leaf(a)(s, o2));
        assert(inner(o2[0].0, o2[0].1, o));
        assert(has_exp(inner, o2[0]));
        assert(all_expand_at(inner, o2));
    }
}

/// The leaves of an expansion and of a trace of references.
proof fn lemma_ae_leaves(inner: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool)
    ensures
        crate::interp::simtrace::leaves_ok(
            copy(),
            char_of_ref(),
            exp_leaf(inner, false),
            exp_leaf(inner, true),
            nothing::<RefT>(),
            nothing::<RefT>(),
            name_leaf(false),
            name_leaf(true),
            ae(inner),
            any_g::<u32>(),
        ),
{
    reveal(rel_ok);
    assert forall|s1: Seq<u32>, o1: Seq<u32>, p1: Seq<RefT>, s2: Seq<u32>, o2: Seq<u32>, p2: Seq<RefT>|
        #![trigger ae(inner)(s1 + s2, o1 + o2, p1 + p2)]
        ae(inner)(s1, o1, p1) && ae(inner)(s2, o2, p2) implies ae(inner)(s1 + s2, o1 + o2, p1 + p2) by {
        assert forall|k: int| 0 <= k < (p1 + p2).len() implies #[trigger] has_exp(inner, (p1 + p2)[k]) by {
            if k < p1.len() {
                assert((p1 + p2)[k] == p1[k]);
                assert(has_exp(inner, p1[k]));
            } else {
                assert((p1 + p2)[k] == p2[k - p1.len()]);
                assert(has_exp(inner, p2[k - p1.len()]));
            }
        }
    }
    assert(all_expand_at(inner, Seq::<RefT>::empty()));
    assert forall|s: Seq<u32>| #[trigger] ae(inner)(s, copy()(s), nothing::<RefT>()(s)) by {
        assert(all_expand_at(inner, nothing::<RefT>()(s)));
    }
    assert forall|s: Seq<u32>| crate::references::p_char_ref()(s) implies #[trigger] ae(inner)(s, char_of_ref()(s), nothing::<RefT>()(s)) by {
        assert(all_expand_at(inner, nothing::<RefT>()(s)));
    }
    lemma_ae_leaf(inner, false);
    lemma_ae_leaf(inner, true);
}

/// **An expanded replacement text's references all expand, one level down.**
proof fn lemma_exp_refs_c(inner: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool, r: Seq<u32>, t: Seq<u32>) -> (ns: Seq<RefT>)
    requires
        content_t(copy(), char_of_ref(), exp_leaf(inner, false), exp_leaf(inner, true))(r, t),
    ensures
        rt_refs(false, r, ns),
        all_expand_at(inner, ns),
{
    lemma_ae_leaves(inner);
    lemma_sim_content(
        copy(),
        char_of_ref(),
        exp_leaf(inner, false),
        exp_leaf(inner, true),
        nothing::<RefT>(),
        nothing::<RefT>(),
        name_leaf(false),
        name_leaf(true),
        ae(inner),
        any_g::<u32>(),
    );
    choose|ns: Seq<RefT>| #[trigger] content_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(false), name_leaf(true))(r, ns) && ae(inner)(r, t, ns)
}

/// **An expanded element's references all expand.**
proof fn lemma_exp_refs_e(inner: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool, u: Seq<u32>, t: Seq<u32>) -> (ns: Seq<RefT>)
    requires
        element_t(copy(), char_of_ref(), exp_leaf(inner, false), exp_leaf(inner, true))(u, t),
    ensures
        element_refs()(u, ns),
        all_expand_at(inner, ns),
{
    lemma_ae_leaves(inner);
    lemma_sim_element(
        copy(),
        char_of_ref(),
        exp_leaf(inner, false),
        exp_leaf(inner, true),
        nothing::<RefT>(),
        nothing::<RefT>(),
        name_leaf(false),
        name_leaf(true),
        ae(inner),
        any_g::<u32>(),
    );
    choose|ns: Seq<RefT>| #[trigger] element_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(false), name_leaf(true))(u, ns) && ae(inner)(u, t, ns)
}

// --- From references to start tags ------------------------------------------------------------------

/// Every reference in content among `o` has a reading by `inner`.
pub open spec fn content_read(inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool) -> spec_fn(Seq<RefT>) -> bool {
    |o: Seq<RefT>| forall|k: int| 0 <= k < o.len() && !(#[trigger] o[k]).0 ==> exists|tm: Seq<Seq<u32>>| #[trigger] inner(o[k].1, tm)
}

/// Any pair of traces.
pub open spec fn any_rt() -> Rel<RefT, Seq<u32>> {
    |s: Seq<u32>, o: Seq<RefT>, o2: Seq<Seq<u32>>| true
}

proof fn lemma_rt_ok(inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool)
    ensures
        rel_ok(any_rt(), content_read(inner)),
        emit_ok(nothing::<RefT>(), nothing::<RefT>(), nothing::<Seq<u32>>(), nothing::<Seq<u32>>(), any_rt()),
        sim(name_leaf(false), ref_tags(inner), any_rt(), content_read(inner)),
{
    reveal(rel_ok);
    let g = content_read(inner);
    assert forall|o: Seq<RefT>, i: int, j: int| g(o) && 0 <= i <= j <= o.len() implies #[trigger] g(o.subrange(i, j)) by {
        assert forall|k: int| 0 <= k < o.subrange(i, j).len() && !(#[trigger] o.subrange(i, j)[k]).0 implies exists|tm: Seq<Seq<u32>>|
            #[trigger] inner(o.subrange(i, j)[k].1, tm) by {
            assert(o.subrange(i, j)[k] == o[i + k]);
        }
    }
    assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] name_leaf(false)(s, o) && g(o) implies exists|o2: Seq<Seq<u32>>| #[trigger] ref_tags(inner)(s, o2)
        && any_rt()(s, o, o2) by {
        assert(!o[0].0);
        let tm = choose|tm: Seq<Seq<u32>>| #[trigger] inner(o[0].1, tm);
        assert(ref_tags(inner)(s, tm));
    }
}

/// A tag trace gives the tag as one item.
proof fn lemma_rt_tag(inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool, tr: Traced<RefT>, l: Lang)
    requires
        crate::interp::refscan::tagree(tr, l),
    ensures
        sim(tr, t_lang(l, whole()), any_rt(), content_read(inner)),
{
    assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] tr(s, o) && content_read(inner)(o) implies exists|o2: Seq<Seq<u32>>| #[trigger] t_lang(l, whole())(s, o2)
        && any_rt()(s, o, o2) by {
        assert(l(s));
        assert(t_lang(l, whole())(s, whole()(s)));
    }
}

/// **References whose content references all have readings give a reading of the start tags**,
/// at the same depth.
proof fn lemma_refs_tags_at(inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool, d: nat)
    ensures
        sim(element_t_at(np(), np(), name_leaf(false), name_leaf(true), d), tag_element_t_at(ref_tags(inner), d), any_rt(), content_read(inner)),
    decreases d,
{
    let r = any_rt();
    let g = content_read(inner);
    let ea = name_leaf(true);
    let ec = name_leaf(false);
    if d == 0 {
        assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] element_t_at(np(), np(), ec, ea, 0)(s, o) && g(o) implies exists|o2: Seq<Seq<u32>>|
            #[trigger] tag_element_t_at(ref_tags(inner), 0)(s, o2) && r(s, o, o2) by {}
    } else {
        let dm = (d - 1) as nat;
        lemma_refs_tags_at(inner, dm);
        lemma_rt_ok(inner);
        let in1 = element_t_at(np(), np(), ec, ea, dm);
        let in2 = tag_element_t_at(ref_tags(inner), dm);
        lemma_sim_content_with(np(), np(), ec, in1, nothing::<Seq<u32>>(), nothing::<Seq<u32>>(), ref_tags(inner), in2, r, g);
        lemma_tagree_tags(false);
        crate::interp::refscan::lemma_leaves();
        assert(cleaf(false) == np());
        assert(eleaf(false, true) == ea);
        lemma_rt_tag(inner, empty_elem_tag_t(np(), np(), ea), p_empty_elem_tag());
        lemma_rt_tag(inner, stag_t(np(), np(), ea), p_stag());
        lemma_sim_lang(p_etag(), np(), nothing::<Seq<u32>>(), r, g);
        let ct1 = content_t_with(np(), np(), ec, in1);
        let ct2 = content_t_with(nothing::<Seq<u32>>(), nothing::<Seq<u32>>(), ref_tags(inner), in2);
        let et1 = t_lang(p_etag(), np());
        let et2 = t_lang(p_etag(), nothing::<Seq<u32>>());
        lemma_sim_cat(ct1, et1, ct2, et2, r, g);
        lemma_sim_cat(stag_t(np(), np(), ea), t_cat(ct1, et1), t_lang(p_stag(), whole()), t_cat(ct2, et2), r, g);
        lemma_sim_alt(
            empty_elem_tag_t(np(), np(), ea),
            t_cat(stag_t(np(), np(), ea), t_cat(ct1, et1)),
            t_lang(p_empty_elem_tag(), whole()),
            t_cat(t_lang(p_stag(), whole()), t_cat(ct2, et2)),
            r,
            g,
        );
        assert(tag_element_t_at(ref_tags(inner), d) == tag_element_t_with(ref_tags(inner), in2));
    }
}

/// The content references of `ns` that expand by `exp_at(x, f)` have readings at `f`.
proof fn lemma_read_refs(x: Seq<u32>, f: nat, ns: Seq<RefT>)
    requires
        all_expand_at(exp_at(x, f), ns),
        forall|n: Seq<u32>, t: Seq<u32>| #[trigger] exp_at(x, f)(false, n, t) ==> exists|tn: Seq<Seq<u32>>| #[trigger] tags_at(x, f)(n, tn),
    ensures
        content_read(tags_at(x, f))(ns),
{
    assert forall|k: int| 0 <= k < ns.len() && !(#[trigger] ns[k]).0 implies exists|tm: Seq<Seq<u32>>| #[trigger] tags_at(x, f)(ns[k].1, tm) by {
        assert(has_exp(exp_at(x, f), ns[k]));
        let t = choose|t: Seq<u32>| #[trigger] exp_at(x, f)(ns[k].0, ns[k].1, t);
        assert(exp_at(x, f)(false, ns[k].1, t));
    }
}

/// **Every reference in content that expands at fuel `f` has a reading of its start tags at `f`.**
pub proof fn lemma_tags_of_exp(x: Seq<u32>, f: nat)
    ensures
        forall|n: Seq<u32>, t: Seq<u32>| #[trigger] exp_at(x, f)(false, n, t) ==> exists|tn: Seq<Seq<u32>>| #[trigger] tags_at(x, f)(n, tn),
    decreases f,
{
    if f > 0 {
        let g = (f - 1) as nat;
        lemma_tags_of_exp(x, g);
        assert(exp_at(x, f) == exp_with(x, exp_at(x, g)));
        assert(tags_at(x, f) == tags_with(x, tags_at(x, g)));
        assert forall|n: Seq<u32>, t: Seq<u32>| #[trigger] exp_at(x, f)(false, n, t) implies exists|tn: Seq<Seq<u32>>| #[trigger] tags_at(x, f)(n, tn) by {
            if exists|r: Seq<u32>| rt_of(x, n, r) {
                let r = choose|r: Seq<u32>|
                    rt_of(x, n, r) && content_t(copy(), char_of_ref(), exp_leaf(exp_at(x, g), false), exp_leaf(exp_at(x, g), true))(r, t);
                let ns = lemma_exp_refs_c(exp_at(x, g), r, t);
                lemma_read_refs(x, g, ns);
                let d = choose|d: nat| #[trigger] content_t_with(np(), np(), name_leaf(false), element_t_at(np(), np(), name_leaf(false), name_leaf(true), d))(r, ns);
                lemma_refs_tags_at(tags_at(x, g), d);
                lemma_rt_ok(tags_at(x, g));
                lemma_sim_content_with(
                    np(),
                    np(),
                    name_leaf(false),
                    element_t_at(np(), np(), name_leaf(false), name_leaf(true), d),
                    nothing::<Seq<u32>>(),
                    nothing::<Seq<u32>>(),
                    ref_tags(tags_at(x, g)),
                    tag_element_t_at(ref_tags(tags_at(x, g)), d),
                    any_rt(),
                    content_read(tags_at(x, g)),
                );
                let tn = choose|tn: Seq<Seq<u32>>|
                    #[trigger] content_t_with(nothing::<Seq<u32>>(), nothing::<Seq<u32>>(), ref_tags(tags_at(x, g)), tag_element_t_at(ref_tags(tags_at(x, g)), d))(
                        r,
                        tn,
                    ) && any_rt()(r, ns, tn);
                assert(tag_content_t(ref_tags(tags_at(x, g)))(r, tn));
                assert(tags_at(x, f)(n, tn));
            } else {
                assert(tags_at(x, f)(n, Seq::<Seq<u32>>::empty()));
            }
        }
    }
}

/// **The document element of a document that passes the XML 1.0 rules has a reading of its
/// start tags.**
pub proof fn lemma_doc_tags_exist(t: Seq<u32>, x0: Seq<u32>, i: int, j: int) -> (r: (nat, Seq<Seq<u32>>))
    requires
        p_doc_ok(t),
        doc_split_raw(t, x0, i, j),
        p_element()(t.subrange(i, j)),
    ensures
        tag_element_t(ref_tags(tags_at(dtd_text(t, x0), r.0)))(t.subrange(i, j), r.1),
{
    crate::interp::t4a::lemma_doc_expansion_exists(t);
    let e = choose|e: Seq<u32>| doc_expansion(t, e);
    let (x, i2, j2, f, te) = choose|x: Seq<u32>, i2: int, j2: int, f: nat, te: Seq<u32>|
        #![trigger doc_split(t, x, i2, j2), exp_at(x, f), te.len()]
        doc_split(t, x, i2, j2) && element_t(copy(), char_of_ref(), exp_leaf(exp_at(x, f), false), exp_leaf(exp_at(x, f), true))(
            t.subrange(i2, j2),
            te,
        ) && e == t.subrange(0, i2) + te + t.subrange(j2, t.len() as int);
    let x2 = choose|x2: Seq<u32>| #[trigger] doc_split_raw(t, x2, i2, j2) && x == dtd_text(t, x2);
    let ns = lemma_exp_refs_e(exp_at(x, f), t.subrange(i2, j2), te);
    crate::interp::refscan::lemma_element_refs_iff(t.subrange(i2, j2));
    crate::interp::split::lemma_doc_split_unique(t, x0, i, j, x2, i2, j2);
    lemma_tags_of_exp(x, f);
    lemma_read_refs(x, f, ns);
    let u = t.subrange(i, j);
    let d = choose|d: nat| #[trigger] element_t_at(nothing::<RefT>(), nothing::<RefT>(), name_leaf(false), name_leaf(true), d)(u, ns);
    assert(np() == nothing::<RefT>());
    lemma_refs_tags_at(tags_at(x, f), d);
    let ts = choose|ts: Seq<Seq<u32>>| #[trigger] tag_element_t_at(ref_tags(tags_at(x, f)), d)(u, ts) && any_rt()(u, ns, ts);
    assert(tag_element_t(ref_tags(tags_at(x, f)))(u, ts));
    (f, ts)
}

} // verus!
