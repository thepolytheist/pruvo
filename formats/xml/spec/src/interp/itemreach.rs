//! The names of a names trace are the references in content of the same string (decision 0018,
//! step 6), so the entities `treeitems::closed` reaches are those the graph of references reaches
//! through references in content (`expansion::ref_path` over nodes `(false, n)`).
//!
//! A trace as references (`expansion::element_refs`, `rt_refs`) and a names trace
//! (`treeitems::g_names`) of one string hold the same names in content (`nref`, by
//! `interp::tracerel`). References in attribute values, and in what they read, are all in
//! attribute values (`lemma_att_closed`), so a path of the graph from a reference in content to
//! one in content goes through references in content only (`lemma_path_npath`).

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::{att_value_char_dquote, att_value_char_squote, p_s};
#[cfg(verus_only)]
use crate::defaults::whole;
#[cfg(verus_only)]
use crate::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::expansion::*;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::content::*;
#[cfg(verus_only)]
use crate::interp::refscan::{cleaf, eleaf, lemma_tagree_tags, np, tagree};
#[cfg(verus_only)]
use crate::interp::tracerel::*;
#[cfg(verus_only)]
use crate::interp::treeitems::*;
#[cfg(verus_only)]
use crate::interp::treetags::*;
#[cfg(verus_only)]
use crate::interp::unique::*;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::prolog::p_eq;
#[cfg(verus_only)]
use crate::references::{p_char_ref, p_entity_ref, p_reference};
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;

verus! {

pub type RefT = (bool, Seq<u32>);

// --- Every reference of a trace is in an attribute value ------------------------------------------

/// Every trace of `a` holds only references in attribute values.
pub open spec fn t_att(a: Traced<RefT>) -> bool {
    forall|s: Seq<u32>, o: Seq<RefT>, k: int| #[trigger] a(s, o) && 0 <= k < o.len() ==> (#[trigger] o[k]).0
}

proof fn lemma_t_att_lang(l: Lang)
    ensures
        t_att(t_lang(l, np())),
{
}

proof fn lemma_t_att_cat(a: Traced<RefT>, b: Traced<RefT>)
    requires
        t_att(a),
        t_att(b),
    ensures
        t_att(t_cat(a, b)),
{
    assert forall|s: Seq<u32>, o: Seq<RefT>, k: int| #[trigger] t_cat(a, b)(s, o) && 0 <= k < o.len() implies (#[trigger] o[k]).0 by {
        let (i, j) = choose|i: int, j: int|
            0 <= i <= s.len() && 0 <= j <= o.len() && a(s.subrange(0, i), o.subrange(0, j)) && b(
                s.subrange(i, s.len() as int),
                o.subrange(j, o.len() as int),
            );
        if k < j {
            assert(o.subrange(0, j)[k] == o[k]);
        } else {
            assert(o.subrange(j, o.len() as int)[k - j] == o[k]);
        }
    }
}

proof fn lemma_t_att_alt(a: Traced<RefT>, b: Traced<RefT>)
    requires
        t_att(a),
        t_att(b),
    ensures
        t_att(t_alt(a, b)),
{
}

proof fn lemma_t_att_opt(a: Traced<RefT>)
    requires
        t_att(a),
    ensures
        t_att(t_opt(a)),
{
}

proof fn lemma_t_att_in_star(a: Traced<RefT>, s: Seq<u32>, o: Seq<RefT>, k: int)
    requires
        t_att(a),
        in_t_star(a, s, o),
        0 <= k < o.len(),
    ensures
        o[k].0,
    decreases s.len(),
{
    if s.len() > 0 {
        let (i, j) = choose|i: int, j: int|
            1 <= i <= s.len() && 0 <= j <= o.len() && #[trigger] a(s.subrange(0, i), o.subrange(0, j)) && in_t_star(
                a,
                s.subrange(i, s.len() as int),
                o.subrange(j, o.len() as int),
            );
        if k < j {
            assert(o.subrange(0, j)[k] == o[k]);
        } else {
            lemma_t_att_in_star(a, s.subrange(i, s.len() as int), o.subrange(j, o.len() as int), k - j);
        }
    }
}

proof fn lemma_t_att_star(a: Traced<RefT>)
    requires
        t_att(a),
    ensures
        t_att(t_star(a)),
{
    assert forall|s: Seq<u32>, o: Seq<RefT>, k: int| #[trigger] t_star(a)(s, o) && 0 <= k < o.len() implies (#[trigger] o[k]).0 by {
        lemma_t_att_in_star(a, s, o, k);
    }
}

/// References in attribute values, and attribute values and tags as references.
pub proof fn lemma_att_refs()
    ensures
        t_att(reference_t(np(), name_leaf(true))),
        t_att(att_value_t(np(), np(), name_leaf(true))),
        t_att(att_text_t(np(), np(), name_leaf(true))),
        t_att(stag_t(np(), np(), name_leaf(true))),
        t_att(empty_elem_tag_t(np(), np(), name_leaf(true))),
{
    let p = np();
    let ea = name_leaf(true);
    let rf = reference_t(p, ea);
    lemma_t_att_lang(p_char_ref());
    lemma_t_att_alt(ea, t_lang(p_char_ref(), p));
    lemma_t_att_lang(class(att_value_char_dquote()));
    lemma_t_att_lang(class(att_value_char_squote()));
    lemma_t_att_lang(lit(str("\"")));
    lemma_t_att_lang(lit(str("'")));
    lemma_t_att_alt(t_lang(class(att_value_char_dquote()), p), rf);
    lemma_t_att_alt(t_lang(class(att_value_char_squote()), p), rf);
    lemma_t_att_star(t_alt(t_lang(class(att_value_char_dquote()), p), rf));
    lemma_t_att_star(t_alt(t_lang(class(att_value_char_squote()), p), rf));
    lemma_t_att_cat(t_star(t_alt(t_lang(class(att_value_char_dquote()), p), rf)), t_lang(lit(str("\"")), p));
    lemma_t_att_cat(t_star(t_alt(t_lang(class(att_value_char_squote()), p), rf)), t_lang(lit(str("'")), p));
    lemma_t_att_cat(t_lang(lit(str("\"")), p), t_cat(t_star(t_alt(t_lang(class(att_value_char_dquote()), p), rf)), t_lang(lit(str("\"")), p)));
    lemma_t_att_cat(t_lang(lit(str("'")), p), t_cat(t_star(t_alt(t_lang(class(att_value_char_squote()), p), rf)), t_lang(lit(str("'")), p)));
    let av = att_value_t(p, p, ea);
    lemma_t_att_alt(
        t_cat(t_lang(lit(str("\"")), p), t_cat(t_star(t_alt(t_lang(class(att_value_char_dquote()), p), rf)), t_lang(lit(str("\"")), p))),
        t_cat(t_lang(lit(str("'")), p), t_cat(t_star(t_alt(t_lang(class(att_value_char_squote()), p), rf)), t_lang(lit(str("'")), p))),
    );
    lemma_t_att_lang(class(att_text_char()));
    lemma_t_att_alt(t_lang(class(att_text_char()), p), rf);
    lemma_t_att_star(t_alt(t_lang(class(att_text_char()), p), rf));
    lemma_t_att_lang(p_name_grammar());
    lemma_t_att_lang(p_eq());
    lemma_t_att_lang(p_s());
    lemma_t_att_cat(t_lang(p_eq(), p), av);
    lemma_t_att_cat(t_lang(p_name_grammar(), p), t_cat(t_lang(p_eq(), p), av));
    let at = attribute_t(p, p, ea);
    lemma_t_att_cat(t_lang(p_s(), p), at);
    lemma_t_att_star(t_cat(t_lang(p_s(), p), at));
    lemma_t_att_opt(t_lang(p_s(), p));
    lemma_t_att_lang(lit(str(">")));
    lemma_t_att_lang(lit(str("/>")));
    lemma_t_att_lang(lit(str("<")));
    lemma_t_att_cat(t_opt(t_lang(p_s(), p)), t_lang(lit(str(">")), p));
    lemma_t_att_cat(t_opt(t_lang(p_s(), p)), t_lang(lit(str("/>")), p));
    lemma_t_att_cat(t_star(t_cat(t_lang(p_s(), p), at)), t_cat(t_opt(t_lang(p_s(), p)), t_lang(lit(str(">")), p)));
    lemma_t_att_cat(t_star(t_cat(t_lang(p_s(), p), at)), t_cat(t_opt(t_lang(p_s(), p)), t_lang(lit(str("/>")), p)));
    lemma_t_att_cat(
        t_lang(p_name_grammar(), p),
        t_cat(t_star(t_cat(t_lang(p_s(), p), at)), t_cat(t_opt(t_lang(p_s(), p)), t_lang(lit(str(">")), p))),
    );
    lemma_t_att_cat(
        t_lang(p_name_grammar(), p),
        t_cat(t_star(t_cat(t_lang(p_s(), p), at)), t_cat(t_opt(t_lang(p_s(), p)), t_lang(lit(str("/>")), p))),
    );
    lemma_t_att_cat(
        t_lang(lit(str("<")), p),
        t_cat(
            t_lang(p_name_grammar(), p),
            t_cat(t_star(t_cat(t_lang(p_s(), p), at)), t_cat(t_opt(t_lang(p_s(), p)), t_lang(lit(str(">")), p))),
        ),
    );
    lemma_t_att_cat(
        t_lang(lit(str("<")), p),
        t_cat(
            t_lang(p_name_grammar(), p),
            t_cat(t_star(t_cat(t_lang(p_s(), p), at)), t_cat(t_opt(t_lang(p_s(), p)), t_lang(lit(str("/>")), p))),
        ),
    );
}

// --- A trace as references and a names trace hold the same names in content ----------------------------

/// The names in content of `o1` are the names of `o2`.
pub open spec fn nref() -> Rel2<RefT, Seq<u32>> {
    |o1: Seq<RefT>, o2: Seq<Seq<u32>>|
        (forall|q: int| 0 <= q < o2.len() && is_nm(#[trigger] o2[q]) ==> exists|k: int| 0 <= k < o1.len() && #[trigger] o1[k] == (false, o2[q]))
            && (forall|k: int|
            0 <= k < o1.len() && !(#[trigger] o1[k]).0 ==> exists|q: int| 0 <= q < o2.len() && #[trigger] o2[q] == o1[k].1 && is_nm(o2[q]))
}

/// The references, as `element_refs` and `rt_refs` read them.
pub open spec fn g_er() -> G<RefT> {
    g_refs(np(), np(), name_leaf(false), name_leaf(true))
}

proof fn lemma_rcat_nref()
    ensures
        rcat(nref()),
{
    reveal(rcat);
    let r = nref();
    assert forall|o1: Seq<RefT>, p1: Seq<Seq<u32>>, o2: Seq<RefT>, p2: Seq<Seq<u32>>| #![trigger r(o1 + o2, p1 + p2)] r(o1, p1) && r(o2, p2) implies r(
        o1 + o2,
        p1 + p2,
    ) by {
        let a = o1 + o2;
        let b = p1 + p2;
        assert forall|q: int| 0 <= q < b.len() && is_nm(#[trigger] b[q]) implies exists|k: int| 0 <= k < a.len() && #[trigger] a[k] == (false, b[q]) by {
            if q < p1.len() {
                assert(b[q] == p1[q]);
                let k = choose|k: int| 0 <= k < o1.len() && #[trigger] o1[k] == (false, p1[q]);
                assert(a[k] == o1[k]);
            } else {
                assert(b[q] == p2[q - p1.len()]);
                let k = choose|k: int| 0 <= k < o2.len() && #[trigger] o2[k] == (false, p2[q - p1.len()]);
                assert(a[o1.len() + k] == o2[k]);
            }
        }
        assert forall|k: int| 0 <= k < a.len() && !(#[trigger] a[k]).0 implies exists|q: int| 0 <= q < b.len() && #[trigger] b[q] == a[k].1 && is_nm(b[q]) by {
            if k < o1.len() {
                assert(a[k] == o1[k]);
                let q = choose|q: int| 0 <= q < p1.len() && #[trigger] p1[q] == o1[k].1 && is_nm(p1[q]);
                assert(b[q] == p1[q]);
            } else {
                assert(a[k] == o2[k - o1.len()]);
                let q = choose|q: int| 0 <= q < p2.len() && #[trigger] p2[q] == o2[k - o1.len()].1 && is_nm(p2[q]);
                assert(b[p1.len() + q] == p2[q]);
            }
        }
    }
    assert(r(Seq::empty(), Seq::empty()));
}

/// A leaf with no references against one with no names.
proof fn lemma_nref_flat(o1: Seq<RefT>, o2: Seq<Seq<u32>>)
    requires
        forall|k: int| 0 <= k < o1.len() ==> (#[trigger] o1[k]).0,
        forall|q: int| 0 <= q < o2.len() ==> !is_nm(#[trigger] o2[q]),
    ensures
        nref()(o1, o2),
{
}

pub proof fn lemma_nref_ok()
    ensures
        g_ok(g_er(), g_names(), nref()),
{
    let g1 = g_er();
    let g2 = g_names();
    let r = nref();
    lemma_rcat_nref();
    lemma_att_refs();
    lemma_tagree_tags(false);
    assert(cleaf(false) == np());
    assert(eleaf(false, true) == name_leaf(true));
    assert(tagree(stag_t(np(), np(), name_leaf(true)), p_stag()));
    assert(tagree(empty_elem_tag_t(np(), np(), name_leaf(true)), p_empty_elem_tag()));
    assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] g1.0(s, o) implies p_empty_elem_tag()(s) by {}
    assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] g1.1(s, o) implies p_stag()(s) by {}
    assert forall|s: Seq<u32>, o1: Seq<RefT>, o2: Seq<Seq<u32>>| #[trigger] g1.0(s, o1) && #[trigger] g2.0(s, o2) implies r(o1, o2) by {
        lemma_tag_item(s);
        assert(o2 == seq![s]);
        assert(o2[0] == s);
        assert forall|k: int| 0 <= k < o1.len() implies (#[trigger] o1[k]).0 by {}
        lemma_nref_flat(o1, o2);
    }
    assert forall|s: Seq<u32>, o1: Seq<RefT>, o2: Seq<Seq<u32>>| #[trigger] g1.1(s, o1) && #[trigger] g2.1(s, o2) implies r(o1, o2) by {
        lemma_tag_item(s);
        assert(o2 == seq![s]);
        assert(o2[0] == s);
        assert forall|k: int| 0 <= k < o1.len() implies (#[trigger] o1[k]).0 by {}
        lemma_nref_flat(o1, o2);
    }
    assert forall|s: Seq<u32>, o1: Seq<RefT>, o2: Seq<Seq<u32>>| #[trigger] g1.5(s, o1) && #[trigger] g2.5(s, o2) implies r(o1, o2) by {
        let n = ref_name(s);
        lemma_ref_item(s);
        assert(o1 == seq![(false, n)]);
        assert(o2 == seq![n]);
        assert(o1[0] == (false, n));
        assert(o2[0] == n);
    }
    assert forall|f: Lang| #[trigger] tu2(g1.0, g2.0, f, r) by {
        lemma_tags_det(f);
        lemma_u2_leaf(g1.0, g2.0, p_empty_elem_tag(), p_empty_elem_tag(), f, r);
    }
    assert forall|f: Lang| #[trigger] tu2(g1.1, g2.1, f, r) by {
        lemma_tags_det(f);
        lemma_u2_leaf(g1.1, g2.1, p_stag(), p_stag(), f, r);
    }
    assert forall|f: Lang| #[trigger] tu2(g1.5, g2.5, f, r) by {
        lemma_reference_det(f);
        lemma_det_sub(p_entity_ref(), p_reference(), f);
        lemma_u2_leaf(g1.5, g2.5, p_entity_ref(), p_entity_ref(), f, r);
    }
    assert forall|s: Seq<u32>| p_pi()(s) implies #[trigger] r(g1.3(s), g2.3(s)) by {
        lemma_pi_item(s);
        assert(g2.3(s) == seq![s]);
        assert(g2.3(s)[0] == s);
        lemma_nref_flat(g1.3(s), g2.3(s));
    }
    assert forall|s: Seq<u32>| (p_char_data()(s) || p_cd_sect()(s) || p_comment()(s) || p_etag()(s)) implies #[trigger] r(g1.2(s), g2.2(s)) by {
        lemma_nref_flat(g1.2(s), g2.2(s));
    }
    assert forall|s: Seq<u32>| p_char_ref()(s) implies #[trigger] r(g1.4(s), g2.4(s)) by {
        lemma_nref_flat(g1.4(s), g2.4(s));
    }
}

/// The references of the document element and its names trace hold the same names in content.
pub proof fn lemma_element_nref(w: Seq<u32>, ns: Seq<RefT>, d: nat, u: Seq<Seq<u32>>)
    requires
        element_refs()(w, ns),
        g_at(g_names(), d)(w, u),
    ensures
        nref()(ns, u),
{
    let d1 = choose|d1: nat| #[trigger] element_t_at(nothing(), nothing(), name_leaf(false), name_leaf(true), d1)(w, ns);
    lemma_g_refs_at(np(), np(), name_leaf(false), name_leaf(true), d1);
    lemma_nref_ok();
    lemma_g_element(g_er(), g_names(), nref(), d1, d, w, ns, u);
}

// --- Paths of references in content --------------------------------------------------------------------

/// From a reference in an attribute value, every reference reached is in one.
pub proof fn lemma_att_path(x: Seq<u32>, n: Seq<u32>, b: bool, m: Seq<u32>, kk: nat)
    requires
        ref_path(x, true, n, b, m, kk),
    ensures
        b,
    decreases kk,
{
    lemma_att_refs();
    assert(att_text_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true)) == att_text_t(np(), np(), name_leaf(true)));
    if kk <= 1 {
        let (r, ns, k) = choose|r: Seq<u32>, ns: Seq<RefT>, k: int| rt_of(x, n, r) && #[trigger] rt_refs(true, r, ns) && 0 <= k < ns.len() && #[trigger] ns[k] == (b, m);
    } else {
        let (a2, n2) = choose|a2: bool, n2: Seq<u32>| ref_edge(x, true, n, a2, n2) && ref_path(x, a2, n2, b, m, (kk - 1) as nat);
        let (r, ns, k) = choose|r: Seq<u32>, ns: Seq<RefT>, k: int| rt_of(x, n, r) && #[trigger] rt_refs(true, r, ns) && 0 <= k < ns.len() && #[trigger] ns[k] == (a2, n2);
        assert(a2);
        lemma_att_path(x, n2, b, m, (kk - 1) as nat);
    }
}

/// An edge between references in content is a name of a names trace.
pub proof fn lemma_edge(x: Seq<u32>, us: spec_fn(Seq<u32>) -> Seq<Seq<u32>>, ok: spec_fn(Seq<u32>) -> bool, a: Seq<u32>, m: Seq<u32>)
    requires
        nt_tr(x, us, ok),
        ok(a),
    ensures
        ref_edge(x, false, a, false, m) == ((exists|r: Seq<u32>| rt_of(x, a, r)) && exists|q: int|
            0 <= q < us(a).len() && is_nm(#[trigger] us(a)[q]) && us(a)[q] == m),
{
    if exists|r: Seq<u32>| rt_of(x, a, r) {
        let r = choose|r: Seq<u32>| rt_of(x, a, r);
        let d2 = choose|d: nat| #[trigger] g_content(g_names(), g_at(g_names(), d))(r, us(a));
        lemma_nref_ok();
        // A trace of references of the replacement text, at the depth of the names trace.
        lemma_g_tl_at(g_names(), d2);
        lemma_g_tl_content(g_names(), g_at(g_names(), d2), crate::element::element_at(d2));
        crate::interp::refscan::lemma_tagree_element_at(false, d2);
        let el = element_t_at(np(), cleaf(false), eleaf(false, false), eleaf(false, true), d2);
        crate::interp::refscan::lemma_tagree_content_with(false, el, crate::element::element_at(d2));
        assert(cleaf(false) == np() && eleaf(false, false) == name_leaf(false) && eleaf(false, true) == name_leaf(true));
        let ns = choose|o: Seq<RefT>| #[trigger] content_t_with(np(), cleaf(false), eleaf(false, false), el)(r, o);
        lemma_g_refs_at(np(), np(), name_leaf(false), name_leaf(true), d2);
        assert(content_t_with(np(), np(), name_leaf(false), el) == g_content(g_er(), g_at(g_er(), d2)));
        lemma_g_content_whole(g_er(), g_names(), nref(), d2, d2, r, ns, us(a));
        assert(rt_refs(false, r, ns));
        if ref_edge(x, false, a, false, m) {
            let (r1, ns1, k) = choose|r1: Seq<u32>, ns1: Seq<RefT>, k: int|
                rt_of(x, a, r1) && #[trigger] rt_refs(false, r1, ns1) && 0 <= k < ns1.len() && #[trigger] ns1[k] == (false, m);
            crate::interp::entities::lemma_rt_of_unique(x, a, r, r1);
            crate::interp::refscan::lemma_refs_scan();
            assert(!ns[k].0);
        }
        if exists|q: int| 0 <= q < us(a).len() && is_nm(#[trigger] us(a)[q]) && us(a)[q] == m {
            let q = choose|q: int| 0 <= q < us(a).len() && is_nm(#[trigger] us(a)[q]) && us(a)[q] == m;
            let k = choose|k: int| 0 <= k < ns.len() && #[trigger] ns[k] == (false, us(a)[q]);
            assert(ref_edge(x, false, a, false, m));
        }
    }
}


/// The entities reached in content from the references of a string, as `parser::docroots`'s
/// `root_reach(x, ns, false, n)` states it.
pub open spec fn content_reach(x: Seq<u32>, ns: Seq<RefT>, n: Seq<u32>) -> bool {
    exists|k: int| 0 <= k < ns.len() && (#[trigger] ns[k] == (false, n) || exists|kk: nat| ref_path(x, ns[k].0, ns[k].1, false, n, kk))
}

/// `content_reach` as a set of names.
pub open spec fn cr(x: Seq<u32>, ns: Seq<RefT>) -> spec_fn(Seq<u32>) -> bool {
    |n: Seq<u32>| content_reach(x, ns, n)
}

/// One more edge at the end of a path.
pub proof fn lemma_path_snoc(x: Seq<u32>, a: bool, n: Seq<u32>, b: bool, m: Seq<u32>, c: bool, l: Seq<u32>, kk: nat)
    requires
        ref_path(x, a, n, b, m, kk),
        ref_edge(x, b, m, c, l),
    ensures
        ref_path(x, a, n, c, l, kk + 1),
    decreases kk,
{
    if kk <= 1 {
        assert(ref_path(x, b, m, c, l, 1));
    } else {
        let (a2, n2) = choose|a2: bool, n2: Seq<u32>| ref_edge(x, a, n, a2, n2) && ref_path(x, a2, n2, b, m, (kk - 1) as nat);
        lemma_path_snoc(x, a2, n2, b, m, c, l, (kk - 1) as nat);
    }
}

/// An edge in content from an entity reached in content reaches another.
pub proof fn lemma_cr_step(x: Seq<u32>, ns: Seq<RefT>, a: Seq<u32>, m: Seq<u32>)
    requires
        content_reach(x, ns, a),
        ref_edge(x, false, a, false, m),
    ensures
        content_reach(x, ns, m),
{
    let k = choose|k: int| 0 <= k < ns.len() && (#[trigger] ns[k] == (false, a) || exists|kk: nat| ref_path(x, ns[k].0, ns[k].1, false, a, kk));
    if ns[k] == (false, a) {
        assert(ref_path(x, ns[k].0, ns[k].1, false, m, 1));
    } else {
        let kk = choose|kk: nat| ref_path(x, ns[k].0, ns[k].1, false, a, kk);
        lemma_path_snoc(x, ns[k].0, ns[k].1, false, a, false, m, kk);
    }
}

/// The names that the names traces of entities reached in content read are reached in content.
pub proof fn lemma_nt_cl(x: Seq<u32>, us: spec_fn(Seq<u32>) -> Seq<Seq<u32>>, ns: Seq<RefT>)
    requires
        nt_tr(x, us, cr(x, ns)),
    ensures
        nt_ok(x, us, cr(x, ns)),
{
    assert forall|n: Seq<u32>, r: Seq<u32>, q: int|
        cr(x, ns)(n) && #[trigger] rt_of(x, n, r) && 0 <= q < us(n).len() && is_nm(#[trigger] us(n)[q]) implies cr(x, ns)(us(n)[q]) by {
        lemma_edge(x, us, cr(x, ns), n, us(n)[q]);
        lemma_cr_step(x, ns, n, us(n)[q]);
    }
}

/// A path between references in content is a path over names traces.
pub proof fn lemma_path_npath(x: Seq<u32>, us: spec_fn(Seq<u32>) -> Seq<Seq<u32>>, ns: Seq<RefT>, a: Seq<u32>, b: Seq<u32>, kk: nat)
    requires
        nt_tr(x, us, cr(x, ns)),
        content_reach(x, ns, a),
        kk >= 1,
    ensures
        ref_path(x, false, a, false, b, kk) == npath(x, us, a, b, kk),
    decreases kk,
{
    lemma_edge(x, us, cr(x, ns), a, b);
    if kk == 1 {
        assert(npath(x, us, a, b, 1) == ((exists|r: Seq<u32>| rt_of(x, a, r)) && exists|q: int|
            0 <= q < us(a).len() && is_nm(#[trigger] us(a)[q]) && npath(x, us, us(a)[q], b, 0)));
    } else {
        let k1 = (kk - 1) as nat;
        if ref_path(x, false, a, false, b, kk) {
            let (a2, n2) = choose|a2: bool, n2: Seq<u32>| ref_edge(x, false, a, a2, n2) && ref_path(x, a2, n2, false, b, k1);
            if a2 {
                lemma_att_path(x, n2, false, b, k1);
            }
            lemma_edge(x, us, cr(x, ns), a, n2);
            lemma_cr_step(x, ns, a, n2);
            lemma_path_npath(x, us, ns, n2, b, k1);
            let q = choose|q: int| 0 <= q < us(a).len() && is_nm(#[trigger] us(a)[q]) && us(a)[q] == n2;
            assert(npath(x, us, us(a)[q], b, k1));
        }
        if npath(x, us, a, b, kk) {
            let q = choose|q: int| 0 <= q < us(a).len() && is_nm(#[trigger] us(a)[q]) && npath(x, us, us(a)[q], b, k1);
            let n2 = us(a)[q];
            lemma_edge(x, us, cr(x, ns), a, n2);
            lemma_cr_step(x, ns, a, n2);
            lemma_path_npath(x, us, ns, n2, b, k1);
            assert(ref_edge(x, false, a, false, n2) && ref_path(x, false, n2, false, b, k1));
        }
    }
}

/// Every name of the names trace `u` reaches only entities with fine own items, exactly when every
/// entity the references `ns` of the same string reach in content has fine own items.
pub proof fn lemma_reach_closed(
    k: bool,
    p: spec_fn(Seq<u32>) -> bool,
    x: Seq<u32>,
    us: spec_fn(Seq<u32>) -> Seq<Seq<u32>>,
    ns: Seq<RefT>,
    u: Seq<Seq<u32>>,
)
    requires
        nt_tr(x, us, cr(x, ns)),
        nref()(ns, u),
    ensures
        (forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) ==> closed(k, p, x, us, u[q])) == (forall|n: Seq<u32>|
            #[trigger] content_reach(x, ns, n) && (exists|r: Seq<u32>| rt_of(x, n, r)) ==> own_all(k, p, us(n))),
{
    if forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) ==> closed(k, p, x, us, u[q]) {
        assert forall|n: Seq<u32>| #[trigger] content_reach(x, ns, n) && (exists|r: Seq<u32>| rt_of(x, n, r)) implies own_all(k, p, us(n)) by {
            let kk = choose|kk: int| 0 <= kk < ns.len() && (#[trigger] ns[kk] == (false, n) || exists|j: nat| ref_path(x, ns[kk].0, ns[kk].1, false, n, j));
            if ns[kk] == (false, n) {
                let q = choose|q: int| 0 <= q < u.len() && #[trigger] u[q] == ns[kk].1 && is_nm(u[q]);
                assert(npath(x, us, u[q], n, 0));
            } else {
                let j = choose|j: nat| ref_path(x, ns[kk].0, ns[kk].1, false, n, j);
                if ns[kk].0 {
                    lemma_att_path(x, ns[kk].1, false, n, j);
                }
                assert(j >= 1);
                lemma_path_npath(x, us, ns, ns[kk].1, n, j);
                let q = choose|q: int| 0 <= q < u.len() && #[trigger] u[q] == ns[kk].1 && is_nm(u[q]);
                assert(npath(x, us, u[q], n, j));
            }
        }
    }
    if forall|n: Seq<u32>| #[trigger] content_reach(x, ns, n) && (exists|r: Seq<u32>| rt_of(x, n, r)) ==> own_all(k, p, us(n)) {
        assert forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) implies closed(k, p, x, us, u[q]) by {
            let kk = choose|kk: int| 0 <= kk < ns.len() && #[trigger] ns[kk] == (false, u[q]);
            assert forall|b: Seq<u32>, j: nat| #[trigger] npath(x, us, u[q], b, j) && (exists|r: Seq<u32>| rt_of(x, b, r)) implies own_all(
                k,
                p,
                us(b),
            ) by {
                if j == 0 {
                    assert(content_reach(x, ns, b));
                } else {
                    lemma_path_npath(x, us, ns, u[q], b, j);
                    assert(content_reach(x, ns, b));
                }
            }
        }
    }
}

} // verus!
