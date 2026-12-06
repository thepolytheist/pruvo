//! A document that breaks `OUT-OF-SCOPE-UNREAD-ENTITY` has no tree (decision 0012, point 5): a
//! tree reads every reference it holds, and reading one needs its replacement text. Shown in the
//! contrapositive, in two parts: in a document with a tree, every reference its document element
//! reaches can be read (part (A), `lemma_tree_no_unread_a`), and so can every reference that a
//! default one of its elements receives reaches (part (B), `lemma_tree_no_unread_b`); together,
//! `lemma_tree_not_out_of_scope`.
//!
//! A name read in attribute values (`good_a`) has a replacement text, and the references in that
//! text, and in a normalized attribute value, are read in turn; so for content (`good_c`). A trace
//! of the tree, or of a normalized text, gives a trace of its references in which every one is read
//! (a simulation, `interp::simtrace`); the references of a string have one trace
//! (`refscan::lemma_refs_scan`), so it is that one. For part (B), a second simulation gives the
//! start tags of the document element with the tree's attributes (`tags_attr`); those start tags
//! are the only ones (`tagsuniq::lemma_tags_unique`), so every default they receive is normalized.

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::{att_value_char_dquote, att_value_char_squote};
#[cfg(verus_only)]
use crate::common::{p_att_value, p_s};
#[cfg(verus_only)]
use crate::defaults::tag_names_t;
#[cfg(verus_only)]
use crate::defaults::{
    att_default_of, has_default, ref_tags, tag_content_t, tag_element_t, tag_element_t_at,
    tag_element_t_with, tags_at, tags_with, whole,
};
#[cfg(verus_only)]
use crate::element::p_element;
#[cfg(verus_only)]
use crate::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::entities::{ge_declared_in, predefined_entity};
#[cfg(verus_only)]
use crate::expansion::{
    att_text_char, att_text_t, att_value_t, char_of_ref, legal_char_ref, name_leaf, nothing,
    ref_name, reference_t, rt_of, rt_refs,
};
#[cfg(verus_only)]
use crate::expansion::{attribute_t, empty_elem_tag_t, stag_t};
#[cfg(verus_only)]
use crate::expansion::{content_t_with, element_refs, element_t_at, element_t_with};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::refscan::{
    RefT, Sc, lemma_lcons_names, lemma_lcons_tag_lits, lemma_refs_scan, lemma_tcons_alt,
    lemma_tcons_attributes, lemma_tcons_cat, lemma_tcons_lang, tcons,
};
#[cfg(verus_only)]
use crate::interp::simtrace::{Rel, lemma_sim_alt, lemma_sim_lang, lemma_sim_star, rel_ok, sim};
#[cfg(verus_only)]
use crate::interp::simtrace::{lemma_sim_cat, lemma_sim_opt};
#[cfg(verus_only)]
use crate::interp::treetags::tag_nm;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::normalize::{att_char, att_item, att_value_norm, norm_at, norm_leaf, norm_with};
#[cfg(verus_only)]
use crate::normalize::{att_collapse, att_norm, att_type_of};
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::prolog::p_eq;
#[cfg(verus_only)]
use crate::references::p_char_ref;
#[cfg(verus_only)]
use crate::traced::*;
#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;

verus! {

// --- Names read in attribute values ---------------------------------------------------------------

/// The name `n` has a normalized text over the declarations `x`, at some fuel
/// (`normalize::norm_at`): a reference to it in an attribute value is read.
pub open spec fn good_a(x: Seq<u32>, n: Seq<u32>) -> bool {
    exists|f: nat, t: Seq<u32>| #[trigger] norm_at(x, f)(n, t)
}

/// A name read in attribute values is not one `tree::unread_ref` holds of.
pub proof fn lemma_good_a_read(x: Seq<u32>, n: Seq<u32>)
    requires
        good_a(x, n),
    ensures
        !unread_ref(x, n),
{
    let (f, t) = choose|f: nat, t: Seq<u32>| #[trigger] norm_at(x, f)(n, t);
    assert(f > 0);
    assert(norm_at(x, f) == norm_with(x, norm_at(x, (f - 1) as nat)));
}

/// Every reference in `ns` is in an attribute value and is read over `x`.
pub open spec fn att_good(x: Seq<u32>, ns: Seq<RefT>) -> bool {
    forall|k: int| 0 <= k < ns.len() ==> (#[trigger] ns[k]).0 && good_a(x, ns[k].1)
}

/// The relation of the simulation: the references are read.
pub open spec fn ar(x: Seq<u32>) -> Rel<u32, RefT> {
    |s: Seq<u32>, o: Seq<u32>, ns: Seq<RefT>| att_good(x, ns)
}

/// Any trace.
pub open spec fn gt() -> spec_fn(Seq<u32>) -> bool {
    |o: Seq<u32>| true
}

proof fn lemma_ar_ok(x: Seq<u32>)
    ensures
        rel_ok(ar(x), gt()),
{
    reveal(rel_ok);
    assert(att_good(x, Seq::<RefT>::empty()));
    assert forall|s1: Seq<u32>, o1: Seq<u32>, p1: Seq<RefT>, s2: Seq<u32>, o2: Seq<u32>, p2: Seq<RefT>|
        #![trigger ar(x)(s1 + s2, o1 + o2, p1 + p2)]
        ar(x)(s1, o1, p1) && ar(x)(s2, o2, p2) implies ar(x)(s1 + s2, o1 + o2, p1 + p2) by {
        assert forall|k: int| 0 <= k < (p1 + p2).len() implies (#[trigger] (p1 + p2)[k]).0 && good_a(x, (p1 + p2)[k].1) by {
            if k < p1.len() {
                assert((p1 + p2)[k] == p1[k]);
            } else {
                assert((p1 + p2)[k] == p2[k - p1.len()]);
            }
        }
    }
}

/// The references of attribute text, traced, with every reference read: one item.
proof fn lemma_sim_item(x: Seq<u32>, f: nat)
    ensures
        sim(
            att_item(norm_at(x, f)),
            t_alt(t_lang(class(att_text_char()), nothing::<RefT>()), reference_t(nothing::<RefT>(), name_leaf(true))),
            ar(x),
            gt(),
        ),
{
    let r = ar(x);
    let g = gt();
    lemma_sim_lang(class(att_text_char()), att_char(), nothing::<RefT>(), r, g);
    let nl = norm_leaf(norm_at(x, f));
    assert(sim(nl, name_leaf(true), r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<u32>| #[trigger] nl(s, o) && g(o) implies exists|o2: Seq<RefT>| #[trigger] name_leaf(true)(s, o2) && r(s, o, o2) by {
            let o2 = seq![(true, ref_name(s))];
            assert(norm_at(x, f)(ref_name(s), o));
            assert(good_a(x, ref_name(s)));
            assert(name_leaf(true)(s, o2));
            assert(att_good(x, o2));
        }
    }
    let lc = t_lang(legal_char_ref(), char_of_ref());
    let pc = t_lang(p_char_ref(), nothing::<RefT>());
    assert(sim(lc, pc, r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<u32>| #[trigger] lc(s, o) && g(o) implies exists|o2: Seq<RefT>| #[trigger] pc(s, o2) && r(s, o, o2) by {
            assert(pc(s, Seq::<RefT>::empty()));
            assert(att_good(x, Seq::<RefT>::empty()));
        }
    }
    lemma_sim_alt(nl, lc, name_leaf(true), pc, r, g);
    assert(reference_t(nothing::<RefT>(), name_leaf(true)) == t_alt(name_leaf(true), pc));
    lemma_sim_alt(t_lang(class(att_text_char()), att_char()), t_alt(nl, lc), t_lang(class(att_text_char()), nothing::<RefT>()), reference_t(nothing::<RefT>(), name_leaf(true)), r, g);
}

/// **The references of normalized attribute text are read**: a text with a normalized trace at
/// fuel `f` has a reference trace in which every reference is read.
pub proof fn lemma_sim_att_text(x: Seq<u32>, f: nat)
    ensures
        sim(t_star(att_item(norm_at(x, f))), att_text_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true)), ar(x), gt()),
{
    lemma_ar_ok(x);
    lemma_sim_item(x, f);
    lemma_sim_star(
        att_item(norm_at(x, f)),
        t_alt(t_lang(class(att_text_char()), nothing::<RefT>()), reference_t(nothing::<RefT>(), name_leaf(true))),
        ar(x),
        gt(),
    );
}

/// A text with a normalized trace has its references read.
pub proof fn lemma_att_text_good(x: Seq<u32>, f: nat, r: Seq<u32>, t: Seq<u32>, ns: Seq<RefT>)
    requires
        t_star(att_item(norm_at(x, f)))(r, t),
        rt_refs(true, r, ns),
    ensures
        att_good(x, ns),
{
    lemma_sim_att_text(x, f);
    let ns2 = choose|ns2: Seq<RefT>| #[trigger] att_text_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(r, ns2) && ar(x)(r, t, ns2);
    assert(rt_refs(true, r, ns2));
    lemma_refs_scan();
}

/// **Read names are closed under replacement texts**: the references in the replacement text of a
/// name read in attribute values are read too.
pub proof fn lemma_good_a_rt(x: Seq<u32>, n: Seq<u32>, r: Seq<u32>, ns: Seq<RefT>)
    requires
        good_a(x, n),
        rt_of(x, n, r),
        rt_refs(true, r, ns),
    ensures
        att_good(x, ns),
{
    let (f, t) = choose|f: nat, t: Seq<u32>| #[trigger] norm_at(x, f)(n, t);
    assert(f > 0);
    assert(norm_at(x, f) == norm_with(x, norm_at(x, (f - 1) as nat)));
    let r2 = choose|r2: Seq<u32>| rt_of(x, n, r2) && t_star(att_item(norm_at(x, (f - 1) as nat)))(r2, t);
    crate::interp::entities::lemma_rt_of_unique(x, n, r, r2);
    lemma_att_text_good(x, (f - 1) as nat, r, t, ns);
}

// --- Attribute values -------------------------------------------------------------------------------

/// The relation of a simulation that keeps the trace.
pub open spec fn same() -> Rel<RefT, RefT> {
    |s: Seq<u32>, o: Seq<RefT>, o2: Seq<RefT>| o2 == o
}

/// Any trace of references.
pub open spec fn gr() -> spec_fn(Seq<RefT>) -> bool {
    |o: Seq<RefT>| true
}

proof fn lemma_same_ok()
    ensures
        rel_ok(same(), gr()),
{
    reveal(rel_ok);
}

/// The characters of a quoted value are characters of attribute text: a trace of the value's
/// inside is one of attribute text, with the same references.
proof fn lemma_sim_quoted(qc: spec_fn(u32) -> bool)
    requires
        forall|c: u32| #[trigger] qc(c) ==> att_text_char()(c),
    ensures
        sim(
            t_star(t_alt(t_lang(class(qc), nothing::<RefT>()), reference_t(nothing::<RefT>(), name_leaf(true)))),
            att_text_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true)),
            same(),
            gr(),
        ),
{
    let r = same();
    let g = gr();
    let a = t_lang(class(qc), nothing::<RefT>());
    let b = t_lang(class(att_text_char()), nothing::<RefT>());
    let rf = reference_t(nothing::<RefT>(), name_leaf(true));
    lemma_same_ok();
    assert(sim(a, b, r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] a(s, o) && g(o) implies exists|o2: Seq<RefT>| #[trigger] b(s, o2) && r(s, o, o2) by {
            assert(qc(s[0]));
            assert(b(s, o));
        }
    }
    assert(sim(rf, rf, r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] rf(s, o) && g(o) implies exists|o2: Seq<RefT>| #[trigger] rf(s, o2) && r(s, o, o2) by {
            assert(rf(s, o) && r(s, o, o));
        }
    }
    lemma_sim_alt(a, rf, b, rf, r, g);
    lemma_sim_star(t_alt(a, rf), t_alt(b, rf), r, g);
}

/// One quoting of a value: its references are those of its inside, read as attribute text.
proof fn lemma_quoted_refs(q: Seq<u32>, qc: spec_fn(u32) -> bool, v: Seq<u32>, ns: Seq<RefT>)
    requires
        q.len() == 1,
        forall|c: u32| #[trigger] qc(c) ==> att_text_char()(c),
        t_cat(
            t_lang(lit(q), nothing::<RefT>()),
            t_cat(t_star(t_alt(t_lang(class(qc), nothing::<RefT>()), reference_t(nothing::<RefT>(), name_leaf(true)))), t_lang(lit(q), nothing::<RefT>())),
        )(v, ns),
    ensures
        v.len() >= 2,
        rt_refs(true, v.subrange(1, v.len() - 1), ns),
{
    let qs = t_lang(lit(q), nothing::<RefT>());
    let body = t_star(t_alt(t_lang(class(qc), nothing::<RefT>()), reference_t(nothing::<RefT>(), name_leaf(true))));
    assert(v.subrange(0, v.len() as int) =~= v);
    let (m1, q1) = crate::interp::tags::lemma_t_mid(qs, t_cat(body, qs), v, 0, v.len() as int, ns);
    let rest = ns.subrange(q1, ns.len() as int);
    let (m2, q2) = crate::interp::tags::lemma_t_mid(body, qs, v, m1, v.len() as int, rest);
    assert(lit(q)(v.subrange(0, m1)));
    assert(lit(q)(v.subrange(m2, v.len() as int)));
    assert(m1 == 1);
    assert(m2 == v.len() - 1);
    assert(ns.subrange(0, q1) =~= Seq::<RefT>::empty());
    assert(rest.subrange(q2, rest.len() as int) =~= Seq::<RefT>::empty());
    let mid = rest.subrange(0, q2);
    assert(ns =~= ns.subrange(0, q1) + rest);
    assert(rest =~= mid + rest.subrange(q2, rest.len() as int));
    assert(ns =~= mid);
    lemma_sim_quoted(qc);
    let ns2 = choose|ns2: Seq<RefT>| #[trigger] att_text_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(v.subrange(1, v.len() - 1), ns2) && same()(v.subrange(1, v.len() - 1), mid, ns2);
}

/// **The references of a normalized attribute value are read**: every reference in an
/// [10] `AttValue` with a normalized value over `x` is read over `x`.
pub proof fn lemma_att_value_good(x: Seq<u32>, v: Seq<u32>, u: Seq<u32>, ns: Seq<RefT>)
    requires
        att_value_norm(x, v, u),
        att_value_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(v, ns),
    ensures
        att_good(x, ns),
{
    reveal_strlit("\"");
    reveal_strlit("'");
    let rf = reference_t(nothing::<RefT>(), name_leaf(true));
    let dq = t_cat(
        t_lang(lit(str("\"")), nothing::<RefT>()),
        t_cat(t_star(t_alt(t_lang(class(att_value_char_dquote()), nothing::<RefT>()), rf)), t_lang(lit(str("\"")), nothing::<RefT>())),
    );
    if dq(v, ns) {
        lemma_quoted_refs(str("\""), att_value_char_dquote(), v, ns);
    } else {
        lemma_quoted_refs(str("'"), att_value_char_squote(), v, ns);
    }
    let inner = v.subrange(1, v.len() - 1);
    let f = choose|f: nat| #![trigger norm_at(x, f)] t_star(att_item(norm_at(x, f)))(inner, u);
    lemma_att_text_good(x, f, inner, u, ns);
}

// --- Tags ---------------------------------------------------------------------------------------------

/// The references of a [40] `STag` or [44] `EmptyElemTag`, traced in the shape of
/// `tree::tag_parts_t`: those of its attribute values.
pub open spec fn tag_refs_t() -> Traced<RefT> {
    let np = nothing::<RefT>();
    t_cat(
        t_lang(lit(str("<")), np),
        t_cat(
            t_lang(p_name_grammar(), np),
            t_cat(
                t_star(t_cat(t_lang(p_s(), np), attribute_t(np, np, name_leaf(true)))),
                t_cat(t_opt(t_lang(p_s(), np)), t_alt(t_lang(lit(str(">")), np), t_lang(lit(str("/>")), np))),
            ),
        ),
    )
}

/// `tag_refs_t` takes the reference scanner from content back to content.
proof fn lemma_tcons_tag_refs()
    ensures
        tcons(false, tag_refs_t(), Sc::Content, Sc::Content),
{
    let np = nothing::<RefT>();
    assert(np == crate::interp::refscan::np());
    assert(crate::interp::refscan::cleaf(false) == np);
    assert(crate::interp::refscan::eleaf(false, true) == name_leaf(true));
    lemma_lcons_tag_lits(false);
    lemma_lcons_names(false);
    lemma_tcons_attributes(false);
    let atts = t_star(t_cat(t_lang(p_s(), np), attribute_t(np, np, name_leaf(true))));
    let os = t_opt(t_lang(p_s(), np));
    let gt1 = t_lang(lit(str(">")), np);
    let gt2 = t_lang(lit(str("/>")), np);
    lemma_tcons_lang(false, lit(str("<")), Sc::Content, Sc::Lt);
    lemma_tcons_lang(false, p_name_grammar(), Sc::Lt, Sc::Tag);
    lemma_tcons_lang(false, lit(str(">")), Sc::Tag, Sc::Content);
    lemma_tcons_lang(false, lit(str("/>")), Sc::Tag, Sc::Content);
    lemma_tcons_alt(false, gt1, gt2, Sc::Tag, Sc::Content);
    lemma_tcons_cat(false, os, t_alt(gt1, gt2), Sc::Tag, Sc::Tag, Sc::Content);
    lemma_tcons_cat(false, atts, t_cat(os, t_alt(gt1, gt2)), Sc::Tag, Sc::Tag, Sc::Content);
    lemma_tcons_cat(false, t_lang(p_name_grammar(), np), t_cat(atts, t_cat(os, t_alt(gt1, gt2))), Sc::Lt, Sc::Tag, Sc::Content);
    lemma_tcons_cat(false, t_lang(lit(str("<")), np), t_cat(t_lang(p_name_grammar(), np), t_cat(atts, t_cat(os, t_alt(gt1, gt2)))), Sc::Content, Sc::Lt, Sc::Content);
}

/// The parts of a tag whose attribute values all have a normalized value over `x`.
pub open spec fn gv(x: Seq<u32>) -> spec_fn(Seq<Seq<u32>>) -> bool {
    |ps: Seq<Seq<u32>>| forall|i: int| 0 <= i < ps.len() && #[trigger] p_att_value()(ps[i]) ==> exists|u: Seq<u32>| att_value_norm(x, ps[i], u)
}

/// The relation of the tag simulation: the references are read.
pub open spec fn pr(x: Seq<u32>) -> Rel<Seq<u32>, RefT> {
    |s: Seq<u32>, o: Seq<Seq<u32>>, ns: Seq<RefT>| att_good(x, ns)
}

proof fn lemma_pr_ok(x: Seq<u32>)
    ensures
        rel_ok(pr(x), gv(x)),
{
    reveal(rel_ok);
    assert(att_good(x, Seq::<RefT>::empty()));
    assert forall|s1: Seq<u32>, o1: Seq<Seq<u32>>, p1: Seq<RefT>, s2: Seq<u32>, o2: Seq<Seq<u32>>, p2: Seq<RefT>|
        #![trigger pr(x)(s1 + s2, o1 + o2, p1 + p2)]
        pr(x)(s1, o1, p1) && pr(x)(s2, o2, p2) implies pr(x)(s1 + s2, o1 + o2, p1 + p2) by {
        assert forall|k: int| 0 <= k < (p1 + p2).len() implies (#[trigger] (p1 + p2)[k]).0 && good_a(x, (p1 + p2)[k].1) by {
            if k < p1.len() {
                assert((p1 + p2)[k] == p1[k]);
            } else {
                assert((p1 + p2)[k] == p2[k - p1.len()]);
            }
        }
    }
    assert forall|o: Seq<Seq<u32>>, i: int, j: int| gv(x)(o) && 0 <= i <= j <= o.len() implies #[trigger] gv(x)(o.subrange(i, j)) by {
        assert forall|k: int| 0 <= k < o.subrange(i, j).len() && #[trigger] p_att_value()(o.subrange(i, j)[k]) implies exists|u: Seq<u32>|
            att_value_norm(x, o.subrange(i, j)[k], u) by {
            assert(o.subrange(i, j)[k] == o[i + k]);
        }
    }
}

/// **The references of a tag whose attribute values are normalized are read.**
pub proof fn lemma_sim_tag(x: Seq<u32>)
    ensures
        sim(tag_parts_t(), tag_refs_t(), pr(x), gv(x)),
{
    let np = nothing::<RefT>();
    let r = pr(x);
    let g = gv(x);
    lemma_pr_ok(x);
    let one = |s: Seq<u32>| seq![s];
    let nq = nothing::<Seq<u32>>();
    lemma_sim_lang(lit(str("<")), nq, np, r, g);
    lemma_sim_lang(p_name_grammar(), one, np, r, g);
    lemma_sim_lang(p_s(), nq, np, r, g);
    lemma_sim_lang(p_eq(), nq, np, r, g);
    lemma_sim_lang(lit(str(">")), nq, np, r, g);
    lemma_sim_lang(lit(str("/>")), nq, np, r, g);
    let av = t_lang(p_att_value(), one);
    let avr = att_value_t(np, np, name_leaf(true));
    assert(sim(av, avr, r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] av(s, o) && g(o) implies exists|o2: Seq<RefT>| #[trigger] avr(s, o2) && r(s, o, o2) by {
            assert(o[0] == s);
            let u = choose|u: Seq<u32>| att_value_norm(x, s, u);
            crate::interp::refscan::lemma_att_value_refs_scan();
            assert(np == crate::interp::refscan::np());
            let ns = crate::interp::refscan::scan(false, crate::interp::refscan::Sc::Tag, s).1;
            assert(avr(s, ns));
            lemma_att_value_good(x, s, u, ns);
        }
    }
    let eqv = t_cat(t_lang(p_eq(), nq), av);
    let eqr = t_cat(t_lang(p_eq(), np), avr);
    crate::interp::simtrace::lemma_sim_cat(t_lang(p_eq(), nq), av, t_lang(p_eq(), np), avr, r, g);
    let nv = t_cat(t_lang(p_name_grammar(), one), eqv);
    let nr = t_cat(t_lang(p_name_grammar(), np), eqr);
    crate::interp::simtrace::lemma_sim_cat(t_lang(p_name_grammar(), one), eqv, t_lang(p_name_grammar(), np), eqr, r, g);
    assert(attribute_t(np, np, name_leaf(true)) == nr);
    let piece = t_cat(t_lang(p_s(), nq), nv);
    let piecer = t_cat(t_lang(p_s(), np), nr);
    crate::interp::simtrace::lemma_sim_cat(t_lang(p_s(), nq), nv, t_lang(p_s(), np), nr, r, g);
    lemma_sim_star(piece, piecer, r, g);
    let os = t_opt(t_lang(p_s(), nq));
    let osr = t_opt(t_lang(p_s(), np));
    crate::interp::simtrace::lemma_sim_opt(t_lang(p_s(), nq), t_lang(p_s(), np), r, g);
    let gts = t_alt(t_lang(lit(str(">")), nq), t_lang(lit(str("/>")), nq));
    let gtr = t_alt(t_lang(lit(str(">")), np), t_lang(lit(str("/>")), np));
    lemma_sim_alt(t_lang(lit(str(">")), nq), t_lang(lit(str("/>")), nq), t_lang(lit(str(">")), np), t_lang(lit(str("/>")), np), r, g);
    crate::interp::simtrace::lemma_sim_cat(os, gts, osr, gtr, r, g);
    crate::interp::simtrace::lemma_sim_cat(t_star(piece), t_cat(os, gts), t_star(piecer), t_cat(osr, gtr), r, g);
    crate::interp::simtrace::lemma_sim_cat(
        t_lang(p_name_grammar(), one),
        t_cat(t_star(piece), t_cat(os, gts)),
        t_lang(p_name_grammar(), np),
        t_cat(t_star(piecer), t_cat(osr, gtr)),
        r,
        g,
    );
    crate::interp::simtrace::lemma_sim_cat(
        t_lang(lit(str("<")), nq),
        t_cat(t_lang(p_name_grammar(), one), t_cat(t_star(piece), t_cat(os, gts))),
        t_lang(lit(str("<")), np),
        t_cat(t_lang(p_name_grammar(), np), t_cat(t_star(piecer), t_cat(osr, gtr))),
        r,
        g,
    );
}

/// A name is not an attribute value: it starts with a name character, a value with a quote.
proof fn lemma_name_not_value(n: Seq<u32>)
    requires
        p_name_grammar()(n),
    ensures
        !p_att_value()(n),
{
    crate::interp::names::lemma_name_grammar(n);
    if p_att_value()(n) {
        assert(n.subrange(0, n.len() as int) =~= n);
        crate::interp::tags::lemma_av_start(n, 0, n.len() as int);
    }
}

/// The parts of attribute pieces: a name, then a value, in turn.
proof fn lemma_pieces_layout(x: Seq<u32>, i: int, j: int, o: Seq<Seq<u32>>)
    requires
        0 <= i <= j <= x.len(),
        in_t_star(crate::interp::tags::att_piece(), x.subrange(i, j), o),
    ensures
        o.len() % 2 == 0,
        forall|k: int| 0 <= k < o.len() && k % 2 == 0 ==> p_name_grammar()(#[trigger] o[k]),
        forall|k: int| 0 <= k < o.len() && k % 2 == 1 ==> p_att_value()(#[trigger] o[k]),
    decreases j - i,
{
    hide(p_name_grammar);
    hide(p_att_value);
    hide(crate::interp::tags::att_piece);
    if i == j {
        assert(x.subrange(i, j).len() == 0);
    } else {
        let (p, e) = crate::interp::content::lemma_star_piece(crate::interp::tags::att_piece(), x, i, j, o);
        let (sp, nm, m) = crate::interp::tags::lemma_piece_parts(x, i, p, e);
        let rest = o.subrange(e.len() as int, o.len() as int);
        lemma_pieces_layout(x, p, j, rest);
        assert(o =~= e + rest);
        assert forall|k: int| 0 <= k < o.len() && k % 2 == 0 implies p_name_grammar()(#[trigger] o[k]) by {
            if k >= 2 {
                assert(o[k] == rest[k - 2]);
            }
        }
        assert forall|k: int| 0 <= k < o.len() && k % 2 == 1 implies p_att_value()(#[trigger] o[k]) by {
            if k >= 2 {
                assert(o[k] == rest[k - 2]);
            }
        }
    }
}

/// **The parts of a tag**: its name, then each attribute's name and value.
pub proof fn lemma_parts_layout(tag: Seq<u32>, ps: Seq<Seq<u32>>)
    requires
        tag_parts_t()(tag, ps),
    ensures
        ps.len() % 2 == 1,
        forall|k: int| 0 <= k < ps.len() && k % 2 == 1 ==> p_name_grammar()(#[trigger] ps[k]),
        forall|k: int| 0 < k < ps.len() && k % 2 == 0 ==> p_att_value()(#[trigger] ps[k]),
        p_name_grammar()(ps[0]),
{
    hide(p_name_grammar);
    hide(p_att_value);
    hide(crate::interp::tags::att_piece);
    hide(crate::interp::tags::tag_end);
    crate::interp::tags::lemma_shape();
    let np = nothing::<Seq<u32>>();
    let one = crate::interp::tags::one();
    let lt = t_lang(lit(str("<")), np);
    let nm = t_lang(p_name_grammar(), one);
    let rest = t_cat(t_star(crate::interp::tags::att_piece()), crate::interp::tags::tag_end());
    assert(tag.subrange(0, tag.len() as int) =~= tag);
    let (a, qa) = crate::interp::tags::lemma_t_mid(lt, t_cat(nm, rest), tag, 0, tag.len() as int, ps);
    let p1 = ps.subrange(qa, ps.len() as int);
    let (b, qb) = crate::interp::tags::lemma_t_mid(nm, rest, tag, a, tag.len() as int, p1);
    let p2 = p1.subrange(qb, p1.len() as int);
    let (c, qc) = crate::interp::tags::lemma_t_mid(t_star(crate::interp::tags::att_piece()), crate::interp::tags::tag_end(), tag, b, tag.len() as int, p2);
    let pieces = p2.subrange(0, qc);
    lemma_pieces_layout(tag, b, c, pieces);
    crate::interp::tags::lemma_end_parts(tag, c, tag.len() as int, p2.subrange(qc, p2.len() as int));
    assert(ps =~= ps.subrange(0, qa) + p1);
    assert(p1 =~= p1.subrange(0, qb) + p2);
    assert(p2 =~= pieces + p2.subrange(qc, p2.len() as int));
    assert(ps.subrange(0, qa) =~= Seq::<Seq<u32>>::empty());
    assert(p1.subrange(0, qb) =~= seq![tag.subrange(a, b)]);
    assert(p2.subrange(qc, p2.len() as int) =~= Seq::<Seq<u32>>::empty());
    assert(ps =~= seq![tag.subrange(a, b)] + pieces);
    assert forall|k: int| 0 <= k < ps.len() && k % 2 == 1 implies p_name_grammar()(#[trigger] ps[k]) by {
        assert(ps[k] == pieces[k - 1]);
    }
    assert forall|k: int| 0 < k < ps.len() && k % 2 == 0 implies p_att_value()(#[trigger] ps[k]) by {
        assert(ps[k] == pieces[k - 1]);
    }
}

/// The [10] `AttValue` `v` has a normalized value over `x`.
pub open spec fn has_norm(x: Seq<u32>, v: Seq<u32>) -> bool {
    exists|u: Seq<u32>| att_value_norm(x, v, u)
}

/// A tag whose attribute values (`ps[2 + 2 * i]`) all have normalized values over `x` meets `gv`.
pub proof fn lemma_gv(x: Seq<u32>, tag: Seq<u32>, ps: Seq<Seq<u32>>)
    requires
        tag_parts_t()(tag, ps),
        forall|i: int| 0 <= i < (ps.len() - 1) / 2 ==> #[trigger] has_norm(x, ps[2 + 2 * i]),
    ensures
        gv(x)(ps),
{
    lemma_parts_layout(tag, ps);
    assert forall|k: int| 0 <= k < ps.len() && #[trigger] p_att_value()(ps[k]) implies exists|u: Seq<u32>| att_value_norm(x, ps[k], u) by {
        if k == 0 || k % 2 == 1 {
            lemma_name_not_value(ps[k]);
        } else {
            let i = (k - 2) / 2;
            assert(2 + 2 * i == k);
            assert(has_norm(x, ps[2 + 2 * i]));
        }
    }
}

/// **The references of a tag whose attribute values are normalized over `x` are read.**
pub proof fn lemma_tag_good(x: Seq<u32>, tag: Seq<u32>, ps: Seq<Seq<u32>>, ns: Seq<RefT>)
    requires
        tag_parts_t()(tag, ps),
        gv(x)(ps),
        stag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(tag, ns) || empty_elem_tag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(tag, ns),
    ensures
        att_good(x, ns),
{
    lemma_sim_tag(x);
    let ns2 = choose|ns2: Seq<RefT>| #[trigger] tag_refs_t()(tag, ns2) && pr(x)(tag, ps, ns2);
    lemma_tcons_tag_refs();
    crate::interp::refscan::lemma_tcons_tags(false);
    assert(nothing::<RefT>() == crate::interp::refscan::np());
    assert(crate::interp::refscan::cleaf(false) == nothing::<RefT>());
    assert(crate::interp::refscan::eleaf(false, true) == name_leaf(true));
}

// --- Elements and content ----------------------------------------------------------------------------

/// The name `n` reads nodes in content over the tree context `ctx`, at some fuel
/// (`tree::nodes_at`): a reference to it in content is read.
pub open spec fn good_c(ctx: TreeCtx, n: Seq<u32>) -> bool {
    exists|f: nat, ns: Seq<RawNode>| #[trigger] nodes_at(ctx, f)(n, ns)
}

/// A name read in content is not one `tree::unread_ref` holds of.
pub proof fn lemma_good_c_read(ctx: TreeCtx, n: Seq<u32>)
    requires
        good_c(ctx, n),
    ensures
        !unread_ref(ctx.x, n),
{
    let (f, ns) = choose|f: nat, ns: Seq<RawNode>| #[trigger] nodes_at(ctx, f)(n, ns);
    assert(f > 0);
    assert(nodes_at(ctx, f) == nodes_with(ctx, nodes_at(ctx, (f - 1) as nat)));
}

/// Every reference in `ns` is read: in content as `good_c`, in an attribute value as `good_a`
/// over `ctx.x`.
pub open spec fn ref_good(ctx: TreeCtx, ns: Seq<RefT>) -> bool {
    forall|k: int|
        0 <= k < ns.len() ==> ((#[trigger] ns[k]).0 ==> good_a(ctx.x, ns[k].1)) && (!ns[k].0 ==> good_c(ctx, ns[k].1))
}

/// The relation of the tree simulation: the references are read.
pub open spec fn rr(ctx: TreeCtx) -> Rel<RawNode, RefT> {
    |s: Seq<u32>, o: Seq<RawNode>, ns: Seq<RefT>| ref_good(ctx, ns)
}

/// Any trace of nodes.
pub open spec fn gn() -> spec_fn(Seq<RawNode>) -> bool {
    |o: Seq<RawNode>| true
}

proof fn lemma_rr_ok(ctx: TreeCtx)
    ensures
        rel_ok(rr(ctx), gn()),
{
    reveal(rel_ok);
    assert(ref_good(ctx, Seq::<RefT>::empty()));
    assert forall|s1: Seq<u32>, o1: Seq<RawNode>, p1: Seq<RefT>, s2: Seq<u32>, o2: Seq<RawNode>, p2: Seq<RefT>|
        #![trigger rr(ctx)(s1 + s2, o1 + o2, p1 + p2)]
        rr(ctx)(s1, o1, p1) && rr(ctx)(s2, o2, p2) implies rr(ctx)(s1 + s2, o1 + o2, p1 + p2) by {
        assert forall|k: int| 0 <= k < (p1 + p2).len() implies ((#[trigger] (p1 + p2)[k]).0 ==> good_a(ctx.x, (p1 + p2)[k].1)) && (!(p1
            + p2)[k].0 ==> good_c(ctx, (p1 + p2)[k].1)) by {
            if k < p1.len() {
                assert((p1 + p2)[k] == p1[k]);
            } else {
                assert((p1 + p2)[k] == p2[k - p1.len()]);
            }
        }
    }
}

/// An attribute-value trace whose references are read is one whose references are read in the
/// tree's sense.
proof fn lemma_att_ref_good(ctx: TreeCtx, ns: Seq<RefT>)
    requires
        att_good(ctx.x, ns),
    ensures
        ref_good(ctx, ns),
{
}

/// A leaf that makes no references.
proof fn lemma_sim_quiet_n(ctx: TreeCtx, a: Traced<RawNode>, l: Lang)
    requires
        forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] a(s, o) ==> l(s),
    ensures
        sim(a, t_lang(l, nothing::<RefT>()), rr(ctx), gn()),
{
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] a(s, o) && gn()(o) implies exists|o2: Seq<RefT>|
        #[trigger] t_lang(l, nothing::<RefT>())(s, o2) && rr(ctx)(s, o, o2) by {
        assert(t_lang(l, nothing::<RefT>())(s, Seq::<RefT>::empty()));
        assert(ref_good(ctx, Seq::<RefT>::empty()));
    }
}

/// A [68] `EntityRef` in content read through references nested at most `f` deep.
proof fn lemma_sim_ref_n(ctx: TreeCtx, f: nat)
    ensures
        sim(ref_nodes(nodes_at(ctx, f)), name_leaf(false), rr(ctx), gn()),
{
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] ref_nodes(nodes_at(ctx, f))(s, o) && gn()(o) implies exists|o2: Seq<RefT>|
        #[trigger] name_leaf(false)(s, o2) && rr(ctx)(s, o, o2) by {
        let o2 = seq![(false, ref_name(s))];
        assert(nodes_at(ctx, f)(ref_name(s), o));
        assert(good_c(ctx, ref_name(s)));
        assert(name_leaf(false)(s, o2));
        assert(ref_good(ctx, o2));
    }
}

/// [43] `content`.
proof fn lemma_sim_content_n(ctx: TreeCtx, ec1: Traced<RawNode>, el1: Traced<RawNode>, el2: Traced<RefT>)
    requires
        sim(ec1, name_leaf(false), rr(ctx), gn()),
        sim(el1, el2, rr(ctx), gn()),
    ensures
        sim(tree_content_with(ec1, el1), content_t_with(nothing(), nothing(), name_leaf(false), el2), rr(ctx), gn()),
{
    let (r, g) = (rr(ctx), gn());
    let np = nothing::<RefT>();
    let ec2 = name_leaf(false);
    let crt = t_lang(legal_char_ref(), crate::tree::char_leaf());
    let cdt = t_lang(p_cd_sect(), cdata_leaf());
    let cmt = t_lang(p_comment(), comment_leaf());
    let crt2 = t_lang(p_char_ref(), np);
    let cdt2 = t_lang(p_cd_sect(), np);
    let pit2 = t_lang(p_pi(), np);
    let cmt2 = t_lang(p_comment(), np);
    let cd = t_lang(p_char_data(), text_leaf());
    let cd2 = t_lang(p_char_data(), np);
    lemma_rr_ok(ctx);
    lemma_sim_quiet_n(ctx, crt, p_char_ref());
    lemma_sim_quiet_n(ctx, cdt, p_cd_sect());
    lemma_sim_quiet_n(ctx, pi_leaf(), p_pi());
    lemma_sim_quiet_n(ctx, cmt, p_comment());
    lemma_sim_quiet_n(ctx, cd, p_char_data());
    lemma_sim_opt(cd, cd2, r, g);
    lemma_sim_alt(ec1, crt, ec2, crt2, r, g);
    lemma_sim_alt(pi_leaf(), cmt, pit2, cmt2, r, g);
    lemma_sim_alt(cdt, t_alt(pi_leaf(), cmt), cdt2, t_alt(pit2, cmt2), r, g);
    lemma_sim_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pi_leaf(), cmt)), t_alt(ec2, crt2), t_alt(cdt2, t_alt(pit2, cmt2)), r, g);
    let it1 = t_alt(el1, t_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pi_leaf(), cmt))));
    let it2 = t_alt(el2, t_alt(t_alt(ec2, crt2), t_alt(cdt2, t_alt(pit2, cmt2))));
    lemma_sim_alt(el1, t_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pi_leaf(), cmt))), el2, t_alt(t_alt(ec2, crt2), t_alt(cdt2, t_alt(pit2, cmt2))), r, g);
    lemma_sim_cat(it1, t_opt(cd), it2, t_opt(cd2), r, g);
    lemma_sim_star(t_cat(it1, t_opt(cd)), t_cat(it2, t_opt(cd2)), r, g);
    lemma_sim_cat(t_opt(cd), t_star(t_cat(it1, t_opt(cd))), t_opt(cd2), t_star(t_cat(it2, t_opt(cd2))), r, g);
    assert(reference_t(np, ec2) == t_alt(ec2, crt2));
    assert(content_t_with(np, np, ec2, el2) == t_cat(t_opt(cd2), t_star(t_cat(it2, t_opt(cd2)))));
}

/// The attribute values of a tag with attributes are normalized: its parts meet `gv`.
proof fn lemma_attrs_gv(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>) -> (ps: Seq<Seq<u32>>)
    requires
        tag_attributes(ctx, tag, n, ats),
    ensures
        tag_parts_t()(tag, ps),
        gv(ctx.x)(ps),
{
    let (ps, _ks, _pos) = crate::interp::attrs::lemma_ta_witness(ctx, tag, n, ats);
    let m = ((ps.len() - 1) / 2) as int;
    assert forall|i: int| 0 <= i < (ps.len() - 1) / 2 implies #[trigger] has_norm(ctx.x, ps[2 + 2 * i]) by {
        assert(specified_att(ctx, n, ps[1 + 2 * i], ps[2 + 2 * i], ats[i]));
        let t = choose|t: Seq<u32>| #[trigger] att_type_of(ctx.sa, ctx.x0, n, ps[1 + 2 * i], t) && att_norm(ctx.x, t, ps[2 + 2 * i], ats[i].value);
        let u = choose|u: Seq<u32>| #[trigger] att_value_norm(ctx.x, ps[2 + 2 * i], u) && ats[i].value == if t == str("CDATA") {
            u
        } else {
            att_collapse(u)
        };
    }
    lemma_gv(ctx.x, tag, ps);
    ps
}

/// The tag of an element node has its references read.
proof fn lemma_node_tag_good(ctx: TreeCtx, tag: Seq<u32>, inner: Seq<RawNode>, x: RawNode, ns: Seq<RefT>)
    requires
        element_node(ctx, tag, inner, x),
        stag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(tag, ns) || empty_elem_tag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(tag, ns),
    ensures
        ref_good(ctx, ns),
{
    let e = choose|e: RawElement| #![trigger tag_attributes(ctx, tag, e.name, e.attributes)] x == RawNode::Element(e) && tag_attributes(ctx, tag, e.name, e.attributes) && e.children == merge_text(inner);
    let ps = lemma_attrs_gv(ctx, tag, e.name, e.attributes);
    lemma_tag_good(ctx.x, tag, ps, ns);
}

/// A tag of the grammar has a trace of references.
proof fn lemma_tag_trace(tag: Seq<u32>, empty: bool) -> (ns: Seq<RefT>)
    requires
        if empty {
            p_empty_elem_tag()(tag)
        } else {
            p_stag()(tag)
        },
    ensures
        if empty {
            empty_elem_tag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(tag, ns)
        } else {
            stag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(tag, ns)
        },
{
    crate::interp::refscan::lemma_tagree_tags(false);
    assert(crate::interp::refscan::np() == nothing::<RefT>());
    assert(crate::interp::refscan::cleaf(false) == nothing::<RefT>());
    assert(crate::interp::refscan::eleaf(false, true) == name_leaf(true));
    if empty {
        choose|ns: Seq<RefT>| #[trigger] empty_elem_tag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(tag, ns)
    } else {
        choose|ns: Seq<RefT>| #[trigger] stag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(tag, ns)
    }
}

/// One instance of `lemma_sim_stag_n`.
#[verifier::spinoff_prover]
proof fn lemma_sim_stag_n_at(ctx: TreeCtx, cn: Traced<RawNode>, cg: Traced<RefT>, s: Seq<u32>, o: Seq<RawNode>)
    requires
        sim(cn, cg, rr(ctx), gn()),
        t_wrap(
            t_cat(t_lang(p_stag(), nothing::<RawNode>()), cn),
            |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
        )(s, o),
    ensures
        exists|o2: Seq<RefT>| #[trigger] t_cat(stag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true)), cg)(s, o2) && rr(ctx)(s, o, o2),
{
    hide(tag_attributes);
    hide(element_node);
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let st2 = stag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true));
    let inner2 = t_cat(st, cn);
    let tg2 = t_cat(st2, cg);
    let len = s.len() as int;
    let (inn, x) = choose|inn: Seq<RawNode>, x: RawNode| #[trigger] inner2(s, inn) && #[trigger] w2(s, inn, x) && o == seq![x];
    assert(s.subrange(0, len) =~= s);
    let (m, q) = crate::interp::tags::lemma_t_mid(st, cn, s, 0, len, inn);
    assert(inn.subrange(0, q) == nothing::<RawNode>()(s.subrange(0, m)));
    assert(inn.subrange(0, q).len() == 0);
    assert(inn =~= inn.subrange(q, inn.len() as int));
    assert(cn(s.subrange(m, len), inn));
    let rest = choose|o2: Seq<RefT>| #[trigger] cg(s.subrange(m, len), o2) && rr(ctx)(s.subrange(m, len), inn, o2);
    let tag = s.subrange(0, m);
    let a = choose|a: int| 0 <= a <= s.len() && #[trigger] p_stag()(s.subrange(0, a)) && element_node(ctx, s.subrange(0, a), inn, x);
    crate::interp::content::lemma_tags_det(crate::interp::unique::anything());
    crate::interp::unique::lemma_starts(crate::interp::unique::anything(), s, a, a);
    crate::interp::unique::lemma_starts(crate::interp::unique::anything(), s, m, m);
    crate::interp::unique::lemma_det2(p_stag(), p_stag(), crate::interp::unique::anything(), s, 0, a, m);
    let tn = lemma_tag_trace(tag, false);
    lemma_node_tag_good(ctx, tag, inn, x, tn);
    lemma_rr_ok(ctx);
    reveal(rel_ok);
    let o2 = tn + rest;
    assert(o2.subrange(0, tn.len() as int) =~= tn);
    assert(o2.subrange(tn.len() as int, o2.len() as int) =~= rest);
    assert(tg2(s, o2));
    assert(rr(ctx)(tag + s.subrange(m, len), Seq::<RawNode>::empty() + inn, tn + rest));
    assert(tag + s.subrange(m, len) =~= s);
    assert(Seq::<RawNode>::empty() + inn =~= inn);
}

/// The start tag, content and end tag of one element node.
proof fn lemma_sim_stag_n(ctx: TreeCtx, cn: Traced<RawNode>, cg: Traced<RefT>)
    requires
        sim(cn, cg, rr(ctx), gn()),
    ensures
        sim(
            t_wrap(
                t_cat(t_lang(p_stag(), nothing::<RawNode>()), cn),
                |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                    exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
            ),
            t_cat(stag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true)), cg),
            rr(ctx),
            gn(),
        ),
{
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let inner2 = t_cat(t_lang(p_stag(), nothing::<RawNode>()), cn);
    let tg2 = t_cat(stag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true)), cg);
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] t_wrap(inner2, w2)(s, o) && gn()(o) implies exists|o2: Seq<RefT>|
        #[trigger] tg2(s, o2) && rr(ctx)(s, o, o2) by {
        lemma_sim_stag_n_at(ctx, cn, cg, s, o);
    }
}

/// [39] at one level.
#[verifier::spinoff_prover]
proof fn lemma_sim_element_with_n(ctx: TreeCtx, ec1: Traced<RawNode>, el1: Traced<RawNode>, el2: Traced<RefT>)
    requires
        sim(ec1, name_leaf(false), rr(ctx), gn()),
        sim(el1, el2, rr(ctx), gn()),
    ensures
        sim(tree_element_with(ctx, ec1, el1), element_t_with(nothing(), nothing(), name_leaf(false), name_leaf(true), el2), rr(ctx), gn()),
{
    let np = nothing::<RefT>();
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    let b1 = empty_elem_tag_t(np, np, name_leaf(true));
    let et = t_lang(p_etag(), nothing::<RawNode>());
    let et2 = t_lang(p_etag(), np);
    let ct = tree_content_with(ec1, el1);
    let ct2 = content_t_with(np, np, name_leaf(false), el2);
    lemma_rr_ok(ctx);
    lemma_sim_content_n(ctx, ec1, el1, el2);
    lemma_sim_quiet_n(ctx, et, p_etag());
    lemma_sim_cat(ct, et, ct2, et2, rr(ctx), gn());
    lemma_sim_stag_n(ctx, t_cat(ct, et), t_cat(ct2, et2));
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] t_wrap(a1, w1)(s, o) && gn()(o) implies exists|o2: Seq<RefT>|
        #[trigger] b1(s, o2) && rr(ctx)(s, o, o2) by {
        let (inn, x) = choose|inn: Seq<RawNode>, x: RawNode| #[trigger] a1(s, inn) && #[trigger] w1(s, inn, x) && o == seq![x];
        let tn = lemma_tag_trace(s, true);
        lemma_node_tag_good(ctx, s, inn, x, tn);
    }
    lemma_sim_alt(
        t_wrap(a1, w1),
        t_wrap(
            t_cat(t_lang(p_stag(), nothing::<RawNode>()), t_cat(ct, et)),
            |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
        ),
        b1,
        t_cat(stag_t(np, np, name_leaf(true)), t_cat(ct2, et2)),
        rr(ctx),
        gn(),
    );
}

/// [39], nested at most `d` deep.
proof fn lemma_sim_element_at_n(ctx: TreeCtx, ec1: Traced<RawNode>, d: nat)
    requires
        sim(ec1, name_leaf(false), rr(ctx), gn()),
    ensures
        sim(tree_element_at(ctx, ec1, d), element_t_at(nothing(), nothing(), name_leaf(false), name_leaf(true), d), rr(ctx), gn()),
    decreases d,
{
    if d > 0 {
        let np = nothing::<RefT>();
        lemma_sim_element_at_n(ctx, ec1, (d - 1) as nat);
        lemma_sim_element_with_n(ctx, ec1, tree_element_at(ctx, ec1, (d - 1) as nat), element_t_at(np, np, name_leaf(false), name_leaf(true), (d - 1) as nat));
        assert(tree_element_at(ctx, ec1, d) == tree_element_with(ctx, ec1, tree_element_at(ctx, ec1, (d - 1) as nat)));
        assert(element_t_at(np, np, name_leaf(false), name_leaf(true), d) == element_t_with(np, np, name_leaf(false), name_leaf(true), element_t_at(np, np, name_leaf(false), name_leaf(true), (d - 1) as nat)));
    }
}

// --- Part (A): what the document element reads ----------------------------------------------------

/// **The references of an element of the tree are read.**
pub proof fn lemma_tree_refs_good(ctx: TreeCtx, f: nat, w: Seq<u32>, o: Seq<RawNode>, ns: Seq<RefT>)
    requires
        tree_element_t(ctx, ref_nodes(nodes_at(ctx, f)))(w, o),
        element_refs()(w, ns),
    ensures
        ref_good(ctx, ns),
{
    let np = nothing::<RefT>();
    let ec = ref_nodes(nodes_at(ctx, f));
    let d = choose|d: nat| #[trigger] tree_element_at(ctx, ec, d)(w, o);
    lemma_sim_ref_n(ctx, f);
    lemma_sim_element_at_n(ctx, ec, d);
    let ns2 = choose|ns2: Seq<RefT>| #[trigger] element_t_at(np, np, name_leaf(false), name_leaf(true), d)(w, ns2) && rr(ctx)(w, o, ns2);
    assert(element_refs()(w, ns2));
    lemma_refs_scan();
}

/// **Read names are closed under replacement texts, in content**: the references in the
/// replacement text of a name read in content are read too.
pub proof fn lemma_good_c_rt(ctx: TreeCtx, n: Seq<u32>, r: Seq<u32>, ns: Seq<RefT>)
    requires
        good_c(ctx, n),
        rt_of(ctx.x, n, r),
        rt_refs(false, r, ns),
    ensures
        ref_good(ctx, ns),
{
    let np = nothing::<RefT>();
    let (f, nodes) = choose|f: nat, nodes: Seq<RawNode>| #[trigger] nodes_at(ctx, f)(n, nodes);
    assert(f > 0);
    let ec = ref_nodes(nodes_at(ctx, (f - 1) as nat));
    assert(nodes_at(ctx, f) == nodes_with(ctx, nodes_at(ctx, (f - 1) as nat)));
    let r2 = choose|r2: Seq<u32>| rt_of(ctx.x, n, r2) && tree_content_t(ctx, ec)(r2, nodes);
    crate::interp::entities::lemma_rt_of_unique(ctx.x, n, r, r2);
    let d = choose|d: nat| #[trigger] tree_content_with(ec, tree_element_at(ctx, ec, d))(r, nodes);
    lemma_sim_ref_n(ctx, (f - 1) as nat);
    lemma_sim_element_at_n(ctx, ec, d);
    lemma_sim_content_n(ctx, ec, tree_element_at(ctx, ec, d), element_t_at(np, np, name_leaf(false), name_leaf(true), d));
    let ns2 = choose|ns2: Seq<RefT>|
        #[trigger] content_t_with(np, np, name_leaf(false), element_t_at(np, np, name_leaf(false), name_leaf(true), d))(r, ns2) && rr(ctx)(r, nodes, ns2);
    assert(rt_refs(false, r, ns2));
    lemma_refs_scan();
}

/// The reference `(a, n)` is read over the tree context `ctx`.
pub open spec fn good(ctx: TreeCtx, a: bool, n: Seq<u32>) -> bool {
    if a {
        good_a(ctx.x, n)
    } else {
        good_c(ctx, n)
    }
}

/// One edge from a read reference leads to a read reference.
proof fn lemma_edge_good(ctx: TreeCtx, a: bool, n: Seq<u32>, b: bool, m: Seq<u32>)
    requires
        good(ctx, a, n),
        crate::expansion::ref_edge(ctx.x, a, n, b, m),
    ensures
        good(ctx, b, m),
{
    hide(rt_refs);
    hide(rt_of);
    hide(good_a);
    hide(good_c);
    let (r, ns, k) = choose|r: Seq<u32>, ns: Seq<(bool, Seq<u32>)>, k: int|
        rt_of(ctx.x, n, r) && #[trigger] rt_refs(a, r, ns) && 0 <= k < ns.len() && #[trigger] ns[k] == (b, m);
    assert(ns[k].0 == b && ns[k].1 == m);
    if a {
        lemma_good_a_rt(ctx.x, n, r, ns);
        assert(ns[k].0 && good_a(ctx.x, ns[k].1));
    } else {
        lemma_good_c_rt(ctx, n, r, ns);
        assert(ns[k].0 ==> good_a(ctx.x, ns[k].1));
        assert(!ns[k].0 ==> good_c(ctx, ns[k].1));
    }
}

/// A path from a read reference leads to a read reference.
proof fn lemma_path_good(ctx: TreeCtx, a: bool, n: Seq<u32>, b: bool, m: Seq<u32>, k: nat)
    requires
        good(ctx, a, n),
        crate::expansion::ref_path(ctx.x, a, n, b, m, k),
    ensures
        good(ctx, b, m),
    decreases k,
{
    if k <= 1 {
        lemma_edge_good(ctx, a, n, b, m);
    } else {
        let (a2, n2) = choose|a2: bool, n2: Seq<u32>|
            crate::expansion::ref_edge(ctx.x, a, n, a2, n2) && crate::expansion::ref_path(ctx.x, a2, n2, b, m, (k - 1) as nat);
        lemma_edge_good(ctx, a, n, a2, n2);
        lemma_path_good(ctx, a2, n2, b, m, (k - 1) as nat);
    }
}

/// **Every reference a read reference reaches is read, so none is unread.**
pub proof fn lemma_reach_good(ctx: TreeCtx, a: bool, n: Seq<u32>, b: bool, m: Seq<u32>)
    requires
        good(ctx, a, n),
        reaches(ctx.x, a, n, b, m),
    ensures
        good(ctx, b, m),
        !unread_ref(ctx.x, m),
{
    if (a, n) != (b, m) {
        let k = choose|k: nat| #[trigger] crate::expansion::ref_path(ctx.x, a, n, b, m, k);
        lemma_path_good(ctx, a, n, b, m, k);
    }
    if b {
        lemma_good_a_read(ctx.x, m);
    } else {
        lemma_good_c_read(ctx, m);
    }
}

/// Part (A) at a tree's split: no reference the element reaches is unread.
#[verifier::spinoff_prover]
proof fn lemma_no_unread_a_at(ctx: TreeCtx, f: nat, t: Seq<u32>, x0: Seq<u32>, i: int, j: int, o: Seq<RawNode>)
    requires
        ctx.x == crate::params::dtd_text(t, x0),
        0 <= i <= j <= t.len(),
        tree_element_t(ctx, ref_nodes(nodes_at(ctx, f)))(t.subrange(i, j), o),
    ensures
        !crate::interp::unread::unread_a(t, x0, i, j),
{
    hide(element_refs);
    hide(unread_ref);
    hide(reaches);
    hide(nodes_at);
    hide(good_a);
    hide(good_c);
    hide(tree_element_t);
    hide(crate::params::dtd_text);
    if crate::interp::unread::unread_a(t, x0, i, j) {
        let x = crate::params::dtd_text(t, x0);
        let (ns, k, a, n) = choose|ns: Seq<(bool, Seq<u32>)>, k: int, a: bool, n: Seq<u32>|
            #![trigger element_refs()(t.subrange(i, j), ns), ns[k], reaches(x, ns[k].0, ns[k].1, a, n)]
            element_refs()(t.subrange(i, j), ns) && 0 <= k < ns.len() && reaches(x, ns[k].0, ns[k].1, a, n) && unread_ref(x, n);
        lemma_tree_refs_good(ctx, f, t.subrange(i, j), o, ns);
        assert(ns[k].0 ==> good_a(ctx.x, ns[k].1));
        assert(!ns[k].0 ==> good_c(ctx, ns[k].1));
        assert(good(ctx, ns[k].0, ns[k].1));
        lemma_reach_good(ctx, ns[k].0, ns[k].1, a, n);
    }
}

/// **Part (A): a document with a tree has no unread reference that its document element reaches.**
#[verifier::spinoff_prover]
pub proof fn lemma_tree_no_unread_a(s: Seq<u32>, e: RawElement, x0: Seq<u32>, i: int, j: int)
    requires
        doc_tree(s, e),
        crate::expansion::doc_split_raw(crate::normalize::le_norm(s), x0, i, j),
        p_element()(crate::normalize::le_norm(s).subrange(i, j)),
    ensures
        !crate::interp::unread::unread_a(crate::normalize::le_norm(s), x0, i, j),
{
    hide(p_element);
    hide(crate::interp::unread::unread_a);
    let t = crate::normalize::le_norm(s);
    let (x1, i1, j1, f) = choose|x1: Seq<u32>, i1: int, j1: int, f: nat|
        #![trigger crate::expansion::doc_split_raw(t, x1, i1, j1), nodes_at(tree_ctx(t, x1), f)]
        crate::expansion::doc_split_raw(t, x1, i1, j1) && tree_element_t(tree_ctx(t, x1), ref_nodes(nodes_at(tree_ctx(t, x1), f)))(
            t.subrange(i1, j1),
            seq![RawNode::Element(e)],
        );
    let ctx = tree_ctx(t, x1);
    let _ = crate::interp::doctree::lemma_tree_is_element(ctx, f, t.subrange(i1, j1), seq![RawNode::Element(e)]);
    crate::interp::split::lemma_doc_split_unique(t, x0, i, j, x1, i1, j1);
    lemma_no_unread_a_at(ctx, f, t, x0, i, j, seq![RawNode::Element(e)]);
}

// --- Part (B): the defaults -------------------------------------------------------------------------

/// The start tag `tag` has the attributes of an element of the tree (`tree::tag_attributes`).
pub open spec fn has_attrs(ctx: TreeCtx, tag: Seq<u32>) -> bool {
    exists|n: Seq<u32>, ats: Seq<RawAttribute>| #[trigger] tag_attributes(ctx, tag, n, ats)
}

/// Every start tag in `ts` has the attributes of an element of the tree.
pub open spec fn tags_attr(ctx: TreeCtx, ts: Seq<Seq<u32>>) -> bool {
    forall|q: int| 0 <= q < ts.len() ==> has_attrs(ctx, #[trigger] ts[q])
}

/// The relation of the start-tags simulation.
pub open spec fn ta(ctx: TreeCtx) -> Rel<RawNode, Seq<u32>> {
    |s: Seq<u32>, o: Seq<RawNode>, ts: Seq<Seq<u32>>| tags_attr(ctx, ts)
}

proof fn lemma_ta_ok(ctx: TreeCtx)
    ensures
        rel_ok(ta(ctx), gn()),
{
    reveal(rel_ok);
    assert(tags_attr(ctx, Seq::<Seq<u32>>::empty()));
    assert forall|s1: Seq<u32>, o1: Seq<RawNode>, p1: Seq<Seq<u32>>, s2: Seq<u32>, o2: Seq<RawNode>, p2: Seq<Seq<u32>>|
        #![trigger ta(ctx)(s1 + s2, o1 + o2, p1 + p2)]
        ta(ctx)(s1, o1, p1) && ta(ctx)(s2, o2, p2) implies ta(ctx)(s1 + s2, o1 + o2, p1 + p2) by {
        assert forall|q: int| 0 <= q < (p1 + p2).len() implies has_attrs(ctx, #[trigger] (p1 + p2)[q]) by {
            if q < p1.len() {
                assert((p1 + p2)[q] == p1[q]);
            } else {
                assert((p1 + p2)[q] == p2[q - p1.len()]);
            }
        }
    }
}

/// A leaf that holds no start tag.
proof fn lemma_sim_quiet_t(ctx: TreeCtx, a: Traced<RawNode>, l: Lang)
    requires
        forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] a(s, o) ==> l(s),
    ensures
        sim(a, t_lang(l, nothing::<Seq<u32>>()), ta(ctx), gn()),
{
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] a(s, o) && gn()(o) implies exists|o2: Seq<Seq<u32>>|
        #[trigger] t_lang(l, nothing::<Seq<u32>>())(s, o2) && ta(ctx)(s, o, o2) by {
        assert(t_lang(l, nothing::<Seq<u32>>())(s, Seq::<Seq<u32>>::empty()));
        assert(tags_attr(ctx, Seq::<Seq<u32>>::empty()));
    }
}

/// Each node list `in1` gives a name, `in2` gives it start tags with the tree's attributes.
pub open spec fn tsim(ctx: TreeCtx, in1: spec_fn(Seq<u32>, Seq<RawNode>) -> bool, in2: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool) -> bool {
    forall|n: Seq<u32>, ns: Seq<RawNode>| #[trigger] in1(n, ns) ==> exists|ts: Seq<Seq<u32>>| #[trigger] in2(n, ts) && tags_attr(ctx, ts)
}

/// A [68] `EntityRef` in content.
proof fn lemma_sim_ref_t(ctx: TreeCtx, in1: spec_fn(Seq<u32>, Seq<RawNode>) -> bool, in2: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool)
    requires
        tsim(ctx, in1, in2),
    ensures
        sim(ref_nodes(in1), ref_tags(in2), ta(ctx), gn()),
{
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] ref_nodes(in1)(s, o) && gn()(o) implies exists|o2: Seq<Seq<u32>>|
        #[trigger] ref_tags(in2)(s, o2) && ta(ctx)(s, o, o2) by {
        let ts = choose|ts: Seq<Seq<u32>>| #[trigger] in2(ref_name(s), ts) && tags_attr(ctx, ts);
        assert(ref_tags(in2)(s, ts));
    }
}

/// [43] `content`, as start tags.
proof fn lemma_sim_content_t(ctx: TreeCtx, ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, el1: Traced<RawNode>, el2: Traced<Seq<u32>>)
    requires
        sim(ec1, ec2, ta(ctx), gn()),
        sim(el1, el2, ta(ctx), gn()),
    ensures
        sim(tree_content_with(ec1, el1), content_t_with(nothing(), nothing(), ec2, el2), ta(ctx), gn()),
{
    let (r, g) = (ta(ctx), gn());
    let nq = nothing::<Seq<u32>>();
    let crt = t_lang(legal_char_ref(), crate::tree::char_leaf());
    let cdt = t_lang(p_cd_sect(), cdata_leaf());
    let cmt = t_lang(p_comment(), comment_leaf());
    let crt2 = t_lang(p_char_ref(), nq);
    let cdt2 = t_lang(p_cd_sect(), nq);
    let pit2 = t_lang(p_pi(), nq);
    let cmt2 = t_lang(p_comment(), nq);
    let cd = t_lang(p_char_data(), text_leaf());
    let cd2 = t_lang(p_char_data(), nq);
    lemma_ta_ok(ctx);
    lemma_sim_quiet_t(ctx, crt, p_char_ref());
    lemma_sim_quiet_t(ctx, cdt, p_cd_sect());
    lemma_sim_quiet_t(ctx, pi_leaf(), p_pi());
    lemma_sim_quiet_t(ctx, cmt, p_comment());
    lemma_sim_quiet_t(ctx, cd, p_char_data());
    lemma_sim_opt(cd, cd2, r, g);
    lemma_sim_alt(ec1, crt, ec2, crt2, r, g);
    lemma_sim_alt(pi_leaf(), cmt, pit2, cmt2, r, g);
    lemma_sim_alt(cdt, t_alt(pi_leaf(), cmt), cdt2, t_alt(pit2, cmt2), r, g);
    lemma_sim_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pi_leaf(), cmt)), t_alt(ec2, crt2), t_alt(cdt2, t_alt(pit2, cmt2)), r, g);
    let it1 = t_alt(el1, t_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pi_leaf(), cmt))));
    let it2 = t_alt(el2, t_alt(t_alt(ec2, crt2), t_alt(cdt2, t_alt(pit2, cmt2))));
    lemma_sim_alt(el1, t_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pi_leaf(), cmt))), el2, t_alt(t_alt(ec2, crt2), t_alt(cdt2, t_alt(pit2, cmt2))), r, g);
    lemma_sim_cat(it1, t_opt(cd), it2, t_opt(cd2), r, g);
    lemma_sim_star(t_cat(it1, t_opt(cd)), t_cat(it2, t_opt(cd2)), r, g);
    lemma_sim_cat(t_opt(cd), t_star(t_cat(it1, t_opt(cd))), t_opt(cd2), t_star(t_cat(it2, t_opt(cd2))), r, g);
    assert(reference_t(nq, ec2) == t_alt(ec2, crt2));
    assert(content_t_with(nq, nq, ec2, el2) == t_cat(t_opt(cd2), t_star(t_cat(it2, t_opt(cd2)))));
}

/// The tag of an element node has the tree's attributes.
proof fn lemma_node_has_attrs(ctx: TreeCtx, tag: Seq<u32>, inner: Seq<RawNode>, x: RawNode)
    requires
        element_node(ctx, tag, inner, x),
    ensures
        has_attrs(ctx, tag),
{
    let e = choose|e: RawElement| #![trigger tag_attributes(ctx, tag, e.name, e.attributes)] x == RawNode::Element(e) && tag_attributes(ctx, tag, e.name, e.attributes) && e.children == merge_text(inner);
    assert(tag_attributes(ctx, tag, e.name, e.attributes));
}

/// One instance of `lemma_sim_stag_t`.
#[verifier::spinoff_prover]
proof fn lemma_sim_stag_t_at(ctx: TreeCtx, cn: Traced<RawNode>, cg: Traced<Seq<u32>>, s: Seq<u32>, o: Seq<RawNode>)
    requires
        sim(cn, cg, ta(ctx), gn()),
        t_wrap(
            t_cat(t_lang(p_stag(), nothing::<RawNode>()), cn),
            |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
        )(s, o),
    ensures
        exists|o2: Seq<Seq<u32>>| #[trigger] t_cat(t_lang(p_stag(), whole()), cg)(s, o2) && ta(ctx)(s, o, o2),
{
    hide(tag_attributes);
    hide(element_node);
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let st2 = t_lang(p_stag(), whole());
    let inner2 = t_cat(st, cn);
    let tg2 = t_cat(st2, cg);
    let len = s.len() as int;
    let (inn, x) = choose|inn: Seq<RawNode>, x: RawNode| #[trigger] inner2(s, inn) && #[trigger] w2(s, inn, x) && o == seq![x];
    assert(s.subrange(0, len) =~= s);
    let (m, q) = crate::interp::tags::lemma_t_mid(st, cn, s, 0, len, inn);
    assert(inn.subrange(0, q) == nothing::<RawNode>()(s.subrange(0, m)));
    assert(inn.subrange(0, q).len() == 0);
    assert(inn =~= inn.subrange(q, inn.len() as int));
    assert(cn(s.subrange(m, len), inn));
    let rest = choose|o2: Seq<Seq<u32>>| #[trigger] cg(s.subrange(m, len), o2) && ta(ctx)(s.subrange(m, len), inn, o2);
    let tag = s.subrange(0, m);
    let a = choose|a: int| 0 <= a <= s.len() && #[trigger] p_stag()(s.subrange(0, a)) && element_node(ctx, s.subrange(0, a), inn, x);
    crate::interp::content::lemma_tags_det(crate::interp::unique::anything());
    crate::interp::unique::lemma_starts(crate::interp::unique::anything(), s, a, a);
    crate::interp::unique::lemma_starts(crate::interp::unique::anything(), s, m, m);
    crate::interp::unique::lemma_det2(p_stag(), p_stag(), crate::interp::unique::anything(), s, 0, a, m);
    lemma_node_has_attrs(ctx, tag, inn, x);
    let o2 = seq![tag] + rest;
    assert(o2.subrange(0, 1) =~= whole()(tag));
    assert(o2.subrange(1, o2.len() as int) =~= rest);
    assert(st2(s.subrange(0, m), o2.subrange(0, 1)));
    assert(tg2(s, o2));
    assert forall|q2: int| 0 <= q2 < o2.len() implies has_attrs(ctx, #[trigger] o2[q2]) by {
        if q2 > 0 {
            assert(o2[q2] == rest[q2 - 1]);
        }
    }
}

/// The start tag, content and end tag of one element node, as start tags.
proof fn lemma_sim_stag_t(ctx: TreeCtx, cn: Traced<RawNode>, cg: Traced<Seq<u32>>)
    requires
        sim(cn, cg, ta(ctx), gn()),
    ensures
        sim(
            t_wrap(
                t_cat(t_lang(p_stag(), nothing::<RawNode>()), cn),
                |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                    exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
            ),
            t_cat(t_lang(p_stag(), whole()), cg),
            ta(ctx),
            gn(),
        ),
{
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let inner2 = t_cat(t_lang(p_stag(), nothing::<RawNode>()), cn);
    let tg2 = t_cat(t_lang(p_stag(), whole()), cg);
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] t_wrap(inner2, w2)(s, o) && gn()(o) implies exists|o2: Seq<Seq<u32>>|
        #[trigger] tg2(s, o2) && ta(ctx)(s, o, o2) by {
        lemma_sim_stag_t_at(ctx, cn, cg, s, o);
    }
}

/// [39] at one level, as start tags.
#[verifier::spinoff_prover]
proof fn lemma_sim_element_with_t(ctx: TreeCtx, ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, el1: Traced<RawNode>, el2: Traced<Seq<u32>>)
    requires
        sim(ec1, ec2, ta(ctx), gn()),
        sim(el1, el2, ta(ctx), gn()),
    ensures
        sim(tree_element_with(ctx, ec1, el1), tag_element_t_with(ec2, el2), ta(ctx), gn()),
{
    let nq = nothing::<Seq<u32>>();
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    let b1 = t_lang(p_empty_elem_tag(), whole());
    let et = t_lang(p_etag(), nothing::<RawNode>());
    let et2 = t_lang(p_etag(), nq);
    let ct = tree_content_with(ec1, el1);
    let ct2 = content_t_with(nothing(), nothing(), ec2, el2);
    lemma_ta_ok(ctx);
    lemma_sim_content_t(ctx, ec1, ec2, el1, el2);
    lemma_sim_quiet_t(ctx, et, p_etag());
    lemma_sim_cat(ct, et, ct2, et2, ta(ctx), gn());
    lemma_sim_stag_t(ctx, t_cat(ct, et), t_cat(ct2, et2));
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] t_wrap(a1, w1)(s, o) && gn()(o) implies exists|o2: Seq<Seq<u32>>|
        #[trigger] b1(s, o2) && ta(ctx)(s, o, o2) by {
        let (inn, x) = choose|inn: Seq<RawNode>, x: RawNode| #[trigger] a1(s, inn) && #[trigger] w1(s, inn, x) && o == seq![x];
        lemma_node_has_attrs(ctx, s, inn, x);
        assert(b1(s, seq![s]));
        assert(tags_attr(ctx, seq![s]));
    }
    lemma_sim_alt(
        t_wrap(a1, w1),
        t_wrap(
            t_cat(t_lang(p_stag(), nothing::<RawNode>()), t_cat(ct, et)),
            |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
        ),
        b1,
        t_cat(t_lang(p_stag(), whole()), t_cat(ct2, et2)),
        ta(ctx),
        gn(),
    );
}

/// [39], nested at most `d` deep, as start tags.
proof fn lemma_sim_element_at_t(ctx: TreeCtx, ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, d: nat)
    requires
        sim(ec1, ec2, ta(ctx), gn()),
    ensures
        sim(tree_element_at(ctx, ec1, d), tag_element_t_at(ec2, d), ta(ctx), gn()),
    decreases d,
{
    if d > 0 {
        lemma_sim_element_at_t(ctx, ec1, ec2, (d - 1) as nat);
        lemma_sim_element_with_t(ctx, ec1, ec2, tree_element_at(ctx, ec1, (d - 1) as nat), tag_element_t_at(ec2, (d - 1) as nat));
        assert(tree_element_at(ctx, ec1, d) == tree_element_with(ctx, ec1, tree_element_at(ctx, ec1, (d - 1) as nat)));
        assert(tag_element_t_at(ec2, d) == tag_element_t_with(ec2, tag_element_t_at(ec2, (d - 1) as nat)));
    }
}

/// The nodes a reference reads give start tags with the tree's attributes, at the same fuel.
proof fn lemma_tsim_refs(ctx: TreeCtx, f: nat)
    ensures
        tsim(ctx, nodes_at(ctx, f), tags_at(ctx.x, f)),
    decreases f,
{
    if f > 0 {
        let in1 = nodes_at(ctx, (f - 1) as nat);
        let in2 = tags_at(ctx.x, (f - 1) as nat);
        let ec1 = ref_nodes(in1);
        let ec2 = ref_tags(in2);
        lemma_tsim_refs(ctx, (f - 1) as nat);
        lemma_sim_ref_t(ctx, in1, in2);
        assert(nodes_at(ctx, f) == nodes_with(ctx, in1));
        assert(tags_at(ctx.x, f) == tags_with(ctx.x, in2));
        assert forall|n: Seq<u32>, ns: Seq<RawNode>| #[trigger] nodes_at(ctx, f)(n, ns) implies exists|ts: Seq<Seq<u32>>|
            #[trigger] tags_at(ctx.x, f)(n, ts) && tags_attr(ctx, ts) by {
            if exists|r: Seq<u32>| rt_of(ctx.x, n, r) {
                let r = choose|r: Seq<u32>| rt_of(ctx.x, n, r) && tree_content_t(ctx, ec1)(r, ns);
                let d = choose|d: nat| #[trigger] tree_content_with(ec1, tree_element_at(ctx, ec1, d))(r, ns);
                lemma_sim_element_at_t(ctx, ec1, ec2, d);
                lemma_sim_content_t(ctx, ec1, ec2, tree_element_at(ctx, ec1, d), tag_element_t_at(ec2, d));
                let ts = choose|ts: Seq<Seq<u32>>|
                    #[trigger] content_t_with(nothing(), nothing(), ec2, tag_element_t_at(ec2, d))(r, ts) && ta(ctx)(r, ns, ts);
                assert(tag_content_t(ec2)(r, ts));
                assert(tags_with(ctx.x, in2)(n, ts));
            } else {
                let e: Seq<Seq<u32>> = Seq::empty();
                assert(tags_with(ctx.x, in2)(n, e));
                assert(tags_attr(ctx, e));
            }
        }
    }
}

/// **The start tags of an element of the tree have the tree's attributes.**
pub proof fn lemma_tree_tags_attr(ctx: TreeCtx, f: nat, w: Seq<u32>, o: Seq<RawNode>) -> (ts: Seq<Seq<u32>>)
    requires
        tree_element_t(ctx, ref_nodes(nodes_at(ctx, f)))(w, o),
    ensures
        tag_element_t(ref_tags(tags_at(ctx.x, f)))(w, ts),
        tags_attr(ctx, ts),
{
    let ec1 = ref_nodes(nodes_at(ctx, f));
    let ec2 = ref_tags(tags_at(ctx.x, f));
    let d = choose|d: nat| #[trigger] tree_element_at(ctx, ec1, d)(w, o);
    lemma_tsim_refs(ctx, f);
    lemma_sim_ref_t(ctx, nodes_at(ctx, f), tags_at(ctx.x, f));
    lemma_sim_element_at_t(ctx, ec1, ec2, d);
    let ts = choose|ts: Seq<Seq<u32>>| #[trigger] tag_element_t_at(ec2, d)(w, ts) && ta(ctx)(w, o, ts);
    assert(tag_element_t(ec2)(w, ts));
    ts
}

/// A default an element of the tree receives, for an attribute its tag does not specify, is
/// normalized over the declarations read before its `AttlistDecl`.
#[verifier::spinoff_prover]
proof fn lemma_default_norm(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, att: Seq<u32>, kd: int, v: Seq<u32>)
    requires
        tag_attributes(ctx, tag, n, ats),
        !tag_nm(tag).subrange(1, tag_nm(tag).len() as int).contains(att),
        att_default_of(ctx.sa, ctx.x0, n, att, kd, v),
    ensures
        has_norm(crate::params::dtd_roots(ctx.sa, ctx.x0)[kd].0, v),
{
    hide(att_default_of);
    hide(crate::params::dtd_roots);
    hide(tag_attributes);
    let (ps, ks, pos) = crate::interp::attrs::lemma_ta_witness(ctx, tag, n, ats);
    let m = ((ps.len() - 1) / 2) as int;
    let specified = Seq::new(m as nat, |i: int| ps[1 + 2 * i]);
    crate::interp::treetags::lemma_tag_nm(tag, ps);
    let nm = tag_nm(tag);
    assert(nm == crate::interp::treemeasure::names_of(ps));
    assert(nm.subrange(1, nm.len() as int) =~= specified);
    assert(has_default(ctx.sa, ctx.x0, n, att)) by {
        reveal(has_default);
    }
    let i = choose|i: int| 0 <= i < ks.len() && #[trigger] ats[m + i].name == att;
    assert(defaulted_att(ctx, n, ats[m + i].name, ks[i], ats[m + i]));
    let (v2, t2) = choose|v2: Seq<u32>, t2: Seq<u32>|
        #![trigger att_default_of(ctx.sa, ctx.x0, n, att, ks[i], v2), att_type_of(ctx.sa, ctx.x0, n, att, t2)]
        att_default_of(ctx.sa, ctx.x0, n, att, ks[i], v2) && att_type_of(ctx.sa, ctx.x0, n, att, t2) && att_norm(
            crate::params::dtd_roots(ctx.sa, ctx.x0)[ks[i]].0,
            t2,
            v2,
            ats[m + i].value,
        );
    crate::interp::attrs::lemma_default_of_unique(ctx.sa, ctx.x0, n, att, kd, v, ks[i], v2);
    let u = choose|u: Seq<u32>| #[trigger] att_value_norm(crate::params::dtd_roots(ctx.sa, ctx.x0)[kd].0, v, u) && ats[m + i].value == if t2
        == str("CDATA") {
        u
    } else {
        att_collapse(u)
    };
}

/// Part (B) at a tree's split: no default an element receives reaches an unread reference.
#[verifier::spinoff_prover]
proof fn lemma_no_unread_b_at(ctx: TreeCtx, f: nat, t: Seq<u32>, x0: Seq<u32>, i: int, j: int, o: Seq<RawNode>)
    requires
        ctx == tree_ctx(t, x0),
        0 <= i <= j <= t.len(),
        tree_element_t(ctx, ref_nodes(nodes_at(ctx, f)))(t.subrange(i, j), o),
    ensures
        !crate::interp::unread::unread_b(t, x0, i, j),
{
    hide(tree_element_t);
    hide(tag_element_t);
    hide(tag_attributes);
    hide(att_default_of);
    hide(crate::params::dtd_roots);
    hide(reaches);
    hide(unread_ref);
    hide(att_value_t);
    hide(tag_names_t);
    hide(good_a);
    let x = crate::params::dtd_text(t, x0);
    let sa = crate::params::doc_standalone(t);
    let w = t.subrange(i, j);
    if crate::interp::unread::unread_b(t, x0, i, j) {
        let (f2, ts2, q, names, att, kd, v, vs, kv, a, n) = choose|
            f2: nat,
            ts2: Seq<Seq<u32>>,
            q: int,
            names: Seq<Seq<u32>>,
            att: Seq<u32>,
            kd: int,
            v: Seq<u32>,
            vs: Seq<(bool, Seq<u32>)>,
            kv: int,
            a: bool,
            n: Seq<u32>,
        |
            #![trigger tag_element_t(ref_tags(tags_at(x, f2)))(w, ts2), tag_names_t()(ts2[q], names), att_default_of(sa, x0, names[0], att, kd, v), att_value_t(nothing(), nothing(), name_leaf(true))(v, vs), vs[kv], reaches(crate::params::dtd_roots(sa, x0)[kd].0, vs[kv].0, vs[kv].1, a, n)]
            tag_element_t(ref_tags(tags_at(x, f2)))(w, ts2) && 0 <= q < ts2.len() && tag_names_t()(ts2[q], names) && names.len() >= 1
                && !names.subrange(1, names.len() as int).contains(att) && att_default_of(sa, x0, names[0], att, kd, v) && att_value_t(
                nothing(),
                nothing(),
                name_leaf(true),
            )(v, vs) && 0 <= kv < vs.len() && reaches(crate::params::dtd_roots(sa, x0)[kd].0, vs[kv].0, vs[kv].1, a, n) && unread_ref(
                crate::params::dtd_roots(sa, x0)[kd].0,
                n,
            );
        let ts = lemma_tree_tags_attr(ctx, f, w, o);
        crate::interp::tagsuniq::lemma_tags_unique(x, f2, f, w, ts2, ts);
        let tag = ts[q];
        assert(has_attrs(ctx, tag));
        let (n0, ats) = choose|n0: Seq<u32>, ats: Seq<RawAttribute>| #[trigger] tag_attributes(ctx, tag, n0, ats);
        crate::interp::treetags::lemma_attrs_names(ctx, tag, n0, ats);
        crate::interp::treetags::lemma_tag_names_unique(tag, names, tag_nm(tag));
        assert(names[0] == n0);
        lemma_default_norm(ctx, tag, n0, ats, att, kd, v);
        let y = crate::params::dtd_roots(sa, x0)[kd].0;
        let u = choose|u: Seq<u32>| att_value_norm(y, v, u);
        lemma_att_value_good(y, v, u, vs);
        assert(vs[kv].0 && good_a(y, vs[kv].1));
        let ctx2 = TreeCtx { sa, x0, x: y };
        assert(good(ctx2, vs[kv].0, vs[kv].1));
        lemma_reach_good(ctx2, vs[kv].0, vs[kv].1, a, n);
    }
}

/// **Part (B): a document with a tree has no default reaching an unread reference.**
#[verifier::spinoff_prover]
pub proof fn lemma_tree_no_unread_b(s: Seq<u32>, e: RawElement, x0: Seq<u32>, i: int, j: int)
    requires
        doc_tree(s, e),
        crate::expansion::doc_split_raw(crate::normalize::le_norm(s), x0, i, j),
        p_element()(crate::normalize::le_norm(s).subrange(i, j)),
    ensures
        !crate::interp::unread::unread_b(crate::normalize::le_norm(s), x0, i, j),
{
    hide(p_element);
    hide(crate::interp::unread::unread_b);
    let t = crate::normalize::le_norm(s);
    let (x1, i1, j1, f) = choose|x1: Seq<u32>, i1: int, j1: int, f: nat|
        #![trigger crate::expansion::doc_split_raw(t, x1, i1, j1), nodes_at(tree_ctx(t, x1), f)]
        crate::expansion::doc_split_raw(t, x1, i1, j1) && tree_element_t(tree_ctx(t, x1), ref_nodes(nodes_at(tree_ctx(t, x1), f)))(
            t.subrange(i1, j1),
            seq![RawNode::Element(e)],
        );
    let ctx = tree_ctx(t, x1);
    let _ = crate::interp::doctree::lemma_tree_is_element(ctx, f, t.subrange(i1, j1), seq![RawNode::Element(e)]);
    crate::interp::split::lemma_doc_split_unique(t, x0, i, j, x1, i1, j1);
    lemma_no_unread_b_at(ctx, f, t, x0, i, j, seq![RawNode::Element(e)]);
}

/// **A document with a tree does not break `OUT-OF-SCOPE-UNREAD-ENTITY`**: so a document that
/// breaks it has no tree (decision 0012, point 5).
pub proof fn lemma_tree_not_out_of_scope(s: Seq<u32>, e: RawElement)
    requires
        doc_tree(s, e),
    ensures
        !out_of_scope_unread(s),
{
    hide(crate::interp::unread::unread_a);
    hide(crate::interp::unread::unread_b);
    hide(out_of_scope_unread);
    hide(p_element);
    hide(doc_tree);
    let t = crate::normalize::le_norm(s);
    crate::interp::unread::lemma_oosu_def(s);
    if out_of_scope_unread(s) {
        let (x1, i1, j1) = choose|x1: Seq<u32>, i1: int, j1: int|
            #[trigger] crate::expansion::doc_split_raw(t, x1, i1, j1) && (crate::interp::unread::unread_a(t, x1, i1, j1)
                || crate::interp::unread::unread_b(t, x1, i1, j1));
        if crate::interp::unread::unread_a(t, x1, i1, j1) {
            crate::interp::unread::lemma_a_element(t, x1, i1, j1);
        } else {
            crate::interp::unread::lemma_b_element(t, x1, i1, j1);
        }
        lemma_tree_no_unread_a(s, e, x1, i1, j1);
        lemma_tree_no_unread_b(s, e, x1, i1, j1);
    }
}

} // verus!
