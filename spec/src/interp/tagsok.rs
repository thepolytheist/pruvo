//! Every start tag of a document that passes the rules has its attributes (decision 0012, point 8,
//! the existence half, step 3).
//!
//! A tag has its attribute list when its specified values and its unspecified defaults normalize
//! (`interp::attrsexist::lemma_tag_attributes_exist`). The specified values normalize when their
//! references are read and their character references are legal; those references are among the
//! tag's (`lemma_tag_values`), which are among those of the element or replacement text that
//! holds the tag (`interp::ctrace`).

#[cfg(verus_only)]
use crate::common::{p_att_value, p_s};
#[cfg(verus_only)]
use crate::defaults::{att_default_of, ref_tags, tag_element_t, tags_at};
#[cfg(verus_only)]
use crate::element::p_element;
#[cfg(verus_only)]
use crate::expansion::{att_value_t, char_leaf, doc_split_raw, entity_ref_quiet, name_leaf};
#[cfg(verus_only)]
use crate::expansion::{attribute_t, nothing};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::attrsexist::{defaults_ok, spec_ok, tag_specified};
#[cfg(verus_only)]
use crate::interp::ctrace::{tag_out, within};
#[cfg(verus_only)]
use crate::interp::normexists::no_unread_from;
#[cfg(verus_only)]
use crate::interp::notree::{good_a, has_norm};
#[cfg(verus_only)]
use crate::interp::refscan::{
    RefT, Sc, cleaf, eleaf, lemma_lcons_names, lemma_lcons_tag_lits, lemma_tagree_tags,
    lemma_tcons_alt, lemma_tcons_att_value, lemma_tcons_attributes, lemma_tcons_cat,
    lemma_tcons_lang, np, scan, tcons,
};
#[cfg(verus_only)]
use crate::interp::simtrace::{
    Rel, lemma_sim_alt, lemma_sim_cat, lemma_sim_lang, lemma_sim_opt, lemma_sim_star, rel_ok, sim,
};
#[cfg(verus_only)]
use crate::interp::t4a::p_doc_ok;
#[cfg(verus_only)]
use crate::interp::unread::unread_b;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::normalize::att_value_norm;
#[cfg(verus_only)]
use crate::params::{doc_standalone, dtd_roots, dtd_text};
#[cfg(verus_only)]
use crate::prolog::p_eq;
#[cfg(verus_only)]
use crate::references::wfc_legal_character;
#[cfg(verus_only)]
use crate::traced::*;
#[cfg(verus_only)]
use crate::tree::TreeCtx;
#[cfg(verus_only)]
use crate::tree::{reaches, tag_parts_t, tree_ctx, unread_ref};
use vstd::prelude::*;

verus! {

// --- The values of a tag ----------------------------------------------------------------------------

/// The references of a start tag with flag `cr`, traced in the shape of `tree::tag_parts_t`.
pub open spec fn tag_rc_t(cr: bool) -> Traced<RefT> {
    t_cat(
        t_lang(lit(str("<")), np()),
        t_cat(
            t_lang(p_name_grammar(), np()),
            t_cat(
                t_star(t_cat(t_lang(p_s(), np()), attribute_t(np(), cleaf(cr), eleaf(cr, true)))),
                t_cat(t_opt(t_lang(p_s(), np())), t_alt(t_lang(lit(str(">")), np()), t_lang(lit(str("/>")), np()))),
            ),
        ),
    )
}

/// `tag_rc_t` takes the machine from content back to content.
proof fn lemma_tcons_tag_rc(cr: bool)
    ensures
        tcons(cr, tag_rc_t(cr), Sc::Content, Sc::Content),
{
    let np = np();
    lemma_lcons_tag_lits(cr);
    lemma_lcons_names(cr);
    lemma_tcons_attributes(cr);
    let atts = t_star(t_cat(t_lang(p_s(), np), attribute_t(np, cleaf(cr), eleaf(cr, true))));
    let os = t_opt(t_lang(p_s(), np));
    let gt1 = t_lang(lit(str(">")), np);
    let gt2 = t_lang(lit(str("/>")), np);
    lemma_tcons_lang(cr, lit(str("<")), Sc::Content, Sc::Lt);
    lemma_tcons_lang(cr, p_name_grammar(), Sc::Lt, Sc::Tag);
    lemma_tcons_lang(cr, lit(str(">")), Sc::Tag, Sc::Content);
    lemma_tcons_lang(cr, lit(str("/>")), Sc::Tag, Sc::Content);
    lemma_tcons_alt(cr, gt1, gt2, Sc::Tag, Sc::Content);
    lemma_tcons_cat(cr, os, t_alt(gt1, gt2), Sc::Tag, Sc::Tag, Sc::Content);
    lemma_tcons_cat(cr, atts, t_cat(os, t_alt(gt1, gt2)), Sc::Tag, Sc::Tag, Sc::Content);
    lemma_tcons_cat(cr, t_lang(p_name_grammar(), np), t_cat(atts, t_cat(os, t_alt(gt1, gt2))), Sc::Lt, Sc::Tag, Sc::Content);
    lemma_tcons_cat(cr, t_lang(lit(str("<")), np), t_cat(t_lang(p_name_grammar(), np), t_cat(atts, t_cat(os, t_alt(gt1, gt2)))), Sc::Content, Sc::Lt, Sc::Content);
}

/// The references of every value among the parts are within `o2`.
pub open spec fn tv(cr: bool) -> Rel<Seq<u32>, RefT> {
    |s: Seq<u32>, ps: Seq<Seq<u32>>, o2: Seq<RefT>|
        forall|k: int| 0 <= k < ps.len() && #[trigger] p_att_value()(ps[k]) ==> within(scan(cr, Sc::Tag, ps[k]).1, o2)
}

/// Any trace.
pub open spec fn any_p() -> spec_fn(Seq<Seq<u32>>) -> bool {
    |o: Seq<Seq<u32>>| true
}

proof fn lemma_tv_ok(cr: bool)
    ensures
        rel_ok(tv(cr), any_p()),
{
    reveal(rel_ok);
    let r = tv(cr);
    assert forall|s1: Seq<u32>, o1: Seq<Seq<u32>>, p1: Seq<RefT>, s2: Seq<u32>, o2: Seq<Seq<u32>>, p2: Seq<RefT>|
        #![trigger r(s1 + s2, o1 + o2, p1 + p2)]
        r(s1, o1, p1) && r(s2, o2, p2) implies r(s1 + s2, o1 + o2, p1 + p2) by {
        assert forall|k: int| 0 <= k < (o1 + o2).len() && #[trigger] p_att_value()((o1 + o2)[k]) implies within(
            scan(cr, Sc::Tag, (o1 + o2)[k]).1,
            p1 + p2,
        ) by {
            let w = (o1 + o2)[k];
            let sc = scan(cr, Sc::Tag, w).1;
            if k < o1.len() {
                assert(w == o1[k]);
                assert forall|q: int| 0 <= q < sc.len() implies (p1 + p2).contains(#[trigger] sc[q]) by {
                    let i = choose|i: int| 0 <= i < p1.len() && p1[i] == sc[q];
                    assert((p1 + p2)[i] == sc[q]);
                }
            } else {
                assert(w == o2[k - o1.len()]);
                assert forall|q: int| 0 <= q < sc.len() implies (p1 + p2).contains(#[trigger] sc[q]) by {
                    let i = choose|i: int| 0 <= i < p2.len() && p2[i] == sc[q];
                    assert((p1 + p2)[p1.len() + i] == sc[q]);
                }
            }
        }
    }
}

/// The parts of a tag give its references with flag `cr`, each value's within them.
proof fn lemma_sim_tag_rc(cr: bool)
    ensures
        sim(tag_parts_t(), tag_rc_t(cr), tv(cr), any_p()),
{
    let np = np();
    let r = tv(cr);
    let g = any_p();
    lemma_tv_ok(cr);
    let one = |s: Seq<u32>| seq![s];
    let nq = nothing::<Seq<u32>>();
    lemma_sim_lang(lit(str("<")), nq, np, r, g);
    assert forall|s: Seq<u32>| p_name_grammar()(s) implies #[trigger] r(s, one(s), np(s)) by {
        crate::interp::notree::lemma_name_not_value(s);
        assert(one(s)[0] == s);
    }
    lemma_sim_lang(p_name_grammar(), one, np, r, g);
    lemma_sim_lang(p_s(), nq, np, r, g);
    lemma_sim_lang(p_eq(), nq, np, r, g);
    lemma_sim_lang(lit(str(">")), nq, np, r, g);
    lemma_sim_lang(lit(str("/>")), nq, np, r, g);
    let av = t_lang(p_att_value(), one);
    let avr = crate::expansion::att_value_t(np, cleaf(cr), eleaf(cr, true));
    lemma_tagree_tags(cr);
    lemma_tcons_att_value(cr);
    assert(sim(av, avr, r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] av(s, o) && g(o) implies exists|o2: Seq<RefT>| #[trigger] avr(s, o2) && r(s, o, o2) by {
            assert(o[0] == s);
            let o2 = choose|o2: Seq<RefT>| #[trigger] avr(s, o2);
            assert(scan(cr, Sc::Tag, s).1 == o2);
            assert forall|q: int| 0 <= q < o2.len() implies o2.contains(#[trigger] o2[q]) by {}
            assert(r(s, o, o2));
        }
    }
    let eqv = t_cat(t_lang(p_eq(), nq), av);
    let eqr = t_cat(t_lang(p_eq(), np), avr);
    lemma_sim_cat(t_lang(p_eq(), nq), av, t_lang(p_eq(), np), avr, r, g);
    let nv = t_cat(t_lang(p_name_grammar(), one), eqv);
    let nr = t_cat(t_lang(p_name_grammar(), np), eqr);
    lemma_sim_cat(t_lang(p_name_grammar(), one), eqv, t_lang(p_name_grammar(), np), eqr, r, g);
    assert(attribute_t(np, cleaf(cr), eleaf(cr, true)) == nr);
    let piece = t_cat(t_lang(p_s(), nq), nv);
    let piecer = t_cat(t_lang(p_s(), np), nr);
    lemma_sim_cat(t_lang(p_s(), nq), nv, t_lang(p_s(), np), nr, r, g);
    lemma_sim_star(piece, piecer, r, g);
    let os = t_opt(t_lang(p_s(), nq));
    let osr = t_opt(t_lang(p_s(), np));
    lemma_sim_opt(t_lang(p_s(), nq), t_lang(p_s(), np), r, g);
    let gts = t_alt(t_lang(lit(str(">")), nq), t_lang(lit(str("/>")), nq));
    let gtr = t_alt(t_lang(lit(str(">")), np), t_lang(lit(str("/>")), np));
    lemma_sim_alt(t_lang(lit(str(">")), nq), t_lang(lit(str("/>")), nq), t_lang(lit(str(">")), np), t_lang(lit(str("/>")), np), r, g);
    lemma_sim_cat(os, gts, osr, gtr, r, g);
    lemma_sim_cat(t_star(piece), t_cat(os, gts), t_star(piecer), t_cat(osr, gtr), r, g);
    lemma_sim_cat(t_lang(p_name_grammar(), one), t_cat(t_star(piece), t_cat(os, gts)), t_lang(p_name_grammar(), np), t_cat(t_star(piecer), t_cat(osr, gtr)), r, g);
    lemma_sim_cat(
        t_lang(lit(str("<")), nq),
        t_cat(t_lang(p_name_grammar(), one), t_cat(t_star(piece), t_cat(os, gts))),
        t_lang(lit(str("<")), np),
        t_cat(t_lang(p_name_grammar(), np), t_cat(t_star(piecer), t_cat(osr, gtr))),
        r,
        g,
    );
}

/// **A tag's values' references are among the tag's**, with either flag.
pub proof fn lemma_tag_values(cr: bool, w: Seq<u32>, ps: Seq<Seq<u32>>)
    requires
        tag_parts_t()(w, ps),
    ensures
        forall|k: int| 0 <= k < ps.len() && #[trigger] p_att_value()(ps[k]) ==> within(scan(cr, Sc::Tag, ps[k]).1, tag_out(cr, w)),
{
    lemma_sim_tag_rc(cr);
    let o2 = choose|o2: Seq<RefT>| #[trigger] tag_rc_t(cr)(w, o2) && tv(cr)(w, ps, o2);
    lemma_tcons_tag_rc(cr);
    assert(scan(cr, Sc::Content, w).1 == o2);
}

// --- Specified values -------------------------------------------------------------------------------

/// The entity references in `ns` that are in attribute values have normalized texts over `x`.
pub open spec fn att_refs_good(x: Seq<u32>, ns: Seq<RefT>) -> bool {
    forall|k: int| 0 <= k < ns.len() && (#[trigger] ns[k]).0 ==> good_a(x, ns[k].1)
}

/// The character references in `cs` are legal.
pub open spec fn chars_legal(cs: Seq<RefT>) -> bool {
    forall|k: int| 0 <= k < cs.len() ==> wfc_legal_character((#[trigger] cs[k]).1)
}

/// A value whose references are among good ones normalizes.
proof fn lemma_value_has_norm(x: Seq<u32>, v: Seq<u32>, ns: Seq<RefT>, cs: Seq<RefT>)
    requires
        p_att_value()(v),
        within(scan(false, Sc::Tag, v).1, ns),
        within(scan(true, Sc::Tag, v).1, cs),
        att_refs_good(x, ns),
        chars_legal(cs),
    ensures
        has_norm(x, v),
{
    crate::interp::refscan::lemma_att_value_refs_scan();
    assert(np() == nothing::<RefT>());
    let vs = scan(false, Sc::Tag, v).1;
    assert(att_value_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(v, vs));
    crate::interp::dfltnorm::lemma_value_refs_att(v, vs);
    assert forall|kv: int| 0 <= kv < vs.len() implies good_a(x, (#[trigger] vs[kv]).1) by {
        assert(ns.contains(vs[kv]));
        let i = choose|i: int| 0 <= i < ns.len() && ns[i] == vs[kv];
        assert(ns[i].0);
    }
    lemma_tagree_tags(true);
    lemma_tcons_att_value(true);
    crate::interp::refscan::lemma_leaves();
    assert(cleaf(true) == char_leaf());
    assert(eleaf(true, true) == entity_ref_quiet());
    let cv = choose|cv: Seq<RefT>| #[trigger] att_value_t(np(), cleaf(true), eleaf(true, true))(v, cv);
    assert(cv == scan(true, Sc::Tag, v).1);
    assert forall|k: int| 0 <= k < cv.len() implies wfc_legal_character((#[trigger] cv[k]).1) by {
        assert(cs.contains(cv[k]));
        let i = choose|i: int| 0 <= i < cs.len() && cs[i] == cv[k];
        assert(wfc_legal_character(cs[i].1));
    }
    let o = crate::interp::normexists::lemma_value_norm(x, str("CDATA"), v, vs, cv);
    let u = choose|u: Seq<u32>| #[trigger] att_value_norm(x, v, u) && o == if str("CDATA") == str("CDATA") {
        u
    } else {
        crate::normalize::att_collapse(u)
    };
    assert(att_value_norm(x, v, u));
}

/// **A tag's specified values normalize** when its references are among good ones and its
/// character references among legal ones.
pub proof fn lemma_spec_ok(ctx: TreeCtx, w: Seq<u32>, ps: Seq<Seq<u32>>, ns: Seq<RefT>, cs: Seq<RefT>)
    requires
        tag_parts_t()(w, ps),
        within(tag_out(false, w), ns),
        within(tag_out(true, w), cs),
        att_refs_good(ctx.x, ns),
        chars_legal(cs),
    ensures
        spec_ok(ctx, ps),
{
    crate::interp::notree::lemma_parts_layout(w, ps);
    lemma_tag_values(false, w, ps);
    lemma_tag_values(true, w, ps);
    assert forall|i: int| 0 <= i < (ps.len() - 1) / 2 implies has_norm(ctx.x, #[trigger] ps[2 + 2 * i]) by {
        let v = ps[2 + 2 * i];
        assert(p_att_value()(v));
        let a = scan(false, Sc::Tag, v).1;
        let b = scan(true, Sc::Tag, v).1;
        assert forall|q: int| 0 <= q < a.len() implies ns.contains(#[trigger] a[q]) by {
            assert(tag_out(false, w).contains(a[q]));
            let i2 = choose|i2: int| 0 <= i2 < tag_out(false, w).len() && tag_out(false, w)[i2] == a[q];
            assert(ns.contains(tag_out(false, w)[i2]));
        }
        assert forall|q: int| 0 <= q < b.len() implies cs.contains(#[trigger] b[q]) by {
            assert(tag_out(true, w).contains(b[q]));
            let i2 = choose|i2: int| 0 <= i2 < tag_out(true, w).len() && tag_out(true, w)[i2] == b[q];
            assert(cs.contains(tag_out(true, w)[i2]));
        }
        lemma_value_has_norm(ctx.x, v, ns, cs);
    }
}

// --- Defaults ---------------------------------------------------------------------------------------

/// No reference a default of a tag in the reading reaches is unread, when part (B) does not hold.
#[verifier::spinoff_prover]
proof fn lemma_default_read(
    t: Seq<u32>,
    x0: Seq<u32>,
    i: int,
    j: int,
    f: nat,
    ts: Seq<Seq<u32>>,
    q: int,
    names: Seq<Seq<u32>>,
    a: Seq<u32>,
    k: int,
    v: Seq<u32>,
    vs: Seq<RefT>,
    kv: int,
)
    requires
        !unread_b(t, x0, i, j),
        tag_element_t(ref_tags(tags_at(dtd_text(t, x0), f)))(t.subrange(i, j), ts),
        0 <= q < ts.len(),
        crate::defaults::tag_names_t()(ts[q], names),
        names.len() >= 1,
        !names.subrange(1, names.len() as int).contains(a),
        att_default_of(doc_standalone(t), x0, names[0], a, k, v),
        att_value_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(v, vs),
        0 <= kv < vs.len(),
    ensures
        no_unread_from(dtd_roots(doc_standalone(t), x0)[k].0, vs[kv].0, vs[kv].1),
{
    hide(tag_element_t);
    hide(att_default_of);
    hide(dtd_roots);
    hide(att_value_t);
    hide(crate::defaults::tag_names_t);
    let sa = doc_standalone(t);
    let y = dtd_roots(sa, x0)[k].0;
    assert forall|b: bool, m: Seq<u32>| #[trigger] reaches(y, vs[kv].0, vs[kv].1, b, m) implies !unread_ref(y, m) by {
        if unread_ref(y, m) {
            assert(unread_b(t, x0, i, j));
        }
    }
}

/// The names of a tag are its parts' names.
proof fn lemma_names_parts(tag: Seq<u32>, ps: Seq<Seq<u32>>)
    requires
        tag_parts_t()(tag, ps),
    ensures
        crate::defaults::tag_names_t()(tag, crate::interp::treetags::tag_nm(tag)),
        crate::interp::treetags::tag_nm(tag).len() >= 1,
        crate::interp::treetags::tag_nm(tag)[0] == ps[0],
        crate::interp::treetags::tag_nm(tag).subrange(1, crate::interp::treetags::tag_nm(tag).len() as int) == tag_specified(ps),
{
    crate::interp::treetags::lemma_tag_nm(tag, ps);
    let names = crate::interp::treetags::tag_nm(tag);
    assert(names[0] == ps[0]);
    assert(names.subrange(1, names.len() as int) =~= tag_specified(ps));
}

/// One default of a tag in the reading normalizes.
#[verifier::spinoff_prover]
proof fn lemma_default_one(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, f: nat, ts: Seq<Seq<u32>>, q: int, ps: Seq<Seq<u32>>, a: Seq<u32>, k: int, v: Seq<u32>)
    requires
        p_doc_ok(t),
        doc_split_raw(t, x0, i, j),
        p_element()(t.subrange(i, j)),
        !unread_b(t, x0, i, j),
        tag_element_t(ref_tags(tags_at(dtd_text(t, x0), f)))(t.subrange(i, j), ts),
        0 <= q < ts.len(),
        tag_parts_t()(ts[q], ps),
        att_default_of(doc_standalone(t), x0, ps[0], a, k, v),
        !tag_specified(ps).contains(a),
    ensures
        has_norm(dtd_roots(doc_standalone(t), x0)[k].0, v),
{
    hide(p_doc_ok);
    hide(tag_element_t);
    hide(unread_b);
    hide(att_value_t);
    hide(att_default_of);
    hide(dtd_roots);
    hide(tag_parts_t);
    lemma_names_parts(ts[q], ps);
    let names = crate::interp::treetags::tag_nm(ts[q]);
    assert forall|vs: Seq<RefT>, kv: int|
        #![trigger att_value_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(v, vs), vs[kv]]
        att_value_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(v, vs) && 0 <= kv < vs.len() implies no_unread_from(
        dtd_roots(doc_standalone(t), x0)[k].0,
        vs[kv].0,
        vs[kv].1,
    ) by {
        lemma_default_read(t, x0, i, j, f, ts, q, names, a, k, v, vs, kv);
    }
    crate::interp::dfltnorm::lemma_default_has_norm(t, x0, i, j, ps[0], a, k, v);
}

/// **The defaults of every tag the document's start-tag reading holds normalize**, when part
/// (B) of `OUT-OF-SCOPE-UNREAD-ENTITY` does not hold.
pub proof fn lemma_defaults_ok(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, f: nat, ts: Seq<Seq<u32>>, q: int, ps: Seq<Seq<u32>>)
    requires
        p_doc_ok(t),
        doc_split_raw(t, x0, i, j),
        p_element()(t.subrange(i, j)),
        !unread_b(t, x0, i, j),
        tag_element_t(ref_tags(tags_at(dtd_text(t, x0), f)))(t.subrange(i, j), ts),
        0 <= q < ts.len(),
        tag_parts_t()(ts[q], ps),
    ensures
        defaults_ok(tree_ctx(t, x0), ps[0], tag_specified(ps)),
{
    hide(p_doc_ok);
    hide(tag_element_t);
    hide(unread_b);
    hide(att_default_of);
    hide(dtd_roots);
    hide(has_norm);
    hide(tag_parts_t);
    let ctx = tree_ctx(t, x0);
    assert forall|a: Seq<u32>, k: int, v: Seq<u32>|
        #[trigger] att_default_of(ctx.sa, ctx.x0, ps[0], a, k, v) && !tag_specified(ps).contains(a) implies has_norm(
        dtd_roots(ctx.sa, ctx.x0)[k].0,
        v,
    ) by {
        lemma_default_one(t, x0, i, j, f, ts, q, ps, a, k, v);
    }
}

// --- The parts of a tag -------------------------------------------------------------------------------

/// Any pair of traces.
pub open spec fn any_pt() -> Rel<RefT, Seq<u32>> {
    |s: Seq<u32>, o: Seq<RefT>, o2: Seq<Seq<u32>>| true
}

/// Any trace of references.
pub open spec fn any_rg() -> spec_fn(Seq<RefT>) -> bool {
    |o: Seq<RefT>| true
}

/// A simulation into the left branch of an alternative.
proof fn lemma_sim_left(a: Traced<RefT>, b1: Traced<Seq<u32>>, b2: Traced<Seq<u32>>)
    requires
        sim(a, b1, any_pt(), any_rg()),
    ensures
        sim(a, t_alt(b1, b2), any_pt(), any_rg()),
        sim(a, t_alt(b2, b1), any_pt(), any_rg()),
{
    assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] a(s, o) && any_rg()(o) implies exists|o2: Seq<Seq<u32>>| #[trigger] t_alt(b1, b2)(s, o2)
        && any_pt()(s, o, o2) by {
        let o2 = choose|o2: Seq<Seq<u32>>| #[trigger] b1(s, o2) && any_pt()(s, o, o2);
        assert(t_alt(b1, b2)(s, o2));
    }
    assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] a(s, o) && any_rg()(o) implies exists|o2: Seq<Seq<u32>>| #[trigger] t_alt(b2, b1)(s, o2)
        && any_pt()(s, o, o2) by {
        let o2 = choose|o2: Seq<Seq<u32>>| #[trigger] b1(s, o2) && any_pt()(s, o, o2);
        assert(t_alt(b2, b1)(s, o2));
    }
}

/// The traces of a tag's references give its parts, up to its end.
proof fn lemma_sim_parts_body(end1: Traced<RefT>, end2: Traced<Seq<u32>>)
    requires
        sim(end1, end2, any_pt(), any_rg()),
    ensures
        sim(
            t_cat(
                t_lang(lit(str("<")), np()),
                t_cat(
                    t_lang(p_name_grammar(), np()),
                    t_cat(t_star(t_cat(t_lang(p_s(), np()), attribute_t(np(), np(), name_leaf(true)))), t_cat(t_opt(t_lang(p_s(), np())), end1)),
                ),
            ),
            t_cat(
                t_lang(lit(str("<")), nothing::<Seq<u32>>()),
                t_cat(
                    t_lang(p_name_grammar(), |s: Seq<u32>| seq![s]),
                    t_cat(
                        t_star(
                            t_cat(
                                t_lang(p_s(), nothing::<Seq<u32>>()),
                                t_cat(
                                    t_lang(p_name_grammar(), |s: Seq<u32>| seq![s]),
                                    t_cat(t_lang(p_eq(), nothing::<Seq<u32>>()), t_lang(p_att_value(), |s: Seq<u32>| seq![s])),
                                ),
                            ),
                        ),
                        t_cat(t_opt(t_lang(p_s(), nothing::<Seq<u32>>())), end2),
                    ),
                ),
            ),
            any_pt(),
            any_rg(),
        ),
{
    let r = any_pt();
    let g = any_rg();
    let nq = nothing::<Seq<u32>>();
    let one = |s: Seq<u32>| seq![s];
    assert(rel_ok(r, g)) by {
        reveal(rel_ok);
    }
    lemma_sim_lang(lit(str("<")), np(), nq, r, g);
    lemma_sim_lang(p_name_grammar(), np(), one, r, g);
    lemma_sim_lang(p_s(), np(), nq, r, g);
    lemma_sim_lang(p_eq(), np(), nq, r, g);
    let av1 = crate::expansion::att_value_t(np(), np(), name_leaf(true));
    let av2 = t_lang(p_att_value(), one);
    lemma_tagree_tags(false);
    crate::interp::refscan::lemma_leaves();
    assert(cleaf(false) == np());
    assert(eleaf(false, true) == name_leaf(true));
    assert(sim(av1, av2, r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] av1(s, o) && g(o) implies exists|o2: Seq<Seq<u32>>| #[trigger] av2(s, o2) && r(s, o, o2) by {
            assert(p_att_value()(s));
            assert(av2(s, one(s)));
        }
    }
    lemma_sim_cat(t_lang(p_eq(), np()), av1, t_lang(p_eq(), nq), av2, r, g);
    lemma_sim_cat(t_lang(p_name_grammar(), np()), t_cat(t_lang(p_eq(), np()), av1), t_lang(p_name_grammar(), one), t_cat(t_lang(p_eq(), nq), av2), r, g);
    assert(attribute_t(np(), np(), name_leaf(true)) == t_cat(t_lang(p_name_grammar(), np()), t_cat(t_lang(p_eq(), np()), av1)));
    let p1 = t_cat(t_lang(p_s(), np()), attribute_t(np(), np(), name_leaf(true)));
    let p2 = t_cat(t_lang(p_s(), nq), t_cat(t_lang(p_name_grammar(), one), t_cat(t_lang(p_eq(), nq), av2)));
    lemma_sim_cat(t_lang(p_s(), np()), attribute_t(np(), np(), name_leaf(true)), t_lang(p_s(), nq), t_cat(t_lang(p_name_grammar(), one), t_cat(t_lang(p_eq(), nq), av2)), r, g);
    lemma_sim_star(p1, p2, r, g);
    lemma_sim_opt(t_lang(p_s(), np()), t_lang(p_s(), nq), r, g);
    lemma_sim_cat(t_opt(t_lang(p_s(), np())), end1, t_opt(t_lang(p_s(), nq)), end2, r, g);
    lemma_sim_cat(t_star(p1), t_cat(t_opt(t_lang(p_s(), np())), end1), t_star(p2), t_cat(t_opt(t_lang(p_s(), nq)), end2), r, g);
    lemma_sim_cat(
        t_lang(p_name_grammar(), np()),
        t_cat(t_star(p1), t_cat(t_opt(t_lang(p_s(), np())), end1)),
        t_lang(p_name_grammar(), one),
        t_cat(t_star(p2), t_cat(t_opt(t_lang(p_s(), nq)), end2)),
        r,
        g,
    );
    lemma_sim_cat(
        t_lang(lit(str("<")), np()),
        t_cat(t_lang(p_name_grammar(), np()), t_cat(t_star(p1), t_cat(t_opt(t_lang(p_s(), np())), end1))),
        t_lang(lit(str("<")), nq),
        t_cat(t_lang(p_name_grammar(), one), t_cat(t_star(p2), t_cat(t_opt(t_lang(p_s(), nq)), end2))),
        r,
        g,
    );
}

/// **Every start tag has its parts** (`tree::tag_parts_t`).
pub proof fn lemma_parts_exist(w: Seq<u32>) -> (ps: Seq<Seq<u32>>)
    requires
        crate::element::p_stag()(w) || crate::element::p_empty_elem_tag()(w),
    ensures
        tag_parts_t()(w, ps),
{
    let r = any_pt();
    let g = any_rg();
    let nq = nothing::<Seq<u32>>();
    assert(rel_ok(r, g)) by {
        reveal(rel_ok);
    }
    let gt = t_lang(lit(str(">")), nq);
    let eg = t_lang(lit(str("/>")), nq);
    lemma_sim_lang(lit(str(">")), np(), nq, r, g);
    lemma_sim_lang(lit(str("/>")), np(), nq, r, g);
    lemma_sim_left(t_lang(lit(str(">")), np()), gt, eg);
    lemma_sim_left(t_lang(lit(str("/>")), np()), eg, gt);
    lemma_sim_parts_body(t_lang(lit(str(">")), np()), t_alt(gt, eg));
    lemma_sim_parts_body(t_lang(lit(str("/>")), np()), t_alt(gt, eg));
    lemma_tagree_tags(false);
    crate::interp::refscan::lemma_leaves();
    assert(cleaf(false) == np());
    assert(eleaf(false, true) == name_leaf(true));
    if crate::element::p_stag()(w) {
        let o = choose|o: Seq<RefT>| #[trigger] crate::expansion::stag_t(np(), np(), name_leaf(true))(w, o);
        choose|ps: Seq<Seq<u32>>| #[trigger] tag_parts_t()(w, ps) && r(w, o, ps)
    } else {
        let o = choose|o: Seq<RefT>| #[trigger] crate::expansion::empty_elem_tag_t(np(), np(), name_leaf(true))(w, o);
        choose|ps: Seq<Seq<u32>>| #[trigger] tag_parts_t()(w, ps) && r(w, o, ps)
    }
}

} // verus!
