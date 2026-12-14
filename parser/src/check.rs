//! The checks before expansion (decision 0018, section 1, "Check A"), read off the skeleton in
//! the order of `outcome::spec_document_result`. So far: the internal subset's rules ([28b] and WFC
//! PEs in Internal Subset, `dtd::spec_int_subset_result`), WFC Element Type Match on the
//! document element (`typematch`) and WFC Unique Att Spec on it (`uniqueatt`).
//!
//! The rules on the document element are stated on the whole document as `prolog R Misc*`, for a
//! language `R` of elements. `lemma_root` reduces each to `R` on the element the skeleton records.
//!
//! Each check takes the text `t` together with the skeleton `s` that `document::rec_document`
//! built from that same text (`requires skeleton_ok(t@, *s)`): the skeleton's spans index into
//! `t`, and only verified callers, which hold that precondition, may call these functions.

#[cfg(verus_only)]
use crate::entexempt::dt_g;
#[cfg(verus_only)]
use crate::entexempt::lemma_wfc_ed;
use crate::entexempt::prolog_exempt_skel;
use crate::entwalk::declared_walk;
#[cfg(verus_only)]
use crate::entwalk::wrate;
#[cfg(verus_only)]
use crate::seq::{lemma_cat_at, lemma_cat_sub, sub_lang};
use crate::skeleton::Skeleton;
#[cfg(verus_only)]
use crate::skeleton::body_ok;
#[cfg(verus_only)]
use crate::skeleton::{skel_subset, skeleton_ok, sub_x, subset_ok};
#[cfg(verus_only)]
use crate::sortnames::sort_bound;
use crate::typematch::type_match;
#[cfg(verus_only)]
use crate::typematch::{etm, lemma_etm_sub};
use crate::uniqueatt::unique_att;
#[cfg(verus_only)]
use crate::uniqueatt::{lemma_uas_sub, mulc, ua_rate, uas};
#[cfg(verus_only)]
use pruvo_spec::common::p_s;
#[cfg(verus_only)]
use pruvo_spec::dtd::{p_doctypedecl, p_int_subset, spec_int_subset_result};
#[cfg(verus_only)]
use pruvo_spec::element::p_element;
#[cfg(verus_only)]
use pruvo_spec::element::{wfc_element_type_match, wfc_unique_att_spec};
#[cfg(verus_only)]
use pruvo_spec::entities::{declared_names, element_in, wfc_entity_declared, xml_decl_standalone};
#[cfg(verus_only)]
use pruvo_spec::entities::{doctypedecl_with, empty_when_empty, exactly, prolog_with, subset_part};
#[cfg(verus_only)]
use pruvo_spec::entity_decl::p_external_id;
#[cfg(verus_only)]
use pruvo_spec::expansion::doc_split_raw;
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_spec::interp::split::lemma_doc_split_unique;
#[cfg(verus_only)]
use pruvo_spec::names::p_name_grammar;
#[cfg(verus_only)]
use pruvo_spec::outcome::{split_at, subset_of};
#[cfg(verus_only)]
use pruvo_spec::prolog::{p_misc, p_prolog, p_xml_decl};
use pruvo_spec::rules::{Rule, WfResult};
use vstd::prelude::*;

verus! {

/// The internal subset of the document is the one its skeleton records.
pub proof fn lemma_subset_of(t: Seq<u32>, s: Skeleton)
    requires
        skeleton_ok(t, s),
    ensures
        subset_of(t) == sub_x(t, skel_subset(s)),
{
    let x = sub_x(t, skel_subset(s));
    let i = s.body.el_start as int;
    let j = s.body.el_end as int;
    assert(split_at(t, x, i, j));
    let (x2, i2, j2) = choose|x: Seq<u32>, i: int, j: int| #[trigger] split_at(t, x, i, j);
    lemma_doc_split_unique(t, x, i, j, x2, i2, j2);
}

/// The spec's verdict on the internal subset of the document whose skeleton is `s`: [28b], then
/// WFC PEs in Internal Subset. Neither needs reading the text again.
pub fn subset_result(_t: &[u32], s: &Skeleton) -> (r: WfResult)
    requires
        skeleton_ok(_t@, *s),
    ensures
        r == spec_int_subset_result(subset_of(_t@)),
{
    proof {
        lemma_subset_of(_t@, *s);
    }
    match &s.doctype {
        Some(d) => match &d.subset {
            Some(sub) => {
                proof {
                    assert(subset_ok(_t@, d.subset, d.name_end as int, d.end as int));
                }
                if sub.pes_ok {
                    WfResult::WellFormed
                } else {
                    WfResult::NotWellFormed(Rule::WfcPEsInInternalSubset)
                }
            },
            None => {
                proof {
                    assert(sub_x(_t@, None).len() == 0);
                }
                WfResult::WellFormed
            },
        },
        None => WfResult::WellFormed,
    }
}

/// WFC Element Type Match on the document, as `spec_document_result` states it: a prolog, an
/// element that meets the constraint, and `Misc*`. Read off the document element's events, at most
/// nine steps per character of the element plus 22.
pub fn type_match_result(t: &[u32], s: &Skeleton) -> (r: (bool, Ghost<nat>))
    requires
        skeleton_ok(t@, *s),
    ensures
        r.0 == cat(p_prolog(), cat(wfc_element_type_match(), star(p_misc())))(t@),
        r.1@ <= 9 * t@.len() + 22,
{
    proof {
        lemma_etm_sub();
        lemma_root(t@, *s, etm());
    }
    type_match(t, &s.body)
}

/// WFC Unique Att Spec on the document, as `spec_document_result` states it: a prolog, an element
/// that meets the constraint, and `Misc*`. Read off the document element's events and attributes,
/// at most `ua_rate(len)` steps per character (the merge sorts of the tags' attribute names cost a
/// logarithm of the length per character) plus 21.
pub fn unique_att_result(t: &[u32], s: &Skeleton) -> (r: (bool, Ghost<nat>))
    requires
        skeleton_ok(t@, *s),
    ensures
        r.0 == cat(p_prolog(), cat(wfc_unique_att_spec(), star(p_misc())))(t@),
        r.1@ <= ua_rate(t@.len()) * t@.len() + 21,
{
    proof {
        lemma_uas_sub();
        lemma_root(t@, *s, uas());
        assert(body_ok(t@, s.body));
    }
    let r = unique_att(t, &s.body);
    proof {
        let a = ua_rate(t@.len());
        let d = s.body.el_end - s.body.el_start;
        assert(mulc(a, d) <= a * t@.len()) by (nonlinear_arith)
            requires
                mulc(a, d) == a * d,
                0 <= d <= t@.len(),
        ;
    }
    r
}

// --- The document element in `prolog R Misc*` --------------------------------------------------

/// [28] `doctypedecl` with its part `('[' intSubset ']' S?)?` as the parameter `y`.
pub open spec fn dt_y(y: Lang) -> Lang {
    cat(
        lit(str("<!DOCTYPE")),
        cat(p_s(), cat(p_name_grammar(), cat(opt(cat(p_s(), p_external_id())), cat(opt(p_s()), cat(y, lit(str(">"))))))),
    )
}

/// `'[' intSubset ']' S?`.
pub open spec fn sub_l() -> Lang {
    cat(lit(str("[")), cat(p_int_subset(), cat(lit(str("]")), opt(p_s()))))
}

/// The part `y` of a `dt_y(y)` can be replaced by any `y2` that matches the same text.
proof fn lemma_dt_piece(y: Lang, w: Seq<u32>) -> (r: (int, int))
    requires
        dt_y(y)(w),
    ensures
        0 <= r.0 <= r.1 <= w.len(),
        y(w.subrange(r.0, r.1)),
        forall|y2: Lang| #[trigger] y2(w.subrange(r.0, r.1)) ==> dt_y(y2)(w),
{
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    let f1 = lit(str("<!DOCTYPE"));
    let gt = lit(str(">"));
    let oext = opt(cat(p_s(), p_external_id()));
    let os = opt(p_s());
    let r5 = cat(y, gt);
    let r4 = cat(os, r5);
    let r3 = cat(oext, r4);
    let r2 = cat(p_name_grammar(), r3);
    let r1 = cat(p_s(), r2);
    let a = lemma_mid(f1, r1, w, 0, n);
    let b = lemma_mid(p_s(), r2, w, a, n);
    let c = lemma_mid(p_name_grammar(), r3, w, b, n);
    let d = lemma_mid(oext, r4, w, c, n);
    let e = lemma_mid(os, r5, w, d, n);
    let f = lemma_mid(y, gt, w, e, n);
    assert forall|y2: Lang| #[trigger] y2(w.subrange(e, f)) implies dt_y(y2)(w) by {
        lemma_cat_at(y2, gt, w, e, f, n);
        lemma_cat_at(os, cat(y2, gt), w, d, e, n);
        lemma_cat_at(oext, cat(os, cat(y2, gt)), w, c, d, n);
        lemma_cat_at(p_name_grammar(), cat(oext, cat(os, cat(y2, gt))), w, b, c, n);
        lemma_cat_at(p_s(), cat(p_name_grammar(), cat(oext, cat(os, cat(y2, gt)))), w, a, b, n);
        lemma_cat_at(f1, cat(p_s(), cat(p_name_grammar(), cat(oext, cat(os, cat(y2, gt))))), w, 0, a, n);
    }
    (e, f)
}

/// An optional `'[' intSubset ']' S?` is the subset part with some internal subset `x`.
proof fn lemma_sub_piece(v: Seq<u32>) -> (x: Seq<u32>)
    requires
        opt(sub_l())(v),
    ensures
        subset_part(x, p_int_subset())(v),
{
    if v.len() == 0 {
        Seq::empty()
    } else {
        let n = v.len() as int;
        assert(v.subrange(0, n) =~= v);
        let cl = cat(lit(str("]")), opt(p_s()));
        let a = lemma_mid(lit(str("[")), cat(p_int_subset(), cl), v, 0, n);
        let b = lemma_mid(p_int_subset(), cl, v, a, n);
        let x = v.subrange(a, b);
        assert(exactly(x, p_int_subset())(v.subrange(a, b)));
        lemma_cat_at(exactly(x, p_int_subset()), cl, v, a, b, n);
        lemma_cat_at(lit(str("[")), cat(exactly(x, p_int_subset()), cl), v, 0, a, n);
        x
    }
}

/// WFC Entity Declared on the document (`entities::wfc_entity_declared`): exempt as the prolog
/// reads (`entexempt`), or every reference in the document element names an entity the internal
/// subset declares or a predefined one (`entwalk`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn entity_declared_result(t: &[u32], s: &Skeleton) -> (r: (bool, Ghost<nat>))
    requires
        skeleton_ok(t@, *s),
    ensures
        r.0 == wfc_entity_declared()(t@),
        r.1@ <= 46 * t@.len() + sort_bound(3 * t@.len(), t@.len() as nat) + mulc(wrate(t@.len() as nat), s.body.el_end - s.body.el_start) + 156,
{
    hide(wfc_entity_declared);
    hide(element_in);
    hide(declared_names);
    hide(xml_decl_standalone);
    hide(dt_g);
    proof {
        lemma_wfc_ed(t@, *s);
        lemma_subset_of(t@, *s);
    }
    let (ex, Ghost(c0)) = prolog_exempt_skel(t, s);
    if ex {
        return (true, Ghost(c0 + 1));
    }
    let (ok, Ghost(c1)) = declared_walk(t, s);
    (ok, Ghost(c0 + c1 + 1))
}

/// A [28] `doctypedecl` has some internal subset `x` (`entities::doctypedecl_with`).
pub proof fn lemma_dt_x(u: Seq<u32>) -> (x: Seq<u32>)
    requires
        p_doctypedecl()(u),
    ensures
        doctypedecl_with(x)(u),
{
    assert(p_doctypedecl() == dt_y(opt(sub_l())));
    let (e, f) = lemma_dt_piece(opt(sub_l()), u);
    let x = lemma_sub_piece(u.subrange(e, f));
    assert(doctypedecl_with(x) == dt_y(subset_part(x, p_int_subset())));
    x
}

/// A `doctypedecl` with an internal subset is a [28] `doctypedecl`.
pub proof fn lemma_dt_with_doctype(x: Seq<u32>, u: Seq<u32>)
    requires
        doctypedecl_with(x)(u),
    ensures
        p_doctypedecl()(u),
{
    assert(p_doctypedecl() == dt_y(opt(sub_l())));
    assert(doctypedecl_with(x) == dt_y(subset_part(x, p_int_subset())));
    let (e, f) = lemma_dt_piece(subset_part(x, p_int_subset()), u);
    let v = u.subrange(e, f);
    if v.len() > 0 {
        let cl = cat(lit(str("]")), opt(p_s()));
        assert(sub_lang(exactly(x, p_int_subset()), p_int_subset()));
        assert(sub_lang(cl, cl));
        assert(sub_lang(lit(str("[")), lit(str("["))));
        lemma_cat_sub(exactly(x, p_int_subset()), p_int_subset(), cl, cl);
        lemma_cat_sub(lit(str("[")), lit(str("[")), cat(exactly(x, p_int_subset()), cl), cat(p_int_subset(), cl));
    }
    assert(opt(sub_l())(v));
}

/// A [22] `prolog` is a prolog with some internal subset `x` (`entities::prolog_with`), and the
/// other way round.
pub proof fn lemma_prolog_x(w: Seq<u32>) -> (x: Seq<u32>)
    requires
        p_prolog()(w),
    ensures
        prolog_with(x)(w),
{
    assert(p_doctypedecl() == dt_y(opt(sub_l())));
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    let m = star(p_misc());
    let od = opt(cat(p_doctypedecl(), m));
    let a = lemma_mid(opt(p_xml_decl()), cat(m, od), w, 0, n);
    let b = lemma_mid(m, od, w, a, n);
    if b == n {
        let x = Seq::<u32>::empty();
        let tail = alt(cat(doctypedecl_with(x), m), empty_when_empty(x));
        assert(tail(w.subrange(n, n)));
        lemma_cat_at(m, tail, w, a, n, n);
        lemma_cat_at(opt(p_xml_decl()), cat(m, tail), w, 0, a, n);
        x
    } else {
        let c = lemma_mid(p_doctypedecl(), m, w, b, n);
        let u = w.subrange(b, c);
        let (e, f) = lemma_dt_piece(opt(sub_l()), u);
        let x = lemma_sub_piece(u.subrange(e, f));
        assert(doctypedecl_with(x) == dt_y(subset_part(x, p_int_subset())));
        assert(doctypedecl_with(x)(u));
        let tail = alt(cat(doctypedecl_with(x), m), empty_when_empty(x));
        lemma_cat_at(doctypedecl_with(x), m, w, b, c, n);
        lemma_cat_at(m, tail, w, a, b, n);
        lemma_cat_at(opt(p_xml_decl()), cat(m, tail), w, 0, a, n);
        x
    }
}

/// A prolog with an internal subset is a [22] `prolog`.
pub proof fn lemma_prolog_with_sub(x: Seq<u32>)
    ensures
        sub_lang(prolog_with(x), p_prolog()),
{
    assert(p_doctypedecl() == dt_y(opt(sub_l())));
    assert(doctypedecl_with(x) == dt_y(subset_part(x, p_int_subset())));
    let sp = subset_part(x, p_int_subset());
    assert forall|v: Seq<u32>| #[trigger] sp(v) implies opt(sub_l())(v) by {
        if v.len() > 0 {
            let cl = cat(lit(str("]")), opt(p_s()));
            assert(sub_lang(exactly(x, p_int_subset()), p_int_subset()));
            assert(sub_lang(cl, cl));
            assert(sub_lang(lit(str("[")), lit(str("["))));
            lemma_cat_sub(exactly(x, p_int_subset()), p_int_subset(), cl, cl);
            lemma_cat_sub(lit(str("[")), lit(str("[")), cat(exactly(x, p_int_subset()), cl), cat(p_int_subset(), cl));
        }
    }
    let gt = lit(str(">"));
    let os = opt(p_s());
    let oext = opt(cat(p_s(), p_external_id()));
    assert(sub_lang(gt, gt));
    assert(sub_lang(os, os));
    assert(sub_lang(oext, oext));
    assert(sub_lang(p_s(), p_s()));
    assert(sub_lang(p_name_grammar(), p_name_grammar()));
    assert(sub_lang(lit(str("<!DOCTYPE")), lit(str("<!DOCTYPE"))));
    lemma_cat_sub(sp, opt(sub_l()), gt, gt);
    lemma_cat_sub(os, os, cat(sp, gt), cat(opt(sub_l()), gt));
    lemma_cat_sub(oext, oext, cat(os, cat(sp, gt)), cat(os, cat(opt(sub_l()), gt)));
    lemma_cat_sub(p_name_grammar(), p_name_grammar(), cat(oext, cat(os, cat(sp, gt))), cat(oext, cat(os, cat(opt(sub_l()), gt))));
    lemma_cat_sub(
        p_s(),
        p_s(),
        cat(p_name_grammar(), cat(oext, cat(os, cat(sp, gt)))),
        cat(p_name_grammar(), cat(oext, cat(os, cat(opt(sub_l()), gt)))),
    );
    lemma_cat_sub(
        lit(str("<!DOCTYPE")),
        lit(str("<!DOCTYPE")),
        cat(p_s(), cat(p_name_grammar(), cat(oext, cat(os, cat(sp, gt))))),
        cat(p_s(), cat(p_name_grammar(), cat(oext, cat(os, cat(opt(sub_l()), gt))))),
    );
    assert(sub_lang(doctypedecl_with(x), p_doctypedecl()));
    let m = star(p_misc());
    assert(sub_lang(m, m));
    lemma_cat_sub(doctypedecl_with(x), p_doctypedecl(), m, m);
    let tail = alt(cat(doctypedecl_with(x), m), empty_when_empty(x));
    assert(sub_lang(tail, opt(cat(p_doctypedecl(), m))));
    lemma_cat_sub(m, m, tail, opt(cat(p_doctypedecl(), m)));
    assert(sub_lang(opt(p_xml_decl()), opt(p_xml_decl())));
    lemma_cat_sub(opt(p_xml_decl()), opt(p_xml_decl()), cat(m, tail), cat(m, opt(cat(p_doctypedecl(), m))));
}

/// `prolog R Misc*`, for a language `R` of elements, holds of a document exactly when `R` holds
/// of the document element its skeleton records.
pub proof fn lemma_root(t: Seq<u32>, s: Skeleton, r: Lang)
    requires
        skeleton_ok(t, s),
        sub_lang(r, p_element()),
    ensures
        cat(p_prolog(), cat(r, star(p_misc())))(t) == r(t.subrange(s.body.el_start as int, s.body.el_end as int)),
{
    let n = t.len() as int;
    let i = s.body.el_start as int;
    let j = s.body.el_end as int;
    let x = sub_x(t, skel_subset(s));
    let m = star(p_misc());
    assert(t.subrange(0, n) =~= t);
    assert(split_at(t, x, i, j));
    assert(body_ok(t, s.body));
    if cat(p_prolog(), cat(r, m))(t) {
        let i2 = lemma_mid(p_prolog(), cat(r, m), t, 0, n);
        let j2 = lemma_mid(r, m, t, i2, n);
        let x2 = lemma_prolog_x(t.subrange(0, i2));
        assert(doc_split_raw(t, x2, i2, j2));
        lemma_doc_split_unique(t, x, i, j, x2, i2, j2);
    }
    if r(t.subrange(i, j)) {
        lemma_prolog_with_sub(x);
        assert(p_prolog()(t.subrange(0, i)));
        lemma_cat_at(r, m, t, i, j, n);
        lemma_cat_at(p_prolog(), cat(r, m), t, 0, i, n);
    }
}

} // verus!
