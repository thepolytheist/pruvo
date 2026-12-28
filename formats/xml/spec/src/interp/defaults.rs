//! Checkers for attribute defaults (`formats/xml/spec/src/defaults.rs`, decision 0012, point 3).
//!
//! `attlist_default_of` finds the default value the binding definition of an attribute gives in
//! one [52] `AttlistDecl`, and `att_default_in` the one it has in the DTD as read. Each states
//! equality with its relation: the binding definition is at one place
//! (`normalize::lemma_pos_unique`), and its value is unique (`lemma_valued_unique`).

#[cfg(verus_only)]
use crate::attlist::{p_att_type, p_default_decl};
#[cfg(verus_only)]
use crate::common::{p_att_value, p_s};
#[cfg(verus_only)]
use crate::defaults::*;
#[cfg(verus_only)]
use crate::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::expansion::{content_t_with, nothing};
#[cfg(verus_only)]
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::attlist::w_att_type;
use crate::interp::common::{w_att_value, w_s};
#[cfg(verus_only)]
use crate::interp::ends::is_ends;
#[cfg(verus_only)]
use crate::interp::entities::{lemma_cat_in, lemma_mid};
use crate::interp::normalize::{attlist_binds_of, binding_def_of, find_cat_split};
#[cfg(verus_only)]
use crate::interp::normalize::{
    lemma_binds_split, lemma_name_not_space, lemma_pos_unique, lemma_s_max, lemma_typed_is_def,
    pre_l, tail_l,
};
#[cfg(verus_only)]
use crate::interp::params::ReadX;
use crate::interp::params::{RootX, dtd_roots_x};
#[cfg(verus_only)]
use crate::interp::simtrace::*;
#[cfg(verus_only)]
use crate::interp::t4a::g_all;
#[cfg(verus_only)]
use crate::interp::unique::{
    att_c, firsts, lemma_att_type_det, lemma_det2, lemma_firsts_basic, lemma_firsts_cat,
    lemma_literals_det, lemma_starts, quote_c,
};
use crate::interp::wends::{Ends, len_below_max, w_cat, w_lit, w_opt};
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::normalize::{att_def_for, att_def_typed, attlist_binds, attlist_declares};
#[cfg(verus_only)]
use crate::params::dtd_roots;
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- One default value per definition -----------------------------------------------------------

/// `#FIXED S`.
pub open spec fn fx_l() -> Lang {
    cat(lit(str("#FIXED")), p_s())
}

/// An `AttDef` named `a` whose `DefaultDecl` is a value, with any type and value.
pub open spec fn valued_any(a: Seq<u32>) -> Lang {
    cat(p_s(), cat(lit(a), cat(p_s(), cat(p_att_type(), cat(p_s(), cat(opt(fx_l()), p_att_value()))))))
}

/// The parts of `att_def_valued(a, t, v)` at `[p, e)` in `x`: `S a S t S (#FIXED S)? v`.
pub proof fn lemma_valued_parts(x: Seq<u32>, a: Seq<u32>, t: Seq<u32>, v: Seq<u32>, p: int, e: int) -> (res: (int, int, int, int))
    requires
        0 <= p <= e <= x.len(),
        att_def_valued(a, t, v)(x.subrange(p, e)),
    ensures
        ({
            let (s1, s3, s5, s6) = res;
            &&& p <= s1
            &&& s1 + a.len() <= s3
            &&& s3 + t.len() <= s5 <= s6 <= e
            &&& p_s()(x.subrange(p, s1))
            &&& x.subrange(s1, s1 + a.len()) == a
            &&& p_s()(x.subrange(s1 + a.len(), s3))
            &&& x.subrange(s3, s3 + t.len()) == t
            &&& p_s()(x.subrange(s3 + t.len(), s5))
            &&& opt(fx_l())(x.subrange(s5, s6))
            &&& x.subrange(s6, e) == v
        }),
{
    let r6 = cat(opt(fx_l()), lit(v));
    let r5 = cat(p_s(), r6);
    let s1 = lemma_mid(p_s(), cat(lit(a), cat(p_s(), cat(lit(t), r5))), x, p, e);
    let s2 = lemma_mid(lit(a), cat(p_s(), cat(lit(t), r5)), x, s1, e);
    let s3 = lemma_mid(p_s(), cat(lit(t), r5), x, s2, e);
    let s4 = lemma_mid(lit(t), r5, x, s3, e);
    let s5 = lemma_mid(p_s(), r6, x, s4, e);
    let s6 = lemma_mid(opt(fx_l()), lit(v), x, s5, e);
    assert(x.subrange(s1, s2).len() == a.len());
    assert(x.subrange(s3, s4).len() == t.len());
    (s1, s3, s5, s6)
}

/// A valued definition named `a` with type `t` is one with that type (`att_def_typed`), and one
/// of `valued_any`.
pub proof fn lemma_valued_typed(x: Seq<u32>, a: Seq<u32>, t: Seq<u32>, v: Seq<u32>, p: int, e: int)
    requires
        0 <= p <= e <= x.len(),
        att_def_valued(a, t, v)(x.subrange(p, e)),
        p_att_type()(t),
        p_att_value()(v),
    ensures
        att_def_typed(a, t)(x.subrange(p, e)),
        valued_any(a)(x.subrange(p, e)),
{
    let (s1, s3, s5, s6) = lemma_valued_parts(x, a, t, v, p, e);
    let s2 = s1 + a.len();
    let s4 = s3 + t.len();
    let dv = cat(opt(fx_l()), p_att_value());
    lemma_cat_in(opt(fx_l()), p_att_value(), x, s5, s6, e);
    assert(p_default_decl()(x.subrange(s5, e)));
    lemma_cat_in(p_s(), p_default_decl(), x, s4, s5, e);
    lemma_cat_in(lit(t), cat(p_s(), p_default_decl()), x, s3, s4, e);
    lemma_cat_in(p_s(), cat(lit(t), cat(p_s(), p_default_decl())), x, s2, s3, e);
    lemma_cat_in(lit(a), cat(p_s(), cat(lit(t), cat(p_s(), p_default_decl()))), x, s1, s2, e);
    lemma_cat_in(p_s(), cat(lit(a), cat(p_s(), cat(lit(t), cat(p_s(), p_default_decl())))), x, p, s1, e);
    lemma_cat_in(p_s(), dv, x, s4, s5, e);
    lemma_cat_in(p_att_type(), cat(p_s(), dv), x, s3, s4, e);
    lemma_cat_in(p_s(), cat(p_att_type(), cat(p_s(), dv)), x, s2, s3, e);
    lemma_cat_in(lit(a), cat(p_s(), cat(p_att_type(), cat(p_s(), dv))), x, s1, s2, e);
    lemma_cat_in(p_s(), cat(lit(a), cat(p_s(), cat(p_att_type(), cat(p_s(), dv)))), x, p, s1, e);
}

/// What starts the `DefaultDecl` part `(#FIXED S)? v` at `s5`: `#`, or the quote of `v`.
proof fn lemma_dv_start(x: Seq<u32>, v: Seq<u32>, s5: int, s6: int, e: int)
    requires
        0 <= s5 <= s6 <= e <= x.len(),
        opt(fx_l())(x.subrange(s5, s6)),
        x.subrange(s6, e) == v,
        p_att_value()(v),
    ensures
        s5 < x.len(),
        s6 > s5 ==> x[s5] == 0x23 && s5 + 6 <= s6 && p_s()(x.subrange(s5 + 6, s6)),
        s6 == s5 ==> quote_c()(x[s5]),
        s6 < x.len() && quote_c()(x[s6]),
{
    reveal_strlit("#FIXED");
    lemma_literals_det(crate::interp::unique::anything());
    assert(v.len() > 0 && quote_c()(v[0]));
    assert(x.subrange(s6, e)[0] == x[s6]);
    if s6 > s5 {
        let m = lemma_mid(lit(str("#FIXED")), p_s(), x, s5, s6);
        assert(x.subrange(s5, m).len() == 6);
        assert(x.subrange(s5, m)[0] == x[s5]);
        assert(str("#FIXED")[0] == 0x23);
    }
}

/// A valued definition at `[p, e)` gives one value.
#[verifier::spinoff_prover]
pub proof fn lemma_valued_unique(x: Seq<u32>, a: Seq<u32>, p: int, e: int, t1: Seq<u32>, v1: Seq<u32>, t2: Seq<u32>, v2: Seq<u32>)
    requires
        0 <= p <= e <= x.len(),
        att_def_valued(a, t1, v1)(x.subrange(p, e)),
        att_def_valued(a, t2, v2)(x.subrange(p, e)),
        p_name_grammar()(a),
        p_att_type()(t1),
        p_att_type()(t2),
        p_att_value()(v1),
        p_att_value()(v2),
    ensures
        v1 == v2,
{
    let (s1, s3, s5, s6) = lemma_valued_parts(x, a, t1, v1, p, e);
    let (u1, u3, u5, u6) = lemma_valued_parts(x, a, t2, v2, p, e);
    lemma_name_not_space(x, s1, a);
    lemma_name_not_space(x, u1, a);
    lemma_s_max(x, p, s1, u1);
    let g = cat(p_s(), cat(opt(fx_l()), p_att_value()));
    lemma_firsts_basic();
    lemma_firsts_cat(p_s(), cat(opt(fx_l()), p_att_value()), crate::common::space());
    lemma_att_type_det(g);
    assert(firsts(p_att_type(), att_c()));
    assert(t1.len() > 0 && att_c()(t1[0]));
    assert(t2.len() > 0 && att_c()(t2[0]));
    assert(x.subrange(s3, s3 + t1.len())[0] == x[s3]);
    assert(x.subrange(u3, u3 + t2.len())[0] == x[u3]);
    lemma_s_max(x, s1 + a.len(), s3, u3);
    lemma_dv_start(x, v1, s5, s6, e);
    lemma_dv_start(x, v2, u5, u6, e);
    lemma_cat_in(opt(fx_l()), p_att_value(), x, s5, s6, e);
    lemma_cat_in(opt(fx_l()), p_att_value(), x, u5, u6, e);
    lemma_cat_in(p_s(), cat(opt(fx_l()), p_att_value()), x, s3 + t1.len(), s5, e);
    lemma_cat_in(p_s(), cat(opt(fx_l()), p_att_value()), x, u3 + t2.len(), u5, e);
    lemma_starts(g, x, s3 + t1.len(), e);
    lemma_starts(g, x, u3 + t2.len(), e);
    lemma_det2(p_att_type(), p_att_type(), g, x, s3, s3 + t1.len(), u3 + t2.len());
    lemma_s_max(x, s3 + t1.len(), s5, u5);
    if s6 > s5 && u6 > u5 {
        lemma_s_max(x, s5 + 6, s6, u6);
    }
    assert(s6 == u6);
}

// --- Where a definition's value is --------------------------------------------------------------

/// The positions of a parse of `attlist_default(d, n, a, v)`, in the terms of `pre_l` and
/// `tail_l`, with its type `t`.
pub proof fn lemma_default_positions(d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, v: Seq<u32>) -> (res: (int, int, Seq<u32>))
    requires
        attlist_default(d, n, a, v),
    ensures
        0 <= res.0 <= res.1 <= d.len(),
        p_att_type()(res.2),
        pre_l(n, a)(d.subrange(0, res.0)),
        att_def_valued(a, res.2, v)(d.subrange(res.0, res.1)),
        att_def_typed(a, res.2)(d.subrange(res.0, res.1)),
        att_def_for(a)(d.subrange(res.0, res.1)),
        tail_l()(d.subrange(res.1, d.len() as int)),
{
    let t = choose|t: Seq<u32>|
        #![trigger att_def_valued(a, t, v)]
        p_att_type()(t) && cat(
            lit(str("<!ATTLIST")),
            cat(
                p_s(),
                cat(
                    lit(n),
                    cat(
                        star(minus(crate::attlist::p_att_def(), att_def_for(a))),
                        cat(att_def_valued(a, t, v), tail_l()),
                    ),
                ),
            ),
        )(d);
    let len = d.len() as int;
    let m = minus(crate::attlist::p_att_def(), att_def_for(a));
    let r3 = cat(star(m), cat(att_def_valued(a, t, v), tail_l()));
    assert(d.subrange(0, len) =~= d);
    let m1 = lemma_mid(lit(str("<!ATTLIST")), cat(p_s(), cat(lit(n), r3)), d, 0, len);
    let m2 = lemma_mid(p_s(), cat(lit(n), r3), d, m1, len);
    let m3 = lemma_mid(lit(n), r3, d, m2, len);
    let m4 = lemma_mid(star(m), cat(att_def_valued(a, t, v), tail_l()), d, m3, len);
    let m5 = lemma_mid(att_def_valued(a, t, v), tail_l(), d, m4, len);
    lemma_cat_in(lit(n), star(m), d, m2, m3, m4);
    lemma_cat_in(p_s(), cat(lit(n), star(m)), d, m1, m2, m4);
    lemma_cat_in(lit(str("<!ATTLIST")), cat(p_s(), cat(lit(n), star(m))), d, 0, m1, m4);
    lemma_valued_typed(d, a, t, v, m4, m5);
    lemma_typed_is_def(d, a, t, m4, m5);
    (m4, m5, t)
}

/// `attlist_default` by the positions of its binding definition.
pub proof fn lemma_default_split(d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, t: Seq<u32>, v: Seq<u32>, p: int, e: int)
    requires
        p_name_grammar()(n),
        p_name_grammar()(a),
        p_att_type()(t),
        p_att_value()(v),
        0 <= p <= e <= d.len(),
        pre_l(n, a)(d.subrange(0, p)),
        att_def_valued(a, t, v)(d.subrange(p, e)),
        tail_l()(d.subrange(e, d.len() as int)),
    ensures
        attlist_default(d, n, a, v),
{
    let len = d.len() as int;
    let m = minus(crate::attlist::p_att_def(), att_def_for(a));
    let m1 = lemma_mid(lit(str("<!ATTLIST")), cat(p_s(), cat(lit(n), star(m))), d, 0, p);
    let m2 = lemma_mid(p_s(), cat(lit(n), star(m)), d, m1, p);
    let m3 = lemma_mid(lit(n), star(m), d, m2, p);
    lemma_cat_in(att_def_valued(a, t, v), tail_l(), d, p, e, len);
    lemma_cat_in(star(m), cat(att_def_valued(a, t, v), tail_l()), d, m3, p, len);
    lemma_cat_in(lit(n), cat(star(m), cat(att_def_valued(a, t, v), tail_l())), d, m2, m3, len);
    lemma_cat_in(p_s(), cat(lit(n), cat(star(m), cat(att_def_valued(a, t, v), tail_l()))), d, m1, m2, len);
    lemma_cat_in(
        lit(str("<!ATTLIST")),
        cat(p_s(), cat(lit(n), cat(star(m), cat(att_def_valued(a, t, v), tail_l())))),
        d,
        0,
        m1,
        len,
    );
    assert(d.subrange(0, len) =~= d);
}

/// A declaration that gives the attribute a default value declares it.
pub proof fn lemma_default_declares(d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, v: Seq<u32>)
    requires
        attlist_default(d, n, a, v),
    ensures
        attlist_declares(d, n, a),
{
    let (p, e, t) = lemma_default_positions(d, n, a, v);
    lemma_binds_split(d, n, a, t, p, e);
    assert(attlist_binds(d, n, a, t));
}

/// Executable: the default value the binding definition of the attribute `a` gives in the [52]
/// `AttlistDecl` `d` for the element type `n` (`attlist_default`), if it gives one: the only one.
pub fn attlist_default_of(d: &[u32], n: &[u32], a: &[u32]) -> (res: Option<Vec<u32>>)
    ensures
        forall|v: Seq<u32>| #[trigger] attlist_default(d@, n@, a@, v) <==> (res.is_some() && v == res.unwrap()@),
{
    let (p, e) = match binding_def_of(d, n, a) {
        Some(pe) => pe,
        None => {
            proof {
                assert forall|v: Seq<u32>| !#[trigger] attlist_default(d@, n@, a@, v) by {
                    if attlist_default(d@, n@, a@, v) {
                        let (p0, e0, _t) = lemma_default_positions(d@, n@, a@, v);
                        let len = d@.len() as int;
                        lemma_cat_in(att_def_for(a@), tail_l(), d@, p0, e0, len);
                        lemma_cat_in(pre_l(n@, a@), cat(att_def_for(a@), tail_l()), d@, 0, p0, len);
                        assert(d@.subrange(0, len) =~= d@);
                    }
                }
            }
            return None;
        },
    };
    len_below_max(d);
    let f_a = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, lit(a@), r@),
        { w_lit(s, k, a) };
    let fixed: &[u32] = &[0x23, 0x46, 0x49, 0x58, 0x45, 0x44];
    proof {
        reveal_strlit("#FIXED");
        assert(fixed@ =~= str("#FIXED"));
    }
    let f_fx = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, fx_l(), r@),
        {
            let f_kw = |s2: &[u32], k2: usize| -> (r2: Ends)
                requires
                    k2 <= s2@.len() < usize::MAX,
                ensures
                    r2.wf(),
                    is_ends(s2@, k2 as int, lit(str("#FIXED")), r2@),
                { w_lit(s2, k2, fixed) };
            w_cat(s, k, &f_kw, &w_s, Ghost(lit(str("#FIXED"))), Ghost(p_s()))
        };
    let f_ofx = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, opt(fx_l()), r@),
        { w_opt(s, k, &f_fx, Ghost(fx_l())) };
    let ghost l5 = cat(opt(fx_l()), p_att_value());
    let f_r5 = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(opt(fx_l()), p_att_value()), r@),
        { w_cat(s, k, &f_ofx, &w_att_value, Ghost(opt(fx_l())), Ghost(p_att_value())) };
    let f_r4 = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_s(), cat(opt(fx_l()), p_att_value())), r@),
        { w_cat(s, k, &w_s, &f_r5, Ghost(p_s()), Ghost(cat(opt(fx_l()), p_att_value()))) };
    let f_r3 = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_att_type(), cat(p_s(), cat(opt(fx_l()), p_att_value()))), r@),
        { w_cat(s, k, &w_att_type, &f_r4, Ghost(p_att_type()), Ghost(cat(p_s(), cat(opt(fx_l()), p_att_value())))) };
    let f_r2 = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_s(), cat(p_att_type(), cat(p_s(), cat(opt(fx_l()), p_att_value())))), r@),
        {
            w_cat(
                s,
                k,
                &w_s,
                &f_r3,
                Ghost(p_s()),
                Ghost(cat(p_att_type(), cat(p_s(), cat(opt(fx_l()), p_att_value())))),
            )
        };
    let f_r1 = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(lit(a@), cat(p_s(), cat(p_att_type(), cat(p_s(), cat(opt(fx_l()), p_att_value()))))), r@),
        {
            w_cat(
                s,
                k,
                &f_a,
                &f_r2,
                Ghost(lit(a@)),
                Ghost(cat(p_s(), cat(p_att_type(), cat(p_s(), cat(opt(fx_l()), p_att_value()))))),
            )
        };
    let ghost l1 = cat(lit(a@), cat(p_s(), cat(p_att_type(), cat(p_s(), cat(opt(fx_l()), p_att_value())))));
    // Is the binding definition a valued one?
    let q1 = match find_cat_split(d, p, e, &w_s, &f_r1, Ghost(p_s()), Ghost(l1)) {
        Some(q) => q,
        None => {
            proof {
                assert forall|v: Seq<u32>| !#[trigger] attlist_default(d@, n@, a@, v) by {
                    if attlist_default(d@, n@, a@, v) {
                        let (p0, e0, t0) = lemma_default_positions(d@, n@, a@, v);
                        lemma_pos_unique(d@, n@, a@, p0, e0, p as int, e as int);
                        lemma_valued_typed(d@, a@, t0, v, p0, e0);
                        assert(valued_any(a@)(d@.subrange(p as int, e as int)));
                    }
                }
            }
            return None;
        },
    };
    // Its parts: `S a S AttType S (#FIXED S)? AttValue`.
    let q2 = match find_cat_split(
        d,
        q1,
        e,
        &f_a,
        &f_r2,
        Ghost(lit(a@)),
        Ghost(cat(p_s(), cat(p_att_type(), cat(p_s(), cat(opt(fx_l()), p_att_value()))))),
    ) {
        Some(q) => q,
        None => {
            return None;
        },
    };
    let q3 = match find_cat_split(d, q2, e, &w_s, &f_r3, Ghost(p_s()), Ghost(cat(p_att_type(), cat(p_s(), cat(opt(fx_l()), p_att_value()))))) {
        Some(q) => q,
        None => {
            return None;
        },
    };
    let r = match find_cat_split(d, q3, e, &w_att_type, &f_r4, Ghost(p_att_type()), Ghost(cat(p_s(), cat(opt(fx_l()), p_att_value())))) {
        Some(q) => q,
        None => {
            return None;
        },
    };
    let q5 = match find_cat_split(d, r, e, &w_s, &f_r5, Ghost(p_s()), Ghost(cat(opt(fx_l()), p_att_value()))) {
        Some(q) => q,
        None => {
            return None;
        },
    };
    let q6 = match find_cat_split(d, q5, e, &f_ofx, &w_att_value, Ghost(opt(fx_l())), Ghost(p_att_value())) {
        Some(q) => q,
        None => {
            return None;
        },
    };
    let v = crate::interp::entities::copy_slice(slice_subrange(d, q6, e));
    let ghost t = d@.subrange(q3 as int, r as int);
    proof {
        let ee = e as int;
        let r6 = cat(opt(fx_l()), lit(v@));
        lemma_cat_in(opt(fx_l()), lit(v@), d@, q5 as int, q6 as int, ee);
        lemma_cat_in(p_s(), r6, d@, r as int, q5 as int, ee);
        lemma_cat_in(lit(t), cat(p_s(), r6), d@, q3 as int, r as int, ee);
        lemma_cat_in(p_s(), cat(lit(t), cat(p_s(), r6)), d@, q2 as int, q3 as int, ee);
        lemma_cat_in(lit(a@), cat(p_s(), cat(lit(t), cat(p_s(), r6))), d@, q1 as int, q2 as int, ee);
        lemma_cat_in(p_s(), cat(lit(a@), cat(p_s(), cat(lit(t), cat(p_s(), r6)))), d@, p as int, q1 as int, ee);
        assert(att_def_valued(a@, t, v@)(d@.subrange(p as int, ee)));
        lemma_default_split(d@, n@, a@, t, v@, p as int, ee);
        assert forall|v2: Seq<u32>| #[trigger] attlist_default(d@, n@, a@, v2) implies v2 == v@ by {
            let (p0, e0, t0) = lemma_default_positions(d@, n@, a@, v2);
            lemma_pos_unique(d@, n@, a@, p0, e0, p as int, ee);
            lemma_valued_unique(d@, a@, p as int, ee, t0, v2, t, v@);
        }
    }
    Some(v)
}

// --- The default value in the DTD as read -------------------------------------------------------

/// `att_default_of` when the `k`th declaration read is the first to declare the attribute, with
/// the default `ov` there, if any.
proof fn lemma_default_first(sa: bool, x: Seq<u32>, n: Seq<u32>, a: Seq<u32>, k: int, ov: Option<Seq<u32>>)
    requires
        0 <= k < dtd_roots(sa, x).len(),
        attlist_declares(dtd_roots(sa, x)[k].3, n, a),
        forall|k2: int| 0 <= k2 < k ==> !#[trigger] attlist_declares(dtd_roots(sa, x)[k2].3, n, a),
        forall|v: Seq<u32>| #[trigger] attlist_default(dtd_roots(sa, x)[k].3, n, a, v) <==> (ov.is_some() && v == ov.unwrap()),
    ensures
        forall|k3: int, v: Seq<u32>| #[trigger] att_default_of(sa, x, n, a, k3, v) <==> (ov.is_some() && k3 == k && v == ov.unwrap()),
{
    hide(dtd_roots);
    hide(attlist_default);
    hide(attlist_declares);
    let rs = dtd_roots(sa, x);
    assert forall|k3: int, v: Seq<u32>| #[trigger] att_default_of(sa, x, n, a, k3, v) <==> (ov.is_some() && k3 == k && v == ov.unwrap()) by {
        if att_default_of(sa, x, n, a, k3, v) {
            lemma_default_declares(rs[k3].3, n, a, v);
            if k3 > k {
                assert(!attlist_declares(rs[k].3, n, a));
            }
        }
    }
}

/// `att_default_of` when no declaration read declares the attribute.
proof fn lemma_default_none(sa: bool, x: Seq<u32>, n: Seq<u32>, a: Seq<u32>)
    requires
        forall|k2: int| 0 <= k2 < dtd_roots(sa, x).len() ==> !#[trigger] attlist_declares(dtd_roots(sa, x)[k2].3, n, a),
    ensures
        forall|k3: int, v: Seq<u32>| !#[trigger] att_default_of(sa, x, n, a, k3, v),
{
    hide(dtd_roots);
    hide(attlist_default);
    hide(attlist_declares);
    assert forall|k3: int, v: Seq<u32>| !#[trigger] att_default_of(sa, x, n, a, k3, v) by {
        if att_default_of(sa, x, n, a, k3, v) {
            lemma_default_declares(dtd_roots(sa, x)[k3].3, n, a, v);
        }
    }
}

/// Executable: the default value of the attribute `a` of the element type `n`, with the index of
/// its `AttlistDecl` in the DTD as read from the internal subset `x` (`att_default_of`), if it
/// has one: the only one. A lookup, not a check: call it only on a document that passes the
/// checks before the tree (decision 0012, point 7).
pub fn att_default_in(sa: bool, x: &[u32], n: &[u32], a: &[u32]) -> (res: Option<(usize, Vec<u32>)>)
    ensures
        forall|k: int, v: Seq<u32>|
            #[trigger] att_default_of(sa, x@, n@, a@, k, v) <==> (res.is_some() && res.unwrap().0 as int == k && v == res.unwrap().1@),
{
    hide(dtd_roots);
    hide(crate::params::dtd_read);
    let (_rx, roots, _o) = dtd_roots_x(sa, x);
    let ghost rs = dtd_roots(sa, x@);
    assert(roots@.len() == rs.len() && forall|i: int| 0 <= i < rs.len() ==> #[trigger] rs[i].3 == roots@[i].3@) by {
        match _rx {
            ReadX::Ok(o, _) => {
                assert forall|i: int| 0 <= i < rs.len() implies #[trigger] rs[i].3 == roots@[i].3@ by {
                    assert(roots@[i].0 <= o@.len());
                }
            },
            _ => {},
        }
    }
    att_default_of_roots(Ghost(sa), Ghost(x@), roots.as_slice(), n, a)
}

/// Executable: `att_default_in` with the roots of the DTD as read, `roots`, read once by the
/// caller for every lookup.
pub fn att_default_of_roots(Ghost(sa): Ghost<bool>, Ghost(x): Ghost<Seq<u32>>, roots: &[RootX], n: &[u32], a: &[u32]) -> (res: Option<(usize, Vec<u32>)>)
    requires
        roots@.len() == dtd_roots(sa, x).len(),
        forall|i: int| 0 <= i < roots@.len() ==> #[trigger] dtd_roots(sa, x)[i].3 == roots@[i].3@,
    ensures
        forall|k: int, v: Seq<u32>|
            #[trigger] att_default_of(sa, x, n@, a@, k, v) <==> (res.is_some() && res.unwrap().0 as int == k && v == res.unwrap().1@),
{
    hide(dtd_roots);
    hide(attlist_binds);
    hide(attlist_default);
    hide(crate::params::dtd_read);
    hide(att_default_of);
    let ghost rs = dtd_roots(sa, x);
    let mut k: usize = 0;
    while k < roots.len()
        invariant
            k <= roots@.len(),
            rs == dtd_roots(sa, x),
            roots@.len() == rs.len(),
            forall|i: int| 0 <= i < rs.len() ==> #[trigger] rs[i].3 == roots@[i].3@,
            forall|k2: int| 0 <= k2 < k ==> !#[trigger] attlist_declares(rs[k2].3, n@, a@),
        decreases roots@.len() - k,
    {
        let b = attlist_binds_of(&roots[k].3, n, a);
        proof {
            assert(rs[k as int].3 == roots@[k as int].3@);
        }
        if b.is_some() {
            let ov = attlist_default_of(&roots[k].3, n, a);
            proof {
                let t = b.unwrap()@;
                assert(attlist_binds(rs[k as int].3, n@, a@, t));
                assert(attlist_declares(rs[k as int].3, n@, a@));
                let gov = if ov.is_some() {
                    Some(ov.unwrap()@)
                } else {
                    None
                };
                lemma_default_first(sa, x, n@, a@, k as int, gov);
            }
            if let Some(v) = ov {
                return Some((k, v));
            }
            return None;
        }
        proof {
            assert(!attlist_declares(rs[k as int].3, n@, a@));
        }
        k += 1;
    }
    proof {
        lemma_default_none(sa, x, n@, a@);
    }
    None
}

// --- [39] with start tags holds as written (decision 0004) -------------------------------------

/// Equal traces.
pub open spec fn eqr() -> Rel<Seq<u32>, Seq<u32>> {
    |s: Seq<u32>, o1: Seq<Seq<u32>>, o2: Seq<Seq<u32>>| o1 == o2
}

/// `a` keeps every trace in `b`.
pub open spec fn sub_t(a: Traced<Seq<u32>>, b: Traced<Seq<u32>>) -> bool {
    forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] a(s, o) ==> b(s, o)
}

pub(crate) proof fn lemma_eqr_ok()
    ensures
        rel_ok(eqr(), g_all()),
        emit_ok(nothing(), nothing(), nothing(), nothing(), eqr()),
{
    reveal(rel_ok);
}

/// `sub_t` as a simulation with equal traces.
pub(crate) proof fn lemma_sub_sim(a: Traced<Seq<u32>>, b: Traced<Seq<u32>>)
    ensures
        sub_t(a, b) ==> sim(a, b, eqr(), g_all()),
        sim(a, b, eqr(), g_all()) ==> sub_t(a, b),
{
    if sub_t(a, b) {
        assert forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] a(s, o) && g_all()(o) implies exists|o2: Seq<Seq<u32>>|
            #[trigger] b(s, o2) && eqr()(s, o, o2) by {
            assert(b(s, o) && eqr()(s, o, o));
        }
    }
    if sim(a, b, eqr(), g_all()) {
        assert forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] a(s, o) implies b(s, o) by {
            assert(g_all()(o));
            let o2 = choose|o2: Seq<Seq<u32>>| #[trigger] b(s, o2) && eqr()(s, o, o2);
        }
    }
}

/// `tag_element_t_with` is monotone in its inner `element`.
pub(crate) proof fn lemma_tag_with_mono(ec: Traced<Seq<u32>>, el1: Traced<Seq<u32>>, el2: Traced<Seq<u32>>)
    requires
        sub_t(el1, el2),
    ensures
        sub_t(tag_element_t_with(ec, el1), tag_element_t_with(ec, el2)),
        sub_t(content_t_with(nothing(), nothing(), ec, el1), content_t_with(nothing(), nothing(), ec, el2)),
{
    let r = eqr();
    let g = g_all::<Seq<u32>>();
    lemma_eqr_ok();
    lemma_sub_sim(el1, el2);
    assert(sub_t(ec, ec));
    lemma_sub_sim(ec, ec);
    lemma_sim_content_with(nothing(), nothing(), ec, el1, nothing(), nothing(), ec, el2, r, g);
    lemma_sim_lang(p_empty_elem_tag(), whole(), whole(), r, g);
    lemma_sim_lang(p_stag(), whole(), whole(), r, g);
    lemma_sim_lang(p_etag(), nothing(), nothing(), r, g);
    let c1 = content_t_with(nothing(), nothing(), ec, el1);
    let c2 = content_t_with(nothing(), nothing(), ec, el2);
    lemma_sim_cat(c1, t_lang(p_etag(), nothing()), c2, t_lang(p_etag(), nothing()), r, g);
    lemma_sim_cat(t_lang(p_stag(), whole()), t_cat(c1, t_lang(p_etag(), nothing())), t_lang(p_stag(), whole()), t_cat(c2, t_lang(p_etag(), nothing())), r, g);
    lemma_sim_alt(
        t_lang(p_empty_elem_tag(), whole()),
        t_cat(t_lang(p_stag(), whole()), t_cat(c1, t_lang(p_etag(), nothing()))),
        t_lang(p_empty_elem_tag(), whole()),
        t_cat(t_lang(p_stag(), whole()), t_cat(c2, t_lang(p_etag(), nothing()))),
        r,
        g,
    );
    lemma_sub_sim(c1, c2);
    lemma_sub_sim(tag_element_t_with(ec, el1), tag_element_t_with(ec, el2));
}

/// Deeper nesting keeps every element.
pub(crate) proof fn lemma_tag_at_mono(ec: Traced<Seq<u32>>, d1: nat, d2: nat)
    requires
        d1 <= d2,
    ensures
        sub_t(tag_element_t_at(ec, d1), tag_element_t_at(ec, d2)),
    decreases d2,
{
    if d1 < d2 {
        let dm = (d2 - 1) as nat;
        lemma_tag_at_mono(ec, d1, dm);
        if dm == 0 {
            assert(sub_t(tag_element_t_at(ec, d1), tag_element_t_at(ec, d2))) by {
                assert forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] tag_element_t_at(ec, d1)(s, o) implies tag_element_t_at(ec, d2)(s, o) by {
                    assert(!tag_element_t_at(ec, 0)(s, o));
                }
            }
        } else {
            lemma_tag_at_mono(ec, (dm - 1) as nat, dm);
            lemma_tag_with_mono(ec, tag_element_t_at(ec, (dm - 1) as nat), tag_element_t_at(ec, dm));
            assert(tag_element_t_at(ec, dm) == tag_element_t_with(ec, tag_element_t_at(ec, (dm - 1) as nat)));
            assert(tag_element_t_at(ec, d2) == tag_element_t_with(ec, tag_element_t_at(ec, dm)));
        }
    }
}

/// The item of [43] `content` with the inner `element` `el`, and `CharData?` after it.
pub open spec fn tag_item(ec: Traced<Seq<u32>>, el: Traced<Seq<u32>>) -> Traced<Seq<u32>> {
    t_cat(
        t_alt(el, t_alt(crate::expansion::reference_t(nothing(), ec), t_alt(t_lang(crate::cdata::p_cd_sect(), nothing()), t_alt(t_lang(crate::pi::p_pi(), nothing()), t_lang(crate::comment::p_comment(), nothing()))))),
        t_opt(t_lang(crate::chardata::p_char_data(), nothing())),
    )
}

/// The items of `content` read with elements of any depth are read with elements of one depth.
proof fn lemma_items_lift(ec: Traced<Seq<u32>>, s: Seq<u32>, o: Seq<Seq<u32>>) -> (d: nat)
    requires
        in_t_star(tag_item(ec, tag_element_t(ec)), s, o),
    ensures
        in_t_star(tag_item(ec, tag_element_t_at(ec, d)), s, o),
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        let u = tag_element_t(ec);
        let (i, j) = choose|i: int, j: int|
            1 <= i <= s.len() && 0 <= j <= o.len() && #[trigger] tag_item(ec, u)(s.subrange(0, i), o.subrange(0, j))
                && in_t_star(tag_item(ec, u), s.subrange(i, s.len() as int), o.subrange(j, o.len() as int));
        let s1 = s.subrange(0, i);
        let o1 = o.subrange(0, j);
        let d2 = lemma_items_lift(ec, s.subrange(i, s.len() as int), o.subrange(j, o.len() as int));
        // The first item's element, if it is one, has some depth.
        let rest = t_alt(crate::expansion::reference_t(nothing(), ec), t_alt(t_lang(crate::cdata::p_cd_sect(), nothing()), t_alt(t_lang(crate::pi::p_pi(), nothing()), t_lang(crate::comment::p_comment(), nothing()))));
        let cd = t_opt(t_lang(crate::chardata::p_char_data(), nothing()));
        let (k, l) = choose|k: int, l: int|
            0 <= k <= s1.len() && 0 <= l <= o1.len() && t_alt(u, rest)(s1.subrange(0, k), o1.subrange(0, l)) && cd(
                s1.subrange(k, s1.len() as int),
                o1.subrange(l, o1.len() as int),
            );
        let d1: nat = if u(s1.subrange(0, k), o1.subrange(0, l)) {
            choose|d: nat| #[trigger] tag_element_t_at(ec, d)(s1.subrange(0, k), o1.subrange(0, l))
        } else {
            0
        };
        let d: nat = if d1 >= d2 { d1 } else { d2 };
        lemma_tag_at_mono(ec, d1, d);
        lemma_tag_at_mono(ec, d2, d);
        assert(tag_item(ec, tag_element_t_at(ec, d))(s1, o1));
        let r = eqr();
        let g = g_all::<Seq<u32>>();
        lemma_eqr_ok();
        lemma_sub_sim(tag_element_t_at(ec, d2), tag_element_t_at(ec, d));
        lemma_sub_sim(rest, rest);
        lemma_sub_sim(cd, cd);
        lemma_sim_alt(tag_element_t_at(ec, d2), rest, tag_element_t_at(ec, d), rest, r, g);
        lemma_sim_cat(t_alt(tag_element_t_at(ec, d2), rest), cd, t_alt(tag_element_t_at(ec, d), rest), cd, r, g);
        lemma_sim_star(tag_item(ec, tag_element_t_at(ec, d2)), tag_item(ec, tag_element_t_at(ec, d)), r, g);
        lemma_sub_sim(t_star(tag_item(ec, tag_element_t_at(ec, d2))), t_star(tag_item(ec, tag_element_t_at(ec, d))));
        assert(t_star(tag_item(ec, tag_element_t_at(ec, d2)))(s.subrange(i, s.len() as int), o.subrange(j, o.len() as int)));
        assert(in_t_star(tag_item(ec, tag_element_t_at(ec, d)), s.subrange(i, s.len() as int), o.subrange(j, o.len() as int)));
        d
    }
}

/// **[39] with start tags holds as written**: the elements of any depth are exactly those of
/// `tag_element_t_with` with elements of any depth inside (decision 0004).
pub proof fn lemma_tag_element_fixpoint(ec: Traced<Seq<u32>>, s: Seq<u32>, o: Seq<Seq<u32>>)
    ensures
        tag_element_t(ec)(s, o) == tag_element_t_with(ec, tag_element_t(ec))(s, o),
{
    let u = tag_element_t(ec);
    if u(s, o) {
        let d = choose|d: nat| #[trigger] tag_element_t_at(ec, d)(s, o);
        assert(d > 0);
        let dm = (d - 1) as nat;
        assert(sub_t(tag_element_t_at(ec, dm), u)) by {
            assert forall|s2: Seq<u32>, o2: Seq<Seq<u32>>| #[trigger] tag_element_t_at(ec, dm)(s2, o2) implies u(s2, o2) by {}
        }
        lemma_tag_with_mono(ec, tag_element_t_at(ec, dm), u);
        assert(tag_element_t_at(ec, d) == tag_element_t_with(ec, tag_element_t_at(ec, dm)));
    }
    if tag_element_t_with(ec, u)(s, o) {
        let et = t_lang(p_etag(), nothing());
        if !t_lang(p_empty_elem_tag(), whole())(s, o) {
            let c = content_t_with(nothing(), nothing(), ec, u);
            let (i, j) = choose|i: int, j: int|
                0 <= i <= s.len() && 0 <= j <= o.len() && t_lang(p_stag(), whole())(s.subrange(0, i), o.subrange(0, j)) && t_cat(c, et)(
                    s.subrange(i, s.len() as int),
                    o.subrange(j, o.len() as int),
                );
            let s2 = s.subrange(i, s.len() as int);
            let o2 = o.subrange(j, o.len() as int);
            let (k, l) = choose|k: int, l: int|
                0 <= k <= s2.len() && 0 <= l <= o2.len() && c(s2.subrange(0, k), o2.subrange(0, l)) && et(
                    s2.subrange(k, s2.len() as int),
                    o2.subrange(l, o2.len() as int),
                );
            let s3 = s2.subrange(0, k);
            let o3 = o2.subrange(0, l);
            let cd = t_opt(t_lang(crate::chardata::p_char_data(), nothing()));
            let (a, b) = choose|a: int, b: int|
                0 <= a <= s3.len() && 0 <= b <= o3.len() && cd(s3.subrange(0, a), o3.subrange(0, b)) && t_star(tag_item(ec, u))(
                    s3.subrange(a, s3.len() as int),
                    o3.subrange(b, o3.len() as int),
                );
            let d = lemma_items_lift(ec, s3.subrange(a, s3.len() as int), o3.subrange(b, o3.len() as int));
            assert(content_t_with(nothing(), nothing(), ec, tag_element_t_at(ec, d))(s3, o3));
            assert(tag_element_t_with(ec, tag_element_t_at(ec, d))(s, o));
            assert(tag_element_t_at(ec, d + 1) == tag_element_t_with(ec, tag_element_t_at(ec, d)));
            assert(tag_element_t_at(ec, d + 1)(s, o));
        } else {
            assert(tag_element_t_at(ec, 1) == tag_element_t_with(ec, tag_element_t_at(ec, 0)));
            assert(tag_element_t_at(ec, 1)(s, o));
        }
    }
}

// --- Using `tag_default_measure` (ledger 0028) -------------------------------------------------------

/// The body of `tag_default_measure`, as written there.
pub open spec fn tdm_body(
    sa: bool,
    x0: Seq<u32>,
    tag: Seq<u32>,
    m: (nat, nat, nat),
    names: Seq<Seq<u32>>,
    as_: Seq<Seq<u32>>,
    ms: Seq<(nat, nat, nat)>,
) -> bool {
    let n = names[0];
    let specified = names.subrange(1, names.len() as int);
    &&& tag_names_t()(tag, names)
    &&& names.len() >= 1
    &&& as_.no_duplicates()
    &&& forall|a: Seq<u32>| #[trigger] as_.contains(a) <==> (has_default(sa, x0, n, a) && !specified.contains(a))
    &&& ms.len() == as_.len()
    &&& forall|i: int| 0 <= i < as_.len() ==> #[trigger] att_default_measure(sa, x0, n, as_[i], ms[i])
    &&& m == crate::expansion::combine_measures(ms)
}

/// `tag_default_measure` gives its witnesses (ledger 0028: before, its inner quantifier could
/// not be instantiated, so no proof could use it).
pub proof fn lemma_tdm_witness(sa: bool, x0: Seq<u32>, tag: Seq<u32>, m: (nat, nat, nat)) -> (w: (
    Seq<Seq<u32>>,
    Seq<Seq<u32>>,
    Seq<(nat, nat, nat)>,
))
    requires
        tag_default_measure(sa, x0, tag, m),
    ensures
        tdm_body(sa, x0, tag, m, w.0, w.1, w.2),
{
    hide(att_default_measure);
    hide(has_default);
    let (names, as_, ms) = choose|names: Seq<Seq<u32>>, as_: Seq<Seq<u32>>, ms: Seq<(nat, nat, nat)>|
        #![trigger tag_names_t()(tag, names), crate::expansion::combine_measures(ms), as_.len()]
        tdm_body(sa, x0, tag, m, names, as_, ms);
    (names, as_, ms)
}

/// Witnesses give `tag_default_measure` (ledger 0028: before, it could not be shown for a tag
/// with a defaulted attribute).
pub proof fn lemma_tdm_intro(
    sa: bool,
    x0: Seq<u32>,
    tag: Seq<u32>,
    m: (nat, nat, nat),
    names: Seq<Seq<u32>>,
    as_: Seq<Seq<u32>>,
    ms: Seq<(nat, nat, nat)>,
)
    requires
        tdm_body(sa, x0, tag, m, names, as_, ms),
    ensures
        tag_default_measure(sa, x0, tag, m),
{
    hide(att_default_measure);
    hide(has_default);
}

} // verus!
