//! Checkers for attribute defaults (`spec/src/defaults.rs`, decision 0012, point 3).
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
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::attlist::ends_att_type;
use crate::interp::common::{ends_att_value, ends_s};
use crate::interp::ends::*;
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
use crate::interp::params::dtd_roots_x;
#[cfg(verus_only)]
use crate::interp::unique::{
    att_c, firsts, lemma_att_type_det, lemma_det2, lemma_firsts_basic, lemma_firsts_cat,
    lemma_literals_det, lemma_starts, quote_c,
};
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::normalize::{att_def_for, att_def_typed, attlist_binds, attlist_declares};
#[cfg(verus_only)]
use crate::params::dtd_roots;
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
proof fn lemma_valued_parts(x: Seq<u32>, a: Seq<u32>, t: Seq<u32>, v: Seq<u32>, p: int, e: int) -> (res: (int, int, int, int))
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
proof fn lemma_valued_typed(x: Seq<u32>, a: Seq<u32>, t: Seq<u32>, v: Seq<u32>, p: int, e: int)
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
proof fn lemma_default_split(d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, t: Seq<u32>, v: Seq<u32>, p: int, e: int)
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
    let f_a = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, lit(a@), r@),
        { ends_lit(s, k, a) };
    let fixed: &[u32] = &[0x23, 0x46, 0x49, 0x58, 0x45, 0x44];
    proof {
        reveal_strlit("#FIXED");
        assert(fixed@ =~= str("#FIXED"));
    }
    let f_fx = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, fx_l(), r@),
        {
            let f_kw = |s2: &[u32], k2: usize| -> (r2: Vec<bool>)
                requires
                    k2 <= s2@.len(),
                ensures
                    is_ends(s2@, k2 as int, lit(str("#FIXED")), r2@),
                { ends_lit(s2, k2, fixed) };
            ends_cat(s, k, &f_kw, &ends_s, Ghost(lit(str("#FIXED"))), Ghost(p_s()))
        };
    let f_ofx = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, opt(fx_l()), r@),
        { ends_opt(s, k, &f_fx, Ghost(fx_l())) };
    let ghost l5 = cat(opt(fx_l()), p_att_value());
    let f_r5 = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, cat(opt(fx_l()), p_att_value()), r@),
        { ends_cat(s, k, &f_ofx, &ends_att_value, Ghost(opt(fx_l())), Ghost(p_att_value())) };
    let f_r4 = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, cat(p_s(), cat(opt(fx_l()), p_att_value())), r@),
        { ends_cat(s, k, &ends_s, &f_r5, Ghost(p_s()), Ghost(cat(opt(fx_l()), p_att_value()))) };
    let f_r3 = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, cat(p_att_type(), cat(p_s(), cat(opt(fx_l()), p_att_value()))), r@),
        { ends_cat(s, k, &ends_att_type, &f_r4, Ghost(p_att_type()), Ghost(cat(p_s(), cat(opt(fx_l()), p_att_value())))) };
    let f_r2 = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, cat(p_s(), cat(p_att_type(), cat(p_s(), cat(opt(fx_l()), p_att_value())))), r@),
        {
            ends_cat(
                s,
                k,
                &ends_s,
                &f_r3,
                Ghost(p_s()),
                Ghost(cat(p_att_type(), cat(p_s(), cat(opt(fx_l()), p_att_value())))),
            )
        };
    let f_r1 = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, cat(lit(a@), cat(p_s(), cat(p_att_type(), cat(p_s(), cat(opt(fx_l()), p_att_value()))))), r@),
        {
            ends_cat(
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
    let q1 = match find_cat_split(d, p, e, &ends_s, &f_r1, Ghost(p_s()), Ghost(l1)) {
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
    let q3 = match find_cat_split(d, q2, e, &ends_s, &f_r3, Ghost(p_s()), Ghost(cat(p_att_type(), cat(p_s(), cat(opt(fx_l()), p_att_value()))))) {
        Some(q) => q,
        None => {
            return None;
        },
    };
    let r = match find_cat_split(d, q3, e, &ends_att_type, &f_r4, Ghost(p_att_type()), Ghost(cat(p_s(), cat(opt(fx_l()), p_att_value())))) {
        Some(q) => q,
        None => {
            return None;
        },
    };
    let q5 = match find_cat_split(d, r, e, &ends_s, &f_r5, Ghost(p_s()), Ghost(cat(opt(fx_l()), p_att_value()))) {
        Some(q) => q,
        None => {
            return None;
        },
    };
    let q6 = match find_cat_split(d, q5, e, &f_ofx, &ends_att_value, Ghost(opt(fx_l())), Ghost(p_att_value())) {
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
    hide(attlist_binds);
    hide(attlist_default);
    hide(crate::params::dtd_read);
    hide(att_default_of);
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
    let mut k: usize = 0;
    while k < roots.len()
        invariant
            k <= roots@.len(),
            rs == dtd_roots(sa, x@),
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
                lemma_default_first(sa, x@, n@, a@, k as int, gov);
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
        lemma_default_none(sa, x@, n@, a@);
    }
    None
}

} // verus!
