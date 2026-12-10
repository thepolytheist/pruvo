//! Checkers for the attributes of an element (`tree::tag_attributes`, decision 0012, points 2
//! and 3).
//!
//! So far: the defaults of an element type, in declaration order (`defaults_for`).

#[cfg(verus_only)]
use crate::attlist::p_att_def;
#[cfg(verus_only)]
use crate::common::{p_s, space};
#[cfg(verus_only)]
use crate::defaults::*;
#[cfg(verus_only)]
use crate::expansion::nothing;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::attlist::w_att_def;
use crate::interp::common::{is_space, w_s};
use crate::interp::defaults::att_default_of_roots;
#[cfg(verus_only)]
use crate::interp::defaults::{
    lemma_default_declares, lemma_default_positions, lemma_valued_parts, lemma_valued_typed,
    lemma_valued_unique,
};
#[cfg(verus_only)]
use crate::interp::ends::is_ends;
use crate::interp::entities::{copy_slice, seq_eq};
#[cfg(verus_only)]
use crate::interp::entities::{lemma_cat_in, lemma_mid};
#[cfg(verus_only)]
use crate::interp::fuel::{lemma_sub_star, sub};
use crate::interp::names::is_name_char;
use crate::interp::normalize::binding_def_of;
#[cfg(verus_only)]
use crate::interp::normalize::ctx_ok;
use crate::interp::normalize::{NormCtx, att_norm_in, att_norm_of, att_type_of_roots, norm_ctx_of};
#[cfg(verus_only)]
use crate::interp::normalize::{att_norm_l, lemma_att_norm_l_sub};
#[cfg(verus_only)]
use crate::interp::normalize::{lemma_att_norm_unique, lemma_attlist_binds_unique};
#[cfg(verus_only)]
use crate::interp::normalize::{lemma_pos_unique, lemma_typed_is_def, pre_l, tail_l};
use crate::interp::params::ReadX;
#[cfg(verus_only)]
use crate::interp::params::roots_ok;
use crate::interp::params::{RootX, dtd_roots_x};
use crate::interp::tags::tag_parts_of;
#[cfg(verus_only)]
use crate::interp::tags::vv;
#[cfg(verus_only)]
use crate::interp::tags::{lemma_run_max, lemma_tag_parts_unique};
use crate::interp::wends::{Ends, len_below_max, w_cat4, w_lit, w_star};
#[cfg(verus_only)]
use crate::names::{p_name_char, p_name_grammar};
#[cfg(verus_only)]
use crate::normalize::att_def_for;
#[cfg(verus_only)]
use crate::normalize::{att_norm, att_type_of, attlist_binds, attlist_declares};
#[cfg(verus_only)]
use crate::params::dtd_roots;
#[cfg(verus_only)]
use crate::traced::{t_cat, t_lang, t_star};
use crate::tree::TreeCtx;
#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Where an [53] `AttDef` can start in an `AttlistDecl` for `n`: after `<!ATTLIST S n` and whole
/// definitions.
pub open spec fn defs_prefix(n: Seq<u32>) -> crate::grammar::Lang {
    cat(lit(str("<!ATTLIST")), cat(p_s(), cat(lit(n), star(p_att_def()))))
}

/// A binding definition's prefix is a prefix of whole definitions.
proof fn lemma_pre_defs(d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, p: int)
    requires
        0 <= p <= d.len(),
        pre_l(n, a)(d.subrange(0, p)),
    ensures
        defs_prefix(n)(d.subrange(0, p)),
{
    let m = minus(p_att_def(), att_def_for(a));
    let m1 = lemma_mid(lit(str("<!ATTLIST")), cat(p_s(), cat(lit(n), star(m))), d, 0, p);
    let m2 = lemma_mid(p_s(), cat(lit(n), star(m)), d, m1, p);
    let m3 = lemma_mid(lit(n), star(m), d, m2, p);
    assert(sub(m, p_att_def()));
    lemma_sub_star(m, p_att_def());
    lemma_cat_in(lit(n), star(p_att_def()), d, m2, m3, p);
    lemma_cat_in(p_s(), cat(lit(n), star(p_att_def())), d, m1, m2, p);
    lemma_cat_in(lit(str("<!ATTLIST")), cat(p_s(), cat(lit(n), star(p_att_def()))), d, 0, m1, p);
}

/// The witnesses of `default_at`: the value `v`, the type `t` and the end `e` of the binding
/// definition at `p`.
pub(crate) proof fn lemma_default_at_parts(ctx: TreeCtx, n: Seq<u32>, a: Seq<u32>, k: int, p: int) -> (res: (Seq<u32>, Seq<u32>, int))
    requires
        default_at(ctx, n, a, k, p),
    ensures
        ({
            let (v, t, e) = res;
            let d = dtd_roots(ctx.sa, ctx.x0)[k].3;
            &&& att_default_of(ctx.sa, ctx.x0, n, a, k, v)
            &&& 0 <= p <= e <= d.len()
            &&& crate::attlist::p_att_type()(t)
            &&& pre_l(n, a)(d.subrange(0, p))
            &&& att_def_valued(a, t, v)(d.subrange(p, e))
            &&& tail_l()(d.subrange(e, d.len() as int))
        }),
{
    hide(dtd_roots);
    hide(att_default_of);
    let d = dtd_roots(ctx.sa, ctx.x0)[k].3;
    choose|v: Seq<u32>, t: Seq<u32>, e: int|
        #![trigger att_def_valued(a, t, v)(d.subrange(p, e))]
        att_default_of(ctx.sa, ctx.x0, n, a, k, v) && 0 <= p <= e <= d.len() && crate::attlist::p_att_type()(t) && cat(
            lit(str("<!ATTLIST")),
            cat(p_s(), cat(lit(n), star(minus(p_att_def(), att_def_for(a))))),
        )(d.subrange(0, p)) && att_def_valued(a, t, v)(d.subrange(p, e)) && cat(star(p_att_def()), cat(opt(p_s()), lit(str(">"))))(
            d.subrange(e, d.len() as int),
        )
}

/// The name a definition `att_def_valued(a, t, v)` at `[p, e)` of `d` gives: the name characters
/// after the white space at `p`.
proof fn lemma_name_scan(d: Seq<u32>, a: Seq<u32>, t: Seq<u32>, v: Seq<u32>, p: int, e: int, s: int, nm: int)
    requires
        0 <= p <= e <= d.len(),
        att_def_valued(a, t, v)(d.subrange(p, e)),
        p_name_grammar()(a),
        p <= s <= nm <= d.len(),
        forall|q: int| p <= q < s ==> space()(#[trigger] d[q]),
        s == d.len() || !space()(d[s]),
        forall|q: int| s <= q < nm ==> p_name_char(#[trigger] d[q]),
        nm == d.len() || !p_name_char(d[nm]),
    ensures
        a == d.subrange(s, nm),
{
    hide(p_name_grammar);
    let (s1, s3, s5, s6) = lemma_valued_parts(d, a, t, v, p, e);
    crate::interp::grammar::lemma_plus_class(space(), d.subrange(p, s1));
    crate::interp::grammar::lemma_plus_class(space(), d.subrange(s1 + a.len(), s3));
    assert forall|q: int| p <= q < s1 implies space()(#[trigger] d[q]) by {
        assert(d.subrange(p, s1)[q - p] == d[q]);
    }
    reveal(p_name_grammar);
    crate::interp::names::lemma_name_grammar(a);
    assert(d.subrange(s1, s1 + a.len())[0] == d[s1]);
    lemma_run_max(d, p, s, s1, space());
    assert forall|q: int| s1 <= q < s1 + a.len() implies p_name_char(#[trigger] d[q]) by {
        assert(d.subrange(s1, s1 + a.len())[q - s1] == d[q]);
    }
    assert(d.subrange(s1 + a.len(), s3)[0] == d[s1 + a.len()]);
    lemma_run_max(d, s1, nm, s1 + a.len(), |c: u32| p_name_char(c));
    assert(d.subrange(s, nm) =~= a);
}

/// A default value from the `k`th declaration, with its binding definition found at `[p, e)`,
/// gives `default_at` there.
pub(crate) proof fn lemma_default_at_intro(ctx: TreeCtx, n: Seq<u32>, a: Seq<u32>, k: int, p: int, e: int, v: Seq<u32>)
    requires
        att_default_of(ctx.sa, ctx.x0, n, a, k, v),
        0 <= p <= e <= dtd_roots(ctx.sa, ctx.x0)[k].3.len(),
        pre_l(n, a)(dtd_roots(ctx.sa, ctx.x0)[k].3.subrange(0, p)),
        att_def_for(a)(dtd_roots(ctx.sa, ctx.x0)[k].3.subrange(p, e)),
        tail_l()(dtd_roots(ctx.sa, ctx.x0)[k].3.subrange(e, dtd_roots(ctx.sa, ctx.x0)[k].3.len() as int)),
    ensures
        default_at(ctx, n, a, k, p),
{
    hide(dtd_roots);
    let d = dtd_roots(ctx.sa, ctx.x0)[k].3;
    assert(attlist_default(d, n, a, v));
    let (p0, e0, t) = lemma_default_positions(d, n, a, v);
    lemma_pos_unique(d, n, a, p0, e0, p, e);
    assert(att_def_valued(a, t, v)(d.subrange(p, e0)));
}

/// A default at `p` is the name scanned there, and both lookups find it.
pub(crate) proof fn lemma_found_at(ctx: TreeCtx, n: Seq<u32>, a: Seq<u32>, k: int, p: int, s: int, nm: int) -> (res: (Seq<u32>, int))
    requires
        default_at(ctx, n, a, k, p),
        0 <= k < dtd_roots(ctx.sa, ctx.x0).len(),
        p <= s <= nm <= dtd_roots(ctx.sa, ctx.x0)[k].3.len(),
        forall|q: int| p <= q < s ==> space()(#[trigger] dtd_roots(ctx.sa, ctx.x0)[k].3[q]),
        s == dtd_roots(ctx.sa, ctx.x0)[k].3.len() || !space()(dtd_roots(ctx.sa, ctx.x0)[k].3[s]),
        forall|q: int| s <= q < nm ==> p_name_char(#[trigger] dtd_roots(ctx.sa, ctx.x0)[k].3[q]),
        nm == dtd_roots(ctx.sa, ctx.x0)[k].3.len() || !p_name_char(dtd_roots(ctx.sa, ctx.x0)[k].3[nm]),
    ensures
        a == dtd_roots(ctx.sa, ctx.x0)[k].3.subrange(s, nm),
        s < nm,
        att_default_of(ctx.sa, ctx.x0, n, a, k, res.0),
        p_name_grammar()(n),
        p_name_grammar()(a),
        p <= res.1 <= dtd_roots(ctx.sa, ctx.x0)[k].3.len(),
        cat(pre_l(n, a), cat(att_def_for(a), tail_l()))(dtd_roots(ctx.sa, ctx.x0)[k].3),
        forall|p2: int, e2: int|
            0 <= p2 <= e2 <= dtd_roots(ctx.sa, ctx.x0)[k].3.len() && pre_l(n, a)(dtd_roots(ctx.sa, ctx.x0)[k].3.subrange(0, p2))
                && att_def_for(a)(dtd_roots(ctx.sa, ctx.x0)[k].3.subrange(p2, e2)) && tail_l()(
                dtd_roots(ctx.sa, ctx.x0)[k].3.subrange(e2, dtd_roots(ctx.sa, ctx.x0)[k].3.len() as int),
            ) ==> p2 == p,
{
    hide(dtd_roots);
    hide(pre_l);
    hide(tail_l);
    hide(att_def_for);
    hide(att_def_valued);
    hide(default_at);
    let d = dtd_roots(ctx.sa, ctx.x0)[k].3;
    let len = d.len() as int;
    let (v, t, e) = lemma_default_at_parts(ctx, n, a, k, p);
    assert(attlist_default(d, n, a, v));
    lemma_name_scan(d, a, t, v, p, e, s, nm);
    lemma_valued_typed(d, a, t, v, p, e);
    lemma_typed_is_def(d, a, t, p, e);
    lemma_cat_in(att_def_for(a), tail_l(), d, p, e, len);
    lemma_cat_in(pre_l(n, a), cat(att_def_for(a), tail_l()), d, 0, p, len);
    assert(d.subrange(0, len) =~= d);
    assert forall|p2: int, e2: int|
        0 <= p2 <= e2 <= len && pre_l(n, a)(d.subrange(0, p2)) && att_def_for(a)(d.subrange(p2, e2)) && tail_l()(d.subrange(e2, len)) implies p2
        == p by {
        lemma_pos_unique(d, n, a, p2, e2, p, e);
    }
    (v, e)
}

/// A binding default of the `k`th declaration: its name, `k`, where its definition starts, and
/// its value as written.
pub type DefX = (Vec<u32>, usize, usize, Vec<u32>);

/// Executable: the binding defaults the `k`th `AttlistDecl` `d` of the DTD as read gives the
/// element type `n`, ordered by where their definitions start.
// Verus does not take `let` chains, so the tests nest.
#[allow(clippy::collapsible_if)]
#[verifier::spinoff_prover]
#[allow(unused_variables)] // `sa` and `x0` are used by the contract only
fn decl_defaults(sa: bool, x0: &[u32], roots: &[RootX], n: &[u32], k: usize, d: &[u32], Ghost(ctx): Ghost<TreeCtx>) -> (out: Vec<DefX>)
    requires
        ctx.sa == sa,
        ctx.x0 == x0@,
        roots_match(sa, x0@, roots@),
        k < dtd_roots(sa, x0@).len(),
        d@ == dtd_roots(sa, x0@)[k as int].3,
    ensures
        forall|i: int|
            0 <= i < out@.len() ==> #[trigger] out@[i].1 == k && default_at(ctx, n@, out@[i].0@, k as int, out@[i].2 as int)
                && att_default_of(sa, x0@, n@, out@[i].0@, k as int, out@[i].3@),
        forall|a: Seq<u32>, p: int|
            #[trigger] default_at(ctx, n@, a, k as int, p) ==> exists|i: int| 0 <= i < out@.len() && out@[i].0@ == a && out@[i].2 == p,
        forall|i: int, j: int| 0 <= i < j < out@.len() ==> #[trigger] out@[i].2 < #[trigger] out@[j].2,
{
    hide(dtd_roots);
    hide(att_default_of);
    hide(default_at);
    let kw: &[u32] = &[0x3C, 0x21, 0x41, 0x54, 0x54, 0x4C, 0x49, 0x53, 0x54];
    proof {
        reveal_strlit("<!ATTLIST");
        assert(kw@ =~= str("<!ATTLIST"));
    }
    len_below_max(d);
    let f_kw = |s: &[u32], q: usize| -> (r: Ends)
        requires
            q <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, q as int, lit(str("<!ATTLIST")), r@),
        { w_lit(s, q, kw) };
    let f_n = |s: &[u32], q: usize| -> (r: Ends)
        requires
            q <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, q as int, lit(n@), r@),
        { w_lit(s, q, n) };
    let f_sd = |s: &[u32], q: usize| -> (r: Ends)
        requires
            q <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, q as int, star(p_att_def()), r@),
        { w_star(s, q, &w_att_def, Ghost(p_att_def())) };
    let tab = w_cat4(d, 0, &f_kw, &w_s, &f_n, &f_sd, Ghost(lit(str("<!ATTLIST"))), Ghost(p_s()), Ghost(lit(n@)), Ghost(star(p_att_def())));
    let len = d.len();
    let mut out: Vec<DefX> = Vec::new();
    let mut p: usize = 0;
    proof {
        assert forall|a: Seq<u32>, q: int| #[trigger] default_at(ctx, n@, a, k as int, q) implies 0 <= q <= len by {
            reveal(default_at);
            let _ = lemma_default_at_parts(ctx, n@, a, k as int, q);
        }
    }
    while p <= len
        invariant
            ctx.sa == sa,
            ctx.x0 == x0@,
            roots_match(sa, x0@, roots@),
            k < dtd_roots(sa, x0@).len(),
            d@ == dtd_roots(sa, x0@)[k as int].3,
            len == d@.len(),
            len < usize::MAX,
            p <= len + 1,
            is_ends(d@, 0, defs_prefix(n@), tab@),
            forall|i: int|
                0 <= i < out@.len() ==> #[trigger] out@[i].1 == k && default_at(ctx, n@, out@[i].0@, k as int, out@[i].2 as int)
                    && att_default_of(sa, x0@, n@, out@[i].0@, k as int, out@[i].3@),
            forall|a: Seq<u32>, q: int|
                q < p && #[trigger] default_at(ctx, n@, a, k as int, q) ==> exists|i: int|
                    0 <= i < out@.len() && out@[i].0@ == a && out@[i].2 == q,
            forall|i: int, j: int| 0 <= i < j < out@.len() ==> #[trigger] out@[i].2 < #[trigger] out@[j].2,
            forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i].2 < p,
            forall|a: Seq<u32>, q: int| #[trigger] default_at(ctx, n@, a, k as int, q) ==> 0 <= q <= len,
        decreases len + 1 - p,
    {
        let ghost o0 = out@;
        if !tab.get(p) {
            proof {
                assert forall|a: Seq<u32>| !#[trigger] default_at(ctx, n@, a, k as int, p as int) by {
                    if default_at(ctx, n@, a, k as int, p as int) {
                        reveal(default_at);
                        let (v, t, e) = lemma_default_at_parts(ctx, n@, a, k as int, p as int);
                        lemma_pre_defs(d@, n@, a, p as int);
                    }
                }
            }
        } else {
            let mut s: usize = p;
            while s < len && is_space(d[s])
                invariant
                    p <= s <= len,
                    len == d@.len(),
                    forall|q: int| p <= q < s ==> space()(#[trigger] d@[q]),
                decreases len - s,
            {
                s += 1;
            }
            let mut nm: usize = s;
            while nm < len && is_name_char(d[nm])
                invariant
                    s <= nm <= len,
                    len == d@.len(),
                    forall|q: int| s <= q < nm ==> p_name_char(#[trigger] d@[q]),
                decreases len - nm,
            {
                nm += 1;
            }
            let ghost mut pushed = false;
            if nm > s {
                let a = crate::interp::entities::copy_slice(slice_subrange(d, s, nm));
                if let Some((k2, v)) = att_default_of_roots(Ghost(sa), Ghost(x0@), roots, n, &a) {
                    if k2 == k {
                        if let Some((p2, _e2)) = binding_def_of(d, n, &a) {
                            if p2 == p {
                                proof {
                                    lemma_default_at_intro(ctx, n@, a@, k as int, p as int, _e2 as int, v@);
                                }
                                out.push((a, k, p, v));
                                proof {
                                    pushed = true;
                                }
                            }
                        }
                    }
                }
            }
            proof {
                assert forall|a2: Seq<u32>| #[trigger] default_at(ctx, n@, a2, k as int, p as int) implies exists|i: int|
                    0 <= i < out@.len() && out@[i].0@ == a2 && out@[i].2 == p by {
                    let (v2, e2) = lemma_found_at(ctx, n@, a2, k as int, p as int, s as int, nm as int);
                    assert(pushed);
                    assert(out@[out@.len() - 1].0@ == a2);
                }
            }
        }
        proof {
            assert forall|i: int| 0 <= i < o0.len() implies out@[i] == o0[i] by {}
        }
        p += 1;
    }
    out
}

/// `(k, p)` comes before `(k2, p2)`.
pub open spec fn key_lt(k: int, p: int, k2: int, p2: int) -> bool {
    k < k2 || (k == k2 && p < p2)
}

/// The roots `roots` of the DTD as read from `x0` (`params::dtd_roots`), with their declarations.
pub open spec fn roots_match(sa: bool, x0: Seq<u32>, roots: Seq<RootX>) -> bool {
    &&& roots.len() == dtd_roots(sa, x0).len()
    &&& forall|i: int| 0 <= i < roots.len() ==> #[trigger] dtd_roots(sa, x0)[i].3 == roots[i].3@
}

/// Executable: the roots of the DTD as read from `x0`, read once for every element type whose
/// defaults are looked up (`defaults_for_roots`).
pub fn dtd_roots_of(sa: bool, x0: &[u32]) -> (roots: Vec<RootX>)
    ensures
        roots_match(sa, x0@, roots@),
{
    hide(dtd_roots);
    hide(crate::params::dtd_read);
    let (_rx, roots, _o) = dtd_roots_x(sa, x0);
    let ghost rs = dtd_roots(sa, x0@);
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
    roots
}

/// The roots `roots` of the DTD as read from `x0`, with the prefix of the DTD as read `o` that
/// each root's position stands for (`params::dtd_roots`).
pub open spec fn roots_full(sa: bool, x0: Seq<u32>, o: Seq<u32>, roots: Seq<RootX>) -> bool {
    &&& roots_match(sa, x0, roots)
    &&& forall|i: int|
        0 <= i < roots.len() ==> #[trigger] roots[i].0 <= o.len() && dtd_roots(sa, x0)[i].0 == o.subrange(0, roots[i].0 as int)
}

/// Executable: the DTD as read from `x0` and its roots (`roots_full`), read once for every element
/// type whose defaults are looked up or measured.
pub fn dtd_roots_full(sa: bool, x0: &[u32]) -> (r: (Vec<u32>, Vec<RootX>))
    ensures
        roots_full(sa, x0@, r.0@, r.1@),
{
    hide(dtd_roots);
    hide(crate::params::dtd_read);
    let (rx, roots, _w) = dtd_roots_x(sa, x0);
    let ghost rs = dtd_roots(sa, x0@);
    let o: Vec<u32> = match rx {
        ReadX::Ok(o, _) => o,
        _ => Vec::new(),
    };
    proof {
        assert(roots@.len() == rs.len());
        assert forall|i: int| 0 <= i < rs.len() implies #[trigger] roots@[i].0 <= o@.len() && rs[i].0 == o@.subrange(0, roots@[i].0 as int)
            && rs[i].3 == roots@[i].3@ by {
            match rx {
                ReadX::Ok(o2, _) => {
                    assert(o2 == o);
                    assert(roots@[i].0 <= o2@.len());
                },
                _ => {},
            }
        }
        assert forall|i: int| 0 <= i < roots@.len() implies #[trigger] dtd_roots(sa, x0@)[i].3 == roots@[i].3@ by {
            assert(roots@[i].0 <= o@.len());
            assert(rs[i].3 == roots@[i].3@);
        }
        assert(roots_match(sa, x0@, roots@));
        assert forall|i: int| 0 <= i < roots@.len() implies #[trigger] roots@[i].0 <= o@.len() && dtd_roots(sa, x0@)[i].0 == o@.subrange(
            0,
            roots@[i].0 as int,
        ) by {
            assert(roots@[i].0 <= o@.len());
            assert(rs[i].0 == o@.subrange(0, roots@[i].0 as int));
        }
    }
    (o, roots)
}

/// Executable: the defaults of the element type `n` in the DTD as read from `x0`, one for each
/// attribute that has one, ordered by where their binding definitions are read (decision 0012,
/// point 3): `(name, k, p, value)`, with `default_at(ctx, n, name, k, p)`. It reads the DTD; to
/// look up many element types, read its roots once (`dtd_roots_of`) and use `defaults_for_roots`.
pub fn defaults_for(sa: bool, x0: &[u32], n: &[u32], Ghost(ctx): Ghost<TreeCtx>) -> (out: Vec<DefX>)
    requires
        ctx.sa == sa,
        ctx.x0 == x0@,
    ensures
        forall|i: int|
            0 <= i < out@.len() ==> #[trigger] default_at(ctx, n@, out@[i].0@, out@[i].1 as int, out@[i].2 as int) && att_default_of(
                sa,
                x0@,
                n@,
                out@[i].0@,
                out@[i].1 as int,
                out@[i].3@,
            ),
        forall|a: Seq<u32>, k: int, p: int|
            #[trigger] default_at(ctx, n@, a, k, p) ==> exists|i: int|
                0 <= i < out@.len() && out@[i].0@ == a && out@[i].1 == k && out@[i].2 == p,
        forall|i: int, j: int|
            0 <= i < j < out@.len() ==> key_lt(out@[i].1 as int, out@[i].2 as int, out@[j].1 as int, out@[j].2 as int),
{
    let roots = dtd_roots_of(sa, x0);
    defaults_for_roots(sa, x0, n, roots.as_slice(), Ghost(ctx))
}

/// Executable: `defaults_for`, with the roots of the DTD as read already read (`dtd_roots_of`).
pub fn defaults_for_roots(sa: bool, x0: &[u32], n: &[u32], roots: &[RootX], Ghost(ctx): Ghost<TreeCtx>) -> (out: Vec<DefX>)
    requires
        ctx.sa == sa,
        ctx.x0 == x0@,
        roots_match(sa, x0@, roots@),
    ensures
        forall|i: int|
            0 <= i < out@.len() ==> #[trigger] default_at(ctx, n@, out@[i].0@, out@[i].1 as int, out@[i].2 as int) && att_default_of(
                sa,
                x0@,
                n@,
                out@[i].0@,
                out@[i].1 as int,
                out@[i].3@,
            ),
        forall|a: Seq<u32>, k: int, p: int|
            #[trigger] default_at(ctx, n@, a, k, p) ==> exists|i: int|
                0 <= i < out@.len() && out@[i].0@ == a && out@[i].1 == k && out@[i].2 == p,
        forall|i: int, j: int|
            0 <= i < j < out@.len() ==> key_lt(out@[i].1 as int, out@[i].2 as int, out@[j].1 as int, out@[j].2 as int),
{
    hide(dtd_roots);
    hide(att_default_of);
    hide(default_at);
    hide(crate::params::dtd_read);
    let ghost rs = dtd_roots(sa, x0@);
    assert(roots@.len() == rs.len() && forall|i: int| 0 <= i < rs.len() ==> #[trigger] rs[i].3 == roots@[i].3@);
    proof {
        assert forall|a: Seq<u32>, k: int, p: int| #[trigger] default_at(ctx, n@, a, k, p) implies 0 <= k < rs.len() by {
            reveal(default_at);
            let (v, t, e) = lemma_default_at_parts(ctx, n@, a, k, p);
            reveal(att_default_of);
        }
    }
    let mut out: Vec<DefX> = Vec::new();
    let mut k: usize = 0;
    while k < roots.len()
        invariant
            ctx.sa == sa,
            ctx.x0 == x0@,
            rs == dtd_roots(sa, x0@),
            roots@.len() == rs.len(),
            k <= roots@.len(),
            forall|i: int| 0 <= i < rs.len() ==> #[trigger] rs[i].3 == roots@[i].3@,
            forall|a: Seq<u32>, k2: int, p: int| #[trigger] default_at(ctx, n@, a, k2, p) ==> 0 <= k2 < rs.len(),
            forall|i: int|
                0 <= i < out@.len() ==> #[trigger] default_at(ctx, n@, out@[i].0@, out@[i].1 as int, out@[i].2 as int),
            forall|i: int| 0 <= i < out@.len() ==> #[trigger] att_default_of(sa, x0@, n@, out@[i].0@, out@[i].1 as int, out@[i].3@),
            forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i].1 < k,
            forall|a: Seq<u32>, k2: int, p: int|
                k2 < k && #[trigger] default_at(ctx, n@, a, k2, p) ==> exists|i: int|
                    0 <= i < out@.len() && out@[i].0@ == a && out@[i].1 == k2 && out@[i].2 == p,
            forall|i: int, j: int|
                0 <= i < j < out@.len() ==> key_lt(out@[i].1 as int, out@[i].2 as int, out@[j].1 as int, out@[j].2 as int),
        decreases roots@.len() - k,
    {
        proof {
            assert(rs[k as int].3 == roots@[k as int].3@);
        }
        let ds = decl_defaults(sa, x0, roots, n, k, &roots[k].3, Ghost(ctx));
        let ghost o0 = out@;
        proof {
            assert forall|i: int| 0 <= i < o0.len() implies #[trigger] default_at(ctx, n@, o0[i].0@, o0[i].1 as int, o0[i].2 as int)
                && att_default_of(sa, x0@, n@, o0[i].0@, o0[i].1 as int, o0[i].3@) && o0[i].1 < k by {
                assert(o0[i] == out@[i]);
            }
        }
        let ghost dsv = ds@;
        proof {
            assert forall|i: int| 0 <= i < dsv.len() implies #[trigger] dsv[i].1 == k && default_at(ctx, n@, dsv[i].0@, k as int, dsv[i].2 as int)
                && att_default_of(sa, x0@, n@, dsv[i].0@, k as int, dsv[i].3@) by {
                assert(dsv[i] == ds@[i]);
                assert(ds@[i].1 == k);
            }
            assert forall|i: int, i2: int| 0 <= i < i2 < dsv.len() implies #[trigger] dsv[i].2 < #[trigger] dsv[i2].2 by {
                assert(dsv[i] == ds@[i] && dsv[i2] == ds@[i2]);
            }
            assert forall|a: Seq<u32>, p: int| #[trigger] default_at(ctx, n@, a, k as int, p) implies exists|i: int|
                0 <= i < dsv.len() && dsv[i].0@ == a && dsv[i].2 == p by {
                let i = choose|i: int| 0 <= i < ds@.len() && ds@[i].0@ == a && ds@[i].2 == p;
                assert(dsv[i] == ds@[i]);
            }
        }
        let mut ds = ds;
        out.append(&mut ds);
        proof {
            assert(out@ =~= o0 + dsv);
        }
        proof {
            assert forall|i: int| 0 <= i < out@.len() implies #[trigger] default_at(ctx, n@, out@[i].0@, out@[i].1 as int, out@[i].2 as int)
                && att_default_of(sa, x0@, n@, out@[i].0@, out@[i].1 as int, out@[i].3@) && out@[i].1 < k + 1 by {
                if i >= o0.len() {
                    assert(out@[i] == dsv[i - o0.len()]);
                    assert(dsv[i - o0.len()].1 == k);
                } else {
                    assert(out@[i] == o0[i]);
                    assert(default_at(ctx, n@, o0[i].0@, o0[i].1 as int, o0[i].2 as int));
                }
            }
            assert forall|a: Seq<u32>, k2: int, p: int| k2 < k + 1 && #[trigger] default_at(ctx, n@, a, k2, p) implies exists|i: int|
                0 <= i < out@.len() && out@[i].0@ == a && out@[i].1 == k2 && out@[i].2 == p by {
                if k2 < k {
                    let i = choose|i: int| 0 <= i < o0.len() && o0[i].0@ == a && o0[i].1 == k2 && o0[i].2 == p;
                    assert(out@[i] == o0[i]);
                } else {
                    let i = choose|i: int| 0 <= i < dsv.len() && dsv[i].0@ == a && dsv[i].2 == p;
                    assert(out@[o0.len() + i] == dsv[i]);
                }
            }
            assert forall|i: int, i2: int| 0 <= i < i2 < out@.len() implies key_lt(
                out@[i].1 as int,
                out@[i].2 as int,
                out@[i2].1 as int,
                out@[i2].2 as int,
            ) by {
                if i2 >= o0.len() {
                    assert(out@[i2] == dsv[i2 - o0.len()]);
                    assert(dsv[i2 - o0.len()].1 == k);
                    if i >= o0.len() {
                        assert(out@[i] == dsv[i - o0.len()]);
                        assert(dsv[i - o0.len()].1 == k);
                        assert(dsv[i - o0.len()].2 < dsv[i2 - o0.len()].2);
                    } else {
                        assert(out@[i] == o0[i]);
                        assert(default_at(ctx, n@, o0[i].0@, o0[i].1 as int, o0[i].2 as int));
                    }
                } else {
                    assert(out@[i] == o0[i] && out@[i2] == o0[i2]);
                }
            }
        }
        k += 1;
    }
    out
}

// --- One list of attributes per tag ---------------------------------------------------------------

/// An attribute has one declared type.
pub proof fn lemma_att_type_unique(sa: bool, x0: Seq<u32>, n: Seq<u32>, a: Seq<u32>, t1: Seq<u32>, t2: Seq<u32>)
    requires
        att_type_of(sa, x0, n, a, t1),
        att_type_of(sa, x0, n, a, t2),
    ensures
        t1 == t2,
{
    hide(dtd_roots);
    hide(attlist_binds);
    let rs = dtd_roots(sa, x0);
    if exists|k: int| 0 <= k < rs.len() && #[trigger] attlist_declares(rs[k].3, n, a) {
        let k1 = choose|k: int|
            0 <= k < rs.len() && #[trigger] attlist_binds(rs[k].3, n, a, t1) && forall|k2: int| 0 <= k2 < k ==> !#[trigger] attlist_declares(rs[k2].3, n, a);
        let k2 = choose|k: int|
            0 <= k < rs.len() && #[trigger] attlist_binds(rs[k].3, n, a, t2) && forall|k2: int| 0 <= k2 < k ==> !#[trigger] attlist_declares(rs[k2].3, n, a);
        assert(attlist_declares(rs[k1].3, n, a));
        assert(attlist_declares(rs[k2].3, n, a));
        assert(k1 == k2);
        lemma_attlist_binds_unique(rs[k1].3, n, a, t1, t2);
    }
}

/// A declaration gives an attribute at most one default value.
proof fn lemma_attlist_default_unique(d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, v1: Seq<u32>, v2: Seq<u32>)
    requires
        attlist_default(d, n, a, v1),
        attlist_default(d, n, a, v2),
    ensures
        v1 == v2,
{
    let (p1, e1, t1) = lemma_default_positions(d, n, a, v1);
    let (p2, e2, t2) = lemma_default_positions(d, n, a, v2);
    lemma_pos_unique(d, n, a, p1, e1, p2, e2);
    crate::interp::names::lemma_name_grammar(a);
    lemma_valued_unique(d, a, p1, e1, t1, v1, t2, v2);
}

/// An attribute has at most one default: one declaration and one value.
pub proof fn lemma_default_of_unique(sa: bool, x0: Seq<u32>, n: Seq<u32>, a: Seq<u32>, k1: int, v1: Seq<u32>, k2: int, v2: Seq<u32>)
    requires
        att_default_of(sa, x0, n, a, k1, v1),
        att_default_of(sa, x0, n, a, k2, v2),
    ensures
        k1 == k2,
        v1 == v2,
{
    hide(dtd_roots);
    hide(attlist_default);
    let rs = dtd_roots(sa, x0);
    lemma_default_declares(rs[k1].3, n, a, v1);
    lemma_default_declares(rs[k2].3, n, a, v2);
    if k1 < k2 {
        assert(!attlist_declares(rs[k1].3, n, a));
    }
    if k2 < k1 {
        assert(!attlist_declares(rs[k2].3, n, a));
    }
    lemma_attlist_default_unique(rs[k1].3, n, a, v1, v2);
}

/// An attribute's binding definition is at one place.
pub proof fn lemma_default_at_unique(ctx: TreeCtx, n: Seq<u32>, a: Seq<u32>, k1: int, p1: int, k2: int, p2: int)
    requires
        default_at(ctx, n, a, k1, p1),
        default_at(ctx, n, a, k2, p2),
    ensures
        k1 == k2,
        p1 == p2,
{
    let (v1, t1, e1) = lemma_default_at_parts(ctx, n, a, k1, p1);
    let (v2, t2, e2) = lemma_default_at_parts(ctx, n, a, k2, p2);
    lemma_default_of_unique(ctx.sa, ctx.x0, n, a, k1, v1, k2, v2);
    let d = dtd_roots(ctx.sa, ctx.x0)[k1].3;
    assert(attlist_default(d, n, a, v1));
    crate::interp::names::lemma_name_grammar(a);
    lemma_valued_typed(d, a, t1, v1, p1, e1);
    lemma_valued_typed(d, a, t2, v2, p2, e2);
    lemma_typed_is_def(d, a, t1, p1, e1);
    lemma_typed_is_def(d, a, t2, p2, e2);
    lemma_pos_unique(d, n, a, p1, e1, p2, e2);
}

/// `a` is strictly sorted by the keys `(k, p)`, and equal names have equal keys.
pub open spec fn sorted_keys(a: Seq<Seq<u32>>, k: Seq<int>, p: Seq<int>) -> bool {
    &&& k.len() == a.len() && p.len() == a.len()
    &&& forall|i: int, j: int| 0 <= i < j < a.len() ==> key_lt(#[trigger] k[i], p[i], #[trigger] k[j], p[j])
}

/// Equal names in `a1` and `a2` have equal keys.
pub open spec fn keys_agree(a1: Seq<Seq<u32>>, k1: Seq<int>, p1: Seq<int>, a2: Seq<Seq<u32>>, k2: Seq<int>, p2: Seq<int>) -> bool {
    forall|i: int, j: int|
        0 <= i < a1.len() && 0 <= j < a2.len() && #[trigger] a1[i] == #[trigger] a2[j] ==> k1[i] == k2[j] && p1[i] == p2[j]
}

/// Every name of `a1` is in `a2`.
pub open spec fn covers(a1: Seq<Seq<u32>>, a2: Seq<Seq<u32>>) -> bool {
    forall|i: int| 0 <= i < a1.len() ==> a2.contains(#[trigger] a1[i])
}

proof fn lemma_sorted_head(a1: Seq<Seq<u32>>, k1: Seq<int>, p1: Seq<int>, a2: Seq<Seq<u32>>, k2: Seq<int>, p2: Seq<int>)
    requires
        sorted_keys(a1, k1, p1),
        sorted_keys(a2, k2, p2),
        keys_agree(a1, k1, p1, a2, k2, p2),
        covers(a1, a2),
        covers(a2, a1),
        a1.len() > 0,
    ensures
        a2.len() > 0,
        a1[0] == a2[0],
        k1[0] == k2[0],
        p1[0] == p2[0],
{
    assert(a2.contains(a1[0]));
    let j0 = choose|j: int| 0 <= j < a2.len() && a2[j] == a1[0];
    assert(a1.contains(a2[0]));
    let i0 = choose|i: int| 0 <= i < a1.len() && a1[i] == a2[0];
    if j0 > 0 {
        assert(key_lt(k2[0], p2[0], k2[j0], p2[j0]));
        assert(k2[0] == k1[i0] && p2[0] == p1[i0]);
        assert(k1[0] == k2[j0] && p1[0] == p2[j0]);
        if i0 > 0 {
            assert(key_lt(k1[0], p1[0], k1[i0], p1[i0]));
        }
    }
}

proof fn lemma_covers_tail(a1: Seq<Seq<u32>>, k1: Seq<int>, p1: Seq<int>, a2: Seq<Seq<u32>>, k2: Seq<int>, p2: Seq<int>)
    requires
        sorted_keys(a1, k1, p1),
        sorted_keys(a2, k2, p2),
        keys_agree(a1, k1, p1, a2, k2, p2),
        covers(a1, a2),
        a1.len() > 0,
        a2.len() > 0,
        a1[0] == a2[0],
    ensures
        covers(a1.subrange(1, a1.len() as int), a2.subrange(1, a2.len() as int)),
{
    let b1 = a1.subrange(1, a1.len() as int);
    let b2 = a2.subrange(1, a2.len() as int);
    assert forall|i: int| 0 <= i < b1.len() implies b2.contains(#[trigger] b1[i]) by {
        assert(a2.contains(a1[i + 1]));
        assert(b1[i] == a1[i + 1]);
        let j = choose|j: int| 0 <= j < a2.len() && a2[j] == a1[i + 1];
        if j == 0 {
            assert(k1[i + 1] == k2[0] && p1[i + 1] == p2[0]);
            assert(k1[0] == k2[0] && p1[0] == p2[0]);
            assert(key_lt(k1[0], p1[0], k1[i + 1], p1[i + 1]));
        }
        assert(b2[j - 1] == a2[j]);
    }
}

proof fn lemma_sorted_tail(a: Seq<Seq<u32>>, k: Seq<int>, p: Seq<int>)
    requires
        sorted_keys(a, k, p),
        a.len() > 0,
    ensures
        sorted_keys(a.subrange(1, a.len() as int), k.subrange(1, k.len() as int), p.subrange(1, p.len() as int)),
{
    let (b, q, r) = (a.subrange(1, a.len() as int), k.subrange(1, k.len() as int), p.subrange(1, p.len() as int));
    assert forall|i: int, j: int| 0 <= i < j < b.len() implies key_lt(#[trigger] q[i], r[i], #[trigger] q[j], r[j]) by {
        assert(key_lt(k[i + 1], p[i + 1], k[j + 1], p[j + 1]));
    }
}

proof fn lemma_agree_tail(a1: Seq<Seq<u32>>, k1: Seq<int>, p1: Seq<int>, a2: Seq<Seq<u32>>, k2: Seq<int>, p2: Seq<int>)
    requires
        keys_agree(a1, k1, p1, a2, k2, p2),
        sorted_keys(a1, k1, p1),
        sorted_keys(a2, k2, p2),
        a1.len() > 0,
        a2.len() > 0,
    ensures
        keys_agree(
            a1.subrange(1, a1.len() as int),
            k1.subrange(1, k1.len() as int),
            p1.subrange(1, p1.len() as int),
            a2.subrange(1, a2.len() as int),
            k2.subrange(1, k2.len() as int),
            p2.subrange(1, p2.len() as int),
        ),
{
    let (b1, q1, r1) = (a1.subrange(1, a1.len() as int), k1.subrange(1, k1.len() as int), p1.subrange(1, p1.len() as int));
    let (b2, q2, r2) = (a2.subrange(1, a2.len() as int), k2.subrange(1, k2.len() as int), p2.subrange(1, p2.len() as int));
    assert forall|i: int, j: int| 0 <= i < b1.len() && 0 <= j < b2.len() && #[trigger] b1[i] == #[trigger] b2[j] implies q1[i] == q2[j] && r1[i] == r2[j] by {
        assert(a1[i + 1] == a2[j + 1]);
    }
}

/// Two lists of names, each strictly sorted by keys that agree on equal names, with the same
/// names, are the same list.
pub proof fn lemma_sorted_same(a1: Seq<Seq<u32>>, k1: Seq<int>, p1: Seq<int>, a2: Seq<Seq<u32>>, k2: Seq<int>, p2: Seq<int>)
    requires
        sorted_keys(a1, k1, p1),
        sorted_keys(a2, k2, p2),
        keys_agree(a1, k1, p1, a2, k2, p2),
        covers(a1, a2),
        covers(a2, a1),
    ensures
        a1 == a2,
        k1 == k2,
        p1 == p2,
    decreases a1.len(),
{
    if a1.len() == 0 {
        if a2.len() > 0 {
            assert(a1.contains(a2[0]));
        }
        assert(a1 =~= a2 && k1 =~= k2 && p1 =~= p2);
    } else {
        lemma_sorted_head(a1, k1, p1, a2, k2, p2);
        lemma_covers_tail(a1, k1, p1, a2, k2, p2);
        assert(keys_agree(a2, k2, p2, a1, k1, p1));
        lemma_covers_tail(a2, k2, p2, a1, k1, p1);
        let n1 = a1.len() as int;
        let n2 = a2.len() as int;
        let (b1, q1, r1) = (a1.subrange(1, n1), k1.subrange(1, n1), p1.subrange(1, n1));
        let (b2, q2, r2) = (a2.subrange(1, n2), k2.subrange(1, n2), p2.subrange(1, n2));
        lemma_sorted_tail(a1, k1, p1);
        lemma_sorted_tail(a2, k2, p2);
        lemma_agree_tail(a1, k1, p1, a2, k2, p2);
        lemma_sorted_same(b1, q1, r1, b2, q2, r2);
        assert(a1 =~= seq![a1[0]] + b1);
        assert(a2 =~= seq![a2[0]] + b2);
        assert(k1 =~= seq![k1[0]] + q1);
        assert(k2 =~= seq![k2[0]] + q2);
        assert(p1 =~= seq![p1[0]] + r1);
        assert(p2 =~= seq![p2[0]] + r2);
    }
}

/// The body of `tree::tag_attributes`, for the witnesses `ps`, `ks`, `pos`.
pub open spec fn ta_body(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>) -> bool {
    let m = ((ps.len() - 1) / 2) as int;
    let specified = Seq::new(m as nat, |i: int| ps[1 + 2 * i]);
    &&& tag_parts_t()(tag, ps)
    &&& ps.len() >= 1
    &&& ps[0] == n
    &&& m <= ats.len()
    &&& forall|i: int| 0 <= i < m ==> specified_att(ctx, n, ps[1 + 2 * i], ps[2 + 2 * i], #[trigger] ats[i])
    &&& ks.len() == ats.len() - m && pos.len() == ats.len() - m
    &&& forall|i: int| 0 <= i < ks.len() ==> !specified.contains(#[trigger] ats[m + i].name)
    &&& forall|i: int| 0 <= i < ks.len() ==> #[trigger] defaulted_att(ctx, n, ats[m + i].name, ks[i], ats[m + i]) && default_at(
        ctx,
        n,
        ats[m + i].name,
        ks[i],
        pos[i],
    )
    &&& forall|a: Seq<u32>|
        has_default(ctx.sa, ctx.x0, n, a) && !specified.contains(a) ==> exists|i: int|
            0 <= i < ks.len() && #[trigger] ats[m + i].name == a
    &&& forall|i: int, j: int|
        0 <= i < j < ks.len() ==> #[trigger] ks[i] < #[trigger] ks[j] || (ks[i] == ks[j] && pos[i] < pos[j])
}

pub proof fn lemma_ta_witness(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>) -> (r: (Seq<Seq<u32>>, Seq<int>, Seq<int>))
    requires
        tag_attributes(ctx, tag, n, ats),
    ensures
        ta_body(ctx, tag, n, ats, r.0, r.1, r.2),
{
    let (ps, ks, pos) = choose|ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>|
        #![trigger tag_parts_t()(tag, ps), ks.len(), pos.len()]
        ta_body(ctx, tag, n, ats, ps, ks, pos);
    (ps, ks, pos)
}

/// A specified attribute has one value.
proof fn lemma_specified_unique(ctx: TreeCtx, n: Seq<u32>, a: Seq<u32>, v: Seq<u32>, at1: RawAttribute, at2: RawAttribute)
    requires
        specified_att(ctx, n, a, v, at1),
        specified_att(ctx, n, a, v, at2),
    ensures
        at1 == at2,
{
    let t1 = choose|t: Seq<u32>| #[trigger] att_type_of(ctx.sa, ctx.x0, n, a, t) && att_norm(ctx.x, t, v, at1.value);
    let t2 = choose|t: Seq<u32>| #[trigger] att_type_of(ctx.sa, ctx.x0, n, a, t) && att_norm(ctx.x, t, v, at2.value);
    lemma_att_type_unique(ctx.sa, ctx.x0, n, a, t1, t2);
    lemma_att_norm_unique(ctx.x, t1, v, at1.value, at2.value);
}

/// A defaulted attribute has one value.
proof fn lemma_defaulted_unique(ctx: TreeCtx, n: Seq<u32>, a: Seq<u32>, k: int, at1: RawAttribute, at2: RawAttribute)
    requires
        defaulted_att(ctx, n, a, k, at1),
        defaulted_att(ctx, n, a, k, at2),
    ensures
        at1 == at2,
{
    let (v1, t1) = choose|v: Seq<u32>, t: Seq<u32>|
        #![trigger att_default_of(ctx.sa, ctx.x0, n, a, k, v), att_type_of(ctx.sa, ctx.x0, n, a, t)]
        att_default_of(ctx.sa, ctx.x0, n, a, k, v) && att_type_of(ctx.sa, ctx.x0, n, a, t) && att_norm(dtd_roots(ctx.sa, ctx.x0)[k].0, t, v, at1.value);
    let (v2, t2) = choose|v: Seq<u32>, t: Seq<u32>|
        #![trigger att_default_of(ctx.sa, ctx.x0, n, a, k, v), att_type_of(ctx.sa, ctx.x0, n, a, t)]
        att_default_of(ctx.sa, ctx.x0, n, a, k, v) && att_type_of(ctx.sa, ctx.x0, n, a, t) && att_norm(dtd_roots(ctx.sa, ctx.x0)[k].0, t, v, at2.value);
    lemma_att_type_unique(ctx.sa, ctx.x0, n, a, t1, t2);
    lemma_default_of_unique(ctx.sa, ctx.x0, n, a, k, v1, k, v2);
    lemma_att_norm_unique(dtd_roots(ctx.sa, ctx.x0)[k].0, t1, v1, at1.value, at2.value);
}

/// The names of the defaulted attributes.
pub open spec fn dnames(ats: Seq<RawAttribute>, m: int) -> Seq<Seq<u32>> {
    Seq::new((ats.len() - m) as nat, |i: int| ats[m + i].name)
}

proof fn lemma_dnames_sorted(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>)
    requires
        ta_body(ctx, tag, n, ats, ps, ks, pos),
    ensures
        sorted_keys(dnames(ats, (ps.len() - 1) / 2), ks, pos),
{
    let m = (ps.len() - 1) / 2;
    assert forall|i: int, j: int| 0 <= i < j < ks.len() implies key_lt(#[trigger] ks[i], pos[i], #[trigger] ks[j], pos[j]) by {}
}

proof fn lemma_dnames_agree(
    ctx: TreeCtx,
    tag: Seq<u32>,
    n: Seq<u32>,
    ats1: Seq<RawAttribute>,
    ks1: Seq<int>,
    pos1: Seq<int>,
    ats2: Seq<RawAttribute>,
    ks2: Seq<int>,
    pos2: Seq<int>,
    ps: Seq<Seq<u32>>,
)
    requires
        ta_body(ctx, tag, n, ats1, ps, ks1, pos1),
        ta_body(ctx, tag, n, ats2, ps, ks2, pos2),
    ensures
        keys_agree(dnames(ats1, (ps.len() - 1) / 2), ks1, pos1, dnames(ats2, (ps.len() - 1) / 2), ks2, pos2),
        covers(dnames(ats1, (ps.len() - 1) / 2), dnames(ats2, (ps.len() - 1) / 2)),
{
    let m = (ps.len() - 1) / 2;
    let specified = Seq::new(m as nat, |i: int| ps[1 + 2 * i]);
    let (a1, a2) = (dnames(ats1, m), dnames(ats2, m));
    assert forall|i: int, j: int| 0 <= i < a1.len() && 0 <= j < a2.len() && #[trigger] a1[i] == #[trigger] a2[j] implies ks1[i] == ks2[j] && pos1[i] == pos2[j] by {
        assert(defaulted_att(ctx, n, ats1[m + i].name, ks1[i], ats1[m + i]));
        assert(defaulted_att(ctx, n, ats2[m + j].name, ks2[j], ats2[m + j]));
        lemma_default_at_unique(ctx, n, a1[i], ks1[i], pos1[i], ks2[j], pos2[j]);
    }
    assert forall|i: int| 0 <= i < a1.len() implies a2.contains(#[trigger] a1[i]) by {
        let at = ats1[m + i];
        assert(defaulted_att(ctx, n, at.name, ks1[i], at));
        let v = choose|v: Seq<u32>, t: Seq<u32>|
            #![trigger att_default_of(ctx.sa, ctx.x0, n, at.name, ks1[i], v), att_type_of(ctx.sa, ctx.x0, n, at.name, t)]
            att_default_of(ctx.sa, ctx.x0, n, at.name, ks1[i], v) && att_type_of(ctx.sa, ctx.x0, n, at.name, t) && att_norm(dtd_roots(ctx.sa, ctx.x0)[ks1[i]].0, t, v, at.value);
        assert(has_default(ctx.sa, ctx.x0, n, at.name));
        assert(!specified.contains(ats1[m + i].name));
        let j = choose|j: int| 0 <= j < ks2.len() && #[trigger] ats2[m + j].name == at.name;
        assert(a2[j] == a1[i]);
    }
}

/// An element's start tag gives it one type and one list of attributes.
#[verifier::spinoff_prover]
pub proof fn lemma_tag_attributes_unique(ctx: TreeCtx, tag: Seq<u32>, n1: Seq<u32>, ats1: Seq<RawAttribute>, n2: Seq<u32>, ats2: Seq<RawAttribute>)
    requires
        tag_attributes(ctx, tag, n1, ats1),
        tag_attributes(ctx, tag, n2, ats2),
    ensures
        n1 == n2,
        ats1 == ats2,
{
    let (ps, ks1, pos1) = lemma_ta_witness(ctx, tag, n1, ats1);
    let (ps2, ks2, pos2) = lemma_ta_witness(ctx, tag, n2, ats2);
    lemma_tag_parts_unique(tag, ps, ps2);
    let n = n1;
    let m = (ps.len() - 1) / 2;
    lemma_dnames_sorted(ctx, tag, n, ats1, ps, ks1, pos1);
    lemma_dnames_sorted(ctx, tag, n, ats2, ps, ks2, pos2);
    lemma_dnames_agree(ctx, tag, n, ats1, ks1, pos1, ats2, ks2, pos2, ps);
    lemma_dnames_agree(ctx, tag, n, ats2, ks2, pos2, ats1, ks1, pos1, ps);
    lemma_sorted_same(dnames(ats1, m), ks1, pos1, dnames(ats2, m), ks2, pos2);
    assert(ats1.len() == ats2.len()) by {
        assert(dnames(ats1, m).len() == dnames(ats2, m).len());
    }
    assert forall|i: int| 0 <= i < ats1.len() implies ats1[i] == ats2[i] by {
        if i < m {
            lemma_specified_unique(ctx, n, ps[1 + 2 * i], ps[2 + 2 * i], ats1[i], ats2[i]);
        } else {
            let j = i - m;
            assert(dnames(ats1, m)[j] == dnames(ats2, m)[j]);
            assert(defaulted_att(ctx, n, ats1[m + j].name, ks1[j], ats1[m + j]));
            assert(defaulted_att(ctx, n, ats2[m + j].name, ks2[j], ats2[m + j]));
            lemma_defaulted_unique(ctx, n, ats1[i].name, ks1[j], ats1[i], ats2[i]);
        }
    }
    assert(ats1 =~= ats2);
}

// --- With a fuel bound -----------------------------------------------------------------------------

/// `specified_att`, with values normalized within the fuel bound `f` (`att_norm_l`).
pub open spec fn specified_att_l(ctx: TreeCtx, f: nat, n: Seq<u32>, a: Seq<u32>, v: Seq<u32>, at: RawAttribute) -> bool {
    &&& at.name == a
    &&& at.specified
    &&& exists|t: Seq<u32>| #[trigger] att_type_of(ctx.sa, ctx.x0, n, a, t) && att_norm_l(ctx.x, f, t, v, at.value)
}

/// `defaulted_att`, with values normalized within the fuel bound `f` (`att_norm_l`).
pub open spec fn defaulted_att_l(ctx: TreeCtx, f: nat, n: Seq<u32>, a: Seq<u32>, k: int, at: RawAttribute) -> bool {
    &&& at.name == a
    &&& !at.specified
    &&& exists|v: Seq<u32>, t: Seq<u32>|
        #![trigger att_default_of(ctx.sa, ctx.x0, n, a, k, v), att_type_of(ctx.sa, ctx.x0, n, a, t)]
        att_default_of(ctx.sa, ctx.x0, n, a, k, v) && att_type_of(ctx.sa, ctx.x0, n, a, t) && att_norm_l(
            dtd_roots(ctx.sa, ctx.x0)[k].0,
            f,
            t,
            v,
            at.value,
        )
}

/// `ta_body`, with values normalized within the fuel bound `f`.
pub open spec fn ta_body_l(
    ctx: TreeCtx,
    f: nat,
    tag: Seq<u32>,
    n: Seq<u32>,
    ats: Seq<RawAttribute>,
    ps: Seq<Seq<u32>>,
    ks: Seq<int>,
    pos: Seq<int>,
) -> bool {
    let m = ((ps.len() - 1) / 2) as int;
    let specified = Seq::new(m as nat, |i: int| ps[1 + 2 * i]);
    &&& tag_parts_t()(tag, ps)
    &&& ps.len() >= 1
    &&& ps[0] == n
    &&& m <= ats.len()
    &&& forall|i: int| 0 <= i < m ==> specified_att_l(ctx, f, n, ps[1 + 2 * i], ps[2 + 2 * i], #[trigger] ats[i])
    &&& ks.len() == ats.len() - m && pos.len() == ats.len() - m
    &&& forall|i: int| 0 <= i < ks.len() ==> !specified.contains(#[trigger] ats[m + i].name)
    &&& forall|i: int| 0 <= i < ks.len() ==> #[trigger] defaulted_att_l(ctx, f, n, ats[m + i].name, ks[i], ats[m + i]) && default_at(
        ctx,
        n,
        ats[m + i].name,
        ks[i],
        pos[i],
    )
    &&& forall|a: Seq<u32>|
        has_default(ctx.sa, ctx.x0, n, a) && !specified.contains(a) ==> exists|i: int|
            0 <= i < ks.len() && #[trigger] ats[m + i].name == a
    &&& forall|i: int, j: int|
        0 <= i < j < ks.len() ==> #[trigger] ks[i] < #[trigger] ks[j] || (ks[i] == ks[j] && pos[i] < pos[j])
}

/// `tree::tag_attributes`, with values normalized within the fuel bound `f`.
pub open spec fn tag_attributes_l(ctx: TreeCtx, f: nat, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>) -> bool {
    exists|ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>|
        #![trigger tag_parts_t()(tag, ps), ks.len(), pos.len()]
        ta_body_l(ctx, f, tag, n, ats, ps, ks, pos)
}

/// Attributes within a fuel bound are attributes.
pub proof fn lemma_ta_body_l_sub(
    ctx: TreeCtx,
    f: nat,
    tag: Seq<u32>,
    n: Seq<u32>,
    ats: Seq<RawAttribute>,
    ps: Seq<Seq<u32>>,
    ks: Seq<int>,
    pos: Seq<int>,
)
    requires
        ta_body_l(ctx, f, tag, n, ats, ps, ks, pos),
    ensures
        ta_body(ctx, tag, n, ats, ps, ks, pos),
        tag_attributes(ctx, tag, n, ats),
{
    let m = (ps.len() - 1) / 2;
    assert forall|i: int| 0 <= i < m implies specified_att(ctx, n, ps[1 + 2 * i], ps[2 + 2 * i], #[trigger] ats[i]) by {
        assert(specified_att_l(ctx, f, n, ps[1 + 2 * i], ps[2 + 2 * i], ats[i]));
        let t = choose|t: Seq<u32>| #[trigger] att_type_of(ctx.sa, ctx.x0, n, ps[1 + 2 * i], t) && att_norm_l(ctx.x, f, t, ps[2 + 2 * i], ats[i].value);
        lemma_att_norm_l_sub(ctx.x, f, t, ps[2 + 2 * i], ats[i].value);
    }
    assert forall|i: int| 0 <= i < ks.len() implies #[trigger] defaulted_att(ctx, n, ats[m + i].name, ks[i], ats[m + i]) by {
        assert(defaulted_att_l(ctx, f, n, ats[m + i].name, ks[i], ats[m + i]));
        let a = ats[m + i].name;
        let (v, t) = choose|v: Seq<u32>, t: Seq<u32>|
            #![trigger att_default_of(ctx.sa, ctx.x0, n, a, ks[i], v), att_type_of(ctx.sa, ctx.x0, n, a, t)]
            att_default_of(ctx.sa, ctx.x0, n, a, ks[i], v) && att_type_of(ctx.sa, ctx.x0, n, a, t) && att_norm_l(
                dtd_roots(ctx.sa, ctx.x0)[ks[i]].0,
                f,
                t,
                v,
                ats[m + i].value,
            );
        lemma_att_norm_l_sub(dtd_roots(ctx.sa, ctx.x0)[ks[i]].0, f, t, v, ats[m + i].value);
    }
    assert forall|i: int| 0 <= i < ks.len() implies #[trigger] defaulted_att(ctx, n, ats[m + i].name, ks[i], ats[m + i]) && default_at(
        ctx,
        n,
        ats[m + i].name,
        ks[i],
        pos[i],
    ) by {
        assert(defaulted_att_l(ctx, f, n, ats[m + i].name, ks[i], ats[m + i]));
    }
    assert(ta_body(ctx, tag, n, ats, ps, ks, pos));
}

/// An attribute with a default has its binding definition somewhere.
pub proof fn lemma_has_default_at(ctx: TreeCtx, n: Seq<u32>, a: Seq<u32>, k: int, v: Seq<u32>) -> (p: int)
    requires
        att_default_of(ctx.sa, ctx.x0, n, a, k, v),
    ensures
        default_at(ctx, n, a, k, p),
{
    hide(dtd_roots);
    hide(default_at);
    hide(att_default_of);
    reveal(att_default_of);
    let d = dtd_roots(ctx.sa, ctx.x0)[k].3;
    let (p, e, t) = lemma_default_positions(d, n, a, v);
    lemma_default_at_intro(ctx, n, a, k, p, e, v);
    p
}

/// An executable attribute: name, value, specified.
pub type AttX = (Vec<u32>, Vec<u32>, bool);

/// The attribute an `AttX` stands for.
pub open spec fn attx(a: AttX) -> RawAttribute {
    RawAttribute { name: a.0@, value: a.1@, specified: a.2 }
}

/// The attributes `AttX`s stand for.
pub open spec fn attxs(v: Seq<AttX>) -> Seq<RawAttribute> {
    v.map_values(|a: AttX| attx(a))
}

/// The names a tag with parts `ps` specifies.
pub open spec fn specified_names(ps: Seq<Seq<u32>>) -> Seq<Seq<u32>> {
    Seq::new(((ps.len() - 1) / 2) as nat, |i: int| ps[1 + 2 * i])
}

/// Executable: the tag with parts `parts` specifies the attribute `a`.
pub(crate) fn is_specified(parts: &[Vec<u32>], a: &[u32]) -> (r: bool)
    requires
        parts@.len() >= 1,
    ensures
        r == specified_names(vv(parts@)).contains(a@),
{
    let ghost sp = specified_names(vv(parts@));
    let l = parts.len();
    let m = (l - 1) / 2;
    let mut i: usize = 0;
    while i < m
        invariant
            l == parts@.len(),
            m == sp.len(),
            m == (parts@.len() - 1) / 2,
            sp == specified_names(vv(parts@)),
            i <= m,
            forall|j: int| 0 <= j < i ==> sp[j] != a@,
        decreases m - i,
    {
        proof {
            assert(2 + 2 * i < parts@.len()) by (nonlinear_arith)
                requires
                    i < m,
                    m == (parts@.len() - 1) / 2,
            ;
        }
        if seq_eq(parts[1 + 2 * i].as_slice(), a) {
            proof {
                assert(sp[i as int] == vv(parts@)[1 + 2 * i]);
            }
            return true;
        }
        proof {
            assert(sp[i as int] == vv(parts@)[1 + 2 * i]);
        }
        i += 1;
    }
    false
}

/// The `i`th attribute a tag with parts `ps` specifies has no value within the fuel bound `f`.
pub open spec fn no_specified(ctx: TreeCtx, f: nat, ps: Seq<Seq<u32>>, i: int) -> bool {
    forall|at: RawAttribute| !#[trigger] specified_att_l(ctx, f, ps[0], ps[1 + 2 * i], ps[2 + 2 * i], at)
}

/// Executable: the specified attributes of a tag with parts `parts`, their values normalized
/// within the fuel bound `f`; `None` when one has no such value.
#[allow(clippy::too_many_arguments, unused_variables)] // `sa`, `x0`, `x`: the contract's
fn specified_of(
    sa: bool,
    x0: &[u32],
    roots: &[RootX],
    x: &[u32],
    c: &NormCtx,
    parts: &[Vec<u32>],
    f: usize,
    Ghost(ctx): Ghost<TreeCtx>,
) -> (res: Option<Vec<AttX>>)
    requires
        ctx.sa == sa,
        ctx.x0 == x0@,
        ctx.x == x@,
        roots_match(sa, x0@, roots@),
        ctx_ok(x@, *c),
        parts@.len() >= 1,
    ensures
        ({
            let ps = vv(parts@);
            let m = (ps.len() - 1) / 2;
            match res {
                Some(v) => v@.len() == m && forall|i: int|
                    0 <= i < m ==> specified_att_l(ctx, f as nat, ps[0], ps[1 + 2 * i], ps[2 + 2 * i], #[trigger] attx(v@[i])),
                None => exists|i: int| 0 <= i < m && #[trigger] no_specified(ctx, f as nat, ps, i),
            }
        }),
{
    let ghost ps = vv(parts@);
    let l = parts.len();
    let m = (l - 1) / 2;
    let n = parts[0].as_slice();
    proof {
        assert(n@ == ps[0]);
    }
    let mut out: Vec<AttX> = Vec::new();
    let mut i: usize = 0;
    while i < m
        invariant
            ctx.sa == sa,
            ctx.x0 == x0@,
            ctx.x == x@,
            roots_match(sa, x0@, roots@),
            ctx_ok(x@, *c),
            ps == vv(parts@),
            ps.len() == parts@.len(),
            l == parts@.len(),
            m == (ps.len() - 1) / 2,
            n@ == ps[0],
            i <= m,
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> specified_att_l(ctx, f as nat, ps[0], ps[1 + 2 * j], ps[2 + 2 * j], #[trigger] attx(out@[j])),
        decreases m - i,
    {
        proof {
            assert(2 + 2 * i < parts@.len()) by (nonlinear_arith)
                requires
                    i < m,
                    m == (parts@.len() - 1) / 2,
            ;
        }
        let a = parts[1 + 2 * i].as_slice();
        let v = parts[2 + 2 * i].as_slice();
        proof {
            assert(a@ == ps[1 + 2 * i]);
            assert(v@ == ps[2 + 2 * i]);
        }
        let t = att_type_of_roots(Ghost(sa), Ghost(x0@), roots, n, a);
        match att_norm_of(c, Ghost(x@), t.as_slice(), v, f) {
            Some(o) => {
                let ghost o0 = out@;
                let at = (copy_slice(a), o, true);
                proof {
                    assert(att_type_of(sa, x0@, n@, a@, t@));
                    assert(att_norm_l(x@, f as nat, t@, v@, at.1@));
                    assert(specified_att_l(ctx, f as nat, ps[0], ps[1 + 2 * i], ps[2 + 2 * i], attx(at)));
                }
                out.push(at);
                proof {
                    assert forall|j: int| 0 <= j < i + 1 implies specified_att_l(ctx, f as nat, ps[0], ps[1 + 2 * j], ps[2 + 2 * j], #[trigger] attx(out@[j])) by {
                        if j < i {
                            assert(out@[j] == o0[j]);
                        }
                    }
                }
            },
            None => {
                proof {
                    assert forall|at: RawAttribute| !#[trigger] specified_att_l(ctx, f as nat, ps[0], ps[1 + 2 * i], ps[2 + 2 * i], at) by {
                        if specified_att_l(ctx, f as nat, ps[0], ps[1 + 2 * i], ps[2 + 2 * i], at) {
                            let t2 = choose|t2: Seq<u32>| #[trigger] att_type_of(sa, x0@, n@, a@, t2) && att_norm_l(x@, f as nat, t2, v@, at.value);
                            assert(t2 == t@);
                            assert(att_norm_l(x@, f as nat, t@, v@, at.value));
                        }
                    }
                    assert(no_specified(ctx, f as nat, ps, i as int));
                }
                return None;
            },
        }
        i += 1;
    }
    Some(out)
}

/// The defaulted attributes `ds` of an element of type `n` whose tag specifies the names `sp`,
/// within the fuel bound `f`, their binding definitions at `ks` and `pos`: the tail of `ta_body_l`.
pub open spec fn dbody(ctx: TreeCtx, f: nat, n: Seq<u32>, sp: Seq<Seq<u32>>, ds: Seq<RawAttribute>, ks: Seq<int>, pos: Seq<int>) -> bool {
    &&& ks.len() == ds.len() && pos.len() == ds.len()
    &&& forall|i: int| 0 <= i < ds.len() ==> !sp.contains(#[trigger] ds[i].name)
    &&& forall|i: int| 0 <= i < ds.len() ==> #[trigger] defaulted_att_l(ctx, f, n, ds[i].name, ks[i], ds[i]) && default_at(
        ctx,
        n,
        ds[i].name,
        ks[i],
        pos[i],
    )
    &&& forall|a: Seq<u32>| has_default(ctx.sa, ctx.x0, n, a) && !sp.contains(a) ==> exists|i: int| 0 <= i < ds.len() && #[trigger] ds[i].name == a
    &&& forall|i: int, j: int| 0 <= i < j < ds.len() ==> key_lt(#[trigger] ks[i], pos[i], #[trigger] ks[j], pos[j])
}

/// The attribute `a` of an element of type `n` has no defaulted value from the `k`th
/// `AttlistDecl` within the fuel bound `f`.
pub open spec fn no_defaulted(ctx: TreeCtx, f: nat, n: Seq<u32>, a: Seq<u32>, k: int) -> bool {
    forall|at: RawAttribute| !#[trigger] defaulted_att_l(ctx, f, n, a, k, at)
}

/// A binding definition is in one of the `AttlistDecl`s read.
pub(crate) proof fn lemma_default_at_bound(ctx: TreeCtx, n: Seq<u32>, a: Seq<u32>, k: int, p: int)
    requires
        default_at(ctx, n, a, k, p),
    ensures
        0 <= k < dtd_roots(ctx.sa, ctx.x0).len(),
{
    hide(dtd_roots);
    let (v, t, e) = lemma_default_at_parts(ctx, n, a, k, p);
}

/// Executable: the defaulted attributes of an element of type `parts[0]` whose tag has the parts
/// `parts`, their values normalized within the fuel bound `f`; `None` when one has no such value.
fn defaulted_of(sa: bool, x0: &[u32], o: &[u32], roots: &[RootX], parts: &[Vec<u32>], f: usize, Ghost(ctx): Ghost<TreeCtx>) -> (res: Option<Vec<AttX>>)
    requires
        ctx.sa == sa,
        ctx.x0 == x0@,
        parts@.len() >= 1,
        roots_full(sa, x0@, o@, roots@),
    ensures
        ({
            let ps = vv(parts@);
            let sp = specified_names(ps);
            match res {
                Some(v) => exists|ks: Seq<int>, pos: Seq<int>| #[trigger] dbody(ctx, f as nat, ps[0], sp, attxs(v@), ks, pos),
                None => exists|a: Seq<u32>, k: int, v: Seq<u32>|
                    #[trigger] att_default_of(sa, x0@, ps[0], a, k, v) && !sp.contains(a) && no_defaulted(ctx, f as nat, ps[0], a, k),
            }
        }),
{
    hide(dtd_roots);
    hide(default_at);
    hide(att_default_of);
    hide(crate::params::dtd_read);
    let ghost ps = vv(parts@);
    let ghost sp = specified_names(ps);
    let n = parts[0].as_slice();
    proof {
        assert(n@ == ps[0]);
    }
    proof {
        assert(roots_match(sa, x0@, roots@));
    }
    let defs = defaults_for_roots(sa, x0, n, roots, Ghost(ctx));
    let ghost rs = dtd_roots(sa, x0@);
    proof {
        assert(roots@.len() == rs.len());
        assert forall|i: int| 0 <= i < rs.len() implies #[trigger] roots@[i].0 <= o@.len() && rs[i].0 == o@.subrange(0, roots@[i].0 as int) by {}
        assert forall|q: int| 0 <= q < defs@.len() implies #[trigger] defs@[q].1 < rs.len() by {
            lemma_default_at_bound(ctx, n@, defs@[q].0@, defs@[q].1 as int, defs@[q].2 as int);
        }
    }
    let mut out: Vec<AttX> = Vec::new();
    let ghost mut ks: Seq<int> = Seq::empty();
    let ghost mut pos: Seq<int> = Seq::empty();
    let mut q: usize = 0;
    while q < defs.len()
        invariant
            ctx.sa == sa,
            ctx.x0 == x0@,
            ps == vv(parts@),
            parts@.len() >= 1,
            sp == specified_names(ps),
            n@ == ps[0],
            roots_match(sa, x0@, roots@),
            rs == dtd_roots(sa, x0@),
            roots@.len() == rs.len(),
            q <= defs@.len(),
            forall|i: int| 0 <= i < rs.len() ==> #[trigger] roots@[i].0 <= o@.len() && rs[i].0 == o@.subrange(0, roots@[i].0 as int),
            forall|i: int| 0 <= i < defs@.len() ==> #[trigger] defs@[i].1 < rs.len(),
            forall|i: int|
                0 <= i < defs@.len() ==> #[trigger] default_at(ctx, n@, defs@[i].0@, defs@[i].1 as int, defs@[i].2 as int) && att_default_of(
                    sa,
                    x0@,
                    n@,
                    defs@[i].0@,
                    defs@[i].1 as int,
                    defs@[i].3@,
                ),
            forall|a: Seq<u32>, k: int, p: int|
                #[trigger] default_at(ctx, n@, a, k, p) ==> exists|i: int|
                    0 <= i < defs@.len() && defs@[i].0@ == a && defs@[i].1 == k && defs@[i].2 == p,
            forall|i: int, j: int|
                0 <= i < j < defs@.len() ==> key_lt(defs@[i].1 as int, defs@[i].2 as int, defs@[j].1 as int, defs@[j].2 as int),
            ks.len() == out@.len() && pos.len() == out@.len(),
            forall|i: int| 0 <= i < out@.len() ==> !sp.contains(#[trigger] attx(out@[i]).name),
            forall|i: int|
                0 <= i < out@.len() ==> #[trigger] defaulted_att_l(ctx, f as nat, n@, attx(out@[i]).name, ks[i], attx(out@[i])) && default_at(
                    ctx,
                    n@,
                    attx(out@[i]).name,
                    ks[i],
                    pos[i],
                ),
            forall|i: int, j: int| 0 <= i < j < out@.len() ==> key_lt(#[trigger] ks[i], pos[i], #[trigger] ks[j], pos[j]),
            forall|i: int, j: int|
                0 <= i < out@.len() && q <= j < defs@.len() ==> key_lt(#[trigger] ks[i], pos[i], #[trigger] defs@[j].1 as int, defs@[j].2 as int),
            forall|j: int|
                0 <= j < q && !sp.contains(#[trigger] defs@[j].0@) ==> exists|i: int| 0 <= i < out@.len() && attx(out@[i]).name == defs@[j].0@,
        decreases defs@.len() - q,
    {
        let a = defs[q].0.as_slice();
        let k = defs[q].1;
        let ghost p = defs@[q as int].2 as int;
        if is_specified(parts, a) {
            proof {
                assert forall|i: int, j: int| 0 <= i < out@.len() && q + 1 <= j < defs@.len() implies key_lt(
                    #[trigger] ks[i],
                    pos[i],
                    #[trigger] defs@[j].1 as int,
                    defs@[j].2 as int,
                ) by {}
            }
            q += 1;
            continue;
        }
        let t = att_type_of_roots(Ghost(sa), Ghost(x0@), roots, n, a);
        proof {
            assert(defs@[q as int].1 < rs.len());
            assert(roots@[k as int].0 <= o@.len());
        }
        let pre = slice_subrange(o, 0, roots[k].0);
        let v = defs[q].3.as_slice();
        proof {
            assert(pre@ == rs[k as int].0);
            assert(default_at(ctx, n@, a@, k as int, p));
            assert(att_default_of(sa, x0@, n@, a@, k as int, v@));
        }
        match att_norm_in(pre, t.as_slice(), v, f) {
            Some(val) => {
                let ghost o0 = out@;
                let at = (copy_slice(a), val, false);
                proof {
                    assert(att_type_of(sa, x0@, n@, a@, t@));
                    assert(att_norm_l(rs[k as int].0, f as nat, t@, v@, at.1@));
                    assert(defaulted_att_l(ctx, f as nat, n@, a@, k as int, attx(at)));
                }
                out.push(at);
                proof {
                    ks = ks.push(k as int);
                    pos = pos.push(p);
                    assert forall|i: int| 0 <= i < out@.len() implies !sp.contains(#[trigger] attx(out@[i]).name) && #[trigger] defaulted_att_l(
                        ctx,
                        f as nat,
                        n@,
                        attx(out@[i]).name,
                        ks[i],
                        attx(out@[i]),
                    ) && default_at(ctx, n@, attx(out@[i]).name, ks[i], pos[i]) by {
                        if i < o0.len() {
                            assert(out@[i] == o0[i]);
                            assert(!sp.contains(attx(o0[i]).name));
                            assert(defaulted_att_l(ctx, f as nat, n@, attx(o0[i]).name, ks[i], attx(o0[i])));
                        }
                    }
                    assert forall|i: int, j: int| 0 <= i < j < out@.len() implies key_lt(#[trigger] ks[i], pos[i], #[trigger] ks[j], pos[j]) by {
                        if j == o0.len() {
                            assert(key_lt(ks[i], pos[i], defs@[q as int].1 as int, defs@[q as int].2 as int));
                        }
                    }
                    assert forall|i: int, j: int| 0 <= i < out@.len() && q + 1 <= j < defs@.len() implies key_lt(
                        #[trigger] ks[i],
                        pos[i],
                        #[trigger] defs@[j].1 as int,
                        defs@[j].2 as int,
                    ) by {
                        if i == o0.len() {
                            assert(key_lt(defs@[q as int].1 as int, defs@[q as int].2 as int, defs@[j].1 as int, defs@[j].2 as int));
                        }
                    }
                    assert forall|j: int| 0 <= j < q + 1 && !sp.contains(#[trigger] defs@[j].0@) implies exists|i: int|
                        0 <= i < out@.len() && attx(out@[i]).name == defs@[j].0@ by {
                        if j == q {
                            assert(attx(out@[o0.len() as int]).name == defs@[j].0@);
                        } else {
                            let i = choose|i: int| 0 <= i < o0.len() && attx(o0[i]).name == defs@[j].0@;
                            assert(out@[i] == o0[i]);
                        }
                    }
                }
            },
            None => {
                proof {
                    assert forall|at: RawAttribute| !#[trigger] defaulted_att_l(ctx, f as nat, n@, a@, k as int, at) by {
                        if defaulted_att_l(ctx, f as nat, n@, a@, k as int, at) {
                            let (v2, t2) = choose|v2: Seq<u32>, t2: Seq<u32>|
                                #![trigger att_default_of(sa, x0@, n@, a@, k as int, v2), att_type_of(sa, x0@, n@, a@, t2)]
                                att_default_of(sa, x0@, n@, a@, k as int, v2) && att_type_of(sa, x0@, n@, a@, t2) && att_norm_l(
                                    rs[k as int].0,
                                    f as nat,
                                    t2,
                                    v2,
                                    at.value,
                                );
                            lemma_default_of_unique(sa, x0@, n@, a@, k as int, v2, k as int, v@);
                            assert(t2 == t@);
                            assert(att_norm_l(pre@, f as nat, t@, v@, at.value));
                        }
                    }
                    assert(no_defaulted(ctx, f as nat, ps[0], a@, k as int));
                    assert(att_default_of(sa, x0@, ps[0], a@, k as int, v@));
                }
                return None;
            },
        }
        q += 1;
    }
    proof {
        let ds = attxs(out@);
        assert forall|a: Seq<u32>| has_default(ctx.sa, ctx.x0, n@, a) && !sp.contains(a) implies exists|i: int|
            0 <= i < ds.len() && #[trigger] ds[i].name == a by {
            let (k, v) = choose|k: int, v: Seq<u32>| #[trigger] att_default_of(sa, x0@, n@, a, k, v);
            let p = lemma_has_default_at(ctx, n@, a, k, v);
            let j = choose|j: int| 0 <= j < defs@.len() && defs@[j].0@ == a && defs@[j].1 == k && defs@[j].2 == p;
            assert(!sp.contains(defs@[j].0@));
            let i = choose|i: int| 0 <= i < out@.len() && attx(out@[i]).name == defs@[j].0@;
            assert(ds[i] == attx(out@[i]));
        }
        assert forall|i: int| 0 <= i < ds.len() implies !sp.contains(#[trigger] ds[i].name) && #[trigger] defaulted_att_l(
            ctx,
            f as nat,
            n@,
            ds[i].name,
            ks[i],
            ds[i],
        ) && default_at(ctx, n@, ds[i].name, ks[i], pos[i]) by {
            assert(ds[i] == attx(out@[i]));
            assert(!sp.contains(attx(out@[i]).name));
            assert(defaulted_att_l(ctx, f as nat, n@, attx(out@[i]).name, ks[i], attx(out@[i])));
        }
        assert(dbody(ctx, f as nat, ps[0], sp, ds, ks, pos));
    }
    let ghost ov = out@;
    let res = Some(out);
    proof {
        assert(res.unwrap()@ == ov);
        assert(dbody(ctx, f as nat, ps[0], sp, attxs(res.unwrap()@), ks, pos));
    }
    res
}

/// The specified attributes, then the defaulted ones, are the attributes of the tag.
proof fn lemma_ta_assemble(
    ctx: TreeCtx,
    f: nat,
    tag: Seq<u32>,
    ps: Seq<Seq<u32>>,
    sv: Seq<RawAttribute>,
    ds: Seq<RawAttribute>,
    ks: Seq<int>,
    pos: Seq<int>,
)
    requires
        tag_parts_t()(tag, ps),
        ps.len() >= 1,
        sv.len() == (ps.len() - 1) / 2,
        forall|i: int| 0 <= i < sv.len() ==> specified_att_l(ctx, f, ps[0], ps[1 + 2 * i], ps[2 + 2 * i], #[trigger] sv[i]),
        dbody(ctx, f, ps[0], specified_names(ps), ds, ks, pos),
    ensures
        ta_body_l(ctx, f, tag, ps[0], sv + ds, ps, ks, pos),
{
    hide(defaulted_att_l);
    hide(specified_att_l);
    hide(default_at);
    hide(has_default);
    hide(tag_parts_t);
    let m = (ps.len() - 1) / 2;
    let ats = sv + ds;
    let sp = specified_names(ps);
    assert(sp == Seq::new(m as nat, |i: int| ps[1 + 2 * i]));
    assert forall|i: int| 0 <= i < m implies specified_att_l(ctx, f, ps[0], ps[1 + 2 * i], ps[2 + 2 * i], #[trigger] ats[i]) by {
        assert(ats[i] == sv[i]);
    }
    assert forall|i: int| 0 <= i < ks.len() implies !sp.contains(#[trigger] ats[m + i].name) by {
        assert(ats[m + i] == ds[i]);
    }
    assert forall|i: int| 0 <= i < ks.len() implies #[trigger] defaulted_att_l(ctx, f, ps[0], ats[m + i].name, ks[i], ats[m + i]) && default_at(
        ctx,
        ps[0],
        ats[m + i].name,
        ks[i],
        pos[i],
    ) by {
        assert(ats[m + i] == ds[i]);
        assert(defaulted_att_l(ctx, f, ps[0], ds[i].name, ks[i], ds[i]));
    }
    assert forall|a: Seq<u32>| has_default(ctx.sa, ctx.x0, ps[0], a) && !sp.contains(a) implies exists|i: int|
        0 <= i < ks.len() && #[trigger] ats[m + i].name == a by {
        let i = choose|i: int| 0 <= i < ds.len() && #[trigger] ds[i].name == a;
        assert(ats[m + i] == ds[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < ks.len() implies #[trigger] ks[i] < #[trigger] ks[j] || (ks[i] == ks[j] && pos[i] < pos[j]) by {
        assert(key_lt(ks[i], pos[i], ks[j], pos[j]));
    }
}

/// A tag's parts start with its element type.
proof fn lemma_parts_nonempty(tag: Seq<u32>, ps: Seq<Seq<u32>>)
    requires
        tag_parts_t()(tag, ps),
    ensures
        ps.len() >= 1,
{
    crate::interp::tags::lemma_shape();
    let lt = t_lang(lit(str("<")), nothing::<Seq<u32>>());
    let rest = t_cat(t_lang(p_name_grammar(), crate::interp::tags::one()), t_cat(t_star(crate::interp::tags::att_piece()), crate::interp::tags::tag_end()));
    let (i, j) = choose|i: int, j: int|
        0 <= i <= tag.len() && 0 <= j <= ps.len() && lt(tag.subrange(0, i), ps.subrange(0, j)) && rest(
            tag.subrange(i, tag.len() as int),
            ps.subrange(j, ps.len() as int),
        );
    let t2 = tag.subrange(i, tag.len() as int);
    let o2 = ps.subrange(j, ps.len() as int);
    let nm = t_lang(p_name_grammar(), crate::interp::tags::one());
    let (i2, j2) = choose|i2: int, j2: int|
        0 <= i2 <= t2.len() && 0 <= j2 <= o2.len() && nm(t2.subrange(0, i2), o2.subrange(0, j2)) && t_cat(
            t_star(crate::interp::tags::att_piece()),
            crate::interp::tags::tag_end(),
        )(t2.subrange(i2, t2.len() as int), o2.subrange(j2, o2.len() as int));
    assert(o2.subrange(0, j2).len() == 1);
}

/// Attributes of a tag within a fuel bound have the tag's parts.
proof fn lemma_ta_l_parts(ctx: TreeCtx, f: nat, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>) -> (r: (Seq<Seq<u32>>, Seq<int>, Seq<int>))
    requires
        tag_attributes_l(ctx, f, tag, n, ats),
    ensures
        ta_body_l(ctx, f, tag, n, ats, r.0, r.1, r.2),
        tag_parts_t()(tag, r.0),
{
    let (ps, ks, pos) = choose|ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>|
        #![trigger tag_parts_t()(tag, ps), ks.len(), pos.len()]
        ta_body_l(ctx, f, tag, n, ats, ps, ks, pos);
    (ps, ks, pos)
}

/// A specified attribute without a value leaves the tag without attributes.
proof fn lemma_ta_no_spec(ctx: TreeCtx, f: nat, tag: Seq<u32>, ps: Seq<Seq<u32>>, i: int, n: Seq<u32>, ats: Seq<RawAttribute>)
    requires
        0 <= i < (ps.len() - 1) / 2,
        no_specified(ctx, f, ps, i),
        forall|ps2: Seq<Seq<u32>>| #[trigger] tag_parts_t()(tag, ps2) ==> ps2 == ps,
    ensures
        !tag_attributes_l(ctx, f, tag, n, ats),
{
    if tag_attributes_l(ctx, f, tag, n, ats) {
        let (ps2, ks, pos) = lemma_ta_l_parts(ctx, f, tag, n, ats);
        assert(ps2 == ps);
        assert(specified_att_l(ctx, f, n, ps[1 + 2 * i], ps[2 + 2 * i], ats[i]));
    }
}

/// A default without a value leaves the tag without attributes.
proof fn lemma_ta_no_def(
    ctx: TreeCtx,
    f: nat,
    tag: Seq<u32>,
    ps: Seq<Seq<u32>>,
    a: Seq<u32>,
    k: int,
    v: Seq<u32>,
    n: Seq<u32>,
    ats: Seq<RawAttribute>,
)
    requires
        att_default_of(ctx.sa, ctx.x0, ps[0], a, k, v),
        !specified_names(ps).contains(a),
        no_defaulted(ctx, f, ps[0], a, k),
        forall|ps2: Seq<Seq<u32>>| #[trigger] tag_parts_t()(tag, ps2) ==> ps2 == ps,
    ensures
        !tag_attributes_l(ctx, f, tag, n, ats),
{
    hide(tag_parts_t);
    hide(dtd_roots);
    hide(att_type_of);
    hide(default_at);
    if tag_attributes_l(ctx, f, tag, n, ats) {
        let (ps2, ks, pos) = lemma_ta_l_parts(ctx, f, tag, n, ats);
        assert(ps2 == ps);
        let m = (ps.len() - 1) / 2;
        let sp = specified_names(ps);
        assert(sp == Seq::new(m as nat, |i: int| ps[1 + 2 * i]));
        assert(has_default(ctx.sa, ctx.x0, n, a));
        let j = choose|j: int| 0 <= j < ks.len() && #[trigger] ats[m + j].name == a;
        assert(defaulted_att_l(ctx, f, n, ats[m + j].name, ks[j], ats[m + j]));
        let (v2, t2) = choose|v2: Seq<u32>, t2: Seq<u32>|
            #![trigger att_default_of(ctx.sa, ctx.x0, n, a, ks[j], v2), att_type_of(ctx.sa, ctx.x0, n, a, t2)]
            att_default_of(ctx.sa, ctx.x0, n, a, ks[j], v2) && att_type_of(ctx.sa, ctx.x0, n, a, t2) && att_norm_l(
                dtd_roots(ctx.sa, ctx.x0)[ks[j]].0,
                f,
                t2,
                v2,
                ats[m + j].value,
            );
        lemma_default_of_unique(ctx.sa, ctx.x0, n, a, k, v, ks[j], v2);
        assert(!defaulted_att_l(ctx, f, n, a, k, ats[m + j]));
    }
}

/// The attributes found are the only ones, within the fuel bound or not.
proof fn lemma_ta_found(ctx: TreeCtx, f: nat, tag: Seq<u32>, ps: Seq<Seq<u32>>, sv: Seq<RawAttribute>, ds: Seq<RawAttribute>)
    requires
        tag_parts_t()(tag, ps),
        ps.len() >= 1,
        sv.len() == (ps.len() - 1) / 2,
        forall|i: int| 0 <= i < sv.len() ==> specified_att_l(ctx, f, ps[0], ps[1 + 2 * i], ps[2 + 2 * i], #[trigger] sv[i]),
        exists|ks: Seq<int>, pos: Seq<int>| #[trigger] dbody(ctx, f, ps[0], specified_names(ps), ds, ks, pos),
    ensures
        tag_attributes(ctx, tag, ps[0], sv + ds),
        forall|n2: Seq<u32>, ats: Seq<RawAttribute>| #[trigger] tag_attributes(ctx, tag, n2, ats) ==> n2 == ps[0] && ats == sv + ds,
        forall|n2: Seq<u32>, ats: Seq<RawAttribute>|
            #[trigger] tag_attributes_l(ctx, f, tag, n2, ats) <==> (n2 == ps[0] && ats == sv + ds),
{
    let (ks, pos) = choose|ks: Seq<int>, pos: Seq<int>| #[trigger] dbody(ctx, f, ps[0], specified_names(ps), ds, ks, pos);
    lemma_ta_assemble(ctx, f, tag, ps, sv, ds, ks, pos);
    let ats0 = sv + ds;
    assert(tag_attributes_l(ctx, f, tag, ps[0], ats0));
    lemma_ta_body_l_sub(ctx, f, tag, ps[0], ats0, ps, ks, pos);
    assert forall|n2: Seq<u32>, ats: Seq<RawAttribute>| #[trigger] tag_attributes(ctx, tag, n2, ats) implies n2 == ps[0] && ats == ats0 by {
        lemma_tag_attributes_unique(ctx, tag, n2, ats, ps[0], ats0);
    }
    assert forall|n2: Seq<u32>, ats: Seq<RawAttribute>| #[trigger] tag_attributes_l(ctx, f, tag, n2, ats) implies n2 == ps[0] && ats == ats0 by {
        let (ps2, ks2, pos2) = lemma_ta_l_parts(ctx, f, tag, n2, ats);
        lemma_ta_body_l_sub(ctx, f, tag, n2, ats, ps2, ks2, pos2);
        lemma_tag_attributes_unique(ctx, tag, n2, ats, ps[0], ats0);
    }
}

/// Executable: the element type and the attributes of the element whose start tag is `tag`
/// (`tree::tag_attributes`), with values normalized within the fuel bound `f`: the only ones.
///
/// `o` and `roots` are the DTD as read and its roots (`dtd_roots_full`), read once by the caller
/// for every start tag. The fuel bound `f` limits only the depth of the expansion, and the DTD is
/// read without a budget: call it only on a document whose expansion is within budget
/// (`spec_expansion_result`), as the tree does (decision 0012, point 7). It does not check the
/// budget itself.
#[allow(clippy::too_many_arguments)]
pub fn tag_attributes_of(
    sa: bool,
    x0: &[u32],
    o: &[u32],
    roots: &[RootX],
    x: &[u32],
    c: &NormCtx,
    tag: &[u32],
    f: usize,
    Ghost(ctx): Ghost<TreeCtx>,
) -> (res: Option<(Vec<u32>, Vec<AttX>)>)
    requires
        ctx.sa == sa,
        ctx.x0 == x0@,
        ctx.x == x@,
        roots_full(sa, x0@, o@, roots@),
        ctx_ok(x@, *c),
    ensures
        forall|n: Seq<u32>, ats: Seq<RawAttribute>|
            #[trigger] tag_attributes_l(ctx, f as nat, tag@, n, ats) <==> (res.is_some() && n == res.unwrap().0@ && ats == attxs(
                res.unwrap().1@,
            )),
        res.is_some() ==> tag_attributes(ctx, tag@, res.unwrap().0@, attxs(res.unwrap().1@)),
        res.is_some() ==> forall|n: Seq<u32>, ats: Seq<RawAttribute>|
            #[trigger] tag_attributes(ctx, tag@, n, ats) ==> n == res.unwrap().0@ && ats == attxs(res.unwrap().1@),
{
    hide(tag_parts_t);
    hide(tag_attributes_l);
    hide(tag_attributes);
    hide(specified_att_l);
    hide(defaulted_att_l);
    hide(dbody);
    hide(no_specified);
    hide(no_defaulted);
    hide(att_default_of);
    let parts = match tag_parts_of(tag) {
        Some(p) => p,
        None => {
            proof {
                assert forall|n: Seq<u32>, ats: Seq<RawAttribute>| !#[trigger] tag_attributes_l(ctx, f as nat, tag@, n, ats) by {
                    if tag_attributes_l(ctx, f as nat, tag@, n, ats) {
                        let r = lemma_ta_l_parts(ctx, f as nat, tag@, n, ats);
                    }
                }
            }
            return None;
        },
    };
    let ghost ps = vv(parts@);
    proof {
        assert(tag_parts_t()(tag@, ps));
        assert(parts@.len() == ps.len());
    }
    proof {
        lemma_parts_nonempty(tag@, ps);
    }
    let sv = match specified_of(sa, x0, roots, x, c, &parts, f, Ghost(ctx)) {
        Some(v) => v,
        None => {
            proof {
                let i = choose|i: int| 0 <= i < (ps.len() - 1) / 2 && #[trigger] no_specified(ctx, f as nat, ps, i);
                assert forall|n: Seq<u32>, ats: Seq<RawAttribute>| !#[trigger] tag_attributes_l(ctx, f as nat, tag@, n, ats) by {
                    lemma_ta_no_spec(ctx, f as nat, tag@, ps, i, n, ats);
                }
            }
            return None;
        },
    };
    let ds = match defaulted_of(sa, x0, o, roots, &parts, f, Ghost(ctx)) {
        Some(v) => v,
        None => {
            proof {
                let sp = specified_names(ps);
                let (a, k, v) = choose|a: Seq<u32>, k: int, v: Seq<u32>|
                    #[trigger] att_default_of(sa, x0@, ps[0], a, k, v) && !sp.contains(a) && no_defaulted(ctx, f as nat, ps[0], a, k);
                assert forall|n: Seq<u32>, ats: Seq<RawAttribute>| !#[trigger] tag_attributes_l(ctx, f as nat, tag@, n, ats) by {
                    lemma_ta_no_def(ctx, f as nat, tag@, ps, a, k, v, n, ats);
                }
            }
            return None;
        },
    };
    let n = copy_slice(parts[0].as_slice());
    let ghost svv = attxs(sv@);
    let ghost dsv = attxs(ds@);
    proof {
        assert forall|i: int| 0 <= i < svv.len() implies specified_att_l(ctx, f as nat, ps[0], ps[1 + 2 * i], ps[2 + 2 * i], #[trigger] svv[i]) by {
            assert(svv[i] == attx(sv@[i]));
        }
        lemma_ta_found(ctx, f as nat, tag@, ps, svv, dsv);
    }
    let mut out = sv;
    let mut ds = ds;
    out.append(&mut ds);
    proof {
        assert(attxs(out@) =~= svv + dsv);
    }
    Some((n, out))
}

/// Executable: `tag_attributes_of` for the context `TreeCtx { sa, x0, x }`.
/// `x0` is the internal subset as written (for the attribute-list declarations); `x` is the DTD as
/// read, with the parameter entities it includes (where references in specified values bind). For
/// the tree, both come from the line-end-normalized document (`tree::tree_ctx`).
///
/// The fuel bound `f` limits only the depth of the expansion, and the DTD is read without a
/// budget: call it only on a document whose expansion is within budget (`spec_expansion_result`),
/// as the tree does (decision 0012, point 7). It does not check the budget itself.
pub fn tag_attributes_in(sa: bool, x0: &[u32], x: &[u32], tag: &[u32], f: usize) -> (res: Option<(Vec<u32>, Vec<AttX>)>)
    ensures
        forall|n: Seq<u32>, ats: Seq<RawAttribute>|
            #[trigger] tag_attributes_l(TreeCtx { sa, x0: x0@, x: x@ }, f as nat, tag@, n, ats) <==> (res.is_some() && n
                == res.unwrap().0@ && ats == attxs(res.unwrap().1@)),
        res.is_some() ==> tag_attributes(TreeCtx { sa, x0: x0@, x: x@ }, tag@, res.unwrap().0@, attxs(res.unwrap().1@)),
{
    let ghost ctx = TreeCtx { sa, x0: x0@, x: x@ };
    let (o, roots) = dtd_roots_full(sa, x0);
    let c = norm_ctx_of(x);
    tag_attributes_of(sa, x0, o.as_slice(), roots.as_slice(), x, &c, tag, f, Ghost(ctx))
}

} // verus!
