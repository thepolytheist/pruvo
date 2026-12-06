//! Every start tag has its attributes (decision 0012, point 8, the existence half, step 2).
//!
//! `tree::tag_attributes` asks for the specified attributes in order, each with its value
//! normalized for its declared type, then one attribute for each default the tag does not specify,
//! ordered by where its binding definition is read (`default_at`: the `AttlistDecl`, then the
//! place in it). When every specified value and every such default value has a normalized value
//! (`spec_ok`, `defaults_ok`), the list exists (`lemma_tag_attributes_exist`): every attribute has
//! a declared type (`lemma_att_type_exists`), and the defaults are listed by walking the
//! declarations in order and each declaration from its start (`lemma_dflt_list`). One name binds
//! at each place (`lemma_default_name_unique`), so the walk lists every default once.

#[cfg(verus_only)]
use crate::attlist::p_attlist_decl;
#[cfg(verus_only)]
use crate::common::p_att_value;
#[cfg(verus_only)]
use crate::common::space;
#[cfg(verus_only)]
use crate::defaults::attlist_default;
#[cfg(verus_only)]
use crate::defaults::{att_default_of, has_default};
#[cfg(verus_only)]
use crate::dtd::wfc_pes_in_internal_subset;
#[cfg(verus_only)]
use crate::element::p_element;
#[cfg(verus_only)]
use crate::expansion::{
    att_value_t, char_leaf, doc_split_raw, entity_ref_quiet, int_subset_legal_chars, name_leaf,
    nothing, reachable,
};
#[cfg(verus_only)]
use crate::interp::attrs::{
    key_lt, lemma_default_at_intro, lemma_default_at_parts, lemma_found_at,
};
#[cfg(verus_only)]
use crate::interp::defaults::lemma_default_positions;
#[cfg(verus_only)]
use crate::interp::dfltlegal::{
    lemma_default_chars_legal, lemma_default_refs_in, lemma_root_legal,
};
#[cfg(verus_only)]
use crate::interp::normexists::{lemma_reached_att_norm, no_unread_from};
#[cfg(verus_only)]
use crate::interp::notree::good_a;
#[cfg(verus_only)]
use crate::interp::notree::has_norm;
#[cfg(verus_only)]
use crate::interp::refscan::RefT;
#[cfg(verus_only)]
use crate::interp::t4a::p_doc_ok;
#[cfg(verus_only)]
use crate::names::p_name_char;
#[cfg(verus_only)]
use crate::normalize::{att_norm, att_type_of, attlist_binds, attlist_declares};
#[cfg(verus_only)]
use crate::params::{DefaultRoot, doc_standalone, dtd_read, dtd_read_at, dtd_roots, dtd_text};
#[cfg(verus_only)]
use crate::tree::{RawAttribute, TreeCtx};
#[cfg(verus_only)]
use crate::tree::{default_at, defaulted_att, specified_att, tag_attributes, tag_parts_t};
use vstd::prelude::*;

verus! {

// --- Declared types and normalized values ---------------------------------------------------------

/// The first `AttlistDecl` from `k` on that declares `a` for `n`, if any before `k2`.
proof fn lemma_first_declares(rs: Seq<(Seq<u32>, Seq<u32>, bool, Seq<u32>)>, n: Seq<u32>, a: Seq<u32>, k: int, k2: int) -> (r: int)
    requires
        0 <= k <= k2 < rs.len(),
        attlist_declares(rs[k2].3, n, a),
        forall|j: int| 0 <= j < k ==> !#[trigger] attlist_declares(rs[j].3, n, a),
    ensures
        k <= r <= k2,
        attlist_declares(rs[r].3, n, a),
        forall|j: int| 0 <= j < r ==> !#[trigger] attlist_declares(rs[j].3, n, a),
    decreases k2 - k,
{
    if attlist_declares(rs[k].3, n, a) {
        k
    } else {
        assert forall|j: int| 0 <= j < k + 1 implies !#[trigger] attlist_declares(rs[j].3, n, a) by {}
        lemma_first_declares(rs, n, a, k + 1, k2)
    }
}

/// **Every attribute has a declared type** (`att_type_of`): the one its first binding definition
/// gives, or `CDATA` when none declares it.
pub proof fn lemma_att_type_exists(sa: bool, x0: Seq<u32>, n: Seq<u32>, a: Seq<u32>) -> (t: Seq<u32>)
    ensures
        att_type_of(sa, x0, n, a, t),
{
    let rs = dtd_roots(sa, x0);
    if exists|k: int| 0 <= k < rs.len() && #[trigger] attlist_declares(rs[k].3, n, a) {
        let k2 = choose|k: int| 0 <= k < rs.len() && #[trigger] attlist_declares(rs[k].3, n, a);
        let k = lemma_first_declares(rs, n, a, 0, k2);
        let t = choose|t: Seq<u32>| #[trigger] attlist_binds(rs[k].3, n, a, t);
        assert(0 <= k < rs.len() && attlist_binds(rs[k].3, n, a, t) && forall|k3: int| 0 <= k3 < k ==> !#[trigger] attlist_declares(rs[k3].3, n, a));
        t
    } else {
        crate::grammar::str("CDATA")
    }
}

/// A value with a normalized value has one for every declared type.
pub proof fn lemma_att_norm_exists(x: Seq<u32>, t: Seq<u32>, v: Seq<u32>) -> (o: Seq<u32>)
    requires
        has_norm(x, v),
    ensures
        att_norm(x, t, v, o),
{
    let u = choose|u: Seq<u32>| crate::normalize::att_value_norm(x, v, u);
    let o = if t == crate::grammar::str("CDATA") {
        u
    } else {
        crate::normalize::att_collapse(u)
    };
    assert(att_norm(x, t, v, o));
    o
}

/// A declared type of `a` for `n`.
pub open spec fn type_of(sa: bool, x0: Seq<u32>, n: Seq<u32>, a: Seq<u32>) -> Seq<u32> {
    choose|t: Seq<u32>| att_type_of(sa, x0, n, a, t)
}

/// A normalized value of `v` over `x` for the type `t`.
pub open spec fn norm_of(x: Seq<u32>, t: Seq<u32>, v: Seq<u32>) -> Seq<u32> {
    choose|o: Seq<u32>| att_norm(x, t, v, o)
}

/// `type_of` and `norm_of` choose a type and a value when there are some.
proof fn lemma_type_norm_of(sa: bool, x0: Seq<u32>, n: Seq<u32>, a: Seq<u32>, x: Seq<u32>, v: Seq<u32>)
    requires
        has_norm(x, v),
    ensures
        att_type_of(sa, x0, n, a, type_of(sa, x0, n, a)),
        att_norm(x, type_of(sa, x0, n, a), v, norm_of(x, type_of(sa, x0, n, a), v)),
{
    let t = lemma_att_type_exists(sa, x0, n, a);
    assert(att_type_of(sa, x0, n, a, t));
    let t2 = type_of(sa, x0, n, a);
    let o = lemma_att_norm_exists(x, t2, v);
    assert(att_norm(x, t2, v, o));
}

// --- The defaults, in order ------------------------------------------------------------------------

/// The first position from `p` on in `d` whose character is not `c`.
proof fn lemma_skip(d: Seq<u32>, p: int, c: spec_fn(u32) -> bool) -> (s: int)
    requires
        0 <= p <= d.len(),
    ensures
        p <= s <= d.len(),
        forall|q: int| p <= q < s ==> c(#[trigger] d[q]),
        s == d.len() || !c(d[s]),
    decreases d.len() - p,
{
    if p == d.len() || !c(d[p]) {
        p
    } else {
        lemma_skip(d, p + 1, c)
    }
}

/// A default comes from a declaration of the DTD as read.
proof fn lemma_default_k(ctx: TreeCtx, n: Seq<u32>, a: Seq<u32>, k: int, v: Seq<u32>)
    requires
        att_default_of(ctx.sa, ctx.x0, n, a, k, v),
    ensures
        0 <= k < dtd_roots(ctx.sa, ctx.x0).len(),
{
}

/// **One name binds a default at a place**: two defaults of `n` at the same place of the same
/// declaration have the same name.
pub proof fn lemma_default_name_unique(ctx: TreeCtx, n: Seq<u32>, a1: Seq<u32>, a2: Seq<u32>, k: int, p: int)
    requires
        default_at(ctx, n, a1, k, p),
        default_at(ctx, n, a2, k, p),
    ensures
        a1 == a2,
{
    hide(default_at);
    hide(dtd_roots);
    hide(att_default_of);
    let (v, _t, _e) = lemma_default_at_parts(ctx, n, a1, k, p);
    lemma_default_k(ctx, n, a1, k, v);
    let d = dtd_roots(ctx.sa, ctx.x0)[k].3;
    let s = lemma_skip(d, p, space());
    let nm = lemma_skip(d, s, |c: u32| p_name_char(c));
    lemma_found_at(ctx, n, a1, k, p, s, nm);
    lemma_found_at(ctx, n, a2, k, p, s, nm);
}

/// The attribute `a` of `n` has a default at `p` of the `k`th declaration, and the tag does not
/// specify it.
pub open spec fn dflt_ok(ctx: TreeCtx, n: Seq<u32>, sp: Seq<Seq<u32>>, a: Seq<u32>, k: int, p: int) -> bool {
    default_at(ctx, n, a, k, p) && !sp.contains(a)
}

/// The defaults of the `k`th declaration from `p` on, in order.
proof fn lemma_decl_list(ctx: TreeCtx, n: Seq<u32>, sp: Seq<Seq<u32>>, k: int, p: int) -> (l: Seq<(Seq<u32>, int, int)>)
    requires
        0 <= p,
    ensures
        forall|i: int| 0 <= i < l.len() ==> (#[trigger] l[i]).1 == k && p <= l[i].2 && dflt_ok(ctx, n, sp, l[i].0, k, l[i].2),
        forall|a: Seq<u32>, q: int| p <= q && #[trigger] dflt_ok(ctx, n, sp, a, k, q) ==> exists|i: int| 0 <= i < l.len() && l[i] == (a, k, q),
        forall|i: int, j: int| 0 <= i < j < l.len() ==> (#[trigger] l[i]).2 < (#[trigger] l[j]).2,
    decreases dtd_roots(ctx.sa, ctx.x0)[k].3.len() + 1 - p,
{
    hide(default_at);
    hide(att_default_of);
    let d = dtd_roots(ctx.sa, ctx.x0)[k].3;
    if p > d.len() {
        assert forall|a: Seq<u32>, q: int| p <= q && #[trigger] dflt_ok(ctx, n, sp, a, k, q) implies false by {
            let _ = lemma_default_at_parts(ctx, n, a, k, q);
        }
        Seq::empty()
    } else {
        let rest = lemma_decl_list(ctx, n, sp, k, p + 1);
        if exists|a: Seq<u32>| #[trigger] dflt_ok(ctx, n, sp, a, k, p) {
            let a0 = choose|a: Seq<u32>| #[trigger] dflt_ok(ctx, n, sp, a, k, p);
            let l = seq![(a0, k, p)] + rest;
            assert forall|i: int| 0 <= i < l.len() implies (#[trigger] l[i]).1 == k && p <= l[i].2 && dflt_ok(ctx, n, sp, l[i].0, k, l[i].2) by {
                if i > 0 {
                    assert(l[i] == rest[i - 1]);
                }
            }
            assert forall|a: Seq<u32>, q: int| p <= q && #[trigger] dflt_ok(ctx, n, sp, a, k, q) implies exists|i: int| 0 <= i < l.len() && l[i] == (a, k, q) by {
                if q == p {
                    lemma_default_name_unique(ctx, n, a, a0, k, p);
                    assert(l[0] == (a, k, q));
                } else {
                    let i = choose|i: int| 0 <= i < rest.len() && rest[i] == (a, k, q);
                    assert(l[i + 1] == rest[i]);
                }
            }
            assert forall|i: int, j: int| 0 <= i < j < l.len() implies (#[trigger] l[i]).2 < (#[trigger] l[j]).2 by {
                assert(l[j] == rest[j - 1]);
                if i > 0 {
                    assert(l[i] == rest[i - 1]);
                }
            }
            l
        } else {
            rest
        }
    }
}

/// The defaults of the declarations from the `k`th on, ordered by declaration, then place.
proof fn lemma_dflt_list(ctx: TreeCtx, n: Seq<u32>, sp: Seq<Seq<u32>>, k: int) -> (l: Seq<(Seq<u32>, int, int)>)
    requires
        0 <= k,
    ensures
        forall|i: int| 0 <= i < l.len() ==> k <= (#[trigger] l[i]).1 && dflt_ok(ctx, n, sp, l[i].0, l[i].1, l[i].2),
        forall|a: Seq<u32>, k2: int, q: int| k <= k2 && #[trigger] dflt_ok(ctx, n, sp, a, k2, q) ==> exists|i: int| 0 <= i < l.len() && l[i] == (a, k2, q),
        forall|i: int, j: int| 0 <= i < j < l.len() ==> key_lt((#[trigger] l[i]).1, l[i].2, (#[trigger] l[j]).1, l[j].2),
    decreases dtd_roots(ctx.sa, ctx.x0).len() - k,
{
    hide(default_at);
    hide(att_default_of);
    if k >= dtd_roots(ctx.sa, ctx.x0).len() {
        assert forall|a: Seq<u32>, k2: int, q: int| k <= k2 && #[trigger] dflt_ok(ctx, n, sp, a, k2, q) implies false by {
            let (v, _t, _e) = lemma_default_at_parts(ctx, n, a, k2, q);
            lemma_default_k(ctx, n, a, k2, v);
        }
        Seq::empty()
    } else {
        let l1 = lemma_decl_list(ctx, n, sp, k, 0);
        let l2 = lemma_dflt_list(ctx, n, sp, k + 1);
        let l = l1 + l2;
        assert forall|i: int| 0 <= i < l.len() implies k <= (#[trigger] l[i]).1 && dflt_ok(ctx, n, sp, l[i].0, l[i].1, l[i].2) by {
            if i < l1.len() {
                assert(l[i] == l1[i]);
            } else {
                assert(l[i] == l2[i - l1.len()]);
            }
        }
        assert forall|a: Seq<u32>, k2: int, q: int| k <= k2 && #[trigger] dflt_ok(ctx, n, sp, a, k2, q) implies exists|i: int| 0 <= i < l.len() && l[i] == (a, k2, q) by {
            if k2 == k {
                let _ = lemma_default_at_parts(ctx, n, a, k2, q);
                assert(0 <= q);
                let i = choose|i: int| 0 <= i < l1.len() && l1[i] == (a, k2, q);
                assert(l[i] == l1[i]);
            } else {
                let i = choose|i: int| 0 <= i < l2.len() && l2[i] == (a, k2, q);
                assert(l[l1.len() + i] == l2[i]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < l.len() implies key_lt((#[trigger] l[i]).1, l[i].2, (#[trigger] l[j]).1, l[j].2) by {
            if j < l1.len() {
                assert(l[i] == l1[i] && l[j] == l1[j]);
            } else if i < l1.len() {
                assert(l[i] == l1[i] && l[j] == l2[j - l1.len()]);
            } else {
                assert(l[i] == l2[i - l1.len()] && l[j] == l2[j - l1.len()]);
            }
        }
        l
    }
}

// --- The attributes of a tag ------------------------------------------------------------------------

/// The attributes a tag with parts `ps` specifies, by name.
pub open spec fn tag_specified(ps: Seq<Seq<u32>>) -> Seq<Seq<u32>> {
    Seq::new((((ps.len() - 1) / 2) as int) as nat, |i: int| ps[1 + 2 * i])
}

/// Every value the tag with parts `ps` specifies has a normalized value over the DTD as read.
pub open spec fn spec_ok(ctx: TreeCtx, ps: Seq<Seq<u32>>) -> bool {
    forall|i: int| 0 <= i < (ps.len() - 1) / 2 ==> has_norm(ctx.x, #[trigger] ps[2 + 2 * i])
}

/// Every default of `n` that the tag does not specify (`sp`) has a normalized value over the
/// declarations read before its `AttlistDecl`.
pub open spec fn defaults_ok(ctx: TreeCtx, n: Seq<u32>, sp: Seq<Seq<u32>>) -> bool {
    forall|a: Seq<u32>, k: int, v: Seq<u32>|
        #[trigger] att_default_of(ctx.sa, ctx.x0, n, a, k, v) && !sp.contains(a) ==> has_norm(dtd_roots(ctx.sa, ctx.x0)[k].0, v)
}

/// The default value of `a` for `n` from the `k`th declaration.
pub open spec fn dflt_value(ctx: TreeCtx, n: Seq<u32>, a: Seq<u32>, k: int) -> Seq<u32> {
    choose|v: Seq<u32>| att_default_of(ctx.sa, ctx.x0, n, a, k, v)
}

/// The attributes of a tag with parts `ps`: the specified ones, then the defaults `l`.
pub open spec fn tag_ats(ctx: TreeCtx, ps: Seq<Seq<u32>>, l: Seq<(Seq<u32>, int, int)>) -> Seq<RawAttribute> {
    let n = ps[0];
    let m = ((ps.len() - 1) / 2) as int;
    Seq::new(
        (m + l.len()) as nat,
        |i: int|
            if i < m {
                RawAttribute {
                    name: ps[1 + 2 * i],
                    value: norm_of(ctx.x, type_of(ctx.sa, ctx.x0, n, ps[1 + 2 * i]), ps[2 + 2 * i]),
                    specified: true,
                }
            } else {
                let e = l[i - m];
                RawAttribute {
                    name: e.0,
                    value: norm_of(dtd_roots(ctx.sa, ctx.x0)[e.1].0, type_of(ctx.sa, ctx.x0, n, e.0), dflt_value(ctx, n, e.0, e.1)),
                    specified: false,
                }
            },
    )
}

/// The specified attributes of `tag_ats`.
proof fn lemma_ats_specified(ctx: TreeCtx, ps: Seq<Seq<u32>>, l: Seq<(Seq<u32>, int, int)>)
    requires
        ps.len() >= 1,
        spec_ok(ctx, ps),
    ensures
        forall|i: int|
            0 <= i < (ps.len() - 1) / 2 ==> specified_att(ctx, ps[0], ps[1 + 2 * i], ps[2 + 2 * i], #[trigger] tag_ats(ctx, ps, l)[i]),
{
    let n = ps[0];
    let m = ((ps.len() - 1) / 2) as int;
    let ats = tag_ats(ctx, ps, l);
    assert forall|i: int| 0 <= i < m implies specified_att(ctx, n, ps[1 + 2 * i], ps[2 + 2 * i], #[trigger] ats[i]) by {
        assert(has_norm(ctx.x, ps[2 + 2 * i]));
        lemma_type_norm_of(ctx.sa, ctx.x0, n, ps[1 + 2 * i], ctx.x, ps[2 + 2 * i]);
    }
}

/// The defaulted attributes of `tag_ats`.
proof fn lemma_ats_defaulted(ctx: TreeCtx, ps: Seq<Seq<u32>>, l: Seq<(Seq<u32>, int, int)>, i: int)
    requires
        ps.len() >= 1,
        defaults_ok(ctx, ps[0], tag_specified(ps)),
        0 <= i < l.len(),
        dflt_ok(ctx, ps[0], tag_specified(ps), l[i].0, l[i].1, l[i].2),
    ensures
        ({
            let m = ((ps.len() - 1) / 2) as int;
            let ats = tag_ats(ctx, ps, l);
            &&& defaulted_att(ctx, ps[0], ats[m + i].name, l[i].1, ats[m + i])
            &&& default_at(ctx, ps[0], ats[m + i].name, l[i].1, l[i].2)
            &&& !tag_specified(ps).contains(ats[m + i].name)
        }),
{
    hide(default_at);
    hide(dtd_roots);
    let n = ps[0];
    let m = ((ps.len() - 1) / 2) as int;
    let ats = tag_ats(ctx, ps, l);
    let (a, k, p) = l[i];
    assert(ats[m + i].name == a);
    let (v0, _t, _e) = lemma_default_at_parts(ctx, n, a, k, p);
    let v = dflt_value(ctx, n, a, k);
    assert(att_default_of(ctx.sa, ctx.x0, n, a, k, v));
    lemma_default_k(ctx, n, a, k, v);
    assert(has_norm(dtd_roots(ctx.sa, ctx.x0)[k].0, v));
    lemma_type_norm_of(ctx.sa, ctx.x0, n, a, dtd_roots(ctx.sa, ctx.x0)[k].0, v);
}

/// Every default the tag does not specify is in `l`.
proof fn lemma_ats_complete(ctx: TreeCtx, ps: Seq<Seq<u32>>, l: Seq<(Seq<u32>, int, int)>, a: Seq<u32>)
    requires
        ps.len() >= 1,
        has_default(ctx.sa, ctx.x0, ps[0], a),
        !tag_specified(ps).contains(a),
        forall|a2: Seq<u32>, k2: int, q: int| 0 <= k2 && #[trigger] dflt_ok(ctx, ps[0], tag_specified(ps), a2, k2, q) ==> exists|i: int|
            0 <= i < l.len() && l[i] == (a2, k2, q),
    ensures
        exists|i: int| 0 <= i < l.len() && #[trigger] tag_ats(ctx, ps, l)[((ps.len() - 1) / 2) as int + i].name == a,
{
    let n = ps[0];
    let m = ((ps.len() - 1) / 2) as int;
    let (k, v) = choose|k: int, v: Seq<u32>| #[trigger] att_default_of(ctx.sa, ctx.x0, n, a, k, v);
    let d = dtd_roots(ctx.sa, ctx.x0)[k].3;
    let (p, e, _t) = lemma_default_positions(d, n, a, v);
    lemma_default_at_intro(ctx, n, a, k, p, e, v);
    assert(dflt_ok(ctx, n, tag_specified(ps), a, k, p));
    let i = choose|i: int| 0 <= i < l.len() && l[i] == (a, k, p);
    assert(tag_ats(ctx, ps, l)[m + i].name == a);
}

/// **Every start tag has its attributes**: a tag whose specified values and unspecified defaults
/// all have normalized values has its list of attributes (`tree::tag_attributes`).
pub proof fn lemma_tag_attributes_exist(ctx: TreeCtx, tag: Seq<u32>, ps: Seq<Seq<u32>>) -> (ats: Seq<RawAttribute>)
    requires
        tag_parts_t()(tag, ps),
        ps.len() >= 1,
        spec_ok(ctx, ps),
        defaults_ok(ctx, ps[0], tag_specified(ps)),
    ensures
        tag_attributes(ctx, tag, ps[0], ats),
{
    hide(default_at);
    hide(att_default_of);
    hide(dtd_roots);
    hide(tag_parts_t);
    hide(specified_att);
    hide(defaulted_att);
    hide(has_default);
    let n = ps[0];
    let m = ((ps.len() - 1) / 2) as int;
    let sp = tag_specified(ps);
    let specified = Seq::new(m as nat, |i: int| ps[1 + 2 * i]);
    assert(specified == sp);
    let l = lemma_dflt_list(ctx, n, sp, 0);
    let ats = tag_ats(ctx, ps, l);
    let ks = Seq::new(l.len(), |i: int| l[i].1);
    let pos = Seq::new(l.len(), |i: int| l[i].2);
    lemma_ats_specified(ctx, ps, l);
    assert forall|i: int| 0 <= i < ks.len() implies !specified.contains(#[trigger] ats[m + i].name) by {
        lemma_ats_defaulted(ctx, ps, l, i);
    }
    assert forall|i: int| 0 <= i < ks.len() implies #[trigger] defaulted_att(ctx, n, ats[m + i].name, ks[i], ats[m + i]) && default_at(
        ctx,
        n,
        ats[m + i].name,
        ks[i],
        pos[i],
    ) by {
        lemma_ats_defaulted(ctx, ps, l, i);
    }
    assert forall|a: Seq<u32>| has_default(ctx.sa, ctx.x0, n, a) && !specified.contains(a) implies exists|i: int|
        0 <= i < ks.len() && #[trigger] ats[m + i].name == a by {
        lemma_ats_complete(ctx, ps, l, a);
    }
    assert forall|i: int, j: int| 0 <= i < j < ks.len() implies #[trigger] ks[i] < #[trigger] ks[j] || (ks[i] == ks[j] && pos[i] < pos[j]) by {
        assert(key_lt(l[i].1, l[i].2, l[j].1, l[j].2));
    }
    assert(crate::interp::attrs::ta_body(ctx, tag, n, ats, ps, ks, pos));
    assert(tag_attributes(ctx, tag, n, ats));
    ats
}

} // verus!
