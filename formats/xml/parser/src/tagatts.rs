//! The attributes of a start tag (decision 0018, step 6: the tree; `tree::tag_attributes`): the
//! specified ones in order, each value normalized for its declared type (`ttab::type_table`,
//! `anorm::att_norm_x`), then the defaults of its element type that it does not specify, in the
//! order they bind (`dntab::dn_table`, `dorder::group_orders`).

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::{att_name, att_ok, atts_tile, bd};
use crate::firstdef::BGroup;
#[cfg(verus_only)]
use crate::firstdef::{gname, in_groups, strict};
#[cfg(verus_only)]
use crate::oosbtab::groups_sorted;
#[cfg(verus_only)]
use crate::sortnames::{clog, spans_ok};
#[cfg(verus_only)]
use crate::tagparts::{aval, vstart};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::str;
use pruvo_xml_spec::interp::attrs::AttX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::attrs::attx;
#[cfg(verus_only)]
use pruvo_xml_spec::normalize::{att_norm, att_type_of};
use pruvo_xml_spec::tree::TreeCtx;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{RawAttribute, specified_att};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `ge` holds each group's element type.
pub open spec fn ge_of(ge: Seq<Att>, gs: Seq<BGroup>) -> bool {
    &&& ge.len() == gs.len()
    &&& forall|i: int| 0 <= i < gs.len() ==> #[trigger] ge[i] == gs[i].e
}

/// **Each group's element type**, as an entry.
pub fn group_es(gs: &[BGroup]) -> (r: (Vec<Att>, Ghost<nat>))
    ensures
        ge_of(r.0@, gs@),
        r.1@ <= 2 * gs@.len() + 1,
{
    let mut ge: Vec<Att> = Vec::new();
    let mut i: usize = 0;
    while i < gs.len()
        invariant
            i <= gs@.len(),
            ge@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] ge@[k] == gs@[k].e,
        decreases gs@.len() - i,
    {
        ge.push(gs[i].e);
        i += 1;
    }
    (ge, Ghost((2 * gs@.len() + 1) as nat))
}

/// What a lookup of a name `l` long among `k` groups may cost.
pub open spec fn find_cost(k: nat, l: int) -> int {
    (clog(k) + 1) * (l + 3) + 1
}

/// **The group of the element type `t[a..b]`**, if there is one: a binary search.
// `gs` is read only by the contract and the proof, which normal builds erase.
#[allow(unused_variables)]
pub fn find_group(o: &[u32], gs: &[BGroup], ge: &[Att], t: &[u32], a: usize, b: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        groups_sorted(o@, gs@),
        ge_of(ge@, gs@),
        a <= b <= t@.len(),
    ensures
        match r.0 {
            Some(i) => i < gs@.len() && gname(o@, gs@[i as int]) == t@.subrange(a as int, b as int),
            None => forall|i: int| 0 <= i < gs@.len() ==> gname(o@, #[trigger] gs@[i]) != t@.subrange(a as int, b as int),
        },
        r.1@ <= find_cost(gs@.len() as nat, b - a),
{
    proof {
        assert(strict(o@, ge@)) by {
            assert forall|x: int, y: int| 0 <= x < y < ge@.len() implies crate::sortnames::lex_le(
                att_name(o@, #[trigger] ge@[x]),
                att_name(o@, #[trigger] ge@[y]),
            ) && att_name(o@, ge@[x]) != att_name(o@, ge@[y]) by {
                assert(ge@[x] == gs@[x].e && ge@[y] == gs@[y].e);
            }
        }
        assert(spans_ok(o@, ge@, 0, ge@.len() as int)) by {
            assert forall|x: int| 0 <= x < ge@.len() implies (#[trigger] ge@[x]).start <= ge@[x].name_end <= o@.len() by {
                assert(ge@[x] == gs@[x].e);
            }
        }
    }
    let (r, Ghost(c)) = crate::oosbtag::find_att(o, ge, t, a, b);
    proof {
        match r {
            Some(i) => {
                assert(ge@[i as int] == gs@[i as int].e);
            },
            None => {
                assert forall|i: int| 0 <= i < gs@.len() implies gname(o@, #[trigger] gs@[i]) != t@.subrange(a as int, b as int) by {
                    assert(ge@[i] == gs@[i].e);
                }
            },
        }
    }
    (r, Ghost(c))
}

/// **Whether some group is for the element type `t[ns..ne]` and holds the name `t[a..b]`**
/// (`firstdef::in_groups`): the group, then the name in it.
#[allow(clippy::too_many_arguments)]
pub fn in_groups_x(o: &[u32], gs: &[BGroup], ge: &[Att], t: &[u32], ns: usize, ne: usize, a: usize, b: usize, Ghost(k): Ghost<nat>) -> (r: (
    bool,
    Ghost<nat>,
))
    requires
        groups_sorted(o@, gs@),
        ge_of(ge@, gs@),
        ns <= ne <= t@.len(),
        a <= b <= t@.len(),
        gs@.len() <= k,
        forall|i: int| 0 <= i < gs@.len() ==> (#[trigger] gs@[i]).atts@.len() <= k,
    ensures
        r.0 == in_groups(o@, gs@, t@.subrange(ns as int, ne as int), t@.subrange(a as int, b as int)),
        r.1@ <= find_cost(k, ne - ns) + find_cost(k, b - a) + 1,
{
    let ghost e = t@.subrange(ns as int, ne as int);
    let ghost nm = t@.subrange(a as int, b as int);
    let (gi, Ghost(c0)) = find_group(o, gs, ge, t, ns, ne);
    proof {
        crate::sortnames::lemma_clog_mono(gs@.len() as nat, k);
        assert((clog(gs@.len() as nat) + 1) * (ne - ns + 3) <= (clog(k) + 1) * (ne - ns + 3)) by (nonlinear_arith)
            requires
                clog(gs@.len() as nat) <= clog(k),
                ne - ns + 3 >= 0,
        ;
        assert(find_cost(k, b - a) >= 1) by {
            assert((clog(k) + 1) * (b - a + 3) >= 0) by (nonlinear_arith)
                requires
                    b - a + 3 >= 0,
            ;
        }
    }
    let gi = match gi {
        Some(gi) => gi,
        None => {
            proof {
                if in_groups(o@, gs@, e, nm) {
                    let (i, x) = choose|i: int, x: int|
                        0 <= i < gs@.len() && 0 <= x < gs@[i].atts@.len() && gname(o@, gs@[i]) == e && att_name(o@, #[trigger] gs@[i].atts@[x]) == nm;
                    assert(gname(o@, gs@[i]) != e);
                }
            }
            return (false, Ghost(c0 + 1));
        },
    };
    let (x, Ghost(c1)) = crate::oosbtag::find_att(o, gs[gi].atts.as_slice(), t, a, b);
    proof {
        let ga = gs@[gi as int].atts@;
        crate::sortnames::lemma_clog_mono(ga.len() as nat, k);
        assert((clog(ga.len() as nat) + 1) * (b - a + 3) <= (clog(k) + 1) * (b - a + 3)) by (nonlinear_arith)
            requires
                clog(ga.len() as nat) <= clog(k),
                b - a + 3 >= 0,
        ;
        if x is None && in_groups(o@, gs@, e, nm) {
            let (i, y) = choose|i: int, y: int|
                0 <= i < gs@.len() && 0 <= y < gs@[i].atts@.len() && gname(o@, gs@[i]) == e && att_name(o@, #[trigger] gs@[i].atts@[y]) == nm;
            crate::oosbtag::lemma_unique_group_pub(o@, gs@, i, gi as int);
            assert(att_name(o@, ga[y]) != nm);
        }
        if let Some(y) = x {
            assert(att_name(o@, gs@[gi as int].atts@[y as int]) == nm);
        }
    }
    (x.is_some(), Ghost(c0 + c1 + 1))
}

/// **Where the value of the attribute `x` starts**: its first quotation mark. At most
/// `x.end - x.start + 1` steps.
pub fn vstart_x(t: &[u32], x: Att, Ghost(b): Ghost<int>) -> (r: (usize, Ghost<nat>))
    requires
        att_ok(t@, b, x),
    ensures
        r.0 == vstart(t@, x),
        x.name_end <= r.0 < x.end,
        r.1@ <= x.end - x.start + 1,
{
    let ghost w = t@.subrange(x.start as int, x.end as int);
    proof {
        crate::tagparts::lemma_att_parts(t@, b, x);
        crate::entdecl::lemma_fq(w, 0);
    }
    let mut k = x.start;
    while k < x.end && !(t[k] == 0x22 || t[k] == 0x27)
        invariant
            x.start <= k <= x.end <= t@.len(),
            w == t@.subrange(x.start as int, x.end as int),
            forall|q: int| x.start <= q < k ==> !crate::entdecl::is_quote(#[trigger] t@[q]),
            k - x.start <= crate::entdecl::fq(w, 0),
            x.start + crate::entdecl::fq(w, 0) < x.end,
            crate::entdecl::is_quote(w[crate::entdecl::fq(w, 0)]),
        decreases x.end - k,
    {
        proof {
            if k - x.start == crate::entdecl::fq(w, 0) {
                assert(w[k - x.start] == t@[k as int]);
            }
        }
        k += 1;
    }
    proof {
        let f = crate::entdecl::fq(w, 0);
        assert(w[f] == t@[x.start + f]);
        if k - x.start < f {
            assert(w[k - x.start] == t@[k as int]);
        }
    }
    (k, Ghost((x.end - x.start + 1) as nat))
}


/// `gi` is the group of the element type `n`, if there is one.
pub open spec fn group_is(o: Seq<u32>, gs: Seq<BGroup>, n: Seq<u32>, gi: Option<usize>) -> bool {
    match gi {
        Some(i) => i < gs.len() && gname(o, gs[i as int]) == n,
        None => forall|i: int| 0 <= i < gs.len() ==> gname(o, #[trigger] gs[i]) != n,
    }
}

/// **Whether the group `gi` of the element type `n` holds the name `t[a..b]`**
/// (`firstdef::in_groups`).
#[allow(clippy::too_many_arguments)]
pub fn name_in_group(o: &[u32], gs: &[BGroup], gi: Option<usize>, t: &[u32], a: usize, b: usize, Ghost(n): Ghost<Seq<u32>>, Ghost(k): Ghost<nat>) -> (r: (
    bool,
    Ghost<nat>,
))
    requires
        groups_sorted(o@, gs@),
        group_is(o@, gs@, n, gi),
        a <= b <= t@.len(),
        forall|i: int| 0 <= i < gs@.len() ==> (#[trigger] gs@[i]).atts@.len() <= k,
    ensures
        r.0 == in_groups(o@, gs@, n, t@.subrange(a as int, b as int)),
        r.1@ <= find_cost(k, b - a),
{
    let ghost nm = t@.subrange(a as int, b as int);
    let gi = match gi {
        Some(gi) => gi,
        None => {
            proof {
                if in_groups(o@, gs@, n, nm) {
                    let (i, x) = choose|i: int, x: int|
                        0 <= i < gs@.len() && 0 <= x < gs@[i].atts@.len() && gname(o@, gs@[i]) == n && att_name(o@, #[trigger] gs@[i].atts@[x]) == nm;
                    assert(gname(o@, gs@[i]) != n);
                }
                assert((clog(k) + 1) * (b - a + 3) >= 0) by (nonlinear_arith)
                    requires
                        b - a + 3 >= 0,
                ;
            }
            return (false, Ghost(1));
        },
    };
    let (x, Ghost(c1)) = crate::oosbtag::find_att(o, gs[gi].atts.as_slice(), t, a, b);
    proof {
        let ga = gs@[gi as int].atts@;
        crate::sortnames::lemma_clog_mono(ga.len() as nat, k);
        assert((clog(ga.len() as nat) + 1) * (b - a + 3) <= (clog(k) + 1) * (b - a + 3)) by (nonlinear_arith)
            requires
                clog(ga.len() as nat) <= clog(k),
                b - a + 3 >= 0,
        ;
        if x is None && in_groups(o@, gs@, n, nm) {
            let (i, y) = choose|i: int, y: int|
                0 <= i < gs@.len() && 0 <= y < gs@[i].atts@.len() && gname(o@, gs@[i]) == n && att_name(o@, #[trigger] gs@[i].atts@[y]) == nm;
            crate::oosbtag::lemma_unique_group_pub(o@, gs@, i, gi as int);
            assert(att_name(o@, ga[y]) != nm);
        }
        if let Some(y) = x {
            assert(att_name(o@, gs@[gi as int].atts@[y as int]) == nm);
        }
    }
    (x.is_some(), Ghost(c1))
}

/// The type table's groups are the attributes not declared `CDATA` (`ttab::type_table`).
pub open spec fn types_ok(o: Seq<u32>, ctx: TreeCtx, tg: Seq<BGroup>) -> bool {
    &&& groups_sorted(o, tg)
    &&& forall|n: Seq<u32>, a: Seq<u32>, ty: Seq<u32>|
        #[trigger] att_type_of(ctx.sa, ctx.x0, n, a, ty) ==> (in_groups(o, tg, n, a) == (ty != str("CDATA")))
}

/// What one specified attribute may cost, with `k` bounding the groups, `kn` the names of the
/// tables, `l` the element type's length, `d` the attribute's, and `sz` the replacement texts read.
pub open spec fn sa_cost(k: nat, kn: nat, d: int, sz: int) -> int {
    find_cost(k, d) + crate::anorm::an_cost(kn, d, sz) + 5 * d + 20
}

/// **The specified attribute `x` of a tag of element type `t[ns..ne]`** (`tree::specified_att`):
/// its name, and its value normalized for its declared type over the DTD as read; `None` when the
/// value has none. `r.1` is the length of the replacement texts read.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
#[allow(clippy::too_many_arguments)]
pub fn spec_att(
    t: &[u32],
    x: Att,
    o: &[u32],
    tg: &[BGroup],
    tgi: Option<usize>,
    nl: &crate::badnames::Names,
    ids: &[usize],
    g: &crate::getab::GeTab,
    rts: &[Option<Vec<u32>>],
    Ghost(n): Ghost<Seq<u32>>,
    Ghost(b): Ghost<int>,
    Ghost(ctx): Ghost<TreeCtx>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(k): Ghost<nat>,
) -> (r: (Option<AttX>, Ghost<nat>, Ghost<nat>))
    requires
        att_ok(t@, b, x),
        types_ok(o@, ctx, tg@),
        group_is(o@, tg@, n, tgi),
        forall|i: int| 0 <= i < tg@.len() ==> (#[trigger] tg@[i]).atts@.len() <= k,
        crate::anorm::nctx(nl, ids@, g, rts@, ctx.x, bs),
    ensures
        r.0 matches Some(a) ==> specified_att(ctx, n, att_name(t@, x), aval(t@, x), attx(a)),
        r.0 is None ==> forall|at: RawAttribute|
            !#[trigger] specified_att(ctx, n, att_name(t@, x), aval(t@, x), at),
        r.2@ <= sa_cost(k, nl.v@.len() as nat, x.end - x.start, r.1@ as int),
        crate::readle::le_meas(ctx.x, pruvo_xml_spec::interp::refscan::scan(false, pruvo_xml_spec::interp::refscan::Sc::Tag, aval(t@, x)).1, r.1@),
{
    let ghost a = att_name(t@, x);
    proof {
        crate::tagparts::lemma_att_parts(t@, b, x);
    }
    let (vs, Ghost(c0)) = vstart_x(t, x, Ghost(b));
    let (ty_not_cdata, Ghost(c1)) = name_in_group(o, tg, tgi, t, x.start, x.name_end, Ghost(n), Ghost(k));
    let ghost ty = pruvo_xml_spec::interp::attrsexist::lemma_att_type_exists(ctx.sa, ctx.x0, n, a);
    let v = slice_subrange(t, vs, x.end);
    proof {
        assert(v@ == aval(t@, x));
        crate::entdecl::lemma_value_in(|s: Seq<u32>| true, v@);
    }
    let (w, Ghost(sz), Ghost(c2), Ghost(_m)) = crate::anorm::att_norm_x(!ty_not_cdata, v, nl, ids, g, rts, Ghost(ty), Ghost(ctx.x), Ghost(bs));
    proof {
        crate::tagparts::lemma_att_parts(t@, b, x);
        crate::readle::lemma_value_arefs(v@);
    }
    let (name, Ghost(c3)) = crate::rtext::copy_span(t, x.start, x.name_end);
    proof {
        let l = x.end - x.start;
        let lv = v@.len() as int;
        let kn = nl.v@.len() as nat;
        assert((crate::anorm::nrate(kn) + 4) * (lv + sz) <= (crate::anorm::nrate(kn) + 4) * (l + sz)) by (nonlinear_arith)
            requires
                lv <= l,
        ;
        assert(find_cost(k, x.name_end - x.start) <= find_cost(k, l)) by (nonlinear_arith)
            requires
                x.name_end - x.start <= l,
                clog(k) >= 0,
        ;
    }
    match w {
        Some(w) => {
            let ra: AttX = (name, w, true);
            proof {
                assert(attx(ra).name == a && attx(ra).specified);
                assert(att_type_of(ctx.sa, ctx.x0, n, a, ty) && att_norm(ctx.x, ty, aval(t@, x), attx(ra).value));
            }
            (Some(ra), Ghost(sz), Ghost(c0 + c1 + c2 + c3 + 1))
        },
        None => {
            proof {
                assert forall|at: RawAttribute| !#[trigger] specified_att(ctx, n, a, aval(t@, x), at) by {
                    if specified_att(ctx, n, a, aval(t@, x), at) {
                        let ty2 = choose|ty2: Seq<u32>| #[trigger] att_type_of(ctx.sa, ctx.x0, n, a, ty2) && att_norm(ctx.x, ty2, aval(t@, x), at.value);
                        pruvo_xml_spec::interp::attrs::lemma_att_type_unique(ctx.sa, ctx.x0, n, a, ty, ty2);
                    }
                }
            }
            (None, Ghost(sz), Ghost(c0 + c1 + c2 + c3 + 1))
        },
    }
}


/// `out` holds the specified attributes `v[lo..hi]` of a tag of element type `n`.
pub open spec fn specs_ok(ctx: TreeCtx, t: Seq<u32>, n: Seq<u32>, v: Seq<Att>, lo: int, hi: int, out: Seq<AttX>) -> bool {
    &&& out.len() == hi - lo
    &&& forall|i: int| 0 <= i < out.len() ==> specified_att(ctx, n, att_name(t, v[lo + i]), aval(t, v[lo + i]), #[trigger] attx(out[i]))
}

/// What the specified attributes may cost, `d` long in all, `cnt` of them, reading `sz` of
/// replacement texts.
pub open spec fn spa_cost(k: nat, kn: nat, d: int, sz: int, cnt: int) -> int {
    (clog(k) + 1) * (d + 3 * cnt) + (crate::anorm::nrate(kn) + 4) * (d + sz) + 5 * d + 27 * cnt + 1
}

/// One more attribute's cost fits the loop's bound.
proof fn lemma_spa_step(k: nat, kn: nat, d: int, sz: int, cnt: int, acc: int, dz: int, szz: int, c: int)
    requires
        0 <= d,
        0 <= sz,
        0 <= cnt,
        0 <= dz,
        0 <= szz,
        acc <= spa_cost(k, kn, d, sz, cnt),
        c <= sa_cost(k, kn, dz, szz),
    ensures
        acc + c + 2 <= spa_cost(k, kn, d + dz, sz + szz, cnt + 1),
{
    let a = clog(k) + 1;
    let b = crate::anorm::nrate(kn) + 4;
    assert(a * (d + dz + 3 * (cnt + 1)) == a * (d + 3 * cnt) + a * (dz + 3)) by (nonlinear_arith);
    assert(b * (d + dz + sz + szz) == b * (d + sz) + b * (dz + szz)) by (nonlinear_arith);
}

/// The specified attribute `x` of a tag of element type `n` has no normalized value.
pub open spec fn no_spec(ctx: TreeCtx, t: Seq<u32>, n: Seq<u32>, x: Att) -> bool {
    forall|at: RawAttribute| !#[trigger] specified_att(ctx, n, att_name(t, x), aval(t, x), at)
}

/// The empty list adds up to zero.
pub open spec fn frange_empty_ok(s: Seq<nat>) -> bool {
    s.len() == 0 ==> crate::firstdef::frange(s, 0) == 0
}

/// `n` zeros.
pub open spec fn zeros(n: nat) -> Seq<nat> {
    Seq::new(n, |i: int| 0nat)
}

/// Zeros add up to zero.
proof fn lemma_zeros(n: nat)
    ensures
        crate::firstdef::frange(zeros(n), n as int) == 0,
    decreases n,
{
    if n > 0 {
        lemma_zeros((n - 1) as nat);
        crate::oosbtab::lemma_frange_same(zeros((n - 1) as nat), zeros(n), n - 1);
    }
}

/// The attributes' ends grow.
pub proof fn lemma_bd_mono(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int, y: int)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x <= y <= hi,
    ensures
        bd(v, lo, m, x) <= bd(v, lo, m, y),
    decreases y - x,
{
    if x < y {
        lemma_bd_mono(t, v, lo, hi, m, x, y - 1);
        crate::entdecl::lemma_att_spaces(t, v, lo, hi, m, y - 1);
    }
}

/// The bound grows with its sizes.
pub proof fn lemma_spa_mono(k: nat, kn: nat, d1: int, d2: int, sz: int, c1: int, c2: int)
    requires
        0 <= d1 <= d2,
        0 <= c1 <= c2,
        0 <= sz,
    ensures
        spa_cost(k, kn, d1, sz, c1) <= spa_cost(k, kn, d2, sz, c2),
{
    let a = clog(k) + 1;
    let b = crate::anorm::nrate(kn) + 4;
    assert(a * (d1 + 3 * c1) <= a * (d2 + 3 * c2)) by (nonlinear_arith)
        requires
            a >= 0,
            d1 + 3 * c1 <= d2 + 3 * c2,
    ;
    assert(b * (d1 + sz) <= b * (d2 + sz)) by (nonlinear_arith)
        requires
            b >= 0,
            d1 <= d2,
    ;
}

/// One more specified attribute.
proof fn lemma_specs_push(ctx: TreeCtx, t: Seq<u32>, n: Seq<u32>, v: Seq<Att>, lo: int, z: int, out: Seq<AttX>, ra: AttX)
    requires
        specs_ok(ctx, t, n, v, lo, z, out),
        specified_att(ctx, n, att_name(t, v[z]), aval(t, v[z]), attx(ra)),
    ensures
        specs_ok(ctx, t, n, v, lo, z + 1, out.push(ra)),
{
    hide(specified_att);
    let o1 = out.push(ra);
    assert forall|i: int| 0 <= i < o1.len() implies specified_att(ctx, n, att_name(t, v[lo + i]), aval(t, v[lo + i]), #[trigger] attx(o1[i])) by {
        if i < out.len() {
            assert(o1[i] == out[i]);
        } else {
            assert(o1[i] == ra);
            assert(lo + i == z);
        }
    }
}

/// **The specified attributes `v[lo..hi]` of a tag of element type `t[ns..ne]`**, from `m`
/// (`specs_ok`); `None` when one has no normalized value. `r.1` holds the length of the replacement
/// texts each reads.
#[verifier::spinoff_prover]
#[verifier::rlimit(500)]
#[allow(clippy::too_many_arguments, clippy::type_complexity, unused_variables)]
pub fn spec_atts(
    t: &[u32],
    v: &[Att],
    lo: usize,
    hi: usize,
    o: &[u32],
    tg: &[BGroup],
    tgi: Option<usize>,
    nl: &crate::badnames::Names,
    ids: &[usize],
    g: &crate::getab::GeTab,
    rts: &[Option<Vec<u32>>],
    Ghost(n): Ghost<Seq<u32>>,
    Ghost(m): Ghost<int>,
    Ghost(ctx): Ghost<TreeCtx>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(k): Ghost<nat>,
) -> (r: (Option<Vec<AttX>>, Ghost<Seq<nat>>, Ghost<nat>))
    requires
        atts_tile(t@, v@, lo as int, hi as int, m),
        types_ok(o@, ctx, tg@),
        group_is(o@, tg@, n, tgi),
        forall|i: int| 0 <= i < tg@.len() ==> (#[trigger] tg@[i]).atts@.len() <= k,
        crate::anorm::nctx(nl, ids@, g, rts@, ctx.x, bs),
    ensures
        r.0 matches Some(out) ==> specs_ok(ctx, t@, n, v@, lo as int, hi as int, out@),
        r.0 is None ==> exists|z: int| lo <= z < hi && #[trigger] no_spec(ctx, t@, n, v@[z]),
        r.1@.len() == hi - lo,
        forall|i: int|
            0 <= i < hi - lo ==> crate::readle::le_meas(
                ctx.x,
                pruvo_xml_spec::interp::refscan::scan(false, pruvo_xml_spec::interp::refscan::Sc::Tag, aval(t@, v@[lo + i])).1,
                #[trigger] r.1@[i],
            ),
        r.2@ <= spa_cost(
            k,
            nl.v@.len() as nat,
            bd(v@, lo as int, m, hi as int) - m,
            crate::firstdef::frange(r.1@, r.1@.len() as int) as int,
            hi - lo,
        ),
{
    hide(spa_cost);
    hide(specified_att);
    hide(crate::anorm::nctx);
    hide(types_ok);
    hide(atts_tile);
    hide(specs_ok);
    let ghost kn = nl.v@.len() as nat;
    let mut out: Vec<AttX> = Vec::new();
    let ghost mut szs: Seq<nat> = Seq::empty();
    let ghost mut cost: int = 1;
    let mut z = lo;
    proof {
        assert(lo <= hi <= v@.len()) by {
            reveal(atts_tile);
        }
        assert(bd(v@, lo as int, m, lo as int) == m);
        assert(specs_ok(ctx, t@, n, v@, lo as int, lo as int, out@)) by {
            reveal(specs_ok);
        }
        assert(frange_empty_ok(szs));
        assert(spa_cost(k, kn, 0, 0, 0) == 1) by {
            reveal(spa_cost);
            assert((clog(k) + 1) * (0 + 3 * 0) == 0) by (nonlinear_arith);
            assert((crate::anorm::nrate(kn) + 4) * (0 + 0) == 0) by (nonlinear_arith);
        }
    }
    while z < hi
        invariant
            atts_tile(t@, v@, lo as int, hi as int, m),
            lo <= z <= hi <= v@.len(),
            kn == nl.v@.len(),
                types_ok(o@, ctx, tg@),
            group_is(o@, tg@, n, tgi),
            forall|i: int| 0 <= i < tg@.len() ==> (#[trigger] tg@[i]).atts@.len() <= k,
            crate::anorm::nctx(nl, ids@, g, rts@, ctx.x, bs),
            specs_ok(ctx, t@, n, v@, lo as int, z as int, out@),
            szs.len() == z - lo,
            forall|i: int|
                0 <= i < z - lo ==> crate::readle::le_meas(
                    ctx.x,
                    pruvo_xml_spec::interp::refscan::scan(false, pruvo_xml_spec::interp::refscan::Sc::Tag, aval(t@, v@[lo + i])).1,
                    #[trigger] szs[i],
                ),
            m <= bd(v@, lo as int, m, z as int),
            0 <= cost <= spa_cost(k, kn, bd(v@, lo as int, m, z as int) - m, crate::firstdef::frange(szs, szs.len() as int) as int, z - lo),
        decreases hi - z,
    {
        let x = v[z];
        let ghost b = bd(v@, lo as int, m, z as int);
        proof {
            crate::entdecl::lemma_att_spaces(t@, v@, lo as int, hi as int, m, z as int);
            assert(att_ok(t@, b, x)) by {
                reveal(atts_tile);
            }
        }
        let (ra, Ghost(sz), Ghost(c)) = spec_att(t, x, o, tg, tgi, nl, ids, g, rts, Ghost(n), Ghost(b), Ghost(ctx), Ghost(bs), Ghost(k));
        proof {
            lemma_spa_step(k, kn, b - m, crate::firstdef::frange(szs, szs.len() as int) as int, z - lo, cost, x.end - x.start, sz as int, c as int);
            assert(b - m + (x.end - x.start) <= bd(v@, lo as int, m, z + 1) - m);
            crate::dntab::lemma_frange_cat(szs, seq![sz]);
            assert(crate::firstdef::frange(seq![sz], 1) == sz) by {
                reveal_with_fuel(crate::firstdef::frange, 2);
            }
            let ghost s2 = szs + seq![sz];
            lemma_spa_mono(
                k,
                kn,
                b - m + (x.end - x.start),
                bd(v@, lo as int, m, z + 1) - m,
                (crate::firstdef::frange(szs, szs.len() as int) + sz) as int,
                z + 1 - lo,
                z + 1 - lo,
            );
            cost = cost + c + 2;
            assert forall|i: int|
                0 <= i < z + 1 - lo implies crate::readle::le_meas(
                    ctx.x,
                    pruvo_xml_spec::interp::refscan::scan(false, pruvo_xml_spec::interp::refscan::Sc::Tag, aval(t@, v@[lo + i])).1,
                    #[trigger] s2[i],
                ) by {
                if i < z - lo {
                    assert(s2[i] == szs[i]);
                } else {
                    assert(s2[i] == sz);
                    assert(lo + i == z);
                }
            }
            szs = s2;
        }
        match ra {
            Some(ra) => {
                let ghost o0 = out@;
                out.push(ra);
                proof {
                    lemma_specs_push(ctx, t@, n, v@, lo as int, z as int, o0, ra);
                    assert(out@ == o0.push(ra));
                }
            },
            None => {
                let ghost zs = zeros((hi - z - 1) as nat);
                proof {
                    assert(lo <= z < hi);
                    assert(no_spec(ctx, t@, n, v@[z as int]));
                    lemma_bd_mono(t@, v@, lo as int, hi as int, m, z + 1, hi as int);
                    crate::dntab::lemma_frange_cat(szs, zs);
                    lemma_zeros(zs.len());
                    lemma_spa_mono(
                        k,
                        kn,
                        bd(v@, lo as int, m, z + 1) - m,
                        bd(v@, lo as int, m, hi as int) - m,
                        crate::firstdef::frange(szs, szs.len() as int) as int,
                        z + 1 - lo,
                        hi - lo,
                    );
                }
                proof {
                    let s3 = szs + zs;
                    assert forall|i: int|
                        0 <= i < hi - lo implies crate::readle::le_meas(
                            ctx.x,
                            pruvo_xml_spec::interp::refscan::scan(false, pruvo_xml_spec::interp::refscan::Sc::Tag, aval(t@, v@[lo + i])).1,
                            #[trigger] s3[i],
                        ) by {
                        if i < szs.len() {
                            assert(s3[i] == szs[i]);
                        } else {
                            crate::readle::lemma_le_meas_zero(
                                ctx.x,
                                pruvo_xml_spec::interp::refscan::scan(false, pruvo_xml_spec::interp::refscan::Sc::Tag, aval(t@, v@[lo + i])).1,
                            );
                            assert(s3[i] == zs[i - szs.len()]);
                        }
                    }
                }
                return (None, Ghost(szs + zs), Ghost(cost as nat));
            },
        }
        z += 1;
    }
    (Some(out), Ghost(szs), Ghost(cost as nat))
}

} // verus!
