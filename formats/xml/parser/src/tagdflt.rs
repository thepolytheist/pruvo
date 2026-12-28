//! The defaulted attributes of a start tag (decision 0018, step 6: the tree; `tree::tag_attributes`,
//! decision 0012, point 3): the defaults of its element type's group (`dntab::dn_table`) whose names
//! it does not specify, in the order they bind (`dorder::group_orders`).

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::{att_name, atts_tile, bd};
#[cfg(verus_only)]
use crate::firstdef::{gname, in_groups, strict};
#[cfg(verus_only)]
use crate::oosbtab::groups_sorted;
#[cfg(verus_only)]
use crate::sortnames::{clog, spans_ok};
#[cfg(verus_only)]
use crate::tagatts::{find_cost, group_is};
#[cfg(verus_only)]
use pruvo_xml_spec::defaults::{att_default_of, has_default};
use pruvo_xml_spec::interp::attrs::AttX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::attrs::{attx, key_lt};
#[cfg(verus_only)]
use pruvo_xml_spec::normalize::{att_norm, att_type_of};
#[cfg(verus_only)]
use pruvo_xml_spec::params::dtd_roots;
use pruvo_xml_spec::tree::TreeCtx;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{RawAttribute, default_at, defaulted_att};
use vstd::prelude::*;

verus! {

/// The names the attributes `v[lo..hi]` of a tag specify.
pub open spec fn snames(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int) -> Seq<Seq<u32>> {
    Seq::new((hi - lo) as nat, |i: int| att_name(t, v[lo + i]))
}

/// `ds` are the defaulted attributes of an element of type `n` whose tag specifies the names `sp`,
/// their bindings at `ks` and `pos`: the tail of `tree::tag_attributes`.
pub open spec fn dlist_ok(ctx: TreeCtx, n: Seq<u32>, sp: Seq<Seq<u32>>, ds: Seq<RawAttribute>, ks: Seq<int>, pos: Seq<int>) -> bool {
    &&& ks.len() == ds.len() && pos.len() == ds.len()
    &&& forall|i: int| 0 <= i < ds.len() ==> !sp.contains(#[trigger] ds[i].name)
    &&& forall|i: int| 0 <= i < ds.len() ==> #[trigger] defaulted_att(ctx, n, ds[i].name, ks[i], ds[i]) && default_at(ctx, n, ds[i].name, ks[i], pos[i])
    &&& forall|a: Seq<u32>| has_default(ctx.sa, ctx.x0, n, a) && !sp.contains(a) ==> exists|i: int| 0 <= i < ds.len() && #[trigger] ds[i].name == a
    &&& forall|i: int, j: int| 0 <= i < j < ds.len() ==> #[trigger] ks[i] < #[trigger] ks[j] || (ks[i] == ks[j] && pos[i] < pos[j])
}

/// Some specified name of `v[lo..z]` is `a`.
pub open spec fn in_sp(t: Seq<u32>, v: Seq<Att>, lo: int, z: int, a: Seq<u32>) -> bool {
    exists|z2: int| lo <= z2 < z && #[trigger] att_name(t, v[z2]) == a
}

/// `in_sp` is `snames` containing the name.
pub proof fn lemma_in_sp(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, a: Seq<u32>)
    requires
        lo <= hi,
    ensures
        in_sp(t, v, lo, hi, a) == snames(t, v, lo, hi).contains(a),
{
    let sp = snames(t, v, lo, hi);
    if in_sp(t, v, lo, hi, a) {
        let z2 = choose|z2: int| lo <= z2 < hi && #[trigger] att_name(t, v[z2]) == a;
        assert(sp[z2 - lo] == a);
    }
    if sp.contains(a) {
        let i = choose|i: int| 0 <= i < sp.len() && sp[i] == a;
        assert(att_name(t, v[lo + i]) == a);
    }
}

/// The entries `mk` marks.
pub open spec fn mset(mk: Seq<bool>) -> vstd::set::Set<int> {
    vstd::set_lib::set_int_range(0, mk.len() as int).filter(|i: int| mk[i])
}

/// The marked entries are finitely many, at most all.
pub proof fn lemma_mset_finite(mk: Seq<bool>)
    ensures
        mset(mk).len() <= mk.len(),
{
    vstd::set_lib::lemma_int_range(0, mk.len() as int);
    assert(mset(mk).subset_of(vstd::set_lib::set_int_range(0, mk.len() as int)));
    vstd::set_lib::lemma_len_subset(mset(mk), vstd::set_lib::set_int_range(0, mk.len() as int));
}

/// Marking one more entry marks at most one more.
proof fn lemma_mset_mark(mk: Seq<bool>, i: int)
    requires
        0 <= i < mk.len(),
    ensures
        mset(mk.update(i, true)).len() <= mset(mk).len() + 1,
{
    lemma_mset_finite(mk);
    assert(mset(mk.update(i, true)) =~= mset(mk).insert(i));
    lemma_mset_finite(mk.update(i, true));
}

/// **Which entries of the group `ga` the tag specifies**: `r[x]` when some attribute of
/// `v[lo..hi]` has entry `x`'s name. At most `2 * |ga| + 1` steps (a step and a push per entry)
/// plus a lookup per attribute.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
#[allow(unused_variables, clippy::too_many_arguments)]
pub fn marks(o: &[u32], ga: &[Att], t: &[u32], v: &[Att], lo: usize, hi: usize, Ghost(m): Ghost<int>, Ghost(k): Ghost<nat>) -> (r: (Vec<bool>, Ghost<nat>))
    requires
        atts_tile(t@, v@, lo as int, hi as int, m),
        strict(o@, ga@),
        spans_ok(o@, ga@, 0, ga@.len() as int),
        ga@.len() <= k,
    ensures
        r.0@.len() == ga@.len(),
        forall|x: int| 0 <= x < ga@.len() ==> #[trigger] r.0@[x] == in_sp(t@, v@, lo as int, hi as int, att_name(o@, ga@[x])),
        r.1@ <= 2 * ga@.len() + 2 + (hi - lo) * (1 + find_cost(k, 0)) + (clog(k) + 1) * (bd(v@, lo as int, m, hi as int) - m),
        mset(r.0@).len() <= hi - lo,
{
    hide(atts_tile);
    let n = ga.len();
    let mut mk: Vec<bool> = Vec::new();
    let mut x: usize = 0;
    while x < n
        invariant
            n == ga@.len(),
            x <= n,
            mk@.len() == x,
            forall|y: int| 0 <= y < x ==> !#[trigger] mk@[y],
        decreases n - x,
    {
        mk.push(false);
        x += 1;
    }
    let ghost c0 = 2 * n as int + 1;
    proof {
        assert(lo <= hi <= v@.len() && m == bd(v@, lo as int, m, lo as int)) by {
            reveal(atts_tile);
        }
        assert forall|y: int| 0 <= y < n implies #[trigger] mk@[y] == in_sp(t@, v@, lo as int, lo as int, att_name(o@, ga@[y])) by {}
        assert(mset(mk@) =~= vstd::set::Set::<int>::empty());
    }
    let mut z = lo;
    let ghost mut cost: int = c0;
    while z < hi
        invariant
            atts_tile(t@, v@, lo as int, hi as int, m),
            lo <= z <= hi <= v@.len(),
            n == ga@.len(),
            n <= k,
            strict(o@, ga@),
            spans_ok(o@, ga@, 0, n as int),
            mk@.len() == n,
            forall|y: int| 0 <= y < n ==> #[trigger] mk@[y] == in_sp(t@, v@, lo as int, z as int, att_name(o@, ga@[y])),
            m <= bd(v@, lo as int, m, z as int),
            0 <= cost <= c0 + (z - lo) * (1 + find_cost(k, 0)) + (clog(k) + 1) * (bd(v@, lo as int, m, z as int) - m),
            mset(mk@).len() <= z - lo,
        decreases hi - z,
    {
        let a = v[z];
        proof {
            crate::entdecl::lemma_att_spaces(t@, v@, lo as int, hi as int, m, z as int);
            assert(a.start <= a.name_end <= a.end <= t@.len()) by {
                reveal(atts_tile);
                assert(crate::atts::att_ok(t@, bd(v@, lo as int, m, z as int), a));
            }
        }
        let (fx, Ghost(c)) = crate::oosbtag::find_att(o, ga, t, a.start, a.name_end);
        let ghost mk0 = mk@;
        if let Some(fx) = fx {
            proof {
                lemma_mset_mark(mk@, fx as int);
            }
            mk.set(fx, true);
        }
        proof {
            let nm = att_name(t@, a);
            assert forall|y: int| 0 <= y < n implies #[trigger] mk@[y] == in_sp(t@, v@, lo as int, z + 1, att_name(o@, ga@[y])) by {
                let ny = att_name(o@, ga@[y]);
                if in_sp(t@, v@, lo as int, z + 1, ny) && !in_sp(t@, v@, lo as int, z as int, ny) {
                    let z2 = choose|z2: int| lo <= z2 < z + 1 && #[trigger] att_name(t@, v@[z2]) == ny;
                    assert(z2 == z);
                    assert(nm == ny);
                    if let Some(f) = fx {
                        if f != y {
                            if (f as int) < y {
                                assert(att_name(o@, ga@[f as int]) != att_name(o@, ga@[y]));
                            } else {
                                assert(att_name(o@, ga@[y]) != att_name(o@, ga@[f as int]));
                            }
                        }
                    }
                }
                if in_sp(t@, v@, lo as int, z as int, ny) {
                    let z2 = choose|z2: int| lo <= z2 < z && #[trigger] att_name(t@, v@[z2]) == ny;
                    assert(lo <= z2 < z + 1 && att_name(t@, v@[z2]) == ny);
                }
                if let Some(f) = fx {
                    if f == y {
                        assert(lo <= z < z + 1 && att_name(t@, v@[z as int]) == ny);
                    }
                }
            }
            let l = a.name_end - a.start;
            let ln = clog(ga@.len() as nat) + 1;
            crate::sortnames::lemma_clog_mono(ga@.len() as nat, k);
            assert(ln * (l + 3) <= (clog(k) + 1) * l + (clog(k) + 1) * 3) by (nonlinear_arith)
                requires
                    ln <= clog(k) + 1,
                    l >= 0,
            ;
            assert(l <= bd(v@, lo as int, m, z + 1) - bd(v@, lo as int, m, z as int));
            assert((clog(k) + 1) * (bd(v@, lo as int, m, z as int) - m) + (clog(k) + 1) * l <= (clog(k) + 1) * (bd(v@, lo as int, m, z + 1)
                - m)) by (nonlinear_arith)
                requires
                    l <= bd(v@, lo as int, m, z + 1) - bd(v@, lo as int, m, z as int),
                    clog(k) >= 0,
            ;
            assert(find_cost(k, 0) == (clog(k) + 1) * 3 + 1);
            let f0 = 1 + find_cost(k, 0);
            assert((z + 1 - lo) * f0 == (z - lo) * f0 + f0) by (nonlinear_arith);
            cost = cost + c + 1;
        }
        z += 1;
    }
    (mk, Ghost(cost as nat))
}


/// The total length of the names and values of `out`.
pub open spec fn alen(out: Seq<AttX>) -> int
    decreases out.len(),
{
    if out.len() == 0 {
        0
    } else {
        alen(out.drop_last()) + out.last().0@.len() + out.last().1@.len()
    }
}

/// What the group `ga` of the defaults of `n` gives a tag that specifies the names `sp`, marked in
/// `mk`: each entry's default, its value in `vals` and its binding in `kp`, in order.
pub open spec fn dgroup_ok(
    o: Seq<u32>,
    ctx: TreeCtx,
    n: Seq<u32>,
    sp: Seq<Seq<u32>>,
    ga: Seq<Att>,
    ordl: Seq<usize>,
    mk: Seq<bool>,
    vals: Seq<Option<Vec<u32>>>,
    kp: Seq<(int, int)>,
) -> bool {
    &&& crate::dorder::by_place(ga, ordl)
    &&& mk.len() == ga.len()
    &&& forall|x: int| 0 <= x < ga.len() ==> #[trigger] mk[x] == sp.contains(att_name(o, ga[x]))
    &&& kp.len() == vals.len()
    &&& forall|x: int|
        0 <= x < ga.len() ==> (#[trigger] ga[x]).end < vals.len() && crate::dntab::dentry_ok(
            ctx,
            n,
            att_name(o, ga[x]),
            vals[ga[x].end as int],
            kp[ga[x].end as int],
        )
    &&& forall|f1: int, f2: int| 0 <= f1 < f2 < kp.len() ==> key_lt(#[trigger] kp[f1].0, kp[f1].1, #[trigger] kp[f2].0, kp[f2].1)
    &&& forall|a: Seq<u32>| #[trigger] has_default(ctx.sa, ctx.x0, n, a) ==> exists|x: int| 0 <= x < ga.len() && att_name(o, #[trigger] ga[x]) == a
    &&& forall|x: int| 0 <= x < ga.len() ==> (#[trigger] ga[x]).start <= ga[x].name_end <= o.len()
}

/// The first three parts of `dlist_ok`, and the order.
pub open spec fn dl_part(ctx: TreeCtx, n: Seq<u32>, sp: Seq<Seq<u32>>, ds: Seq<RawAttribute>, ks: Seq<int>, pos: Seq<int>) -> bool {
    &&& ks.len() == ds.len() && pos.len() == ds.len()
    &&& forall|i: int| 0 <= i < ds.len() ==> !sp.contains(#[trigger] ds[i].name)
    &&& forall|i: int| 0 <= i < ds.len() ==> #[trigger] defaulted_att(ctx, n, ds[i].name, ks[i], ds[i]) && default_at(ctx, n, ds[i].name, ks[i], pos[i])
    &&& forall|i: int, j: int| 0 <= i < j < ds.len() ==> #[trigger] ks[i] < #[trigger] ks[j] || (ks[i] == ks[j] && pos[i] < pos[j])
}

/// One more default.
#[verifier::spinoff_prover]
proof fn lemma_dl_push(ctx: TreeCtx, n: Seq<u32>, sp: Seq<Seq<u32>>, ds: Seq<RawAttribute>, ks: Seq<int>, pos: Seq<int>, d: RawAttribute, k: int, p: int)
    requires
        dl_part(ctx, n, sp, ds, ks, pos),
        !sp.contains(d.name),
        defaulted_att(ctx, n, d.name, k, d) && default_at(ctx, n, d.name, k, p),
        forall|i: int| 0 <= i < ds.len() ==> key_lt(#[trigger] ks[i], pos[i], k, p),
    ensures
        dl_part(ctx, n, sp, ds.push(d), ks.push(k), pos.push(p)),
{
    hide(defaulted_att);
    hide(default_at);
    let (ds1, ks1, pos1) = (ds.push(d), ks.push(k), pos.push(p));
    assert forall|i: int| 0 <= i < ds1.len() implies !sp.contains(#[trigger] ds1[i].name) by {
        if i < ds.len() {
            assert(ds1[i] == ds[i]);
        }
    }
    assert forall|i: int| 0 <= i < ds1.len() implies #[trigger] defaulted_att(ctx, n, ds1[i].name, ks1[i], ds1[i]) && default_at(
        ctx,
        n,
        ds1[i].name,
        ks1[i],
        pos1[i],
    ) by {
        if i < ds.len() {
            assert(ds1[i] == ds[i] && ks1[i] == ks[i] && pos1[i] == pos[i]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < ds1.len() implies #[trigger] ks1[i] < #[trigger] ks1[j] || (ks1[i] == ks1[j] && pos1[i]
        < pos1[j]) by {
        if j < ds.len() {
            assert(ks1[i] == ks[i] && ks1[j] == ks[j] && pos1[i] == pos[i] && pos1[j] == pos[j]);
        } else {
            assert(ks1[i] == ks[i] && pos1[i] == pos[i]);
            assert(key_lt(ks[i], pos[i], k, p));
        }
    }
}

/// An entry with a normalized value gives its default.
proof fn lemma_entry_att(ctx: TreeCtx, n: Seq<u32>, a: Seq<u32>, w: Option<Vec<u32>>, kpf: (int, int), d: RawAttribute)
    requires
        crate::dntab::dentry_ok(ctx, n, a, w, kpf),
        w is Some,
        d.name == a,
        !d.specified,
        d.value == w->Some_0@,
    ensures
        defaulted_att(ctx, n, a, kpf.0, d),
        default_at(ctx, n, a, kpf.0, kpf.1),
        has_default(ctx.sa, ctx.x0, n, a),
{
    let rs = dtd_roots(ctx.sa, ctx.x0);
    let v = choose|v: Seq<u32>|
        #[trigger] att_default_of(ctx.sa, ctx.x0, n, a, kpf.0, v) && default_at(ctx, n, a, kpf.0, kpf.1) && (forall|t: Seq<u32>, w2: Seq<u32>|
            att_type_of(ctx.sa, ctx.x0, n, a, t) && #[trigger] att_norm(rs[kpf.0].0, t, v, w2) ==> (w matches Some(wv) && w2 == wv@)) && (
        w matches Some(wv) ==> forall|t: Seq<u32>| #[trigger] att_type_of(ctx.sa, ctx.x0, n, a, t) ==> att_norm(rs[kpf.0].0, t, v, wv@));
    let ty = pruvo_xml_spec::interp::attrsexist::lemma_att_type_exists(ctx.sa, ctx.x0, n, a);
    assert(att_norm(rs[kpf.0].0, ty, v, d.value));
}

/// An entry without a normalized value leaves the tag no defaults.
proof fn lemma_entry_none(ctx: TreeCtx, n: Seq<u32>, sp: Seq<Seq<u32>>, a: Seq<u32>, w: Option<Vec<u32>>, kpf: (int, int))
    requires
        crate::dntab::dentry_ok(ctx, n, a, w, kpf),
        w is None,
        !sp.contains(a),
    ensures
        forall|ds: Seq<RawAttribute>, ks: Seq<int>, pos: Seq<int>| !#[trigger] dlist_ok(ctx, n, sp, ds, ks, pos),
{
    let rs = dtd_roots(ctx.sa, ctx.x0);
    let v = choose|v: Seq<u32>|
        #[trigger] att_default_of(ctx.sa, ctx.x0, n, a, kpf.0, v) && default_at(ctx, n, a, kpf.0, kpf.1) && (forall|t: Seq<u32>, w2: Seq<u32>|
            att_type_of(ctx.sa, ctx.x0, n, a, t) && #[trigger] att_norm(rs[kpf.0].0, t, v, w2) ==> (w matches Some(wv) && w2 == wv@)) && (
        w matches Some(wv) ==> forall|t: Seq<u32>| #[trigger] att_type_of(ctx.sa, ctx.x0, n, a, t) ==> att_norm(rs[kpf.0].0, t, v, wv@));
    assert(has_default(ctx.sa, ctx.x0, n, a));
    assert forall|ds: Seq<RawAttribute>, ks: Seq<int>, pos: Seq<int>| !#[trigger] dlist_ok(ctx, n, sp, ds, ks, pos) by {
        if dlist_ok(ctx, n, sp, ds, ks, pos) {
            let i = choose|i: int| 0 <= i < ds.len() && #[trigger] ds[i].name == a;
            assert(defaulted_att(ctx, n, ds[i].name, ks[i], ds[i]));
            let (v2, t2) = choose|v2: Seq<u32>, t2: Seq<u32>|
                #![trigger att_default_of(ctx.sa, ctx.x0, n, a, ks[i], v2), att_type_of(ctx.sa, ctx.x0, n, a, t2)]
                att_default_of(ctx.sa, ctx.x0, n, a, ks[i], v2) && att_type_of(ctx.sa, ctx.x0, n, a, t2) && att_norm(
                    rs[ks[i]].0,
                    t2,
                    v2,
                    ds[i].value,
                );
            pruvo_xml_spec::interp::attrs::lemma_default_of_unique(ctx.sa, ctx.x0, n, a, kpf.0, v, ks[i], v2);
            assert(att_norm(rs[kpf.0].0, t2, v, ds[i].value));
        }
    }
}

/// Appending an attribute adds its lengths.
proof fn lemma_alen_push(out: Seq<AttX>, a: AttX)
    ensures
        alen(out.push(a)) == alen(out) + a.0@.len() + a.1@.len(),
{
    assert(out.push(a).drop_last() =~= out);
}

/// **The defaults of the group `ga` that a tag specifying the names `sp` (marked in `mk`)
/// receives, in the order they bind** (`dlist_ok`); `None` when one has no normalized value, so
/// the tag has no attributes. `r.1` is the list built, whole or up to the failure, whose lengths
/// bound the cost.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn dflt_list(
    o: &[u32],
    ga: &[Att],
    ordl: &[usize],
    mk: &[bool],
    vals: &[Option<Vec<u32>>],
    Ghost(ctx): Ghost<TreeCtx>,
    Ghost(n): Ghost<Seq<u32>>,
    Ghost(sp): Ghost<Seq<Seq<u32>>>,
    Ghost(kp): Ghost<Seq<(int, int)>>,
) -> (r: (Option<Vec<AttX>>, Ghost<Seq<AttX>>, Ghost<Seq<int>>, Ghost<Seq<int>>, Ghost<nat>))
    requires
        dgroup_ok(o@, ctx, n, sp, ga@, ordl@, mk@, vals@, kp),
    ensures
        r.0 matches Some(out) ==> out@ == r.1@ && dlist_ok(ctx, n, sp, pruvo_xml_spec::interp::attrs::attxs(out@), r.2@, r.3@),
        r.0 is None ==> forall|ds: Seq<RawAttribute>, ks: Seq<int>, pos: Seq<int>| !#[trigger] dlist_ok(ctx, n, sp, ds, ks, pos),
        r.1@.len() <= ordl@.len(),
        r.4@ <= 2 * ordl@.len() + 1 + 4 * alen(r.1@) + 34 * r.1@.len(),
        r.0 is Some ==> ordl@.len() <= r.1@.len() + mset(mk@).len(),
{
    hide(defaulted_att);
    hide(default_at);
    hide(crate::dntab::dentry_ok);
    hide(dl_part);
    let ghost rs = dtd_roots(ctx.sa, ctx.x0);
    let mut out: Vec<AttX> = Vec::new();
    let ghost mut ks: Seq<int> = Seq::empty();
    let ghost mut pos: Seq<int> = Seq::empty();
    let ghost mut fs: Seq<int> = Seq::empty();
    let ghost mut cost: int = 1;
    let ghost mut ms: vstd::set::Set<int> = vstd::set::Set::<int>::empty();
    proof {
        lemma_mset_finite(mk@);
        assert(dl_part(ctx, n, sp, pruvo_xml_spec::interp::attrs::attxs(out@), ks, pos)) by {
            reveal(dl_part);
        }
    }
    let mut r: usize = 0;
    while r < ordl.len()
        invariant
            dgroup_ok(o@, ctx, n, sp, ga@, ordl@, mk@, vals@, kp),
            r <= ordl@.len(),
            out@.len() <= r,
            ks.len() == out@.len() && pos.len() == out@.len() && fs.len() == out@.len(),
            dl_part(ctx, n, sp, pruvo_xml_spec::interp::attrs::attxs(out@), ks, pos),
            forall|i: int| 0 <= i < out@.len() ==> exists|r2: int| 0 <= r2 < r && #[trigger] fs[i] == ga@[ordl@[r2] as int].end,
            forall|i: int| 0 <= i < out@.len() ==> 0 <= #[trigger] fs[i] < kp.len() && ks[i] == kp[fs[i]].0 && pos[i] == kp[fs[i]].1,
            forall|r2: int|
                0 <= r2 < r && !#[trigger] mk@[ordl@[r2] as int] ==> exists|i: int|
                    0 <= i < out@.len() && pruvo_xml_spec::interp::attrs::attxs(out@)[i].name == att_name(o@, ga@[ordl@[r2] as int]),
            0 <= cost <= 2 * r + 1 + 4 * alen(out@) + 34 * out@.len(),
            ms.subset_of(mset(mk@)),
            forall|i: int| #[trigger] ms.contains(i) ==> exists|r2: int| 0 <= r2 < r && ordl@[r2] as int == i,
            r <= out@.len() + ms.len(),
        decreases ordl@.len() - r,
    {
        let x = ordl[r];
        proof {
            assert(ordl@[r as int] < ga@.len());
        }
        if !mk[x] {
            let f = ga[x].end;
            let ghost a = att_name(o@, ga@[x as int]);
            proof {
                assert(f < vals@.len() && crate::dntab::dentry_ok(ctx, n, a, vals@[f as int], kp[f as int]));
                assert(!sp.contains(a));
            }
            match &vals[f] {
                Some(w) => {
                    let (name, Ghost(c1)) = crate::rtext::copy_span(o, ga[x].start, ga[x].name_end);
                    let (val, Ghost(c2)) = crate::rtext::copy_span(w.as_slice(), 0, w.len());
                    let ra: AttX = (name, val, false);
                    let ghost out0 = out@;
                    let ghost kpf = kp[f as int];
                    proof {
                        assert(val@ =~= w@);
                        lemma_entry_att(ctx, n, a, vals@[f as int], kpf, attx(ra));
                        // The places before come earlier in the order, so bind earlier.
                        assert forall|i: int| 0 <= i < out0.len() implies key_lt(#[trigger] ks[i], pos[i], kpf.0, kpf.1) by {
                            let r2 = choose|r2: int| 0 <= r2 < r && #[trigger] fs[i] == ga@[ordl@[r2] as int].end;
                            assert(ga@[ordl@[r2] as int].end < ga@[ordl@[r as int] as int].end);
                        }
                        lemma_dl_push(ctx, n, sp, pruvo_xml_spec::interp::attrs::attxs(out0), ks, pos, attx(ra), kpf.0, kpf.1);
                        lemma_alen_push(out0, ra);
                    }
                    out.push(ra);
                    proof {
                        assert(pruvo_xml_spec::interp::attrs::attxs(out@) =~= pruvo_xml_spec::interp::attrs::attxs(out0).push(attx(ra)));
                        let fs0 = fs;
                        ks = ks.push(kpf.0);
                        pos = pos.push(kpf.1);
                        fs = fs.push(f as int);
                        assert forall|i: int| 0 <= i < out@.len() implies exists|r2: int|
                            0 <= r2 < r + 1 && #[trigger] fs[i] == ga@[ordl@[r2] as int].end by {
                            if i < out0.len() {
                                assert(fs[i] == fs0[i]);
                                let r2 = choose|r2: int| 0 <= r2 < r && #[trigger] fs0[i] == ga@[ordl@[r2] as int].end;
                                assert(0 <= r2 < r + 1 && fs[i] == ga@[ordl@[r2] as int].end);
                            } else {
                                assert(fs[i] == ga@[ordl@[r as int] as int].end);
                            }
                        }
                        assert forall|r2: int|
                            0 <= r2 < r + 1 && !#[trigger] mk@[ordl@[r2] as int] implies exists|i: int|
                                0 <= i < out@.len() && pruvo_xml_spec::interp::attrs::attxs(out@)[i].name == att_name(o@, ga@[ordl@[r2] as int]) by {
                            if r2 < r {
                                let i = choose|i: int|
                                    0 <= i < out0.len() && pruvo_xml_spec::interp::attrs::attxs(out0)[i].name == att_name(o@, ga@[ordl@[r2] as int]);
                                assert(pruvo_xml_spec::interp::attrs::attxs(out@)[i] == pruvo_xml_spec::interp::attrs::attxs(out0)[i]);
                            } else {
                                assert(pruvo_xml_spec::interp::attrs::attxs(out@)[out0.len() as int].name == a);
                            }
                        }
                        cost = cost + c1 + c2 + 2;
                    }
                },
                None => {
                    proof {
                        lemma_entry_none(ctx, n, sp, a, vals@[f as int], kp[f as int]);
                    }
                    return (None, Ghost(out@), Ghost(ks), Ghost(pos), Ghost(cost as nat));
                },
            }
        } else {
            proof {
                cost = cost + 2;
                let i = ordl@[r as int] as int;
                if ms.contains(i) {
                    let r2 = choose|r2: int| 0 <= r2 < r && ordl@[r2] as int == i;
                    assert(ga@[ordl@[r2] as int].end < ga@[ordl@[r as int] as int].end);
                }
                let ms0 = ms;
                ms = ms.insert(i);
                assert forall|j: int| #[trigger] ms.contains(j) implies exists|r2: int| 0 <= r2 < r + 1 && ordl@[r2] as int == j by {
                    if j != i {
                        assert(ms0.contains(j));
                        let r2 = choose|r2: int| 0 <= r2 < r && ordl@[r2] as int == j;
                        assert(0 <= r2 < r + 1 && ordl@[r2] as int == j);
                    } else {
                        assert(ordl@[r as int] as int == j);
                    }
                }
                assert(ms.len() == ms0.len() + 1);
            }
        }
        r += 1;
    }
    proof {
        reveal(dl_part);
        let ds = pruvo_xml_spec::interp::attrs::attxs(out@);
        assert forall|a: Seq<u32>| has_default(ctx.sa, ctx.x0, n, a) && !sp.contains(a) implies exists|i: int|
            0 <= i < ds.len() && #[trigger] ds[i].name == a by {
            let x = choose|x: int| 0 <= x < ga@.len() && att_name(o@, #[trigger] ga@[x]) == a;
            assert(ordl@.contains(x as usize));
            let r2 = choose|r2: int| 0 <= r2 < ordl@.len() && ordl@[r2] == x as usize;
            assert(!mk@[ordl@[r2] as int]);
        }
        vstd::set_lib::lemma_len_subset(ms, mset(mk@));
    }
    (Some(out), Ghost(out@), Ghost(ks), Ghost(pos), Ghost(cost as nat))
}

} // verus!
