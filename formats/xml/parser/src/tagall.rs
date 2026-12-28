//! A start tag's whole attribute list (decision 0018, step 6: the tree; `tree::tag_attributes`):
//! the specified attributes (`tagatts::spec_atts`), then the defaults it receives
//! (`tagdflt::dflt_list`).

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::att_name;
use crate::firstdef::BGroup;
#[cfg(verus_only)]
use crate::tagatts::{no_spec, specs_ok};
#[cfg(verus_only)]
use crate::tagdflt::{dlist_ok, snames};
#[cfg(verus_only)]
use crate::tagparts::{aval, pairs, tps};
use pruvo_xml_spec::interp::attrs::AttX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::attrs::{attx, attxs};
use pruvo_xml_spec::tree::TreeCtx;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{RawAttribute, tag_attributes, tag_parts_t};
use vstd::prelude::*;

verus! {

/// The parts of a tag at even places `2i` name its `i`th attribute, at odd ones give its value.
proof fn lemma_pairs_at(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, i: int)
    requires
        0 <= i < hi - lo,
    ensures
        pairs(t, v, lo, hi)[2 * i] == att_name(t, v[lo + i]),
        pairs(t, v, lo, hi)[2 * i + 1] == aval(t, v[lo + i]),
{
    assert((2 * i) % 2 == 0 && (2 * i) / 2 == i) by (nonlinear_arith)
        requires
            i >= 0,
    ;
    assert((2 * i + 1) % 2 == 1 && (2 * i + 1) / 2 == i) by (nonlinear_arith)
        requires
            i >= 0,
    ;
}

/// The names a tag with parts `tps` specifies are `snames`.
proof fn lemma_specified(t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int)
    requires
        lo <= hi,
    ensures
        ({
            let ps = tps(t, i, m, v, lo, hi);
            let mm = ((ps.len() - 1) / 2) as int;
            &&& ps.len() >= 1
            &&& mm == hi - lo
            &&& Seq::new(mm as nat, |q: int| ps[1 + 2 * q]) == snames(t, v, lo, hi)
            &&& forall|q: int| 0 <= q < mm ==> ps[1 + 2 * q] == att_name(t, #[trigger] v[lo + q]) && ps[2 + 2 * q] == aval(t, v[lo + q])
        }),
{
    let ps = tps(t, i, m, v, lo, hi);
    assert(ps.len() == 1 + 2 * (hi - lo));
    assert((ps.len() - 1) / 2 == hi - lo) by (nonlinear_arith)
        requires
            ps.len() == 1 + 2 * (hi - lo),
            hi - lo >= 0,
    ;
    let mm = hi - lo;
    assert forall|q: int| 0 <= q < mm implies ps[1 + 2 * q] == att_name(t, #[trigger] v[lo + q]) && ps[2 + 2 * q] == aval(t, v[lo + q]) by {
        lemma_pairs_at(t, v, lo, hi, q);
        assert(ps[1 + 2 * q] == pairs(t, v, lo, hi)[2 * q]);
        assert(ps[2 + 2 * q] == pairs(t, v, lo, hi)[2 * q + 1]);
    }
    assert(Seq::new(mm as nat, |q: int| ps[1 + 2 * q]) =~= snames(t, v, lo, hi));
}

/// **A tag's specified attributes and the defaults it receives are its attributes.**
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_tag_ok(
    ctx: TreeCtx,
    t: Seq<u32>,
    i: int,
    m: int,
    v: Seq<Att>,
    lo: int,
    hi: int,
    cl: Seq<u32>,
    j: int,
    so: Seq<AttX>,
    dlo: Seq<AttX>,
    ks: Seq<int>,
    pos: Seq<int>,
)
    requires
        crate::tags::tag_parts(t, i, m, v, lo, hi, cl, j),
        specs_ok(ctx, t, t.subrange(i + 1, m), v, lo, hi, so),
        dlist_ok(ctx, t.subrange(i + 1, m), snames(t, v, lo, hi), attxs(dlo), ks, pos),
    ensures
        tag_attributes(ctx, t.subrange(i, j), t.subrange(i + 1, m), attxs(so + dlo)),
{
    hide(pruvo_xml_spec::tree::specified_att);
    hide(pruvo_xml_spec::tree::defaulted_att);
    hide(pruvo_xml_spec::tree::default_at);
    let n = t.subrange(i + 1, m);
    let ps = tps(t, i, m, v, lo, hi);
    let ats = attxs(so + dlo);
    let ds = attxs(dlo);
    assert(lo <= hi) by {
        reveal(crate::atts::atts_tile);
    }
    crate::tagparts::lemma_tag_parts(t, i, m, v, lo, hi, cl, j);
    lemma_specified(t, i, m, v, lo, hi);
    let mm = hi - lo;
    let sp = snames(t, v, lo, hi);
    assert(ats.len() == so.len() + dlo.len());
    assert forall|q: int| 0 <= q < mm implies pruvo_xml_spec::tree::specified_att(ctx, n, ps[1 + 2 * q], ps[2 + 2 * q], #[trigger] ats[q]) by {
        assert(ats[q] == attx(so[q]));
        assert(ps[1 + 2 * q] == att_name(t, v[lo + q]) && ps[2 + 2 * q] == aval(t, v[lo + q]));
    }
    assert forall|q: int| 0 <= q < ks.len() implies #[trigger] ats[mm + q] == ds[q] by {
        assert(ats[mm + q] == attx((so + dlo)[mm + q]));
        assert((so + dlo)[mm + q] == dlo[q]);
    }
    assert forall|q: int| 0 <= q < ks.len() implies !sp.contains(#[trigger] ats[mm + q].name) by {
        assert(ats[mm + q] == ds[q]);
    }
    assert forall|q: int| 0 <= q < ks.len() implies #[trigger] pruvo_xml_spec::tree::defaulted_att(ctx, n, ats[mm + q].name, ks[q], ats[mm + q])
        && pruvo_xml_spec::tree::default_at(ctx, n, ats[mm + q].name, ks[q], pos[q]) by {
        assert(ats[mm + q] == ds[q]);
    }
    assert forall|a: Seq<u32>| pruvo_xml_spec::defaults::has_default(ctx.sa, ctx.x0, n, a) && !sp.contains(a) implies exists|q: int|
        0 <= q < ks.len() && #[trigger] ats[mm + q].name == a by {
        let q = choose|q: int| 0 <= q < ds.len() && #[trigger] ds[q].name == a;
        assert(ats[mm + q] == ds[q]);
    }
    assert(tag_parts_t()(t.subrange(i, j), ps) && ks.len() == ats.len() - mm && pos.len() == ats.len() - mm);
}

/// **A specified attribute without a normalized value leaves the tag no attributes.**
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_tag_none_spec(ctx: TreeCtx, t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int, cl: Seq<u32>, j: int, z: int)
    requires
        crate::tags::tag_parts(t, i, m, v, lo, hi, cl, j),
        lo <= z < hi,
        no_spec(ctx, t, t.subrange(i + 1, m), v[z]),
    ensures
        forall|ats: Seq<RawAttribute>| !#[trigger] tag_attributes(ctx, t.subrange(i, j), t.subrange(i + 1, m), ats),
{
    hide(tag_parts_t);
    hide(pruvo_xml_spec::tree::defaulted_att);
    hide(pruvo_xml_spec::tree::default_at);
    hide(pruvo_xml_spec::defaults::has_default);
    let n = t.subrange(i + 1, m);
    crate::tagparts::lemma_tag_parts(t, i, m, v, lo, hi, cl, j);
    lemma_specified(t, i, m, v, lo, hi);
    assert forall|ats: Seq<RawAttribute>| !#[trigger] tag_attributes(ctx, t.subrange(i, j), n, ats) by {
        if tag_attributes(ctx, t.subrange(i, j), n, ats) {
            let (ps, ks, pos) = pruvo_xml_spec::interp::attrs::lemma_ta_witness(ctx, t.subrange(i, j), n, ats);
            pruvo_xml_spec::interp::tags::lemma_tag_parts_unique(t.subrange(i, j), ps, tps(t, i, m, v, lo, hi));
            let q = z - lo;
            assert(ps[1 + 2 * q] == att_name(t, v[lo + q]));
            assert(pruvo_xml_spec::tree::specified_att(ctx, n, att_name(t, v[z]), aval(t, v[z]), ats[q]));
        }
    }
}

/// The tail of a tag's attributes is a list of defaults (`dlist_ok`).
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
proof fn lemma_body_dlist(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>)
    requires
        pruvo_xml_spec::interp::attrs::ta_body(ctx, tag, n, ats, ps, ks, pos),
    ensures
        dlist_ok(
            ctx,
            n,
            Seq::new(((ps.len() - 1) / 2) as nat, |q: int| ps[1 + 2 * q]),
            ats.subrange(((ps.len() - 1) / 2) as int, ats.len() as int),
            ks,
            pos,
        ),
{
    hide(pruvo_xml_spec::tree::specified_att);
    hide(pruvo_xml_spec::tree::defaulted_att);
    hide(pruvo_xml_spec::tree::default_at);
    hide(pruvo_xml_spec::defaults::has_default);
    hide(tag_parts_t);
    let mm = ((ps.len() - 1) / 2) as int;
    let sp = Seq::new(mm as nat, |q: int| ps[1 + 2 * q]);
    let ds = ats.subrange(mm, ats.len() as int);
    assert forall|q: int| 0 <= q < ds.len() implies #[trigger] ds[q] == ats[mm + q] by {}
    assert forall|a: Seq<u32>| pruvo_xml_spec::defaults::has_default(ctx.sa, ctx.x0, n, a) && !sp.contains(a) implies exists|q: int|
        0 <= q < ds.len() && #[trigger] ds[q].name == a by {
        let q = choose|q: int| 0 <= q < ks.len() && #[trigger] ats[mm + q].name == a;
        assert(ds[q] == ats[mm + q]);
    }
}

/// **When the tag can receive no defaults, it has no attributes.**
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_tag_none_dflt(ctx: TreeCtx, t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int, cl: Seq<u32>, j: int)
    requires
        crate::tags::tag_parts(t, i, m, v, lo, hi, cl, j),
        forall|ds: Seq<RawAttribute>, ks: Seq<int>, pos: Seq<int>|
            !#[trigger] dlist_ok(ctx, t.subrange(i + 1, m), snames(t, v, lo, hi), ds, ks, pos),
    ensures
        forall|ats: Seq<RawAttribute>| !#[trigger] tag_attributes(ctx, t.subrange(i, j), t.subrange(i + 1, m), ats),
{
    hide(dlist_ok);
    hide(pruvo_xml_spec::interp::attrs::ta_body);
    let n = t.subrange(i + 1, m);
    assert(lo <= hi) by {
        reveal(crate::atts::atts_tile);
    }
    crate::tagparts::lemma_tag_parts(t, i, m, v, lo, hi, cl, j);
    lemma_specified(t, i, m, v, lo, hi);
    assert forall|ats: Seq<RawAttribute>| !#[trigger] tag_attributes(ctx, t.subrange(i, j), n, ats) by {
        if tag_attributes(ctx, t.subrange(i, j), n, ats) {
            let (ps, ks, pos) = pruvo_xml_spec::interp::attrs::lemma_ta_witness(ctx, t.subrange(i, j), n, ats);
            assert(tag_parts_t()(t.subrange(i, j), ps)) by {
                reveal(pruvo_xml_spec::interp::attrs::ta_body);
            }
            pruvo_xml_spec::interp::tags::lemma_tag_parts_unique(t.subrange(i, j), ps, tps(t, i, m, v, lo, hi));
            lemma_body_dlist(ctx, t.subrange(i, j), n, ats, ps, ks, pos);
        }
    }
}


/// Without a group for `n`, it has no defaults.
proof fn lemma_no_group(o: Seq<u32>, ctx: TreeCtx, dg: Seq<BGroup>, vals: Seq<Option<Vec<u32>>>, kp: Seq<(int, int)>, n: Seq<u32>, sp: Seq<Seq<u32>>)
    requires
        crate::dntab::dtab_ok(o, ctx, dg, vals, kp),
        forall|q: int| 0 <= q < dg.len() ==> crate::firstdef::gname(o, #[trigger] dg[q]) != n,
    ensures
        dlist_ok(ctx, n, sp, attxs(Seq::<AttX>::empty()), Seq::<int>::empty(), Seq::<int>::empty()),
{
    let e = Seq::<RawAttribute>::empty();
    assert(attxs(Seq::<AttX>::empty()) =~= e);
    assert forall|a: Seq<u32>| pruvo_xml_spec::defaults::has_default(ctx.sa, ctx.x0, n, a) && !sp.contains(a) implies exists|q: int|
        0 <= q < e.len() && #[trigger] e[q].name == a by {
        assert(crate::firstdef::in_groups(o, dg, n, a));
        let (q, x) = choose|q: int, x: int|
            0 <= q < dg.len() && 0 <= x < dg[q].atts@.len() && crate::firstdef::gname(o, dg[q]) == n && att_name(o, #[trigger] dg[q].atts@[x])
                == a;
        assert(crate::firstdef::gname(o, dg[q]) != n);
    }
}

/// A group's names are strictly ordered and inside the DTD.
proof fn lemma_group_facts(o: Seq<u32>, ctx: TreeCtx, dg: Seq<BGroup>, vals: Seq<Option<Vec<u32>>>, kp: Seq<(int, int)>, gi: int)
    requires
        crate::dntab::dtab_ok(o, ctx, dg, vals, kp),
        0 <= gi < dg.len(),
    ensures
        crate::firstdef::strict(o, dg[gi].atts@),
        crate::sortnames::spans_ok(o, dg[gi].atts@, 0, dg[gi].atts@.len() as int),
{
}

/// The group of `n` gives the tag what `dflt_list` needs.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_dgroup(
    o: Seq<u32>,
    ctx: TreeCtx,
    dg: Seq<BGroup>,
    vals: Seq<Option<Vec<u32>>>,
    kp: Seq<(int, int)>,
    ordl: Seq<usize>,
    gi: int,
    n: Seq<u32>,
    t: Seq<u32>,
    v: Seq<Att>,
    lo: int,
    hi: int,
    mk: Seq<bool>,
)
    requires
        crate::dntab::dtab_ok(o, ctx, dg, vals, kp),
        0 <= gi < dg.len(),
        crate::firstdef::gname(o, dg[gi]) == n,
        crate::dorder::by_place(dg[gi].atts@, ordl),
        lo <= hi,
        mk.len() == dg[gi].atts@.len(),
        forall|x: int| 0 <= x < dg[gi].atts@.len() ==> #[trigger] mk[x] == crate::tagdflt::in_sp(t, v, lo, hi, att_name(o, dg[gi].atts@[x])),
    ensures
        crate::tagdflt::dgroup_ok(o, ctx, n, snames(t, v, lo, hi), dg[gi].atts@, ordl, mk, vals, kp),
{
    hide(crate::dntab::dentry_ok);
    hide(pruvo_xml_spec::defaults::has_default);
    let gav = dg[gi].atts@;
    let sp = snames(t, v, lo, hi);
    assert forall|x: int| 0 <= x < gav.len() implies #[trigger] mk[x] == sp.contains(att_name(o, gav[x])) by {
        crate::tagdflt::lemma_in_sp(t, v, lo, hi, att_name(o, gav[x]));
    }
    assert forall|x: int|
        0 <= x < gav.len() implies (#[trigger] gav[x]).end < vals.len() && crate::dntab::dentry_ok(
        ctx,
        n,
        att_name(o, gav[x]),
        vals[gav[x].end as int],
        kp[gav[x].end as int],
    ) by {
        assert(gav[x] == dg[gi].atts@[x]);
    }
    assert forall|a: Seq<u32>| #[trigger] pruvo_xml_spec::defaults::has_default(ctx.sa, ctx.x0, n, a) implies exists|x: int|
        0 <= x < gav.len() && att_name(o, #[trigger] gav[x]) == a by {
        assert(crate::firstdef::in_groups(o, dg, n, a));
        let (q, x) = choose|q: int, x: int|
            0 <= q < dg.len() && 0 <= x < dg[q].atts@.len() && crate::firstdef::gname(o, dg[q]) == n && att_name(o, #[trigger] dg[q].atts@[x])
                == a;
        crate::oosbtag::lemma_unique_group_pub(o, dg, q, gi);
    }
    assert forall|x: int| 0 <= x < gav.len() implies (#[trigger] gav[x]).start <= gav[x].name_end <= o.len() by {}
}

/// What a tag's attributes may cost, with `k` bounding the tables, `kn` the names, `l` the tag's
/// length, `sz` the replacement texts its values read, `nsp` its specified attributes, and `al` and
/// `nd` the length and number of the defaults it receives.
pub open spec fn ta_cost(k: nat, kn: nat, l: int, sz: int, nsp: int, al: int, nd: int) -> int {
    2 * crate::tagatts::find_cost(k, l) + crate::tagatts::spa_cost(k, kn, l, sz, nsp) + 4 * k + 3 + nsp * (1 + crate::tagatts::find_cost(k, 0))
        + (crate::sortnames::clog(k) + 1) * l + 4 * al + 35 * nd + 4
}

/// A tag's cost when it has its attributes: `ta_cost` with its group of defaults within the
/// defaults it receives and the attributes it specifies, in place of the table's bound `k`.
pub open spec fn ta_cost_ok(k: nat, kn: nat, l: int, sz: int, nsp: int, al: int, nd: int) -> int {
    ta_cost(k, kn, l, sz, nsp, al, nd) - 4 * k + 4 * (nd + nsp)
}

/// The parts of a tag's cost fit `ta_cost_ok` when its group is within its defaults and its
/// specified attributes.
#[verifier::spinoff_prover]
proof fn lemma_ta_bound_ok(
    k: nat,
    kn: nat,
    l: int,
    dm: int,
    ms: int,
    sz: int,
    nsp: int,
    gal: int,
    odl: int,
    al: int,
    nd: int,
    c0: int,
    c1: int,
    c2: int,
    c3: int,
    c4: int,
    tgl: nat,
    dgl: nat,
)
    requires
        0 <= dm <= l,
        0 <= ms <= l,
        0 <= sz,
        0 <= nsp,
        0 <= gal <= nd + nsp,
        0 <= odl <= nd + nsp,
        0 <= al,
        0 <= nd,
        tgl <= k,
        dgl <= k,
        0 <= c0 <= crate::tagatts::find_cost(tgl, ms),
        0 <= c1 <= crate::tagatts::find_cost(dgl, ms),
        0 <= c2 <= crate::tagatts::spa_cost(k, kn, dm, sz, nsp),
        0 <= c3 <= 2 * gal + 2 + nsp * (1 + crate::tagatts::find_cost(k, 0)) + (crate::sortnames::clog(k) + 1) * dm,
        0 <= c4 <= 2 * odl + 1 + 4 * al + 34 * nd,
    ensures
        c0 + c1 + c2 + c3 + c4 + nd + 1 <= ta_cost_ok(k, kn, l, sz, nsp, al, nd),
{
    crate::tagatts::lemma_spa_mono(k, kn, dm, l, sz, nsp, nsp);
    crate::sortnames::lemma_clog_mono(tgl, k);
    crate::sortnames::lemma_clog_mono(dgl, k);
    let ck = crate::sortnames::clog(k) + 1;
    assert(crate::tagatts::find_cost(tgl, ms) <= crate::tagatts::find_cost(k, l)) by (nonlinear_arith)
        requires
            crate::sortnames::clog(tgl) <= crate::sortnames::clog(k),
            0 <= ms <= l,
    ;
    assert(crate::tagatts::find_cost(dgl, ms) <= crate::tagatts::find_cost(k, l)) by (nonlinear_arith)
        requires
            crate::sortnames::clog(dgl) <= crate::sortnames::clog(k),
            0 <= ms <= l,
    ;
    assert(ck * dm <= ck * l) by (nonlinear_arith)
        requires
            ck >= 0,
            dm <= l,
    ;
}

/// The parts of a tag's cost fit `ta_cost`.
#[verifier::spinoff_prover]
proof fn lemma_ta_bound(
    k: nat,
    kn: nat,
    l: int,
    dm: int,
    ms: int,
    sz: int,
    nsp: int,
    gal: int,
    odl: int,
    al: int,
    nd: int,
    c0: int,
    c1: int,
    c2: int,
    c3: int,
    c4: int,
    tgl: nat,
    dgl: nat,
)
    requires
        0 <= dm <= l,
        0 <= ms <= l,
        0 <= sz,
        0 <= nsp,
        0 <= gal <= k,
        0 <= odl <= k,
        0 <= al,
        0 <= nd,
        tgl <= k,
        dgl <= k,
        0 <= c0 <= crate::tagatts::find_cost(tgl, ms),
        0 <= c1 <= crate::tagatts::find_cost(dgl, ms),
        0 <= c2 <= crate::tagatts::spa_cost(k, kn, dm, sz, nsp),
        0 <= c3 <= 2 * gal + 2 + nsp * (1 + crate::tagatts::find_cost(k, 0)) + (crate::sortnames::clog(k) + 1) * dm,
        0 <= c4 <= 2 * odl + 1 + 4 * al + 34 * nd,
    ensures
        c0 + c1 + c2 + c3 + c4 + nd + 1 <= ta_cost(k, kn, l, sz, nsp, al, nd),
{
    crate::tagatts::lemma_spa_mono(k, kn, dm, l, sz, nsp, nsp);
    crate::sortnames::lemma_clog_mono(tgl, k);
    crate::sortnames::lemma_clog_mono(dgl, k);
    let ck = crate::sortnames::clog(k) + 1;
    assert(crate::tagatts::find_cost(tgl, ms) <= crate::tagatts::find_cost(k, l)) by (nonlinear_arith)
        requires
            crate::sortnames::clog(tgl) <= crate::sortnames::clog(k),
            0 <= ms <= l,
    ;
    assert(crate::tagatts::find_cost(dgl, ms) <= crate::tagatts::find_cost(k, l)) by (nonlinear_arith)
        requires
            crate::sortnames::clog(dgl) <= crate::sortnames::clog(k),
            0 <= ms <= l,
    ;
    assert(ck * dm <= ck * l) by (nonlinear_arith)
        requires
            ck >= 0,
            dm <= l,
    ;
}

/// Lengths add up to no less than zero.
proof fn lemma_alen_nonneg(out: Seq<AttX>)
    ensures
        crate::tagdflt::alen(out) >= 0,
    decreases out.len(),
{
    if out.len() > 0 {
        lemma_alen_nonneg(out.drop_last());
    }
}

/// Lengths add up to no less than zero.
pub proof fn lemma_alen_nonneg_pub(out: Seq<AttX>)
    ensures
        crate::tagdflt::alen(out) >= 0,
{
    lemma_alen_nonneg(out);
}

/// The attributes' lengths add up over a concatenation.
pub proof fn lemma_alen_cat(a: Seq<AttX>, b: Seq<AttX>)
    ensures
        crate::tagdflt::alen(a + b) == crate::tagdflt::alen(a) + crate::tagdflt::alen(b),
    decreases b.len(),
{
    if b.len() > 0 {
        lemma_alen_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// A tag's cost up to its specified attributes fits `ta_cost`.
proof fn lemma_ta_early(k: nat, kn: nat, l: int, dm: int, ms: int, sz: int, nsp: int, c0: int, c1: int, c2: int, tgl: nat, dgl: nat)
    requires
        0 <= dm <= l,
        0 <= ms <= l,
        0 <= sz,
        0 <= nsp,
        tgl <= k,
        dgl <= k,
        0 <= c0 <= crate::tagatts::find_cost(tgl, ms),
        0 <= c1 <= crate::tagatts::find_cost(dgl, ms),
        0 <= c2 <= crate::tagatts::spa_cost(k, kn, dm, sz, nsp),
    ensures
        c0 + c1 + c2 + 1 <= ta_cost(k, kn, l, sz, nsp, 0, 0),
{
    let ck = crate::sortnames::clog(k) + 1;
    assert(nsp * (1 + crate::tagatts::find_cost(k, 0)) >= 0) by (nonlinear_arith)
        requires
            nsp >= 0,
            crate::tagatts::find_cost(k, 0) >= 0,
    ;
    assert(ck * dm >= 0) by (nonlinear_arith)
        requires
            ck >= 0,
            dm >= 0,
    ;
    lemma_ta_bound(k, kn, l, dm, ms, sz, nsp, 0, 0, 0, 0, c0, c1, c2, 0, 0, tgl, dgl);
}

/// **The attributes of the tag `t[i..j]`** (`tree::tag_attributes`), whose element type ends at `m`
/// and whose attributes are `v[lo..hi]`: its specified attributes, then the defaults it receives;
/// `None` when it has none.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn tag_atts(
    t: &[u32],
    v: &[Att],
    lo: usize,
    hi: usize,
    i: usize,
    m: usize,
    o: &[u32],
    tg: &[BGroup],
    tge: &[Att],
    dg: &[BGroup],
    dge: &[Att],
    vals: &[Option<Vec<u32>>],
    ord: &[Vec<usize>],
    nl: &crate::badnames::Names,
    ids: &[usize],
    g: &crate::getab::GeTab,
    rts: &[Option<Vec<u32>>],
    Ghost(cl): Ghost<Seq<u32>>,
    Ghost(j): Ghost<int>,
    Ghost(ctx): Ghost<TreeCtx>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(kp): Ghost<Seq<(int, int)>>,
    Ghost(k): Ghost<nat>,
) -> (r: (Option<Vec<AttX>>, Ghost<nat>, Ghost<Seq<AttX>>, Ghost<nat>))
    requires
        crate::tags::tag_parts(t@, i as int, m as int, v@, lo as int, hi as int, cl, j),
        crate::tagatts::types_ok(o@, ctx, tg@),
        crate::tagatts::ge_of(tge@, tg@),
        crate::dntab::dtab_ok(o@, ctx, dg@, vals@, kp),
        crate::tagatts::ge_of(dge@, dg@),
        ord@.len() == dg@.len(),
        forall|q: int| 0 <= q < dg@.len() ==> crate::dorder::by_place(dg@[q].atts@, (#[trigger] ord@[q])@),
        tg@.len() <= k,
        dg@.len() <= k,
        forall|q: int| 0 <= q < tg@.len() ==> (#[trigger] tg@[q]).atts@.len() <= k,
        forall|q: int| 0 <= q < dg@.len() ==> (#[trigger] dg@[q]).atts@.len() <= k,
        crate::anorm::nctx(nl, ids@, g, rts@, ctx.x, bs),
    ensures
        r.0 matches Some(a) ==> tag_attributes(ctx, t@.subrange(i as int, j), t@.subrange(i + 1, m as int), attxs(a@)),
        r.0 is None ==> forall|ats: Seq<RawAttribute>| !#[trigger] tag_attributes(ctx, t@.subrange(i as int, j), t@.subrange(i + 1, m as int), ats),
        r.3@ <= ta_cost(k, nl.v@.len() as nat, j - i, r.1@ as int, hi - lo, crate::tagdflt::alen(r.2@), r.2@.len() as int),
        crate::readle::le_meas(ctx.x, crate::wpot::avals(t@, v@, lo as int, hi as int), r.1@),
        r.0 matches Some(a) ==> crate::tagdflt::alen(r.2@) + r.2@.len() <= crate::tagdflt::alen(a@) + a@.len(),
        r.0 is Some ==> r.3@ <= ta_cost_ok(k, nl.v@.len() as nat, j - i, r.1@ as int, hi - lo, crate::tagdflt::alen(r.2@), r.2@.len() as int),
{
    hide(tag_attributes);
    hide(crate::dntab::dtab_ok);
    hide(crate::tagatts::types_ok);
    hide(crate::anorm::nctx);
    hide(dlist_ok);
    hide(specs_ok);
    hide(crate::tagatts::spa_cost);
    hide(crate::dorder::by_place);
    hide(crate::tagdflt::dgroup_ok);
    hide(ta_cost);
    hide(crate::tagatts::find_cost);
    hide(crate::tags::tag_parts);
    hide(crate::atts::atts_tile);
    hide(crate::tagatts::ge_of);
    hide(crate::tagatts::group_is);
    let ghost n = t@.subrange(i + 1, m as int);
    let ghost sp = snames(t@, v@, lo as int, hi as int);
    let ghost kn = nl.v@.len() as nat;
    let ghost l = j - i;
    proof {
        assert(crate::oosbtab::groups_sorted(o@, dg@)) by {
            reveal(crate::dntab::dtab_ok);
        }
        assert(crate::oosbtab::groups_sorted(o@, tg@)) by {
            reveal(crate::tagatts::types_ok);
        }
        assert(crate::atts::atts_tile(t@, v@, lo as int, hi as int, m as int) && i + 1 < m <= j <= t@.len() && crate::atts::bd(
            v@,
            lo as int,
            m as int,
            hi as int,
        ) <= j) by {
            reveal(crate::tags::tag_parts);
        }
        assert(lo <= hi <= v@.len()) by {
            reveal(crate::atts::atts_tile);
        }
        crate::tagatts::lemma_bd_mono(t@, v@, lo as int, hi as int, m as int, lo as int, hi as int);
        assert(crate::atts::bd(v@, lo as int, m as int, lo as int) == m);
    }
    let (tgi, Ghost(c0)) = crate::tagatts::find_group(o, tg, tge, t, i + 1, m);
    let (dgi, Ghost(c1)) = crate::tagatts::find_group(o, dg, dge, t, i + 1, m);
    proof {
        assert(crate::tagatts::group_is(o@, tg@, n, tgi)) by {
            reveal(crate::tagatts::group_is);
        }
    }
    let (so, Ghost(szs), Ghost(c2)) = crate::tagatts::spec_atts(
        t,
        v,
        lo,
        hi,
        o,
        tg,
        tgi,
        nl,
        ids,
        g,
        rts,
        Ghost(n),
        Ghost(m as int),
        Ghost(ctx),
        Ghost(bs),
        Ghost(k),
    );
    let ghost sz = crate::firstdef::frange(szs, szs.len() as int);
    proof {
        assert(lo <= hi) by {
            reveal(crate::tags::tag_parts);
            reveal(crate::atts::atts_tile);
        }
        crate::wpot::lemma_avals_le(ctx.x, t@, v@, lo as int, hi as int, szs);
    }
    let ghost dm = crate::atts::bd(v@, lo as int, m as int, hi as int) - m;
    proof {
        assert(0 <= dm <= l);
        assert(0 <= m - i - 1 <= l);
    }
    let mut so = match so {
        Some(so) => so,
        None => {
            proof {
                let z = choose|z: int| lo <= z < hi && #[trigger] no_spec(ctx, t@, n, v@[z]);
                lemma_tag_none_spec(ctx, t@, i as int, m as int, v@, lo as int, hi as int, cl, j, z);
            }
            proof {
                lemma_ta_early(k, kn, l, dm, m - i - 1, sz as int, hi - lo, c0 as int, c1 as int, c2 as int, tg@.len() as nat, dg@.len() as nat);
            }
            return (None, Ghost(sz), Ghost(Seq::empty()), Ghost(c0 + c1 + c2 + 1));
        },
    };
    let gi = match dgi {
        Some(gi) => gi,
        None => {
            proof {
                let ei = Seq::<int>::empty();
                lemma_no_group(o@, ctx, dg@, vals@, kp, n, sp);
                lemma_tag_ok(ctx, t@, i as int, m as int, v@, lo as int, hi as int, cl, j, so@, Seq::empty(), ei, ei);
                assert(so@ + Seq::<AttX>::empty() =~= so@);
            }
            proof {
                lemma_ta_early(k, kn, l, dm, m - i - 1, sz as int, hi - lo, c0 as int, c1 as int, c2 as int, tg@.len() as nat, dg@.len() as nat);
                assert(crate::tagdflt::alen(Seq::<AttX>::empty()) == 0);
                assert(hi - lo >= 0);
                assert(crate::tagatts::find_cost(k, 0) >= 0) by {
                    reveal(crate::tagatts::find_cost);
                    assert((crate::sortnames::clog(k) + 1) * (0 + 3) >= 0) by (nonlinear_arith);
                }
                assert((hi - lo) * (1 + crate::tagatts::find_cost(k, 0)) >= 0) by (nonlinear_arith)
                    requires
                        hi - lo >= 0,
                        crate::tagatts::find_cost(k, 0) >= 0,
                ;
                assert((crate::sortnames::clog(k) + 1) * dm >= 0) by (nonlinear_arith)
                    requires
                        dm >= 0,
                ;
                lemma_ta_bound_ok(k, kn, l, dm, m - i - 1, sz as int, hi - lo, 0, 0, 0, 0, c0 as int, c1 as int, c2 as int, 0, 0, tg@.len() as nat, dg@.len() as nat);
                lemma_alen_nonneg(so@);
            }
            return (Some(so), Ghost(sz), Ghost(Seq::empty()), Ghost(c0 + c1 + c2 + 1));
        },
    };
    let ga = dg[gi].atts.as_slice();
    proof {
        lemma_group_facts(o@, ctx, dg@, vals@, kp, gi as int);
    }
    let (mk, Ghost(c3)) = crate::tagdflt::marks(o, ga, t, v, lo, hi, Ghost(m as int), Ghost(k));
    proof {
        lemma_dgroup(o@, ctx, dg@, vals@, kp, ord@[gi as int]@, gi as int, n, t@, v@, lo as int, hi as int, mk@);
    }
    let (dl, Ghost(part), Ghost(ks), Ghost(pos), Ghost(c4)) = crate::tagdflt::dflt_list(
        o,
        ga,
        ord[gi].as_slice(),
        mk.as_slice(),
        vals,
        Ghost(ctx),
        Ghost(n),
        Ghost(sp),
        Ghost(kp),
    );
    proof {
        assert(ord@[gi as int]@.len() == dg@[gi as int].atts@.len()) by {
            reveal(crate::dorder::by_place);
        }
        assert(ga@ == dg@[gi as int].atts@);
        assert(ga@.len() <= k);
        assert(0 <= c3 <= 2 * ga@.len() + 2 + (hi - lo) * (1 + crate::tagatts::find_cost(k, 0)) + (crate::sortnames::clog(k) + 1) * dm);
        assert(0 <= c4 <= 2 * ord@[gi as int]@.len() + 1 + 4 * crate::tagdflt::alen(part) + 34 * part.len());
        assert(crate::tagdflt::alen(part) >= 0) by {
            lemma_alen_nonneg(part);
        }
    }
    match dl {
        Some(dl) => {
            let mut dl = dl;
            let ghost so0 = so@;
            let ghost dl0 = dl@;
            so.append(&mut dl);
            proof {
                lemma_tag_ok(ctx, t@, i as int, m as int, v@, lo as int, hi as int, cl, j, so0, dl0, ks, pos);
                assert(so@ == so0 + dl0);
                lemma_alen_cat(so0, dl0);
                lemma_alen_nonneg(so0);
                assert(ord@[gi as int]@.len() <= part.len() + (hi - lo));
                lemma_ta_bound_ok(
                    k,
                    kn,
                    l,
                    dm,
                    m - i - 1,
                    sz as int,
                    hi - lo,
                    ga@.len() as int,
                    ord@[gi as int]@.len() as int,
                    crate::tagdflt::alen(part),
                    part.len() as int,
                    c0 as int,
                    c1 as int,
                    c2 as int,
                    c3 as int,
                    c4 as int,
                    tg@.len() as nat,
                    dg@.len() as nat,
                );
                lemma_ta_bound(
                    k,
                    kn,
                    l,
                    dm,
                    m - i - 1,
                    sz as int,
                    hi - lo,
                    ga@.len() as int,
                    ord@[gi as int]@.len() as int,
                    crate::tagdflt::alen(part),
                    part.len() as int,
                    c0 as int,
                    c1 as int,
                    c2 as int,
                    c3 as int,
                    c4 as int,
                    tg@.len() as nat,
                    dg@.len() as nat,
                );
            }
            (Some(so), Ghost(sz), Ghost(part), Ghost(c0 + c1 + c2 + c3 + c4 + dl0.len() as nat + 1))
        },
        None => {
            proof {
                lemma_tag_none_dflt(ctx, t@, i as int, m as int, v@, lo as int, hi as int, cl, j);
                lemma_ta_bound(
                    k,
                    kn,
                    l,
                    dm,
                    m - i - 1,
                    sz as int,
                    hi - lo,
                    ga@.len() as int,
                    ord@[gi as int]@.len() as int,
                    crate::tagdflt::alen(part),
                    part.len() as int,
                    c0 as int,
                    c1 as int,
                    c2 as int,
                    c3 as int,
                    c4 as int,
                    tg@.len() as nat,
                    dg@.len() as nat,
                );
            }
            (None, Ghost(sz), Ghost(part), Ghost(c0 + c1 + c2 + c3 + c4 + 1))
        },
    }
}

} // verus!
