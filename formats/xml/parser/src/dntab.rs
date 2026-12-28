//! The defaults of the DTD as read, for the tree's attributes (decision 0018, step 6: the tree;
//! `tree::defaulted_att`, `tree::default_at`): for each element type, the attributes with a default
//! value, that value normalized, and the order of their binding definitions. Each default-value
//! root's declaration is walked (`attdefs::att_defs`) and its values normalized (`dnorm::dn_root`);
//! the first definition of each element type and attribute name binds (`firstdef::bad_groups`,
//! marked by whether it gives a value, as in `dvtab`). Each entry's `end` field is its definition's
//! place in the flat list of values, which follows the declarations and the definitions in them in
//! order, so the order of the places is the order of the bindings.

#[cfg(verus_only)]
use crate::attdefs::ADef;
use crate::attdefs::def_value;
#[cfg(verus_only)]
use crate::attdefs::{decl_ok, val_at};
#[cfg(verus_only)]
use crate::attdefs::{dname, first_named};
use crate::atts::Att;
use crate::badnames::Names;
use crate::bind::Tree;
#[cfg(verus_only)]
use crate::dnorm::dn_ok;
#[cfg(verus_only)]
use crate::dvtab::has_val;
#[cfg(verus_only)]
use crate::firstdef::{dnm, key, mfirst, vd};
use crate::getab::GeTab;
use crate::oosbtab::RootWalk;
#[cfg(verus_only)]
use crate::oosbtab::{lemma_firstkq_decl, lemma_tab_names};
#[cfg(verus_only)]
use pruvo_xml_spec::defaults::att_default_of;
#[cfg(verus_only)]
use pruvo_xml_spec::normalize::{att_norm, att_type_of, attlist_binds, attlist_declares};
use pruvo_xml_spec::params::DefaultRoot;
#[cfg(verus_only)]
use pruvo_xml_spec::params::dtd_roots;
use pruvo_xml_spec::tree::TreeCtx;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::default_at;
use vstd::prelude::*;

verus! {

/// What one row may cost: the walk, the values, and per definition a check and two pushes.
pub open spec fn dnrow_cost(n: nat, l: nat, t: nat, r: int, d: int, ssz: int, has: bool) -> int {
    175 * d + 200 + crate::dnorm::dn_cost(n, l, t, r, d, d, ssz, has) + 5 * d + 1
}

/// **One root's row**: the `AttlistDecl` `o[s..e]`'s element type, its definitions' names as
/// entries whose `end` counts from `off`, whether each gives a value, and each value normalized
/// (`dnorm::dn_ok`), with the length of the replacement texts each reads.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
// The definitions' end is read only by the proof, which normal builds erase.
#[allow(clippy::too_many_arguments, clippy::type_complexity, unused_variables)]
pub fn dn_row(
    o: &[u32],
    s: usize,
    e: usize,
    off: usize,
    tr: &Tree,
    gb: &GeTab,
    g2: &[Vec<Option<usize>>],
    gend: &[usize],
    nl: &Names,
    ids: &[usize],
    rts: &[Option<Vec<u32>>],
    Ghost(r): Ghost<DefaultRoot>,
    Ghost(bs0): Ghost<Seq<int>>,
    Ghost(gk2): Ghost<Seq<usize>>,
    Ghost(gq2): Ghost<Seq<usize>>,
    Ghost(gnm2): Ghost<Seq<Seq<u32>>>,
    Ghost(gs): Ghost<Seq<int>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (Att, Vec<Att>, Vec<bool>, crate::dnorm::Vals, Ghost<Seq<nat>>, Ghost<RootWalk>, Ghost<nat>))
    requires
        s <= e <= o@.len(),
        off + (e - s) <= usize::MAX,
        r.0 == o@.subrange(0, s as int),
        r.3 == o@.subrange(s as int, e as int),
        pruvo_xml_spec::attlist::p_attlist_decl()(r.3),
        crate::atroots::att_at(o@, s as int, e as int),
        pruvo_xml_spec::interp::dfltlegal::decls(o@),
        crate::dfltchecks::tree_at(tr, tv),
        crate::getab::ge_ok(tr, gb, o@, tv),
        crate::getab::ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
        crate::gepos::gpos_ok(gk2, gnm2, gs, gend@, o@),
        gb.gnm@.len() < usize::MAX / 2,
        crate::anorm::nctx(nl, ids@, gb, rts@, o@, bs0),
        nl.v@.len() <= crate::dtree::lens(tv),
    ensures
        ({
            let (en0, en1, cc, v) = res.5@;
            &&& decl_ok(o@, s as int, e as int, en0, en1, cc, v)
            &&& res.0.start == en0 && res.0.name_end == en1
            &&& res.1@.len() == v.len() && res.2@.len() == v.len() && res.3@.len() == v.len() && res.4@.len() == v.len()
            &&& v.len() <= e - s
            &&& forall|q: int|
                0 <= q < v.len() ==> (#[trigger] res.1@[q]).start == v[q].ns && res.1@[q].name_end == v[q].ne && res.1@[q].end == off + q
            &&& forall|q: int| 0 <= q < v.len() ==> #[trigger] res.2@[q] == has_val(o@, v[q])
            &&& forall|q: int| 0 <= q < v.len() ==> dn_ok(o@, v[q], r.0, #[trigger] res.3@[q])
            &&& crate::sortnames::spans_ok(o@, res.1@, 0, v.len() as int)
            &&& res.0.start <= res.0.name_end <= o@.len()
        }),
        res.6@ <= dnrow_cost(
            gb.gnm@.len() as nat,
            crate::dtree::lens(tv),
            tv.len(),
            crate::rgraph::rw(rts@, rts@.len() as int),
            e - s,
            crate::firstdef::frange(res.4@, res.4@.len() as int) as int,
            crate::theorems::root_has_refs(r),
        ),
        crate::readle::root_le(r, crate::firstdef::frange(res.4@, res.4@.len() as int)),
{
    hide(decl_ok);
    hide(crate::dnorm::dn_cost);
    proof {
        assert(o@.subrange(s as int, e as int) == r.3);
    }
    let (en0, en1, v, cc, Ghost(ca)) = crate::attdefs::att_defs(o, s, e);
    let (vals, Ghost(szs), Ghost(cd)) = crate::dnorm::dn_root(
        o,
        s,
        e,
        v.as_slice(),
        tr,
        gb,
        g2,
        gend,
        nl,
        ids,
        rts,
        Ghost(r),
        Ghost(en0 as int),
        Ghost(en1 as int),
        Ghost(cc as int),
        Ghost(bs0),
        Ghost(gk2),
        Ghost(gq2),
        Ghost(gnm2),
        Ghost(gs),
        Ghost(tv),
    );
    let mut names: Vec<Att> = Vec::new();
    let mut mk: Vec<bool> = Vec::new();
    let mut q: usize = 0;
    let ghost mut cost: int = 0;
    while q < v.len()
        invariant
            decl_ok(o@, s as int, e as int, en0 as int, en1 as int, cc as int, v@),
            v@.len() <= e - s,
            off + (e - s) <= usize::MAX,
            q <= v@.len(),
            names@.len() == q && mk@.len() == q,
            forall|q2: int|
                0 <= q2 < q ==> (#[trigger] names@[q2]).start == v@[q2].ns && names@[q2].name_end == v@[q2].ne && names@[q2].end == off + q2,
            forall|q2: int| 0 <= q2 < q ==> #[trigger] mk@[q2] == has_val(o@, v@[q2]),
            0 <= cost <= crate::dvmeas::dpos(v@, en1 as int, q as int) - en1 + 4 * q,
            en1 <= crate::dvmeas::dpos(v@, en1 as int, q as int),
        decreases v@.len() - q,
    {
        let x = v[q];
        proof {
            crate::dvrefs::lemma_decl_facts_all(o@, s as int, e as int, en0 as int, en1 as int, cc as int, v@);
            crate::dvmeas::lemma_dpos_next_pub(o@, s as int, e as int, en0 as int, en1 as int, cc as int, v@, q as int);
        }
        names.push(Att { start: x.ns, name_end: x.ne, end: off + q });
        let (ov, Ghost(cv)) = def_value(o, x);
        proof {
            match ov {
                Some(vs) => {
                    assert(val_at(o@, x, vs as int));
                },
                None => {
                    assert forall|vs: int| !#[trigger] val_at(o@, x, vs) by {}
                },
            }
            cost = cost + cv + 3;
        }
        mk.push(ov.is_some());
        q += 1;
    }
    proof {
        crate::dvrefs::lemma_decl_facts_all(o@, s as int, e as int, en0 as int, en1 as int, cc as int, v@);
        crate::dvmeas::lemma_dpos_end_pub(o@, s as int, e as int, en0 as int, en1 as int, cc as int, v@);
        assert forall|q2: int| 0 <= q2 < v@.len() implies (#[trigger] names@[q2]).start <= names@[q2].name_end <= o@.len() by {
            assert(crate::attdefs::def_ok(o@, v@[q2]));
            reveal(crate::attdefs::def_ok);
        }
        assert(en0 <= en1) by {
            reveal(decl_ok);
        }
        reveal(crate::dnorm::dn_cost);
        crate::readle::lemma_root_le(r, crate::firstdef::frange(szs, v@.len() as int));
    }
    (
        Att { start: en0, name_end: en1, end: en1 },
        names,
        mk,
        vals,
        Ghost(szs),
        Ghost((en0 as int, en1 as int, cc as int, v@)),
        Ghost((ca + cd + cost + 1) as nat),
    )
}


// --- The table of all roots ------------------------------------------------------------------------

/// `(k, q)` comes before `(k2, q2)`: in an earlier declaration, or earlier in the same.
pub open spec fn lexlt(a: (int, int), b: (int, int)) -> bool {
    a.0 < b.0 || (a.0 == b.0 && a.1 < b.1)
}

/// The tables of the walks `ws`: the marks of `dvtab::mtab_ok`, and each definition's entry's `end`
/// its place in `vals`, which holds its value normalized, and in `org`, which names it back, in order.
pub open spec fn ntab_ok(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    vals: Seq<Option<Vec<u32>>>,
    org: Seq<(int, int)>,
) -> bool {
    &&& crate::dvtab::mtab_ok(o, ss, es, rs, ws, en, defs, mk)
    &&& org.len() == vals.len()
    &&& forall|k: int|
        #![trigger ws[k]]
        0 <= k < ws.len() ==> forall|q: int|
            0 <= q < ws[k].3.len() ==> (#[trigger] defs[k]@[q]).end < vals.len() && dn_ok(o, ws[k].3[q], rs[k].0, vals[defs[k]@[q].end as int])
                && org[defs[k]@[q].end as int] == (k, q)
    &&& forall|f: int| 0 <= f < org.len() ==> 0 <= (#[trigger] org[f]).0 < ws.len() && 0 <= org[f].1 < ws[org[f].0].3.len()
    &&& forall|f1: int, f2: int| 0 <= f1 < f2 < org.len() ==> lexlt(#[trigger] org[f1], #[trigger] org[f2])
}

/// The flat places of row `j`, which has `m` definitions.
pub open spec fn row_org(j: int, m: int) -> Seq<(int, int)> {
    Seq::new(m as nat, |q: int| (j, q))
}

/// One more row of the tables.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
proof fn lemma_ntab_push(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    vals: Seq<Option<Vec<u32>>>,
    org: Seq<(int, int)>,
    j: int,
    w: RootWalk,
    ea: Att,
    nv: Vec<Att>,
    mv: Vec<bool>,
    row: Seq<Option<Vec<u32>>>,
)
    requires
        0 <= j < ss.len() == es.len() == rs.len(),
        ws.len() == j,
        ntab_ok(o, ss.subrange(0, j), es.subrange(0, j), rs.subrange(0, j), ws, en, defs, mk, vals, org),
        rs[j].0 == o.subrange(0, ss[j] as int),
        rs[j].3 == o.subrange(ss[j] as int, es[j] as int),
        ({
            let (en0, en1, cc, v) = w;
            &&& decl_ok(o, ss[j] as int, es[j] as int, en0, en1, cc, v)
            &&& ea.start == en0 && ea.name_end == en1
            &&& nv@.len() == v.len() && mv@.len() == v.len() && row.len() == v.len()
            &&& forall|q: int|
                0 <= q < v.len() ==> (#[trigger] nv@[q]).start == v[q].ns && nv@[q].name_end == v[q].ne && nv@[q].end == vals.len() + q
            &&& forall|q: int| 0 <= q < v.len() ==> #[trigger] mv@[q] == has_val(o, v[q])
            &&& forall|q: int| 0 <= q < v.len() ==> dn_ok(o, v[q], rs[j].0, #[trigger] row[q])
        }),
    ensures
        ntab_ok(
            o,
            ss.subrange(0, j + 1),
            es.subrange(0, j + 1),
            rs.subrange(0, j + 1),
            ws.push(w),
            en.push(ea),
            defs.push(nv),
            mk.push(mv),
            vals + row,
            org + row_org(j, row.len() as int),
        ),
{
    hide(decl_ok);
    hide(dn_ok);
    let (ss1, es1, rs1, ws1, en1s, defs1, mk1, vl1, or1) = (
        ss.subrange(0, j + 1),
        es.subrange(0, j + 1),
        rs.subrange(0, j + 1),
        ws.push(w),
        en.push(ea),
        defs.push(nv),
        mk.push(mv),
        vals + row,
        org + row_org(j, row.len() as int),
    );
    assert forall|k: int| #![trigger ws1[k]] 0 <= k < ws1.len() implies {
        let (a0, a1, ac, av) = ws1[k];
        &&& decl_ok(o, ss1[k] as int, es1[k] as int, a0, a1, ac, av)
        &&& rs1[k].0 == o.subrange(0, ss1[k] as int)
        &&& rs1[k].3 == o.subrange(ss1[k] as int, es1[k] as int)
        &&& en1s[k].start == a0 && en1s[k].name_end == a1
        &&& defs1[k]@.len() == av.len()
        &&& forall|q: int| 0 <= q < av.len() ==> (#[trigger] defs1[k]@[q]).start == av[q].ns && defs1[k]@[q].name_end == av[q].ne
        &&& mk1[k]@.len() == av.len()
        &&& forall|q: int| 0 <= q < av.len() ==> #[trigger] mk1[k]@[q] == has_val(o, av[q])
        &&& forall|q: int|
            0 <= q < av.len() ==> (#[trigger] defs1[k]@[q]).end < vl1.len() && dn_ok(o, av[q], rs1[k].0, vl1[defs1[k]@[q].end as int])
                && or1[defs1[k]@[q].end as int] == (k, q)
    } by {
        if k < j {
            assert(ws1[k] == ws[k] && en1s[k] == en[k] && defs1[k] == defs[k] && mk1[k] == mk[k]);
            assert(ss1[k] == ss.subrange(0, j)[k]);
            assert(es1[k] == es.subrange(0, j)[k]);
            assert(rs1[k] == rs.subrange(0, j)[k]);
            let av = ws[k].3;
            assert forall|q: int| 0 <= q < av.len() implies (#[trigger] defs1[k]@[q]).end < vl1.len() && dn_ok(
                o,
                av[q],
                rs1[k].0,
                vl1[defs1[k]@[q].end as int],
            ) && or1[defs1[k]@[q].end as int] == (k, q) by {
                assert(defs[k]@[q].end < vals.len());
                assert(vl1[defs[k]@[q].end as int] == vals[defs[k]@[q].end as int]);
                assert(or1[defs[k]@[q].end as int] == org[defs[k]@[q].end as int]);
            }
        } else {
            let (a0, a1, ac, av) = w;
            assert(ss1[k] == ss[j] && es1[k] == es[j] && rs1[k] == rs[j]);
            assert(defs1[k] == nv && mk1[k] == mv);
            assert forall|q: int| 0 <= q < av.len() implies (#[trigger] defs1[k]@[q]).end < vl1.len() && dn_ok(
                o,
                av[q],
                rs1[k].0,
                vl1[defs1[k]@[q].end as int],
            ) && or1[defs1[k]@[q].end as int] == (k, q) by {
                assert(vl1[vals.len() + q] == row[q]);
                assert(or1[vals.len() + q] == row_org(j, row.len() as int)[q]);
            }
        }
    }
    assert forall|f: int| 0 <= f < or1.len() implies 0 <= (#[trigger] or1[f]).0 < ws1.len() && 0 <= or1[f].1 < ws1[or1[f].0].3.len() by {
        if f < org.len() {
            assert(or1[f] == org[f]);
            assert(ws1[org[f].0] == ws[org[f].0]);
        } else {
            assert(or1[f] == row_org(j, row.len() as int)[f - org.len()]);
        }
    }
    assert forall|f1: int, f2: int| 0 <= f1 < f2 < or1.len() implies lexlt(#[trigger] or1[f1], #[trigger] or1[f2]) by {
        if f2 < org.len() {
            assert(or1[f1] == org[f1] && or1[f2] == org[f2]);
        } else if f1 < org.len() {
            assert(or1[f1] == org[f1]);
            assert(or1[f2] == row_org(j, row.len() as int)[f2 - org.len()]);
        } else {
            assert(or1[f1] == row_org(j, row.len() as int)[f1 - org.len()]);
            assert(or1[f2] == row_org(j, row.len() as int)[f2 - org.len()]);
        }
    }
    assert(ss1.len() == es1.len() == rs1.len() == ws1.len() == en1s.len() == defs1.len() && mk1.len() == ws1.len());
    assert(crate::oosbtab::tab_shape(o, ss1, es1, rs1, ws1, en1s, defs1));
}

/// Sums of two lists one after the other.
pub proof fn lemma_frange_cat(a: Seq<nat>, b: Seq<nat>)
    ensures
        crate::firstdef::frange(a + b, (a.len() + b.len()) as int) == crate::firstdef::frange(a, a.len() as int) + crate::firstdef::frange(
            b,
            b.len() as int,
        ),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        let b2 = b.drop_last();
        lemma_frange_cat(a, b2);
        crate::oosbtab::lemma_frange_same(a + b2, a + b, (a.len() + b2.len()) as int);
        crate::oosbtab::lemma_frange_same(b2, b, b2.len() as int);
        assert((a + b)[(a.len() + b.len()) - 1] == b[b.len() - 1]);
    }
}

/// One row's cost fits the loop's bound.
proof fn lemma_nrow_cost(nn: nat, lt: nat, tl: nat, rr: int, d: int, od: int, ssz: int, has: bool, cr: int, rl: int, ub: int)
    requires
        0 <= d <= od,
        0 <= rl <= d,
        rr >= 0,
        ssz >= 0,
        cr <= dnrow_cost(nn, lt, tl, rr, d, ssz, has),
        ub == crate::dfltmeas::dmeas_bound(nn, lt, tl, rr, od),
    ensures
        cr + 2 * rl + 5 <= (crate::anorm::nrate(lt) + 204) * d + 210 + (crate::anorm::nrate(lt) + 4) * ssz + if has { ub } else { 0 },
{
    reveal(crate::dfltmeas::dmeas_bound);
    let cl = crate::sortnames::clog(lt) as int;
    let b = crate::anorm::nrate(lt) as int;
    assert(2 * (cl + 1) * (5 * d) <= 2 * (cl + 1) * (5 * od)) by (nonlinear_arith)
        requires
            cl >= 0,
            0 <= d <= od,
    ;
    assert((b + 204) * d == (b + 7) * d + 197 * d) by (nonlinear_arith);
}

/// What the table may cost, with `d` the DTD as read's length, `rn` its roots, `dn` those with a
/// reference in their default values, `ub` one such root's tables (`dfltmeas::dmeas_bound`), `l`
/// the length of the names the tables can hold, and `ssz` the replacement texts the values read.
pub open spec fn dnt_cost(d: nat, rn: nat, dn: nat, ub: int, l: nat, ssz: int) -> int {
    (crate::anorm::nrate(l) + 204) * d + 210 * rn + 2 + dn * ub + (crate::anorm::nrate(l) + 4) * ssz + crate::firstdef::bg_cost(
        d + 2 * rn,
        rn,
        4 * d,
    ) as int
}


/// The default the table gives the attribute `a` of the element type `n`: its value `w`,
/// normalized for its declared type over the declarations before its binding, which is at `kp`
/// (`tree::default_at`: the `AttlistDecl` and the place in it).
pub open spec fn dentry_ok(ctx: TreeCtx, n: Seq<u32>, a: Seq<u32>, w: Option<Vec<u32>>, kp: (int, int)) -> bool {
    let rs = dtd_roots(ctx.sa, ctx.x0);
    exists|v: Seq<u32>|
        #[trigger] att_default_of(ctx.sa, ctx.x0, n, a, kp.0, v) && default_at(ctx, n, a, kp.0, kp.1) && (forall|t: Seq<u32>, w2: Seq<u32>|
            att_type_of(ctx.sa, ctx.x0, n, a, t) && #[trigger] att_norm(rs[kp.0].0, t, v, w2) ==> (w matches Some(wv) && w2 == wv@)) && (
        w matches Some(wv) ==> forall|t: Seq<u32>| #[trigger] att_type_of(ctx.sa, ctx.x0, n, a, t) ==> att_norm(rs[kp.0].0, t, v, wv@))
}

/// Where the definition `q` of root `k` starts in its declaration.
pub open spec fn dplace(ss: Seq<usize>, ws: Seq<RootWalk>, k: int, q: int) -> int {
    ws[k].3[q].start - ss[k]
}

/// A marked first binding of the tables is where its default binds (`tree::default_at`).
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
proof fn lemma_dent_place(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    ctx: TreeCtx,
    k: int,
    q: int,
    v: Seq<u32>,
)
    requires
        crate::dvtab::mtab_ok(o, ss, es, rs, ws, en, defs, mk),
        rs == dtd_roots(ctx.sa, ctx.x0),
        mfirst(o, en, defs, mk, k, q),
        att_default_of(ctx.sa, ctx.x0, key(o, en, k), dnm(o, defs, k, q), k, v),
    ensures
        default_at(ctx, key(o, en, k), dnm(o, defs, k, q), k, dplace(ss, ws, k, q)),
{
    hide(decl_ok);
    hide(default_at);
    hide(att_default_of);
    let (en0, en1, cc, w) = ws[k];
    let n = key(o, en, k);
    let a = dnm(o, defs, k, q);
    let s = ss[k] as int;
    let e = es[k] as int;
    let d = rs[k].3;
    assert(vd(defs, k, q));
    assert(decl_ok(o, s, e, en0, en1, cc, w) && d == o.subrange(s, e));
    lemma_tab_names(o, ss, es, rs, ws, en, defs, mk, k);
    lemma_firstkq_decl(o, ss, es, rs, ws, en, defs, mk, k, q);
    assert(first_named(o, w, a, q));
    assert(pruvo_xml_spec::names::p_name_grammar()(a)) by {
        assert(crate::oosbtab::p_name_grammar_of(o, w, q));
    }
    assert(pruvo_xml_spec::names::p_name_grammar()(n) && d.len() == e - s) by {
        reveal(decl_ok);
    }
    let p = pruvo_xml_spec::interp::attrs::lemma_has_default_at(ctx, n, a, k, v);
    let (v2, t2, e2) = pruvo_xml_spec::interp::attrs::lemma_default_at_parts(ctx, n, a, k, p);
    assert(pruvo_xml_spec::common::p_att_value()(v2)) by {
        reveal(att_default_of);
    }
    pruvo_xml_spec::interp::defaults::lemma_valued_typed(d, a, t2, v2, p, e2);
    pruvo_xml_spec::interp::normalize::lemma_typed_is_def(d, a, t2, p, e2);
    let q2 = crate::attdefs::lemma_binding_is(o, s, e, en0, en1, cc, w, n, a, p, e2);
    assert(q2 == q) by {
        if q2 < q {
            assert(dname(o, w, q2) != a);
        } else if q < q2 {
            assert(dname(o, w, q) != a);
        }
    }
}

/// A marked first binding's definition gives its attribute's declared type.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
proof fn lemma_dent_type(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    ctx: TreeCtx,
    k: int,
    q: int,
)
    requires
        crate::dvtab::mtab_ok(o, ss, es, rs, ws, en, defs, mk),
        rs == dtd_roots(ctx.sa, ctx.x0),
        mfirst(o, en, defs, mk, k, q),
    ensures
        forall|t: Seq<u32>| #[trigger] att_type_of(ctx.sa, ctx.x0, key(o, en, k), dnm(o, defs, k, q), t) ==> crate::dnorm::typed(o, ws[k].3[q], t),
{
    hide(decl_ok);
    hide(attlist_binds);
    let (en0, en1, cc, w) = ws[k];
    let n = key(o, en, k);
    let a = dnm(o, defs, k, q);
    let s = ss[k] as int;
    let e = es[k] as int;
    assert(vd(defs, k, q));
    assert(decl_ok(o, s, e, en0, en1, cc, w) && rs[k].3 == o.subrange(s, e));
    lemma_tab_names(o, ss, es, rs, ws, en, defs, mk, k);
    lemma_firstkq_decl(o, ss, es, rs, ws, en, defs, mk, k, q);
    assert(pruvo_xml_spec::names::p_name_grammar()(a)) by {
        assert(crate::oosbtab::p_name_grammar_of(o, w, q));
    }
    assert forall|t: Seq<u32>| #[trigger] att_type_of(ctx.sa, ctx.x0, n, a, t) implies crate::dnorm::typed(o, w[q], t) by {
        crate::attdefs::lemma_declares(o, s, e, en0, en1, cc, w, n, a);
        assert(attlist_declares(rs[k].3, n, a));
        let k3 = choose|k3: int|
            0 <= k3 < rs.len() && #[trigger] attlist_binds(rs[k3].3, n, a, t) && forall|k4: int|
                0 <= k4 < k3 ==> !#[trigger] attlist_declares(rs[k4].3, n, a);
        assert(k3 == k) by {
            if k3 < k {
                let (b0, b1, bc, bw) = ws[k3];
                assert(decl_ok(o, ss[k3] as int, es[k3] as int, b0, b1, bc, bw) && rs[k3].3 == o.subrange(ss[k3] as int, es[k3] as int));
                let q4 = crate::ttab::lemma_binds_def(o, ss[k3] as int, es[k3] as int, b0, b1, bc, bw, n, a, t);
                crate::attdefs::lemma_declares(o, ss[k3] as int, es[k3] as int, b0, b1, bc, bw, n, a);
                assert(dname(o, bw, q4) == a);
                assert(!attlist_declares(rs[k3].3, key(o, en, k), dnm(o, defs, k, q)));
            }
        }
        let q3 = crate::ttab::lemma_binds_def(o, s, e, en0, en1, cc, w, n, a, t);
        assert(q3 == q) by {
            if q3 < q {
                assert(dname(o, w, q3) != a);
            } else if q < q3 {
                assert(dname(o, w, q) != a);
            }
        }
    }
}

/// **A marked first binding of the tables is the default its value says** (`dentry_ok`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_dentry(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    vals: Seq<Option<Vec<u32>>>,
    org: Seq<(int, int)>,
    ctx: TreeCtx,
    k: int,
    q: int,
)
    requires
        ntab_ok(o, ss, es, rs, ws, en, defs, mk, vals, org),
        rs == dtd_roots(ctx.sa, ctx.x0),
        mfirst(o, en, defs, mk, k, q),
    ensures
        0 <= k < ws.len(),
        0 <= q < ws[k].3.len(),
        dentry_ok(ctx, key(o, en, k), dnm(o, defs, k, q), vals[defs[k]@[q].end as int], (k, dplace(ss, ws, k, q))),
{
    hide(decl_ok);
    hide(dn_ok);
    hide(att_norm);
    hide(default_at);
    hide(att_type_of);
    hide(crate::dvtab::mtab_ok);
    let vs = crate::dvtab::lemma_mfirst_val(o, ss, es, rs, ws, en, defs, mk, ctx.sa, ctx.x0, k, q);
    let w = ws[k].3;
    let n = key(o, en, k);
    let a = dnm(o, defs, k, q);
    let v = o.subrange(vs, w[q].end as int);
    lemma_dent_place(o, ss, es, rs, ws, en, defs, mk, ctx, k, q, v);
    lemma_dent_type(o, ss, es, rs, ws, en, defs, mk, ctx, k, q);
    assert(vd(defs, k, q));
    assert(defs[k]@[q].end < vals.len() && dn_ok(o, w[q], rs[k].0, vals[defs[k]@[q].end as int]));
    let wv = vals[defs[k]@[q].end as int];
    let kp = (k, dplace(ss, ws, k, q));
    assert(dentry_ok(ctx, n, a, wv, kp)) by {
        reveal(dn_ok);
        assert(kp.0 == k && kp.1 == dplace(ss, ws, k, q));
        assert(att_default_of(ctx.sa, ctx.x0, n, a, kp.0, v));
        assert(default_at(ctx, n, a, kp.0, kp.1));
        assert forall|t: Seq<u32>, w2: Seq<u32>|
            att_type_of(ctx.sa, ctx.x0, n, a, t) && #[trigger] att_norm(rs[k].0, t, v, w2) implies (wv matches Some(x) && w2 == x@) by {
            assert(crate::dnorm::typed(o, w[q], t));
        }
        if wv is Some {
            assert forall|t: Seq<u32>| #[trigger] att_type_of(ctx.sa, ctx.x0, n, a, t) implies att_norm(rs[k].0, t, v, wv->Some_0@) by {
                assert(crate::dnorm::typed(o, w[q], t));
                let vs2 = choose|vs2: int|
                    #[trigger] val_at(o, w[q], vs2) && forall|ty: Seq<u32>| #[trigger] crate::dnorm::typed(o, w[q], ty) ==> att_norm(
                        rs[k].0,
                        ty,
                        o.subrange(vs2, w[q].end as int),
                        wv->Some_0@,
                    );
                crate::attdefs::lemma_val_unique(o, w[q], vs, vs2);
            }
        }
        assert(forall|t: Seq<u32>, w2: Seq<u32>|
            att_type_of(ctx.sa, ctx.x0, n, a, t) && #[trigger] att_norm(rs[kp.0].0, t, v, w2) ==> (wv matches Some(x) && w2 == x@));
    }
}


/// The definitions of a declaration start in order.
proof fn lemma_starts_mono(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>, q1: int, q2: int)
    requires
        decl_ok(t, s, e, en0, en1, c, v),
        0 <= q1 < q2 < v.len(),
    ensures
        v[q1].start < v[q2].start,
    decreases q2 - q1,
{
    hide(decl_ok);
    hide(crate::dvmeas::dpos);
    crate::dvmeas::lemma_dpos_next_pub(t, s, e, en0, en1, c, v, q2 - 1);
    crate::dvmeas::lemma_dpos_next_pub(t, s, e, en0, en1, c, v, q2);
    crate::dvmeas::lemma_dpos_next_pub(t, s, e, en0, en1, c, v, q1);
    if q1 < q2 - 1 {
        lemma_starts_mono(t, s, e, en0, en1, c, v, q1, q2 - 1);
    }
}

/// Each flat place's binding: its declaration and where its definition starts in it.
pub open spec fn kps(ss: Seq<usize>, ws: Seq<RootWalk>, org: Seq<(int, int)>) -> Seq<(int, int)> {
    Seq::new(org.len(), |f: int| (org[f].0, dplace(ss, ws, org[f].0, org[f].1)))
}

/// **The flat places are in the order of the bindings** (`interp::attrs::key_lt`).
pub proof fn lemma_kps_sorted(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    vals: Seq<Option<Vec<u32>>>,
    org: Seq<(int, int)>,
)
    requires
        ntab_ok(o, ss, es, rs, ws, en, defs, mk, vals, org),
    ensures
        forall|f1: int, f2: int|
            0 <= f1 < f2 < org.len() ==> pruvo_xml_spec::interp::attrs::key_lt(
                #[trigger] kps(ss, ws, org)[f1].0,
                kps(ss, ws, org)[f1].1,
                #[trigger] kps(ss, ws, org)[f2].0,
                kps(ss, ws, org)[f2].1,
            ),
{
    hide(decl_ok);
    assert forall|f1: int, f2: int| 0 <= f1 < f2 < org.len() implies pruvo_xml_spec::interp::attrs::key_lt(
        #[trigger] kps(ss, ws, org)[f1].0,
        kps(ss, ws, org)[f1].1,
        #[trigger] kps(ss, ws, org)[f2].0,
        kps(ss, ws, org)[f2].1,
    ) by {
        assert(lexlt(org[f1], org[f2]));
        let k = org[f1].0;
        if k == org[f2].0 {
            assert(0 <= org[f1] .0 < ws.len() && 0 <= org[f2].1 < ws[k].3.len());
            let (en0, en1, cc, w) = ws[k];
            assert(decl_ok(o, ss[k] as int, es[k] as int, en0, en1, cc, w));
            lemma_starts_mono(o, ss[k] as int, es[k] as int, en0, en1, cc, w, org[f1].1, org[f2].1);
        }
    }
}


/// The entries of the groups have distinct places.
pub open spec fn ends_distinct(gs: Seq<crate::firstdef::BGroup>) -> bool {
    forall|i: int, x: int, i2: int, x2: int|
        0 <= i < gs.len() && 0 <= x < gs[i].atts@.len() && 0 <= i2 < gs.len() && 0 <= x2 < gs[i2].atts@.len() && (i != i2 || x != x2)
            ==> (#[trigger] gs[i].atts@[x]).end != (#[trigger] gs[i2].atts@[x2]).end
}

/// The table's results: `gs` the groups of the attributes with a default, by element type, each
/// entry's `end` its place in `vals`, and `kp` each place's binding, in order.
pub open spec fn dtab_ok(o: Seq<u32>, ctx: TreeCtx, gs: Seq<crate::firstdef::BGroup>, vals: Seq<Option<Vec<u32>>>, kp: Seq<(int, int)>) -> bool {
    &&& crate::oosbtab::groups_sorted(o, gs)
    &&& forall|n: Seq<u32>, a: Seq<u32>| #[trigger] crate::firstdef::in_groups(o, gs, n, a) == pruvo_xml_spec::defaults::has_default(ctx.sa, ctx.x0, n, a)
    &&& kp.len() == vals.len()
    &&& forall|i: int, x: int|
        0 <= i < gs.len() && 0 <= x < gs[i].atts@.len() ==> (#[trigger] gs[i].atts@[x]).end < vals.len() && dentry_ok(
            ctx,
            crate::firstdef::gname(o, gs[i]),
            crate::atts::att_name(o, gs[i].atts@[x]),
            vals[gs[i].atts@[x].end as int],
            kp[gs[i].atts@[x].end as int],
        )
    &&& forall|f1: int, f2: int|
        0 <= f1 < f2 < kp.len() ==> pruvo_xml_spec::interp::attrs::key_lt(#[trigger] kp[f1].0, kp[f1].1, #[trigger] kp[f2].0, kp[f2].1)
    &&& ends_distinct(gs)
}

/// The groups hold exactly the attributes with a default.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_groups_have(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    vals: Seq<Option<Vec<u32>>>,
    org: Seq<(int, int)>,
    ctx: TreeCtx,
    gs: Seq<crate::firstdef::BGroup>,
)
    requires
        ntab_ok(o, ss, es, rs, ws, en, defs, mk, vals, org),
        rs == dtd_roots(ctx.sa, ctx.x0),
        crate::firstdef::groups_ok(o, en, defs, mk, gs),
    ensures
        forall|n: Seq<u32>, a: Seq<u32>| #[trigger] crate::firstdef::in_groups(o, gs, n, a) == pruvo_xml_spec::defaults::has_default(ctx.sa, ctx.x0, n, a),
{
    hide(ntab_ok);
    hide(crate::dvtab::mtab_ok);
    hide(mfirst);
    hide(key);
    hide(dnm);
    hide(att_default_of);
    hide(crate::firstdef::strict);
    assert(crate::dvtab::mtab_ok(o, ss, es, rs, ws, en, defs, mk) && org.len() == vals.len()) by {
        reveal(ntab_ok);
    }
    assert forall|n: Seq<u32>, a: Seq<u32>| #[trigger] crate::firstdef::in_groups(o, gs, n, a) == pruvo_xml_spec::defaults::has_default(
        ctx.sa,
        ctx.x0,
        n,
        a,
    ) by {
        if crate::firstdef::in_groups(o, gs, n, a) {
            let (i, x) = choose|i: int, x: int|
                0 <= i < gs.len() && 0 <= x < gs[i].atts@.len() && crate::firstdef::gname(o, gs[i]) == n && crate::atts::att_name(
                    o,
                    #[trigger] gs[i].atts@[x],
                ) == a;
            assert(crate::firstdef::has_src(o, en, defs, mk, crate::firstdef::gname(o, gs[i]), crate::atts::att_name(o, gs[i].atts@[x])));
            let (k, q) = choose|k: int, q: int| #[trigger] mfirst(o, en, defs, mk, k, q) && key(o, en, k) == n && dnm(o, defs, k, q) == a;
            let vs = crate::dvtab::lemma_mfirst_val(o, ss, es, rs, ws, en, defs, mk, ctx.sa, ctx.x0, k, q);
        }
        if pruvo_xml_spec::defaults::has_default(ctx.sa, ctx.x0, n, a) {
            let (k, v) = choose|k: int, v: Seq<u32>| #[trigger] att_default_of(ctx.sa, ctx.x0, n, a, k, v);
            let q = crate::dvtab::lemma_val_mfirst(o, ss, es, rs, ws, en, defs, mk, ctx.sa, ctx.x0, n, a, k, v);
            assert(crate::firstdef::in_groups(o, gs, key(o, en, k), dnm(o, defs, k, q)));
        }
    }
}

/// The groups' entries have distinct places (`ends_distinct`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_groups_distinct(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    vals: Seq<Option<Vec<u32>>>,
    org: Seq<(int, int)>,
    ctx: TreeCtx,
    gs: Seq<crate::firstdef::BGroup>,
)
    requires
        ntab_ok(o, ss, es, rs, ws, en, defs, mk, vals, org),
        rs == dtd_roots(ctx.sa, ctx.x0),
        crate::firstdef::groups_ok(o, en, defs, mk, gs),
        crate::firstdef::groups_x(o, en, defs, mk, gs),
    ensures
        ends_distinct(gs),
{
    hide(ntab_ok);
    assert(crate::dvtab::mtab_ok(o, ss, es, rs, ws, en, defs, mk) && org.len() == vals.len()) by {
        reveal(ntab_ok);
    }
    assert forall|i: int, x: int, i2: int, x2: int|
        0 <= i < gs.len() && 0 <= x < gs[i].atts@.len() && 0 <= i2 < gs.len() && 0 <= x2 < gs[i2].atts@.len() && (i != i2 || x != x2)
            implies (#[trigger] gs[i].atts@[x]).end != (#[trigger] gs[i2].atts@[x2]).end by {
        let y = gs[i].atts@[x];
        let y2 = gs[i2].atts@[x2];
        assert(crate::firstdef::src_x(o, en, defs, mk, crate::firstdef::gname(o, gs[i]), y));
        assert(crate::firstdef::src_x(o, en, defs, mk, crate::firstdef::gname(o, gs[i2]), y2));
        let (k, q) = choose|k: int, q: int|
            #[trigger] mfirst(o, en, defs, mk, k, q) && key(o, en, k) == crate::firstdef::gname(o, gs[i]) && defs[k]@[q] == y;
        let (k2, q2) = choose|k: int, q: int|
            #[trigger] mfirst(o, en, defs, mk, k, q) && key(o, en, k) == crate::firstdef::gname(o, gs[i2]) && defs[k]@[q] == y2;
        if y.end == y2.end {
            assert(org[y.end as int] == (k, q) && org[y2.end as int] == (k2, q2)) by {
                reveal(ntab_ok);
                assert(ws[k] == ws[k] && ws[k2] == ws[k2]);
                assert(defs[k]@[q] == defs[k]@[q] && defs[k2]@[q2] == defs[k2]@[q2]);
            }
            assert(y == y2);
            if i != i2 {
                if i < i2 {
                    assert(crate::firstdef::gname(o, gs[i]) != crate::firstdef::gname(o, gs[i2]));
                } else {
                    assert(crate::firstdef::gname(o, gs[i2]) != crate::firstdef::gname(o, gs[i]));
                }
            } else {
                assert(crate::firstdef::strict(o, gs[i].atts@));
                if x < x2 {
                    assert(crate::atts::att_name(o, gs[i].atts@[x]) != crate::atts::att_name(o, gs[i].atts@[x2]));
                } else {
                    assert(crate::atts::att_name(o, gs[i].atts@[x2]) != crate::atts::att_name(o, gs[i].atts@[x]));
                }
            }
        }
    }
}

/// **The tables' groups are the table's results** (`dtab_ok`).
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
proof fn lemma_table_results(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    vals: Seq<Option<Vec<u32>>>,
    org: Seq<(int, int)>,
    ctx: TreeCtx,
    gs: Seq<crate::firstdef::BGroup>,
)
    requires
        ntab_ok(o, ss, es, rs, ws, en, defs, mk, vals, org),
        rs == dtd_roots(ctx.sa, ctx.x0),
        crate::firstdef::groups_ok(o, en, defs, mk, gs),
        crate::firstdef::groups_x(o, en, defs, mk, gs),
    ensures
        dtab_ok(o, ctx, gs, vals, kps(ss, ws, org)),
{
    hide(dentry_ok);
    hide(ntab_ok);
    hide(ends_distinct);
    hide(crate::firstdef::in_groups);
    let kp = kps(ss, ws, org);
    assert(crate::dvtab::mtab_ok(o, ss, es, rs, ws, en, defs, mk) && org.len() == vals.len()) by {
        reveal(ntab_ok);
    }
    lemma_groups_have(o, ss, es, rs, ws, en, defs, mk, vals, org, ctx, gs);
    assert forall|i: int, x: int| 0 <= i < gs.len() && 0 <= x < gs[i].atts@.len() implies (#[trigger] gs[i].atts@[x]).end < vals.len()
        && dentry_ok(
        ctx,
        crate::firstdef::gname(o, gs[i]),
        crate::atts::att_name(o, gs[i].atts@[x]),
        vals[gs[i].atts@[x].end as int],
        kp[gs[i].atts@[x].end as int],
    ) by {
        let y = gs[i].atts@[x];
        assert(crate::firstdef::src_x(o, en, defs, mk, crate::firstdef::gname(o, gs[i]), y));
        let (k, q) = choose|k: int, q: int|
            #[trigger] mfirst(o, en, defs, mk, k, q) && key(o, en, k) == crate::firstdef::gname(o, gs[i]) && defs[k]@[q] == y;
        lemma_dentry(o, ss, es, rs, ws, en, defs, mk, vals, org, ctx, k, q);
        assert(y.end < vals.len() && org[y.end as int] == (k, q)) by {
            reveal(ntab_ok);
            assert(ws[k] == ws[k]);
            assert(defs[k]@[q] == defs[k]@[q]);
        }
        assert(kp[y.end as int] == (k, dplace(ss, ws, k, q)));
    }
    lemma_kps_sorted(o, ss, es, rs, ws, en, defs, mk, vals, org);
    lemma_groups_distinct(o, ss, es, rs, ws, en, defs, mk, vals, org, ctx, gs);
}

/// **The table of the DTD's defaults for the tree**, grouped by element type, with their values
/// normalized: a row per default-value root (`dn_row`), then the groups of the first bindings that
/// give a value (`firstdef::bad_groups`). An attribute is in its element type's group exactly when
/// it has a default value; its entry's place holds that value normalized and where it binds.
#[verifier::spinoff_prover]
#[verifier::rlimit(800)]
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn dn_table(
    o: &[u32],
    ss: &[usize],
    es: &[usize],
    tr: &Tree,
    gb: &GeTab,
    g2: &[Vec<Option<usize>>],
    gend: &[usize],
    nl: &Names,
    ids: &[usize],
    rts: &[Option<Vec<u32>>],
    Ghost(ctx): Ghost<TreeCtx>,
    Ghost(lim): Ghost<(nat, nat, nat)>,
    Ghost(bs0): Ghost<Seq<int>>,
    Ghost(gk2): Ghost<Seq<usize>>,
    Ghost(gq2): Ghost<Seq<usize>>,
    Ghost(gnm2): Ghost<Seq<Seq<u32>>>,
    Ghost(gs): Ghost<Seq<int>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (Vec<crate::firstdef::BGroup>, crate::dnorm::Vals, Ghost<Seq<(int, int)>>, Ghost<Seq<nat>>, Ghost<nat>))
    requires
        pruvo_xml_spec::params::dtd_read_b(ctx.sa, lim, ctx.x0) matches pruvo_xml_spec::params::ReadB::Ok(o2, _, _) && o2 == o@,
        ss@.len() == es@.len(),
        ss@.len() == dtd_roots(ctx.sa, ctx.x0).len(),
        forall|j: int|
            0 <= j < ss@.len() ==> (#[trigger] ss@[j]) <= es@[j] <= o@.len() && dtd_roots(ctx.sa, ctx.x0)[j].0 == o@.subrange(0, ss@[j] as int)
                && dtd_roots(ctx.sa, ctx.x0)[j].3 == o@.subrange(ss@[j] as int, es@[j] as int),
        forall|j: int, k: int| 0 <= j < k < ss@.len() ==> #[trigger] es@[j] <= #[trigger] ss@[k],
        crate::dfltchecks::tree_at(tr, tv),
        crate::getab::ge_ok(tr, gb, o@, tv),
        crate::getab::ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
        crate::gepos::gpos_ok(gk2, gnm2, gs, gend@, o@),
        gb.gnm@.len() < usize::MAX / 2,
        crate::anorm::nctx(nl, ids@, gb, rts@, o@, bs0),
        nl.v@.len() <= crate::dtree::lens(tv),
    ensures
        dtab_ok(o@, ctx, res.0@, res.1@, res.2@),
        res.0@.len() <= ss@.len(),
        forall|i: int| 0 <= i < res.0@.len() ==> (#[trigger] res.0@[i]).atts@.len() <= 4 * o@.len(),
        crate::dtag::gsize(res.0@, res.0@.len() as int) <= 4 * o@.len(),
        res.3@.len() == res.1@.len(),
        forall|ms: Seq<(nat, nat, nat)>|
            ms.len() == dtd_roots(ctx.sa, ctx.x0).len() && (forall|k: int|
                0 <= k < ms.len() ==> pruvo_xml_spec::expansion::root_measure(dtd_roots(ctx.sa, ctx.x0)[k], #[trigger] ms[k]))
                ==> crate::firstdef::frange(res.3@, res.3@.len() as int) <= #[trigger] pruvo_xml_spec::expansion::combine_measures(ms).2,
        res.4@ <= dnt_cost(
            o@.len(),
            ss@.len() as nat,
            crate::theorems::roots_with_refs(dtd_roots(ctx.sa, ctx.x0), ss@.len() as int),
            crate::dfltmeas::dmeas_bound(gb.gnm@.len() as nat, crate::dtree::lens(tv), tv.len(), crate::rgraph::rw(rts@, rts@.len() as int), o@.len() as int),
            crate::dtree::lens(tv),
            crate::firstdef::frange(res.3@, res.3@.len() as int) as int,
        ),
{
    hide(crate::dtag::gsize);
    hide(crate::getab::ge_ok_s);
    hide(crate::gepos::gpos_ok);
    hide(crate::dfltchecks::tree_at);
    hide(pruvo_xml_spec::interp::dfltlegal::decls);
    hide(crate::atroots::roots_list);
    hide(crate::getab::ge_ok);
    hide(ntab_ok);
    hide(crate::oosbtab::tab_shape);
    hide(dn_ok);
    hide(decl_ok);
    hide(dnrow_cost);
    hide(crate::dfltmeas::dmeas_bound);
    hide(crate::anorm::nctx);
    hide(dentry_ok);
    let ghost sa = ctx.sa;
    let ghost x0 = ctx.x0;
    let ghost rs = dtd_roots(sa, x0);
    let ghost lt = crate::dtree::lens(tv);
    let ghost rr = crate::rgraph::rw(rts@, rts@.len() as int);
    let ghost nn = gb.gnm@.len() as nat;
    let ghost ub = crate::dfltmeas::dmeas_bound(nn, lt, tv.len(), rr, o@.len() as int);
    let ghost k1 = crate::anorm::nrate(lt) + 204;
    let ghost k2 = crate::anorm::nrate(lt) + 4;
    proof {
        pruvo_xml_spec::interp::params::lemma_dtd_read_b(sa, lim, x0);
        crate::atroots::lemma_dtd_roots_list(sa, x0);
        pruvo_xml_spec::interp::params::lemma_dtd_roots_attlist(sa, x0);
        assert forall|j2: int| 0 <= j2 < ss@.len() implies (#[trigger] ss@[j2]) <= es@[j2] <= o@.len() && rs[j2].0 == o@.subrange(
            0,
            ss@[j2] as int,
        ) && rs[j2].3 == o@.subrange(ss@[j2] as int, es@[j2] as int) by {
            assert(ss@[j2] <= es@[j2] <= o@.len() && dtd_roots(sa, x0)[j2].0 == o@.subrange(0, ss@[j2] as int));
        }
        assert(ss@.subrange(0, 0) =~= Seq::<usize>::empty());
        assert(es@.subrange(0, 0) =~= Seq::<usize>::empty());
        assert(rs.subrange(0, 0) =~= Seq::<DefaultRoot>::empty());
        assert(ntab_ok(
            o@,
            ss@.subrange(0, 0),
            es@.subrange(0, 0),
            rs.subrange(0, 0),
            Seq::empty(),
            Seq::empty(),
            Seq::empty(),
            Seq::empty(),
            Seq::empty(),
            Seq::empty(),
        )) by {
            reveal(ntab_ok);
            reveal(crate::oosbtab::tab_shape);
        }
        crate::dfltall::lemma_rw_nonneg(rts@, rts@.len() as int);
    }
    let n = ss.len();
    let mut en: Vec<Att> = Vec::new();
    let mut defs: Vec<Vec<Att>> = Vec::new();
    let mut mk: Vec<Vec<bool>> = Vec::new();
    let mut vals: crate::dnorm::Vals = Vec::new();
    let ghost mut ws: Seq<RootWalk> = Seq::empty();
    let ghost mut org: Seq<(int, int)> = Seq::empty();
    let ghost mut fsz: Seq<nat> = Seq::empty();
    let ghost mut rsums: Seq<nat> = Seq::empty();
    let mut j: usize = 0;
    let ghost mut cost: int = 0;
    let ghost mut sumd: int = 0;
    let ghost mut dn: nat = 0;
    while j < n
        invariant
            n == ss@.len() == es@.len() == rs.len(),
            j <= n,
            sa == ctx.sa && x0 == ctx.x0,
            rs == dtd_roots(sa, x0),
            pruvo_xml_spec::params::dtd_read(sa, x0) is Ok && pruvo_xml_spec::params::dtd_read(sa, x0)->Ok_0 == o@,
            crate::atroots::roots_list(rs, o@, 0),
            pruvo_xml_spec::interp::dfltlegal::decls(o@),
            forall|k: int| 0 <= k < rs.len() ==> pruvo_xml_spec::attlist::p_attlist_decl()(#[trigger] rs[k].3),
            forall|j2: int|
                0 <= j2 < ss@.len() ==> (#[trigger] ss@[j2]) <= es@[j2] <= o@.len() && rs[j2].0 == o@.subrange(0, ss@[j2] as int)
                    && rs[j2].3 == o@.subrange(ss@[j2] as int, es@[j2] as int),
            forall|j2: int, k: int| 0 <= j2 < k < ss@.len() ==> #[trigger] es@[j2] <= #[trigger] ss@[k],
            crate::dfltchecks::tree_at(tr, tv),
            crate::getab::ge_ok(tr, gb, o@, tv),
            crate::getab::ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
            crate::gepos::gpos_ok(gk2, gnm2, gs, gend@, o@),
            gb.gnm@.len() < usize::MAX / 2,
            crate::anorm::nctx(nl, ids@, gb, rts@, o@, bs0),
            nl.v@.len() <= lt,
            ws.len() == j,
            en@.len() == j && defs@.len() == j && mk@.len() == j,
            ntab_ok(o@, ss@.subrange(0, j as int), es@.subrange(0, j as int), rs.subrange(0, j as int), ws, en@, defs@, mk@, vals@, org),
            crate::sortnames::spans_ok(o@, en@, 0, j as int),
            forall|k: int| 0 <= k < j ==> crate::sortnames::spans_ok(o@, (#[trigger] defs@[k])@, 0, defs@[k]@.len() as int),
            forall|k: int| 0 <= k < j ==> (#[trigger] mk@[k])@.len() == defs@[k]@.len(),
            vals@.len() <= if j > 0 { es@[j - 1] as int } else { 0 },
            fsz.len() == vals@.len(),
            lt == crate::dtree::lens(tv),
            rr == crate::rgraph::rw(rts@, rts@.len() as int),
            nn == gb.gnm@.len(),
            rr >= 0,
            k1 == crate::anorm::nrate(lt) + 204,
            k2 == crate::anorm::nrate(lt) + 4,
            ub == crate::dfltmeas::dmeas_bound(nn, lt, tv.len(), rr, o@.len() as int),
            dn == crate::theorems::roots_with_refs(rs, j as int),
            0 <= sumd <= if j > 0 { es@[j - 1] as int } else { 0 },
            crate::sortnames::wrange(en@, 0, j as int) <= sumd + 2 * j,
            crate::firstdef::frange(crate::firstdef::dweights(defs@), j as int) <= 4 * sumd,
            0 <= cost <= k1 * sumd + 210 * j + dn * ub + k2 * crate::firstdef::frange(fsz, fsz.len() as int),
            rsums.len() == j,
            crate::firstdef::frange(fsz, fsz.len() as int) == crate::firstdef::frange(rsums, j as int),
            forall|i: int| 0 <= i < j ==> crate::readle::root_le(rs[i], #[trigger] rsums[i]),
        decreases n - j,
    {
        let s = ss[j];
        let e = es[j];
        proof {
            assert(s <= e <= o@.len() && rs[j as int].0 == o@.subrange(0, s as int) && rs[j as int].3 == o@.subrange(s as int, e as int));
            if j > 0 {
                assert(es@[j - 1] <= ss@[j as int]);
            }
            assert(crate::atroots::att_at(o@, s as int, e as int)) by {
                reveal(crate::atroots::roots_list);
                assert(rs[j as int].0.len() == s);
                assert(rs[j as int].3.len() == e - s);
            }
        }
        let off = vals.len();
        let (ea, names, marks, row, Ghost(rsz), Ghost(w), Ghost(cr)) = dn_row(
            o,
            s,
            e,
            off,
            tr,
            gb,
            g2,
            gend,
            nl,
            ids,
            rts,
            Ghost(rs[j as int]),
            Ghost(bs0),
            Ghost(gk2),
            Ghost(gq2),
            Ghost(gnm2),
            Ghost(gs),
            Ghost(tv),
        );
        proof {
            lemma_ntab_push(o@, ss@, es@, rs, ws, en@, defs@, mk@, vals@, org, j as int, w, ea, names, marks, row@);
        }
        let ghost v0 = vals@;
        let ghost (en0, defs0, mk0) = (en@, defs@, mk@);
        proof {
            let (a0, a1, ac, av) = w;
            assert(s <= a0 <= a1 <= ac <= e && crate::attdefs::defs_ok(o@, a1, ac, av)) by {
                reveal(decl_ok);
            }
            crate::oosbtab::lemma_defs_weight(o@, a1, ac, av);
            crate::dvtab::lemma_wrange_names(names@, crate::oosbtab::names_of(av), av.len() as int);
            crate::firstdef::lemma_wrange_push(en0, ea);
            let dw0 = crate::firstdef::dweights(defs0);
            let dw = crate::firstdef::dweights(defs0.push(names));
            crate::oosbtab::lemma_frange_same(dw0, dw, j as int);
            assert(crate::firstdef::frange(dw, j + 1) == crate::firstdef::frange(dw, j as int) + dw[j as int]);
            let ssz = crate::firstdef::frange(rsz, rsz.len() as int) as int;
            lemma_nrow_cost(nn, lt, tv.len(), rr, e - s, o@.len() as int, ssz, crate::theorems::root_has_refs(rs[j as int]), cr as int, row@.len() as int, ub);
            assert(crate::theorems::roots_with_refs(rs, j + 1) == crate::theorems::roots_with_refs(rs, j as int) + if crate::theorems::root_has_refs(rs[j as int]) {
                1nat
            } else {
                0nat
            });
            if crate::theorems::root_has_refs(rs[j as int]) {
                assert((dn + 1) * ub == dn * ub + ub) by (nonlinear_arith);
            }
            assert(k1 * (sumd + (e - s)) == k1 * sumd + k1 * (e - s)) by (nonlinear_arith);
            lemma_frange_cat(fsz, rsz);
            let tot = crate::firstdef::frange(fsz, fsz.len() as int) as int;
            assert(k2 * (tot + ssz) == k2 * tot + k2 * ssz) by (nonlinear_arith);
            cost = cost + cr + 2 * row@.len() + 5;
            sumd = sumd + (e - s);
            if crate::theorems::root_has_refs(rs[j as int]) {
                dn = dn + 1;
            }
            org = org + row_org(j as int, row@.len() as int);
            let rsums1 = rsums.push(crate::firstdef::frange(rsz, rsz.len() as int));
            crate::oosbtab::lemma_frange_same(rsums, rsums1, j as int);
            assert(crate::firstdef::frange(rsums1, j + 1) == crate::firstdef::frange(rsums, j as int) + crate::firstdef::frange(rsz, rsz.len() as int));
            assert forall|i: int| 0 <= i < j + 1 implies crate::readle::root_le(rs[i], #[trigger] rsums1[i]) by {
                if i < j {
                    assert(rsums1[i] == rsums[i]);
                }
            }
            rsums = rsums1;
            fsz = fsz + rsz;
        }
        en.push(ea);
        defs.push(names);
        mk.push(marks);
        let mut row = row;
        let ghost row0 = row@;
        vals.append(&mut row);
        proof {
            assert(vals@ == v0 + row0);
            ws = ws.push(w);
            assert(en@ == en0.push(ea) && defs@ == defs0.push(defs@[j as int]) && mk@ == mk0.push(mk@[j as int]));
            assert forall|k: int| 0 <= k < j + 1 implies (#[trigger] en@[k]).start <= en@[k].name_end <= o@.len() by {
                if k < j {
                    assert(en@[k] == en0[k]);
                }
            }
            assert forall|k: int| 0 <= k < j + 1 implies crate::sortnames::spans_ok(o@, (#[trigger] defs@[k])@, 0, defs@[k]@.len() as int) by {
                if k < j {
                    assert(defs@[k] == defs0[k]);
                }
            }
            assert forall|k: int| 0 <= k < j + 1 implies (#[trigger] mk@[k])@.len() == defs@[k]@.len() by {
                if k < j {
                    assert(defs@[k] == defs0[k] && mk@[k] == mk0[k]);
                }
            }
        }
        j += 1;
    }
    let (groups, Ghost(cg)) = crate::firstdef::bad_groups(o, en.as_slice(), defs.as_slice(), mk.as_slice());
    let ghost kp = kps(ss@, ws, org);
    proof {
        assert(sumd <= o@.len()) by {
            if n > 0 {
                assert(ss@[n - 1] <= es@[n - 1] <= o@.len());
            }
        }
        crate::oosbtab::lemma_bg_mono(
            crate::sortnames::wrange(en@, 0, n as int),
            n as nat,
            crate::firstdef::frange(crate::firstdef::dweights(defs@), defs@.len() as int),
            (o@.len() + 2 * n) as nat,
            (4 * o@.len()) as nat,
        );
        assert(crate::sortnames::wrange(en@, 0, en@.len() as int) == crate::sortnames::wrange(en@, 0, n as int));
        assert(k1 * sumd <= k1 * o@.len()) by (nonlinear_arith)
            requires
                k1 >= 0,
                0 <= sumd <= o@.len(),
        ;
        assert forall|i: int| 0 <= i < groups@.len() implies (#[trigger] groups@[i]).atts@.len() <= 4 * o@.len() by {
            assert(groups@[i].atts@.len() <= crate::firstdef::frange(crate::firstdef::dweights(defs@), defs@.len() as int));
        }
        assert(ss@.subrange(0, n as int) =~= ss@);
        assert(es@.subrange(0, n as int) =~= es@);
        assert(rs.subrange(0, n as int) =~= rs);
        lemma_table_results(o@, ss@, es@, rs, ws, en@, defs@, mk@, vals@, org, ctx, groups@);
        assert forall|ms: Seq<(nat, nat, nat)>|
            ms.len() == rs.len() && (forall|k: int| 0 <= k < ms.len() ==> pruvo_xml_spec::expansion::root_measure(rs[k], #[trigger] ms[k]))
                implies crate::firstdef::frange(fsz, fsz.len() as int) <= #[trigger] pruvo_xml_spec::expansion::combine_measures(ms).2 by {
            crate::readle::lemma_roots_le(rs, rsums, ms, n as int);
            assert(ms.subrange(0, n as int) =~= ms);
        }
    }
    (groups, vals, Ghost(kp), Ghost(fsz), Ghost((cost + cg + 1) as nat))
}

} // verus!
