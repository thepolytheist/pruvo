//! The defaults of the DTD as read, for the budget over the tree (decision 0018, step 7;
//! `defaults::att_default_of`, `att_default_measure`): for each element type, the attributes with
//! a default value, and that value's measures. Each default-value root's declaration is walked
//! (`attdefs::att_defs`) and its values measured (`dvmeas::dv_root`); the first definition of each
//! element type and attribute name binds (`firstdef::bad_groups`, marked by whether it gives a
//! value). Each table entry's `end` field holds its definition's place in the list of summaries, so
//! a group's entry, which is its first binding's own entry (`firstdef::groups_x`), finds its value's
//! summary.

use crate::attdefs::def_value;
#[cfg(verus_only)]
use crate::attdefs::{ADef, decl_ok, first_named, val_at};
use crate::atts::Att;
#[cfg(verus_only)]
use crate::dvmeas::dv_ok;
#[cfg(verus_only)]
use crate::firstdef::{dnm, firstkq, key, mfirst, vd};
use crate::oosbtab::RootWalk;
#[cfg(verus_only)]
use crate::oosbtab::{lemma_firstkq_decl, lemma_tab_names, tab_shape};
use pruvo_xml_spec::interp::measure::Sx;
use pruvo_xml_spec::params::DefaultRoot;
use vstd::prelude::*;

verus! {

/// The definition `x` gives a default value.
pub open spec fn has_val(o: Seq<u32>, x: ADef) -> bool {
    exists|vs: int| #[trigger] val_at(o, x, vs)
}

/// The tables of the walks `ws`: the shape of `oosbtab::tab_shape`, each definition marked when it
/// gives a value, and its entry's `end` its place in `sums`, which holds its value's summary.
pub open spec fn vtab_ok(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    sums: Seq<Sx>,
    c: (u128, u128, u128),
) -> bool {
    &&& mtab_ok(o, ss, es, rs, ws, en, defs, mk)
    &&& forall|k: int|
        #![trigger ws[k]]
        0 <= k < ws.len() ==> {
            let v = ws[k].3;
            &&& mk[k]@.len() == v.len()
            &&& forall|q: int| 0 <= q < v.len() ==> #[trigger] mk[k]@[q] == has_val(o, v[q])
            &&& forall|q: int|
                0 <= q < v.len() ==> (#[trigger] defs[k]@[q]).end < sums.len() && dv_ok(o, v[q], rs[k].0, sums[defs[k]@[q].end as int], c)
        }
}

/// The tables of the walks `ws`: the shape of `oosbtab::tab_shape`, each definition marked when it
/// gives a value.
pub open spec fn mtab_ok(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
) -> bool {
    &&& tab_shape(o, ss, es, rs, ws, en, defs)
    &&& mk.len() == ws.len()
    &&& forall|k: int|
        #![trigger ws[k]]
        0 <= k < ws.len() ==> {
            let v = ws[k].3;
            &&& mk[k]@.len() == v.len()
            &&& forall|q: int| 0 <= q < v.len() ==> #[trigger] mk[k]@[q] == has_val(o, v[q])
        }
}

/// **A marked first binding of the tables is a default value of the DTD** (`att_default_of`).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_mfirst_val(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    sa: bool,
    x0: Seq<u32>,
    k: int,
    q: int,
) -> (vs: int)
    requires
        mtab_ok(o, ss, es, rs, ws, en, defs, mk),
        rs == pruvo_xml_spec::params::dtd_roots(sa, x0),
        mfirst(o, en, defs, mk, k, q),
    ensures
        0 <= k < ws.len(),
        0 <= q < ws[k].3.len(),
        val_at(o, ws[k].3[q], vs),
        pruvo_xml_spec::defaults::att_default_of(sa, x0, key(o, en, k), dnm(o, defs, k, q), k, o.subrange(vs, ws[k].3[q].end as int)),
{
    hide(decl_ok);
    let (en0, en1, cc, w) = ws[k];
    assert(vd(defs, k, q));
    assert(decl_ok(o, ss[k] as int, es[k] as int, en0, en1, cc, w) && rs[k].3 == o.subrange(ss[k] as int, es[k] as int));
    lemma_tab_names(o, ss, es, rs, ws, en, defs, mk, k);
    let a = dnm(o, defs, k, q);
    let e = key(o, en, k);
    assert(mk[k]@[q] == has_val(o, w[q]));
    let vs = choose|vs: int| #[trigger] val_at(o, w[q], vs);
    let v = o.subrange(vs, w[q].end as int);
    lemma_firstkq_decl(o, ss, es, rs, ws, en, defs, mk, k, q);
    assert(pruvo_xml_spec::names::p_name_grammar()(a)) by {
        assert(crate::oosbtab::p_name_grammar_of(o, w, q));
    }
    crate::attdefs::lemma_default(o, ss[k] as int, es[k] as int, en0, en1, cc, w, e, a, v);
    assert(first_named(o, w, a, q) && val_at(o, w[q], vs));
    assert(pruvo_xml_spec::defaults::attlist_default(rs[k].3, e, a, v));
    vs
}

/// **A default value of the DTD is a marked first binding of the tables.**
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_val_mfirst(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    sa: bool,
    x0: Seq<u32>,
    n: Seq<u32>,
    a: Seq<u32>,
    k: int,
    v: Seq<u32>,
) -> (q: int)
    requires
        mtab_ok(o, ss, es, rs, ws, en, defs, mk),
        rs == pruvo_xml_spec::params::dtd_roots(sa, x0),
        pruvo_xml_spec::defaults::att_default_of(sa, x0, n, a, k, v),
    ensures
        mfirst(o, en, defs, mk, k, q),
        key(o, en, k) == n,
        dnm(o, defs, k, q) == a,
        exists|vs: int| #[trigger] val_at(o, ws[k].3[q], vs) && v == o.subrange(vs, ws[k].3[q].end as int),
{
    hide(decl_ok);
    let (en0, en1, cc, w) = ws[k];
    assert(decl_ok(o, ss[k] as int, es[k] as int, en0, en1, cc, w) && rs[k].3 == o.subrange(ss[k] as int, es[k] as int));
    assert(pruvo_xml_spec::defaults::attlist_default(rs[k].3, n, a, v));
    crate::attdefs::lemma_default(o, ss[k] as int, es[k] as int, en0, en1, cc, w, n, a, v);
    let (q, vs) = choose|q: int, vs: int| #[trigger] first_named(o, w, a, q) && #[trigger] val_at(o, w[q], vs) && v == o.subrange(vs, w[q].end as int);
    lemma_tab_names(o, ss, es, rs, ws, en, defs, mk, k);
    assert(dnm(o, defs, k, q) == a);
    lemma_firstkq_decl(o, ss, es, rs, ws, en, defs, mk, k, q);
    assert forall|k2: int| 0 <= k2 < k implies !#[trigger] pruvo_xml_spec::normalize::attlist_declares(rs[k2].3, key(o, en, k), dnm(o, defs, k, q)) by {}
    assert(firstkq(o, en, defs, k, q));
    assert(mk[k]@[q]);
    q
}

/// A default value's declaration declares its attribute.
proof fn lemma_default_declares(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    k: int,
    n: Seq<u32>,
    a: Seq<u32>,
    v: Seq<u32>,
)
    requires
        tab_shape(o, ss, es, rs, ws, en, defs),
        0 <= k < ws.len(),
        pruvo_xml_spec::defaults::attlist_default(rs[k].3, n, a, v),
    ensures
        pruvo_xml_spec::normalize::attlist_declares(rs[k].3, n, a),
{
    hide(decl_ok);
    let (en0, en1, cc, w) = ws[k];
    assert(decl_ok(o, ss[k] as int, es[k] as int, en0, en1, cc, w) && rs[k].3 == o.subrange(ss[k] as int, es[k] as int));
    crate::attdefs::lemma_default(o, ss[k] as int, es[k] as int, en0, en1, cc, w, n, a, v);
    crate::attdefs::lemma_declares(o, ss[k] as int, es[k] as int, en0, en1, cc, w, n, a);
    let (q, vs) = choose|q: int, vs: int| #[trigger] first_named(o, w, a, q) && #[trigger] val_at(o, w[q], vs) && v == o.subrange(vs, w[q].end as int);
    assert(crate::attdefs::dname(o, w, q) == a);
}

/// **An attribute has one default value for an element type**: one binding root, one value.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_default_unique(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    sa: bool,
    x0: Seq<u32>,
    n: Seq<u32>,
    a: Seq<u32>,
    k1: int,
    v1: Seq<u32>,
    k2: int,
    v2: Seq<u32>,
)
    requires
        tab_shape(o, ss, es, rs, ws, en, defs),
        rs == pruvo_xml_spec::params::dtd_roots(sa, x0),
        pruvo_xml_spec::defaults::att_default_of(sa, x0, n, a, k1, v1),
        pruvo_xml_spec::defaults::att_default_of(sa, x0, n, a, k2, v2),
    ensures
        k1 == k2,
        v1 == v2,
{
    hide(decl_ok);
    if k1 < k2 {
        lemma_default_declares(o, ss, es, rs, ws, en, defs, k1, n, a, v1);
        assert(!pruvo_xml_spec::normalize::attlist_declares(rs[k1].3, n, a));
    }
    if k2 < k1 {
        lemma_default_declares(o, ss, es, rs, ws, en, defs, k2, n, a, v2);
        assert(!pruvo_xml_spec::normalize::attlist_declares(rs[k2].3, n, a));
    }
    assert(k1 == k2);
    let k = k1;
    let (en0, en1, cc, w) = ws[k];
    assert(decl_ok(o, ss[k] as int, es[k] as int, en0, en1, cc, w) && rs[k].3 == o.subrange(ss[k] as int, es[k] as int));
    crate::attdefs::lemma_default(o, ss[k] as int, es[k] as int, en0, en1, cc, w, n, a, v1);
    crate::attdefs::lemma_default(o, ss[k] as int, es[k] as int, en0, en1, cc, w, n, a, v2);
    let (qa, va) = choose|q: int, vs: int| #[trigger] first_named(o, w, a, q) && #[trigger] val_at(o, w[q], vs) && v1 == o.subrange(vs, w[q].end as int);
    let (qb, vb) = choose|q: int, vs: int| #[trigger] first_named(o, w, a, q) && #[trigger] val_at(o, w[q], vs) && v2 == o.subrange(vs, w[q].end as int);
    if qa < qb {
        assert(crate::attdefs::dname(o, w, qa) != a);
    }
    if qb < qa {
        assert(crate::attdefs::dname(o, w, qb) != a);
    }
    assert(qa == qb);
    crate::attdefs::lemma_val_unique(o, w[qa], va, vb);
}

/// What one row may cost: the walk, the values, and per definition a check and two pushes.
pub open spec fn dvrow_cost(n: nat, l: nat, t: nat, r: int, d: int, has: bool) -> int {
    175 * d + 200 + crate::dvmeas::dv_cost(n, l, t, r, d, d, has) + 5 * d + 1
}

/// **One root's row**: the `AttlistDecl` `o[s..e]`'s element type, its definitions' names as
/// entries whose `end` counts from `off`, whether each gives a value, and each value's summary.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
// The definitions' end is read only by the proof, which normal builds erase.
#[allow(clippy::too_many_arguments, clippy::type_complexity, unused_variables)]
pub fn dv_row(
    o: &[u32],
    s: usize,
    e: usize,
    off: usize,
    tr: &crate::bind::Tree,
    gb: &crate::getab::GeTab,
    g2: &[Vec<Option<usize>>],
    gend: &[usize],
    c: (u128, u128, u128),
    Ghost(r): Ghost<DefaultRoot>,
    Ghost(gk2): Ghost<Seq<usize>>,
    Ghost(gq2): Ghost<Seq<usize>>,
    Ghost(gnm2): Ghost<Seq<Seq<u32>>>,
    Ghost(gs): Ghost<Seq<int>>,
    Ghost(ro): Ghost<Seq<Option<Vec<u32>>>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (Att, Vec<Att>, Vec<bool>, Vec<Sx>, Ghost<RootWalk>, Ghost<nat>))
    requires
        s <= e <= o@.len(),
        off + (e - s) <= usize::MAX,
        r.0 == o@.subrange(0, s as int),
        r.3 == o@.subrange(s as int, e as int),
        pruvo_xml_spec::attlist::p_attlist_decl()(r.3),
        crate::dfltall::root_says(6, r),
        crate::atroots::att_at(o@, s as int, e as int),
        pruvo_xml_spec::interp::dfltlegal::decls(o@),
        crate::dfltchecks::tree_at(tr, tv),
        crate::getab::ge_ok(tr, gb, o@, tv),
        crate::getab::ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
        crate::gepos::gpos_ok(gk2, gnm2, gs, gend@, o@),
        gb.gnm@.len() < usize::MAX / 2,
        ro.len() == gb.gnm@.len(),
        forall|i: int| 0 <= i < ro.len() ==> #[trigger] crate::gerts::rt_ok(ro, gb, o@, i),
        pruvo_xml_spec::interp::measure::caps_ok(c),
    ensures
        ({
            let (en0, en1, cc, v) = res.4@;
            &&& decl_ok(o@, s as int, e as int, en0, en1, cc, v)
            &&& res.0.start == en0 && res.0.name_end == en1
            &&& res.1@.len() == v.len() && res.2@.len() == v.len() && res.3@.len() == v.len()
            &&& v.len() <= e - s
            &&& forall|q: int|
                0 <= q < v.len() ==> (#[trigger] res.1@[q]).start == v[q].ns && res.1@[q].name_end == v[q].ne && res.1@[q].end == off + q
            &&& forall|q: int| 0 <= q < v.len() ==> #[trigger] res.2@[q] == has_val(o@, v[q])
            &&& forall|q: int| 0 <= q < v.len() ==> dv_ok(o@, v[q], r.0, #[trigger] res.3@[q], c)
            &&& crate::sortnames::spans_ok(o@, res.1@, 0, v.len() as int)
            &&& res.0.start <= res.0.name_end <= o@.len()
        }),
        res.5@ <= dvrow_cost(
            gb.gnm@.len() as nat,
            crate::dtree::lens(tv),
            tv.len(),
            crate::rgraph::rw(ro, ro.len() as int),
            e - s,
            crate::theorems::root_has_refs(r),
        ),
{
    hide(decl_ok);
    hide(crate::dvmeas::dv_cost);
    proof {
        assert(o@.subrange(s as int, e as int) == r.3);
    }
    let (en0, en1, v, cc, Ghost(ca)) = crate::attdefs::att_defs(o, s, e);
    let (sums, Ghost(cd)) = crate::dvmeas::dv_root(
        o,
        s,
        e,
        v.as_slice(),
        tr,
        gb,
        g2,
        gend,
        c,
        Ghost(r),
        Ghost(en0 as int),
        Ghost(en1 as int),
        Ghost(cc as int),
        Ghost(gk2),
        Ghost(gq2),
        Ghost(gnm2),
        Ghost(gs),
        Ghost(ro),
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
        reveal(crate::dvmeas::dv_cost);
    }
    (Att { start: en0, name_end: en1, end: en1 }, names, mk, sums, Ghost((en0 as int, en1 as int, cc as int, v@)), Ghost((ca + cd + cost + 1) as nat))
}

/// One more row of the tables.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_vtab_push(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    sums: Seq<Sx>,
    c: (u128, u128, u128),
    j: int,
    w: RootWalk,
    ea: Att,
    nv: Vec<Att>,
    mv: Vec<bool>,
    row: Seq<Sx>,
)
    requires
        0 <= j < ss.len() == es.len() == rs.len(),
        ws.len() == j,
        vtab_ok(o, ss.subrange(0, j), es.subrange(0, j), rs.subrange(0, j), ws, en, defs, mk, sums, c),
        rs[j].0 == o.subrange(0, ss[j] as int),
        rs[j].3 == o.subrange(ss[j] as int, es[j] as int),
        ({
            let (en0, en1, cc, v) = w;
            &&& decl_ok(o, ss[j] as int, es[j] as int, en0, en1, cc, v)
            &&& ea.start == en0 && ea.name_end == en1
            &&& nv@.len() == v.len() && mv@.len() == v.len() && row.len() == v.len()
            &&& forall|q: int|
                0 <= q < v.len() ==> (#[trigger] nv@[q]).start == v[q].ns && nv@[q].name_end == v[q].ne && nv@[q].end == sums.len() + q
            &&& forall|q: int| 0 <= q < v.len() ==> #[trigger] mv@[q] == has_val(o, v[q])
            &&& forall|q: int| 0 <= q < v.len() ==> dv_ok(o, v[q], rs[j].0, #[trigger] row[q], c)
        }),
    ensures
        vtab_ok(
            o,
            ss.subrange(0, j + 1),
            es.subrange(0, j + 1),
            rs.subrange(0, j + 1),
            ws.push(w),
            en.push(ea),
            defs.push(nv),
            mk.push(mv),
            sums + row,
            c,
        ),
{
    hide(decl_ok);
    hide(dv_ok);
    let (ss1, es1, rs1, ws1, en1s, defs1, mk1, sm1) = (
        ss.subrange(0, j + 1),
        es.subrange(0, j + 1),
        rs.subrange(0, j + 1),
        ws.push(w),
        en.push(ea),
        defs.push(nv),
        mk.push(mv),
        sums + row,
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
            0 <= q < av.len() ==> (#[trigger] defs1[k]@[q]).end < sm1.len() && dv_ok(o, av[q], rs1[k].0, sm1[defs1[k]@[q].end as int], c)
    } by {
        if k < j {
            assert(ws1[k] == ws[k] && en1s[k] == en[k] && defs1[k] == defs[k] && mk1[k] == mk[k]);
            assert(ss1[k] == ss.subrange(0, j)[k]);
            assert(es1[k] == es.subrange(0, j)[k]);
            assert(rs1[k] == rs.subrange(0, j)[k]);
            let av = ws[k].3;
            assert forall|q: int| 0 <= q < av.len() implies (#[trigger] defs1[k]@[q]).end < sm1.len() && dv_ok(o, av[q], rs1[k].0, sm1[defs1[k]@[q].end as int], c) by {
                assert(defs[k]@[q].end < sums.len());
                assert(sm1[defs[k]@[q].end as int] == sums[defs[k]@[q].end as int]);
            }
        } else {
            let (a0, a1, ac, av) = w;
            assert(ss1[k] == ss[j] && es1[k] == es[j] && rs1[k] == rs[j]);
            assert(defs1[k] == nv && mk1[k] == mv);
            assert forall|q: int| 0 <= q < av.len() implies (#[trigger] defs1[k]@[q]).end < sm1.len() && dv_ok(o, av[q], rs1[k].0, sm1[defs1[k]@[q].end as int], c) by {
                assert(sm1[sums.len() + q] == row[q]);
            }
        }
    }
    assert(ss1.len() == es1.len() == rs1.len() == ws1.len() == en1s.len() == defs1.len() && mk1.len() == ws1.len());
    assert(tab_shape(o, ss1, es1, rs1, ws1, en1s, defs1));
}

/// The measures of the default value of the attribute `a` of the element type `n`.
pub open spec fn adm(sa: bool, x0: Seq<u32>, n: Seq<u32>, a: Seq<u32>) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)| pruvo_xml_spec::defaults::att_default_measure(sa, x0, n, a, m)
}

/// The entry `y` of the group of the element type `n` finds its default value's summary in `sums`.
pub open spec fn entry_ok(o: Seq<u32>, sa: bool, x0: Seq<u32>, sums: Seq<Sx>, c: (u128, u128, u128), n: Seq<u32>, y: Att) -> bool {
    &&& y.end < sums.len()
    &&& pruvo_xml_spec::interp::measure::summ_ok(adm(sa, x0, n, crate::atts::att_name(o, y)), pruvo_xml_spec::interp::measure::sv(sums[y.end as int]), pruvo_xml_spec::interp::measure::cv(c))
    &&& pruvo_xml_spec::interp::measure::le_c(pruvo_xml_spec::interp::measure::sv(sums[y.end as int]), pruvo_xml_spec::interp::measure::cv(c))
}

/// A marked first binding's entry finds its default value's summary.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_entry(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    sums: Seq<Sx>,
    c: (u128, u128, u128),
    sa: bool,
    x0: Seq<u32>,
    k: int,
    q: int,
)
    requires
        vtab_ok(o, ss, es, rs, ws, en, defs, mk, sums, c),
        rs == pruvo_xml_spec::params::dtd_roots(sa, x0),
        mfirst(o, en, defs, mk, k, q),
    ensures
        entry_ok(o, sa, x0, sums, c, key(o, en, k), defs[k]@[q]),
{
    hide(dv_ok);
    let vs = lemma_mfirst_val(o, ss, es, rs, ws, en, defs, mk, sa, x0, k, q);
    let w = ws[k].3;
    let v = o.subrange(vs, w[q].end as int);
    let n = key(o, en, k);
    let a = dnm(o, defs, k, q);
    let y = defs[k]@[q];
    assert(y.end < sums.len() && dv_ok(o, w[q], rs[k].0, sums[y.end as int], c));
    let d = (w[q].ne - w[q].ns) as nat;
    assert(a.len() == d) by {
        lemma_tab_names(o, ss, es, rs, ws, en, defs, mk, k);
        assert(a == crate::attdefs::dname(o, w, q));
        let (en0, en1, cc, _) = ws[k];
        assert(decl_ok(o, ss[k] as int, es[k] as int, en0, en1, cc, w));
        assert(crate::attdefs::defs_ok(o, en1, cc, w));
        assert(crate::attdefs::def_ok(o, w[q]));
    }
    let p = pruvo_xml_spec::interp::treemeasure::size_shifted(pruvo_xml_spec::interp::treemeasure::dm_p(rs[k].0, v), d);
    assert(pruvo_xml_spec::interp::measure::summ_ok(p, pruvo_xml_spec::interp::measure::sv(sums[y.end as int]), pruvo_xml_spec::interp::measure::cv(c))
        && pruvo_xml_spec::interp::measure::le_c(pruvo_xml_spec::interp::measure::sv(sums[y.end as int]), pruvo_xml_spec::interp::measure::cv(c))) by {
        reveal(dv_ok);
    }
    assert forall|m: (nat, nat, nat)| #[trigger] p(m) == adm(sa, x0, n, a)(m) by {
        if p(m) {
            let mm = choose|mm: (nat, nat, nat)| #[trigger] pruvo_xml_spec::interp::treemeasure::dm_p(rs[k].0, v)(mm) && m == (mm.0, mm.1, mm.2 + d);
            pruvo_xml_spec::interp::treemeasure::lemma_dm_p(rs[k], v, mm);
        }
        if adm(sa, x0, n, a)(m) {
            let (k2, v2, dm) = choose|k2: int, v2: Seq<u32>, dm: (nat, nat, nat)|
                #![trigger pruvo_xml_spec::defaults::att_default_of(sa, x0, n, a, k2, v2), pruvo_xml_spec::defaults::default_measure(pruvo_xml_spec::params::dtd_roots(sa, x0)[k2], v2, dm)]
                pruvo_xml_spec::defaults::att_default_of(sa, x0, n, a, k2, v2) && pruvo_xml_spec::defaults::default_measure(
                    pruvo_xml_spec::params::dtd_roots(sa, x0)[k2],
                    v2,
                    dm,
                ) && m == (dm.0, dm.1, dm.2 + a.len());
            lemma_default_unique(o, ss, es, rs, ws, en, defs, sa, x0, n, a, k, v, k2, v2);
            pruvo_xml_spec::interp::treemeasure::lemma_dm_p(rs[k], v, dm);
            assert(pruvo_xml_spec::interp::treemeasure::dm_p(rs[k].0, v)(dm));
        }
    }
    pruvo_xml_spec::interp::entities::lemma_summ_same(
        p,
        adm(sa, x0, n, a),
        pruvo_xml_spec::interp::measure::sv(sums[y.end as int]),
        pruvo_xml_spec::interp::measure::cv(c),
    );
}

/// What the table may cost, with `d` the DTD as read's length, `rn` its roots, `dn` those with a
/// reference in their default values, `ub` one such root's graph (`dfltmeas::dmeas_bound`), and
/// lookups in `cl` steps.
pub open spec fn dt_cost(d: nat, rn: nat, dn: nat, ub: int, cl: nat) -> int {
    (10 * (cl + 1) + 204) * d + 210 * rn + 2 + dn * ub + crate::firstdef::bg_cost(d + 2 * rn, rn, 4 * d) as int
}

/// Entries with the same names weigh the same.
pub proof fn lemma_wrange_names(v1: Seq<Att>, v2: Seq<Att>, b: int)
    requires
        0 <= b <= v1.len(),
        b <= v2.len(),
        forall|i: int| 0 <= i < b ==> v1[i].start == v2[i].start && v1[i].name_end == v2[i].name_end,
    ensures
        crate::sortnames::wrange(v1, 0, b) == crate::sortnames::wrange(v2, 0, b),
    decreases b,
{
    if b > 0 {
        lemma_wrange_names(v1, v2, b - 1);
    }
}

/// One row's cost fits the loop's bound.
proof fn lemma_row_cost(nn: nat, lt: nat, tl: nat, rr: int, d: int, od: int, has: bool, cr: int, ub: int)
    requires
        0 <= d <= od,
        rr >= 0,
        cr <= dvrow_cost(nn, lt, tl, rr, d, has),
        ub == crate::dfltmeas::dmeas_bound(nn, lt, tl, rr, od),
    ensures
        cr + 2 * d + 5 <= (10 * (crate::sortnames::clog(lt) + 1) + 204) * d + 210 + if has { ub } else { 0 },
{
    reveal(crate::dfltmeas::dmeas_bound);
    let cl = crate::sortnames::clog(lt) as int;
    assert(2 * (cl + 1) * (5 * d) <= 2 * (cl + 1) * (5 * od)) by (nonlinear_arith)
        requires
            cl >= 0,
            0 <= d <= od,
    ;
    assert(2 * (cl + 1) * (5 * d) == 10 * (cl + 1) * d) by (nonlinear_arith);
    assert((10 * (cl + 1) + 204) * d == 10 * (cl + 1) * d + 204 * d) by (nonlinear_arith);
}

/// **The table of the DTD's defaults**, grouped by element type, and the summaries of their
/// values: a row per default-value root (`dv_row`), then the groups of the first bindings that give
/// a value (`firstdef::bad_groups`). An attribute is in its element type's group exactly when it has
/// a default value, and its entry finds that value's measures.
#[verifier::spinoff_prover]
#[verifier::rlimit(800)]
#[allow(clippy::too_many_arguments)]
pub fn dflt_table(
    o: &[u32],
    ss: &[usize],
    es: &[usize],
    tr: &crate::bind::Tree,
    gb: &crate::getab::GeTab,
    g2: &[Vec<Option<usize>>],
    gend: &[usize],
    c: (u128, u128, u128),
    Ghost(sa): Ghost<bool>,
    Ghost(lim): Ghost<(nat, nat, nat)>,
    Ghost(x0): Ghost<Seq<u32>>,
    Ghost(gk2): Ghost<Seq<usize>>,
    Ghost(gq2): Ghost<Seq<usize>>,
    Ghost(gnm2): Ghost<Seq<Seq<u32>>>,
    Ghost(gs): Ghost<Seq<int>>,
    Ghost(ro): Ghost<Seq<Option<Vec<u32>>>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (Vec<crate::firstdef::BGroup>, Vec<Sx>, Ghost<nat>))
    requires
        pruvo_xml_spec::params::dtd_read_b(sa, lim, x0) matches pruvo_xml_spec::params::ReadB::Ok(o2, _, _) && o2 == o@,
        ss@.len() == es@.len(),
        ss@.len() == pruvo_xml_spec::params::dtd_roots(sa, x0).len(),
        forall|j: int|
            0 <= j < ss@.len() ==> (#[trigger] ss@[j]) <= es@[j] <= o@.len() && pruvo_xml_spec::params::dtd_roots(sa, x0)[j].0 == o@.subrange(
                0,
                ss@[j] as int,
            ) && pruvo_xml_spec::params::dtd_roots(sa, x0)[j].3 == o@.subrange(ss@[j] as int, es@[j] as int),
        forall|j: int, k: int| 0 <= j < k < ss@.len() ==> #[trigger] es@[j] <= #[trigger] ss@[k],
        forall|k: int| 0 <= k < ss@.len() ==> crate::dfltall::root_says(6, #[trigger] pruvo_xml_spec::params::dtd_roots(sa, x0)[k]),
        crate::dfltchecks::tree_at(tr, tv),
        crate::getab::ge_ok(tr, gb, o@, tv),
        crate::getab::ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
        crate::gepos::gpos_ok(gk2, gnm2, gs, gend@, o@),
        gb.gnm@.len() < usize::MAX / 2,
        ro.len() == gb.gnm@.len(),
        forall|i: int| 0 <= i < ro.len() ==> #[trigger] crate::gerts::rt_ok(ro, gb, o@, i),
        pruvo_xml_spec::interp::measure::caps_ok(c),
    ensures
        crate::oosbtab::groups_sorted(o@, res.0@),
        forall|n: Seq<u32>, a: Seq<u32>| #[trigger] crate::firstdef::in_groups(o@, res.0@, n, a) == pruvo_xml_spec::defaults::has_default(sa, x0, n, a),
        res.0@.len() <= ss@.len(),
        forall|i: int| 0 <= i < res.0@.len() ==> (#[trigger] res.0@[i]).atts@.len() <= 4 * o@.len(),
        crate::dtag::gsize(res.0@, res.0@.len() as int) <= 4 * o@.len(),
        forall|i: int, x: int|
            0 <= i < res.0@.len() && 0 <= x < res.0@[i].atts@.len() ==> entry_ok(
                o@,
                sa,
                x0,
                res.1@,
                c,
                crate::firstdef::gname(o@, res.0@[i]),
                #[trigger] res.0@[i].atts@[x],
            ),
        res.2@ <= dt_cost(
            o@.len(),
            ss@.len(),
            crate::theorems::roots_with_refs(pruvo_xml_spec::params::dtd_roots(sa, x0), ss@.len() as int),
            crate::dfltmeas::dmeas_bound(gb.gnm@.len() as nat, crate::dtree::lens(tv), tv.len(), crate::rgraph::rw(ro, ro.len() as int), o@.len() as int),
            crate::sortnames::clog(crate::dtree::lens(tv)),
        ),
{
    hide(crate::dtag::gsize);
    hide(crate::getab::ge_ok_s);
    hide(crate::gepos::gpos_ok);
    hide(crate::dfltchecks::tree_at);
    hide(crate::gerts::rt_ok);
    hide(pruvo_xml_spec::interp::dfltlegal::decls);
    hide(crate::atroots::roots_list);
    hide(crate::getab::ge_ok);
    hide(vtab_ok);
    hide(tab_shape);
    hide(dv_ok);
    hide(entry_ok);
    hide(decl_ok);
    hide(dvrow_cost);
    hide(crate::dfltmeas::dmeas_bound);
    let ghost rs = pruvo_xml_spec::params::dtd_roots(sa, x0);
    let ghost lt = crate::dtree::lens(tv);
    let ghost rr = crate::rgraph::rw(ro, ro.len() as int);
    let ghost nn = gb.gnm@.len() as nat;
    let ghost cl = crate::sortnames::clog(lt) as int;
    let ghost ub = crate::dfltmeas::dmeas_bound(nn, lt, tv.len(), rr, o@.len() as int);
    let ghost k1 = 10 * (cl + 1) + 204;
    proof {
        pruvo_xml_spec::interp::params::lemma_dtd_read_b(sa, lim, x0);
        crate::atroots::lemma_dtd_roots_list(sa, x0);
        pruvo_xml_spec::interp::params::lemma_dtd_roots_attlist(sa, x0);
        assert forall|j2: int| 0 <= j2 < ss@.len() implies (#[trigger] ss@[j2]) <= es@[j2] <= o@.len() && rs[j2].0 == o@.subrange(
            0,
            ss@[j2] as int,
        ) && rs[j2].3 == o@.subrange(ss@[j2] as int, es@[j2] as int) by {
            assert(ss@[j2] <= es@[j2] <= o@.len() && pruvo_xml_spec::params::dtd_roots(sa, x0)[j2].0 == o@.subrange(0, ss@[j2] as int));
        }
        assert(ss@.subrange(0, 0) =~= Seq::<usize>::empty());
        assert(es@.subrange(0, 0) =~= Seq::<usize>::empty());
        assert(rs.subrange(0, 0) =~= Seq::<DefaultRoot>::empty());
        assert(vtab_ok(o@, ss@.subrange(0, 0), es@.subrange(0, 0), rs.subrange(0, 0), Seq::empty(), Seq::empty(), Seq::empty(), Seq::empty(), Seq::empty(), c)) by {
            reveal(vtab_ok);
            reveal(tab_shape);
        }
    }
    let n = ss.len();
    let mut en: Vec<Att> = Vec::new();
    let mut defs: Vec<Vec<Att>> = Vec::new();
    let mut mk: Vec<Vec<bool>> = Vec::new();
    let mut sums: Vec<Sx> = Vec::new();
    let ghost mut ws: Seq<RootWalk> = Seq::empty();
    let mut j: usize = 0;
    let ghost mut cost: int = 0;
    let ghost mut sumd: int = 0;
    let ghost mut dn: nat = 0;
    proof {
        crate::dfltall::lemma_rw_nonneg(ro, ro.len() as int);
    }
    while j < n
        invariant
            n == ss@.len() == es@.len() == rs.len(),
            j <= n,
            rs == pruvo_xml_spec::params::dtd_roots(sa, x0),
            pruvo_xml_spec::params::dtd_read(sa, x0) is Ok && pruvo_xml_spec::params::dtd_read(sa, x0)->Ok_0 == o@,
            crate::atroots::roots_list(rs, o@, 0),
            pruvo_xml_spec::interp::dfltlegal::decls(o@),
            forall|k: int| 0 <= k < rs.len() ==> pruvo_xml_spec::attlist::p_attlist_decl()(#[trigger] rs[k].3),
            forall|k: int| 0 <= k < rs.len() ==> crate::dfltall::root_says(6, #[trigger] rs[k]),
            forall|j2: int|
                0 <= j2 < ss@.len() ==> (#[trigger] ss@[j2]) <= es@[j2] <= o@.len() && rs[j2].0 == o@.subrange(0, ss@[j2] as int)
                    && rs[j2].3 == o@.subrange(ss@[j2] as int, es@[j2] as int),
            forall|j2: int, k: int| 0 <= j2 < k < ss@.len() ==> #[trigger] es@[j2] <= #[trigger] ss@[k],
            crate::dfltchecks::tree_at(tr, tv),
            crate::getab::ge_ok(tr, gb, o@, tv),
            crate::getab::ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
            crate::gepos::gpos_ok(gk2, gnm2, gs, gend@, o@),
            gb.gnm@.len() < usize::MAX / 2,
            ro.len() == gb.gnm@.len(),
            forall|i: int| 0 <= i < ro.len() ==> #[trigger] crate::gerts::rt_ok(ro, gb, o@, i),
            pruvo_xml_spec::interp::measure::caps_ok(c),
            ws.len() == j,
            en@.len() == j && defs@.len() == j && mk@.len() == j,
            vtab_ok(o@, ss@.subrange(0, j as int), es@.subrange(0, j as int), rs.subrange(0, j as int), ws, en@, defs@, mk@, sums@, c),
            crate::sortnames::spans_ok(o@, en@, 0, j as int),
            forall|k: int| 0 <= k < j ==> crate::sortnames::spans_ok(o@, (#[trigger] defs@[k])@, 0, defs@[k]@.len() as int),
            forall|k: int| 0 <= k < j ==> (#[trigger] mk@[k])@.len() == defs@[k]@.len(),
            sums@.len() <= if j > 0 { es@[j - 1] as int } else { 0 },
            lt == crate::dtree::lens(tv),
            rr == crate::rgraph::rw(ro, ro.len() as int),
            nn == gb.gnm@.len(),
            rr >= 0,
            cl == crate::sortnames::clog(lt) as int,
            k1 == 10 * (cl + 1) + 204,
            ub == crate::dfltmeas::dmeas_bound(nn, lt, tv.len(), rr, o@.len() as int),
            dn == crate::theorems::roots_with_refs(rs, j as int),
            0 <= sumd <= if j > 0 { es@[j - 1] as int } else { 0 },
            crate::sortnames::wrange(en@, 0, j as int) <= sumd + 2 * j,
            crate::firstdef::frange(crate::firstdef::dweights(defs@), j as int) <= 4 * sumd,
            0 <= cost <= k1 * sumd + 210 * j + dn * ub,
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
        let off = sums.len();
        let (ea, names, marks, row, Ghost(w), Ghost(cr)) = dv_row(
            o,
            s,
            e,
            off,
            tr,
            gb,
            g2,
            gend,
            c,
            Ghost(rs[j as int]),
            Ghost(gk2),
            Ghost(gq2),
            Ghost(gnm2),
            Ghost(gs),
            Ghost(ro),
            Ghost(tv),
        );
        proof {
            lemma_vtab_push(o@, ss@, es@, rs, ws, en@, defs@, mk@, sums@, c, j as int, w, ea, names, marks, row@);
        }
        let ghost s0 = sums@;
        let ghost (en0, defs0, mk0) = (en@, defs@, mk@);
        proof {
            let (a0, a1, ac, av) = w;
            assert(s <= a0 <= a1 <= ac <= e && crate::attdefs::defs_ok(o@, a1, ac, av)) by {
                reveal(decl_ok);
            }
            crate::oosbtab::lemma_defs_weight(o@, a1, ac, av);
            lemma_wrange_names(names@, crate::oosbtab::names_of(av), av.len() as int);
            crate::firstdef::lemma_wrange_push(en0, ea);
            let dw0 = crate::firstdef::dweights(defs0);
            let dw = crate::firstdef::dweights(defs0.push(names));
            crate::oosbtab::lemma_frange_same(dw0, dw, j as int);
            assert(crate::firstdef::frange(dw, j + 1) == crate::firstdef::frange(dw, j as int) + dw[j as int]);
            lemma_row_cost(nn, lt, tv.len(), rr, e - s, o@.len() as int, crate::theorems::root_has_refs(rs[j as int]), cr as int, ub);
            assert(crate::theorems::roots_with_refs(rs, j + 1) == crate::theorems::roots_with_refs(rs, j as int) + if crate::theorems::root_has_refs(rs[j as int]) {
                1nat
            } else {
                0nat
            });
            if crate::theorems::root_has_refs(rs[j as int]) {
                assert((dn + 1) * ub == dn * ub + ub) by (nonlinear_arith);
            }
            assert(k1 * (sumd + (e - s)) == k1 * sumd + k1 * (e - s)) by (nonlinear_arith);
            assert(row@.len() <= e - s);
            cost = cost + cr + 2 * row@.len() + 5;
            sumd = sumd + (e - s);
            if crate::theorems::root_has_refs(rs[j as int]) {
                dn = dn + 1;
            }
        }
        en.push(ea);
        defs.push(names);
        mk.push(marks);
        let mut q: usize = 0;
        while q < row.len()
            invariant
                q <= row@.len(),
                sums@ == s0 + row@.subrange(0, q as int),
            decreases row@.len() - q,
        {
            sums.push(row[q]);
            proof {
                assert(row@.subrange(0, q + 1) == row@.subrange(0, q as int).push(row@[q as int]));
            }
            q += 1;
        }
        proof {
            assert(row@.subrange(0, row@.len() as int) =~= row@);
            ws = ws.push(w);
            assert(ss@.subrange(0, j + 1) == ss@.subrange(0, j + 1));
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
        assert(cost + cg + 1 <= dt_cost(o@.len(), n as nat, dn, ub, cl as nat));
        assert forall|i: int| 0 <= i < groups@.len() implies (#[trigger] groups@[i]).atts@.len() <= 4 * o@.len() by {
            assert(groups@[i].atts@.len() <= crate::firstdef::frange(crate::firstdef::dweights(defs@), defs@.len() as int));
        }
    }
    proof {
        assert(ss@.subrange(0, n as int) =~= ss@);
        assert(es@.subrange(0, n as int) =~= es@);
        assert(rs.subrange(0, n as int) =~= rs);
        let (ens, dfs, mks) = (en@, defs@, mk@);
        assert(mtab_ok(o@, ss@, es@, rs, ws, ens, dfs, mks)) by {
            reveal(vtab_ok);
        }
        assert forall|nn: Seq<u32>, a: Seq<u32>| #[trigger] crate::firstdef::in_groups(o@, groups@, nn, a) == pruvo_xml_spec::defaults::has_default(sa, x0, nn, a) by {
            if crate::firstdef::in_groups(o@, groups@, nn, a) {
                let (i, x) = choose|i: int, x: int|
                    0 <= i < groups@.len() && 0 <= x < groups@[i].atts@.len() && crate::firstdef::gname(o@, groups@[i]) == nn && crate::atts::att_name(
                        o@,
                        #[trigger] groups@[i].atts@[x],
                    ) == a;
                assert(crate::firstdef::src_x(o@, ens, dfs, mks, nn, groups@[i].atts@[x]));
                let (k, q) = choose|k: int, q: int|
                    #[trigger] mfirst(o@, ens, dfs, mks, k, q) && key(o@, ens, k) == nn && dfs[k]@[q] == groups@[i].atts@[x];
                let vs = lemma_mfirst_val(o@, ss@, es@, rs, ws, ens, dfs, mks, sa, x0, k, q);
                assert(dnm(o@, dfs, k, q) == a);
            }
            if pruvo_xml_spec::defaults::has_default(sa, x0, nn, a) {
                let (k, v) = choose|k: int, v: Seq<u32>| #[trigger] pruvo_xml_spec::defaults::att_default_of(sa, x0, nn, a, k, v);
                let q = lemma_val_mfirst(o@, ss@, es@, rs, ws, ens, dfs, mks, sa, x0, nn, a, k, v);
            }
        }
        assert forall|i: int, x: int|
            0 <= i < groups@.len() && 0 <= x < groups@[i].atts@.len() implies entry_ok(
            o@,
            sa,
            x0,
            sums@,
            c,
            crate::firstdef::gname(o@, groups@[i]),
            #[trigger] groups@[i].atts@[x],
        ) by {
            assert(crate::firstdef::src_x(o@, ens, dfs, mks, crate::firstdef::gname(o@, groups@[i]), groups@[i].atts@[x]));
            let (k, q) = choose|k: int, q: int|
                #[trigger] mfirst(o@, ens, dfs, mks, k, q) && key(o@, ens, k) == crate::firstdef::gname(o@, groups@[i]) && dfs[k]@[q]
                    == groups@[i].atts@[x];
            lemma_entry(o@, ss@, es@, rs, ws, ens, dfs, mks, sums@, c, sa, x0, k, q);
        }
    }
    (groups, sums, Ghost((cost + cg + 1) as nat))
}

} // verus!
