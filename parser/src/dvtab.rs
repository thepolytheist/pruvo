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
use pruvo_spec::interp::measure::Sx;
use pruvo_spec::params::DefaultRoot;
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
    &&& tab_shape(o, ss, es, rs, ws, en, defs)
    &&& mk.len() == ws.len()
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
    sums: Seq<Sx>,
    c: (u128, u128, u128),
    sa: bool,
    x0: Seq<u32>,
    k: int,
    q: int,
) -> (vs: int)
    requires
        vtab_ok(o, ss, es, rs, ws, en, defs, mk, sums, c),
        rs == pruvo_spec::params::dtd_roots(sa, x0),
        mfirst(o, en, defs, mk, k, q),
    ensures
        0 <= k < ws.len(),
        0 <= q < ws[k].3.len(),
        val_at(o, ws[k].3[q], vs),
        pruvo_spec::defaults::att_default_of(sa, x0, key(o, en, k), dnm(o, defs, k, q), k, o.subrange(vs, ws[k].3[q].end as int)),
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
    assert(pruvo_spec::names::p_name_grammar()(a)) by {
        assert(crate::oosbtab::p_name_grammar_of(o, w, q));
    }
    crate::attdefs::lemma_default(o, ss[k] as int, es[k] as int, en0, en1, cc, w, e, a, v);
    assert(first_named(o, w, a, q) && val_at(o, w[q], vs));
    assert(pruvo_spec::defaults::attlist_default(rs[k].3, e, a, v));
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
    sums: Seq<Sx>,
    c: (u128, u128, u128),
    sa: bool,
    x0: Seq<u32>,
    n: Seq<u32>,
    a: Seq<u32>,
    k: int,
    v: Seq<u32>,
) -> (q: int)
    requires
        vtab_ok(o, ss, es, rs, ws, en, defs, mk, sums, c),
        rs == pruvo_spec::params::dtd_roots(sa, x0),
        pruvo_spec::defaults::att_default_of(sa, x0, n, a, k, v),
    ensures
        mfirst(o, en, defs, mk, k, q),
        key(o, en, k) == n,
        dnm(o, defs, k, q) == a,
        exists|vs: int| #[trigger] val_at(o, ws[k].3[q], vs) && v == o.subrange(vs, ws[k].3[q].end as int),
{
    hide(decl_ok);
    let (en0, en1, cc, w) = ws[k];
    assert(decl_ok(o, ss[k] as int, es[k] as int, en0, en1, cc, w) && rs[k].3 == o.subrange(ss[k] as int, es[k] as int));
    assert(pruvo_spec::defaults::attlist_default(rs[k].3, n, a, v));
    crate::attdefs::lemma_default(o, ss[k] as int, es[k] as int, en0, en1, cc, w, n, a, v);
    let (q, vs) = choose|q: int, vs: int| #[trigger] first_named(o, w, a, q) && #[trigger] val_at(o, w[q], vs) && v == o.subrange(vs, w[q].end as int);
    lemma_tab_names(o, ss, es, rs, ws, en, defs, mk, k);
    assert(dnm(o, defs, k, q) == a);
    lemma_firstkq_decl(o, ss, es, rs, ws, en, defs, mk, k, q);
    assert forall|k2: int| 0 <= k2 < k implies !#[trigger] pruvo_spec::normalize::attlist_declares(rs[k2].3, key(o, en, k), dnm(o, defs, k, q)) by {}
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
        pruvo_spec::defaults::attlist_default(rs[k].3, n, a, v),
    ensures
        pruvo_spec::normalize::attlist_declares(rs[k].3, n, a),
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
        rs == pruvo_spec::params::dtd_roots(sa, x0),
        pruvo_spec::defaults::att_default_of(sa, x0, n, a, k1, v1),
        pruvo_spec::defaults::att_default_of(sa, x0, n, a, k2, v2),
    ensures
        k1 == k2,
        v1 == v2,
{
    hide(decl_ok);
    if k1 < k2 {
        lemma_default_declares(o, ss, es, rs, ws, en, defs, k1, n, a, v1);
        assert(!pruvo_spec::normalize::attlist_declares(rs[k1].3, n, a));
    }
    if k2 < k1 {
        lemma_default_declares(o, ss, es, rs, ws, en, defs, k2, n, a, v2);
        assert(!pruvo_spec::normalize::attlist_declares(rs[k2].3, n, a));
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
        pruvo_spec::attlist::p_attlist_decl()(r.3),
        crate::dfltall::root_says(6, r),
        crate::atroots::att_at(o@, s as int, e as int),
        pruvo_spec::interp::dfltlegal::decls(o@),
        crate::dfltchecks::tree_at(tr, tv),
        crate::getab::ge_ok(tr, gb, o@, tv),
        crate::getab::ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
        crate::gepos::gpos_ok(gk2, gnm2, gs, gend@, o@),
        gb.gnm@.len() < usize::MAX / 2,
        ro.len() == gb.gnm@.len(),
        forall|i: int| 0 <= i < ro.len() ==> #[trigger] crate::gerts::rt_ok(ro, gb, o@, i),
        pruvo_spec::interp::measure::caps_ok(c),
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

} // verus!
