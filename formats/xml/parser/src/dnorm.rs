//! The default values of the DTD as read, normalized (decision 0018, step 6: the tree;
//! `tree::defaulted_att`): each definition's value read over the declarations before its
//! `AttlistDecl` (decision 0009) and normalized for the definition's own type, which is the
//! attribute's declared type when the definition binds (`normalize::att_type_of`). A declaration
//! whose default values reference no entity reads them at depth 0 over the whole DTD's tables
//! (`anorm::att_norm_plain`); one that does, over Bind's table masked to the declarations before it
//! (`dfltchecks::root_graph`), as its measures are taken (`dvmeas::dv_root`).

use crate::anorm::{att_norm_plain, att_norm_x};
use crate::attdefs::{ADef, def_value};
#[cfg(verus_only)]
use crate::attdefs::{decl_ok, def_ok, val_at};
use crate::badnames::Names;
use crate::bind::Tree;
use crate::dfltchecks::root_graph;
#[cfg(verus_only)]
use crate::dfltchecks::{root_graph_cost, root_graph_ok, tree_at};
#[cfg(verus_only)]
use crate::dtree::lens;
#[cfg(verus_only)]
use crate::gepos::gpos_ok;
#[cfg(verus_only)]
use crate::gerts::rt_ok;
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::getab::ge_ok_s;
#[cfg(verus_only)]
use crate::rgraph::{path_ctx, rw};
use crate::rtrefs::scan_p;
#[cfg(verus_only)]
use crate::sortnames::clog;
#[cfg(verus_only)]
use crate::theorems::root_has_refs;
#[cfg(verus_only)]
use pruvo_xml_spec::attlist::p_att_type;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{att_value_t, attlist_default_refs, name_leaf, nothing};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::dfltlegal::decls;
use pruvo_xml_spec::interp::refscan::ScX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::{RefT, Sc, lemma_attlist_default_refs_scan, sc_view, scan};
#[cfg(verus_only)]
use pruvo_xml_spec::normalize::{att_def_typed, att_norm};
use pruvo_xml_spec::params::DefaultRoot;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Each definition's normalized default value, if it has one.
pub type Vals = Vec<Option<Vec<u32>>>;

/// The definition `x` gives the type `ty`.
pub open spec fn typed(o: Seq<u32>, x: ADef, ty: Seq<u32>) -> bool {
    att_def_typed(o.subrange(x.ns as int, x.ne as int), ty)(o.subrange(x.start as int, x.end as int)) && p_att_type()(ty)
}

/// `w` is the value of the definition `x` normalized for its type over the declarations `y`: when
/// it has one, `w` is it, and when it has none, `w` is `None`.
pub open spec fn dn_ok(o: Seq<u32>, x: ADef, y: Seq<u32>, w: Option<Vec<u32>>) -> bool {
    &&& w matches Some(wv) ==> exists|vs: int|
        #[trigger] val_at(o, x, vs) && forall|ty: Seq<u32>| #[trigger] typed(o, x, ty) ==> att_norm(y, ty, o.subrange(vs, x.end as int), wv@)
    &&& forall|vs: int, ty: Seq<u32>, w2: Seq<u32>|
        val_at(o, x, vs) && typed(o, x, ty) && #[trigger] att_norm(y, ty, o.subrange(vs, x.end as int), w2) ==> (w matches Some(wv) && w2
            == wv@)
}

/// What normalizing one definition's value may cost, with `kn` names in the tables read, `l` the
/// definition's length and `sz` the replacement texts read.
pub open spec fn def_cost(kn: nat, l: int, sz: int) -> int {
    3 * l + 6 + crate::anorm::an_cost(kn, l, sz)
}

/// **The default value of the definition `x`, normalized for its type over the declarations `y`**:
/// read over the tables of `xc`, which are `y`'s, or, for a value that references no entity
/// (`plain`), any declarations' at depth 0.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
#[allow(clippy::too_many_arguments)]
pub fn norm_def(
    o: &[u32],
    x: ADef,
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    rts: &[Option<Vec<u32>>],
    plain: bool,
    Ghost(xc): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(y): Ghost<Seq<u32>>,
) -> (r: (Option<Vec<u32>>, Ghost<nat>, Ghost<nat>))
    requires
        def_ok(o@, x),
        crate::anorm::nctx(nl, ids@, g, rts@, xc, bs),
        plain ==> forall|vs: int|
            #[trigger] val_at(o@, x, vs) ==> att_value_t(nothing(), nothing(), name_leaf(true))(o@.subrange(vs, x.end as int), Seq::<RefT>::empty()),
        !plain ==> xc == y,
    ensures
        dn_ok(o@, x, y, r.0),
        plain ==> r.1@ == 0,
        r.2@ <= def_cost(nl.v@.len() as nat, x.end - x.start, r.1@ as int),
        crate::readle::le_meas(y, scan(false, Sc::Tag, o@.subrange(x.start as int, x.end as int)).1, r.1@),
{
    let ghost kn = nl.v@.len() as nat;
    let (ov, Ghost(c0)) = def_value(o, x);
    let vs = match ov {
        Some(vs) => vs,
        None => {
            proof {
                assert forall|vs2: int| #[trigger] val_at(o@, x, vs2) implies false by {}
                assert(crate::anorm::an_cost(kn, x.end - x.start, 0) >= 0) by {
                    assert((crate::anorm::nrate(kn) + 4) * (x.end - x.start + 0) >= 0) by (nonlinear_arith)
                        requires
                            x.end >= x.start,
                    ;
                }
                reveal(def_ok);
            }
            return (None, Ghost(0), Ghost(c0 + 1));
        },
    };
    let (cd, Ghost(c1)) = crate::ttab::def_cdata(o, x);
    let ghost (k1, k2, k3) = crate::attdefs::lemma_def_type(o@, x);
    let ghost ty0 = o@.subrange(k1, k2);
    proof {
        crate::ttab::lemma_cdef_is(o@, x, ty0);
        reveal(def_ok);
        crate::dvmeas::lemma_value_trace(o@, x, vs as int);
    }
    let val = slice_subrange(o, vs, x.end);
    let ghost vv = o@.subrange(vs as int, x.end as int);
    proof {
        assert(val@ == vv);
    }
    let (w, Ghost(sz), Ghost(c2)) = if plain {
        let (w, Ghost(c)) = att_norm_plain(cd, val, nl, ids, g, rts, Ghost(ty0), Ghost(xc), Ghost(bs), Ghost(y));
        (w, Ghost(0nat), Ghost(c))
    } else {
        let (w, Ghost(sz), Ghost(c), Ghost(_nm)) = att_norm_x(cd, val, nl, ids, g, rts, Ghost(ty0), Ghost(xc), Ghost(bs));
        proof {
            crate::readle::lemma_value_arefs(val@);
            crate::dvrefs::lemma_def_value_scan(o@, x, vs as int);
        }
        (w, Ghost(sz), Ghost(c))
    };
    proof {
        // Every type the definition gives normalizes as its first does: by whether it is `CDATA`.
        assert forall|ty: Seq<u32>| #[trigger] typed(o@, x, ty) implies forall|w2: Seq<u32>|
            att_norm(y, ty, vv, w2) == att_norm(y, ty0, vv, w2) by {
            crate::ttab::lemma_cdef_is(o@, x, ty);
        }
        assert forall|vs2: int, ty: Seq<u32>, w2: Seq<u32>|
            val_at(o@, x, vs2) && typed(o@, x, ty) && #[trigger] att_norm(y, ty, o@.subrange(vs2, x.end as int), w2) implies (w matches Some(wv) && w2 == wv@) by {
            crate::attdefs::lemma_val_unique(o@, x, vs as int, vs2);
            assert(att_norm(y, ty0, vv, w2));
        }
        if w is Some {
            assert(val_at(o@, x, vs as int));
        }
        let l = x.end - x.start;
        let lv = vv.len() as int;
        assert(lv <= l);
        assert((crate::anorm::nrate(kn) + 4) * (lv + sz) <= (crate::anorm::nrate(kn) + 4) * (l + sz)) by (nonlinear_arith)
            requires
                lv <= l,
        ;
        assert(c1 <= l + 2);
    }
    (w, Ghost(sz), Ghost(c0 + c1 + c2 + (x.end - vs) as nat + 1))
}


/// What normalizing an `AttlistDecl`'s default values may cost: its scan, each definition's value
/// (`def_cost`, `l` the length of the names its tables can hold, `d` its length, `nv` its
/// definitions, `ssz` the replacement texts read), and, when its values reference entities, its
/// tables (`dfltmeas::dmeas_bound`, with `n` names in Bind's table, `t` texts and `r` the length of
/// their replacement texts).
pub open spec fn dn_cost(n: nat, l: nat, t: nat, r: int, d: int, nv: int, ssz: int, has: bool) -> int {
    3 * d + 4 + (crate::anorm::nrate(l) + 7) * d + (crate::anorm::nrate(l) + 4) * ssz + 12 * nv + if has {
        crate::dfltmeas::dmeas_bound(n, l, t, r, d)
    } else {
        0
    }
}

/// One more definition's cost fits the loop's bound.
proof fn lemma_dn_step(kn: nat, l: nat, lq: int, sz: int, acc: int, ssz: int, sl: int, nq: int, c: int)
    requires
        kn <= l,
        0 <= lq,
        0 <= sz,
        0 <= ssz,
        0 <= sl,
        0 <= acc <= (crate::anorm::nrate(l) + 7) * sl + (crate::anorm::nrate(l) + 4) * ssz + 12 * nq,
        c <= def_cost(kn, lq, sz),
    ensures
        acc + c + 2 <= (crate::anorm::nrate(l) + 7) * (sl + lq) + (crate::anorm::nrate(l) + 4) * (ssz + sz) + 12 * (nq + 1),
{
    crate::sortnames::lemma_clog_mono(kn, l);
    let a = crate::anorm::nrate(kn) as int;
    let b = crate::anorm::nrate(l) as int;
    assert(a <= b);
    assert(def_cost(kn, lq, sz) == 3 * lq + 6 + (a + 4) * (lq + sz) + 4);
    assert((a + 4) * (lq + sz) <= (b + 4) * (lq + sz)) by (nonlinear_arith)
        requires
            a <= b,
            lq + sz >= 0,
    ;
    assert((b + 7) * (sl + lq) == (b + 7) * sl + (b + 7) * lq) by (nonlinear_arith);
    assert((b + 4) * (ssz + sz) == (b + 4) * ssz + (b + 4) * sz) by (nonlinear_arith);
    assert((b + 4) * (lq + sz) == (b + 4) * lq + (b + 4) * sz) by (nonlinear_arith);
    assert((b + 7) * lq == (b + 4) * lq + 3 * lq) by (nonlinear_arith);
}

/// **The default values of the `AttlistDecl` `o[s..e]` with the definitions `v`, normalized**
/// (`dn_ok`) over the DTD as read before it, `r.0`. A declaration whose values reference no entity is
/// read over the whole DTD's tables (`nl`, `ids`, `gb`, `rts`); one that does, over its own
/// (`dfltchecks::root_graph`). `r.1` holds the length of the replacement texts each value reads.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
#[allow(clippy::too_many_arguments)]
pub fn dn_root(
    o: &[u32],
    s: usize,
    e: usize,
    v: &[ADef],
    tr: &Tree,
    gb: &GeTab,
    g2: &[Vec<Option<usize>>],
    gend: &[usize],
    nl: &Names,
    ids: &[usize],
    rts: &[Option<Vec<u32>>],
    Ghost(r): Ghost<DefaultRoot>,
    Ghost(en0): Ghost<int>,
    Ghost(en1): Ghost<int>,
    Ghost(cc): Ghost<int>,
    Ghost(bs0): Ghost<Seq<int>>,
    Ghost(gk2): Ghost<Seq<usize>>,
    Ghost(gq2): Ghost<Seq<usize>>,
    Ghost(gnm2): Ghost<Seq<Seq<u32>>>,
    Ghost(gs): Ghost<Seq<int>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (Vals, Ghost<Seq<nat>>, Ghost<nat>))
    requires
        s <= e <= o@.len(),
        decl_ok(o@, s as int, e as int, en0, en1, cc, v@),
        r.0 == o@.subrange(0, s as int),
        r.3 == o@.subrange(s as int, e as int),
        pruvo_xml_spec::attlist::p_attlist_decl()(r.3),
        crate::atroots::att_at(o@, s as int, e as int),
        decls(o@),
        tree_at(tr, tv),
        crate::getab::ge_ok(tr, gb, o@, tv),
        ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
        gpos_ok(gk2, gnm2, gs, gend@, o@),
        gb.gnm@.len() < usize::MAX / 2,
        crate::anorm::nctx(nl, ids@, gb, rts@, o@, bs0),
        nl.v@.len() <= lens(tv),
    ensures
        res.0@.len() == v@.len(),
        res.1@.len() == v@.len(),
        forall|q: int| 0 <= q < v@.len() ==> dn_ok(o@, #[trigger] v@[q], r.0, res.0@[q]),
        res.2@ <= dn_cost(
            gb.gnm@.len() as nat,
            lens(tv),
            tv.len(),
            rw(rts@, rts@.len() as int),
            e - s,
            v@.len() as int,
            crate::firstdef::frange(res.1@, v@.len() as int) as int,
            root_has_refs(r),
        ),
        crate::readle::le_meas(r.0, scan(false, Sc::Tag, r.3).1, crate::firstdef::frange(res.1@, v@.len() as int)),
{
    hide(decl_ok);
    hide(def_ok);
    hide(crate::dfltmeas::dmeas_bound);
    hide(attlist_default_refs);
    hide(ge_ok_s);
    hide(gpos_ok);
    hide(tree_at);
    hide(decls);
    hide(crate::getab::ge_ok);
    hide(crate::atroots::att_at);
    hide(dn_ok);
    hide(scan);
    hide(crate::anorm::nctx);
    let d = slice_subrange(o, s, e);
    let (sp, Ghost(c0)) = scan_p(d, ScX::Tag, false);
    let ghost ns = crate::rtrefs::spans_view(d@, sp@);
    proof {
        assert(sc_view(ScX::Tag, d@, 0) == Sc::Tag);
        assert(d@ =~= r.3);
        lemma_attlist_default_refs_scan();
        assert(attlist_default_refs()(r.3, ns)) by {
            reveal(attlist_default_refs);
        }
        crate::dvrefs::lemma_decl_facts_pub(o@, s as int, e as int, en0, en1, cc, v@);
        assert(crate::attdefs::defs_ok(o@, en1, cc, v@) && s <= en1 && cc <= e) by {
            reveal(decl_ok);
        }
        assert(en1 <= cc) by {
            reveal(crate::attdefs::defs_ok);
        }
    }
    let plain = sp.is_empty();
    let ghost y = o@.subrange(0, s as int);
    // The tables the values are read over: the whole DTD's, or the declaration's own.
    let mut rgo: Option<crate::dfltchecks::RootGraph> = None;
    let ghost mut bs: Seq<int> = bs0;
    let ghost mut cg: int = 0;
    if !plain {
        let (rg, Ghost(bs1), Ghost(c1)) = root_graph(
            tr,
            gb,
            g2,
            gend,
            s,
            Ghost(o@),
            Ghost(e as int),
            Ghost(gk2),
            Ghost(gq2),
            Ghost(gnm2),
            Ghost(gs),
            Ghost(tv),
        );
        proof {
            bs = bs1;
            cg = c1 as int;
            reveal(root_graph_ok);
            reveal(path_ctx);
            reveal(crate::anorm::nctx);
            assert(crate::anorm::nctx(&rg.gn.names, rg.gn.ids@, &rg.g, rg.rts@, y, bs1));
        }
        rgo = Some(rg);
    }
    let mut out: Vec<Option<Vec<u32>>> = Vec::new();
    let ghost mut szs: Seq<nat> = Seq::empty();
    let ghost mut sl: int = 0;
    let ghost mut acc: int = 0;
    let mut q: usize = 0;
    proof {
        crate::dvrefs::lemma_defs_tag(o@, s as int, e as int, en0, en1, cc, v@, 0);
        crate::readle::lemma_le_meas_zero(y, scan(false, Sc::Tag, o@.subrange(s as int, en1)).1);
    }
    while q < v.len()
        invariant
            decl_ok(o@, s as int, e as int, en0, en1, cc, v@),
            crate::attdefs::defs_ok(o@, en1, cc, v@),
            s <= en1 <= cc <= e,
            y == o@.subrange(0, s as int),
            y == r.0,
            d@ == o@.subrange(s as int, e as int),
            ns == scan(false, Sc::Tag, d@).1,
            plain == (ns.len() == 0),
            plain ==> rgo is None && cg == 0,
            !plain ==> rgo is Some && crate::anorm::nctx(
                &rgo->Some_0.gn.names,
                rgo->Some_0.gn.ids@,
                &rgo->Some_0.g,
                rgo->Some_0.rts@,
                y,
                bs,
            ) && rgo->Some_0.gn.names.v@.len() <= lens(tv) && rgo->Some_0.g.gnm@ == gb.gnm@ && rgo->Some_0.rts@.len() == gb.gnm@.len()
                && 0 <= cg <= root_graph_cost(gb.gnm@.len() as nat, tv, &rgo->Some_0),
            crate::anorm::nctx(nl, ids@, gb, rts@, o@, bs0),
            nl.v@.len() <= lens(tv),
            q <= v@.len(),
            out@.len() == q,
            szs.len() == q,
            forall|q2: int| 0 <= q2 < q ==> dn_ok(o@, #[trigger] v@[q2], r.0, out@[q2]),
            sl == if q > 0 { v@[q - 1].end - en1 } else { 0 },
            0 <= acc <= (crate::anorm::nrate(lens(tv)) + 7) * sl + (crate::anorm::nrate(lens(tv)) + 4) * crate::firstdef::frange(szs, q as int) + 12
                * q,
            scan(false, Sc::Tag, o@.subrange(s as int, if q == 0 { en1 } else { v@[q - 1].end as int })).0 == Sc::Tag,
            crate::readle::le_meas(
                y,
                scan(false, Sc::Tag, o@.subrange(s as int, if q == 0 { en1 } else { v@[q - 1].end as int })).1,
                crate::firstdef::frange(szs, q as int),
            ),
        decreases v@.len() - q,
    {
        let x = v[q];
        proof {
            reveal(crate::attdefs::defs_ok);
            assert(def_ok(o@, x));
            if q > 0 {
                assert(v@[q - 1].end == v@[q as int].start);
            } else {
                assert(v@[0].start == en1);
            }
            assert(x.start <= x.end) by {
                reveal(def_ok);
            }
            if plain {
                assert forall|vs: int| #[trigger] val_at(o@, x, vs) implies att_value_t(nothing(), nothing(), name_leaf(true))(
                    o@.subrange(vs, x.end as int),
                    Seq::<RefT>::empty(),
                ) by {
                    crate::dvmeas::lemma_value_trace(o@, x, vs);
                    crate::dvrefs::lemma_value_refs_in(o@, s as int, e as int, en0, en1, cc, v@, q as int, vs);
                    let (a, b) = choose|a: Seq<RefT>, b: Seq<RefT>|
                        scan(false, Sc::Tag, o@.subrange(s as int, e as int)).1 == a + scan(false, Sc::Tag, o@.subrange(vs, x.end as int)).1 + b;
                    assert(scan(false, Sc::Tag, o@.subrange(vs, x.end as int)).1 =~= Seq::<RefT>::empty());
                }
            }
        }
        let (w, Ghost(sz), Ghost(c)) = match &rgo {
            None => norm_def(o, x, nl, ids, gb, rts, true, Ghost(o@), Ghost(bs0), Ghost(y)),
            Some(rg) => norm_def(o, x, &rg.gn.names, rg.gn.ids.as_slice(), &rg.g, rg.rts.as_slice(), false, Ghost(y), Ghost(bs), Ghost(y)),
        };
        out.push(w);
        proof {
            let kn: nat = match &rgo {
                None => nl.v@.len() as nat,
                Some(rg) => rg.gn.names.v@.len() as nat,
            };
            assert(c <= def_cost(kn, x.end - x.start, sz as int));
            lemma_dn_step(kn, lens(tv), x.end - x.start, sz as int, acc, crate::firstdef::frange(szs, q as int) as int, sl, q as int, c as int);
            let szs1 = szs.push(sz);
            crate::oosbtab::lemma_frange_same(szs, szs1, q as int);
            assert(crate::firstdef::frange(szs1, q + 1) == crate::firstdef::frange(szs, q as int) + sz);
            let pq = if q == 0 { en1 } else { v@[q - 1].end as int };
            assert(x.start == pq);
            assert(pruvo_xml_spec::attlist::p_att_def()(o@.subrange(x.start as int, x.end as int)) && s <= pq <= x.end <= o@.len()) by {
                reveal(def_ok);
                reveal(crate::attdefs::defs_ok);
            }
            crate::dvrefs::lemma_def_tag(o@.subrange(x.start as int, x.end as int));
            crate::readle::lemma_def_step(y, o@, s as int, pq, x.end as int, crate::firstdef::frange(szs, q as int), sz);
            szs = szs1;
            acc = acc + c + 2;
            sl = x.end - en1;
        }
        q += 1;
    }
    proof {
        let pn = if q == 0 { en1 } else { v@[q - 1].end as int };
        assert(s <= pn <= e) by {
            reveal(crate::attdefs::defs_ok);
            if q > 0 {
                assert(v@[q - 1].end <= cc);
            }
        }
        crate::readle::lemma_decl_rest(y, o@, s as int, pn, e as int, crate::firstdef::frange(szs, q as int));
        let dd = e - s;
        let nv = v@.len() as int;
        let l = lens(tv);
        let b = crate::anorm::nrate(l) as int;
        if nv > 0 {
            reveal(crate::attdefs::defs_ok);
            assert(v@[nv - 1].end <= cc);
        }
        assert(0 <= sl <= dd);
        assert((b + 7) * sl <= (b + 7) * dd) by (nonlinear_arith)
            requires
                sl <= dd,
                b >= 0,
        ;
        if !plain {
            let rg = rgo->Some_0;
            assert(root_has_refs(r)) by {
                assert(attlist_default_refs()(r.3, ns) && ns.len() > 0);
            }
            // The declaration's tables are within Bind's.
            assert(forall|i: int| 0 <= i < rg.rts@.len() ==> #[trigger] rt_ok(rg.rts@, &rg.g, y, i)) by {
                reveal(crate::anorm::nctx);
            }
            assert(rts@.len() == gb.gnm@.len() && forall|i: int| 0 <= i < rts@.len() ==> #[trigger] rt_ok(rts@, gb, o@, i)) by {
                reveal(crate::anorm::nctx);
            }
            crate::dfltall::lemma_rts_mask(rg.rts@, rts@, &rg.g, gb, o@, s as int, e as int);
            crate::dfltall::lemma_rw_nonneg(rg.rts@, rg.rts@.len() as int);
            let n = gb.gnm@.len() as int;
            let w = rw(rg.rts@, rg.rts@.len() as int);
            let lg = clog(rg.gn.names.v@.len() as nat) as int;
            assert(0 <= crate::measures::mr_cost(n, w, dd, lg)) by (nonlinear_arith)
                requires
                    n >= 0,
                    w >= 0,
                    dd >= 0,
                    lg >= 0,
            ;
            crate::dfltmeas::lemma_dmeas_cost(&rg, n as nat, tv, rw(rts@, rts@.len() as int), dd, cg, 0);
        }
    }
    (out, Ghost(szs), Ghost((c0 + 1 + cg + acc) as nat))
}

} // verus!
