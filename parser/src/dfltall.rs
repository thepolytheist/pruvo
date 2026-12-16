//! The constraints on the references of every attribute-list declaration's default values
//! (decision 0020, step 3): for each root of the DTD as read (`params::dtd_roots`), the checks of
//! `dfltchecks` over the DTD as read before it. A root whose declaration holds no reference is
//! skipped: it reaches nothing. So the work is a scan of each declaration, and for the `D` roots
//! with a reference (`theorems::roots_with_refs`) a graph and a search each.

#[cfg(verus_only)]
use crate::atroots::lemma_dtd_roots_list;
use crate::bind::Tree;
use crate::dfltchecks::{root_checks, root_graph};
#[cfg(verus_only)]
use crate::dfltchecks::{root_checks_cost, root_graph_cost, tree_at};
#[cfg(verus_only)]
use crate::dtree::lens;
#[cfg(verus_only)]
use crate::gebinds::{ge_bound, ge_declares, lemma_ge_cat};
#[cfg(verus_only)]
use crate::gepos::gpos_ok;
#[cfg(verus_only)]
use crate::gerts::{rt_def, rt_ok};
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::getab::ge_ok_s;
#[cfg(verus_only)]
use crate::namechecks::none_bound;
#[cfg(verus_only)]
use crate::norec::norec_all;
#[cfg(verus_only)]
use crate::rgraph::rw;
#[cfg(verus_only)]
use crate::rtchecks::all_ok;
use crate::rtrefs::scan_p;
#[cfg(verus_only)]
use crate::rtrefs::spans_view;
#[cfg(verus_only)]
use crate::sortnames::{clog, sort_bound};
#[cfg(verus_only)]
use crate::theorems::{root_has_refs, roots_with_refs};
#[cfg(verus_only)]
use pruvo_spec::entities::{external_def, unparsed_def};
#[cfg(verus_only)]
use pruvo_spec::expansion::attlist_default_refs;
#[cfg(verus_only)]
use pruvo_spec::grammar::Lang;
#[cfg(verus_only)]
use pruvo_spec::interp::dfltlegal::{decls, lemma_decls_atoms};
use pruvo_spec::interp::refscan::ScX;
#[cfg(verus_only)]
use pruvo_spec::interp::refscan::{RefT, Sc, lemma_attlist_default_refs_scan, sc_view, scan};
use pruvo_spec::params::DefaultRoot;
#[cfg(verus_only)]
use pruvo_spec::params::{ReadB, dtd_read, dtd_read_b, dtd_roots};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Constraint `c` holds of the references `ns` read against the DTD as read `y`: the four text
/// checks (`all_ok`), Parsed Entity, No External Entity References (`none_bound`), No Recursion
/// (`norec_all`).
pub open spec fn root_ok(c: int, y: Seq<u32>, ns: Seq<RefT>) -> bool {
    if c < 4 {
        all_ok(c, y, ns)
    } else if c == 4 {
        none_bound(y, ns, unparsed_def(), false)
    } else if c == 5 {
        none_bound(y, ns, external_def(), true)
    } else {
        norec_all(y, ns)
    }
}

/// Constraint `c` holds of the references of the first `m` roots.
pub open spec fn roots_ok(c: int, rs: Seq<DefaultRoot>, m: int) -> bool
    decreases m,
{
    if m <= 0 {
        true
    } else {
        roots_ok(c, rs, m - 1) && forall|ns: Seq<RefT>| #[trigger] attlist_default_refs()(rs[m - 1].3, ns) ==> root_ok(c, rs[m - 1].0, ns)
    }
}

/// A uniform bound on one root's graph and checks, with `n` names, a tree of `l` characters in `t`
/// texts, replacement texts of `r` characters in all, and a declaration of `d` characters.
pub open spec fn root_bound(n: nat, l: nat, t: nat, r: int, d: int) -> int {
    41 * n + 213 * l + 3 * t + 4 * sort_bound(3 * l, l) + (10 * clog(l) + 2004) * r + (clog(l) + 1) * (5 * d + 12 * l) + 7 * d + 32
}

/// No reference reaches anything from no reference.
pub proof fn lemma_empty_ok(c: int, y: Seq<u32>, ns: Seq<RefT>)
    requires
        ns.len() == 0,
    ensures
        root_ok(c, y, ns),
{
    assert forall|a: bool, n: Seq<u32>| !#[trigger] crate::docroots::root_reach(y, ns, a, n) by {}
}

/// The replacement texts' total is not negative.
pub proof fn lemma_rw_nonneg(a: Seq<Option<Vec<u32>>>, n: int)
    ensures
        rw(a, n) >= 0,
    decreases n,
{
    if n > 0 {
        lemma_rw_nonneg(a, n - 1);
    }
}

/// Replacement texts entry by entry no longer than another table's add up to no more.
pub proof fn lemma_rw_le(a: Seq<Option<Vec<u32>>>, b: Seq<Option<Vec<u32>>>, n: int)
    requires
        0 <= n <= a.len(),
        n <= b.len(),
        forall|i: int| 0 <= i < n ==> (#[trigger] a[i] is None) || (b[i] is Some && a[i]->Some_0@.len() == b[i]->Some_0@.len()),
    ensures
        rw(a, n) <= rw(b, n),
    decreases n,
{
    if n > 0 {
        lemma_rw_le(a, b, n - 1);
    }
}

/// A root's replacement texts are the document's, for the entities declared before it.
#[verifier::spinoff_prover]
pub proof fn lemma_rts_mask(
    rj: Seq<Option<Vec<u32>>>,
    ro: Seq<Option<Vec<u32>>>,
    gj: &GeTab,
    gb: &GeTab,
    o: Seq<u32>,
    s: int,
    e: int,
)
    requires
        rj.len() == ro.len(),
        gj.gnm@ == gb.gnm@,
        rj.len() == gb.gnm@.len(),
        forall|i: int| 0 <= i < rj.len() ==> #[trigger] rt_ok(rj, gj, o.subrange(0, s), i),
        forall|i: int| 0 <= i < ro.len() ==> #[trigger] rt_ok(ro, gb, o, i),
        decls(o),
        crate::atroots::att_at(o, s, e),
    ensures
        rw(rj, rj.len() as int) <= rw(ro, ro.len() as int),
{
    hide(ge_bound);
    hide(ge_declares);
    let y = o.subrange(0, s);
    let z = o.subrange(s, o.len() as int);
    crate::rootmask::lemma_split_at_root(o, s, e);
    let b1 = lemma_decls_atoms(y);
    let b2 = lemma_decls_atoms(z);
    assert forall|i: int| 0 <= i < rj.len() implies (#[trigger] rj[i] is None) || (ro[i] is Some && rj[i]->Some_0@.len()
        == ro[i]->Some_0@.len()) by {
        if rj[i] is Some {
            let v = rj[i]->Some_0@;
            let n = gb.gnm@[i];
            assert(rt_ok(rj, gj, y, i));
            assert(ge_bound(y, n, rt_def(v)));
            assert(ge_declares(y, n)) by {
                reveal(ge_bound);
            }
            lemma_ge_cat(y, b1, z, b2, n, rt_def(v));
            assert(ge_bound(o, n, rt_def(v)));
            assert(rt_ok(ro, gb, o, i));
        }
    }
    lemma_rw_le(rj, ro, rj.len() as int);
}

/// One root's graph and checks are within `root_bound`.
pub proof fn lemma_root_cost(rg: &crate::dfltchecks::RootGraph, n: nat, tv: Seq<Seq<u32>>, r: int, d: int)
    requires
        rg.gn.names.v@.len() <= lens(tv),
        rg.unp.v@.len() <= lens(tv) && rg.ext.v@.len() <= lens(tv),
        crate::sortnames::wrange(rg.unp.v@, 0, rg.unp.v@.len() as int) <= 3 * lens(tv),
        crate::sortnames::wrange(rg.ext.v@, 0, rg.ext.v@.len() as int) <= 3 * lens(tv),
        rg.rts@.len() == n,
        0 <= rw(rg.rts@, rg.rts@.len() as int) <= r,
        0 <= d,
    ensures
        root_graph_cost(n, tv, rg) + root_checks_cost(d, rg) <= root_bound(n, lens(tv), tv.len(), r, d),
{
    let l = lens(tv);
    let lg = clog(rg.gn.names.v@.len() as nat);
    let cl = clog(l);
    crate::sortnames::lemma_clog_mono(rg.gn.names.v@.len() as nat, l);
    let w = rw(rg.rts@, rg.rts@.len() as int);
    let wu = crate::sortnames::wrange(rg.unp.v@, 0, rg.unp.v@.len() as int);
    let wx = crate::sortnames::wrange(rg.ext.v@, 0, rg.ext.v@.len() as int);
    assert((10 * lg + 1000) * w <= (10 * cl + 1000) * r) by (nonlinear_arith)
        requires
            0 <= lg <= cl,
            0 <= w <= r,
    ;
    assert((10 * cl + 1000) * r + 1004 * r == (10 * cl + 2004) * r) by (nonlinear_arith);
    assert(1004 * w <= 1004 * r);
    assert((lg + 1) * (5 * d + 2 * wu + 2 * wx) <= (cl + 1) * (5 * d + 12 * l)) by (nonlinear_arith)
        requires
            0 <= lg <= cl,
            0 <= d,
            0 <= wu <= 3 * l,
            0 <= wx <= 3 * l,
    ;
}

/// Uniqueness: an `AttlistDecl` has one trace of references, the scan's.
pub proof fn lemma_one_trace(d: Seq<u32>, ns: Seq<RefT>, ns2: Seq<RefT>)
    requires
        attlist_default_refs()(d, ns),
        attlist_default_refs()(d, ns2),
    ensures
        ns == ns2,
{
    lemma_attlist_default_refs_scan();
}

/// What one root's checks say: for constraint `c`, whether it holds of every trace of its
/// declaration's references.
pub open spec fn root_says(c: int, r: DefaultRoot) -> bool {
    forall|ns: Seq<RefT>| #[trigger] attlist_default_refs()(r.3, ns) ==> root_ok(c, r.0, ns)
}

/// **The constraints on the references of the root `r`, the `AttlistDecl` `o[s..e]`**, over the
/// DTD as read before it. A scan of the declaration; when it holds a reference, its graph and
/// checks too (`root_bound`).
#[verifier::spinoff_prover]
#[verifier::rlimit(600)]
#[allow(clippy::too_many_arguments, clippy::len_zero, clippy::vec_init_then_push)]
pub fn dflt_one(
    o: &[u32],
    s: usize,
    e: usize,
    tr: &Tree,
    gb: &GeTab,
    g2: &[Vec<Option<usize>>],
    gend: &[usize],
    Ghost(r): Ghost<DefaultRoot>,
    Ghost(gk2): Ghost<Seq<usize>>,
    Ghost(gq2): Ghost<Seq<usize>>,
    Ghost(gnm2): Ghost<Seq<Seq<u32>>>,
    Ghost(gs): Ghost<Seq<int>>,
    Ghost(ro): Ghost<Seq<Option<Vec<u32>>>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (Vec<bool>, bool, Ghost<nat>))
    requires
        s <= e <= o@.len(),
        r.0 == o@.subrange(0, s as int),
        r.3 == o@.subrange(s as int, e as int),
        pruvo_spec::attlist::p_attlist_decl()(r.3),
        crate::atroots::att_at(o@, s as int, e as int),
        decls(o@),
        tree_at(tr, tv),
        crate::getab::ge_ok(tr, gb, o@, tv),
        ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
        gpos_ok(gk2, gnm2, gs, gend@, o@),
        gb.gnm@.len() < usize::MAX / 2,
        ro.len() == gb.gnm@.len(),
        forall|i: int| 0 <= i < ro.len() ==> #[trigger] rt_ok(ro, gb, o@, i),
    ensures
        res.0@.len() == 7,
        forall|c: int| 0 <= c < 7 ==> #[trigger] res.0@[c] == root_says(c, r),
        res.1 == root_has_refs(r),
        res.2@ <= 3 * (e - s) + 9 + if res.1 {
            root_bound(gb.gnm@.len() as nat, lens(tv), tv.len(), rw(ro, ro.len() as int), e - s)
        } else {
            0
        },
{
    hide(root_ok);
    hide(root_graph_cost);
    hide(root_checks_cost);
    hide(root_bound);
    hide(attlist_default_refs);
    hide(ge_ok_s);
    hide(gpos_ok);
    hide(tree_at);
    hide(decls);
    hide(crate::getab::ge_ok);
    hide(crate::atroots::att_at);
    hide(crate::dfltchecks::root_graph_ok);
    let d = slice_subrange(o, s, e);
    let (sp, Ghost(c0)) = scan_p(d, ScX::Tag, false);
    let ghost ns = spans_view(d@, sp@);
    proof {
        lemma_attlist_default_refs_scan();
        assert(sc_view(ScX::Tag, d@, 0) == Sc::Tag);
        assert(d@ =~= r.3);
        assert(attlist_default_refs()(r.3, ns)) by {
            reveal(attlist_default_refs);
        }
        assert(root_has_refs(r) == (ns.len() > 0)) by {
            if root_has_refs(r) {
                let ns2 = choose|ns2: Seq<(bool, Seq<u32>)>| #[trigger] attlist_default_refs()(r.3, ns2) && ns2.len() > 0;
                lemma_one_trace(r.3, ns, ns2);
            }
        }
    }
    if sp.len() == 0 {
        let mut f: Vec<bool> = Vec::new();
        f.push(true);
        f.push(true);
        f.push(true);
        f.push(true);
        f.push(true);
        f.push(true);
        f.push(true);
        proof {
            assert forall|c: int| 0 <= c < 7 implies #[trigger] f@[c] == root_says(c, r) by {
                assert forall|ns2: Seq<RefT>| #[trigger] attlist_default_refs()(r.3, ns2) implies root_ok(c, r.0, ns2) by {
                    lemma_one_trace(r.3, ns, ns2);
                    reveal(root_ok);
                    lemma_empty_ok(c, r.0, ns2);
                }
            }
        }
        // The seven pushes, and this call's scan.
        return (f, false, Ghost(c0 + 8));
    }
    let ghost y = o@.subrange(0, s as int);
    let (rg, Ghost(bs), Ghost(c1)) = root_graph(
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
    let (ok, pe, ne, nr, Ghost(ns2), Ghost(c2)) = root_checks(o, s, e, tr, &rg, Ghost(y), Ghost(bs), Ghost(tv));
    let mut f: Vec<bool> = Vec::new();
    f.push(ok[0]);
    f.push(ok[1]);
    f.push(ok[2]);
    f.push(ok[3]);
    f.push(pe);
    f.push(ne);
    f.push(nr);
    proof {
        lemma_one_trace(r.3, ns, ns2);
        assert forall|c: int| 0 <= c < 7 implies #[trigger] f@[c] == root_says(c, r) by {
            assert(f@[c] == root_ok(c, y, ns2)) by {
                reveal(root_ok);
            }
            assert forall|ns3: Seq<RefT>| #[trigger] attlist_default_refs()(r.3, ns3) implies ns3 == ns2 by {
                lemma_one_trace(r.3, ns3, ns2);
            }
        }
        assert forall|i: int| 0 <= i < rg.rts@.len() implies #[trigger] rt_ok(rg.rts@, &rg.g, y, i) by {
            reveal(crate::dfltchecks::root_graph_ok);
            reveal(crate::rgraph::path_ctx);
        }
        lemma_rts_mask(rg.rts@, ro, &rg.g, gb, o@, s as int, e as int);
        lemma_rw_nonneg(rg.rts@, rg.rts@.len() as int);
        lemma_root_cost(&rg, gb.gnm@.len() as nat, tv, rw(ro, ro.len() as int), e - s);
    }
    (f, true, Ghost(c0 + c1 + c2 + 8))
}

/// **The constraints on the references of every root's default values**, each over the DTD as
/// read before it: `res.0[c]` is `roots_ok(c, ...)` for the seven constraints. A scan of each
/// declaration, and for each root with a reference its graph and checks (`root_bound`).
#[verifier::spinoff_prover]
#[verifier::rlimit(600)]
// `has` is read only by the proof, which normal builds erase.
#[allow(clippy::too_many_arguments, unused_variables)]
pub fn dflt_all(
    o: &[u32],
    ss: &[usize],
    es: &[usize],
    tr: &Tree,
    gb: &GeTab,
    g2: &[Vec<Option<usize>>],
    gend: &[usize],
    Ghost(sa): Ghost<bool>,
    Ghost(lim): Ghost<(nat, nat, nat)>,
    Ghost(x0): Ghost<Seq<u32>>,
    Ghost(gk2): Ghost<Seq<usize>>,
    Ghost(gq2): Ghost<Seq<usize>>,
    Ghost(gnm2): Ghost<Seq<Seq<u32>>>,
    Ghost(gs): Ghost<Seq<int>>,
    Ghost(ro): Ghost<Seq<Option<Vec<u32>>>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (Vec<bool>, Ghost<nat>))
    requires
        dtd_read_b(sa, lim, x0) matches ReadB::Ok(o2, _, _) && o2 == o@,
        ss@.len() == es@.len(),
        ss@.len() == dtd_roots(sa, x0).len(),
        forall|j: int|
            0 <= j < ss@.len() ==> (#[trigger] ss@[j]) <= es@[j] <= o@.len() && dtd_roots(sa, x0)[j].0 == o@.subrange(0, ss@[j] as int)
                && dtd_roots(sa, x0)[j].3 == o@.subrange(ss@[j] as int, es@[j] as int),
        forall|j: int, k: int| 0 <= j < k < ss@.len() ==> #[trigger] es@[j] <= #[trigger] ss@[k],
        tree_at(tr, tv),
        crate::getab::ge_ok(tr, gb, o@, tv),
        ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
        gpos_ok(gk2, gnm2, gs, gend@, o@),
        gb.gnm@.len() < usize::MAX / 2,
        ro.len() == gb.gnm@.len(),
        forall|i: int| 0 <= i < ro.len() ==> #[trigger] rt_ok(ro, gb, o@, i),
    ensures
        res.0@.len() == 7,
        forall|c: int| 0 <= c < 7 ==> #[trigger] res.0@[c] == roots_ok(c, dtd_roots(sa, x0), ss@.len() as int),
        res.1@ <= 5 * o@.len() + 20 * ss@.len() + 16 + roots_with_refs(dtd_roots(sa, x0), ss@.len() as int) * root_bound(
            gb.gnm@.len() as nat,
            lens(tv),
            tv.len(),
            rw(ro, ro.len() as int),
            o@.len() as int,
        ),
{
    hide(root_bound);
    hide(roots_ok);
    hide(root_says);
    hide(ge_ok_s);
    hide(gpos_ok);
    hide(tree_at);
    hide(rt_ok);
    hide(decls);
    hide(crate::atroots::roots_list);
    hide(crate::getab::ge_ok);
    let ghost rs = dtd_roots(sa, x0);
    let ghost ub = root_bound(gb.gnm@.len() as nat, lens(tv), tv.len(), rw(ro, ro.len() as int), o@.len() as int);
    proof {
        pruvo_spec::interp::params::lemma_dtd_read_b(sa, lim, x0);
        assert(dtd_read(sa, x0) is Ok && dtd_read(sa, x0)->Ok_0 == o@);
        lemma_dtd_roots_list(sa, x0);
        pruvo_spec::interp::params::lemma_dtd_roots_attlist(sa, x0);
        lemma_rw_nonneg(ro, ro.len() as int);
    }
    let mut flags: Vec<bool> = Vec::new();
    let mut z: usize = 0;
    while z < 7
        invariant
            z <= 7,
            flags@.len() == z,
            forall|c: int| 0 <= c < z ==> #[trigger] flags@[c],
        decreases 7 - z,
    {
        flags.push(true);
        z += 1;
    }
    proof {
        assert forall|c: int| 0 <= c < 7 implies #[trigger] flags@[c] == roots_ok(c, rs, 0) by {
            reveal(roots_ok);
        }
        // Stated over `rs` before the loop, so the solver need not rewrite `dtd_roots` there.
        assert forall|j2: int| 0 <= j2 < ss@.len() implies (#[trigger] ss@[j2]) <= es@[j2] <= o@.len() && rs[j2].0 == o@.subrange(
            0,
            ss@[j2] as int,
        ) && rs[j2].3 == o@.subrange(ss@[j2] as int, es@[j2] as int) by {
            assert(ss@[j2] <= es@[j2] <= o@.len() && dtd_roots(sa, x0)[j2].0 == o@.subrange(0, ss@[j2] as int));
        }
    }
    let n = ss.len();
    let mut j: usize = 0;
    let ghost mut cost: int = 15;
    let ghost mut sumd: int = 0;
    let ghost mut dn: nat = 0;
    while j < n
        invariant
            n == ss@.len() == es@.len() == rs.len(),
            j <= n,
            rs == dtd_roots(sa, x0),
            dtd_read(sa, x0) is Ok && dtd_read(sa, x0)->Ok_0 == o@,
            crate::atroots::roots_list(rs, o@, 0),
            decls(o@),
            forall|k: int| 0 <= k < rs.len() ==> pruvo_spec::attlist::p_attlist_decl()(#[trigger] rs[k].3),
            forall|j2: int|
                0 <= j2 < ss@.len() ==> (#[trigger] ss@[j2]) <= es@[j2] <= o@.len() && rs[j2].0 == o@.subrange(0, ss@[j2] as int)
                    && rs[j2].3 == o@.subrange(ss@[j2] as int, es@[j2] as int),
            forall|j2: int, k: int| 0 <= j2 < k < ss@.len() ==> #[trigger] es@[j2] <= #[trigger] ss@[k],
            tree_at(tr, tv),
            crate::getab::ge_ok(tr, gb, o@, tv),
            ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
            gpos_ok(gk2, gnm2, gs, gend@, o@),
            gb.gnm@.len() < usize::MAX / 2,
            ro.len() == gb.gnm@.len(),
            forall|i: int| 0 <= i < ro.len() ==> #[trigger] rt_ok(ro, gb, o@, i),
            ub == root_bound(gb.gnm@.len() as nat, lens(tv), tv.len(), rw(ro, ro.len() as int), o@.len() as int),
            rw(ro, ro.len() as int) >= 0,
            flags@.len() == 7,
            forall|c: int| 0 <= c < 7 ==> #[trigger] flags@[c] == roots_ok(c, rs, j as int),
            dn == roots_with_refs(rs, j as int),
            dn <= j,
            0 <= sumd <= if j > 0 { es@[j - 1] as int } else { 0 },
            0 <= cost <= 15 + 5 * sumd + 20 * j + dn * ub,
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
        let (f, has, Ghost(c)) = dflt_one(
            o,
            s,
            e,
            tr,
            gb,
            g2,
            gend,
            Ghost(rs[j as int]),
            Ghost(gk2),
            Ghost(gq2),
            Ghost(gnm2),
            Ghost(gs),
            Ghost(ro),
            Ghost(tv),
        );
        let ghost f0 = flags@;
        flags.set(0, flags[0] && f[0]);
        flags.set(1, flags[1] && f[1]);
        flags.set(2, flags[2] && f[2]);
        flags.set(3, flags[3] && f[3]);
        flags.set(4, flags[4] && f[4]);
        flags.set(5, flags[5] && f[5]);
        flags.set(6, flags[6] && f[6]);
        proof {
            assert forall|c2: int| 0 <= c2 < 7 implies #[trigger] flags@[c2] == roots_ok(c2, rs, j + 1) by {
                assert(flags@[c2] == (f0[c2] && f@[c2]));
                assert(roots_ok(c2, rs, j + 1) == (roots_ok(c2, rs, j as int) && root_says(c2, rs[j as int]))) by {
                    reveal(roots_ok);
                    reveal(root_says);
                }
            }
            assert(roots_with_refs(rs, j + 1) == roots_with_refs(rs, j as int) + if root_has_refs(rs[j as int]) { 1nat } else { 0nat });
            if has {
                assert(root_bound(gb.gnm@.len() as nat, lens(tv), tv.len(), rw(ro, ro.len() as int), e - s) <= ub) by {
                    reveal(root_bound);
                    assert((crate::sortnames::clog(lens(tv)) + 1) * (5 * (e - s) + 12 * lens(tv)) <= (crate::sortnames::clog(lens(tv)) + 1) * (5
                        * (o@.len() as int) + 12 * lens(tv))) by (nonlinear_arith)
                        requires
                            crate::sortnames::clog(lens(tv)) >= 0,
                            e - s <= o@.len(),
                    ;
                }
                dn = dn + 1;
                assert(dn * ub == (dn - 1) * ub + ub) by (nonlinear_arith);
            }
            cost = cost + c + 9;
            sumd = es@[j as int] as int;
        }
        j += 1;
    }
    proof {
        assert(sumd <= o@.len()) by {
            if n > 0 {
                assert(ss@[n - 1] <= es@[n - 1] <= o@.len());
            }
        }
        assert(dn * ub == roots_with_refs(dtd_roots(sa, x0), n as int) * ub);
    }
    (flags, Ghost((cost + 1) as nat))
}

} // verus!
