//! The table of the general-entity bindings of the internal subset as written (decision 0018, step
//! 5d; decision 0020): Bind's table (`getab::GeTab`) for `x1`, the subset's own declarations and
//! white space without its parameter-entity references, read off the items of the tree's root
//! node, which is the subset. An entry is filled at the first declaration item named after it.
//! With `rawbind::lemma_binds_iff`, the subset binds a general entity as `x1` does, so the graph
//! over this table is the spec's over the subset itself (`expansion::reachable_declaring`).

use crate::bind::NONE;
use crate::bind::Tree;
#[cfg(verus_only)]
use crate::dtree::{info_ok, sub};
#[cfg(verus_only)]
use crate::gebinds::{ge_bound, ge_declares};
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::getab::{
    ge_ok_s, gids_ok, item_text, lemma_ge_known, lemma_ge_known_decl, lemma_ge_new, lemma_spaces,
};
#[cfg(verus_only)]
use crate::peids::ge_name_of;
#[cfg(verus_only)]
use crate::rawbind::{first_named, named_at};
use crate::skeleton::Part;
#[cfg(verus_only)]
use crate::skeleton::{items_tile, subset_kind};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::p_markupdecl;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{ge_binds, ge_decl_def, ge_decl_named, ge_declared_in};
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::p_entity_def;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{ref_edge, ref_path, replacement_text, rt_of, rt_refs};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::Lang;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::bind::{atoms, lemma_atoms_cat, lemma_atoms_empty, lemma_atoms_one};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::atoms_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_grammar;
use vstd::prelude::*;

verus! {

/// What the builder needs of the tree: its general-entity names numbered as `gnm`, and its root
/// node the subset, tiled by its items.
pub open spec fn root_ok(tr: &Tree, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>) -> bool {
    &&& tv.len() > 0
    &&& tr.infos@.len() == tv.len()
    &&& tr.gids@.len() == tv.len()
    &&& gids_ok(tr.gids@, tr.infos@, gnm, tv)
    &&& info_ok(tv[0], tr.infos@[0], tv)
    &&& tr.infos@[0].ok
}

/// Item `r` of the root declares name number `i` exactly when its number is `i`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_named_gid(tr: &Tree, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>, r: int, i: int)
    requires
        root_ok(tr, gnm, tv),
        0 <= r < tr.infos@[0].items@.len(),
        0 <= i < gnm.len(),
        gnm.len() <= usize::MAX,
        p_name_grammar()(gnm[i]),
    ensures
        named_at(tv[0], tr.infos@[0].items@, r, gnm[i]) == (tr.gids@[0]@[r] == Some(i as usize)),
{
    hide(info_ok);
    hide(ge_decl_named);
    hide(p_markupdecl);
    let it = tr.infos@[0].items@[r];
    let d = sub(tv[0], it);
    assert(tr.gids@[0]@.len() == tr.infos@[0].items@.len());
    let gids = tr.gids@;
    let infos = tr.infos@;
    assert(gids_ok(gids, infos, gnm, tv));
    assert(gids[0]@.len() == infos[0].items@.len());
    if gids[0]@[r] == Some(i as usize) {
        assert(gids[0]@[r] is Some);
        assert(gids[0]@[r]->Some_0 < gnm.len() && ge_name_of(tv[0], infos[0].items@[r]) == Some(gnm[gids[0]@[r]->Some_0 as int]));
        assert(ge_name_of(tv[0], it) == Some(gnm[i]));
    }
    if named_at(tv[0], tr.infos@[0].items@, r, gnm[i]) {
        assert(ge_decl_named(gnm[i])(d));
        assert(ge_name_of(tv[0], it) is Some);
        let m = ge_name_of(tv[0], it)->Some_0;
        crate::getab::lemma_name_unique(d, m, gnm[i]);
        let i2 = tr.gids@[0]@[r]->Some_0;
        assert(gnm[i2 as int] == gnm[i]);
    }
}

/// The table for the subset as written: `res.0` is right for `res.1` (`ge_ok_s`), its own
/// declarations and white space, which are whole declarations and white space (`atoms`); an entry is
/// filled exactly when a root item declares its name, at the first one. One iteration and two
/// pushes per name, and one iteration per item.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
#[allow(clippy::single_match, clippy::collapsible_match)]
pub(crate) fn raw_table(tr: &Tree, n: usize, Ghost(gnm): Ghost<Seq<Seq<u32>>>, Ghost(tv): Ghost<Seq<Seq<u32>>>) -> (res: (
    GeTab,
    Ghost<Seq<u32>>,
    Ghost<nat>,
))
    requires
        root_ok(tr, gnm, tv),
        n == gnm.len(),
    ensures
        ge_ok_s(tr.gids@, tr.infos@, res.0.gk@, res.0.gq@, res.0.gnm@, res.1@, tv),
        res.0.gnm@ == gnm,
        atoms(res.1@),
        forall|i: int|
            0 <= i < n && p_name_grammar()(gnm[i]) ==> ((#[trigger] res.0.gk@[i] != NONE) == exists|q: int|
                first_named(tv[0], tr.infos@[0].items@, q, gnm[i])),
        forall|i: int|
            0 <= i < n && #[trigger] res.0.gk@[i] != NONE ==> res.0.gk@[i] == 0 && first_named(
                tv[0],
                tr.infos@[0].items@,
                res.0.gq@[i] as int,
                gnm[i],
            ),
        res.2@ <= 3 * n + tr.infos@[0].items@.len() + 1,
{
    let mut gk: Vec<usize> = Vec::new();
    let mut gq: Vec<usize> = Vec::new();
    let mut z: usize = 0;
    while z < n
        invariant
            z <= n,
            gk@.len() == z,
            gq@.len() == z,
            forall|i: int| 0 <= i < z ==> #[trigger] gk@[i] == NONE,
        decreases n - z,
    {
        gk.push(NONE);
        gq.push(0);
        z += 1;
    }
    let mut g = GeTab { gk, gq, gnm: Ghost(gnm) };
    let ghost t0 = tv[0];
    let ghost v = tr.infos@[0].items@;
    let ghost mut pre: Seq<u32> = Seq::empty();
    proof {
        crate::getab::lemma_empty_declares();
        lemma_atoms_empty();
        assert(items_tile(t0, v, 0, t0.len() as int, subset_kind()));
    }
    let items = &tr.infos[0].items;
    let m = items.len();
    let mut q: usize = 0;
    while q < m
        invariant
            root_ok(tr, gnm, tv),
            n == gnm.len(),
            t0 == tv[0],
            v == tr.infos@[0].items@,
            items@ == v,
            m == v.len(),
            q <= m,
            g.gnm@ == gnm,
            g.gk@.len() == n,
            g.gq@.len() == n,
            ge_ok_s(tr.gids@, tr.infos@, g.gk@, g.gq@, gnm, pre, tv),
            atoms(pre),
            forall|i: int|
                0 <= i < n && #[trigger] g.gk@[i] != NONE ==> g.gk@[i] == 0 && (g.gq@[i] as int) < q && first_named(
                    t0,
                    v,
                    g.gq@[i] as int,
                    gnm[i],
                ),
            forall|i: int, r: int|
                0 <= i < n && 0 <= r < q && p_name_grammar()(gnm[i]) && #[trigger] g.gk@[i] == NONE ==> !#[trigger] named_at(
                    t0,
                    v,
                    r,
                    gnm[i],
                ),
        decreases m - q,
    {
        let it = items[q];
        let ghost w = item_text(tr.infos@, tv, 0, q as int);
        let ghost gk0 = g.gk@;
        let ghost gq0 = g.gq@;
        proof {
            assert(items_tile(t0, v, 0, t0.len() as int, subset_kind()));
            assert(crate::skeleton::item_ok(t0, v[q as int]) && subset_kind()(v[q as int].kind));
            assert(w == t0.subrange(it.start as int, it.end as int));
            assert(tr.gids@[0]@.len() == v.len());
        }
        match it.kind {
            Part::Decl => {
                proof {
                    lemma_atoms_one(w);
                }
                match tr.gids[0][q] {
                    Some(i) => {
                        if g.gk[i] == NONE {
                            proof {
                                assert(tr.gids@[0]@[q as int] is Some);
                                lemma_ge_new(tr.gids@, tr.infos@, g.gk@, g.gq@, gnm, pre, tv, 0, q as int, i);
                            }
                            g.gk.set(i, 0);
                            g.gq.set(i, q);
                            proof {
                                assert(ge_name_of(t0, v[q as int]) == Some(gnm[i as int]));
                                assert(p_name_grammar()(gnm[i as int]));
                                lemma_named_gid(tr, gnm, tv, q as int, i as int);
                                assert forall|r: int| 0 <= r < q implies !#[trigger] named_at(t0, v, r, gnm[i as int]) by {
                                    assert(gk0[i as int] == NONE);
                                }
                                assert(first_named(t0, v, q as int, gnm[i as int]));
                            }
                        } else {
                            proof {
                                lemma_ge_known_decl(tr.gids@, tr.infos@, g.gk@, g.gq@, gnm, pre, tv, 0, q as int);
                            }
                        }
                    },
                    None => {
                        proof {
                            lemma_ge_known_decl(tr.gids@, tr.infos@, g.gk@, g.gq@, gnm, pre, tv, 0, q as int);
                        }
                    },
                }
                proof {
                    let b1 = choose|b: Seq<int>| #[trigger] atoms_ok(pre, b);
                    let b2 = choose|b: Seq<int>| #[trigger] atoms_ok(w, b);
                    lemma_atoms_cat(pre, b1, w, b2);
                    pre = pre + w;
                }
            },
            Part::S => {
                proof {
                    pruvo_xml_spec::interp::grammar::lemma_plus_class(pruvo_xml_spec::common::space(), w);
                    lemma_spaces(w);
                    lemma_ge_known(tr.gids@, tr.infos@, g.gk@, g.gq@, gnm, pre, w, tv);
                    let b1 = choose|b: Seq<int>| #[trigger] atoms_ok(pre, b);
                    let b2 = choose|b: Seq<int>| #[trigger] atoms_ok(w, b);
                    lemma_atoms_cat(pre, b1, w, b2);
                    pre = pre + w;
                }
            },
            _ => {},
        }
        proof {
            assert forall|i: int, r: int|
                0 <= i < n && 0 <= r < q + 1 && p_name_grammar()(gnm[i]) && #[trigger] g.gk@[i] == NONE implies !#[trigger] named_at(
                t0,
                v,
                r,
                gnm[i],
            ) by {
                assert(gk0[i] == NONE);
                if r == q {
                    lemma_named_gid(tr, gnm, tv, q as int, i);
                    if tr.gids@[0]@[q as int] == Some(i as usize) {
                        assert(v[q as int].kind == Part::Decl) by {
                            assert(ge_name_of(t0, v[q as int]) is Some);
                        }
                    }
                }
            }
        }
        q += 1;
    }
    proof {
        assert forall|i: int|
            0 <= i < n && p_name_grammar()(gnm[i]) implies ((#[trigger] g.gk@[i] != NONE) == exists|q2: int|
                first_named(t0, v, q2, gnm[i])) by {
            if exists|q2: int| first_named(t0, v, q2, gnm[i]) {
                let q2 = choose|q2: int| first_named(t0, v, q2, gnm[i]);
                if g.gk@[i] == NONE {
                    assert(!named_at(t0, v, q2, gnm[i]));
                }
            }
        }
    }
    (g, Ghost(pre), Ghost((3 * n + m + 1) as nat))
}

// --- The subset binds as `x1` does -----------------------------------------------------------------

/// What `raw_table` ensures of its table `g` and text `x1`.
pub open spec fn raw_ok(tr: &Tree, g: &GeTab, x1: Seq<u32>, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>) -> bool {
    &&& root_ok(tr, gnm, tv)
    &&& gnm.len() <= usize::MAX
    &&& ge_ok_s(tr.gids@, tr.infos@, g.gk@, g.gq@, g.gnm@, x1, tv)
    &&& g.gnm@ == gnm
    &&& atoms(x1)
    &&& forall|i: int|
        0 <= i < gnm.len() && p_name_grammar()(gnm[i]) ==> ((#[trigger] g.gk@[i] != NONE) == exists|q: int|
            first_named(tv[0], tr.infos@[0].items@, q, gnm[i]))
    &&& forall|i: int|
        0 <= i < gnm.len() && #[trigger] g.gk@[i] != NONE ==> g.gk@[i] == 0 && first_named(tv[0], tr.infos@[0].items@, g.gq@[i] as int, gnm[i])
}

/// A name a root item declares is numbered.
pub proof fn lemma_named_numbered(tr: &Tree, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>, q: int, n: Seq<u32>) -> (i: int)
    requires
        root_ok(tr, gnm, tv),
        gnm.len() <= usize::MAX,
        0 <= q < tr.infos@[0].items@.len(),
        p_name_grammar()(n),
        named_at(tv[0], tr.infos@[0].items@, q, n),
    ensures
        0 <= i < gnm.len(),
        gnm[i] == n,
{
    let gids = tr.gids@;
    let infos = tr.infos@;
    let it = infos[0].items@[q];
    let d = sub(tv[0], it);
    assert(gids_ok(gids, infos, gnm, tv));
    assert(gids[0]@.len() == infos[0].items@.len());
    assert(ge_name_of(tv[0], it) is Some);
    let m = ge_name_of(tv[0], it)->Some_0;
    crate::getab::lemma_name_unique(d, m, n);
    assert(gids[0]@[q] is Some);
    let i = gids[0]@[q]->Some_0 as int;
    i
}

/// **The subset as written binds `n` as `x1` does** (`entities::ge_binds`).
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_raw_binds(tr: &Tree, g: &GeTab, x1: Seq<u32>, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>, n: Seq<u32>, def: Lang)
    requires
        raw_ok(tr, g, x1, gnm, tv),
    ensures
        ge_binds(tv[0], n, def) == ge_binds(x1, n, def),
{
    hide(ge_decl_def);
    hide(ge_decl_named);
    let t = tv[0];
    let v = tr.infos@[0].items@;
    assert(items_tile(t, v, 0, t.len() as int, subset_kind()));
    assert(t.subrange(0, t.len() as int) =~= t);
    crate::rawbind::lemma_binds_iff(t, v, 0, t.len() as int, n, def);
    let b = choose|b: Seq<int>| #[trigger] atoms_ok(x1, b);
    crate::gebinds::lemma_ge_bridge(x1, b, n, def);
    if ge_binds(t, n, def) {
        let q = choose|q: int| #[trigger] first_named(t, v, q, n) && ge_decl_def(n, def)(t.subrange(v[q].start as int, v[q].end as int));
        let i = lemma_named_numbered(tr, gnm, tv, q, n);
        assert(exists|q2: int| first_named(t, v, q2, gnm[i]));
        assert(g.gk@[i] != NONE);
        crate::rawbind::lemma_first_unique(t, v, q, g.gq@[i] as int, n);
        assert(item_text(tr.infos@, tv, 0, q) == t.subrange(v[q].start as int, v[q].end as int));
    }
    if ge_binds(x1, n, def) {
        assert(ge_bound(x1, n, def));
        assert(ge_declares(x1, n));
        let i = choose|i: int| 0 <= i < gnm.len() && gnm[i] == n;
        assert(g.gk@[i] != NONE);
        let q = g.gq@[i] as int;
        assert(first_named(t, v, q, n));
        assert(item_text(tr.infos@, tv, 0, q) == t.subrange(v[q].start as int, v[q].end as int));
        assert(p_name_grammar()(n));
    }
}

/// **The subset as written declares `n` as `x1` does** (`entities::ge_declared_in`, the names of
/// WFC Entity Declared).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_raw_declared(tr: &Tree, g: &GeTab, x1: Seq<u32>, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>, n: Seq<u32>)
    requires
        raw_ok(tr, g, x1, gnm, tv),
    ensures
        ge_declared_in(tv[0], n) == ge_declares(x1, n),
{
    hide(ge_decl_named);
    let t = tv[0];
    let v = tr.infos@[0].items@;
    assert(items_tile(t, v, 0, t.len() as int, subset_kind()));
    assert(t.subrange(0, t.len() as int) =~= t);
    crate::entnames::lemma_declared_iff(t, v, 0, t.len() as int, n);
    if ge_declared_in(t, n) {
        let q = choose|q: int|
            0 <= q < v.len() && v[q].kind == Part::Decl && #[trigger] ge_decl_named(n)(t.subrange(v[q].start as int, v[q].end as int));
        assert(named_at(t, v, q, n));
        let f = crate::rawbind::lemma_first_exists(t, v, q, n);
        let i = lemma_named_numbered(tr, gnm, tv, f, n);
        assert(g.gk@[i] != NONE);
    }
    if ge_declares(x1, n) {
        let i = choose|i: int| 0 <= i < gnm.len() && gnm[i] == n;
        assert(g.gk@[i] != NONE);
        let q = g.gq@[i] as int;
        assert(first_named(t, v, q, n));
        crate::gebinds::lemma_gdd(n, p_entity_def(), Seq::empty());
        let b = choose|b: Seq<int>| #[trigger] atoms_ok(x1, b);
        crate::gebinds::lemma_ge_bridge(x1, b, n, p_entity_def());
        assert(p_name_grammar()(n)) by {
            let k = choose|k: int| #[trigger] crate::gebinds::ge_decl_at(x1, n, k, p_entity_def());
        }
        assert(v[q].kind == Part::Decl && ge_decl_named(n)(t.subrange(v[q].start as int, v[q].end as int)));
    }
}

/// The subset as written has the replacement texts `x1` has.
pub proof fn lemma_raw_rt(tr: &Tree, g: &GeTab, x1: Seq<u32>, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>)
    requires
        raw_ok(tr, g, x1, gnm, tv),
    ensures
        forall|n: Seq<u32>, r: Seq<u32>| #[trigger] rt_of(tv[0], n, r) == rt_of(x1, n, r),
{
    assert forall|n: Seq<u32>, r: Seq<u32>| #[trigger] rt_of(tv[0], n, r) == rt_of(x1, n, r) by {
        lemma_raw_binds(tr, g, x1, gnm, tv, n, |t: Seq<u32>| replacement_text(t, r));
    }
}

/// Texts with the same replacement texts have the same paths.
pub proof fn lemma_same_paths(x: Seq<u32>, y: Seq<u32>, a: bool, n: Seq<u32>, b: bool, m: Seq<u32>, k: nat)
    requires
        forall|n2: Seq<u32>, r: Seq<u32>| #[trigger] rt_of(x, n2, r) == rt_of(y, n2, r),
    ensures
        ref_path(x, a, n, b, m, k) == ref_path(y, a, n, b, m, k),
    decreases k,
{
    assert forall|a2: bool, n2: Seq<u32>, b2: bool, m2: Seq<u32>| #[trigger] ref_edge(x, a2, n2, b2, m2) == ref_edge(y, a2, n2, b2, m2) by {
        if ref_edge(x, a2, n2, b2, m2) {
            let (r, ns, kk) = choose|r: Seq<u32>, ns: Seq<RefT>, kk: int|
                rt_of(x, n2, r) && #[trigger] rt_refs(a2, r, ns) && 0 <= kk < ns.len() && #[trigger] ns[kk] == (b2, m2);
            assert(rt_of(y, n2, r));
        }
        if ref_edge(y, a2, n2, b2, m2) {
            let (r, ns, kk) = choose|r: Seq<u32>, ns: Seq<RefT>, kk: int|
                rt_of(y, n2, r) && #[trigger] rt_refs(a2, r, ns) && 0 <= kk < ns.len() && #[trigger] ns[kk] == (b2, m2);
            assert(rt_of(x, n2, r));
        }
    }
    if k > 1 {
        let k1 = (k - 1) as nat;
        if ref_path(x, a, n, b, m, k) {
            let (a2, n2) = choose|a2: bool, n2: Seq<u32>| ref_edge(x, a, n, a2, n2) && ref_path(x, a2, n2, b, m, k1);
            lemma_same_paths(x, y, a2, n2, b, m, k1);
            assert(ref_edge(y, a, n, a2, n2) && ref_path(y, a2, n2, b, m, k1));
        }
        if ref_path(y, a, n, b, m, k) {
            let (a2, n2) = choose|a2: bool, n2: Seq<u32>| ref_edge(y, a, n, a2, n2) && ref_path(y, a2, n2, b, m, k1);
            lemma_same_paths(x, y, a2, n2, b, m, k1);
            assert(ref_edge(x, a, n, a2, n2) && ref_path(x, a2, n2, b, m, k1));
        }
    }
}

} // verus!
