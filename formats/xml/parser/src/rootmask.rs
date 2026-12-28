//! Bind's table of general entities, masked to the entities declared before a default value's root
//! (decision 0020, step 3). A root at `s` reads its references against the DTD as read before it,
//! `o[..s]` (`expansion::default_reachable`). An entity is declared there exactly when its binding
//! declaration ends by `s` (`gepos::lemma_gpos_use`), and it binds there as it does in all of `o`.
//! So Bind's table with the other entries emptied is the table of `o[..s]` (`lemma_mask_ok`), and
//! the graph, the search and the checks built over a table serve unchanged.

#[cfg(verus_only)]
use crate::atroots::att_at;
use crate::bind::NONE;
#[cfg(verus_only)]
use crate::dtree::Info;
#[cfg(verus_only)]
use crate::gebinds::{ge_bound, ge_declares, lemma_ge_cat};
#[cfg(verus_only)]
use crate::gepos::{gpos_ok, lemma_at_atom, lemma_decls_mid, lemma_gpos_use};
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::getab::{ge_ok_s, item_text};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::p_markupdecl;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{ge_decl_def, ge_decl_named};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::dfltlegal::{decls, lemma_decls_atoms};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::{atoms_ok, lemma_atom, lemma_atom_bounds};
use vstd::prelude::*;

verus! {

/// Entry `i` of Bind's table `(gkb, gqb)` is kept in the mask for a root at `s`: its binding
/// declaration, numbered `j2` in the reading's table (`g2`), ends by `s` (`gend`).
pub open spec fn kept(gkb: Seq<usize>, gqb: Seq<usize>, g2: Seq<Vec<Option<usize>>>, gend: Seq<usize>, s: int, i: int) -> bool {
    &&& gkb[i] != NONE
    &&& g2[gkb[i] as int]@[gqb[i] as int] matches Some(j2)
    &&& j2 < gend.len()
    &&& gend[j2 as int] <= s
}

/// The masked entries: Bind's where kept, none elsewhere.
pub open spec fn mask_of(gkb: Seq<usize>, gqb: Seq<usize>, g2: Seq<Vec<Option<usize>>>, gend: Seq<usize>, s: int, gkm: Seq<usize>) -> bool {
    &&& gkm.len() == gkb.len()
    &&& forall|i: int| 0 <= i < gkb.len() ==> #[trigger] gkm[i] == if kept(gkb, gqb, g2, gend, s, i) {
        gkb[i]
    } else {
        NONE
    }
}

/// The run `o` splits at `s`, where an `AttlistDecl` starts, into two runs.
pub proof fn lemma_split_at_root(o: Seq<u32>, s: int, e: int)
    requires
        decls(o),
        att_at(o, s, e),
    ensures
        decls(o.subrange(0, s)),
        decls(o.subrange(s, o.len() as int)),
        o.subrange(0, s) + o.subrange(s, o.len() as int) == o,
{
    let b = lemma_decls_atoms(o);
    crate::atroots::lemma_att_lt(o.subrange(s, e));
    let k = lemma_at_atom(o, b, s, e);
    let last = b.len() - 1;
    lemma_atom(o, b, 0);
    lemma_atom_bounds(o, b, last);
    reveal(atoms_ok);
    if k < last {
        crate::atroots::lemma_b_mono(o, b, k, last);
    }
    lemma_decls_mid(o, b, k, last);
    assert(b[last] == o.len());
    assert(o.subrange(0, s) + o.subrange(s, o.len() as int) =~= o);
}

/// **Bind's table, masked for a root at `s`, is the table of the DTD as read before it.**
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_mask_ok(
    gb: Seq<Vec<Option<usize>>>,
    g2: Seq<Vec<Option<usize>>>,
    infos: Seq<Info>,
    gkb: Seq<usize>,
    gqb: Seq<usize>,
    gnm: Seq<Seq<u32>>,
    gk2: Seq<usize>,
    gq2: Seq<usize>,
    gnm2: Seq<Seq<u32>>,
    gs: Seq<int>,
    gend: Seq<usize>,
    o: Seq<u32>,
    s: int,
    e: int,
    gkm: Seq<usize>,
    tv: Seq<Seq<u32>>,
)
    requires
        ge_ok_s(gb, infos, gkb, gqb, gnm, o, tv),
        ge_ok_s(g2, infos, gk2, gq2, gnm2, o, tv),
        gpos_ok(gk2, gnm2, gs, gend, o),
        decls(o),
        att_at(o, s, e),
        mask_of(gkb, gqb, g2, gend, s, gkm),
        gnm.len() <= usize::MAX,
    ensures
        ge_ok_s(gb, infos, gkm, gqb, gnm, o.subrange(0, s), tv),
{
    hide(ge_declares);
    hide(ge_bound);
    hide(p_markupdecl);
    hide(ge_decl_named);
    hide(decls);
    hide(gpos_ok);
    hide(att_at);
    let y = o.subrange(0, s);
    let z = o.subrange(s, o.len() as int);
    lemma_split_at_root(o, s, e);
    let b1 = lemma_decls_atoms(y);
    let b2 = lemma_decls_atoms(z);
    // What `y` declares and binds, from `o`.
    assert forall|n: Seq<u32>, def: Lang| #![trigger ge_bound(y, n, def)] ge_declares(y, n) ==> ge_declares(o, n) && ge_bound(o, n, def)
        == ge_bound(y, n, def) by {
        lemma_ge_cat(y, b1, z, b2, n, def);
    }
    assert forall|n: Seq<u32>| #[trigger] ge_declares(y, n) implies ge_declares(o, n) by {
        lemma_ge_cat(y, b1, z, b2, n, pruvo_xml_spec::entity_decl::p_entity_def());
    }
    // An entry's mask is whether `y` declares its name.
    assert forall|i: int| 0 <= i < gnm.len() implies ((#[trigger] gkm[i] != NONE) == ge_declares(y, gnm[i])) by {
        if gkb[i] == NONE {
            if ge_declares(y, gnm[i]) {
                assert(ge_declares(o, gnm[i]));
            }
        } else {
            let k = gkb[i] as int;
            let q = gqb[i] as int;
            assert(k < tv.len() && q < infos[k].items@.len());
            assert(gb[k]@[q] == Some(i as usize));
            assert(gb[k]@.len() == infos[k].items@.len());
            assert(gb[k]@[q] is Some);
            assert(crate::getab::gids_ok(gb, infos, gnm, tv));
            let w = gb[k]@[q]->Some_0;
            assert(w == i as usize);
            assert(crate::peids::ge_name_of(tv[k], infos[k].items@[q]) == Some(gnm[w as int]));
            assert(crate::peids::ge_name_of(tv[k], infos[k].items@[q]) == Some(gnm[i]));
            assert(crate::getab::gids_ok(g2, infos, gnm2, tv));
            assert(g2[k]@.len() == infos[k].items@.len());
            assert(g2[k]@[q] is Some);
            let j2 = g2[k]@[q]->Some_0 as int;
            assert(gnm2[j2] == gnm[i]);
            assert(ge_declares(o, gnm[i]));
            assert(gk2[j2] != NONE);
            assert(gend.len() == gnm2.len()) by {
                reveal(gpos_ok);
            }
            lemma_gpos_use(gk2, gnm2, gs, gend, o, s, e, j2);
        }
    }
    // A kept entry binds in `y` as in `o`.
    assert forall|i: int|
        0 <= i < gnm.len() && #[trigger] gkm[i] != NONE implies gkm[i] < tv.len() && gqb[i] < infos[gkm[i] as int].items@.len()
        && p_markupdecl()(item_text(infos, tv, gkm[i] as int, gqb[i] as int)) && ge_decl_named(gnm[i])(
        item_text(infos, tv, gkm[i] as int, gqb[i] as int),
    ) && forall|def: Lang| #[trigger]
        ge_bound(y, gnm[i], def) == ge_decl_def(gnm[i], def)(item_text(infos, tv, gkm[i] as int, gqb[i] as int)) by {
        assert(gkm[i] == gkb[i]);
        assert(ge_declares(y, gnm[i]));
        assert forall|def: Lang| #[trigger] ge_bound(y, gnm[i], def) == ge_decl_def(gnm[i], def)(
            item_text(infos, tv, gkm[i] as int, gqb[i] as int),
        ) by {
            assert(ge_bound(o, gnm[i], def) == ge_bound(y, gnm[i], def));
        }
    }
    assert forall|i: int|
        0 <= i < gnm.len() && #[trigger] gkm[i] != NONE implies gqb[i] < gb[gkm[i] as int]@.len() && gb[gkm[i] as int]@[gqb[i] as int]
        == Some(i as usize) by {
        assert(gkm[i] == gkb[i]);
    }
}

/// **Bind's table `gb`, masked for a root at `s`**: an entry is kept when its binding declaration,
/// numbered by the reading's `g2`, ends by `s` (`gend`). Two steps per entry, one for its push, and
/// the copy of `gq`.
#[allow(clippy::collapsible_match, clippy::single_match)]
pub fn mask_table(gb: &GeTab, g2: &[Vec<Option<usize>>], gend: &[usize], s: usize) -> (r: (GeTab, Ghost<nat>))
    requires
        gb.gk@.len() == gb.gq@.len(),
        forall|i: int| 0 <= i < gb.gk@.len() && #[trigger] gb.gk@[i] != NONE ==> (gb.gk@[i] as int) < g2@.len() && (gb.gq@[i] as int)
            < g2@[gb.gk@[i] as int]@.len(),
    ensures
        r.0.gq@ == gb.gq@,
        r.0.gnm@ == gb.gnm@,
        mask_of(gb.gk@, gb.gq@, g2@, gend@, s as int, r.0.gk@),
        r.1@ <= 4 * gb.gk@.len() + 1,
{
    let n = gb.gk.len();
    let mut gk: Vec<usize> = Vec::new();
    let mut gq: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            n == gb.gk@.len() == gb.gq@.len(),
            i <= n,
            gk@.len() == i,
            gq@ == gb.gq@.subrange(0, i as int),
            forall|i2: int| 0 <= i2 < gb.gk@.len() && #[trigger] gb.gk@[i2] != NONE ==> (gb.gk@[i2] as int) < g2@.len() && (gb.gq@[i2] as int)
                < g2@[gb.gk@[i2] as int]@.len(),
            forall|i2: int| 0 <= i2 < i ==> #[trigger] gk@[i2] == if kept(gb.gk@, gb.gq@, g2@, gend@, s as int, i2) {
                gb.gk@[i2]
            } else {
                NONE
            },
        decreases n - i,
    {
        let k = gb.gk[i];
        let q = gb.gq[i];
        let mut v = NONE;
        if k != NONE {
            match g2[k][q] {
                Some(j2) => {
                    if j2 < gend.len() && gend[j2] <= s {
                        v = k;
                    }
                },
                None => {},
            }
        }
        gk.push(v);
        gq.push(q);
        proof {
            assert(gq@ =~= gb.gq@.subrange(0, i + 1));
        }
        i += 1;
    }
    proof {
        assert(gq@ =~= gb.gq@);
    }
    (GeTab { gk, gq, gnm: Ghost(gb.gnm@) }, Ghost((4 * n + 1) as nat))
}

} // verus!
