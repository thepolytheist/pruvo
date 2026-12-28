//! Where each general entity's binding declaration lies in the DTD as read (decision 0020, the
//! default values' roots): the reading records, for entry `i` of its table, the span
//! `[gs[i], gend[i])` of the declaration that first bound it (`gpos_ok`). The record does not change
//! as the reading goes on. An `AttlistDecl` at `s` sees an entity declared before it exactly when
//! that declaration ends by `s` (`lemma_gpos_use`): the references in its default values bind in
//! the DTD as read before it (`expansion::default_reachable`).

#[cfg(verus_only)]
use crate::atroots::att_at;
#[cfg(verus_only)]
use crate::atroots::{lemma_att_lt, lemma_b_mono};
#[cfg(verus_only)]
use crate::bind::NONE;
#[cfg(verus_only)]
use crate::gebinds::{ge_declares, lemma_ge_cat};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::p_markupdecl;
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::p_entity_def;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::dfltlegal::{
    decls, lemma_decls_atoms, lemma_decls_cat, lemma_decls_one,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::{atoms_ok, lemma_aligned, lemma_atom, lemma_atom_bounds};
use vstd::prelude::*;

verus! {

/// Entry `i`, when filled, was first bound by the declaration `pre[gs[i]..gend[i]]`, after a run.
pub open spec fn gpos_ok(gk: Seq<usize>, gnm: Seq<Seq<u32>>, gs: Seq<int>, gend: Seq<usize>, pre: Seq<u32>) -> bool {
    &&& gk.len() == gnm.len()
    &&& gs.len() == gnm.len()
    &&& gend.len() == gnm.len()
    &&& forall|i: int|
        0 <= i < gnm.len() && #[trigger] gk[i] != NONE ==> 0 <= gs[i] < gend[i] <= pre.len() && decls(pre.subrange(0, gs[i]))
            && p_markupdecl()(pre.subrange(gs[i], gend[i] as int)) && !ge_declares(pre.subrange(0, gs[i]), gnm[i]) && ge_declares(
            pre.subrange(0, gend[i] as int),
            gnm[i],
        )
}

/// The record holds as the reading goes on.
pub proof fn lemma_gpos_more(gk: Seq<usize>, gnm: Seq<Seq<u32>>, gs: Seq<int>, gend: Seq<usize>, pre: Seq<u32>, w: Seq<u32>)
    requires
        gpos_ok(gk, gnm, gs, gend, pre),
    ensures
        gpos_ok(gk, gnm, gs, gend, pre + w),
{
    assert forall|i: int| 0 <= i < gnm.len() && #[trigger] gk[i] != NONE implies 0 <= gs[i] < gend[i] <= (pre + w).len() && decls(
        (pre + w).subrange(0, gs[i]),
    ) && p_markupdecl()((pre + w).subrange(gs[i], gend[i] as int)) && !ge_declares((pre + w).subrange(0, gs[i]), gnm[i])
        && ge_declares((pre + w).subrange(0, gend[i] as int), gnm[i]) by {
        assert((pre + w).subrange(0, gs[i]) =~= pre.subrange(0, gs[i]));
        assert((pre + w).subrange(gs[i], gend[i] as int) =~= pre.subrange(gs[i], gend[i] as int));
        assert((pre + w).subrange(0, gend[i] as int) =~= pre.subrange(0, gend[i] as int));
    }
}

/// The declaration `w`, read after `pre`, first binds entry `gi`.
pub proof fn lemma_gpos_fill(
    gk: Seq<usize>,
    gnm: Seq<Seq<u32>>,
    gs: Seq<int>,
    gend: Seq<usize>,
    pre: Seq<u32>,
    w: Seq<u32>,
    gi: int,
    k: usize,
)
    requires
        gpos_ok(gk, gnm, gs, gend, pre),
        0 <= gi < gnm.len(),
        k != NONE,
        decls(pre),
        p_markupdecl()(w),
        !ge_declares(pre, gnm[gi]),
        ge_declares(pre + w, gnm[gi]),
        (pre + w).len() <= usize::MAX,
    ensures
        gpos_ok(gk.update(gi, k), gnm, gs.update(gi, pre.len() as int), gend.update(gi, (pre + w).len() as usize), pre + w),
{
    lemma_gpos_more(gk, gnm, gs, gend, pre, w);
    let x = pre + w;
    assert(x.subrange(0, pre.len() as int) =~= pre);
    assert(x.subrange(pre.len() as int, x.len() as int) =~= w);
    assert(x.subrange(0, x.len() as int) =~= x);
}

/// The atoms of a split between two of its boundaries make a run.
pub proof fn lemma_decls_mid(x: Seq<u32>, b: Seq<int>, i: int, j: int)
    requires
        atoms_ok(x, b),
        0 <= i <= j < b.len(),
    ensures
        decls(x.subrange(b[i], b[j])),
    decreases j - i,
{
    hide(p_markupdecl);
    lemma_atom_bounds(x, b, i);
    lemma_atom_bounds(x, b, j);
    if i == j {
        assert(x.subrange(b[i], b[j]).len() == 0);
        reveal(decls);
    } else {
        lemma_atom(x, b, i);
        lemma_atom_bounds(x, b, i + 1);
        lemma_decls_mid(x, b, i + 1, j);
        if i + 1 < j {
            lemma_b_mono(x, b, i + 1, j);
        }
        let a = x.subrange(b[i], b[i + 1]);
        if !p_markupdecl()(a) {
            assert forall|q: int| 0 <= q < a.len() implies pruvo_xml_spec::common::space()(#[trigger] a[q]) by {
                assert(a[q] == x[b[i] + q]);
            }
            pruvo_xml_spec::interp::grammar::lemma_plus_class(pruvo_xml_spec::common::space(), a);
        }
        lemma_decls_one(a);
        lemma_decls_cat(a, x.subrange(b[i + 1], b[j]));
        assert(a + x.subrange(b[i + 1], b[j]) =~= x.subrange(b[i], b[j]));
    }
}

/// Declaring grows along a split: what `x[..b[i]]` declares, `x[..b[j]]` does too, for `i <= j`.
pub proof fn lemma_declares_mono(x: Seq<u32>, b: Seq<int>, i: int, j: int, n: Seq<u32>)
    requires
        atoms_ok(x, b),
        0 <= i <= j < b.len(),
        ge_declares(x.subrange(0, b[i]), n),
    ensures
        ge_declares(x.subrange(0, b[j]), n),
{
    hide(ge_declares);
    hide(decls);
    hide(p_markupdecl);
    assert(b[0] == 0) by {
        reveal(atoms_ok);
    }
    if i < j {
        lemma_b_mono(x, b, i, j);
    }
    lemma_decls_mid(x, b, 0, i);
    lemma_decls_mid(x, b, i, j);
    lemma_atom_bounds(x, b, i);
    lemma_atom_bounds(x, b, j);
    let p = x.subrange(0, b[i]);
    let m = x.subrange(b[i], b[j]);
    let b1 = lemma_decls_atoms(p);
    let b2 = lemma_decls_atoms(m);
    lemma_ge_cat(p, b1, m, b2, n, p_entity_def());
    assert(p + m =~= x.subrange(0, b[j]));
}

/// A [29] `markupdecl` after a run in a run is one of its atoms.
pub proof fn lemma_at_atom(x: Seq<u32>, b: Seq<int>, p: int, e: int) -> (k: int)
    requires
        atoms_ok(x, b),
        0 <= p <= e <= x.len(),
        decls(x.subrange(0, p)),
        p_markupdecl()(x.subrange(p, e)),
    ensures
        0 <= k && k + 1 < b.len() && b[k] == p && b[k + 1] == e,
{
    reveal(decls);
    lemma_aligned(x, b, p, e);
    choose|k: int| 0 <= k && k + 1 < b.len() && b[k] == p && #[trigger] b[k + 1] == e
}

/// **The `AttlistDecl` at `s` sees entry `i` declared exactly when its binding declaration ends by
/// `s`.**
#[verifier::spinoff_prover]
pub proof fn lemma_gpos_use(gk: Seq<usize>, gnm: Seq<Seq<u32>>, gs: Seq<int>, gend: Seq<usize>, o: Seq<u32>, s: int, e: int, i: int)
    requires
        gpos_ok(gk, gnm, gs, gend, o),
        decls(o),
        att_at(o, s, e),
        0 <= i < gnm.len(),
        (gk[i] != NONE) == ge_declares(o, gnm[i]),
    ensures
        ge_declares(o.subrange(0, s), gnm[i]) == (gk[i] != NONE && gend[i] <= s),
{
    hide(ge_declares);
    hide(p_markupdecl);
    hide(decls);
    let b = lemma_decls_atoms(o);
    lemma_att_lt(o.subrange(s, e));
    let ks = lemma_at_atom(o, b, s, e);
    lemma_atom(o, b, 0);
    let last = b.len() - 1;
    lemma_atom_bounds(o, b, last);
    assert(o.subrange(0, b[last]) =~= o);
    if ks < last {
        lemma_b_mono(o, b, ks, last);
    }
    if gk[i] != NONE {
        let kg = lemma_at_atom(o, b, gs[i], gend[i] as int);
        if gend[i] <= s {
            // The binding declaration ends at or before the root.
            if kg + 1 < ks {
                lemma_b_mono(o, b, kg + 1, ks);
            }
            if kg + 1 > ks {
                lemma_b_mono(o, b, ks, kg + 1);
            }
            lemma_declares_mono(o, b, kg + 1, ks, gnm[i]);
        } else {
            // The root starts at or before the binding declaration.
            if ks > kg {
                lemma_b_mono(o, b, kg + 1, ks);
                if kg + 1 < ks {
                } else {
                    assert(b[kg + 1] == b[ks]);
                }
            }
            if ge_declares(o.subrange(0, s), gnm[i]) {
                if ks < kg {
                    lemma_b_mono(o, b, ks, kg);
                }
                if ks > kg {
                    assert(false);
                }
                lemma_declares_mono(o, b, ks, kg, gnm[i]);
            }
        }
    } else {
        if ge_declares(o.subrange(0, s), gnm[i]) {
            lemma_declares_mono(o, b, ks, last, gnm[i]);
        }
    }
}

/// The record holds over any longer text that begins with the reading so far.
pub proof fn lemma_gpos_grow(gk: Seq<usize>, gnm: Seq<Seq<u32>>, gs: Seq<int>, gend: Seq<usize>, a: Seq<u32>, b: Seq<u32>)
    requires
        gpos_ok(gk, gnm, gs, gend, a),
        a.len() <= b.len(),
        b.subrange(0, a.len() as int) == a,
    ensures
        gpos_ok(gk, gnm, gs, gend, b),
{
    let w = b.subrange(a.len() as int, b.len() as int);
    lemma_gpos_more(gk, gnm, gs, gend, a, w);
    assert(a + w =~= b);
}

} // verus!
