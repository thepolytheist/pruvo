//! The reader's table of general-entity bindings (WFC Parsed Entity, No External Entity
//! References, No `<` in Attribute Values over the DTD as read). For each general-entity name of
//! the declaration tree (numbered by `peids::item_ids`), the table holds the node and item of its
//! binding declaration in the declarations read so far `pre`, or nothing when `pre` does not declare
//! it (`ge_ok`). The reading keeps it right as `pre` grows: white space and declarations of names
//! already declared change nothing (`lemma_ge_known`); a first declaration fills its entry
//! (`lemma_ge_new`).

use crate::bind::NONE;
#[cfg(verus_only)]
use crate::bind::Tree;
use crate::dtree::Info;
#[cfg(verus_only)]
use crate::dtree::sub;
#[cfg(verus_only)]
use crate::gebinds::{
    ge_bound, ge_decl_at, ge_declares, ge_first, lemma_at_lt, lemma_first_is, lemma_gdd,
    lemma_ge_cat,
};
#[cfg(verus_only)]
use crate::peids::ge_name_of;
#[cfg(verus_only)]
use pruvo_xml_spec::common::space;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::p_markupdecl;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{ge_decl_def, ge_decl_named};
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::p_entity_def;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::bind::atoms;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::{atoms_ok, lemma_aligned, space_atom};
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::params::any_text;
use vstd::prelude::*;

verus! {

/// The table: for name number `i`, the node `gk[i]` and item `gq[i]` of its binding declaration,
/// `gk[i] == NONE` when there is none yet; `gnm[i]` is the name.
pub struct GeTab {
    pub gk: Vec<usize>,
    pub gq: Vec<usize>,
    pub gnm: Ghost<Seq<Seq<u32>>>,
}

/// The text of item `q` of node `k`.
pub open spec fn item_text(infos: Seq<Info>, tv: Seq<Seq<u32>>, k: int, q: int) -> Seq<u32> {
    sub(tv[k], infos[k].items@[q])
}

/// The tree's general-entity name numbers name `gnm`.
pub open spec fn gids_ok(gids: Seq<Vec<Option<usize>>>, infos: Seq<Info>, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>) -> bool {
    &&& gids.len() == tv.len()
    &&& infos.len() == tv.len()
    &&& forall|k: int| 0 <= k < tv.len() ==> (#[trigger] gids[k])@.len() == infos[k].items@.len()
    &&& forall|k: int, q: int|
        0 <= k < tv.len() && 0 <= q < gids[k]@.len() ==> (#[trigger] gids[k]@[q] is Some) == (ge_name_of(
            tv[k],
            infos[k].items@[q],
        ) is Some)
    &&& forall|k: int, q: int|
        0 <= k < tv.len() && 0 <= q < gids[k]@.len() && #[trigger] gids[k]@[q] is Some ==> gids[k]@[q]->Some_0
            < gnm.len() && ge_name_of(tv[k], infos[k].items@[q]) == Some(gnm[gids[k]@[q]->Some_0 as int])
    &&& forall|j: int, l: int| 0 <= j < gnm.len() && 0 <= l < gnm.len() && #[trigger] gnm[j] == #[trigger] gnm[l] ==> j == l
}

/// The table `(gk, gq)` describes the general-entity bindings of `pre`.
pub open spec fn ge_ok_s(gids: Seq<Vec<Option<usize>>>, infos: Seq<Info>, gk: Seq<usize>, gq: Seq<usize>, gnm: Seq<Seq<u32>>, pre: Seq<u32>, tv: Seq<Seq<u32>>) -> bool {
    &&& gk.len() == gnm.len()
    &&& gq.len() == gnm.len()
    &&& gids_ok(gids, infos, gnm, tv)
    &&& forall|i: int| 0 <= i < gnm.len() ==> ((#[trigger] gk[i] != NONE) == ge_declares(pre, gnm[i]))
    &&& forall|i: int|
        0 <= i < gnm.len() && #[trigger] gk[i] != NONE ==> gk[i] < tv.len() && gq[i] < infos[gk[i] as int].items@.len()
            && p_markupdecl()(item_text(infos, tv, gk[i] as int, gq[i] as int)) && ge_decl_named(gnm[i])(
            item_text(infos, tv, gk[i] as int, gq[i] as int),
        ) && forall|def: Lang| #[trigger]
            ge_bound(pre, gnm[i], def) == ge_decl_def(gnm[i], def)(item_text(infos, tv, gk[i] as int, gq[i] as int))
    &&& forall|n: Seq<u32>| #[trigger] ge_declares(pre, n) ==> exists|i: int| 0 <= i < gnm.len() && gnm[i] == n
    &&& forall|i: int|
        0 <= i < gnm.len() && #[trigger] gk[i] != NONE ==> gq[i] < gids[gk[i] as int]@.len() && gids[gk[i] as int]@[gq[i] as int]
            == Some(i as usize)
}

/// The table `g` describes the general-entity bindings of `pre`.
pub open spec fn ge_ok(tr: &Tree, g: &GeTab, pre: Seq<u32>, tv: Seq<Seq<u32>>) -> bool {
    ge_ok_s(tr.gids@, tr.infos@, g.gk@, g.gq@, g.gnm@, pre, tv)
}

// --- One declaration, white space ------------------------------------------------------------------------

/// A [29] `markupdecl` declares the general entity `n` exactly when it is a `GEDecl` named `n`, and
/// binds it as that declaration says.
pub proof fn lemma_one(w: Seq<u32>, n: Seq<u32>, def: Lang)
    requires
        p_markupdecl()(w),
    ensures
        atoms_ok(w, seq![0int, w.len() as int]),
        atoms(w),
        ge_declares(w, n) == (p_name_grammar()(n) && ge_decl_named(n)(w)),
        ge_bound(w, n, def) == (p_name_grammar()(n) && ge_decl_def(n, def)(w)),
{
    hide(p_markupdecl);
    hide(ge_decl_named);
    hide(ge_decl_def);
    let l = w.len() as int;
    let b = seq![0int, l];
    pruvo_xml_spec::interp::unique::lemma_markupdecl_lt(w);
    assert(atoms_ok(w, b)) by {
        reveal(atoms_ok);
        assert(w.subrange(b[0], b[1]) =~= w);
    }
    assert(atoms(w));
    assert(w.subrange(0, l) =~= w);
    assert(w.subrange(0, 0).len() == 0);
    assert(w.subrange(l, l).len() == 0);
    // A declaration at `i` is the whole of `w`.
    assert forall|i: int, d: Lang| #[trigger] ge_decl_at(w, n, i, d) implies i == 0 && ge_decl_def(n, d)(w) by {
        let e = lemma_mid(ge_decl_def(n, d), any_text(), w, i, l);
        lemma_gdd(n, d, w.subrange(i, e));
        lemma_aligned(w, b, i, e);
        let k = choose|k: int| 0 <= k && k + 1 < b.len() && b[k] == i && #[trigger] b[k + 1] == e;
        assert(k == 0);
    }
    if p_name_grammar()(n) && ge_decl_named(n)(w) {
        lemma_gdd(n, p_entity_def(), w);
        assert(any_text()(w.subrange(l, l)));
        crate::seq::lemma_cat_at(ge_decl_def(n, p_entity_def()), any_text(), w, 0, l, l);
        assert(ge_decl_at(w, n, 0, p_entity_def()));
        lemma_first_is(w, n, 0);
    }
    if ge_declares(w, n) {
        let i = choose|i: int| #[trigger] ge_decl_at(w, n, i, p_entity_def());
        lemma_gdd(n, p_entity_def(), w);
        lemma_first_is(w, n, 0);
    }
    if p_name_grammar()(n) && ge_decl_def(n, def)(w) {
        lemma_gdd(n, def, w);
        lemma_gdd(n, p_entity_def(), w);
        assert(any_text()(w.subrange(l, l)));
        crate::seq::lemma_cat_at(ge_decl_def(n, def), any_text(), w, 0, l, l);
        crate::seq::lemma_cat_at(ge_decl_def(n, p_entity_def()), any_text(), w, 0, l, l);
        assert(ge_decl_at(w, n, 0, p_entity_def()));
        lemma_first_is(w, n, 0);
    }
}

/// White space declares nothing.
pub proof fn lemma_spaces(w: Seq<u32>)
    requires
        w.len() > 0,
        forall|q: int| 0 <= q < w.len() ==> space()(#[trigger] w[q]),
    ensures
        atoms(w),
        forall|n: Seq<u32>| !#[trigger] ge_declares(w, n),
{
    let b = seq![0int, w.len() as int];
    assert(atoms_ok(w, b)) by {
        reveal(atoms_ok);
        assert(space_atom(w, b[0], b[1]));
    }
    assert forall|n: Seq<u32>| !#[trigger] ge_declares(w, n) by {
        if ge_declares(w, n) {
            let i = choose|i: int| #[trigger] ge_decl_at(w, n, i, p_entity_def());
            lemma_at_lt(w, n, i);
        }
    }
}

/// Two names of one `GEDecl` are the same.
pub proof fn lemma_name_unique(w: Seq<u32>, n1: Seq<u32>, n2: Seq<u32>)
    requires
        p_name_grammar()(n1),
        p_name_grammar()(n2),
        ge_decl_named(n1)(w),
        ge_decl_named(n2)(w),
    ensures
        n1 == n2,
{
    crate::entnames::lemma_ge_named_markup(n1, w);
    let r = crate::entnames::lemma_ge_shape(w);
    crate::entnames::lemma_ge_named_eq(n1, w, r);
    crate::entnames::lemma_ge_named_eq(n2, w, r);
}

// --- The table as `pre` grows -----------------------------------------------------------------------------

/// After `o`, all of whose general entities `pre` declares already, the table is still right.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ge_known(gids: Seq<Vec<Option<usize>>>, infos: Seq<Info>, gk: Seq<usize>, gq: Seq<usize>, gnm: Seq<Seq<u32>>, pre: Seq<u32>, o: Seq<u32>, tv: Seq<Seq<u32>>)
    requires
        ge_ok_s(gids, infos, gk, gq, gnm, pre, tv),
        atoms(pre),
        atoms(o),
        forall|n: Seq<u32>| #[trigger] ge_declares(o, n) ==> ge_declares(pre, n),
    ensures
        ge_ok_s(gids, infos, gk, gq, gnm, pre + o, tv),
{
    hide(ge_declares);
    hide(ge_bound);
    let b1 = choose|b: Seq<int>| #[trigger] atoms_ok(pre, b);
    let b2 = choose|b: Seq<int>| #[trigger] atoms_ok(o, b);
    assert forall|n: Seq<u32>| #[trigger] ge_declares(pre + o, n) == ge_declares(pre, n) by {
        lemma_ge_cat(pre, b1, o, b2, n, p_entity_def());
    }
    assert forall|n: Seq<u32>, def: Lang| #[trigger] ge_bound(pre + o, n, def) == ge_bound(pre, n, def) by {
        lemma_ge_cat(pre, b1, o, b2, n, def);
        if !ge_declares(pre, n) {
            reveal(ge_bound);
        }
    }
    assert forall|i: int| 0 <= i < gnm.len() implies ((#[trigger] gk[i] != NONE) == ge_declares(pre + o, gnm[i])) by {
        lemma_ge_cat(pre, b1, o, b2, gnm[i], p_entity_def());
    }
}

/// After the first declaration `w` of name number `i`, item `q` of node `k`, the table with that
/// entry filled is right.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_ge_new(
    gids: Seq<Vec<Option<usize>>>,
    infos: Seq<Info>,
    gk: Seq<usize>,
    gq: Seq<usize>,
    gnm: Seq<Seq<u32>>,
    pre: Seq<u32>,
    tv: Seq<Seq<u32>>,
    k: int,
    q: int,
    i: usize,
)
    requires
        ge_ok_s(gids, infos, gk, gq, gnm, pre, tv),
        atoms(pre),
        0 <= k < tv.len(),
        0 <= q < gids[k]@.len(),
        (i as int) < gnm.len(),
        gids[k]@[q] == Some(i),
        gk[i as int] == NONE,
        p_markupdecl()(item_text(infos, tv, k, q)),
        k < NONE,
        q <= NONE,
    ensures
        ge_ok_s(gids, infos, gk.update(i as int, k as usize), gq.update(i as int, q as usize), gnm, pre + item_text(infos, tv, k, q), tv),
{
    hide(ge_declares);
    hide(ge_bound);
    let w = item_text(infos, tv, k, q);
    let nn = gnm[i as int];
    let x = pre + w;
    assert(gids[k]@[q] is Some);
    assert(ge_name_of(tv[k], infos[k].items@[q]) == Some(nn));
    assert(p_name_grammar()(nn) && ge_decl_named(nn)(w));
    let b1 = choose|b: Seq<int>| #[trigger] atoms_ok(pre, b);
    lemma_one(w, nn, p_entity_def());
    let b2 = seq![0int, w.len() as int];
    assert forall|n: Seq<u32>| #[trigger] ge_declares(w, n) implies n == nn by {
        lemma_one(w, n, p_entity_def());
        lemma_name_unique(w, n, nn);
    }
    assert forall|n: Seq<u32>| #[trigger] ge_declares(x, n) == (ge_declares(pre, n) || n == nn) by {
        lemma_ge_cat(pre, b1, w, b2, n, p_entity_def());
        lemma_one(w, n, p_entity_def());
    }
    assert forall|n: Seq<u32>, def: Lang| #[trigger] ge_bound(x, n, def) == (if n != nn { ge_bound(pre, n, def) } else { ge_decl_def(nn, def)(w) }) by {
        lemma_ge_cat(pre, b1, w, b2, n, def);
        lemma_one(w, n, def);
        if !ge_declares(pre, n) {
            reveal(ge_bound);
        }
        if n == nn {
            lemma_gdd(nn, def, w);
        } else if p_name_grammar()(n) && ge_decl_def(n, def)(w) {
            lemma_gdd(n, def, w);
            lemma_name_unique(w, n, nn);
        }
    }
    let gk2 = gk.update(i as int, k as usize);
    let gq2 = gq.update(i as int, q as usize);
    assert forall|j: int| 0 <= j < gnm.len() implies ((#[trigger] gk2[j] != NONE) == ge_declares(x, gnm[j])) by {
        if j != i as int {
            assert(gnm[j] != nn);
        }
    }
    assert forall|j: int| 0 <= j < gnm.len() && #[trigger] gk2[j] != NONE implies gk2[j] < tv.len() && gq2[j] < infos[gk2[j] as int].items@.len()
        && p_markupdecl()(item_text(infos, tv, gk2[j] as int, gq2[j] as int)) && ge_decl_named(gnm[j])(
        item_text(infos, tv, gk2[j] as int, gq2[j] as int),
    ) && forall|def: Lang| #[trigger]
        ge_bound(x, gnm[j], def) == ge_decl_def(gnm[j], def)(item_text(infos, tv, gk2[j] as int, gq2[j] as int)) by {
        if j != i as int {
            assert(gnm[j] != nn);
        } else {
            assert(item_text(infos, tv, gk2[j] as int, gq2[j] as int) == w);
            assert forall|def: Lang| #[trigger] ge_bound(x, gnm[j], def) == ge_decl_def(gnm[j], def)(w) by {
                assert(ge_bound(x, nn, def) == (if nn != nn { ge_bound(pre, nn, def) } else { ge_decl_def(nn, def)(w) }));
            }
        }
    }
    assert forall|n: Seq<u32>| #[trigger] ge_declares(x, n) implies exists|j: int| 0 <= j < gnm.len() && gnm[j] == n by {
        if n == nn {
            assert(gnm[i as int] == n);
        }
    }
}


/// After a declaration item that declares no general entity, or one whose name `pre` declares
/// already, the table is still right.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ge_known_decl(
    gids: Seq<Vec<Option<usize>>>,
    infos: Seq<Info>,
    gk: Seq<usize>,
    gq: Seq<usize>,
    gnm: Seq<Seq<u32>>,
    pre: Seq<u32>,
    tv: Seq<Seq<u32>>,
    k: int,
    q: int,
)
    requires
        ge_ok_s(gids, infos, gk, gq, gnm, pre, tv),
        atoms(pre),
        0 <= k < tv.len(),
        0 <= q < gids[k]@.len(),
        infos[k].items@[q].kind == crate::skeleton::Part::Decl,
        p_markupdecl()(item_text(infos, tv, k, q)),
        gids[k]@[q] matches Some(i) ==> gk[i as int] != NONE,
    ensures
        ge_ok_s(gids, infos, gk, gq, gnm, pre + item_text(infos, tv, k, q), tv),
{
    hide(ge_declares);
    hide(ge_bound);
    hide(ge_ok_s);
    let w = item_text(infos, tv, k, q);
    lemma_one(w, Seq::empty(), p_entity_def());
    reveal(ge_ok_s);
    assert forall|n: Seq<u32>| #[trigger] ge_declares(w, n) implies ge_declares(pre, n) by {
        lemma_one(w, n, p_entity_def());
        let d = sub(tv[k], infos[k].items@[q]);
        assert(d == w);
        assert(ge_name_of(tv[k], infos[k].items@[q]) is Some);
        assert(gids[k]@[q] is Some);
        let i = gids[k]@[q]->Some_0;
        let m = choose|m: Seq<u32>| p_name_grammar()(m) && #[trigger] ge_decl_named(m)(d);
        lemma_name_unique(w, n, m);
        assert(gnm[i as int] == n);
    }
    lemma_ge_known(gids, infos, gk, gq, gnm, pre, w, tv);
}

/// No declaration is both a `GEDecl` and a `PEDecl`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_not_both(w: Seq<u32>, m: Seq<u32>, nn: Seq<u32>)
    requires
        p_name_grammar()(m),
        ge_decl_named(m)(w),
        crate::pedecl::pdecl(w, nn),
    ensures
        false,
{
    hide(pruvo_xml_spec::params::pe_def_and);
    hide(p_name_grammar);
    hide(ge_decl_named);
    crate::entnames::lemma_ge_named_markup(m, w);
    let r = crate::entnames::lemma_ge_shape(w);
    reveal_strlit("<!ENTITY");
    reveal_strlit("%");
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    let pd = pruvo_xml_spec::params::pe_decl_def(nn, pruvo_xml_spec::entity_decl::p_pe_def());
    let l = lit(str("<!ENTITY"));
    let pc = lit(str("%"));
    let r1 = cat(pc, cat(pruvo_xml_spec::common::p_s(), cat(lit(nn), cat(pruvo_xml_spec::common::p_s(), cat(pruvo_xml_spec::params::pe_def_and(pruvo_xml_spec::entity_decl::p_pe_def()), cat(opt(pruvo_xml_spec::common::p_s()), lit(str(">"))))))));
    let a0 = lemma_mid(l, cat(pruvo_xml_spec::common::p_s(), r1), w, 0, n);
    assert(w.subrange(0, a0).len() == 8);
    let a = lemma_mid(pruvo_xml_spec::common::p_s(), r1, w, a0, n);
    let a2 = lemma_mid(pc, cat(pruvo_xml_spec::common::p_s(), cat(lit(nn), cat(pruvo_xml_spec::common::p_s(), cat(pruvo_xml_spec::params::pe_def_and(pruvo_xml_spec::entity_decl::p_pe_def()), cat(opt(pruvo_xml_spec::common::p_s()), lit(str(">"))))))), w, a, n);
    assert(str("%") =~= seq![0x25u32]);
    assert(w.subrange(a, a2).len() == 1);
    assert(w.subrange(a, a2)[0] == w[a]);
    pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), w.subrange(a0, a));
    assert forall|y: int| 8 <= y < a implies space()(#[trigger] w[y]) by {
        assert(w.subrange(a0, a)[y - 8] == w[y]);
    }
    if a < r.0 {
        assert(space()(w[a]));
    } else if a > r.0 {
        assert(space()(w[r.0]));
    }
}

/// What `o` declares, `p1 + o + ex` declares.
pub proof fn lemma_ge_declared_in(p1: Seq<u32>, o: Seq<u32>, ex: Seq<u32>)
    requires
        atoms(p1),
        atoms(o),
        atoms(ex),
    ensures
        forall|n: Seq<u32>| #[trigger] ge_declares(o, n) ==> ge_declares(p1 + o + ex, n),
{
    pruvo_xml_spec::interp::bind::lemma_atoms_cat2(p1, o);
    let b1 = choose|b: Seq<int>| #[trigger] atoms_ok(p1, b);
    let b2 = choose|b: Seq<int>| #[trigger] atoms_ok(o, b);
    let b12 = choose|b: Seq<int>| #[trigger] atoms_ok(p1 + o, b);
    let b3 = choose|b: Seq<int>| #[trigger] atoms_ok(ex, b);
    assert forall|n: Seq<u32>| #[trigger] ge_declares(o, n) implies ge_declares(p1 + o + ex, n) by {
        lemma_ge_cat(p1, b1, o, b2, n, p_entity_def());
        lemma_ge_cat(p1 + o, b12, ex, b3, n, p_entity_def());
    }
}

/// A reused output `o` between two spaces declares only what `pre` declares, when `o` does.
pub proof fn lemma_ge_hit(pre: Seq<u32>, o: Seq<u32>)
    requires
        atoms(o),
        forall|n: Seq<u32>| #[trigger] ge_declares(o, n) ==> ge_declares(pre, n),
    ensures
        atoms(str(" ") + o + str(" ")),
        forall|n: Seq<u32>| #[trigger] ge_declares(str(" ") + o + str(" "), n) ==> ge_declares(pre, n),
{
    let sp = str(" ");
    reveal_strlit(" ");
    assert(sp =~= seq![0x20u32]);
    assert(sp[0] == 0x20);
    lemma_spaces(sp);
    pruvo_xml_spec::interp::bind::lemma_atoms_cat2(sp, o);
    pruvo_xml_spec::interp::bind::lemma_atoms_cat2(sp + o, sp);
    let bs = choose|b: Seq<int>| #[trigger] atoms_ok(sp, b);
    let bo = choose|b: Seq<int>| #[trigger] atoms_ok(o, b);
    let bso = choose|b: Seq<int>| #[trigger] atoms_ok(sp + o, b);
    assert forall|n: Seq<u32>| #[trigger] ge_declares(sp + o + sp, n) implies ge_declares(pre, n) by {
        lemma_ge_cat(sp + o, bso, sp, bs, n, p_entity_def());
        lemma_ge_cat(sp, bs, o, bo, n, p_entity_def());
    }
}

// --- The empty table ----------------------------------------------------------------------------------------

/// The general-entity names of the tree by number (`peids::item_ids`): a number's name, or for a
/// number no item has, a sequence that is no name (zeros, as long as the number plus one).
pub open spec fn gnames_of(gids: Seq<Vec<Option<usize>>>, infos: Seq<Info>, tv: Seq<Seq<u32>>, count: nat) -> Seq<Seq<u32>> {
    Seq::new(
        count,
        |i: int|
            if exists|k: int, q: int| 0 <= k < tv.len() && 0 <= q < gids[k]@.len() && #[trigger] gids[k]@[q] == Some(i as usize) {
                let (k, q) = choose|k: int, q: int|
                    0 <= k < tv.len() && 0 <= q < gids[k]@.len() && #[trigger] gids[k]@[q] == Some(i as usize);
                ge_name_of(tv[k], infos[k].items@[q])->Some_0
            } else {
                Seq::new((i + 1) as nat, |j: int| 0u32)
            },
    )
}

/// A general-entity name does not start with 0.
proof fn lemma_gname_head(t: Seq<u32>, it: crate::skeleton::Item)
    requires
        ge_name_of(t, it) is Some,
    ensures
        ge_name_of(t, it)->Some_0.len() > 0,
        ge_name_of(t, it)->Some_0[0] != 0,
{
    let d = sub(t, it);
    let n = choose|n: Seq<u32>| p_name_grammar()(n) && #[trigger] ge_decl_named(n)(d);
    pruvo_xml_spec::interp::names::lemma_name_grammar(n);
}

/// Nothing declares anything in the empty text.
pub proof fn lemma_empty_declares()
    ensures
        forall|n: Seq<u32>| !#[trigger] ge_declares(Seq::<u32>::empty(), n),
{
    assert forall|n: Seq<u32>| !#[trigger] ge_declares(Seq::<u32>::empty(), n) by {
        if ge_declares(Seq::<u32>::empty(), n) {
            let i = choose|i: int| #[trigger] ge_decl_at(Seq::<u32>::empty(), n, i, p_entity_def());
            crate::gebinds::lemma_at_any(Seq::<u32>::empty(), n, i, p_entity_def());
        }
    }
}

/// Numbers the general-entity names of the tree and makes the table for an empty `pre`. At most
/// There are at most as many names as characters in the tree (opaque, so that callers that do not
/// need it carry only its name).
#[verifier::opaque]
pub open spec fn names_within(gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>) -> bool {
    gnm.len() <= crate::dtree::lens(tv)
}

/// `ids_bound(|tv|, #tv) + 3 * |tv| + 1` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn ge_init(texts: &[Vec<u32>], infos: &[Info], Ghost(tv): Ghost<Seq<Seq<u32>>>) -> (res: (Vec<Vec<Option<usize>>>, GeTab, Ghost<nat>))
    requires
        tv.len() == texts@.len() == infos@.len(),
        forall|k: int| 0 <= k < tv.len() ==> #[trigger] tv[k] == texts@[k]@,
        forall|k: int| 0 <= k < tv.len() ==> crate::dtree::info_ok(#[trigger] tv[k], infos@[k], tv),
        crate::dtree::size_ok(crate::dtree::lens(tv), tv.len() as nat),
    ensures
        ge_ok_s(res.0@, infos@, res.1.gk@, res.1.gq@, res.1.gnm@, Seq::empty(), tv),
        res.2@ <= crate::peids::ids_bound(crate::dtree::lens(tv), tv.len() as nat) + 3 * crate::dtree::lens(tv) + 1,
        names_within(res.1.gnm@, tv),
{
    reveal(names_within);
    let (gids, count, Ghost(c1)) = crate::peids::item_ids(texts, infos, true, Ghost(tv));
    let ghost gnm = gnames_of(gids@, infos@, tv, count as nat);
    proof {
        assert forall|k: int, q: int|
            0 <= k < tv.len() && 0 <= q < gids@[k]@.len() && #[trigger] gids@[k]@[q] is Some implies gids@[k]@[q]->Some_0 < gnm.len()
            && ge_name_of(tv[k], infos@[k].items@[q]) == Some(gnm[gids@[k]@[q]->Some_0 as int]) by {
            let i = gids@[k]@[q]->Some_0;
            assert(gids@[k]@[q] == Some(i as usize));
            let (k2, q2) = choose|k2: int, q2: int| 0 <= k2 < tv.len() && 0 <= q2 < gids@[k2]@.len() && #[trigger] gids@[k2]@[q2] == Some(i as usize);
            assert(gids@[k2]@[q2] is Some);
        }
        assert forall|j: int, l: int| 0 <= j < gnm.len() && 0 <= l < gnm.len() && #[trigger] gnm[j] == #[trigger] gnm[l] implies j == l by {
            let uj = exists|k: int, q: int| 0 <= k < tv.len() && 0 <= q < gids@[k]@.len() && #[trigger] gids@[k]@[q] == Some(j as usize);
            let ul = exists|k: int, q: int| 0 <= k < tv.len() && 0 <= q < gids@[k]@.len() && #[trigger] gids@[k]@[q] == Some(l as usize);
            if uj {
                let (k, q) = choose|k: int, q: int| 0 <= k < tv.len() && 0 <= q < gids@[k]@.len() && #[trigger] gids@[k]@[q] == Some(j as usize);
                assert(gids@[k]@[q] is Some);
                lemma_gname_head(tv[k], infos@[k].items@[q]);
            }
            if ul {
                let (k, q) = choose|k: int, q: int| 0 <= k < tv.len() && 0 <= q < gids@[k]@.len() && #[trigger] gids@[k]@[q] == Some(l as usize);
                assert(gids@[k]@[q] is Some);
                lemma_gname_head(tv[k], infos@[k].items@[q]);
            }
            if uj && ul {
                let (k1, q1) = choose|k: int, q: int| 0 <= k < tv.len() && 0 <= q < gids@[k]@.len() && #[trigger] gids@[k]@[q] == Some(j as usize);
                let (k2, q2) = choose|k: int, q: int| 0 <= k < tv.len() && 0 <= q < gids@[k]@.len() && #[trigger] gids@[k]@[q] == Some(l as usize);
                assert(gids@[k1]@[q1] is Some && gids@[k2]@[q2] is Some);
            }
            if !uj && !ul {
                assert(gnm[j].len() == j + 1);
                assert(gnm[l].len() == l + 1);
            }
            if uj && !ul {
                assert(gnm[l][0] == 0);
            }
            if !uj && ul {
                assert(gnm[j][0] == 0);
            }
        }
    }
    let mut gk: Vec<usize> = Vec::new();
    let mut gq: Vec<usize> = Vec::new();
    let mut z: usize = 0;
    while z < count
        invariant
            z <= count,
            gk@.len() == z,
            gq@.len() == z,
            forall|i: int| 0 <= i < z ==> #[trigger] gk@[i] == NONE,
        decreases count - z,
    {
        gk.push(NONE);
        gq.push(0);
        z += 1;
    }
    proof {
        lemma_empty_declares();
        assert(gids_ok(gids@, infos@, gnm, tv));
    }
    (gids, GeTab { gk, gq, gnm: Ghost(gnm) }, Ghost(c1 + 3 * (count as nat) + 1))
}

} // verus!
