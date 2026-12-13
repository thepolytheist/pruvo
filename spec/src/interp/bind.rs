//! Bind (decision 0018, section 1; decision 0019): the lemmas that let the parser read the
//! internal subset once per parameter entity and state, instead of as `params::read_text` does.
//!
//! This first part is about bindings. In declarations read so far that split into atoms
//! (`interp::unique::atoms_ok`: whole [29] `markupdecl`s and white space), the binding declaration of
//! a parameter entity in `pre + o` is its binding in `pre` when `pre` declares it, and its binding
//! in `o` otherwise (`lemma_binds_cat`).

#[cfg(verus_only)]
use crate::common::{p_s, space};
#[cfg(verus_only)]
use crate::dtd::{markupdecl_without_pe, p_markupdecl, wfc_pes_in_internal_subset};
#[cfg(verus_only)]
use crate::entity_decl::p_pe_def;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::ends::lemma_star_append;
#[cfg(verus_only)]
use crate::interp::entities::{lemma_mid, lemma_star_concat};
#[cfg(verus_only)]
use crate::interp::fuel::{lemma_first_item_ok, lemma_markupdecl_without_pe, lemma_pdd_markupdecl};
#[cfg(verus_only)]
use crate::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use crate::interp::params::{
    def_rt, lemma_mono_text, lemma_pe_rt_unique, lemma_ref_name, lemma_text_step, own_after,
    prepend,
};
#[cfg(verus_only)]
use crate::interp::unique::{atoms_ok, lemma_aligned, lemma_atom, lemma_atom_bounds, space_atom};
#[cfg(verus_only)]
use crate::params::*;
#[cfg(verus_only)]
use crate::references::p_pe_reference;
use vstd::prelude::*;

verus! {

// --- Atoms -----------------------------------------------------------------------------------------

/// The atoms before boundary `k` are `(markupdecl | S)*`.
pub proof fn lemma_atoms_star(x: Seq<u32>, b: Seq<int>, k: int)
    requires
        atoms_ok(x, b),
        0 <= k < b.len(),
    ensures
        0 <= b[k] <= x.len(),
        in_star(alt(p_markupdecl(), p_s()), x.subrange(0, b[k])),
    decreases k,
{
    lemma_atom(x, b, k);
    lemma_atom_bounds(x, b, k);
    if k == 0 {
        assert(x.subrange(0, 0).len() == 0);
    } else {
        lemma_atoms_star(x, b, k - 1);
        lemma_atom(x, b, k - 1);
        let a = x.subrange(b[k - 1], b[k]);
        if !p_markupdecl()(a) {
            assert(space_atom(x, b[k - 1], b[k]));
            lemma_plus_class(space(), a);
            assert forall|i: int| 0 <= i < a.len() implies space()(#[trigger] a[i]) by {
                assert(a[i] == x[b[k - 1] + i]);
            }
        }
        assert(alt(p_markupdecl(), p_s())(a));
        lemma_star_append(alt(p_markupdecl(), p_s()), x.subrange(0, b[k - 1]), a);
        assert(x.subrange(0, b[k - 1]) + a =~= x.subrange(0, b[k]));
    }
}

/// The atoms of `a` then those of `c` are atoms of `a + c`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_atoms_cat(a: Seq<u32>, b1: Seq<int>, c: Seq<u32>, b2: Seq<int>) -> (bb: Seq<int>)
    requires
        atoms_ok(a, b1),
        atoms_ok(c, b2),
    ensures
        atoms_ok(a + c, bb),
        bb.len() == b1.len() + b2.len() - 1,
        forall|k: int| 0 <= k < b1.len() ==> bb[k] == b1[k],
        forall|j: int| 0 <= j < b2.len() ==> #[trigger] bb[b1.len() - 1 + j] == a.len() + b2[j],
{
    hide(p_markupdecl);
    lemma_atom(a, b1, 0);
    lemma_atom(c, b2, 0);
    let n1 = b1.len() as int;
    let al = a.len() as int;
    let bb = Seq::new((n1 + b2.len() - 1) as nat, |k: int| if k < n1 { b1[k] } else { al + b2[k - n1 + 1] });
    let x = a + c;
    assert forall|j: int| 0 <= j < b2.len() implies #[trigger] bb[n1 - 1 + j] == al + b2[j] by {
        if j == 0 {
            assert(bb[n1 - 1] == b1[n1 - 1]);
        }
    }
    reveal(atoms_ok);
    assert forall|k: int| #![trigger bb[k]] 0 <= k < bb.len() - 1 implies bb[k] < bb[k + 1] && (p_markupdecl()(
        x.subrange(bb[k], bb[k + 1]),
    ) || space_atom(x, bb[k], bb[k + 1])) by {
        if k + 1 < n1 {
            lemma_atom(a, b1, k);
            lemma_atom_bounds(a, b1, k + 1);
            lemma_atom_bounds(a, b1, k);
            assert(x.subrange(bb[k], bb[k + 1]) =~= a.subrange(b1[k], b1[k + 1]));
            if space_atom(a, b1[k], b1[k + 1]) {
                assert forall|q: int| bb[k] <= q < bb[k + 1] implies space()(#[trigger] x[q]) by {
                    assert(x[q] == a[q]);
                }
            }
        } else {
            let j = k - n1 + 1;
            lemma_atom(c, b2, j);
            lemma_atom_bounds(c, b2, j + 1);
            lemma_atom_bounds(c, b2, j);
            assert(bb[k] == al + b2[j]);
            assert(bb[k + 1] == al + b2[j + 1]);
            assert(x.subrange(bb[k], bb[k + 1]) =~= c.subrange(b2[j], b2[j + 1]));
            if space_atom(c, b2[j], b2[j + 1]) {
                assert forall|q: int| bb[k] <= q < bb[k + 1] implies space()(#[trigger] x[q]) by {
                    assert(x[q] == c[q - al]);
                }
            }
        }
    }
    assert(atoms_ok(x, bb));
    bb
}

// --- Declarations in `pre + o` -----------------------------------------------------------------------

/// A [72] `PEDecl` is not empty.
proof fn lemma_pdd_nonempty(d: Seq<u32>, n: Seq<u32>, def: Lang)
    requires
        pe_decl_def(n, def)(d),
    ensures
        d.len() > 0,
{
    reveal_strlit("<!ENTITY");
    let rest = cat(p_s(), cat(lit(str("%")), cat(p_s(), cat(lit(n), cat(p_s(), cat(pe_def_and(def), cat(opt(p_s()), lit(str(">")))))))));
    assert(d.subrange(0, d.len() as int) =~= d);
    let m = lemma_mid(lit(str("<!ENTITY")), rest, d, 0, d.len() as int);
}

/// A declaration at `i` in `pre` is one at `i` in `pre + o`.
pub proof fn lemma_decl_at_pre(pre: Seq<u32>, o: Seq<u32>, n: Seq<u32>, i: int, def: Lang)
    requires
        pe_decl_at(pre, n, i, def),
    ensures
        pe_decl_at(pre + o, n, i, def),
        i < pre.len(),
{
    let x = pre + o;
    let pl = pre.len() as int;
    let e = lemma_mid(pe_decl_def(n, def), any_text(), pre, i, pl);
    lemma_pdd_nonempty(pre.subrange(i, e), n, def);
    assert(x.subrange(0, i) =~= pre.subrange(0, i));
    let y = x.subrange(i, x.len() as int);
    assert(y.subrange(0, e - i) =~= pre.subrange(i, e));
    assert(any_text()(y.subrange(e - i, y.len() as int)));
}

/// A declaration at `j` in `o`, after `pre` that is atoms, is one at `pre.len() + j` in `pre + o`.
pub proof fn lemma_decl_at_post(pre: Seq<u32>, b1: Seq<int>, o: Seq<u32>, n: Seq<u32>, j: int, def: Lang)
    requires
        atoms_ok(pre, b1),
        pe_decl_at(o, n, j, def),
    ensures
        pe_decl_at(pre + o, n, pre.len() + j, def),
{
    let x = pre + o;
    let pl = pre.len() as int;
    lemma_atom(pre, b1, 0);
    lemma_atoms_star(pre, b1, b1.len() - 1);
    assert(pre.subrange(0, pl) =~= pre);
    lemma_star_concat(alt(p_markupdecl(), p_s()), pre, o.subrange(0, j));
    assert(x.subrange(0, pl + j) =~= pre + o.subrange(0, j));
    assert(x.subrange(pl + j, x.len() as int) =~= o.subrange(j, o.len() as int));
}

/// A declaration at `i` in `pre + o`, both atoms, is one in `pre` or one in `o`.
pub proof fn lemma_decl_at_cat(pre: Seq<u32>, b1: Seq<int>, o: Seq<u32>, b2: Seq<int>, n: Seq<u32>, i: int, def: Lang)
    requires
        atoms_ok(pre, b1),
        atoms_ok(o, b2),
        pe_decl_at(pre + o, n, i, def),
    ensures
        i < pre.len() ==> pe_decl_at(pre, n, i, def),
        i >= pre.len() ==> pe_decl_at(o, n, i - pre.len(), def),
{
    hide(p_markupdecl);
    hide(p_s);
    hide(pe_decl_def);
    let x = pre + o;
    let pl = pre.len() as int;
    let n1 = b1.len() as int;
    let bb = lemma_atoms_cat(pre, b1, o, b2);
    let e = lemma_mid(pe_decl_def(n, def), any_text(), x, i, x.len() as int);
    lemma_pdd_markupdecl(x.subrange(i, e), n, def);
    lemma_aligned(x, bb, i, e);
    let k = choose|k: int| 0 <= k && k + 1 < bb.len() && bb[k] == i && #[trigger] bb[k + 1] == e;
    lemma_atom(pre, b1, 0);
    lemma_atom(x, bb, k);
    if k + 1 < n1 {
        lemma_atom_bounds(pre, b1, k + 1);
        assert(bb[k + 1] == b1[k + 1]);
        assert(bb[k] == b1[k]);
        assert(i < e);
        assert(pre.subrange(0, i) =~= x.subrange(0, i));
        let y = pre.subrange(i, pl);
        assert(y.subrange(0, e - i) =~= x.subrange(i, e));
        assert(any_text()(y.subrange(e - i, y.len() as int)));
        assert(cat(pe_decl_def(n, def), any_text())(y));
    } else {
        let jj = k - n1 + 1;
        assert(bb[n1 - 1 + jj] == pl + b2[jj]);
        assert(i == pl + b2[jj]);
        lemma_atoms_star(o, b2, jj);
        assert(o.subrange(i - pl, o.len() as int) =~= x.subrange(i, x.len() as int));
        assert(pe_decl_at(o, n, i - pl, def));
    }
}

// --- The binding declaration in `pre + o` --------------------------------------------------------------

/// A declaration of `n` at `i` has a least one at or before it, which is `pe_first`.
pub proof fn lemma_least_decl(x: Seq<u32>, n: Seq<u32>, i: int) -> (m: int)
    requires
        pe_decl_at(x, n, i, p_pe_def()),
    ensures
        0 <= m <= i,
        pe_decl_at(x, n, m, p_pe_def()),
        forall|j: int| 0 <= j < m ==> !#[trigger] pe_decl_at(x, n, j, p_pe_def()),
        pe_first(x, n) == m,
    decreases i,
{
    if exists|j: int| 0 <= j < i && #[trigger] pe_decl_at(x, n, j, p_pe_def()) {
        let j = choose|j: int| 0 <= j < i && #[trigger] pe_decl_at(x, n, j, p_pe_def());
        lemma_least_decl(x, n, j)
    } else {
        assert(0 <= i) by {
            assert(pe_decl_at(x, n, i, p_pe_def()));
        }
        crate::interp::params::lemma_pe_first_is(x, n, i);
        i
    }
}

/// `pre` declares the parameter entity `n`.
pub open spec fn declares(pre: Seq<u32>, n: Seq<u32>) -> bool {
    exists|i: int| #[trigger] pe_decl_at(pre, n, i, p_pe_def())
}

/// In `pre + o`, both atoms, `n` binds as in `pre` when `pre` declares it, and as in `o` otherwise.
pub proof fn lemma_binds_cat(pre: Seq<u32>, b1: Seq<int>, o: Seq<u32>, b2: Seq<int>, n: Seq<u32>, def: Lang)
    requires
        atoms_ok(pre, b1),
        atoms_ok(o, b2),
    ensures
        declares(pre + o, n) == (declares(pre, n) || declares(o, n)),
        declares(pre, n) ==> pe_binds(pre + o, n, def) == pe_binds(pre, n, def),
        !declares(pre, n) ==> pe_binds(pre + o, n, def) == pe_binds(o, n, def),
{
    hide(pe_decl_at);
    let x = pre + o;
    let pl = pre.len() as int;
    let ppd = p_pe_def();
    if declares(x, n) {
        let i = choose|i: int| #[trigger] pe_decl_at(x, n, i, ppd);
        lemma_decl_at_cat(pre, b1, o, b2, n, i, ppd);
    }
    if declares(o, n) {
        let j = choose|j: int| #[trigger] pe_decl_at(o, n, j, ppd);
        lemma_decl_at_post(pre, b1, o, n, j, ppd);
    }
    if declares(pre, n) {
        let i0 = choose|i: int| #[trigger] pe_decl_at(pre, n, i, ppd);
        let p1 = lemma_least_decl(pre, n, i0);
        lemma_decl_at_pre(pre, o, n, p1, ppd);
        assert forall|j: int| 0 <= j < p1 implies !#[trigger] pe_decl_at(x, n, j, ppd) by {
            if pe_decl_at(x, n, j, ppd) {
                lemma_decl_at_cat(pre, b1, o, b2, n, j, ppd);
            }
        }
        crate::interp::params::lemma_pe_first_is(x, n, p1);
        if pe_decl_at(pre, n, p1, def) {
            lemma_decl_at_pre(pre, o, n, p1, def);
        }
        if pe_decl_at(x, n, p1, def) {
            lemma_decl_at_cat(pre, b1, o, b2, n, p1, def);
        }
    } else if declares(o, n) {
        let j0 = choose|j: int| #[trigger] pe_decl_at(o, n, j, ppd);
        let p2 = lemma_least_decl(o, n, j0);
        lemma_decl_at_post(pre, b1, o, n, p2, ppd);
        assert forall|j: int| 0 <= j < pl + p2 implies !#[trigger] pe_decl_at(x, n, j, ppd) by {
            if pe_decl_at(x, n, j, ppd) {
                lemma_decl_at_cat(pre, b1, o, b2, n, j, ppd);
                if j >= pl {
                    assert(0 <= j - pl < p2);
                }
            }
        }
        crate::interp::params::lemma_pe_first_is(x, n, pl + p2);
        if pe_decl_at(o, n, p2, def) {
            lemma_decl_at_post(pre, b1, o, n, p2, def);
        }
        if pe_decl_at(x, n, pl + p2, def) {
            lemma_decl_at_cat(pre, b1, o, b2, n, pl + p2, def);
        }
    }
}


// --- How a parameter entity resolves -----------------------------------------------------------------

/// How a reference to the parameter entity `n` reads after the declarations `pre`
/// (`params::read_item`): not declared, bound to an external entity (or a value without a
/// replacement text), or bound to an internal entity with replacement text `r`.
pub enum PeRes {
    Undeclared,
    External,
    Internal(Seq<u32>),
}

/// The resolution of `n` after `pre`.
pub open spec fn res(pre: Seq<u32>, n: Seq<u32>) -> PeRes {
    if !declares(pre, n) {
        PeRes::Undeclared
    } else if exists|r: Seq<u32>| #[trigger] pe_rt_of(pre, n, r) {
        PeRes::Internal(pe_rt(pre, n))
    } else {
        PeRes::External
    }
}

/// The internal resolution of `n` after `pre`: its replacement text when it is bound to an
/// internal entity. This is all that `params::read_item` asks of `pre`.
pub open spec fn ires(pre: Seq<u32>, n: Seq<u32>) -> Option<Seq<u32>> {
    match res(pre, n) {
        PeRes::Internal(r) => Some(r),
        _ => None,
    }
}

/// What `params::read_item` asks of `pre` about `n` is its internal resolution.
pub proof fn lemma_ires_of(pre: Seq<u32>, n: Seq<u32>)
    ensures
        (exists|r: Seq<u32>| #[trigger] pe_rt_of(pre, n, r)) == (ires(pre, n) is Some),
        (exists|r: Seq<u32>| #[trigger] pe_rt_of(pre, n, r)) ==> ires(pre, n) == Some(pe_rt(pre, n)),
{
    hide(pe_decl_at);
    hide(pe_first);
    hide(pe_rt);
    if exists|r: Seq<u32>| #[trigger] pe_rt_of(pre, n, r) {
        let r = choose|r: Seq<u32>| #[trigger] pe_rt_of(pre, n, r);
        assert(pe_binds(pre, n, def_rt(r)));
        assert(declares(pre, n));
    }
}

/// What `params::read_item` asks of `pre` about `n` is its resolution.
#[verifier::spinoff_prover]
pub proof fn lemma_res_reads(pre1: Seq<u32>, pre2: Seq<u32>, n: Seq<u32>)
    requires
        res(pre1, n) == res(pre2, n),
    ensures
        (exists|r: Seq<u32>| #[trigger] pe_rt_of(pre1, n, r)) == (exists|r: Seq<u32>| #[trigger] pe_rt_of(pre2, n, r)),
        (exists|r: Seq<u32>| #[trigger] pe_rt_of(pre1, n, r)) ==> pe_rt(pre1, n) == pe_rt(pre2, n),
{
    hide(pe_decl_at);
    hide(pe_first);
    hide(pe_rt);
    if exists|r: Seq<u32>| #[trigger] pe_rt_of(pre1, n, r) {
        let r = choose|r: Seq<u32>| #[trigger] pe_rt_of(pre1, n, r);
        assert(pe_binds(pre1, n, def_rt(r)));
        assert(declares(pre1, n));
    }
    if exists|r: Seq<u32>| #[trigger] pe_rt_of(pre2, n, r) {
        let r = choose|r: Seq<u32>| #[trigger] pe_rt_of(pre2, n, r);
        assert(pe_binds(pre2, n, def_rt(r)));
        assert(declares(pre2, n));
    }
}

/// The resolution of `n` after `pre + o`, both atoms, from its resolutions after `pre` and `o`.
#[verifier::spinoff_prover]
proof fn lemma_res_cat1(pre: Seq<u32>, b1: Seq<int>, o: Seq<u32>, b2: Seq<int>, n: Seq<u32>)
    requires
        atoms_ok(pre, b1),
        atoms_ok(o, b2),
    ensures
        res(pre + o, n) == if declares(pre, n) {
            res(pre, n)
        } else {
            res(o, n)
        },
{
    hide(pe_decl_at);
    hide(pe_first);
    hide(pe_rt);
    let x = pre + o;
    let y = if declares(pre, n) { pre } else { o };
    lemma_binds_cat(pre, b1, o, b2, n, p_pe_def());
    assert forall|r: Seq<u32>| #[trigger] pe_rt_of(x, n, r) == pe_rt_of(y, n, r) by {
        lemma_binds_cat(pre, b1, o, b2, n, def_rt(r));
    }
    if declares(pre, n) {
        assert(declares(x, n));
    } else {
        assert(declares(x, n) == declares(o, n));
    }
    if exists|r: Seq<u32>| #[trigger] pe_rt_of(x, n, r) {
        let r = choose|r: Seq<u32>| #[trigger] pe_rt_of(x, n, r);
        lemma_pe_rt_unique(x, n, r);
        assert(pe_rt_of(y, n, r));
        lemma_pe_rt_unique(y, n, r);
    }
    if exists|r: Seq<u32>| #[trigger] pe_rt_of(y, n, r) {
        let r = choose|r: Seq<u32>| #[trigger] pe_rt_of(y, n, r);
        assert(pe_rt_of(x, n, r));
    }
}

/// Two `pre`s where `n` resolves the same keep resolving it the same after the same `o`.
pub proof fn lemma_res_cat(pre1: Seq<u32>, b1: Seq<int>, pre2: Seq<u32>, b2: Seq<int>, o: Seq<u32>, b3: Seq<int>, n: Seq<u32>)
    requires
        atoms_ok(pre1, b1),
        atoms_ok(pre2, b2),
        atoms_ok(o, b3),
        res(pre1, n) == res(pre2, n),
    ensures
        res(pre1 + o, n) == res(pre2 + o, n),
{
    lemma_res_cat1(pre1, b1, o, b3, n);
    lemma_res_cat1(pre2, b2, o, b3, n);
    assert(declares(pre1, n) == declares(pre2, n));
}


// --- The reading emits atoms ------------------------------------------------------------------------

/// `o` splits into atoms.
pub open spec fn atoms(o: Seq<u32>) -> bool {
    exists|b: Seq<int>| #[trigger] atoms_ok(o, b)
}

pub proof fn lemma_atoms_empty()
    ensures
        atoms(Seq::empty()),
{
    reveal(atoms_ok);
    assert(atoms_ok(Seq::<u32>::empty(), seq![0int]));
}

/// One atom.
pub proof fn lemma_atoms_one(t: Seq<u32>)
    requires
        p_markupdecl()(t) || (t.len() > 0 && forall|q: int| 0 <= q < t.len() ==> space()(#[trigger] t[q])),
    ensures
        atoms(t),
{
    reveal(atoms_ok);
    if p_markupdecl()(t) {
        crate::interp::unique::lemma_markupdecl_lt(t);
    }
    assert(t.subrange(0, t.len() as int) =~= t);
    assert(atoms_ok(t, seq![0int, t.len() as int]));
}

/// Two outputs one after the other.
pub proof fn lemma_atoms_cat2(a: Seq<u32>, c: Seq<u32>)
    requires
        atoms(a),
        atoms(c),
    ensures
        atoms(a + c),
{
    let b1 = choose|b: Seq<int>| #[trigger] atoms_ok(a, b);
    let b2 = choose|b: Seq<int>| #[trigger] atoms_ok(c, b);
    let _bb = lemma_atoms_cat(a, b1, c, b2);
}

/// A space.
pub proof fn lemma_atoms_space()
    ensures
        atoms(str(" ")),
{
    reveal_strlit(" ");
    assert(str(" ") =~= seq![0x20u32]);
    lemma_atoms_one(seq![0x20u32]);
}

/// Reading an item emits atoms.
pub proof fn lemma_item_atoms(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, it: Seq<u32>)
    requires
        item()(it),
    ensures
        read_item(f, sa, pre, own, cut, stack, it) is Ok ==> atoms(read_item(f, sa, pre, own, cut, stack, it)->Ok_0),
    decreases f, it.len(), 0nat,
{
    hide(p_markupdecl);
    hide(pe_binds);
    hide(entity_or_attlist_decl);
    hide(wfc_pes_in_internal_subset);
    hide(atoms);
    lemma_atoms_empty();
    lemma_atoms_space();
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if sa && stack.len() == 0 && !pe_binds(own, n, p_pe_def()) {
        } else if exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if f > 0 && !stack.contains(n) && wfc_pes_in_internal_subset()(r) {
                lemma_text_atoms((f - 1) as nat, sa, pre + str(" "), own, cut, stack.push(n), r);
                match read_text((f - 1) as nat, sa, pre + str(" "), own, cut, stack.push(n), r) {
                    Read::Ok(o, c) => {
                        lemma_atoms_cat2(str(" "), o);
                        lemma_atoms_cat2(str(" ") + o, str(" "));
                    },
                    _ => {},
                }
            }
        }
    } else if cut && entity_or_attlist_decl()(it) {
    } else {
        if markupdecl_without_pe()(it) {
            lemma_markupdecl_without_pe(it);
        } else if p_s()(it) {
            lemma_plus_class(space(), it);
        } else {
            lemma_ref_name(it);
        }
        lemma_atoms_one(it);
    }
}

/// Reading a text emits atoms.
#[verifier::spinoff_prover]
pub proof fn lemma_text_atoms(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, t: Seq<u32>)
    ensures
        read_text(f, sa, pre, own, cut, stack, t) is Ok ==> atoms(read_text(f, sa, pre, own, cut, stack, t)->Ok_0),
    decreases f, t.len(), 1nat,
{
    hide(atoms);
    hide(read_item);
    hide(item);
    hide(item_split);
    hide(p_markupdecl);
    lemma_atoms_empty();
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        lemma_first_item_ok(t);
        let i = first_item(t);
        let it = t.subrange(0, i);
        let rest = t.subrange(i, t.len() as int);
        assert(t.subrange(0, t.len() as int) =~= t);
        lemma_text_step(f, sa, pre, own, cut, stack, t, 0, i);
        assert(item()(it)) by {
            reveal(item_split);
        }
        lemma_item_atoms(f, sa, pre, own, cut, stack, it);
        match read_item(f, sa, pre, own, cut, stack, it) {
            Read::Ok(o1, c1) => {
                lemma_text_atoms(f, sa, pre + o1, own_after(stack, own, it), c1, stack, rest);
                match read_text(f, sa, pre + o1, own_after(stack, own, it), c1, stack, rest) {
                    Read::Ok(o2, c2) => {
                        lemma_atoms_cat2(o1, o2);
                    },
                    _ => {},
                }
            },
            _ => {},
        }
    }
}


// --- The frame lemma -----------------------------------------------------------------------------------

/// Reading the item `it` from `pre1` (stack `st1`) and from `pre2` (stack `st2`) asks the same
/// questions with the same answers: both stacks are empty or neither is, and each parameter entity
/// it looks up resolves the same way and, when it is internal, is on both stacks or on neither,
/// down through the replacement texts it includes.
pub open spec fn frame_item(
    f: nat,
    sa: bool,
    pre1: Seq<u32>,
    pre2: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st1: Seq<Seq<u32>>,
    st2: Seq<Seq<u32>>,
    it: Seq<u32>,
) -> bool
    decreases f, it.len(), 0nat,
{
    &&& (st1.len() == 0) == (st2.len() == 0)
    &&& p_pe_reference()(it) && it.len() >= 2 ==> {
        let n = it.subrange(1, it.len() - 1);
        sa && st1.len() == 0 && !pe_binds(own, n, p_pe_def()) || {
            &&& ires(pre1, n) == ires(pre2, n)
            &&& (exists|r: Seq<u32>| #[trigger] pe_rt_of(pre1, n, r)) ==> st1.contains(n) == st2.contains(n)
            &&& (exists|r: Seq<u32>| #[trigger] pe_rt_of(pre1, n, r)) && f > 0 && !st1.contains(n)
                && wfc_pes_in_internal_subset()(pe_rt(pre1, n)) ==> frame_text(
                (f - 1) as nat,
                sa,
                pre1 + str(" "),
                pre2 + str(" "),
                own,
                cut,
                st1.push(n),
                st2.push(n),
                pe_rt(pre1, n),
            )
        }
    }
}

/// Reading the text `t` from `pre1` and from `pre2` asks the same questions with the same
/// answers, item by item, each item in the state the reading from `pre1` leaves.
pub open spec fn frame_text(
    f: nat,
    sa: bool,
    pre1: Seq<u32>,
    pre2: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st1: Seq<Seq<u32>>,
    st2: Seq<Seq<u32>>,
    t: Seq<u32>,
) -> bool
    decreases f, t.len(), 1nat,
{
    &&& (st1.len() == 0) == (st2.len() == 0)
    &&& t.len() > 0 && wfc_pes_in_internal_subset()(t) && 1 <= first_item(t) <= t.len() ==> {
        let i = first_item(t);
        let it = t.subrange(0, i);
        &&& frame_item(f, sa, pre1, pre2, own, cut, st1, st2, it)
        &&& match read_item(f, sa, pre1, own, cut, st1, it) {
            Read::Ok(o1, c1) => frame_text(f, sa, pre1 + o1, pre2 + o1, own_after(st1, own, it), c1, st1, st2, t.subrange(i, t.len() as int)),
            _ => true,
        }
    }
}

/// The resolution of every parameter entity after the two `pre`s with the same atoms appended.
proof fn lemma_res_cat_all(pre1: Seq<u32>, pre2: Seq<u32>, o: Seq<u32>, n: Seq<u32>)
    requires
        atoms(pre1),
        atoms(pre2),
        atoms(o),
        res(pre1, n) == res(pre2, n),
    ensures
        res(pre1 + o, n) == res(pre2 + o, n),
{
    let b1 = choose|b: Seq<int>| #[trigger] atoms_ok(pre1, b);
    let b2 = choose|b: Seq<int>| #[trigger] atoms_ok(pre2, b);
    let b3 = choose|b: Seq<int>| #[trigger] atoms_ok(o, b);
    lemma_res_cat(pre1, b1, pre2, b2, o, b3, n);
}

/// **The frame lemma.** Reading an item from two states that ask the same questions with the
/// same answers gives the same result.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_frame_item(
    f: nat,
    sa: bool,
    pre1: Seq<u32>,
    pre2: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st1: Seq<Seq<u32>>,
    st2: Seq<Seq<u32>>,
    it: Seq<u32>,
)
    requires
        atoms(pre1),
        atoms(pre2),
        frame_item(f, sa, pre1, pre2, own, cut, st1, st2, it),
    ensures
        read_item(f, sa, pre1, own, cut, st1, it) == read_item(f, sa, pre2, own, cut, st2, it),
    decreases f, it.len(), 0nat,
{
    hide(p_markupdecl);
    hide(pe_binds);
    hide(entity_or_attlist_decl);
    hide(wfc_pes_in_internal_subset);
    hide(atoms);
    hide(res);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if sa && st1.len() == 0 && !pe_binds(own, n, p_pe_def()) {
        } else {
            lemma_ires_of(pre1, n);
            lemma_ires_of(pre2, n);
            if exists|r: Seq<u32>| #[trigger] pe_rt_of(pre1, n, r) {
                let r = pe_rt(pre1, n);
                if f > 0 && !st1.contains(n) && wfc_pes_in_internal_subset()(r) {
                    lemma_atoms_space();
                    lemma_atoms_cat2(pre1, str(" "));
                    lemma_atoms_cat2(pre2, str(" "));
                    lemma_frame_text((f - 1) as nat, sa, pre1 + str(" "), pre2 + str(" "), own, cut, st1.push(n), st2.push(n), r);
                }
            }
        }
    }
}

/// **The frame lemma** for a text.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_frame_text(
    f: nat,
    sa: bool,
    pre1: Seq<u32>,
    pre2: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st1: Seq<Seq<u32>>,
    st2: Seq<Seq<u32>>,
    t: Seq<u32>,
)
    requires
        atoms(pre1),
        atoms(pre2),
        frame_text(f, sa, pre1, pre2, own, cut, st1, st2, t),
    ensures
        read_text(f, sa, pre1, own, cut, st1, t) == read_text(f, sa, pre2, own, cut, st2, t),
    decreases f, t.len(), 1nat,
{
    hide(atoms);
    hide(read_item);
    hide(item);
    hide(item_split);
    hide(p_markupdecl);

    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        lemma_first_item_ok(t);
        let i = first_item(t);
        let it = t.subrange(0, i);
        let rest = t.subrange(i, t.len() as int);
        assert(t.subrange(0, t.len() as int) =~= t);
        lemma_text_step(f, sa, pre1, own, cut, st1, t, 0, i);
        lemma_text_step(f, sa, pre2, own, cut, st2, t, 0, i);
        assert(item()(it)) by {
            reveal(item_split);
        }
        assert(1 <= first_item(t) <= t.len());
        reveal_with_fuel(frame_text, 1);
        assert(frame_item(f, sa, pre1, pre2, own, cut, st1, st2, it));
        lemma_frame_item(f, sa, pre1, pre2, own, cut, st1, st2, it);
        lemma_item_atoms(f, sa, pre1, own, cut, st1, it);
        match read_item(f, sa, pre1, own, cut, st1, it) {
            Read::Ok(o1, c1) => {
                lemma_atoms_cat2(pre1, o1);
                lemma_atoms_cat2(pre2, o1);
                assert(own_after(st1, own, it) == own_after(st2, own, it));
                lemma_frame_text(f, sa, pre1 + o1, pre2 + o1, own_after(st1, own, it), c1, st1, st2, rest);
            },
            _ => {},
        }
    }
}


// --- Readings without holes ------------------------------------------------------------------------------

/// Reading the item `it` from `pre` looks up no name of `avoid` and, when `strict`, meets no hole
/// (decision 0019: a reference to a parameter entity not declared yet, which reads as nothing),
/// down through the replacement texts it includes.
pub open spec fn clean_item(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    it: Seq<u32>,
    avoid: Set<Seq<u32>>,
    strict: bool,
) -> bool
    decreases f, it.len(), 0nat,
{
    p_pe_reference()(it) && it.len() >= 2 ==> {
        let n = it.subrange(1, it.len() - 1);
        sa && st.len() == 0 && !pe_binds(own, n, p_pe_def()) || {
            &&& strict ==> res(pre, n) != PeRes::Undeclared
            &&& !avoid.contains(n)
            &&& (exists|r: Seq<u32>| #[trigger] pe_rt_of(pre, n, r)) && f > 0 && !st.contains(n)
                && wfc_pes_in_internal_subset()(pe_rt(pre, n)) ==> clean_text(
                (f - 1) as nat,
                sa,
                pre + str(" "),
                own,
                cut,
                st.push(n),
                pe_rt(pre, n),
                avoid,
                strict,
            )
        }
    }
}

/// Reading the text `t` from `pre` looks up no name of `avoid` and, when `strict`, meets no hole.
pub open spec fn clean_text(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    t: Seq<u32>,
    avoid: Set<Seq<u32>>,
    strict: bool,
) -> bool
    decreases f, t.len(), 1nat,
{
    t.len() > 0 && wfc_pes_in_internal_subset()(t) && 1 <= first_item(t) <= t.len() ==> {
        let i = first_item(t);
        let it = t.subrange(0, i);
        &&& clean_item(f, sa, pre, own, cut, st, it, avoid, strict)
        &&& match read_item(f, sa, pre, own, cut, st, it) {
            Read::Ok(o1, c1) => clean_text(f, sa, pre + o1, own_after(st, own, it), c1, st, t.subrange(i, t.len() as int), avoid, strict),
            _ => true,
        }
    }
}

/// The stacks agree but for names of `avoid` on `st2`.
pub open spec fn stacks_ok(st1: Seq<Seq<u32>>, st2: Seq<Seq<u32>>, avoid: Set<Seq<u32>>) -> bool {
    &&& (st1.len() == 0) == (st2.len() == 0)
    &&& forall|n: Seq<u32>| #[trigger] st2.contains(n) ==> st1.contains(n) || avoid.contains(n)
}

/// Pushing the same name on both stacks keeps them agreeing.
proof fn lemma_stacks_push(st1: Seq<Seq<u32>>, st2: Seq<Seq<u32>>, avoid: Set<Seq<u32>>, n: Seq<u32>)
    requires
        stacks_ok(st1, st2, avoid),
    ensures
        stacks_ok(st1.push(n), st2.push(n), avoid),
{
    assert forall|m: Seq<u32>| #[trigger] st2.push(n).contains(m) implies st1.push(n).contains(m) || avoid.contains(m) by {
        if st2.contains(m) {
            let j = choose|j: int| 0 <= j < st2.len() && st2[j] == m;
            if st1.contains(m) {
                let k = choose|k: int| 0 <= k < st1.len() && st1[k] == m;
                assert(st1.push(n)[k] == m);
            }
        } else {
            let j = choose|j: int| 0 <= j < st2.push(n).len() && st2.push(n)[j] == m;
            if j < st2.len() {
                assert(st2[j] == m);
            }
            assert(m == n);
            assert(st1.push(n)[st1.len() as int] == n);
        }
    }
}

/// After a declaration of `n` in `p1`, `n` resolves the same way in `p1 + w`.
proof fn lemma_res_after(p1: Seq<u32>, w: Seq<u32>, n: Seq<u32>)
    requires
        atoms(p1),
        atoms(w),
        res(p1, n) != PeRes::Undeclared,
    ensures
        res(p1 + w, n) == res(p1, n),
{
    let b1 = choose|b: Seq<int>| #[trigger] atoms_ok(p1, b);
    let b2 = choose|b: Seq<int>| #[trigger] atoms_ok(w, b);
    lemma_res_cat1(p1, b1, w, b2, n);
}

/// **The cache lemma** for an item: a successful reading from `p1` with output `o` that meets no
/// hole and looks up no name of `avoid` reads the same from any `p2 = p1 + o + e`, with a stack
/// that has more names only from `avoid`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cache_item(
    f: nat,
    sa: bool,
    p1: Seq<u32>,
    p2: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st1: Seq<Seq<u32>>,
    st2: Seq<Seq<u32>>,
    it: Seq<u32>,
    avoid: Set<Seq<u32>>,
    e: Seq<u32>,
)
    requires
        atoms(p1),
        atoms(e),
        read_item(f, sa, p1, own, cut, st1, it) is Ok,
        p2 == p1 + read_item(f, sa, p1, own, cut, st1, it)->Ok_0 + e,
        clean_item(f, sa, p1, own, cut, st1, it, avoid, true),
        stacks_ok(st1, st2, avoid),
        item()(it),
    ensures
        frame_item(f, sa, p1, p2, own, cut, st1, st2, it),
    decreases f, it.len(), 0nat,
{
    hide(p_markupdecl);
    hide(pe_binds);
    hide(entity_or_attlist_decl);
    hide(wfc_pes_in_internal_subset);
    hide(atoms);
    hide(res);
    lemma_item_atoms(f, sa, p1, own, cut, st1, it);
    let o = read_item(f, sa, p1, own, cut, st1, it)->Ok_0;
    lemma_atoms_cat2(o, e);
    assert(p2 == p1 + (o + e));
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if sa && st1.len() == 0 && !pe_binds(own, n, p_pe_def()) {
        } else {
            lemma_res_after(p1, o + e, n);
            if exists|r: Seq<u32>| #[trigger] pe_rt_of(p1, n, r) {
                let r = pe_rt(p1, n);
                assert(f > 0 && !st1.contains(n) && wfc_pes_in_internal_subset()(r));
                assert(!st2.contains(n));
                let st1n = st1.push(n);
                let st2n = st2.push(n);
                lemma_stacks_push(st1, st2, avoid, n);
                let rd = read_text((f - 1) as nat, sa, p1 + str(" "), own, cut, st1n, r);
                assert(rd is Ok);
                let oi = rd->Ok_0;
                lemma_atoms_space();
                lemma_atoms_cat2(p1, str(" "));
                lemma_atoms_cat2(str(" "), e);
                lemma_atoms_cat2(str(" ") + e, str(" "));
                assert(o == str(" ") + oi + str(" "));
                assert(p2 + str(" ") =~= (p1 + str(" ")) + oi + (str(" ") + e + str(" ")));
                lemma_cache_text((f - 1) as nat, sa, p1 + str(" "), p2 + str(" "), own, cut, st1n, st2n, r, avoid, str(" ") + e + str(" "));
            }
        }
    }
}

/// **The cache lemma** for a text.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cache_text(
    f: nat,
    sa: bool,
    p1: Seq<u32>,
    p2: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st1: Seq<Seq<u32>>,
    st2: Seq<Seq<u32>>,
    t: Seq<u32>,
    avoid: Set<Seq<u32>>,
    e: Seq<u32>,
)
    requires
        atoms(p1),
        atoms(e),
        read_text(f, sa, p1, own, cut, st1, t) is Ok,
        p2 == p1 + read_text(f, sa, p1, own, cut, st1, t)->Ok_0 + e,
        clean_text(f, sa, p1, own, cut, st1, t, avoid, true),
        stacks_ok(st1, st2, avoid),
    ensures
        frame_text(f, sa, p1, p2, own, cut, st1, st2, t),
    decreases f, t.len(), 1nat,
{
    hide(atoms);
    hide(read_item);
    hide(item);
    hide(item_split);
    hide(p_markupdecl);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        lemma_first_item_ok(t);
        let i = first_item(t);
        let it = t.subrange(0, i);
        let rest = t.subrange(i, t.len() as int);
        assert(t.subrange(0, t.len() as int) =~= t);
        lemma_text_step(f, sa, p1, own, cut, st1, t, 0, i);
        assert(item()(it)) by {
            reveal(item_split);
        }
        assert(clean_item(f, sa, p1, own, cut, st1, it, avoid, true));
        lemma_item_atoms(f, sa, p1, own, cut, st1, it);
        let ri = read_item(f, sa, p1, own, cut, st1, it);
        assert(ri is Ok);
        let o1 = ri->Ok_0;
        let c1 = ri->Ok_1;
        let own2 = own_after(st1, own, it);
        let rr = read_text(f, sa, p1 + o1, own2, c1, st1, rest);
        assert(rr is Ok);
        let o2 = rr->Ok_0;
        lemma_text_atoms(f, sa, p1 + o1, own2, c1, st1, rest);
        lemma_atoms_cat2(o2, e);
        assert(p2 =~= p1 + o1 + (o2 + e));
        lemma_cache_item(f, sa, p1, p2, own, cut, st1, st2, it, avoid, o2 + e);
        lemma_atoms_cat2(p1, o1);
        lemma_atoms_cat2(e, o1);
        assert(p2 + o1 =~= (p1 + o1) + o2 + (e + o1));
        assert(own_after(st1, own, it) == own_after(st2, own, it));
        lemma_cache_text(f, sa, p1 + o1, p2 + o1, own2, c1, st1, st2, rest, avoid, e + o1);
        reveal_with_fuel(frame_text, 1);
    }
}


// --- Readings in the same declared set ---------------------------------------------------------------------

/// Two `pre`s in which every parameter entity resolves the same way.
pub open spec fn agree(p1: Seq<u32>, p2: Seq<u32>) -> bool {
    forall|n: Seq<u32>| #[trigger] res(p1, n) == res(p2, n)
}

/// Agreement survives appending the same atoms.
proof fn lemma_agree_cat(p1: Seq<u32>, p2: Seq<u32>, o: Seq<u32>)
    requires
        atoms(p1),
        atoms(p2),
        atoms(o),
        agree(p1, p2),
    ensures
        agree(p1 + o, p2 + o),
{
    assert forall|n: Seq<u32>| #[trigger] res(p1 + o, n) == res(p2 + o, n) by {
        lemma_res_cat_all(p1, p2, o, n);
    }
}

/// **The agreement lemma** for an item: a successful reading from `p1` that looks up no name of
/// `avoid` reads the same from any `p2` where every parameter entity resolves the same way, with
/// a stack that has more names only from `avoid`. Holes are allowed: they read as nothing in
/// both.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_agree_item(
    f: nat,
    sa: bool,
    p1: Seq<u32>,
    p2: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st1: Seq<Seq<u32>>,
    st2: Seq<Seq<u32>>,
    it: Seq<u32>,
    avoid: Set<Seq<u32>>,
)
    requires
        atoms(p1),
        atoms(p2),
        agree(p1, p2),
        read_item(f, sa, p1, own, cut, st1, it) is Ok,
        clean_item(f, sa, p1, own, cut, st1, it, avoid, false),
        stacks_ok(st1, st2, avoid),
    ensures
        frame_item(f, sa, p1, p2, own, cut, st1, st2, it),
    decreases f, it.len(), 0nat,
{
    hide(p_markupdecl);
    hide(pe_binds);
    hide(entity_or_attlist_decl);
    hide(wfc_pes_in_internal_subset);
    hide(atoms);
    hide(res);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if sa && st1.len() == 0 && !pe_binds(own, n, p_pe_def()) {
        } else {
            assert(res(p1, n) == res(p2, n));
            if exists|r: Seq<u32>| #[trigger] pe_rt_of(p1, n, r) {
                let r = pe_rt(p1, n);
                assert(f > 0 && !st1.contains(n) && wfc_pes_in_internal_subset()(r));
                assert(!st2.contains(n));
                lemma_stacks_push(st1, st2, avoid, n);
                lemma_atoms_space();
                lemma_atoms_cat2(p1, str(" "));
                lemma_atoms_cat2(p2, str(" "));
                lemma_agree_cat(p1, p2, str(" "));
                lemma_agree_text((f - 1) as nat, sa, p1 + str(" "), p2 + str(" "), own, cut, st1.push(n), st2.push(n), r, avoid);
            }
        }
    }
}

/// **The agreement lemma** for a text.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_agree_text(
    f: nat,
    sa: bool,
    p1: Seq<u32>,
    p2: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st1: Seq<Seq<u32>>,
    st2: Seq<Seq<u32>>,
    t: Seq<u32>,
    avoid: Set<Seq<u32>>,
)
    requires
        atoms(p1),
        atoms(p2),
        agree(p1, p2),
        read_text(f, sa, p1, own, cut, st1, t) is Ok,
        clean_text(f, sa, p1, own, cut, st1, t, avoid, false),
        stacks_ok(st1, st2, avoid),
    ensures
        frame_text(f, sa, p1, p2, own, cut, st1, st2, t),
    decreases f, t.len(), 1nat,
{
    hide(atoms);
    hide(read_item);
    hide(item);
    hide(item_split);
    hide(p_markupdecl);
    hide(agree);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        lemma_first_item_ok(t);
        let i = first_item(t);
        let it = t.subrange(0, i);
        let rest = t.subrange(i, t.len() as int);
        assert(t.subrange(0, t.len() as int) =~= t);
        lemma_text_step(f, sa, p1, own, cut, st1, t, 0, i);
        assert(item()(it)) by {
            reveal(item_split);
        }
        assert(clean_item(f, sa, p1, own, cut, st1, it, avoid, false));
        let ri = read_item(f, sa, p1, own, cut, st1, it);
        assert(ri is Ok);
        reveal(agree);
        lemma_agree_item(f, sa, p1, p2, own, cut, st1, st2, it, avoid);
        let o1 = ri->Ok_0;
        let c1 = ri->Ok_1;
        lemma_item_atoms(f, sa, p1, own, cut, st1, it);
        lemma_atoms_cat2(p1, o1);
        lemma_atoms_cat2(p2, o1);
        lemma_agree_cat(p1, p2, o1);
        assert(own_after(st1, own, it) == own_after(st2, own, it));
        lemma_agree_text(f, sa, p1 + o1, p2 + o1, own_after(st1, own, it), c1, st1, st2, rest, avoid);
        reveal_with_fuel(frame_text, 1);
    }
}



// --- Readings in the same internal bindings ----------------------------------------------------------------

/// Two `pre`s in which every parameter entity has the same internal resolution.
pub open spec fn int_agree(p1: Seq<u32>, p2: Seq<u32>) -> bool {
    forall|n: Seq<u32>| #[trigger] ires(p1, n) == ires(p2, n)
}

/// `p2` declares every parameter entity `p1` declares.
pub open spec fn dom_le(p1: Seq<u32>, p2: Seq<u32>) -> bool {
    forall|n: Seq<u32>| #[trigger] declares(p1, n) ==> declares(p2, n)
}

/// Appending `o` to `p` binds no parameter entity to an internal entity that was not already.
pub open spec fn keeps_int(p: Seq<u32>, o: Seq<u32>) -> bool {
    forall|n: Seq<u32>| #[trigger] ires(p + o, n) is Some ==> ires(p, n) is Some
}

/// The internal resolution and the declaring after `pre + o`, both atoms.
pub proof fn lemma_ires_cat(pre: Seq<u32>, o: Seq<u32>, n: Seq<u32>)
    requires
        atoms(pre),
        atoms(o),
    ensures
        ires(pre + o, n) == if declares(pre, n) {
            ires(pre, n)
        } else {
            ires(o, n)
        },
        declares(pre + o, n) == (declares(pre, n) || declares(o, n)),
        !declares(pre, n) ==> ires(pre, n) is None,
{
    let b1 = choose|b: Seq<int>| #[trigger] atoms_ok(pre, b);
    let b2 = choose|b: Seq<int>| #[trigger] atoms_ok(o, b);
    lemma_res_cat1(pre, b1, o, b2, n);
}

/// Internal agreement survives appending the same atoms, when they bind nothing new internally
/// after `p1`.
proof fn lemma_int_step(p1: Seq<u32>, p2: Seq<u32>, o: Seq<u32>)
    requires
        atoms(p1),
        atoms(p2),
        atoms(o),
        int_agree(p1, p2),
        dom_le(p1, p2),
        keeps_int(p1, o),
    ensures
        int_agree(p1 + o, p2 + o),
        dom_le(p1 + o, p2 + o),
{
    assert forall|n: Seq<u32>| #[trigger] ires(p1 + o, n) == ires(p2 + o, n) by {
        lemma_ires_cat(p1, o, n);
        lemma_ires_cat(p2, o, n);
        assert(ires(p1, n) == ires(p2, n));
        if !declares(p1, n) {
            assert(ires(p1 + o, n) is None);
        }
    }
    assert forall|n: Seq<u32>| #[trigger] declares(p1 + o, n) implies declares(p2 + o, n) by {
        lemma_ires_cat(p1, o, n);
        lemma_ires_cat(p2, o, n);
    }
}

/// Binding nothing new internally holds of each part of the output.
proof fn lemma_keeps_split(p: Seq<u32>, o1: Seq<u32>, o2: Seq<u32>)
    requires
        atoms(p),
        atoms(o1),
        atoms(o2),
        keeps_int(p, o1 + o2),
    ensures
        keeps_int(p, o1),
        keeps_int(p + o1, o2),
{
    lemma_atoms_cat2(p, o1);
    lemma_atoms_cat2(o1, o2);
    assert(p + (o1 + o2) =~= (p + o1) + o2);
    assert forall|n: Seq<u32>| #[trigger] ires(p + o1, n) is Some implies ires(p, n) is Some by {
        lemma_ires_cat(p + o1, o2, n);
        lemma_ires_cat(p, o1, n);
        assert(ires(p + (o1 + o2), n) is Some);
    }
    assert forall|n: Seq<u32>| #[trigger] ires((p + o1) + o2, n) is Some implies ires(p + o1, n) is Some by {
        assert(ires(p + (o1 + o2), n) is Some);
        lemma_ires_cat(p, o1, n);
    }
}

/// **The internal-agreement lemma** for an item: a successful reading from `p1` that looks up no
/// name of `avoid` and binds nothing new internally reads the same from any `p2` that declares at
/// least what `p1` does and has the same internal resolutions, with a stack that has more names
/// only from `avoid`. A parameter entity declared external in one and not at all in the other
/// reads as nothing in both.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_int_agree_item(
    f: nat,
    sa: bool,
    p1: Seq<u32>,
    p2: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st1: Seq<Seq<u32>>,
    st2: Seq<Seq<u32>>,
    it: Seq<u32>,
    avoid: Set<Seq<u32>>,
)
    requires
        atoms(p1),
        atoms(p2),
        int_agree(p1, p2),
        dom_le(p1, p2),
        read_item(f, sa, p1, own, cut, st1, it) is Ok,
        keeps_int(p1, read_item(f, sa, p1, own, cut, st1, it)->Ok_0),
        clean_item(f, sa, p1, own, cut, st1, it, avoid, false),
        stacks_ok(st1, st2, avoid),
    ensures
        frame_item(f, sa, p1, p2, own, cut, st1, st2, it),
    decreases f, it.len(), 0nat,
{
    hide(p_markupdecl);
    hide(pe_binds);
    hide(entity_or_attlist_decl);
    hide(wfc_pes_in_internal_subset);
    hide(atoms);
    hide(res);
    hide(int_agree);
    hide(dom_le);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if sa && st1.len() == 0 && !pe_binds(own, n, p_pe_def()) {
        } else {
            reveal(int_agree);
            assert(ires(p1, n) == ires(p2, n));
            if exists|r: Seq<u32>| #[trigger] pe_rt_of(p1, n, r) {
                let r = pe_rt(p1, n);
                assert(f > 0 && !st1.contains(n) && wfc_pes_in_internal_subset()(r));
                assert(!st2.contains(n));
                lemma_stacks_push(st1, st2, avoid, n);
                let st1n = st1.push(n);
                let rd = read_text((f - 1) as nat, sa, p1 + str(" "), own, cut, st1n, r);
                assert(rd is Ok);
                let oi = rd->Ok_0;
                lemma_atoms_space();
                lemma_atoms_cat2(p1, str(" "));
                lemma_atoms_cat2(p2, str(" "));
                lemma_text_atoms((f - 1) as nat, sa, p1 + str(" "), own, cut, st1n, r);
                lemma_atoms_cat2(oi, str(" "));
                let o = read_item(f, sa, p1, own, cut, st1, it)->Ok_0;
                assert(o == str(" ") + oi + str(" "));
                assert(o =~= str(" ") + (oi + str(" ")));
                lemma_keeps_split(p1, str(" "), oi + str(" "));
                lemma_keeps_split(p1 + str(" "), oi, str(" "));
                reveal(int_agree);
                reveal(dom_le);
                lemma_int_step(p1, p2, str(" "));
                lemma_int_agree_text((f - 1) as nat, sa, p1 + str(" "), p2 + str(" "), own, cut, st1n, st2.push(n), r, avoid);
            }
        }
    }
}

/// **The internal-agreement lemma** for a text.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_int_agree_text(
    f: nat,
    sa: bool,
    p1: Seq<u32>,
    p2: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st1: Seq<Seq<u32>>,
    st2: Seq<Seq<u32>>,
    t: Seq<u32>,
    avoid: Set<Seq<u32>>,
)
    requires
        atoms(p1),
        atoms(p2),
        int_agree(p1, p2),
        dom_le(p1, p2),
        read_text(f, sa, p1, own, cut, st1, t) is Ok,
        keeps_int(p1, read_text(f, sa, p1, own, cut, st1, t)->Ok_0),
        clean_text(f, sa, p1, own, cut, st1, t, avoid, false),
        stacks_ok(st1, st2, avoid),
    ensures
        frame_text(f, sa, p1, p2, own, cut, st1, st2, t),
    decreases f, t.len(), 1nat,
{
    hide(atoms);
    hide(read_item);
    hide(item);
    hide(item_split);
    hide(p_markupdecl);
    hide(int_agree);
    hide(dom_le);
    hide(keeps_int);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        lemma_first_item_ok(t);
        let i = first_item(t);
        let it = t.subrange(0, i);
        let rest = t.subrange(i, t.len() as int);
        assert(t.subrange(0, t.len() as int) =~= t);
        lemma_text_step(f, sa, p1, own, cut, st1, t, 0, i);
        assert(item()(it)) by {
            reveal(item_split);
        }
        assert(clean_item(f, sa, p1, own, cut, st1, it, avoid, false));
        let ri = read_item(f, sa, p1, own, cut, st1, it);
        assert(ri is Ok);
        let o1 = ri->Ok_0;
        let c1 = ri->Ok_1;
        let own2 = own_after(st1, own, it);
        let rr = read_text(f, sa, p1 + o1, own2, c1, st1, rest);
        assert(rr is Ok);
        let o2 = rr->Ok_0;
        lemma_item_atoms(f, sa, p1, own, cut, st1, it);
        lemma_text_atoms(f, sa, p1 + o1, own2, c1, st1, rest);
        assert(read_text(f, sa, p1, own, cut, st1, t)->Ok_0 == o1 + o2);
        reveal(keeps_int);
        lemma_keeps_split(p1, o1, o2);
        lemma_int_agree_item(f, sa, p1, p2, own, cut, st1, st2, it, avoid);
        lemma_atoms_cat2(p1, o1);
        lemma_atoms_cat2(p2, o1);
        reveal(int_agree);
        reveal(dom_le);
        lemma_int_step(p1, p2, o1);
        assert(own_after(st1, own, it) == own_after(st2, own, it));
        lemma_int_agree_text(f, sa, p1 + o1, p2 + o1, own2, c1, st1, st2, rest, avoid);
        reveal_with_fuel(frame_text, 1);
    }
}

// --- One item ------------------------------------------------------------------------------------------------

/// In a single [29] `markupdecl`, a declaration can only be the whole of it.
pub proof fn lemma_one_decl(d: Seq<u32>, n: Seq<u32>, i: int, def: Lang)
    requires
        p_markupdecl()(d),
        pe_decl_at(d, n, i, def),
    ensures
        i == 0,
        pe_decl_def(n, def)(d),
        crate::names::p_name_grammar()(n),
{
    hide(p_markupdecl);
    hide(pe_decl_def);
    crate::interp::unique::lemma_markupdecl_lt(d);
    let b = seq![0int, d.len() as int];
    reveal(atoms_ok);
    assert(d.subrange(0, d.len() as int) =~= d);
    assert(atoms_ok(d, b));
    let e = lemma_mid(pe_decl_def(n, def), any_text(), d, i, d.len() as int);
    lemma_pdd_markupdecl(d.subrange(i, e), n, def);
    lemma_aligned(d, b, i, e);
    let k = choose|k: int| 0 <= k && k + 1 < b.len() && b[k] == i && #[trigger] b[k + 1] == e;
    assert(k == 0);
}

/// A whole declaration of `n` is one at 0.
pub proof fn lemma_one_decl_at(d: Seq<u32>, n: Seq<u32>, def: Lang)
    requires
        crate::names::p_name_grammar()(n),
        pe_decl_def(n, def)(d),
    ensures
        pe_decl_at(d, n, 0, def),
{
    hide(pe_decl_def);
    assert(d.subrange(0, 0).len() == 0);
    assert(d.subrange(0, d.len() as int) =~= d);
    assert(any_text()(d.subrange(d.len() as int, d.len() as int)));
    assert(d.subrange(0, d.len() as int).subrange(0, d.len() as int) =~= d);
    assert(cat(pe_decl_def(n, def), any_text())(d.subrange(0, d.len() as int)));
}

/// How a single [29] `markupdecl` resolves a parameter entity: declared exactly when it is a
/// `PEDecl` of that name, and internal with replacement text `r` exactly when its value has it.
pub proof fn lemma_res_one(d: Seq<u32>, n: Seq<u32>)
    requires
        p_markupdecl()(d),
    ensures
        declares(d, n) == (crate::names::p_name_grammar()(n) && pe_decl_def(n, p_pe_def())(d)),
        forall|r: Seq<u32>| #[trigger] pe_rt_of(d, n, r) == (crate::names::p_name_grammar()(n) && pe_decl_def(n, def_rt(r))(d)),
        ires(d, n) is Some == exists|r: Seq<u32>| #[trigger] pe_rt_of(d, n, r),
        (exists|r: Seq<u32>| #[trigger] pe_rt_of(d, n, r)) ==> pe_rt_of(d, n, ires(d, n)->Some_0),
{
    hide(p_markupdecl);
    hide(pe_decl_def);
    hide(pe_first);
    if declares(d, n) {
        let i = choose|i: int| #[trigger] pe_decl_at(d, n, i, p_pe_def());
        lemma_one_decl(d, n, i, p_pe_def());
    }
    if crate::names::p_name_grammar()(n) && pe_decl_def(n, p_pe_def())(d) {
        lemma_one_decl_at(d, n, p_pe_def());
    }
    assert forall|r: Seq<u32>| #[trigger] pe_rt_of(d, n, r) == (crate::names::p_name_grammar()(n) && pe_decl_def(n, def_rt(r))(d)) by {
        if pe_rt_of(d, n, r) {
            lemma_one_decl(d, n, pe_first(d, n), def_rt(r));
        }
        if crate::names::p_name_grammar()(n) && pe_decl_def(n, def_rt(r))(d) {
            lemma_one_decl_at(d, n, def_rt(r));
            let ps = crate::interp::params::lemma_pdd_split(d, 0, n, def_rt(r));
            crate::interp::params::lemma_pdd_rebuild(d, 0, n, def_rt(r), p_pe_def(), ps);
            assert(d.subrange(0, 0).len() == 0);
            assert(pe_decl_at(d, n, 0, p_pe_def()));
            let m = lemma_least_decl(d, n, 0);
            assert(pe_first(d, n) == 0);
        }
    }
    lemma_ires_of(d, n);
    if exists|r: Seq<u32>| #[trigger] pe_rt_of(d, n, r) {
        let r = choose|r: Seq<u32>| #[trigger] pe_rt_of(d, n, r);
        lemma_pe_rt_unique(d, n, r);
    }
}

/// White space declares nothing.
pub proof fn lemma_spaces_declare_nothing(w: Seq<u32>, n: Seq<u32>)
    requires
        forall|q: int| 0 <= q < w.len() ==> space()(#[trigger] w[q]),
    ensures
        !declares(w, n),
        ires(w, n) is None,
{
    hide(pe_decl_def);
    if declares(w, n) {
        let i = choose|i: int| #[trigger] pe_decl_at(w, n, i, p_pe_def());
        let e = lemma_mid(pe_decl_def(n, p_pe_def()), any_text(), w, i, w.len() as int);
        lemma_pdd_markupdecl(w.subrange(i, e), n, p_pe_def());
        crate::interp::unique::lemma_markupdecl_lt(w.subrange(i, e));
        assert(w.subrange(i, e)[0] == w[i]);
    }
    lemma_ires_of(w, n);
}


// --- No cycle, with holes ------------------------------------------------------------------------------------

/// Every parameter entity internal after `now` is internal after `pre` too, with the same
/// replacement text: what a reading from `pre` sees of `now`.
pub open spec fn sees(pre: Seq<u32>, now: Seq<u32>) -> bool {
    forall|a: Seq<u32>| #[trigger] internal(now, a) ==> ires(pre, a) == ires(now, a)
}

/// What a reading sees of `now` it still sees after more output.
proof fn lemma_sees_cat(pre: Seq<u32>, o: Seq<u32>, now: Seq<u32>)
    requires
        atoms(pre),
        atoms(o),
        sees(pre, now),
    ensures
        sees(pre + o, now),
{
    assert forall|a: Seq<u32>| #[trigger] internal(now, a) implies ires(pre + o, a) == ires(now, a) by {
        lemma_ires_of(now, a);
        lemma_ires_cat(pre, o, a);
    }
}

/// A name a reading from `pre` looks up that is internal after `now` was followed, to the same text.
proof fn lemma_sees_internal(pre: Seq<u32>, now: Seq<u32>, a: Seq<u32>)
    requires
        sees(pre, now),
        internal(now, a),
    ensures
        internal(pre, a),
        pe_rt(pre, a) == pe_rt(now, a),
{
    lemma_ires_of(now, a);
    lemma_ires_of(pre, a);
}

/// The item that refers to `a`, with holes allowed (`lemma_no_chain_item`).
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_no_chain_gen_item(
    k: nat,
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    it: Seq<u32>,
    now: Seq<u32>,
    a: Seq<u32>,
)
    requires
        atoms(pre),
        p_pe_reference()(it),
        it.len() >= 2,
        it.subrange(1, it.len() - 1) == a,
        read_item(f, sa, pre, own, cut, st, it) is Ok,
        sees(pre, now),
        clean_item(f, sa, pre, own, cut, st, it, Set::empty(), false),
        internal(now, a),
        st.contains(a) || k > 0 && chain((k - 1) as nat, now, pe_rt(now, a), st),
    ensures
        false,
    decreases k, 0nat,
{
    hide(atoms);
    hide(p_markupdecl);
    hide(res);
    hide(chain);
    hide(entity_or_attlist_decl);
    hide(wfc_pes_in_internal_subset);
    hide(pe_binds);
    hide(refers);
    hide(sees);
    reveal(sees);
    lemma_sees_internal(pre, now, a);
    let r = pe_rt(pre, a);
    assert(f > 0 && !st.contains(a) && wfc_pes_in_internal_subset()(r));
    let st2 = st.push(a);
    assert(clean_text((f - 1) as nat, sa, pre + str(" "), own, cut, st2, r, Set::empty(), false));
    let rd = read_text((f - 1) as nat, sa, pre + str(" "), own, cut, st2, r);
    assert(rd is Ok);
    reveal(chain);
    let b = choose|b: Seq<u32>|
        #[trigger] refers(r, b) && internal(now, b) && (st.contains(b) || (k - 1) as nat > 0 && chain(((k - 1) as nat - 1) as nat, now, pe_rt(now, b), st));
    lemma_atoms_space();
    lemma_atoms_cat2(pre, str(" "));
    lemma_sees_cat(pre, str(" "), now);
    if st.contains(b) {
        let j = choose|j: int| 0 <= j < st.len() && st[j] == b;
        assert(st2[j] == b);
    } else {
        lemma_chain_push(((k - 1) as nat - 1) as nat, now, pe_rt(now, b), st, a);
    }
    lemma_no_chain_gen((k - 1) as nat, (f - 1) as nat, sa, pre + str(" "), own, cut, st2, r, now, b);
}

/// **No cycle, with holes.** A successful reading of `t` from `pre`, which sees `now`'s internal
/// entities as `now` does, meets no chain from `t` to a name on its stack (`lemma_no_chain`).
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_no_chain_gen(
    k: nat,
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    t: Seq<u32>,
    now: Seq<u32>,
    a: Seq<u32>,
)
    requires
        atoms(pre),
        read_text(f, sa, pre, own, cut, st, t) is Ok,
        sees(pre, now),
        clean_text(f, sa, pre, own, cut, st, t, Set::empty(), false),
        refers(t, a),
        internal(now, a),
        st.contains(a) || k > 0 && chain((k - 1) as nat, now, pe_rt(now, a), st),
    ensures
        false,
    decreases k, 1nat, t.len(),
{
    hide(atoms);
    hide(read_item);
    hide(item);
    hide(item_split);
    hide(p_markupdecl);
    hide(res);
    hide(pe_binds);
    hide(chain);
    hide(internal);
    hide(pe_rt);
    hide(sees);
    assert(t.len() > 0 && wfc_pes_in_internal_subset()(t));
    lemma_first_item_ok(t);
    let i = first_item(t);
    let it = t.subrange(0, i);
    let rest = t.subrange(i, t.len() as int);
    assert(t.subrange(0, t.len() as int) =~= t);
    lemma_text_step(f, sa, pre, own, cut, st, t, 0, i);
    assert(item()(it)) by {
        reveal(item_split);
    }
    let ri = read_item(f, sa, pre, own, cut, st, it);
    assert(ri is Ok);
    let o1 = ri->Ok_0;
    let c1 = ri->Ok_1;
    let own2 = own_after(st, own, it);
    let rr = read_text(f, sa, pre + o1, own2, c1, st, rest);
    assert(rr is Ok);
    lemma_item_atoms(f, sa, pre, own, cut, st, it);
    assert(1 <= first_item(t) <= t.len());
    reveal_with_fuel(clean_text, 1);
    assert(clean_item(f, sa, pre, own, cut, st, it, Set::empty(), false));
    if p_pe_reference()(it) && it.len() >= 2 && it.subrange(1, it.len() - 1) == a {
        lemma_no_chain_gen_item(k, f, sa, pre, own, cut, st, it, now, a);
    } else {
        assert(refers(rest, a));
        lemma_atoms_cat2(pre, o1);
        lemma_sees_cat(pre, o1, now);
        lemma_no_chain_gen(k, f, sa, pre + o1, own2, c1, st, rest, now, a);
    }
}

/// **Stacks, with holes.** A successful reading from `pre`, which sees `now`'s internal entities
/// as `now` does, looks up no name whose replacement text leads back to its stack, so it meets the
/// condition of the agreement lemmas for every stack of such names (`lemma_clean_avoid_item`).
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_clean_avoid_gen_item(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    it: Seq<u32>,
    now: Seq<u32>,
    avoid: Set<Seq<u32>>,
)
    requires
        atoms(pre),
        item()(it),
        read_item(f, sa, pre, own, cut, st, it) is Ok,
        sees(pre, now),
        clean_item(f, sa, pre, own, cut, st, it, Set::empty(), false),
        leads(now, avoid, st),
    ensures
        clean_item(f, sa, pre, own, cut, st, it, avoid, false),
    decreases f, it.len(), 0nat,
{
    hide(atoms);
    hide(p_markupdecl);
    hide(res);
    hide(chain);
    hide(entity_or_attlist_decl);
    hide(wfc_pes_in_internal_subset);
    hide(pe_binds);
    hide(refers);
    hide(leads);
    hide(sees);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if sa && st.len() == 0 && !pe_binds(own, n, p_pe_def()) {
        } else {
            if avoid.contains(n) {
                reveal(leads);
                reveal(sees);
                lemma_sees_internal(pre, now, n);
            }
            if internal(pre, n) {
                let r = pe_rt(pre, n);
                assert(f > 0 && !st.contains(n) && wfc_pes_in_internal_subset()(r));
                let st2 = st.push(n);
                assert(clean_text((f - 1) as nat, sa, pre + str(" "), own, cut, st2, r, Set::empty(), false));
                let rd = read_text((f - 1) as nat, sa, pre + str(" "), own, cut, st2, r);
                assert(rd is Ok);
                lemma_atoms_space();
                lemma_atoms_cat2(pre, str(" "));
                lemma_sees_cat(pre, str(" "), now);
                if avoid.contains(n) {
                    reveal(leads);
                    reveal(sees);
                    lemma_sees_internal(pre, now, n);
                    let k = choose|k: nat| chain(k, now, pe_rt(now, n), st);
                    reveal(chain);
                    let b = choose|b: Seq<u32>|
                        #[trigger] refers(r, b) && internal(now, b) && (st.contains(b) || k > 0 && chain((k - 1) as nat, now, pe_rt(now, b), st));
                    if st.contains(b) {
                        let j = choose|j: int| 0 <= j < st.len() && st[j] == b;
                        assert(st2[j] == b);
                    } else {
                        lemma_chain_push((k - 1) as nat, now, pe_rt(now, b), st, n);
                    }
                    lemma_no_chain_gen(k, (f - 1) as nat, sa, pre + str(" "), own, cut, st2, r, now, b);
                }
                lemma_leads_push(now, avoid, st, n);
                lemma_clean_avoid_gen_text((f - 1) as nat, sa, pre + str(" "), own, cut, st2, r, now, avoid);
            }
        }
    }
}

/// **Stacks, with holes**, for a text.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_clean_avoid_gen_text(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    t: Seq<u32>,
    now: Seq<u32>,
    avoid: Set<Seq<u32>>,
)
    requires
        atoms(pre),
        read_text(f, sa, pre, own, cut, st, t) is Ok,
        sees(pre, now),
        clean_text(f, sa, pre, own, cut, st, t, Set::empty(), false),
        leads(now, avoid, st),
    ensures
        clean_text(f, sa, pre, own, cut, st, t, avoid, false),
    decreases f, t.len(), 1nat,
{
    hide(atoms);
    hide(read_item);
    hide(item);
    hide(item_split);
    hide(p_markupdecl);
    hide(res);
    hide(pe_binds);
    hide(chain);
    hide(leads);
    hide(sees);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        lemma_first_item_ok(t);
        let i = first_item(t);
        let it = t.subrange(0, i);
        let rest = t.subrange(i, t.len() as int);
        assert(t.subrange(0, t.len() as int) =~= t);
        lemma_text_step(f, sa, pre, own, cut, st, t, 0, i);
        assert(item()(it)) by {
            reveal(item_split);
        }
        reveal_with_fuel(clean_text, 1);
        assert(clean_item(f, sa, pre, own, cut, st, it, Set::empty(), false));
        let ri = read_item(f, sa, pre, own, cut, st, it);
        assert(ri is Ok);
        let o1 = ri->Ok_0;
        let c1 = ri->Ok_1;
        let own2 = own_after(st, own, it);
        let rr = read_text(f, sa, pre + o1, own2, c1, st, rest);
        assert(rr is Ok);
        lemma_item_atoms(f, sa, pre, own, cut, st, it);
        lemma_clean_avoid_gen_item(f, sa, pre, own, cut, st, it, now, avoid);
        lemma_atoms_cat2(pre, o1);
        lemma_sees_cat(pre, o1, now);
        lemma_clean_avoid_gen_text(f, sa, pre + o1, own2, c1, st, rest, now, avoid);
    }
}


/// Two fuels that both suffice read an item the same.
pub proof fn lemma_fuel_free_item(f: nat, g: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, st: Seq<Seq<u32>>, it: Seq<u32>)
    requires
        !(read_item(f, sa, pre, own, cut, st, it) is Fuel),
        !(read_item(g, sa, pre, own, cut, st, it) is Fuel),
    ensures
        read_item(f, sa, pre, own, cut, st, it) == read_item(g, sa, pre, own, cut, st, it),
{
    if f <= g {
        crate::interp::params::lemma_mono_item(f, g, sa, pre, own, cut, st, it);
    } else {
        crate::interp::params::lemma_mono_item(g, f, sa, pre, own, cut, st, it);
    }
}

/// Looking up no name of `avoid` (and, when `strict`, meeting no hole) does not depend on the
/// fuel, when both fuels suffice.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_clean_fuel_item(
    f: nat,
    g: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    it: Seq<u32>,
    avoid: Set<Seq<u32>>,
    strict: bool,
)
    requires
        !(read_item(f, sa, pre, own, cut, st, it) is Fuel),
        !(read_item(g, sa, pre, own, cut, st, it) is Fuel),
        clean_item(f, sa, pre, own, cut, st, it, avoid, strict),
    ensures
        clean_item(g, sa, pre, own, cut, st, it, avoid, strict),
    decreases f, it.len(), 0nat,
{
    hide(p_markupdecl);
    hide(pe_binds);
    hide(entity_or_attlist_decl);
    hide(wfc_pes_in_internal_subset);
    hide(res);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if sa && st.len() == 0 && !pe_binds(own, n, p_pe_def()) {
        } else if exists|r: Seq<u32>| #[trigger] pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if !st.contains(n) && wfc_pes_in_internal_subset()(r) {
                assert(f > 0 && g > 0);
                lemma_clean_fuel_text((f - 1) as nat, (g - 1) as nat, sa, pre + str(" "), own, cut, st.push(n), r, avoid, strict);
            }
        }
    }
}

/// Clean readings do not depend on the fuel, for a text.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_clean_fuel_text(
    f: nat,
    g: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    t: Seq<u32>,
    avoid: Set<Seq<u32>>,
    strict: bool,
)
    requires
        !(read_text(f, sa, pre, own, cut, st, t) is Fuel),
        !(read_text(g, sa, pre, own, cut, st, t) is Fuel),
        clean_text(f, sa, pre, own, cut, st, t, avoid, strict),
    ensures
        clean_text(g, sa, pre, own, cut, st, t, avoid, strict),
    decreases f, t.len(), 1nat,
{
    hide(read_item);
    hide(item);
    hide(item_split);
    hide(p_markupdecl);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        lemma_first_item_ok(t);
        let i = first_item(t);
        let it = t.subrange(0, i);
        let rest = t.subrange(i, t.len() as int);
        assert(t.subrange(0, t.len() as int) =~= t);
        lemma_text_step(f, sa, pre, own, cut, st, t, 0, i);
        lemma_text_step(g, sa, pre, own, cut, st, t, 0, i);
        reveal_with_fuel(clean_text, 1);
        assert(!(read_item(f, sa, pre, own, cut, st, it) is Fuel));
        assert(!(read_item(g, sa, pre, own, cut, st, it) is Fuel));
        lemma_fuel_free_item(f, g, sa, pre, own, cut, st, it);
        lemma_clean_fuel_item(f, g, sa, pre, own, cut, st, it, avoid, strict);
        match read_item(f, sa, pre, own, cut, st, it) {
            Read::Ok(o1, c1) => {
                lemma_clean_fuel_text(f, g, sa, pre + o1, own_after(st, own, it), c1, st, rest, avoid, strict);
            },
            _ => {},
        }
    }
}


// --- Cleanness along a frame -----------------------------------------------------------------------------------

/// Declaring at least as much survives appending the same atoms.
pub proof fn lemma_dom_le_cat(p1: Seq<u32>, p2: Seq<u32>, o: Seq<u32>)
    requires
        atoms(p1),
        atoms(p2),
        atoms(o),
        dom_le(p1, p2),
    ensures
        dom_le(p1 + o, p2 + o),
{
    assert forall|n: Seq<u32>| #[trigger] declares(p1 + o, n) implies declares(p2 + o, n) by {
        lemma_ires_cat(p1, o, n);
        lemma_ires_cat(p2, o, n);
    }
}

/// Looking up no name of the empty set, holes allowed, always holds.
pub proof fn lemma_clean_empty_item(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, st: Seq<Seq<u32>>, it: Seq<u32>)
    ensures
        clean_item(f, sa, pre, own, cut, st, it, Set::empty(), false),
    decreases f, it.len(), 0nat,
{
    hide(p_markupdecl);
    hide(pe_binds);
    hide(wfc_pes_in_internal_subset);
    hide(res);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if (exists|r: Seq<u32>| #[trigger] pe_rt_of(pre, n, r)) && f > 0 && !st.contains(n) {
            lemma_clean_empty_text((f - 1) as nat, sa, pre + str(" "), own, cut, st.push(n), pe_rt(pre, n));
        }
    }
}

/// Looking up no name of the empty set, holes allowed, always holds, for a text.
pub proof fn lemma_clean_empty_text(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, st: Seq<Seq<u32>>, t: Seq<u32>)
    ensures
        clean_text(f, sa, pre, own, cut, st, t, Set::empty(), false),
    decreases f, t.len(), 1nat,
{
    hide(read_item);
    hide(item);
    hide(item_split);
    hide(p_markupdecl);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        lemma_first_item_ok(t);
        let i = first_item(t);
        let it = t.subrange(0, i);
        lemma_clean_empty_item(f, sa, pre, own, cut, st, it);
        match read_item(f, sa, pre, own, cut, st, it) {
            Read::Ok(o1, c1) => {
                lemma_clean_empty_text(f, sa, pre + o1, own_after(st, own, it), c1, st, t.subrange(i, t.len() as int));
            },
            _ => {},
        }
        reveal_with_fuel(clean_text, 1);
    }
}

/// A reading that looks up no name of `avoid` (and meets no hole, when `strict`) from `p1` does so
/// from any `p2` that asks the same questions with the same answers (`frame_item`) and declares at
/// least what `p1` does.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_clean_frame_item(
    f: nat,
    sa: bool,
    p1: Seq<u32>,
    p2: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st1: Seq<Seq<u32>>,
    st2: Seq<Seq<u32>>,
    it: Seq<u32>,
    avoid: Set<Seq<u32>>,
    strict: bool,
)
    requires
        atoms(p1),
        atoms(p2),
        dom_le(p1, p2),
        frame_item(f, sa, p1, p2, own, cut, st1, st2, it),
        clean_item(f, sa, p1, own, cut, st1, it, avoid, strict),
    ensures
        clean_item(f, sa, p2, own, cut, st2, it, avoid, strict),
    decreases f, it.len(), 0nat,
{
    hide(p_markupdecl);
    hide(pe_binds);
    hide(entity_or_attlist_decl);
    hide(wfc_pes_in_internal_subset);
    hide(atoms);
    hide(res);
    hide(dom_le);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if sa && st1.len() == 0 && !pe_binds(own, n, p_pe_def()) {
        } else {
            lemma_ires_of(p1, n);
            lemma_ires_of(p2, n);
            if strict {
                reveal(res);
                reveal(dom_le);
                assert(declares(p1, n));
            }
            if exists|r: Seq<u32>| #[trigger] pe_rt_of(p1, n, r) {
                let r = pe_rt(p1, n);
                if f > 0 && !st1.contains(n) && wfc_pes_in_internal_subset()(r) {
                    lemma_atoms_space();
                    lemma_atoms_cat2(p1, str(" "));
                    lemma_atoms_cat2(p2, str(" "));
                    lemma_dom_le_cat(p1, p2, str(" "));
                    lemma_clean_frame_text((f - 1) as nat, sa, p1 + str(" "), p2 + str(" "), own, cut, st1.push(n), st2.push(n), r, avoid, strict);
                }
            }
        }
    }
}

/// Cleanness along a frame, for a text.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_clean_frame_text(
    f: nat,
    sa: bool,
    p1: Seq<u32>,
    p2: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st1: Seq<Seq<u32>>,
    st2: Seq<Seq<u32>>,
    t: Seq<u32>,
    avoid: Set<Seq<u32>>,
    strict: bool,
)
    requires
        atoms(p1),
        atoms(p2),
        dom_le(p1, p2),
        frame_text(f, sa, p1, p2, own, cut, st1, st2, t),
        clean_text(f, sa, p1, own, cut, st1, t, avoid, strict),
    ensures
        clean_text(f, sa, p2, own, cut, st2, t, avoid, strict),
    decreases f, t.len(), 1nat,
{
    hide(atoms);
    hide(read_item);
    hide(item);
    hide(item_split);
    hide(p_markupdecl);
    hide(dom_le);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        lemma_first_item_ok(t);
        let i = first_item(t);
        let it = t.subrange(0, i);
        let rest = t.subrange(i, t.len() as int);
        assert(item()(it)) by {
            reveal(item_split);
        }
        reveal_with_fuel(frame_text, 1);
        reveal_with_fuel(clean_text, 1);
        assert(frame_item(f, sa, p1, p2, own, cut, st1, st2, it));
        lemma_frame_item(f, sa, p1, p2, own, cut, st1, st2, it);
        lemma_clean_frame_item(f, sa, p1, p2, own, cut, st1, st2, it, avoid, strict);
        lemma_item_atoms(f, sa, p1, own, cut, st1, it);
        match read_item(f, sa, p1, own, cut, st1, it) {
            Read::Ok(o1, c1) => {
                lemma_atoms_cat2(p1, o1);
                lemma_atoms_cat2(p2, o1);
                lemma_dom_le_cat(p1, p2, o1);
                assert(own_after(st1, own, it) == own_after(st2, own, it));
                lemma_clean_frame_text(f, sa, p1 + o1, p2 + o1, own_after(st1, own, it), c1, st1, st2, rest, avoid, strict);
            },
            _ => {},
        }
    }
}

// --- Fuel and the internal subset's own declarations -----------------------------------------------------

/// Two fuels that both suffice give the same reading.
pub proof fn lemma_fuel_free(f: nat, g: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, st: Seq<Seq<u32>>, t: Seq<u32>)
    requires
        !(read_text(f, sa, pre, own, cut, st, t) is Fuel),
        !(read_text(g, sa, pre, own, cut, st, t) is Fuel),
    ensures
        read_text(f, sa, pre, own, cut, st, t) == read_text(g, sa, pre, own, cut, st, t),
{
    if f <= g {
        lemma_mono_text(f, g, sa, pre, own, cut, st, t);
    } else {
        lemma_mono_text(g, f, sa, pre, own, cut, st, t);
    }
}

/// Inside a parameter entity (a non-empty stack), the reading of an item does not depend on the
/// internal subset's own declarations: WFC Entity Declared applies only at the top level.
pub proof fn lemma_own_item(f: nat, sa: bool, pre: Seq<u32>, own1: Seq<u32>, own2: Seq<u32>, cut: bool, st: Seq<Seq<u32>>, it: Seq<u32>)
    requires
        st.len() > 0,
    ensures
        read_item(f, sa, pre, own1, cut, st, it) == read_item(f, sa, pre, own2, cut, st, it),
    decreases f, it.len(), 0nat,
{
    hide(p_markupdecl);
    hide(pe_binds);
    hide(entity_or_attlist_decl);
    hide(wfc_pes_in_internal_subset);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if exists|r: Seq<u32>| #[trigger] pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if f > 0 && !st.contains(n) && wfc_pes_in_internal_subset()(r) {
                lemma_own_text((f - 1) as nat, sa, pre + str(" "), own1, own2, cut, st.push(n), r);
            }
        }
    }
}

/// Inside a parameter entity, the reading of a text does not depend on the internal subset's own
/// declarations.
#[verifier::spinoff_prover]
pub proof fn lemma_own_text(f: nat, sa: bool, pre: Seq<u32>, own1: Seq<u32>, own2: Seq<u32>, cut: bool, st: Seq<Seq<u32>>, t: Seq<u32>)
    requires
        st.len() > 0,
    ensures
        read_text(f, sa, pre, own1, cut, st, t) == read_text(f, sa, pre, own2, cut, st, t),
    decreases f, t.len(), 1nat,
{
    hide(read_item);
    hide(item);
    hide(item_split);
    hide(p_markupdecl);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        lemma_first_item_ok(t);
        let i = first_item(t);
        let it = t.subrange(0, i);
        let rest = t.subrange(i, t.len() as int);
        assert(t.subrange(0, t.len() as int) =~= t);
        lemma_text_step(f, sa, pre, own1, cut, st, t, 0, i);
        lemma_text_step(f, sa, pre, own2, cut, st, t, 0, i);
        lemma_own_item(f, sa, pre, own1, own2, cut, st, it);
        match read_item(f, sa, pre, own1, cut, st, it) {
            Read::Ok(o1, c1) => {
                assert(own_after(st, own1, it) == own1);
                assert(own_after(st, own2, it) == own2);
                lemma_own_text(f, sa, pre + o1, own1, own2, c1, st, rest);
            },
            _ => {},
        }
    }
}


// --- No cycle through a cached reading ---------------------------------------------------------------------

/// One of the items of `t` ([28b], split as `params::read_text` splits it) is a reference to `a`.
pub open spec fn refers(t: Seq<u32>, a: Seq<u32>) -> bool
    decreases t.len(),
{
    if t.len() == 0 || !wfc_pes_in_internal_subset()(t) {
        false
    } else {
        let i = first_item(t);
        if !(1 <= i <= t.len()) {
            false
        } else {
            let it = t.subrange(0, i);
            (p_pe_reference()(it) && it.len() >= 2 && it.subrange(1, it.len() - 1) == a) || refers(t.subrange(i, t.len() as int), a)
        }
    }
}

/// `n` is an internal parameter entity after `now`.
pub open spec fn internal(now: Seq<u32>, n: Seq<u32>) -> bool {
    exists|r: Seq<u32>| #[trigger] pe_rt_of(now, n, r)
}

/// After `now`, the text `t` leads to a name on `st` through at most `k` replacement texts: an item
/// of `t` refers to an internal parameter entity that is on `st` or whose replacement text leads there.
pub open spec fn chain(k: nat, now: Seq<u32>, t: Seq<u32>, st: Seq<Seq<u32>>) -> bool
    decreases k,
{
    exists|a: Seq<u32>|
        #[trigger] refers(t, a) && internal(now, a) && (st.contains(a) || k > 0 && chain((k - 1) as nat, now, pe_rt(now, a), st))
}

/// A chain is still one with more names on the stack.
pub proof fn lemma_chain_push(k: nat, now: Seq<u32>, t: Seq<u32>, st: Seq<Seq<u32>>, n: Seq<u32>)
    requires
        chain(k, now, t, st),
    ensures
        chain(k, now, t, st.push(n)),
    decreases k,
{
    let a = choose|a: Seq<u32>|
        #[trigger] refers(t, a) && internal(now, a) && (st.contains(a) || k > 0 && chain((k - 1) as nat, now, pe_rt(now, a), st));
    if st.contains(a) {
        let j = choose|j: int| 0 <= j < st.len() && st[j] == a;
        assert(st.push(n)[j] == a);
    } else {
        lemma_chain_push((k - 1) as nat, now, pe_rt(now, a), st, n);
    }
}

/// The item that refers to `a`: reading it includes `a`'s replacement text, where the chain goes on.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_no_chain_item(
    k: nat,
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    it: Seq<u32>,
    now: Seq<u32>,
    e: Seq<u32>,
    a: Seq<u32>,
)
    requires
        atoms(pre),
        atoms(e),
        p_pe_reference()(it),
        it.len() >= 2,
        it.subrange(1, it.len() - 1) == a,
        read_item(f, sa, pre, own, cut, st, it) is Ok,
        now == pre + read_item(f, sa, pre, own, cut, st, it)->Ok_0 + e,
        clean_item(f, sa, pre, own, cut, st, it, Set::empty(), true),
        internal(now, a),
        st.contains(a) || k > 0 && chain((k - 1) as nat, now, pe_rt(now, a), st),
    ensures
        false,
    decreases k, 0nat,
{
    hide(atoms);
    hide(p_markupdecl);
    hide(res);
    hide(chain);
    hide(entity_or_attlist_decl);
    hide(wfc_pes_in_internal_subset);
    hide(pe_binds);
    hide(refers);
    let o1 = read_item(f, sa, pre, own, cut, st, it)->Ok_0;
    lemma_item_atoms(f, sa, pre, own, cut, st, it);
    lemma_atoms_cat2(o1, e);
    assert(now == pre + (o1 + e));
    assert(res(pre, a) != PeRes::Undeclared);
    lemma_res_after(pre, o1 + e, a);
    lemma_res_reads(pre, now, a);
    reveal(res);
    assert(internal(pre, a));
    let r = pe_rt(pre, a);
    assert(pe_rt(now, a) == r);
    assert(f > 0 && !st.contains(a) && wfc_pes_in_internal_subset()(r));
    let st2 = st.push(a);
    assert(clean_text((f - 1) as nat, sa, pre + str(" "), own, cut, st2, r, Set::empty(), true));
    let rd = read_text((f - 1) as nat, sa, pre + str(" "), own, cut, st2, r);
    assert(rd is Ok);
    let oi = rd->Ok_0;
    assert(o1 == str(" ") + oi + str(" "));
    reveal(chain);
    let b = choose|b: Seq<u32>|
        #[trigger] refers(r, b) && internal(now, b) && (st.contains(b) || (k - 1) as nat > 0 && chain(((k - 1) as nat - 1) as nat, now, pe_rt(now, b), st));
    lemma_atoms_space();
    lemma_atoms_cat2(pre, str(" "));
    lemma_atoms_cat2(str(" "), e);
    assert(now =~= (pre + str(" ")) + oi + (str(" ") + e));
    if st.contains(b) {
        let j = choose|j: int| 0 <= j < st.len() && st[j] == b;
        assert(st2[j] == b);
    } else {
        lemma_chain_push(((k - 1) as nat - 1) as nat, now, pe_rt(now, b), st, a);
    }
    lemma_no_chain((k - 1) as nat, (f - 1) as nat, sa, pre + str(" "), own, cut, st2, r, now, str(" ") + e, b);
}

/// **No cycle.** A successful reading of `t` without holes, inside the declarations `now` it is a
/// prefix of, meets no chain from `t` to a name on its stack: following the chain, it would have
/// included an entity already on the stack (WFC No Recursion).
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_no_chain(
    k: nat,
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    t: Seq<u32>,
    now: Seq<u32>,
    e: Seq<u32>,
    a: Seq<u32>,
)
    requires
        atoms(pre),
        atoms(e),
        read_text(f, sa, pre, own, cut, st, t) is Ok,
        now == pre + read_text(f, sa, pre, own, cut, st, t)->Ok_0 + e,
        clean_text(f, sa, pre, own, cut, st, t, Set::empty(), true),
        refers(t, a),
        internal(now, a),
        st.contains(a) || k > 0 && chain((k - 1) as nat, now, pe_rt(now, a), st),
    ensures
        false,
    decreases k, 1nat, t.len(),
{
    hide(atoms);
    hide(read_item);
    hide(item);
    hide(item_split);
    hide(p_markupdecl);
    hide(res);
    hide(pe_binds);
    hide(chain);
    hide(internal);
    hide(pe_rt);
    assert(t.len() > 0 && wfc_pes_in_internal_subset()(t));
    lemma_first_item_ok(t);
    let i = first_item(t);
    let it = t.subrange(0, i);
    let rest = t.subrange(i, t.len() as int);
    assert(t.subrange(0, t.len() as int) =~= t);
    lemma_text_step(f, sa, pre, own, cut, st, t, 0, i);
    assert(item()(it)) by {
        reveal(item_split);
    }
    let ri = read_item(f, sa, pre, own, cut, st, it);
    assert(ri is Ok);
    let o1 = ri->Ok_0;
    let c1 = ri->Ok_1;
    let own2 = own_after(st, own, it);
    let rr = read_text(f, sa, pre + o1, own2, c1, st, rest);
    assert(rr is Ok);
    let o2 = rr->Ok_0;
    lemma_item_atoms(f, sa, pre, own, cut, st, it);
    lemma_text_atoms(f, sa, pre + o1, own2, c1, st, rest);
    lemma_atoms_cat2(o2, e);
    assert(1 <= first_item(t) <= t.len());
    reveal_with_fuel(clean_text, 1);
    assert(clean_item(f, sa, pre, own, cut, st, it, Set::empty(), true));
    if p_pe_reference()(it) && it.len() >= 2 && it.subrange(1, it.len() - 1) == a {
        assert(now =~= pre + o1 + (o2 + e));
        lemma_no_chain_item(k, f, sa, pre, own, cut, st, it, now, o2 + e, a);
    } else {
        assert(refers(rest, a));
        lemma_atoms_cat2(pre, o1);
        assert(now =~= (pre + o1) + o2 + e);
        lemma_no_chain(k, f, sa, pre + o1, own2, c1, st, rest, now, e, a);
    }
}


/// Every name of `avoid` is an internal parameter entity whose replacement text leads to a name on
/// `st`: the entities Bind is inside of, each of which includes the next.
pub open spec fn leads(now: Seq<u32>, avoid: Set<Seq<u32>>, st: Seq<Seq<u32>>) -> bool {
    forall|y: Seq<u32>| #[trigger] avoid.contains(y) ==> internal(now, y) && exists|k: nat| chain(k, now, pe_rt(now, y), st)
}

/// Leading to a stack still leads there with a name pushed.
proof fn lemma_leads_push(now: Seq<u32>, avoid: Set<Seq<u32>>, st: Seq<Seq<u32>>, n: Seq<u32>)
    requires
        leads(now, avoid, st),
    ensures
        leads(now, avoid, st.push(n)),
{
    assert forall|y: Seq<u32>| #[trigger] avoid.contains(y) implies internal(now, y) && exists|k: nat| chain(k, now, pe_rt(now, y), st.push(n)) by {
        let k = choose|k: nat| chain(k, now, pe_rt(now, y), st);
        lemma_chain_push(k, now, pe_rt(now, y), st, n);
    }
}

/// **Stacks.** A successful reading without holes looks up no name whose replacement text leads
/// back to its stack (`lemma_no_chain`), so it meets the condition of the cache lemma for every
/// stack of such names.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_clean_avoid_item(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    it: Seq<u32>,
    now: Seq<u32>,
    e: Seq<u32>,
    avoid: Set<Seq<u32>>,
)
    requires
        atoms(pre),
        atoms(e),
        item()(it),
        read_item(f, sa, pre, own, cut, st, it) is Ok,
        now == pre + read_item(f, sa, pre, own, cut, st, it)->Ok_0 + e,
        clean_item(f, sa, pre, own, cut, st, it, Set::empty(), true),
        leads(now, avoid, st),
    ensures
        clean_item(f, sa, pre, own, cut, st, it, avoid, true),
    decreases f, it.len(), 0nat,
{
    hide(atoms);
    hide(p_markupdecl);
    hide(res);
    hide(chain);
    hide(entity_or_attlist_decl);
    hide(wfc_pes_in_internal_subset);
    hide(pe_binds);
    hide(refers);
    hide(leads);
    let o1 = read_item(f, sa, pre, own, cut, st, it)->Ok_0;
    lemma_item_atoms(f, sa, pre, own, cut, st, it);
    lemma_atoms_cat2(o1, e);
    assert(now == pre + (o1 + e));
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if sa && st.len() == 0 && !pe_binds(own, n, p_pe_def()) {
        } else {
            assert(res(pre, n) != PeRes::Undeclared);
            lemma_res_after(pre, o1 + e, n);
            lemma_res_reads(pre, now, n);
            reveal(res);
            if internal(pre, n) {
                let r = pe_rt(pre, n);
                assert(pe_rt(now, n) == r);
                assert(f > 0 && !st.contains(n) && wfc_pes_in_internal_subset()(r));
                let st2 = st.push(n);
                assert(clean_text((f - 1) as nat, sa, pre + str(" "), own, cut, st2, r, Set::empty(), true));
                let rd = read_text((f - 1) as nat, sa, pre + str(" "), own, cut, st2, r);
                assert(rd is Ok);
                let oi = rd->Ok_0;
                assert(o1 == str(" ") + oi + str(" "));
                lemma_atoms_space();
                lemma_atoms_cat2(pre, str(" "));
                lemma_atoms_cat2(str(" "), e);
                assert(now =~= (pre + str(" ")) + oi + (str(" ") + e));
                if avoid.contains(n) {
                    reveal(leads);
                    let k = choose|k: nat| chain(k, now, pe_rt(now, n), st);
                    reveal(chain);
                    let b = choose|b: Seq<u32>|
                        #[trigger] refers(r, b) && internal(now, b) && (st.contains(b) || k > 0 && chain((k - 1) as nat, now, pe_rt(now, b), st));
                    if st.contains(b) {
                        let j = choose|j: int| 0 <= j < st.len() && st[j] == b;
                        assert(st2[j] == b);
                    } else {
                        lemma_chain_push((k - 1) as nat, now, pe_rt(now, b), st, n);
                    }
                    lemma_no_chain(k, (f - 1) as nat, sa, pre + str(" "), own, cut, st2, r, now, str(" ") + e, b);
                }
                lemma_leads_push(now, avoid, st, n);
                lemma_clean_avoid_text((f - 1) as nat, sa, pre + str(" "), own, cut, st2, r, now, str(" ") + e, avoid);
            } else {
                if avoid.contains(n) {
                    reveal(leads);
                }
            }
        }
    }
}

/// **Stacks**, for a text.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_clean_avoid_text(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    t: Seq<u32>,
    now: Seq<u32>,
    e: Seq<u32>,
    avoid: Set<Seq<u32>>,
)
    requires
        atoms(pre),
        atoms(e),
        read_text(f, sa, pre, own, cut, st, t) is Ok,
        now == pre + read_text(f, sa, pre, own, cut, st, t)->Ok_0 + e,
        clean_text(f, sa, pre, own, cut, st, t, Set::empty(), true),
        leads(now, avoid, st),
    ensures
        clean_text(f, sa, pre, own, cut, st, t, avoid, true),
    decreases f, t.len(), 1nat,
{
    hide(atoms);
    hide(read_item);
    hide(item);
    hide(item_split);
    hide(p_markupdecl);
    hide(res);
    hide(pe_binds);
    hide(chain);
    hide(leads);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        lemma_first_item_ok(t);
        let i = first_item(t);
        let it = t.subrange(0, i);
        let rest = t.subrange(i, t.len() as int);
        assert(t.subrange(0, t.len() as int) =~= t);
        lemma_text_step(f, sa, pre, own, cut, st, t, 0, i);
        assert(item()(it)) by {
            reveal(item_split);
        }
        reveal_with_fuel(clean_text, 1);
        assert(clean_item(f, sa, pre, own, cut, st, it, Set::empty(), true));
        let ri = read_item(f, sa, pre, own, cut, st, it);
        assert(ri is Ok);
        let o1 = ri->Ok_0;
        let c1 = ri->Ok_1;
        let own2 = own_after(st, own, it);
        let rr = read_text(f, sa, pre + o1, own2, c1, st, rest);
        assert(rr is Ok);
        let o2 = rr->Ok_0;
        lemma_item_atoms(f, sa, pre, own, cut, st, it);
        lemma_text_atoms(f, sa, pre + o1, own2, c1, st, rest);
        lemma_atoms_cat2(o2, e);
        assert(now =~= pre + o1 + (o2 + e));
        lemma_clean_avoid_item(f, sa, pre, own, cut, st, it, now, o2 + e, avoid);
        lemma_atoms_cat2(pre, o1);
        assert(now =~= (pre + o1) + o2 + e);
        lemma_clean_avoid_text(f, sa, pre + o1, own2, c1, st, rest, now, e, avoid);
    }
}

} // verus!
