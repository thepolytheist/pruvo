//! General-entity bindings in the DTD as read (WFC Parsed Entity, No External Entity References,
//! No `<` in Attribute Values: `entities::ge_binds` over `params::dtd_text`). The DTD as read is
//! whole [29] `markupdecl`s and white space (`interp::unique::atoms_ok`). In such a text the
//! binding declaration of a general entity is its first [71] `GEDecl` (`ge_first`), as for
//! parameter entities (`params::pe_first`), and in `pre + o` it binds as in `pre` when `pre`
//! declares it, as in `o` otherwise (`lemma_ge_cat`).

#[cfg(verus_only)]
use crate::seq::{lemma_cat_sub, sub_lang};
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::p_markupdecl;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::{p_decl_sep, p_int_subset};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{entity_def_and, ge_decl_def, ge_decl_named};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{ge_binds, int_subset_without_ge};
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::p_entity_def;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::bind::{lemma_atoms_cat, lemma_atoms_star};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::{lemma_mid, lemma_star_concat};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::space_atom;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::{atoms_ok, lemma_aligned, lemma_atom, lemma_atom_bounds};
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::params::any_text;
#[cfg(verus_only)]
use pruvo_xml_spec::references::p_pe_reference;
use vstd::prelude::*;

verus! {

// --- Declarations at a position -------------------------------------------------------------------------

/// A [71] `GEDecl` named `n`, with its [73] `EntityDef` in `def`, starts at position `i` of `x`, after
/// whole [29] `markupdecl`s and [3] `S` (as `params::pe_decl_at` for parameter entities).
pub open spec fn ge_decl_at(x: Seq<u32>, n: Seq<u32>, i: int, def: Lang) -> bool {
    &&& 0 <= i <= x.len()
    &&& p_name_grammar()(n)
    &&& star(alt(p_markupdecl(), p_s()))(x.subrange(0, i))
    &&& cat(ge_decl_def(n, def), any_text())(x.subrange(i, x.len() as int))
}

/// `x` declares the general entity `n`.
pub open spec fn ge_declares(x: Seq<u32>, n: Seq<u32>) -> bool {
    exists|i: int| #[trigger] ge_decl_at(x, n, i, p_entity_def())
}

/// The position of the binding declaration of `n` in `x`: the first.
pub open spec fn ge_first(x: Seq<u32>, n: Seq<u32>) -> int {
    choose|i: int| ge_decl_at(x, n, i, p_entity_def()) && forall|j: int| 0 <= j < i ==> !#[trigger] ge_decl_at(x, n, j, p_entity_def())
}

/// The binding declaration of `n` in `x` has its `EntityDef` in `def`.
pub open spec fn ge_bound(x: Seq<u32>, n: Seq<u32>, def: Lang) -> bool {
    ge_declares(x, n) && ge_decl_at(x, n, ge_first(x, n), def)
}

/// A `GEDecl` named `n` with its `EntityDef` in `def` is one named `n`, so a [29] `markupdecl`
/// starting with `<`; and one named `n` has its `EntityDef` in `p_entity_def`.
pub proof fn lemma_gdd(n: Seq<u32>, def: Lang, w: Seq<u32>)
    requires
        p_name_grammar()(n),
    ensures
        ge_decl_def(n, def)(w) ==> ge_decl_named(n)(w),
        ge_decl_named(n)(w) == ge_decl_def(n, p_entity_def())(w),
        ge_decl_named(n)(w) ==> p_markupdecl()(w) && w.len() > 0 && w[0] == 0x3C,
{
    let gt = lit(str(">"));
    let tail = cat(opt(p_s()), gt);
    let l = lit(str("<!ENTITY"));
    let ln = lit(n);
    assert(sub_lang(entity_def_and(def), p_entity_def()));
    assert(sub_lang(p_entity_def(), entity_def_and(p_entity_def())));
    assert(sub_lang(entity_def_and(p_entity_def()), p_entity_def()));
    assert(sub_lang(tail, tail));
    assert(sub_lang(p_s(), p_s()));
    assert(sub_lang(ln, ln));
    assert(sub_lang(l, l));
    let e = p_entity_def();
    let ea = entity_def_and(def);
    let ee = entity_def_and(e);
    lemma_cat_sub(ea, e, tail, tail);
    lemma_cat_sub(p_s(), p_s(), cat(ea, tail), cat(e, tail));
    lemma_cat_sub(ln, ln, cat(p_s(), cat(ea, tail)), cat(p_s(), cat(e, tail)));
    lemma_cat_sub(p_s(), p_s(), cat(ln, cat(p_s(), cat(ea, tail))), cat(ln, cat(p_s(), cat(e, tail))));
    lemma_cat_sub(l, l, cat(p_s(), cat(ln, cat(p_s(), cat(ea, tail)))), cat(p_s(), cat(ln, cat(p_s(), cat(e, tail)))));
    lemma_cat_sub(e, ee, tail, tail);
    lemma_cat_sub(p_s(), p_s(), cat(e, tail), cat(ee, tail));
    lemma_cat_sub(ln, ln, cat(p_s(), cat(e, tail)), cat(p_s(), cat(ee, tail)));
    lemma_cat_sub(p_s(), p_s(), cat(ln, cat(p_s(), cat(e, tail))), cat(ln, cat(p_s(), cat(ee, tail))));
    lemma_cat_sub(l, l, cat(p_s(), cat(ln, cat(p_s(), cat(e, tail)))), cat(p_s(), cat(ln, cat(p_s(), cat(ee, tail)))));
    lemma_cat_sub(ee, e, tail, tail);
    lemma_cat_sub(p_s(), p_s(), cat(ee, tail), cat(e, tail));
    lemma_cat_sub(ln, ln, cat(p_s(), cat(ee, tail)), cat(p_s(), cat(e, tail)));
    lemma_cat_sub(p_s(), p_s(), cat(ln, cat(p_s(), cat(ee, tail))), cat(ln, cat(p_s(), cat(e, tail))));
    lemma_cat_sub(l, l, cat(p_s(), cat(ln, cat(p_s(), cat(ee, tail)))), cat(p_s(), cat(ln, cat(p_s(), cat(e, tail)))));
    if ge_decl_named(n)(w) {
        crate::entnames::lemma_ge_named_markup(n, w);
        pruvo_xml_spec::interp::unique::lemma_markupdecl_lt(w);
    }
}

/// A declaration at `i` in `x` with its `EntityDef` in `def` is a declaration at `i`.
pub proof fn lemma_at_any(x: Seq<u32>, n: Seq<u32>, i: int, def: Lang)
    requires
        ge_decl_at(x, n, i, def),
    ensures
        ge_decl_at(x, n, i, p_entity_def()),
        i < x.len(),
{
    hide(ge_decl_def);
    hide(ge_decl_named);
    hide(p_markupdecl);
    let e = lemma_mid(ge_decl_def(n, def), any_text(), x, i, x.len() as int);
    lemma_gdd(n, def, x.subrange(i, e));
    assert(any_text()(x.subrange(e, x.len() as int)));
    crate::seq::lemma_cat_at(ge_decl_def(n, p_entity_def()), any_text(), x, i, e, x.len() as int);
}

/// A declaration at `i` in `pre` is one at `i` in `pre + o`.
pub proof fn lemma_at_pre(pre: Seq<u32>, o: Seq<u32>, n: Seq<u32>, i: int, def: Lang)
    requires
        ge_decl_at(pre, n, i, def),
    ensures
        ge_decl_at(pre + o, n, i, def),
        i < pre.len(),
{
    let x = pre + o;
    let pl = pre.len() as int;
    let e = lemma_mid(ge_decl_def(n, def), any_text(), pre, i, pl);
    lemma_gdd(n, def, pre.subrange(i, e));
    assert(x.subrange(0, i) =~= pre.subrange(0, i));
    let y = x.subrange(i, x.len() as int);
    assert(y.subrange(0, e - i) =~= pre.subrange(i, e));
    assert(any_text()(y.subrange(e - i, y.len() as int)));
}

/// A declaration at `j` in `o`, after `pre` that is atoms, is one at `pre.len() + j` in `pre + o`.
pub proof fn lemma_at_post(pre: Seq<u32>, b1: Seq<int>, o: Seq<u32>, n: Seq<u32>, j: int, def: Lang)
    requires
        atoms_ok(pre, b1),
        ge_decl_at(o, n, j, def),
    ensures
        ge_decl_at(pre + o, n, pre.len() + j, def),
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
pub proof fn lemma_at_cat(pre: Seq<u32>, b1: Seq<int>, o: Seq<u32>, b2: Seq<int>, n: Seq<u32>, i: int, def: Lang)
    requires
        atoms_ok(pre, b1),
        atoms_ok(o, b2),
        ge_decl_at(pre + o, n, i, def),
    ensures
        i < pre.len() ==> ge_decl_at(pre, n, i, def),
        i >= pre.len() ==> ge_decl_at(o, n, i - pre.len(), def),
{
    hide(p_markupdecl);
    hide(p_s);
    hide(ge_decl_def);
    let x = pre + o;
    let pl = pre.len() as int;
    let n1 = b1.len() as int;
    let bb = lemma_atoms_cat(pre, b1, o, b2);
    let e = lemma_mid(ge_decl_def(n, def), any_text(), x, i, x.len() as int);
    lemma_gdd(n, def, x.subrange(i, e));
    lemma_aligned(x, bb, i, e);
    let k = choose|k: int| 0 <= k && k + 1 < bb.len() && bb[k] == i && #[trigger] bb[k + 1] == e;
    lemma_atom(pre, b1, 0);
    lemma_atom(x, bb, k);
    if k + 1 < n1 {
        lemma_atom_bounds(pre, b1, k + 1);
        assert(bb[k + 1] == b1[k + 1]);
        assert(bb[k] == b1[k]);
        assert(pre.subrange(0, i) =~= x.subrange(0, i));
        let y = pre.subrange(i, pl);
        assert(y.subrange(0, e - i) =~= x.subrange(i, e));
        assert(any_text()(y.subrange(e - i, y.len() as int)));
        assert(cat(ge_decl_def(n, def), any_text())(y));
    } else {
        let jj = k - n1 + 1;
        assert(bb[n1 - 1 + jj] == pl + b2[jj]);
        assert(i == pl + b2[jj]);
        lemma_atoms_star(o, b2, jj);
        assert(o.subrange(i - pl, o.len() as int) =~= x.subrange(i, x.len() as int));
        assert(ge_decl_at(o, n, i - pl, def));
    }
}

// --- The binding declaration ----------------------------------------------------------------------------

/// A declaration of `n` at `i`, with none before it, is the first.
pub proof fn lemma_first_is(x: Seq<u32>, n: Seq<u32>, i: int)
    requires
        ge_decl_at(x, n, i, p_entity_def()),
        forall|j: int| 0 <= j < i ==> !#[trigger] ge_decl_at(x, n, j, p_entity_def()),
    ensures
        ge_first(x, n) == i,
{
    let f = ge_first(x, n);
    assert(ge_decl_at(x, n, f, p_entity_def()) && forall|j: int| 0 <= j < f ==> !#[trigger] ge_decl_at(x, n, j, p_entity_def()));
    if f < i {
        assert(0 <= f) by {
            assert(ge_decl_at(x, n, f, p_entity_def()));
        }
        assert(!ge_decl_at(x, n, f, p_entity_def()));
    }
    if i < f {
        assert(0 <= i) by {
            assert(ge_decl_at(x, n, i, p_entity_def()));
        }
        assert(!ge_decl_at(x, n, i, p_entity_def()));
    }
}

/// A declaration of `n` at `i` has a least one at or before it, which is `ge_first`.
pub proof fn lemma_least(x: Seq<u32>, n: Seq<u32>, i: int) -> (m: int)
    requires
        ge_decl_at(x, n, i, p_entity_def()),
    ensures
        0 <= m <= i,
        ge_decl_at(x, n, m, p_entity_def()),
        forall|j: int| 0 <= j < m ==> !#[trigger] ge_decl_at(x, n, j, p_entity_def()),
        ge_first(x, n) == m,
    decreases i,
{
    if exists|j: int| 0 <= j < i && #[trigger] ge_decl_at(x, n, j, p_entity_def()) {
        let j = choose|j: int| 0 <= j < i && #[trigger] ge_decl_at(x, n, j, p_entity_def());
        lemma_least(x, n, j)
    } else {
        assert(0 <= i) by {
            assert(ge_decl_at(x, n, i, p_entity_def()));
        }
        lemma_first_is(x, n, i);
        i
    }
}

/// In `pre + o`, both atoms, `n` binds as in `pre` when `pre` declares it, and as in `o` otherwise.
pub proof fn lemma_ge_cat(pre: Seq<u32>, b1: Seq<int>, o: Seq<u32>, b2: Seq<int>, n: Seq<u32>, def: Lang)
    requires
        atoms_ok(pre, b1),
        atoms_ok(o, b2),
    ensures
        ge_declares(pre + o, n) == (ge_declares(pre, n) || ge_declares(o, n)),
        ge_declares(pre, n) ==> ge_bound(pre + o, n, def) == ge_bound(pre, n, def),
        !ge_declares(pre, n) ==> ge_bound(pre + o, n, def) == ge_bound(o, n, def),
{
    hide(ge_decl_at);
    let x = pre + o;
    let pl = pre.len() as int;
    let ed = p_entity_def();
    if ge_declares(x, n) {
        let i = choose|i: int| #[trigger] ge_decl_at(x, n, i, ed);
        lemma_at_cat(pre, b1, o, b2, n, i, ed);
    }
    if ge_declares(o, n) {
        let j = choose|j: int| #[trigger] ge_decl_at(o, n, j, ed);
        lemma_at_post(pre, b1, o, n, j, ed);
    }
    if ge_declares(pre, n) {
        let i0 = choose|i: int| #[trigger] ge_decl_at(pre, n, i, ed);
        let p1 = lemma_least(pre, n, i0);
        lemma_at_pre(pre, o, n, p1, ed);
        assert forall|j: int| 0 <= j < p1 implies !#[trigger] ge_decl_at(x, n, j, ed) by {
            if ge_decl_at(x, n, j, ed) {
                lemma_at_cat(pre, b1, o, b2, n, j, ed);
            }
        }
        lemma_first_is(x, n, p1);
        if ge_decl_at(pre, n, p1, def) {
            lemma_at_pre(pre, o, n, p1, def);
        }
        if ge_decl_at(x, n, p1, def) {
            lemma_at_cat(pre, b1, o, b2, n, p1, def);
        }
    } else if ge_declares(o, n) {
        let j0 = choose|j: int| #[trigger] ge_decl_at(o, n, j, ed);
        let p2 = lemma_least(o, n, j0);
        lemma_at_post(pre, b1, o, n, p2, ed);
        assert forall|j: int| 0 <= j < pl + p2 implies !#[trigger] ge_decl_at(x, n, j, ed) by {
            if ge_decl_at(x, n, j, ed) {
                lemma_at_cat(pre, b1, o, b2, n, j, ed);
                if j >= pl {
                    assert(0 <= j - pl < p2);
                }
            }
        }
        lemma_first_is(x, n, pl + p2);
        if ge_decl_at(o, n, p2, def) {
            lemma_at_post(pre, b1, o, n, p2, def);
        }
        if ge_decl_at(x, n, pl + p2, def) {
            lemma_at_cat(pre, b1, o, b2, n, pl + p2, def);
        }
    }
}


// --- The spec's `ge_binds` over atoms ---------------------------------------------------------------------

/// Atom boundaries increase.
pub proof fn lemma_mono(x: Seq<u32>, b: Seq<int>, k1: int, k2: int)
    requires
        atoms_ok(x, b),
        0 <= k1 < k2 < b.len(),
    ensures
        b[k1] < b[k2],
    decreases k2 - k1,
{
    lemma_atom(x, b, k1);
    if k1 + 1 < k2 {
        lemma_mono(x, b, k1 + 1, k2);
    }
}

/// `i` is the boundary `b[k]` of the atoms, or inside the white-space atom `k`.
pub open spec fn al(x: Seq<u32>, b: Seq<int>, k: int, i: int) -> bool {
    &&& 0 <= k < b.len()
    &&& b[k] <= i
    &&& (b[k] == i || (k + 1 < b.len() && i < b[k + 1] && space_atom(x, b[k], b[k + 1])))
}

/// A string in `a` that is not empty is in `a*`.
pub proof fn lemma_star_one(a: Lang, w: Seq<u32>)
    requires
        a(w),
        w.len() > 0,
    ensures
        in_star(a, w),
{
    assert(w.subrange(0, w.len() as int) =~= w);
    assert(a(w.subrange(0, w.len() as int)));
    assert(w.subrange(w.len() as int, w.len() as int).len() == 0);
    assert(in_star(a, w.subrange(w.len() as int, w.len() as int)));
    assert(1 <= w.len() <= w.len() && a(w.subrange(0, w.len() as int)) && in_star(a, w.subrange(w.len() as int, w.len() as int)));
}

/// Where a `GEDecl` starts, the text has a `<`.
pub proof fn lemma_at_lt(x: Seq<u32>, n: Seq<u32>, j: int)
    requires
        ge_decl_at(x, n, j, p_entity_def()),
    ensures
        0 <= j < x.len(),
        x[j] == 0x3C,
        exists|e: int| j < e <= x.len() && p_markupdecl()(x.subrange(j, e)) && #[trigger] ge_decl_named(n)(x.subrange(j, e)),
{
    let e = lemma_mid(ge_decl_def(n, p_entity_def()), any_text(), x, j, x.len() as int);
    lemma_gdd(n, p_entity_def(), x.subrange(j, e));
    assert(x.subrange(j, e)[0] == x[j]);
}

/// At an aligned place a [69] `PEReference` cannot start: atoms start with `<` or white space.
pub proof fn lemma_no_peref(x: Seq<u32>, b: Seq<int>, k: int, i: int, m: int)
    requires
        atoms_ok(x, b),
        al(x, b, k, i),
        i < m <= x.len(),
        p_pe_reference()(x.subrange(i, m)),
    ensures
        false,
{
    lemma_atom(x, b, k);
    lemma_atom_bounds(x, b, k);
    pruvo_xml_spec::interp::references::lemma_pe_reference_shape(x.subrange(i, m));
    assert(x.subrange(i, m)[0] == x[i]);
    if b[k] == i {
        assert(k + 1 < b.len());
        lemma_atom_bounds(x, b, k + 1);
        if p_markupdecl()(x.subrange(b[k], b[k + 1])) {
            pruvo_xml_spec::interp::unique::lemma_markupdecl_lt(x.subrange(b[k], b[k + 1]));
            assert(x.subrange(b[k], b[k + 1])[0] == x[i]);
        } else {
            assert(space()(x[i]));
        }
    } else {
        assert(space()(x[i]));
    }
}

/// Pieces of an `intSubset` without a `GEDecl` named `n`, from an aligned place `i` after whole
/// declarations and white space: they are whole declarations and white space too, they end at an
/// aligned place, and no `GEDecl` named `n` starts among them.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_walk_isub(x: Seq<u32>, b: Seq<int>, k: int, i: int, p: int, n: Seq<u32>) -> (k2: int)
    requires
        atoms_ok(x, b),
        al(x, b, k, i),
        i <= p <= x.len(),
        p_name_grammar()(n),
        star(alt(p_markupdecl(), p_s()))(x.subrange(0, i)),
        in_star(alt(minus(p_markupdecl(), ge_decl_named(n)), p_decl_sep()), x.subrange(i, p)),
    ensures
        al(x, b, k2, p),
        star(alt(p_markupdecl(), p_s()))(x.subrange(0, p)),
        forall|j: int| i <= j < p ==> !#[trigger] ge_decl_at(x, n, j, p_entity_def()),
    decreases p - i,
{
    hide(p_markupdecl);
    hide(p_s);
    hide(ge_decl_named);
    hide(ge_decl_at);
    if i == p {
        k
    } else {
        let pc = alt(minus(p_markupdecl(), ge_decl_named(n)), p_decl_sep());
        let ms = alt(p_markupdecl(), p_s());
        let u = x.subrange(i, p);
        lemma_atom_bounds(x, b, k);
        assert(u.len() > 0);
        assert(in_star(pc, u));
        assert(exists|m: int| 1 <= m <= u.len() && #[trigger] pc(u.subrange(0, m)) && in_star(pc, u.subrange(m, u.len() as int)));
        let m = choose|m: int| 1 <= m <= u.len() && #[trigger] pc(u.subrange(0, m)) && in_star(pc, u.subrange(m, u.len() as int));
        let e = i + m;
        let w = x.subrange(i, e);
        assert(u.subrange(0, m) =~= w);
        assert(u.subrange(m, u.len() as int) =~= x.subrange(e, p));
        if p_pe_reference()(w) {
            lemma_no_peref(x, b, k, i, e);
        }
        assert(ms(w));
        lemma_star_one(ms, w);
        let k1 = pruvo_xml_spec::interp::unique::lemma_walk_to(x, b, k, i, e);
        assert(x.subrange(0, i) + w =~= x.subrange(0, e));
        pruvo_xml_spec::interp::ends::lemma_star_append(ms, x.subrange(0, i), w);
        let k2 = lemma_walk_isub(x, b, k1, e, p, n);
        assert forall|j: int| i <= j < e implies !#[trigger] ge_decl_at(x, n, j, p_entity_def()) by {
            if ge_decl_at(x, n, j, p_entity_def()) {
                reveal(ge_decl_at);
                lemma_at_lt(x, n, j);
                let e2 = choose|e2: int| j < e2 <= x.len() && p_markupdecl()(x.subrange(j, e2)) && #[trigger] ge_decl_named(n)(x.subrange(j, e2));
                if p_s()(w) {
                    reveal(p_s);
                    pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), w);
                    assert(w[j - i] == x[j]);
                    assert(space()(x[j]));
                    assert(false);
                } else {
                    assert(p_markupdecl()(w) && !ge_decl_named(n)(w));
                    lemma_aligned(x, b, i, e);
                    let ka = choose|ka: int| 0 <= ka && ka + 1 < b.len() && b[ka] == i && #[trigger] b[ka + 1] == e;
                    lemma_aligned(x, b, j, e2);
                    let kb = choose|kb: int| 0 <= kb && kb + 1 < b.len() && b[kb] == j && #[trigger] b[kb + 1] == e2;
                    if kb < ka {
                        lemma_mono(x, b, kb, ka);
                        assert(false);
                    } else if kb == ka + 1 {
                        assert(false);
                    } else if kb > ka + 1 {
                        lemma_mono(x, b, ka + 1, kb);
                        assert(false);
                    }
                    assert(kb == ka);
                    assert(x.subrange(j, e2) == w);
                    assert(false);
                }
            }
        }
        k2
    }
}

/// Atoms `k1` to `k2`, each declaration among them in `a`, are `(a | DeclSep)*`.
pub proof fn lemma_atoms_in(x: Seq<u32>, b: Seq<int>, k1: int, k2: int, a: Lang)
    requires
        atoms_ok(x, b),
        0 <= k1 <= k2 < b.len(),
        forall|j: int| k1 <= j < k2 && #[trigger] p_markupdecl()(x.subrange(b[j], b[j + 1])) ==> a(x.subrange(b[j], b[j + 1])),
    ensures
        b[k1] <= b[k2],
        in_star(alt(a, p_decl_sep()), x.subrange(b[k1], b[k2])),
    decreases k2 - k1,
{
    lemma_atom_bounds(x, b, k1);
    lemma_atom_bounds(x, b, k2);
    if k1 == k2 {
        assert(x.subrange(b[k1], b[k2]).len() == 0);
    } else {
        lemma_atoms_in(x, b, k1, k2 - 1, a);
        lemma_atom(x, b, k2 - 1);
        let w = x.subrange(b[k2 - 1], b[k2]);
        if !p_markupdecl()(w) {
            assert(space_atom(x, b[k2 - 1], b[k2]));
            pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), w);
            assert forall|q: int| 0 <= q < w.len() implies space()(#[trigger] w[q]) by {
                assert(w[q] == x[b[k2 - 1] + q]);
            }
        }
        assert(alt(a, p_decl_sep())(w));
        pruvo_xml_spec::interp::ends::lemma_star_append(alt(a, p_decl_sep()), x.subrange(b[k1], b[k2 - 1]), w);
        assert(x.subrange(b[k1], b[k2 - 1]) + w =~= x.subrange(b[k1], b[k2]));
    }
}

/// An atom that is a `GEDecl` named `n` is a declaration of `n` at its start.
proof fn lemma_atom_decl(x: Seq<u32>, b: Seq<int>, j: int, n: Seq<u32>)
    requires
        atoms_ok(x, b),
        0 <= j && j + 1 < b.len(),
        p_name_grammar()(n),
        ge_decl_named(n)(x.subrange(b[j], b[j + 1])),
    ensures
        ge_decl_at(x, n, b[j], p_entity_def()),
{
    lemma_atom(x, b, j);
    lemma_atom_bounds(x, b, j);
    lemma_atom_bounds(x, b, j + 1);
    lemma_atoms_star(x, b, j);
    lemma_gdd(n, p_entity_def(), x.subrange(b[j], b[j + 1]));
    assert(any_text()(x.subrange(b[j + 1], x.len() as int)));
    crate::seq::lemma_cat_at(ge_decl_def(n, p_entity_def()), any_text(), x, b[j], b[j + 1], x.len() as int);
}

/// In whole declarations and white space, the spec's `ge_binds` is the first declaration's.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_ge_bridge(x: Seq<u32>, b: Seq<int>, n: Seq<u32>, def: Lang)
    requires
        atoms_ok(x, b),
    ensures
        ge_binds(x, n, def) == ge_bound(x, n, def),
{
    hide(p_markupdecl);
    hide(ge_decl_named);
    hide(ge_decl_at);
    let len = x.len() as int;
    let isw = int_subset_without_ge(n);
    let gd = ge_decl_def(n, def);
    let ed = p_entity_def();
    assert(x.subrange(0, len) =~= x);
    lemma_atom(x, b, 0);
    if ge_binds(x, n, def) {
        let i = lemma_mid(isw, cat(gd, p_int_subset()), x, 0, len);
        let e = lemma_mid(gd, p_int_subset(), x, i, len);
        assert(x.subrange(0, 0).len() == 0);
        assert(al(x, b, 0, 0));
        let _k = lemma_walk_isub(x, b, 0, 0, i, n);
        assert(any_text()(x.subrange(e, len)));
        crate::seq::lemma_cat_at(gd, any_text(), x, i, e, len);
        reveal(ge_decl_at);
        assert(ge_decl_at(x, n, i, def));
        lemma_at_any(x, n, i, def);
        lemma_first_is(x, n, i);
    }
    if ge_bound(x, n, def) {
        let i0 = choose|i: int| #[trigger] ge_decl_at(x, n, i, ed);
        let f = lemma_least(x, n, i0);
        reveal(ge_decl_at);
        let e = lemma_mid(gd, any_text(), x, f, len);
        lemma_gdd(n, def, x.subrange(f, e));
        lemma_aligned(x, b, f, e);
        let kf = choose|kf: int| 0 <= kf && kf + 1 < b.len() && b[kf] == f && #[trigger] b[kf + 1] == e;
        let mg = minus(p_markupdecl(), ge_decl_named(n));
        assert forall|j: int| 0 <= j < kf && #[trigger] p_markupdecl()(x.subrange(b[j], b[j + 1])) implies mg(x.subrange(b[j], b[j + 1])) by {
            if ge_decl_named(n)(x.subrange(b[j], b[j + 1])) {
                lemma_atom_decl(x, b, j, n);
                if j > 0 {
                    lemma_mono(x, b, 0, j);
                }
                lemma_mono(x, b, j, kf);
            }
        }
        lemma_atoms_in(x, b, 0, kf, mg);
        let last = b.len() - 1;
        lemma_atoms_in(x, b, kf + 1, last, p_markupdecl());
        assert(isw(x.subrange(0, f)));
        assert(p_int_subset()(x.subrange(e, len)));
        crate::seq::lemma_cat_at(gd, p_int_subset(), x, f, e, len);
        crate::seq::lemma_cat_at(isw, cat(gd, p_int_subset()), x, 0, f, len);
    }
}

} // verus!
