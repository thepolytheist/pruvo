//! The bindings of the internal subset as written (decision 0018, step 5d; decision 0020): WFC
//! Entity Declared reads replacement texts from the subset's own declarations
//! (`expansion::reachable_declaring`), where a general entity binds at its first `GEDecl`, also
//! after a parameter-entity reference (`entities::ge_binds`). Over the skeleton's items of the
//! subset, that is the first declaration item named after the entity (`lemma_binds_iff`).

#[cfg(verus_only)]
use crate::entnames::{
    aligned, ipos, lemma_after, lemma_decl_piece, lemma_ipos_bounds, lemma_item_before_end,
    lemma_items_star, lemma_piece_aligned, lemma_star_aligned, lemma_starts_mono, lemma_tile_at,
    lemma_tile_nonempty, sub_piece,
};
#[cfg(verus_only)]
use crate::skeleton::{Item, Part};
#[cfg(verus_only)]
use crate::skeleton::{items_tile, part_lang, subset_kind};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::{p_decl_sep, p_int_subset, p_markupdecl};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{ge_binds, ge_decl_def, ge_decl_named, int_subset_without_ge};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_grammar;
use vstd::prelude::*;

verus! {

/// Item `q` is a declaration of the general entity `n`.
pub open spec fn named_at(t: Seq<u32>, v: Seq<Item>, q: int, n: Seq<u32>) -> bool {
    v[q].kind == Part::Decl && ge_decl_named(n)(t.subrange(v[q].start as int, v[q].end as int))
}

/// Item `q` is the first declaration of `n`.
pub open spec fn first_named(t: Seq<u32>, v: Seq<Item>, q: int, n: Seq<u32>) -> bool {
    &&& 0 <= q < v.len()
    &&& named_at(t, v, q, n)
    &&& forall|r: int| 0 <= r < q ==> !#[trigger] named_at(t, v, r, n)
}

/// A piece of `intSubset` with no `GEDecl` named `n`.
pub open spec fn isw_n_piece(n: Seq<u32>) -> Lang {
    alt(minus(p_markupdecl(), ge_decl_named(n)), p_decl_sep())
}

/// The declaration items that start in a run of pieces without a `GEDecl` named `n`, from an
/// aligned place, do not declare `n`.
#[verifier::spinoff_prover]
proof fn lemma_isw_n_walk(t: Seq<u32>, v: Seq<Item>, i: int, j: int, p: int, a: int, n: Seq<u32>)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= p <= a <= j <= t.len(),
        aligned(v, j, p),
        in_star(isw_n_piece(n), t.subrange(p, a)),
    ensures
        aligned(v, j, a),
        forall|q: int| 0 <= q < v.len() && p <= v[q].start < a ==> !#[trigger] named_at(t, v, q, n),
    decreases a - p,
{
    hide(items_tile);
    hide(p_markupdecl);
    hide(ge_decl_named);
    if p < a {
        let s = t.subrange(p, a);
        let k = choose|k: int| 1 <= k <= s.len() && #[trigger] isw_n_piece(n)(s.subrange(0, k)) && in_star(isw_n_piece(n), s.subrange(k, s.len() as int));
        let p2 = p + k;
        let w = t.subrange(p, p2);
        assert(s.subrange(0, k) =~= w);
        assert(s.subrange(k, s.len() as int) =~= t.subrange(p2, a));
        assert(sub_piece()(w));
        lemma_piece_aligned(t, v, i, j, p, p2);
        lemma_isw_n_walk(t, v, i, j, p2, a, n);
        assert forall|q: int| 0 <= q < v.len() && p <= v[q].start < a implies !#[trigger] named_at(t, v, q, n) by {
            if v[q].start < p2 && named_at(t, v, q, n) {
                lemma_tile_at(t, v, i, j, q);
                let y = v[q].start as int;
                if p_markupdecl()(w) {
                    let q0 = lemma_decl_piece(t, v, i, j, p, p2);
                    if q < q0 {
                        lemma_starts_mono(t, v, i, j, q, q0);
                    } else if q > q0 {
                        lemma_after(t, v, i, j, q0, q);
                    }
                    assert(q == q0);
                    lemma_tile_at(t, v, i, j, q0);
                    assert(w[0] == t[p]);
                    if p_decl_sep()(w) {
                        lemma_sep_no_lt(w, 0);
                    }
                    assert(!ge_decl_named(n)(w));
                } else {
                    // A `DeclSep` piece holds no `<`, and a declaration item starts with one.
                    assert(p_decl_sep()(w));
                    crate::rawbind::lemma_sep_no_lt(w, y - p);
                    assert(w[y - p] == t[y]);
                }
            }
        }
    }
}

/// A [28a] `DeclSep` holds no `<`.
pub proof fn lemma_sep_no_lt(w: Seq<u32>, z: int)
    requires
        p_decl_sep()(w),
        0 <= z < w.len(),
    ensures
        w[z] != 0x3C,
{
    if pruvo_xml_spec::references::p_pe_reference()(w) {
        reveal_strlit("%");
        reveal_strlit(";");
        let l = w.len() as int;
        assert(w.subrange(0, l) =~= w);
        assert(str("%") =~= seq![0x25u32]);
        assert(str(";") =~= seq![0x3Bu32]);
        let k1 = lemma_mid(lit(str("%")), cat(p_name_grammar(), lit(str(";"))), w, 0, l);
        let k2 = lemma_mid(p_name_grammar(), lit(str(";")), w, k1, l);
        assert(k1 == 1);
        assert(l - k2 == 1);
        let nm = w.subrange(k1, k2);
        pruvo_xml_spec::interp::names::lemma_name_grammar(nm);
        if z == 0 {
            assert(w.subrange(0, k1)[0] == w[0]);
        } else if z == l - 1 {
            assert(w.subrange(k2, l)[0] == w[z]);
        } else {
            assert(nm[z - 1] == w[z]);
            if z - 1 == 0 {
                assert(pruvo_xml_spec::names::p_name_start_char(nm[0]));
            } else {
                assert(pruvo_xml_spec::names::p_name_char(nm[z - 1]));
            }
        }
    } else {
        assert(pruvo_xml_spec::common::p_s()(w));
        pruvo_xml_spec::interp::grammar::lemma_plus_class(pruvo_xml_spec::common::space(), w);
    }
}

/// The items `v[a..b]` are a run of pieces without a `GEDecl` named `n` when none of them declares `n`.
proof fn lemma_items_isw_n(t: Seq<u32>, v: Seq<Item>, i: int, j: int, a: int, b: int, n: Seq<u32>)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= j <= t.len(),
        0 <= a <= b <= v.len(),
        forall|r: int| a <= r < b ==> !#[trigger] named_at(t, v, r, n),
    ensures
        ipos(v, j, a) <= ipos(v, j, b),
        in_star(isw_n_piece(n), t.subrange(ipos(v, j, a), ipos(v, j, b))),
    decreases b - a,
{
    hide(items_tile);
    lemma_ipos_bounds(t, v, i, j, a);
    lemma_ipos_bounds(t, v, i, j, b);
    if a < b {
        lemma_items_isw_n(t, v, i, j, a + 1, b, n);
        lemma_tile_at(t, v, i, j, a);
        let p = v[a].start as int;
        let e = v[a].end as int;
        assert(ipos(v, j, a + 1) == e);
        let w = t.subrange(p, ipos(v, j, b));
        assert(part_lang(v[a].kind)(t.subrange(p, e)));
        assert(!named_at(t, v, a, n));
        assert(isw_n_piece(n)(t.subrange(p, e)));
        assert(w.subrange(0, e - p) =~= t.subrange(p, e));
        assert(w.subrange(e - p, w.len() as int) =~= t.subrange(e, ipos(v, j, b)));
    } else {
        assert(t.subrange(ipos(v, j, a), ipos(v, j, b)).len() == 0);
    }
}

/// A run of pieces without a `GEDecl` named `n` is an `intSubset`.
proof fn lemma_isw_n_is(n: Seq<u32>, s: Seq<u32>)
    requires
        in_star(isw_n_piece(n), s),
    ensures
        in_star(sub_piece(), s),
    decreases s.len(),
{
    if s.len() > 0 {
        let k = choose|k: int| 1 <= k <= s.len() && #[trigger] isw_n_piece(n)(s.subrange(0, k)) && in_star(isw_n_piece(n), s.subrange(k, s.len() as int));
        lemma_isw_n_is(n, s.subrange(k, s.len() as int));
        assert(sub_piece()(s.subrange(0, k)));
    }
}

/// **The binding declaration of `n` in the internal subset `t[i..j]`, with its items `v`, is its
/// first declaration item named `n`** (`entities::ge_binds`).
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_binds_iff(t: Seq<u32>, v: Seq<Item>, i: int, j: int, n: Seq<u32>, def: Lang)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= j <= t.len(),
    ensures
        ge_binds(t.subrange(i, j), n, def) == (p_name_grammar()(n) && exists|q: int|
            #[trigger] first_named(t, v, q, n) && ge_decl_def(n, def)(t.subrange(v[q].start as int, v[q].end as int))),
{
    hide(items_tile);
    hide(ge_decl_named);
    hide(ge_decl_def);
    hide(p_markupdecl);
    let x = t.subrange(i, j);
    let isw = int_subset_without_ge(n);
    let gd = ge_decl_def(n, def);
    let is = p_int_subset();
    assert(is == star(sub_piece()));
    assert(isw == star(isw_n_piece(n)));
    if ge_binds(x, n, def) {
        assert(x.subrange(0, x.len() as int) =~= x);
        let a = lemma_mid(isw, cat(gd, is), t, i, j);
        let b = lemma_mid(gd, is, t, a, j);
        crate::gebinds::lemma_gdd(n, def, t.subrange(a, b));
        assert(i < j);
        lemma_tile_nonempty(t, v, i, j);
        lemma_tile_at(t, v, i, j, 0);
        assert(aligned(v, j, i));
        lemma_isw_n_walk(t, v, i, j, i, a, n);
        let q = lemma_decl_piece(t, v, i, j, a, b);
        assert(named_at(t, v, q, n));
        assert forall|r: int| 0 <= r < q implies !#[trigger] named_at(t, v, r, n) by {
            lemma_starts_mono(t, v, i, j, r, q);
            lemma_item_before_end(t, v, i, j, r);
        }
        assert(first_named(t, v, q, n));
    }
    if p_name_grammar()(n) && exists|q: int| #[trigger] first_named(t, v, q, n) && gd(t.subrange(v[q].start as int, v[q].end as int)) {
        let q = choose|q: int| #[trigger] first_named(t, v, q, n) && gd(t.subrange(v[q].start as int, v[q].end as int));
        lemma_tile_at(t, v, i, j, q);
        lemma_tile_at(t, v, i, j, (v.len() - 1) as int);
        lemma_items_isw_n(t, v, i, j, 0, q, n);
        lemma_items_star(t, v, i, j, q + 1, v.len() as int);
        assert(ipos(v, j, 0) == i);
        assert(ipos(v, j, q) == v[q].start);
        assert(ipos(v, j, q + 1) == v[q].end);
        assert(ipos(v, j, v.len() as int) == j);
        crate::seq::lemma_cat_at(gd, is, t, v[q].start as int, v[q].end as int, j);
        crate::seq::lemma_cat_at(isw, cat(gd, is), t, i, v[q].start as int, j);
    }
}

/// There is one first declaration of `n`.
pub proof fn lemma_first_unique(t: Seq<u32>, v: Seq<Item>, q1: int, q2: int, n: Seq<u32>)
    requires
        first_named(t, v, q1, n),
        first_named(t, v, q2, n),
    ensures
        q1 == q2,
{
    if q1 < q2 {
        assert(named_at(t, v, q1, n));
    } else if q2 < q1 {
        assert(named_at(t, v, q2, n));
    }
}

/// A declaration of `n` among the items means a first one.
pub proof fn lemma_first_exists(t: Seq<u32>, v: Seq<Item>, q: int, n: Seq<u32>) -> (f: int)
    requires
        0 <= q < v.len(),
        named_at(t, v, q, n),
    ensures
        first_named(t, v, f, n),
    decreases q,
{
    if exists|r: int| 0 <= r < q && #[trigger] named_at(t, v, r, n) {
        let r = choose|r: int| 0 <= r < q && #[trigger] named_at(t, v, r, n);
        lemma_first_exists(t, v, r, n)
    } else {
        q
    }
}

} // verus!
