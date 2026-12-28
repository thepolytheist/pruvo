//! The general entities the internal subset declares in declarations of its own (WFC Entity
//! Declared, `entities::ge_declared_in`), read off the skeleton's items of the subset.
//!
//! The subset splits into its items one way: any split of it into [29] `markupdecl`, [69]
//! `PEReference` and [3] `S` pieces has every piece boundary at an item boundary or inside a white
//! space item (`aligned`), since a declaration and a reference end at one place (`det`). So a [71]
//! `GEDecl` after a prefix that is an `intSubset` is one of the items.

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::att_name;
#[cfg(verus_only)]
use crate::entdecl::in_list;
use crate::lex::is_name_char;
use crate::skeleton::{Item, Part};
#[cfg(verus_only)]
use crate::skeleton::{item_ok, items_tile, part_lang, subset_kind};
#[cfg(verus_only)]
use crate::sortnames::{spans_ok, w1, wrange};
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::{p_decl_sep, p_int_subset, p_markupdecl};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::ge_decl_named;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::ge_declared_in;
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::p_pe_decl;
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::{p_entity_decl, p_ge_decl};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_cat_lit_left;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::references::{lemma_pe_reference_shape, ref_shape};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::{
    anything, char_at, det, det2, lemma_markupdecl_det, lemma_markupdecl_prefixes, starts,
};
#[cfg(verus_only)]
use pruvo_xml_spec::names::{p_name_char, p_name_grammar, p_name_start_char};
#[cfg(verus_only)]
use pruvo_xml_spec::references::p_pe_reference;
use vstd::prelude::*;

verus! {

// --- Where pieces of the subset can end -------------------------------------------------------------

/// `p` starts one of the items `v`, or is the end `j` of the last.
pub open spec fn at_bd(v: Seq<Item>, j: int, p: int) -> bool {
    p == j || exists|q: int| 0 <= q < v.len() && #[trigger] v[q].start == p
}

/// `p` is strictly inside a white-space item.
pub open spec fn in_s(v: Seq<Item>, p: int) -> bool {
    exists|q: int| 0 <= q < v.len() && #[trigger] v[q].kind == Part::S && v[q].start < p < v[q].end
}

/// `p` is at an item boundary or inside white space.
pub open spec fn aligned(v: Seq<Item>, j: int, p: int) -> bool {
    at_bd(v, j, p) || in_s(v, p)
}

/// A piece of [28b] `intSubset`.
pub open spec fn sub_piece() -> Lang {
    alt(p_markupdecl(), p_decl_sep())
}

/// The item `q` of a tiling, its first character, and where the next starts.
pub proof fn lemma_tile_at(t: Seq<u32>, v: Seq<Item>, i: int, j: int, q: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= q < v.len(),
    ensures
        item_ok(t, v[q]),
        subset_kind()(v[q].kind),
        v[q].start < v[q].end <= t.len(),
        v[0].start == i,
        q + 1 < v.len() ==> v[q].end == v[q + 1].start,
        q + 1 == v.len() ==> v[q].end == j,
        v[q].kind == Part::S ==> forall|y: int| v[q].start <= y < v[q].end ==> space()(#[trigger] t[y]),
        v[q].kind == Part::Decl ==> t[v[q].start as int] == 0x3C,
        v[q].kind == Part::PERef ==> t[v[q].start as int] == 0x25 && ref_shape(t.subrange(v[q].start as int, v[q].end as int), 0x25),
{
    assert(item_ok(t, v[q]) && subset_kind()(v[q].kind));
    if q + 1 == v.len() {
        assert(v.last() == v[q]);
    }
    lemma_item_facts(t, v[q]);
}

/// The first characters of the items: white space, `<` for a declaration, `%` for a reference.
pub proof fn lemma_item_facts(t: Seq<u32>, it: Item)
    requires
        item_ok(t, it),
        subset_kind()(it.kind),
    ensures
        it.kind == Part::S ==> forall|y: int| it.start <= y < it.end ==> space()(#[trigger] t[y]),
        it.kind == Part::Decl ==> t[it.start as int] == 0x3C,
        it.kind == Part::PERef ==> t[it.start as int] == 0x25 && ref_shape(t.subrange(it.start as int, it.end as int), 0x25),
{
    let w = t.subrange(it.start as int, it.end as int);
    if it.kind == Part::S {
        lemma_plus_class(space(), w);
        assert forall|y: int| it.start <= y < it.end implies space()(#[trigger] t[y]) by {
            assert(w[y - it.start] == t[y]);
        }
    }
    if it.kind == Part::Decl {
        lemma_markupdecl_prefixes();
        assert(char_at(p_markupdecl(), 0, |x: u32| x == 0x3C));
        assert(w[0] == t[it.start as int]);
    }
    if it.kind == Part::PERef {
        lemma_pe_reference_shape(w);
        assert(w[0] == t[it.start as int]);
    }
}

/// The item that holds the position `y`.
pub proof fn lemma_item_of(t: Seq<u32>, v: Seq<Item>, i: int, j: int, y: int, q0: int) -> (q: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= q0 < v.len(),
        v[q0].start <= y < j,
    ensures
        q0 <= q < v.len(),
        v[q].start <= y < v[q].end,
    decreases v.len() - q0,
{
    hide(items_tile);
    lemma_tile_at(t, v, i, j, q0);
    if y < v[q0].end {
        q0
    } else {
        lemma_item_of(t, v, i, j, y, q0 + 1)
    }
}

/// A run of white space from inside (or at the start of) the white-space item `q`, up to `p2`:
/// it ends at a boundary or inside white space.
proof fn lemma_s_chain(t: Seq<u32>, v: Seq<Item>, i: int, j: int, q: int, p: int, p2: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= q < v.len(),
        v[q].kind == Part::S,
        v[q].start <= p < v[q].end,
        p < p2 <= j,
        forall|y: int| p <= y < p2 ==> space()(#[trigger] t[y]),
    ensures
        aligned(v, j, p2),
    decreases v.len() - q,
{
    hide(items_tile);
    lemma_tile_at(t, v, i, j, q);
    let e = v[q].end as int;
    if p2 < e {
        assert(v[q].kind == Part::S && v[q].start < p2 < v[q].end);
    } else if p2 == e {
        if q + 1 < v.len() {
            assert(v[q + 1].start == p2);
        }
    } else {
        lemma_tile_at(t, v, i, j, q + 1);
        let r = v[q + 1];
        assert(space()(t[e]));
        assert(r.kind == Part::S);
        lemma_s_chain(t, v, i, j, q + 1, e, p2);
    }
}

/// A piece of the subset from an aligned position ends at an aligned position.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_piece_aligned(t: Seq<u32>, v: Seq<Item>, i: int, j: int, p: int, p2: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= p < p2 <= j <= t.len(),
        aligned(v, j, p),
        sub_piece()(t.subrange(p, p2)),
    ensures
        aligned(v, j, p2),
{
    hide(items_tile);
    hide(p_markupdecl);
    lemma_tile_nonempty(t, v, i, j);
    lemma_tile_at(t, v, i, j, 0);
    let q = lemma_item_of(t, v, i, j, p, 0);
    lemma_tile_at(t, v, i, j, q);
    lemma_aligned_item(t, v, i, j, p, q);
    let w = t.subrange(p, p2);
    assert(w[0] == t[p]);
    lemma_markupdecl_prefixes();
    assert(char_at(p_markupdecl(), 0, |x: u32| x == 0x3C));
    if p_pe_reference()(w) {
        lemma_pe_reference_shape(w);
    }
    if space()(t[p]) {
        // Only white space starts with white space.
        assert(!p_markupdecl()(w));
        assert(!p_pe_reference()(w));
        assert(p_s()(w));
        lemma_plus_class(space(), w);
        assert forall|y: int| p <= y < p2 implies space()(#[trigger] t[y]) by {
            assert(w[y - p] == t[y]);
        }
        assert(v[q].kind == Part::S);
        lemma_s_chain(t, v, i, j, q, p, p2);
    } else {
        // Not white space, so at the start of the item `q`.
        assert(v[q].start == p);
        let e = v[q].end as int;
        if p_markupdecl()(w) {
            assert(t[p] == 0x3C);
            assert(v[q].kind == Part::Decl);
            lemma_markupdecl_det(anything());
            reveal(det2);
            assert(p_markupdecl()(t.subrange(p, e)));
            assert(anything()(t.subrange(p2, p2)));
            assert(anything()(t.subrange(e, e)));
            assert(starts(anything(), t, p2));
            assert(starts(anything(), t, e));
        } else {
            assert(p_pe_reference()(w));
            assert(v[q].kind == Part::PERef);
            let u = t.subrange(p, e);
            assert(u[u.len() - 1] == t[e - 1]);
            assert(w[w.len() - 1] == t[p2 - 1]);
            if p2 < e {
                assert(u[p2 - 1 - p] == t[p2 - 1]);
            } else if p2 > e {
                assert(w[e - 1 - p] == t[e - 1]);
            }
        }
        assert(p2 == e);
    }
}

/// A later item starts after an earlier one ends.
pub proof fn lemma_after(t: Seq<u32>, v: Seq<Item>, i: int, j: int, a: int, b: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= a < b < v.len(),
    ensures
        v[a].end <= v[b].start,
    decreases b - a,
{
    hide(items_tile);
    lemma_tile_at(t, v, i, j, a);
    if a + 1 < b {
        lemma_after(t, v, i, j, a + 1, b);
        lemma_tile_at(t, v, i, j, a + 1);
    }
}

/// An aligned position inside the item `q` is its start, or `q` is white space.
pub proof fn lemma_aligned_item(t: Seq<u32>, v: Seq<Item>, i: int, j: int, p: int, q: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= q < v.len(),
        v[q].start <= p < v[q].end,
        p < j,
        aligned(v, j, p),
    ensures
        v[q].start == p || v[q].kind == Part::S,
{
    hide(items_tile);
    if in_s(v, p) {
        let r = choose|r: int| 0 <= r < v.len() && #[trigger] v[r].kind == Part::S && v[r].start < p < v[r].end;
        if r < q {
            lemma_after(t, v, i, j, r, q);
        } else if r > q {
            lemma_after(t, v, i, j, q, r);
        }
    } else {
        let r = choose|r: int| 0 <= r < v.len() && #[trigger] v[r].start == p;
        if r < q {
            lemma_after(t, v, i, j, r, q);
            lemma_tile_at(t, v, i, j, r);
        } else if r > q {
            lemma_after(t, v, i, j, q, r);
        }
    }
}

/// A tiling of a non-empty span has an item.
pub proof fn lemma_tile_nonempty(t: Seq<u32>, v: Seq<Item>, i: int, j: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        i < j,
    ensures
        v.len() > 0,
{
}

/// The items start in order.
pub proof fn lemma_starts_mono(t: Seq<u32>, v: Seq<Item>, i: int, j: int, a: int, b: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= a < b < v.len(),
    ensures
        v[a].start < v[b].start,
    decreases b - a,
{
    hide(items_tile);
    lemma_tile_at(t, v, i, j, a);
    if a + 1 < b {
        lemma_starts_mono(t, v, i, j, a + 1, b);
    }
}

/// A run of pieces of the subset from an aligned position ends at an aligned position.
pub proof fn lemma_star_aligned(t: Seq<u32>, v: Seq<Item>, i: int, j: int, p: int, a: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= p <= a <= j <= t.len(),
        aligned(v, j, p),
        in_star(sub_piece(), t.subrange(p, a)),
    ensures
        aligned(v, j, a),
    decreases a - p,
{
    hide(items_tile);
    hide(sub_piece);
    if p < a {
        let s = t.subrange(p, a);
        let k = choose|k: int| 1 <= k <= s.len() && #[trigger] sub_piece()(s.subrange(0, k)) && in_star(sub_piece(), s.subrange(k, s.len() as int));
        assert(s.subrange(0, k) =~= t.subrange(p, p + k));
        assert(s.subrange(k, s.len() as int) =~= t.subrange(p + k, a));
        lemma_piece_aligned(t, v, i, j, p, p + k);
        lemma_star_aligned(t, v, i, j, p + k, a);
    }
}

/// A [71] `GEDecl` named `n` is a [29] `markupdecl`.
pub proof fn lemma_ge_named_markup(n: Seq<u32>, w: Seq<u32>)
    requires
        p_name_grammar()(n),
        ge_decl_named(n)(w),
    ensures
        p_ge_decl()(w),
        p_markupdecl()(w),
{
    let rest = cat(p_s(), cat(pruvo_xml_spec::entity_decl::p_entity_def(), cat(opt(p_s()), lit(str(">")))));
    assert(crate::seq::sub_lang(lit(n), p_name_grammar()));
    assert(crate::seq::sub_lang(rest, rest));
    assert(crate::seq::sub_lang(p_s(), p_s()));
    assert(crate::seq::sub_lang(lit(str("<!ENTITY")), lit(str("<!ENTITY"))));
    crate::seq::lemma_cat_sub(lit(n), p_name_grammar(), rest, rest);
    crate::seq::lemma_cat_sub(p_s(), p_s(), cat(lit(n), rest), cat(p_name_grammar(), rest));
    crate::seq::lemma_cat_sub(lit(str("<!ENTITY")), lit(str("<!ENTITY")), cat(p_s(), cat(lit(n), rest)), cat(p_s(), cat(p_name_grammar(), rest)));
    assert(p_entity_decl()(w));
}

/// A [71] `GEDecl` named `n` after a prefix of the subset that is an `intSubset` is one of the
/// subset's declaration items.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ge_item(t: Seq<u32>, v: Seq<Item>, i: int, j: int, a: int, n: Seq<u32>) -> (q: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= a <= j <= t.len(),
        p_name_grammar()(n),
        p_int_subset()(t.subrange(i, a)),
        cat(ge_decl_named(n), p_int_subset())(t.subrange(a, j)),
    ensures
        0 <= q < v.len(),
        v[q].kind == Part::Decl,
        v[q].start == a,
        ge_decl_named(n)(t.subrange(a, v[q].end as int)),
{
    hide(items_tile);
    hide(p_markupdecl);
    hide(ge_decl_named);
    let a2 = lemma_mid(ge_decl_named(n), p_int_subset(), t, a, j);
    lemma_ge_named_markup(n, t.subrange(a, a2));
    lemma_markupdecl_prefixes();
    assert(char_at(p_markupdecl(), 0, |x: u32| x == 0x3C));
    assert(t.subrange(a, a2)[0] == t[a]);
    assert(a < j);
    lemma_tile_nonempty(t, v, i, j);
    lemma_tile_at(t, v, i, j, 0);
    assert(aligned(v, j, i));
    assert(p_int_subset() == star(sub_piece()));
    lemma_star_aligned(t, v, i, j, i, a);
    let q = lemma_item_of(t, v, i, j, a, 0);
    lemma_tile_at(t, v, i, j, q);
    lemma_aligned_item(t, v, i, j, a, q);
    if v[q].kind == Part::S {
        assert(space()(t[a]));
    }
    assert(v[q].start == a);
    assert(v[q].kind == Part::Decl);
    let e = v[q].end as int;
    lemma_markupdecl_det(anything());
    reveal(det2);
    assert(anything()(t.subrange(a2, a2)));
    assert(anything()(t.subrange(e, e)));
    assert(starts(anything(), t, a2));
    assert(starts(anything(), t, e));
    assert(a2 == e);
    q
}

// --- Subsets without parameter-entity references ------------------------------------------------

/// A piece of [28b] `intSubset` without parameter-entity references.
pub open spec fn isw_piece() -> Lang {
    alt(p_markupdecl(), p_s())
}

/// A `markupdecl` piece from an aligned place is the declaration item that starts there.
pub proof fn lemma_decl_piece(t: Seq<u32>, v: Seq<Item>, i: int, j: int, p: int, p2: int) -> (q: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= p < p2 <= j <= t.len(),
        aligned(v, j, p),
        p_markupdecl()(t.subrange(p, p2)),
    ensures
        0 <= q < v.len(),
        v[q].start == p,
        v[q].end == p2,
        v[q].kind == Part::Decl,
{
    hide(items_tile);
    hide(p_markupdecl);
    lemma_tile_nonempty(t, v, i, j);
    lemma_tile_at(t, v, i, j, 0);
    let q = lemma_item_of(t, v, i, j, p, 0);
    lemma_tile_at(t, v, i, j, q);
    lemma_aligned_item(t, v, i, j, p, q);
    let w = t.subrange(p, p2);
    assert(w[0] == t[p]);
    lemma_markupdecl_prefixes();
    assert(char_at(p_markupdecl(), 0, |x: u32| x == 0x3C));
    assert(t[p] == 0x3C);
    assert(v[q].start == p);
    assert(v[q].kind == Part::Decl);
    let e = v[q].end as int;
    lemma_markupdecl_det(anything());
    reveal(det2);
    assert(p_markupdecl()(t.subrange(p, e)));
    assert(anything()(t.subrange(p2, p2)));
    assert(anything()(t.subrange(e, e)));
    assert(starts(anything(), t, p2));
    assert(starts(anything(), t, e));
    q
}

/// The items of a tiling start before its end.
pub proof fn lemma_item_before_end(t: Seq<u32>, v: Seq<Item>, i: int, j: int, q: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= j <= t.len(),
        0 <= q < v.len(),
    ensures
        i <= v[q].start < j,
{
    hide(items_tile);
    lemma_ipos_bounds(t, v, i, j, q);
}

/// A split into pieces without parameter-entity references, from an aligned place, has no
/// parameter-entity reference item after that place.
proof fn lemma_isw_walk(t: Seq<u32>, v: Seq<Item>, i: int, j: int, p: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= p <= j <= t.len(),
        aligned(v, j, p),
        in_star(isw_piece(), t.subrange(p, j)),
    ensures
        forall|q: int| 0 <= q < v.len() && v[q].start >= p ==> #[trigger] v[q].kind != Part::PERef,
    decreases j - p,
{
    hide(items_tile);
    hide(p_markupdecl);
    assert forall|q: int| 0 <= q < v.len() && v[q].start >= p implies #[trigger] v[q].kind != Part::PERef by {
        lemma_item_before_end(t, v, i, j, q);
        let s = t.subrange(p, j);
        let k = choose|k: int| 1 <= k <= s.len() && #[trigger] isw_piece()(s.subrange(0, k)) && in_star(isw_piece(), s.subrange(k, s.len() as int));
        let p2 = p + k;
        let w = t.subrange(p, p2);
        assert(s.subrange(0, k) =~= w);
        assert(s.subrange(k, s.len() as int) =~= t.subrange(p2, j));
        assert(sub_piece()(w));
        lemma_piece_aligned(t, v, i, j, p, p2);
        lemma_isw_walk(t, v, i, j, p2);
        lemma_tile_at(t, v, i, j, q);
        lemma_item_facts(t, v[q]);
        if v[q].start < p2 && v[q].kind == Part::PERef {
            let y = v[q].start as int;
            if p_markupdecl()(w) {
                let q0 = lemma_decl_piece(t, v, i, j, p, p2);
                if q < q0 {
                    lemma_starts_mono(t, v, i, j, q, q0);
                } else if q > q0 {
                    lemma_after(t, v, i, j, q0, q);
                }
            } else {
                assert(p_s()(w));
                lemma_plus_class(space(), w);
                assert(w[y - p] == t[y]);
            }
        }
    }
}

/// The items `v[a..b]`, none a parameter-entity reference, are a run of pieces without one.
proof fn lemma_items_isw(t: Seq<u32>, v: Seq<Item>, i: int, j: int, a: int, b: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= j <= t.len(),
        0 <= a <= b <= v.len(),
        forall|q: int| a <= q < b ==> #[trigger] v[q].kind != Part::PERef,
    ensures
        ipos(v, j, a) <= ipos(v, j, b),
        in_star(isw_piece(), t.subrange(ipos(v, j, a), ipos(v, j, b))),
    decreases b - a,
{
    hide(items_tile);
    lemma_ipos_bounds(t, v, i, j, a);
    lemma_ipos_bounds(t, v, i, j, b);
    if a < b {
        lemma_items_isw(t, v, i, j, a + 1, b);
        lemma_tile_at(t, v, i, j, a);
        let p = v[a].start as int;
        let e = v[a].end as int;
        assert(ipos(v, j, a + 1) == e);
        let w = t.subrange(p, ipos(v, j, b));
        assert(part_lang(v[a].kind)(t.subrange(p, e)));
        assert(v[a].kind != Part::PERef);
        assert(isw_piece()(t.subrange(p, e)));
        assert(w.subrange(0, e - p) =~= t.subrange(p, e));
        assert(w.subrange(e - p, w.len() as int) =~= t.subrange(e, ipos(v, j, b)));
    } else {
        assert(t.subrange(ipos(v, j, a), ipos(v, j, b)).len() == 0);
    }
}

/// The internal subset `t[i..j]` has no parameter-entity references (`(markupdecl | S)*`,
/// `entities::int_subset_without_pe`) exactly when none of its items is one.
pub proof fn lemma_isw_iff(t: Seq<u32>, v: Seq<Item>, i: int, j: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= j <= t.len(),
    ensures
        star(isw_piece())(t.subrange(i, j)) == (forall|q: int| 0 <= q < v.len() ==> #[trigger] v[q].kind != Part::PERef),
{
    hide(items_tile);
    if star(isw_piece())(t.subrange(i, j)) {
        if i < j {
            lemma_tile_nonempty(t, v, i, j);
            lemma_tile_at(t, v, i, j, 0);
        }
        assert(aligned(v, j, i));
        lemma_isw_walk(t, v, i, j, i);
        assert forall|q: int| 0 <= q < v.len() implies #[trigger] v[q].kind != Part::PERef by {
            lemma_item_before_end(t, v, i, j, q);
        }
    }
    if forall|q: int| 0 <= q < v.len() ==> #[trigger] v[q].kind != Part::PERef {
        lemma_items_isw(t, v, i, j, 0, v.len() as int);
        if v.len() > 0 {
            lemma_tile_at(t, v, i, j, 0);
        } else {
            reveal(items_tile);
        }
        assert(ipos(v, j, 0) == i);
    }
}

/// Whether none of the items `v` of the subset `t[i..j]` is a parameter-entity reference. At most
/// `j - i + 1` steps.
#[allow(unused_variables)]
pub fn no_peref(t: &[u32], v: &[Item], i: usize, j: usize) -> (r: (bool, Ghost<nat>))
    requires
        items_tile(t@, v@, i as int, j as int, subset_kind()),
        i <= j <= t@.len(),
    ensures
        r.0 == (forall|q: int| 0 <= q < v@.len() ==> #[trigger] v@[q].kind != Part::PERef),
        r.1@ <= j - i + 1,
{
    hide(items_tile);
    let mut q: usize = 0;
    while q < v.len()
        invariant
            items_tile(t@, v@, i as int, j as int, subset_kind()),
            i <= j <= t@.len(),
            q <= v@.len(),
            q > 0 ==> ipos(v@, j as int, q as int) - i >= q,
            forall|q2: int| 0 <= q2 < q ==> #[trigger] v@[q2].kind != Part::PERef,
        decreases v@.len() - q,
    {
        proof {
            lemma_tile_at(t@, v@, i as int, j as int, q as int);
            lemma_ipos_bounds(t@, v@, i as int, j as int, q as int);
        }
        if let Part::PERef = v[q].kind {
            return (false, Ghost(q as nat + 1));
        }
        proof {
            lemma_tile_at(t@, v@, i as int, j as int, 0);
        }
        q += 1;
    }
    proof {
        lemma_ipos_bounds(t@, v@, i as int, j as int, q as int);
    }
    (true, Ghost(q as nat + 1))
}

// --- The name of a general-entity declaration ------------------------------------------------------------

/// The shape of a [71] `GEDecl` `w`: `<!ENTITY`, white space up to `r.0`, the name `w[r.0..r.1]`
/// (a run of name characters), then white space; and it is the declaration of that name.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ge_shape(w: Seq<u32>) -> (r: (int, int))
    requires
        p_ge_decl()(w),
    ensures
        8 < r.0 < r.1 < w.len(),
        w.subrange(0, 8) == str("<!ENTITY"),
        forall|y: int| 8 <= y < r.0 ==> space()(#[trigger] w[y]),
        !space()(w[r.0]),
        w[r.0] != 0x25,
        forall|y: int| r.0 <= y < r.1 ==> p_name_char(#[trigger] w[y]),
        space()(w[r.1]),
        !p_name_char(w[r.1]),
        p_name_grammar()(w.subrange(r.0, r.1)),
        ge_decl_named(w.subrange(r.0, r.1))(w),
{
    reveal_strlit("<!ENTITY");
    reveal_strlit(">");
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    let gt = cat(opt(p_s()), lit(str(">")));
    let d = pruvo_xml_spec::entity_decl::p_entity_def();
    let t3 = cat(p_s(), cat(d, gt));
    let t2 = cat(p_name_grammar(), t3);
    lemma_cat_lit_left(str("<!ENTITY"), cat(p_s(), t2), w);
    let q1 = lemma_mid(p_s(), t2, w, 8, n);
    let q2 = lemma_mid(p_name_grammar(), t3, w, q1, n);
    let q3 = lemma_mid(p_s(), cat(d, gt), w, q2, n);
    lemma_plus_class(space(), w.subrange(8, q1));
    lemma_plus_class(space(), w.subrange(q2, q3));
    let nm = w.subrange(q1, q2);
    lemma_name_grammar(nm);
    assert forall|y: int| 8 <= y < q1 implies space()(#[trigger] w[y]) by {
        assert(w.subrange(8, q1)[y - 8] == w[y]);
    }
    assert forall|y: int| q1 <= y < q2 implies p_name_char(#[trigger] w[y]) by {
        assert(nm[y - q1] == w[y]);
        if y > q1 {
            assert(p_name_char(nm[y - q1]));
        }
    }
    assert(nm[0] == w[q1]);
    assert(w.subrange(q2, q3)[0] == w[q2]);
    assert(lit(nm)(nm));
    let named_tail = cat(lit(nm), t3);
    crate::seq::lemma_cat_at(lit(nm), t3, w, q1, q2, n);
    crate::seq::lemma_cat_at(p_s(), named_tail, w, 8, q1, n);
    assert(w.subrange(0, 8) =~= str("<!ENTITY"));
    crate::seq::lemma_cat_at(lit(str("<!ENTITY")), cat(p_s(), named_tail), w, 0, 8, n);
    (q1, q2)
}

/// The shape of a [72] `PEDecl` `w`: `<!ENTITY`, white space up to `q`, then `%`.
proof fn lemma_pe_shape(w: Seq<u32>) -> (q: int)
    requires
        p_pe_decl()(w),
    ensures
        8 < q < w.len(),
        forall|y: int| 8 <= y < q ==> space()(#[trigger] w[y]),
        w[q] == 0x25,
{
    reveal_strlit("<!ENTITY");
    reveal_strlit("%");
    assert(str("%") =~= seq![0x25u32]);
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    let rest = cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(pruvo_xml_spec::entity_decl::p_pe_def(), cat(opt(p_s()), lit(str(">")))))));
    let pct = cat(lit(str("%")), rest);
    lemma_cat_lit_left(str("<!ENTITY"), cat(p_s(), pct), w);
    let q = lemma_mid(p_s(), pct, w, 8, n);
    lemma_plus_class(space(), w.subrange(8, q));
    assert forall|y: int| 8 <= y < q implies space()(#[trigger] w[y]) by {
        assert(w.subrange(8, q)[y - 8] == w[y]);
    }
    crate::seq::lemma_lit_char(str("%"), rest, w, q, n, 0);
    q
}

/// The name of a [71] `GEDecl` named `n` is `n`: the only name it declares.
pub proof fn lemma_ge_named_eq(n: Seq<u32>, w: Seq<u32>, r: (int, int))
    requires
        p_name_grammar()(n),
        ge_decl_named(n)(w),
        8 < r.0 < r.1 < w.len(),
        forall|y: int| 8 <= y < r.0 ==> space()(#[trigger] w[y]),
        !space()(w[r.0]),
        forall|y: int| r.0 <= y < r.1 ==> p_name_char(#[trigger] w[y]),
        !p_name_char(w[r.1]),
    ensures
        n == w.subrange(r.0, r.1),
{
    reveal_strlit("<!ENTITY");
    let m = w.len() as int;
    assert(w.subrange(0, m) =~= w);
    let rest = cat(p_s(), cat(pruvo_xml_spec::entity_decl::p_entity_def(), cat(opt(p_s()), lit(str(">")))));
    lemma_cat_lit_left(str("<!ENTITY"), cat(p_s(), cat(lit(n), rest)), w);
    let r1 = lemma_mid(p_s(), cat(lit(n), rest), w, 8, m);
    lemma_plus_class(space(), w.subrange(8, r1));
    crate::seq::lemma_cat_lit(n, rest, w, r1, m);
    let r2 = r1 + n.len();
    let r3 = lemma_mid(p_s(), cat(pruvo_xml_spec::entity_decl::p_entity_def(), cat(opt(p_s()), lit(str(">")))), w, r2, m);
    lemma_plus_class(space(), w.subrange(r2, r3));
    assert(w.subrange(r2, r3)[0] == w[r2]);
    lemma_name_grammar(n);
    assert(w.subrange(r1, r2)[0] == w[r1]);
    if r1 < r.0 {
        assert(space()(w[r1]));
        assert(w.subrange(r1, r2) == n);
    }
    if r1 > r.0 {
        assert(w.subrange(8, r1)[r.0 - 8] == w[r.0]);
    }
    assert(r1 == r.0);
    if r2 < r.1 {
        assert(p_name_char(w[r2]));
    }
    if r2 > r.1 {
        assert(w.subrange(r1, r2)[r.1 - r1] == w[r.1]);
        assert(p_name_char(n[r.1 - r1]));
    }
    assert(r2 == r.1);
}

/// No general-entity declaration in `w` when its white space after `<!ENTITY` is missing, runs to
/// the end, or is followed by `%`.
proof fn lemma_ge_none(w: Seq<u32>, k: int)
    requires
        8 <= k <= w.len(),
        forall|y: int| 8 <= y < k ==> space()(#[trigger] w[y]),
        k < w.len() ==> !space()(w[k]),
        k == 8 || k == w.len() || w[k] == 0x25,
    ensures
        forall|n: Seq<u32>| !(p_name_grammar()(n) && #[trigger] ge_decl_named(n)(w)),
{
    assert forall|n: Seq<u32>| !(p_name_grammar()(n) && #[trigger] ge_decl_named(n)(w)) by {
        if p_name_grammar()(n) && ge_decl_named(n)(w) {
            lemma_ge_named_markup(n, w);
            let r = lemma_ge_shape(w);
            if k < r.0 {
                assert(space()(w[k]));
            }
            if k > r.0 {
                assert(space()(w[r.0]));
            }
        }
    }
}

/// A declaration `w` that opens with `<!ENTITY`, white space up to `k`, then neither white space
/// nor `%`, and the name characters up to `e`: the declaration of the general entity `w[k..e]`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_ge_found(w: Seq<u32>, k: int, e: int)
    requires
        p_markupdecl()(w),
        w.len() > 10,
        w.subrange(0, 8) == str("<!ENTITY"),
        8 < k <= e <= w.len(),
        k < w.len(),
        forall|y: int| 8 <= y < k ==> space()(#[trigger] w[y]),
        !space()(w[k]),
        w[k] != 0x25,
        forall|y: int| k <= y < e ==> p_name_char(#[trigger] w[y]),
        e < w.len() ==> !p_name_char(w[e]),
    ensures
        k < e < w.len(),
        p_name_grammar()(w.subrange(k, e)),
        ge_decl_named(w.subrange(k, e))(w),
        forall|n: Seq<u32>| p_name_grammar()(n) && #[trigger] ge_decl_named(n)(w) ==> n == w.subrange(k, e),
{
    reveal_strlit("<!ENTITY");
    assert(str("<!ENTITY") =~= seq![0x3Cu32, 0x21, 0x45, 0x4E, 0x54, 0x49, 0x54, 0x59]);
    lemma_markupdecl_prefixes();
    assert(w[1] == 0x21 && w[2] == 0x45 && w[3] == 0x4E) by {
        assert(w.subrange(0, 8)[1] == w[1] && w.subrange(0, 8)[2] == w[2] && w.subrange(0, 8)[3] == w[3]);
    }
    assert(char_at(pruvo_xml_spec::element_decl::p_element_decl(), 3, |x: u32| x == 0x4C));
    assert(char_at(pruvo_xml_spec::attlist::p_attlist_decl(), 2, |x: u32| x == 0x41));
    assert(char_at(pruvo_xml_spec::notation::p_notation_decl(), 2, |x: u32| x == 0x4E));
    assert(char_at(pruvo_xml_spec::pi::p_pi(), 1, |x: u32| x == 0x3F));
    assert(char_at(pruvo_xml_spec::comment::p_comment(), 2, |x: u32| x == 0x2D));
    assert(p_entity_decl()(w));
    if p_pe_decl()(w) {
        let q = lemma_pe_shape(w);
        if k < q {
            assert(space()(w[k]));
        }
        if k > q {
            assert(space()(w[q]));
        }
    }
    assert(p_ge_decl()(w));
    let r = lemma_ge_shape(w);
    if k < r.0 {
        assert(space()(w[k]));
    }
    if k > r.0 {
        assert(space()(w[r.0]));
    }
    assert(k == r.0);
    if e < r.1 {
        assert(p_name_char(w[e]));
    }
    if e > r.1 {
        assert(p_name_char(w[r.1]));
    }
    assert(e == r.1);
    assert forall|n: Seq<u32>| p_name_grammar()(n) && #[trigger] ge_decl_named(n)(w) implies n == w.subrange(k, e) by {
        lemma_ge_named_eq(n, w, r);
    }
}

/// No general-entity declaration in `w` when it does not open with `<!ENTITY`.
proof fn lemma_ge_open(w: Seq<u32>, z: int, c: u32)
    requires
        0 <= z < 8,
        z < w.len(),
        str("<!ENTITY")[z] == c,
        w[z] != c,
    ensures
        forall|n: Seq<u32>| !(p_name_grammar()(n) && #[trigger] ge_decl_named(n)(w)),
{
    assert forall|n: Seq<u32>| !(p_name_grammar()(n) && #[trigger] ge_decl_named(n)(w)) by {
        if p_name_grammar()(n) && ge_decl_named(n)(w) {
            lemma_ge_named_markup(n, w);
            let r = lemma_ge_shape(w);
            assert(w.subrange(0, 8)[z] == w[z]);
        }
    }
}

/// The name of the declaration item `t[a..b]`, when it is a [71] `GEDecl`: `Some((s, e))`, its
/// name at `t[s..e]`; `None` when it declares no general entity. At most `2 * (b - a) + 12` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub fn ge_item_name(t: &[u32], a: usize, b: usize) -> (res: (Option<(usize, usize)>, Ghost<nat>))
    requires
        a < b <= t@.len(),
        p_markupdecl()(t@.subrange(a as int, b as int)),
    ensures
        res.0 is Some == exists|n: Seq<u32>| p_name_grammar()(n) && #[trigger] ge_decl_named(n)(t@.subrange(a as int, b as int)),
        res.0 is Some ==> b - a >= 11,
        res.0 matches Some((s, e)) ==> a < s < e < b && p_name_grammar()(t@.subrange(s as int, e as int)) && ge_decl_named(
            t@.subrange(s as int, e as int),
        )(t@.subrange(a as int, b as int)) && forall|n: Seq<u32>|
            p_name_grammar()(n) && #[trigger] ge_decl_named(n)(t@.subrange(a as int, b as int)) ==> n == t@.subrange(s as int, e as int),
        res.1@ <= 2 * (b - a) + 12,
{
    hide(p_markupdecl);
    hide(ge_decl_named);
    let ghost w = t@.subrange(a as int, b as int);
    proof {
        reveal_strlit("<!ENTITY");
        assert(str("<!ENTITY") =~= seq![0x3Cu32, 0x21, 0x45, 0x4E, 0x54, 0x49, 0x54, 0x59]);
    }
    if b - a < 11 {
        proof {
            assert forall|n: Seq<u32>| !(p_name_grammar()(n) && #[trigger] ge_decl_named(n)(w)) by {
                if p_name_grammar()(n) && ge_decl_named(n)(w) {
                    lemma_ge_named_markup(n, w);
                    let r = lemma_ge_shape(w);
                }
            }
        }
        return (None, Ghost(1));
    }
    let open: [u32; 8] = [0x3C, 0x21, 0x45, 0x4E, 0x54, 0x49, 0x54, 0x59];
    let mut z: usize = 0;
    while z < 8
        invariant
            z <= 8,
            a + 11 <= b <= t@.len(),
            w == t@.subrange(a as int, b as int),
            open@ =~= seq![0x3Cu32, 0x21, 0x45, 0x4E, 0x54, 0x49, 0x54, 0x59],
            str("<!ENTITY") =~= seq![0x3Cu32, 0x21, 0x45, 0x4E, 0x54, 0x49, 0x54, 0x59],
            forall|y: int| 0 <= y < z ==> #[trigger] t@[a + y] == open@[y],
        decreases 8 - z,
    {
        if t[a + z] != open[z] {
            proof {
                assert(w[z as int] == t@[a + z]);
                lemma_ge_open(w, z as int, open@[z as int]);
            }
            return (None, Ghost(z as nat + 2));
        }
        z += 1;
    }
    proof {
        assert(w.subrange(0, 8) =~= str("<!ENTITY")) by {
            assert forall|y: int| 0 <= y < 8 implies w.subrange(0, 8)[y] == str("<!ENTITY")[y] by {
                assert(w[y] == t@[a + y]);
            }
        }
    }
    let mut k = a + 8;
    while k < b && is_space(t[k])
        invariant
            a + 8 <= k <= b <= t@.len(),
            forall|y: int| a + 8 <= y < k ==> space()(#[trigger] t@[y]),
        decreases b - k,
    {
        k += 1;
    }
    proof {
        assert forall|y: int| 8 <= y < k - a implies space()(#[trigger] w[y]) by {
            assert(w[y] == t@[a + y]);
        }
        if k < b {
            assert(w[k - a] == t@[k as int]);
        }
    }
    if k == a + 8 || k == b || t[k] == 0x25 {
        proof {
            lemma_ge_none(w, k - a);
        }
        return (None, Ghost((2 * (k - a) + 3) as nat));
    }
    let mut e = k;
    while e < b && is_name_char(t[e])
        invariant
            k <= e <= b <= t@.len(),
            forall|y: int| k <= y < e ==> p_name_char(#[trigger] t@[y]),
        decreases b - e,
    {
        e += 1;
    }
    proof {
        assert forall|y: int| k - a <= y < e - a implies p_name_char(#[trigger] w[y]) by {
            assert(w[y] == t@[a + y]);
        }
        if e < b {
            assert(w[e - a] == t@[e as int]);
        }
        reveal(p_markupdecl);
        lemma_ge_found(w, k - a, e - a);
        assert(w.subrange(k - a, e - a) =~= t@.subrange(k as int, e as int));
    }
    (Some((k, e)), Ghost((2 * (e - a) + 4) as nat))
}

// --- The names the subset declares ------------------------------------------------------------------------

/// Where item `q` starts, or the end `j` after the last.
pub open spec fn ipos(v: Seq<Item>, j: int, q: int) -> int {
    if q < v.len() {
        v[q].start as int
    } else {
        j
    }
}

/// Item starts lie inside the subset.
pub proof fn lemma_ipos_bounds(t: Seq<u32>, v: Seq<Item>, i: int, j: int, x: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= j <= t.len(),
        0 <= x <= v.len(),
    ensures
        i <= ipos(v, j, x) <= j,
        x < v.len() ==> ipos(v, j, x) < j,
{
    hide(items_tile);
    if x < v.len() {
        lemma_tile_at(t, v, i, j, 0);
        let l = (v.len() - 1) as int;
        lemma_tile_at(t, v, i, j, l);
        if x < l {
            lemma_after(t, v, i, j, x, l);
        }
        if x > 0 {
            lemma_starts_mono(t, v, i, j, 0, x);
        }
        lemma_tile_at(t, v, i, j, x);
    }
}

/// The items `v[a..b]` are a run of pieces of [28b] `intSubset`.
pub proof fn lemma_items_star(t: Seq<u32>, v: Seq<Item>, i: int, j: int, a: int, b: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= j <= t.len(),
        0 <= a <= b <= v.len(),
    ensures
        ipos(v, j, a) <= ipos(v, j, b),
        in_star(sub_piece(), t.subrange(ipos(v, j, a), ipos(v, j, b))),
    decreases b - a,
{
    hide(items_tile);
    lemma_ipos_bounds(t, v, i, j, a);
    lemma_ipos_bounds(t, v, i, j, b);
    if a < b {
        lemma_items_star(t, v, i, j, a + 1, b);
        lemma_tile_at(t, v, i, j, a);
        let p = v[a].start as int;
        let e = v[a].end as int;
        assert(ipos(v, j, a + 1) == e);
        let w = t.subrange(p, ipos(v, j, b));
        assert(part_lang(v[a].kind)(t.subrange(p, e)));
        assert(sub_piece()(t.subrange(p, e)));
        assert(w.subrange(0, e - p) =~= t.subrange(p, e));
        assert(w.subrange(e - p, w.len() as int) =~= t.subrange(e, ipos(v, j, b)));
    } else {
        assert(t.subrange(ipos(v, j, a), ipos(v, j, b)).len() == 0);
    }
}

/// The internal subset `t[i..j]` declares the general entity `n` in a declaration of its own
/// exactly when one of its declaration items is a `GEDecl` named `n`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_declared_iff(t: Seq<u32>, v: Seq<Item>, i: int, j: int, n: Seq<u32>)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= j <= t.len(),
    ensures
        ge_declared_in(t.subrange(i, j), n) == (p_name_grammar()(n) && exists|q: int|
            0 <= q < v.len() && v[q].kind == Part::Decl && #[trigger] ge_decl_named(n)(t.subrange(v[q].start as int, v[q].end as int))),
{
    hide(items_tile);
    hide(ge_decl_named);
    let x = t.subrange(i, j);
    let ge = ge_decl_named(n);
    let is = p_int_subset();
    assert(is == star(sub_piece()));
    if ge_declared_in(x, n) {
        assert(x.subrange(0, x.len() as int) =~= x);
        let a = lemma_mid(is, cat(ge, is), t, i, j);
        let q = lemma_ge_item(t, v, i, j, a, n);
    }
    if p_name_grammar()(n) && exists|q: int| 0 <= q < v.len() && v[q].kind == Part::Decl && #[trigger] ge_decl_named(n)(t.subrange(v[q].start as int, v[q].end as int)) {
        let q = choose|q: int| 0 <= q < v.len() && v[q].kind == Part::Decl && #[trigger] ge_decl_named(n)(t.subrange(v[q].start as int, v[q].end as int));
        lemma_tile_at(t, v, i, j, q);
        lemma_tile_at(t, v, i, j, (v.len() - 1) as int);
        lemma_items_star(t, v, i, j, 0, q);
        lemma_items_star(t, v, i, j, q + 1, v.len() as int);
        assert(ipos(v, j, 0) == i);
        assert(ipos(v, j, q + 1) == v[q].end);
        assert(ipos(v, j, v.len() as int) == j);
        crate::seq::lemma_cat_at(ge, is, t, v[q].start as int, v[q].end as int, j);
        crate::seq::lemma_cat_at(is, cat(ge, is), t, i, v[q].start as int, j);
    }
}

/// The names of the general entities that the internal subset `t[i..j]` (with its items `v`)
/// declares in declarations of its own, as spans of `t`, one per declaration. At most
/// `16 * (j - i) + 1` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
#[allow(unused_variables)] // `i` and `j` are used by the contract and the proof only
pub fn declared_list(t: &[u32], v: &[Item], i: usize, j: usize) -> (r: (Vec<Att>, Ghost<nat>))
    requires
        items_tile(t@, v@, i as int, j as int, subset_kind()),
        i <= j <= t@.len(),
    ensures
        spans_ok(t@, r.0@, 0, r.0@.len() as int),
        r.0@.len() <= j - i,
        wrange(r.0@, 0, r.0@.len() as int) <= 3 * (j - i),
        forall|n: Seq<u32>| #[trigger] in_list(t@, r.0@, n) == ge_declared_in(t@.subrange(i as int, j as int), n),
        r.1@ <= 16 * (j - i) + 1,
{
    hide(items_tile);
    hide(ge_decl_named);
    let mut out: Vec<Att> = Vec::new();
    let mut q: usize = 0;
    let ghost mut cost: nat = 0;
    proof {
        if v@.len() > 0 {
            lemma_tile_at(t@, v@, i as int, j as int, 0);
        }
    }
    while q < v.len()
        invariant
            items_tile(t@, v@, i as int, j as int, subset_kind()),
            i <= j <= t@.len(),
            q <= v@.len(),
            out@.len() <= q,
            q < v@.len() ==> i <= v@[q as int].start,
            q > 0 ==> ipos(v@, j as int, q as int) - i >= q,
            q == 0 ==> ipos(v@, j as int, q as int) == i || v@.len() == 0,
            spans_ok(t@, out@, 0, out@.len() as int),
            forall|x: int| 0 <= x < out@.len() ==> p_name_grammar()(#[trigger] att_name(t@, out@[x])) && exists|q2: int|
                0 <= q2 < q && v@[q2].kind == Part::Decl && #[trigger] ge_decl_named(att_name(t@, out@[x]))(
                    t@.subrange(v@[q2].start as int, v@[q2].end as int),
                ),
            forall|q2: int, n: Seq<u32>|
                0 <= q2 < q && v@[q2].kind == Part::Decl && p_name_grammar()(n) && #[trigger] ge_decl_named(n)(
                    t@.subrange(v@[q2].start as int, v@[q2].end as int),
                ) ==> in_list(t@, out@, n),
            cost <= 16 * (ipos(v@, j as int, q as int) - i),
            wrange(out@, 0, out@.len() as int) <= 3 * (ipos(v@, j as int, q as int) - i),
            out@.len() <= ipos(v@, j as int, q as int) - i,
        decreases v@.len() - q,
    {
        proof {
            lemma_tile_at(t@, v@, i as int, j as int, q as int);
            if q > 0 {
                lemma_tile_at(t@, v@, i as int, j as int, q as int - 1);
            }
        }
        let it = v[q];
        let ghost out0 = out@;
        if let Part::Decl = it.kind {
            proof {
                assert(part_lang(Part::Decl) == p_markupdecl());
            }
            let (nm, Ghost(c1)) = ge_item_name(t, it.start, it.end);
            if let Some((s, e)) = nm {
                {
                    out.push(Att { start: s, name_end: e, end: e });
                    proof {
                        crate::peids::lemma_wrange_push(out0, Att { start: s, name_end: e, end: e }, out0.len() as int);
                        assert(wrange(out@, 0, out@.len() as int) == wrange(out0, 0, out0.len() as int) + w1(out@, out0.len() as int));
                        assert(att_name(t@, out@[out@.len() - 1]) =~= t@.subrange(s as int, e as int));
                        assert forall|x: int| 0 <= x < out@.len() implies p_name_grammar()(#[trigger] att_name(t@, out@[x])) && exists|q2: int|
                            0 <= q2 < q + 1 && v@[q2].kind == Part::Decl && #[trigger] ge_decl_named(att_name(t@, out@[x]))(
                                t@.subrange(v@[q2].start as int, v@[q2].end as int),
                            ) by {
                            if x < out0.len() {
                                assert(out@[x] == out0[x]);
                            } else {
                                assert(ge_decl_named(att_name(t@, out@[x]))(t@.subrange(v@[q as int].start as int, v@[q as int].end as int)));
                            }
                        }
                        assert forall|q2: int, n: Seq<u32>|
                            0 <= q2 < q + 1 && v@[q2].kind == Part::Decl && p_name_grammar()(n) && #[trigger] ge_decl_named(n)(
                                t@.subrange(v@[q2].start as int, v@[q2].end as int),
                            ) implies in_list(t@, out@, n) by {
                            if q2 < q {
                                assert(in_list(t@, out0, n));
                                let x = choose|x: int| 0 <= x < out0.len() && #[trigger] att_name(t@, out0[x]) == n;
                                assert(out@[x] == out0[x]);
                            } else {
                                assert(att_name(t@, out@[out0.len() as int]) == n);
                            }
                        }
                    }
                }
            } else {
                {
                    proof {
                        assert forall|q2: int, n: Seq<u32>|
                            0 <= q2 < q + 1 && v@[q2].kind == Part::Decl && p_name_grammar()(n) && #[trigger] ge_decl_named(n)(
                                t@.subrange(v@[q2].start as int, v@[q2].end as int),
                            ) implies in_list(t@, out@, n) by {
                            if q2 == q {
                                assert(false);
                            }
                        }
                    }
                }
            }
            proof {
                cost = cost + c1 + 2;
            }
        } else {
            proof {
                cost = cost + 1;
            }
        }
        proof {
            assert(ipos(v@, j as int, q + 1) == it.end);
            assert(16 * (ipos(v@, j as int, q as int) - i) + 2 * (it.end - it.start) + 14 <= 16 * (it.end - i));
        }
        q += 1;
    }
    proof {
        assert forall|n: Seq<u32>| #[trigger] in_list(t@, out@, n) == ge_declared_in(t@.subrange(i as int, j as int), n) by {
            lemma_declared_iff(t@, v@, i as int, j as int, n);
            if in_list(t@, out@, n) {
                let x = choose|x: int| 0 <= x < out@.len() && #[trigger] att_name(t@, out@[x]) == n;
            }
        }
        if v@.len() > 0 {
            lemma_tile_at(t@, v@, i as int, j as int, v@.len() - 1);
        }
    }
    (out, Ghost(cost + 1))
}

} // verus!
