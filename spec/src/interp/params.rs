//! Checkers for the reading of the internal subset (`crate::params`, decision 0007): the binding
//! declaration of a parameter entity among the declarations read so far (§4.2), and its
//! replacement text (§4.5).
//!
//! `pe_lookup` finds the least position where a [72] `PEDecl` of the name starts after whole
//! declarations (`pe_first`, ledger 0014). Its [74] `PEDef` starts at the first non-space
//! character after the name, at a position fixed by the declaration's start
//! (`lemma_pdd_positions_unique`), so the replacement text there is the only one (`pe_rt`).
//!
//! `suf_table` and `first_item_at` split a text into the items of the reading: the suffixes
//! that are still `wfc_pes_in_internal_subset`, computed once from the end, then the shortest
//! item from a position whose remainder is one of them (`first_item`).
//!
//! `read_text_x` and `read_item_x` are the reading at a given fuel, and `dtd_read_x` the reading
//! of an internal subset: any fuel that does not run out gives `dtd_read` (`lemma_dtd_read_at`).

#[cfg(verus_only)]
use crate::attlist::p_attlist_decl;
#[cfg(verus_only)]
use crate::common::{p_entity_value, p_pubid_literal, p_s, p_system_literal, space};
#[cfg(verus_only)]
use crate::dtd::entity_value_without_pe;
#[cfg(verus_only)]
use crate::dtd::{markupdecl_without_pe, p_decl_sep, p_markupdecl, wfc_pes_in_internal_subset};
#[cfg(verus_only)]
use crate::element_decl::p_cp;
#[cfg(verus_only)]
use crate::entity_decl::entity_decl_with;
#[cfg(verus_only)]
use crate::entity_decl::{p_external_id, p_pe_def};
#[cfg(verus_only)]
use crate::expansion::replacement_text;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::attlist::{is_attlist_decl, w_attlist_decl};
use crate::interp::common::w_opt_s;
use crate::interp::common::w_s;
use crate::interp::dtd::is_pes_in_internal_subset;
#[cfg(verus_only)]
use crate::interp::dtd::lemma_dtd_gen;
use crate::interp::dtd::{w_entity_value_without_pe, w_markupdecl_gen};
use crate::interp::element_decl::cp_wtable;
#[cfg(verus_only)]
use crate::interp::ends::*;
use crate::interp::entities::{copy_slice, seq_eq};
use crate::interp::entities::{find_char, space_run, w_markupdecl_c};
#[cfg(verus_only)]
use crate::interp::entities::{lemma_cat_in, lemma_ev_shape, lemma_mid};
use crate::interp::entity_decl::w_entity_decl_with;
use crate::interp::entity_decl::{w_kw_entity, w_kw_gt, w_kw_percent, w_pe_def};
use crate::interp::expansion::replacement_text_of;
#[cfg(verus_only)]
use crate::interp::grammar::lemma_delimited;
#[cfg(verus_only)]
use crate::interp::grammar::{lemma_cat_lit_left, lemma_plus_class};
#[cfg(verus_only)]
use crate::interp::names::lemma_name_grammar;
use crate::interp::references::is_pe_reference;
use crate::interp::references::w_pe_reference;
use crate::interp::wends::*;
use crate::model::Limit;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::params::*;
#[cfg(verus_only)]
use crate::prolog::digit;
#[cfg(verus_only)]
use crate::references::{hex_digit, p_char_ref, p_entity_ref, p_pe_reference, p_reference};
use crate::rules::Rule;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- Ends -------------------------------------------------------------------------------------

/// Windowed ends of `markupdecl | S`, with the content particles decided by `fcp`.
fn w_decl_or_s<FC: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, fcp: &FC) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(fcp, s, p_cp()),
    ensures
        r.wf(),
        is_ends(s@, k as int, alt(p_markupdecl(), p_s()), r@),
{
    let md = |s2: &[u32], k2: usize| -> (r: Ends)
        requires
            k2 <= s2@.len() < usize::MAX,
            wends_fn_at(fcp, s2, p_cp()),
        ensures
            r.wf(),
            is_ends(s2@, k2 as int, p_markupdecl(), r@),
        { w_markupdecl_c(s2, k2, fcp) };
    w_alt(s, k, &md, &w_s, Ghost(p_markupdecl()), Ghost(p_s()))
}

/// Executable: where whole declarations of `pre` can end, `star(markupdecl | S)` from 0.
fn decls_table(pre: &[u32]) -> (r: Ends)
    ensures
        pre@.len() < usize::MAX,
        r.wf(),
        is_ends(pre@, 0, star(alt(p_markupdecl(), p_s())), r@),
{
    let t = cp_wtable(pre);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == pre@,
            k2 <= _s2@.len(),
            t@.len() == pre@.len() + 1,
            forall|k: int| 0 <= k <= pre@.len() ==> (#[trigger] t@[k]).wf() && is_ends(pre@, k, p_cp(), t@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { t[k2].copy() };
    let item = |s2: &[u32], k2: usize| -> (r: Ends)
        requires
            k2 <= s2@.len() < usize::MAX,
            wends_fn_at(&cp, s2, p_cp()),
        ensures
            r.wf(),
            is_ends(s2@, k2 as int, alt(p_markupdecl(), p_s()), r@),
        { w_decl_or_s(s2, k2, &cp) };
    w_star(pre, 0, &item, Ghost(alt(p_markupdecl(), p_s())))
}

/// Ends of `PEDef` restricted to `PEDef` (`pe_def_and(p_pe_def())`).
fn w_pe_def_and(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, pe_def_and(p_pe_def()), r@),
{
    w_pe_def(s, k)
}

/// Ends of a [72] `PEDecl` named `n` (`pe_decl_def(n, p_pe_def())`), from `k`.
fn w_pe_decl_named(s: &[u32], k: usize, n: &[u32]) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, pe_decl_def(n@, p_pe_def()), r@),
{
    let ln = |s2: &[u32], k2: usize| -> (r: Ends)
        requires
            k2 <= s2@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s2@, k2 as int, lit(n@), r@),
        { w_lit(s2, k2, n) };
    w_cat9(
        s,
        k,
        &w_kw_entity,
        &w_s,
        &w_kw_percent,
        &w_s,
        &ln,
        &w_s,
        &w_pe_def_and,
        &w_opt_s,
        &w_kw_gt,
        Ghost(lit(str("<!ENTITY"))),
        Ghost(p_s()),
        Ghost(lit(str("%"))),
        Ghost(p_s()),
        Ghost(lit(n@)),
        Ghost(p_s()),
        Ghost(pe_def_and(p_pe_def())),
        Ghost(opt(p_s())),
        Ghost(lit(str(">"))),
    )
}

/// Executable: whether some entry of `e` holds. Only its window is visited.
fn any_end(e: &Ends) -> (r: bool)
    requires
        e.wf(),
    ensures
        r == exists|j: int| 0 <= j < e@.len() && #[trigger] e@[j],
{
    let mut q: usize = 0;
    while q < e.bits.len()
        invariant
            e.wf(),
            q <= e.bits@.len(),
            forall|p: int| 0 <= p < q ==> !#[trigger] e.bits@[p],
        decreases e.bits@.len() - q,
    {
        if e.bits[q] {
            proof {
                assert(e@[e.lo + q]);
            }
            return true;
        }
        q += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < e@.len() implies !#[trigger] e@[j] by {
            if e.lo <= j < e.lo + e.bits@.len() {
                assert(!e.bits@[j - e.lo]);
            }
        }
    }
    false
}

// --- The shape of a declaration ---------------------------------------------------------------

/// The positions of a `PEDecl` that starts at `i`: white space up to the `%` at `p`, white
/// space up to the name at `o2`, a name of length `nlen`, white space up to the `PEDef` at `vs`.
pub open spec fn pdd_positions(x: Seq<u32>, i: int, nlen: int, p: int, o2: int, vs: int) -> bool {
    &&& i + 8 < p
    &&& forall|j: int| i + 8 <= j < p ==> space()(#[trigger] x[j])
    &&& x[p] == 0x25
    &&& p + 1 < o2
    &&& forall|j: int| p + 1 <= j < o2 ==> space()(#[trigger] x[j])
    &&& !space()(x[o2])
    &&& o2 + nlen < vs
    &&& forall|j: int| o2 + nlen <= j < vs ==> space()(#[trigger] x[j])
    &&& vs < x.len()
    &&& !space()(x[vs])
}

/// Two position sets of the same `PEDecl` agree.
pub proof fn lemma_pdd_positions_unique(x: Seq<u32>, i: int, nlen: int, p: int, o2: int, vs: int, p2: int, o22: int, vs2: int)
    requires
        pdd_positions(x, i, nlen, p, o2, vs),
        pdd_positions(x, i, nlen, p2, o22, vs2),
    ensures
        p == p2,
        o2 == o22,
        vs == vs2,
{
    if p2 < p {
        assert(space()(x[p2]));
    }
    if p2 > p {
        assert(space()(x[p]));
    }
    if o22 < o2 {
        assert(!space()(x[o22]));
    }
    if o22 > o2 {
        assert(space()(x[o2]));
    }
    if vs2 < vs {
        assert(!space()(x[vs2]));
    }
    if vs2 > vs {
        assert(space()(x[vs]));
    }
}

/// A [74] `PEDef` is not empty and does not start with white space; one that starts with a
/// quote is an [9] `EntityValue` (an [75] `ExternalID` starts with `S` or `P`).
pub proof fn lemma_pe_def_first(v: Seq<u32>)
    requires
        p_pe_def()(v),
    ensures
        v.len() >= 1,
        !space()(v[0]),
        (v[0] == 0x22 || v[0] == 0x27) ==> p_entity_value()(v),
{
    if p_entity_value()(v) {
        lemma_ev_shape(v);
    } else {
        reveal_strlit("SYSTEM");
        reveal_strlit("PUBLIC");
        assert(str("SYSTEM")[0] == 0x53);
        assert(str("PUBLIC")[0] == 0x50);
        lemma_cat_lit_left(str("SYSTEM"), cat(p_s(), p_system_literal()), v);
        lemma_cat_lit_left(str("PUBLIC"), cat(p_s(), cat(p_pubid_literal(), cat(p_s(), p_system_literal()))), v);
        if cat(lit(str("SYSTEM")), cat(p_s(), p_system_literal()))(v) {
            assert(v.subrange(0, 6)[0] == v[0]);
        } else {
            assert(v.subrange(0, 6)[0] == v[0]);
        }
    }
}

/// White space `x[a..b]` is not empty and all spaces.
pub proof fn lemma_s_run(x: Seq<u32>, a: int, b: int)
    requires
        0 <= a <= b <= x.len(),
        p_s()(x.subrange(a, b)),
    ensures
        a < b,
        forall|j: int| a <= j < b ==> space()(#[trigger] x[j]),
{
    lemma_plus_class(space(), x.subrange(a, b));
    assert forall|j: int| a <= j < b implies space()(#[trigger] x[j]) by {
        assert(x.subrange(a, b)[j - a] == x[j]);
    }
}

/// The parts of a `PEDecl` named `n` with its `PEDef` in `d`, at `i` in `x`.
pub open spec fn pdd_parts(x: Seq<u32>, i: int, n: Seq<u32>, d: Lang, ps: (int, int, int, int, int, int, int)) -> bool {
    let (p, q, o2, o3, vs, e5, e) = ps;
    &&& 0 <= i && i + 8 <= p && p <= q && q <= o2 && o2 <= o3 && o3 <= vs && vs <= e5 && e5 <= e && e <= x.len()
    &&& x.subrange(i, i + 8) == str("<!ENTITY")
    &&& p_s()(x.subrange(i + 8, p))
    &&& x.subrange(p, q) == str("%")
    &&& p_s()(x.subrange(q, o2))
    &&& x.subrange(o2, o3) == n
    &&& p_s()(x.subrange(o3, vs))
    &&& pe_def_and(d)(x.subrange(vs, e5))
    &&& cat(opt(p_s()), lit(str(">")))(x.subrange(e5, e))
}

/// A `PEDecl` named `n` at `i` splits into its parts.
pub proof fn lemma_pdd_split(x: Seq<u32>, i: int, n: Seq<u32>, d1: Lang) -> (ps: (int, int, int, int, int, int, int))
    requires
        0 <= i <= x.len(),
        cat(pe_decl_def(n, d1), any_text())(x.subrange(i, x.len() as int)),
    ensures
        pdd_parts(x, i, n, d1, ps),
{
    hide(p_s);
    hide(any_text);
    reveal_strlit("<!ENTITY");
    assert(str("<!ENTITY").len() == 8);
    let len = x.len() as int;
    let r7 = cat(opt(p_s()), lit(str(">")));
    let c6 = cat(p_s(), cat(pe_def_and(d1), r7));
    let c5 = cat(lit(n), c6);
    let c4 = cat(p_s(), c5);
    let c3 = cat(lit(str("%")), c4);
    let c2 = cat(p_s(), c3);
    let e = lemma_mid(pe_decl_def(n, d1), any_text(), x, i, len);
    let o1 = lemma_mid(lit(str("<!ENTITY")), c2, x, i, e);
    assert(x.subrange(i, o1).len() == 8);
    let p = lemma_mid(p_s(), c3, x, o1, e);
    let q = lemma_mid(lit(str("%")), c4, x, p, e);
    let o2 = lemma_mid(p_s(), c5, x, q, e);
    let o3 = lemma_mid(lit(n), c6, x, o2, e);
    let vs = lemma_mid(p_s(), cat(pe_def_and(d1), r7), x, o3, e);
    let e5 = lemma_mid(pe_def_and(d1), r7, x, vs, e);
    (p, q, o2, o3, vs, e5, e)
}

/// The parts, with any `PEDef` in `d2`, make a `PEDecl` named `n` at `i`.
pub proof fn lemma_pdd_rebuild(x: Seq<u32>, i: int, n: Seq<u32>, d1: Lang, d2: Lang, ps: (int, int, int, int, int, int, int))
    requires
        pdd_parts(x, i, n, d1, ps),
        pe_def_and(d2)(x.subrange(ps.4, ps.5)),
    ensures
        cat(pe_decl_def(n, d2), any_text())(x.subrange(i, x.len() as int)),
{
    hide(p_s);
    hide(any_text);
    let (p, q, o2, o3, vs, e5, e) = ps;
    let len = x.len() as int;
    let r7 = cat(opt(p_s()), lit(str(">")));
    let b6 = cat(p_s(), cat(pe_def_and(d2), r7));
    let b5 = cat(lit(n), b6);
    let b4 = cat(p_s(), b5);
    let b3 = cat(lit(str("%")), b4);
    let b2 = cat(p_s(), b3);
    lemma_cat_in(pe_def_and(d2), r7, x, vs, e5, e);
    lemma_cat_in(p_s(), cat(pe_def_and(d2), r7), x, o3, vs, e);
    lemma_cat_in(lit(n), b6, x, o2, o3, e);
    lemma_cat_in(p_s(), b5, x, q, o2, e);
    lemma_cat_in(lit(str("%")), b4, x, p, q, e);
    lemma_cat_in(p_s(), b3, x, i + 8, p, e);
    lemma_cat_in(lit(str("<!ENTITY")), b2, x, i, i + 8, e);
    reveal(any_text);
    lemma_cat_in(pe_decl_def(n, d2), any_text(), x, i, e, len);
}

/// Where the `PEDef` of a `PEDecl` named `n` that starts at `i` sits: after the white space
/// after `n`, at positions the scanner finds. Any other `PEDef` there gives a `PEDecl` too.
pub proof fn lemma_pdd_extent(x: Seq<u32>, i: int, n: Seq<u32>, d1: Lang) -> (res: (int, int, int, int))
    requires
        0 <= i <= x.len(),
        p_name_grammar()(n),
        cat(pe_decl_def(n, d1), any_text())(x.subrange(i, x.len() as int)),
    ensures
        ({
            let (p, o2, vs, e5) = res;
            &&& pdd_positions(x, i, n.len() as int, p, o2, vs)
            &&& x.subrange(o2, o2 + n.len()) == n
            &&& vs < e5 <= x.len()
            &&& pe_def_and(d1)(x.subrange(vs, e5))
            &&& forall|d2: Lang| #[trigger] pe_def_and(d2)(x.subrange(vs, e5)) ==> cat(pe_decl_def(n, d2), any_text())(
                x.subrange(i, x.len() as int),
            )
        }),
{
    reveal_strlit("%");
    assert(str("%") =~= seq![0x25u32]);
    let ps = lemma_pdd_split(x, i, n, d1);
    let (p, q, o2, o3, vs, e5, e) = ps;
    assert(x.subrange(p, q)[0] == x[p]);
    lemma_s_run(x, i + 8, p);
    lemma_s_run(x, q, o2);
    lemma_s_run(x, o3, vs);
    lemma_name_grammar(n);
    assert(x.subrange(o2, o3)[0] == x[o2]);
    let v = x.subrange(vs, e5);
    lemma_pe_def_first(v);
    assert(v[0] == x[vs]);
    assert forall|d2: Lang| #[trigger] pe_def_and(d2)(x.subrange(vs, e5)) implies cat(pe_decl_def(n, d2), any_text())(
        x.subrange(i, x.len() as int),
    ) by {
        lemma_pdd_rebuild(x, i, n, d1, d2, ps);
    }
    (p, o2, vs, e5)
}

// --- The binding declaration ------------------------------------------------------------------

/// The `EntityDef` languages of `pe_rt_of`: an entity value with replacement text `r`.
pub open spec fn def_rt(r: Seq<u32>) -> Lang {
    |v: Seq<u32>| replacement_text(v, r)
}

/// `pe_decl_at` with the generic `PEDef` from the tables: whole declarations end at `i`, and a
/// `PEDecl` named `n` starts there.
proof fn lemma_decl_at_ends(pre: Seq<u32>, n: Seq<u32>, i: int, tl: Seq<bool>, e: Seq<bool>)
    requires
        p_name_grammar()(n),
        0 <= i <= pre.len(),
        is_ends(pre, 0, star(alt(p_markupdecl(), p_s())), tl),
        is_ends(pre, i, pe_decl_def(n, p_pe_def()), e),
    ensures
        pe_decl_at(pre, n, i, p_pe_def()) == (tl[i] && exists|j: int| 0 <= j < e.len() && #[trigger] e[j]),
{
    let len = pre.len() as int;
    let y = pre.subrange(i, len);
    let d = pe_decl_def(n, p_pe_def());
    if cat(d, any_text())(y) {
        let m = choose|m: int| 0 <= m <= y.len() && d(y.subrange(0, m)) && any_text()(y.subrange(m, y.len() as int));
        assert(y.subrange(0, m) =~= pre.subrange(i, i + m));
        assert(e[i + m]);
    }
    if exists|j: int| 0 <= j < e.len() && #[trigger] e[j] {
        let j = choose|j: int| 0 <= j < e.len() && #[trigger] e[j];
        assert(y.subrange(0, j - i) =~= pre.subrange(i, j));
        assert(any_text()(y.subrange(j - i, y.len() as int)));
        assert(cat(d, any_text())(y));
    }
}

/// The least position is `pe_first`.
pub proof fn lemma_pe_first_is(pre: Seq<u32>, n: Seq<u32>, i: int)
    requires
        pe_decl_at(pre, n, i, p_pe_def()),
        forall|j: int| 0 <= j < i ==> !#[trigger] pe_decl_at(pre, n, j, p_pe_def()),
    ensures
        pe_first(pre, n) == i,
{
    let f = pe_first(pre, n);
    assert(pe_decl_at(pre, n, f, p_pe_def()) && forall|j: int| 0 <= j < f ==> !#[trigger] pe_decl_at(pre, n, j, p_pe_def()));
    if f < i {
        assert(!pe_decl_at(pre, n, f, p_pe_def()));
    }
    if i < f {
        assert(!pe_decl_at(pre, n, i, p_pe_def()));
    }
}

/// The facts `pe_lookup` has about the binding declaration of `n` at `i0`, with its `PEDef`
/// from `vs` to `e5` (`lemma_pdd_extent` for `p_pe_def()`).
spec fn at_first(x: Seq<u32>, n: Seq<u32>, i0: int, p: int, o2: int, vs: int, e5: int) -> bool {
    &&& p_name_grammar()(n)
    &&& pe_decl_at(x, n, i0, p_pe_def())
    &&& pe_first(x, n) == i0
    &&& pdd_positions(x, i0, n.len() as int, p, o2, vs)
    &&& vs < e5 <= x.len()
    &&& pe_def_and(p_pe_def())(x.subrange(vs, e5))
    &&& rebuilds(x, n, i0, vs, e5)
}

/// Any `PEDef` from `vs` to `e5` gives a `PEDecl` named `n` at `i0`.
#[verifier::opaque]
spec fn rebuilds(x: Seq<u32>, n: Seq<u32>, i0: int, vs: int, e5: int) -> bool {
    forall|d2: Lang| #[trigger] pe_def_and(d2)(x.subrange(vs, e5)) ==> cat(pe_decl_def(n, d2), any_text())(
        x.subrange(i0, x.len() as int),
    )
}

/// An internal binding declaration's `PEDef` starts with a quote at `vs`.
proof fn lemma_rt_at(x: Seq<u32>, n: Seq<u32>, i0: int, p: int, o2: int, vs: int, e5: int, r: Seq<u32>) -> (e: int)
    requires
        at_first(x, n, i0, p, o2, vs, e5),
        pe_rt_of(x, n, r),
    ensures
        vs + 2 <= e <= x.len(),
        replacement_text(x.subrange(vs, e), r),
        x[vs] == 0x22 || x[vs] == 0x27,
        x[e - 1] == x[vs],
        forall|j: int| vs < j < e - 1 ==> #[trigger] x[j] != x[vs],
{
    hide(pe_first);
    hide(p_pe_def);
    hide(p_markupdecl);
    assert(pe_rt_of(x, n, r) == pe_binds(x, n, def_rt(r)));
    let e2 = lemma_pdd_extent(x, i0, n, def_rt(r));
    lemma_pdd_positions_unique(x, i0, n.len() as int, p, o2, vs, e2.0, e2.1, e2.2);
    let v2 = x.subrange(vs, e2.3);
    assert(replacement_text(v2, r));
    lemma_ev_shape(v2);
    assert(v2[0] == x[vs]);
    assert(v2[v2.len() - 1] == x[e2.3 - 1]);
    assert forall|j: int| vs < j < e2.3 - 1 implies #[trigger] x[j] != x[vs] by {
        assert(v2[j - vs] == x[j]);
    }
    e2.3
}

/// When the binding declaration's `PEDef` starts with a quote, it is an `EntityValue` that
/// ends at the next one, and the replacement texts of `n` are those of that value.
proof fn lemma_rt_quote(x: Seq<u32>, n: Seq<u32>, i0: int, p: int, o2: int, vs: int, e5: int)
    requires
        at_first(x, n, i0, p, o2, vs, e5),
        x[vs] == 0x22 || x[vs] == 0x27,
    ensures
        vs + 2 <= e5,
        x[e5 - 1] == x[vs],
        forall|j: int| vs < j < e5 - 1 ==> #[trigger] x[j] != x[vs],
        forall|r: Seq<u32>| #[trigger] pe_rt_of(x, n, r) <==> replacement_text(x.subrange(vs, e5), r),
{
    hide(pe_first);
    hide(p_markupdecl);
    hide(pe_decl_def);
    let v0 = x.subrange(vs, e5);
    assert(v0[0] == x[vs]);
    lemma_pe_def_first(v0);
    lemma_ev_shape(v0);
    assert(v0[v0.len() - 1] == x[e5 - 1]);
    assert forall|j: int| vs < j < e5 - 1 implies #[trigger] x[j] != x[vs] by {
        assert(v0[j - vs] == x[j]);
    }
    assert forall|r: Seq<u32>| #[trigger] pe_rt_of(x, n, r) <==> replacement_text(x.subrange(vs, e5), r) by {
        if pe_rt_of(x, n, r) {
            let e = lemma_rt_at(x, n, i0, p, o2, vs, e5, r);
            if e < e5 {
                assert(x[e - 1] != x[vs]);
            }
            if e > e5 {
                assert(x[e5 - 1] != x[vs]);
            }
        }
        if replacement_text(v0, r) {
            reveal(rebuilds);
            assert(pe_def_and(def_rt(r))(v0));
            assert(cat(pe_decl_def(n, def_rt(r)), any_text())(x.subrange(i0, x.len() as int)));
            assert(pe_decl_at(x, n, i0, def_rt(r)));
            assert(pe_rt_of(x, n, r) == pe_binds(x, n, def_rt(r)));
        }
    }
}

/// When it does not, `n` has no replacement text.
proof fn lemma_rt_no_quote(x: Seq<u32>, n: Seq<u32>, i0: int, p: int, o2: int, vs: int, e5: int)
    requires
        at_first(x, n, i0, p, o2, vs, e5),
        x[vs] != 0x22 && x[vs] != 0x27,
    ensures
        forall|r: Seq<u32>| !#[trigger] pe_rt_of(x, n, r),
{
    assert forall|r: Seq<u32>| !#[trigger] pe_rt_of(x, n, r) by {
        if pe_rt_of(x, n, r) {
            let _e = lemma_rt_at(x, n, i0, p, o2, vs, e5, r);
        }
    }
}

/// A parameter entity has at most one replacement text in `x`, and `pe_rt` names it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_pe_rt_unique(x: Seq<u32>, n: Seq<u32>, r: Seq<u32>)
    requires
        pe_rt_of(x, n, r),
    ensures
        pe_rt(x, n) == r,
        forall|r2: Seq<u32>| #[trigger] pe_rt_of(x, n, r2) ==> r2 == r,
{
    hide(p_markupdecl);
    hide(pe_decl_def);
    hide(p_pe_def);
    hide(p_s);
    hide(replacement_text);
    hide(pe_first);
    let i0 = pe_first(x, n);
    assert(pe_rt_of(x, n, r) == pe_binds(x, n, def_rt(r)));
    assert(pe_decl_at(x, n, i0, def_rt(r)));
    let ext = lemma_pdd_extent(x, i0, n, def_rt(r));
    let (p, o2, vs, e5) = ext;
    assert(pe_def_and(p_pe_def())(x.subrange(vs, e5)));
    assert(pe_decl_at(x, n, i0, p_pe_def()));
    reveal(rebuilds);
    assert(at_first(x, n, i0, p, o2, vs, e5));
    if x[vs] != 0x22 && x[vs] != 0x27 {
        lemma_rt_no_quote(x, n, i0, p, o2, vs, e5);
    }
    lemma_rt_quote(x, n, i0, p, o2, vs, e5);
    let v = x.subrange(vs, e5);
    assert forall|r2: Seq<u32>| #[trigger] pe_rt_of(x, n, r2) <==> r2 == r by {
        if pe_rt_of(x, n, r2) {
            assert(replacement_text(v, r2));
            assert(replacement_text(v, r));
            reveal(replacement_text);
            crate::interp::fuel::lemma_rt_unique(v.subrange(1, v.len() - 1), r, r2);
        }
    }
    lemma_pe_rt_is(x, n, r);
}

/// `pe_rt` is the replacement text when there is one.
proof fn lemma_pe_rt_is(x: Seq<u32>, n: Seq<u32>, r0: Seq<u32>)
    requires
        forall|r: Seq<u32>| #[trigger] pe_rt_of(x, n, r) <==> r == r0,
    ensures
        pe_rt(x, n) == r0,
{
    assert(pe_rt_of(x, n, r0));
}

/// Executable: the binding declaration of the parameter entity `n` in the declarations read so
/// far `pre` (§4.2, `pe_binds`), and, if it is internal and its value has a replacement text,
/// that text (§4.5, `pe_rt_of`), which is then `pe_rt`.
pub fn pe_lookup(pre: &[u32], n: &[u32]) -> (res: (bool, Option<Vec<u32>>))
    requires
        p_name_grammar()(n@),
    ensures
        res.0 == pe_binds(pre@, n@, p_pe_def()),
        forall|r: Seq<u32>| #[trigger] pe_rt_of(pre@, n@, r) <==> (res.1.is_some() && res.1.unwrap()@ == r),
        res.1.is_some() ==> res.1.unwrap()@ == pe_rt(pre@, n@),
{
    let tl = decls_table(pre);
    let mut i: usize = 0;
    let mut found = false;
    while !found && i <= pre.len()
        invariant
            p_name_grammar()(n@),
            pre@.len() < usize::MAX,
            is_ends(pre@, 0, star(alt(p_markupdecl(), p_s())), tl@),
            i <= pre@.len() + 1,
            found ==> i <= pre@.len() && pe_decl_at(pre@, n@, i as int, p_pe_def()),
            forall|j: int| 0 <= j < i ==> !#[trigger] pe_decl_at(pre@, n@, j, p_pe_def()),
        decreases pre@.len() + 1 - i + (if found { 0int } else { 1int }),
    {
        // Only where whole declarations end can a binding declaration start: skip the
        // matcher elsewhere.
        if !tl.get(i) {
            i += 1;
        } else {
            let e = w_pe_decl_named(pre, i, n);
            proof {
                lemma_decl_at_ends(pre@, n@, i as int, tl@, e@);
            }
            if any_end(&e) {
                found = true;
            } else {
                i += 1;
            }
        }
    }
    if !found {
        return (false, None);
    }
    let ghost x = pre@;
    let ghost i0 = i as int;
    proof {
        lemma_pe_first_is(x, n@, i0);
    }
    let ghost ext = lemma_pdd_extent(x, i0, n@, p_pe_def());
    let ghost gp = ext.0;
    let ghost go2 = ext.1;
    let ghost gvs = ext.2;
    let ghost ge5 = ext.3;
    proof {
        reveal(rebuilds);
    }
    assert(at_first(x, n@, i0, gp, go2, gvs, ge5));
    let p = space_run(pre, i + 8);
    proof {
        if p < gp {
            assert(!space()(x[p as int]));
        }
        if p > gp {
            assert(space()(x[gp]));
        }
    }
    let o2 = space_run(pre, p + 1);
    proof {
        if o2 < go2 {
            assert(!space()(x[o2 as int]));
        }
        if o2 > go2 {
            assert(space()(x[go2]));
        }
    }
    let vs = space_run(pre, o2 + n.len());
    proof {
        if vs < gvs {
            assert(!space()(x[vs as int]));
        }
        if vs > gvs {
            assert(space()(x[gvs]));
        }
    }
    let q = pre[vs];
    if q != 0x22 && q != 0x27 {
        proof {
            lemma_rt_no_quote(x, n@, i0, gp, go2, gvs, ge5);
        }
        return (true, None);
    }
    proof {
        lemma_rt_quote(x, n@, i0, gp, go2, gvs, ge5);
    }
    let c = find_char(pre, vs + 1, q);
    proof {
        if c < ge5 - 1 {
            assert(x[c as int] == q);
        }
        if c > ge5 - 1 {
            assert(x[ge5 - 1] != q);
        }
    }
    let ve = c + 1;
    let v = slice_subrange(pre, vs, ve);
    let rt = replacement_text_of(v);
    proof {
        assert(v@ == x.subrange(gvs, ge5));
        if rt.is_some() {
            lemma_pe_rt_is(x, n@, rt.unwrap()@);
        }
    }
    (true, rt)
}

// --- The items of a text -----------------------------------------------------------------------

/// `item()` is `alt(markupdecl_without_pe(), p_decl_sep())` in another order, so a star of
/// items is `wfc_pes_in_internal_subset`.
pub proof fn lemma_item_star(u: Seq<u32>)
    ensures
        wfc_pes_in_internal_subset()(u) == in_star(item(), u),
{
    assert(item() =~= alt(markupdecl_without_pe(), p_decl_sep()));
}

/// One step of a star from `j`: a first item up to some `k`, then a star.
proof fn lemma_star_from(a: Lang, t: Seq<u32>, j: int)
    requires
        0 <= j < t.len(),
    ensures
        in_star(a, t.subrange(j, t.len() as int)) == exists|k: int|
            j < k <= t.len() && #[trigger] a(t.subrange(j, k)) && in_star(a, t.subrange(k, t.len() as int)),
{
    let len = t.len() as int;
    let y = t.subrange(j, len);
    if in_star(a, y) {
        let i = choose|i: int| 1 <= i <= y.len() && #[trigger] a(y.subrange(0, i)) && in_star(a, y.subrange(i, y.len() as int));
        assert(y.subrange(0, i) =~= t.subrange(j, j + i));
        assert(y.subrange(i, y.len() as int) =~= t.subrange(j + i, len));
    }
    if exists|k: int| j < k <= t.len() && #[trigger] a(t.subrange(j, k)) && in_star(a, t.subrange(k, t.len() as int)) {
        let k = choose|k: int| j < k <= t.len() && #[trigger] a(t.subrange(j, k)) && in_star(a, t.subrange(k, t.len() as int));
        assert(y.subrange(0, k - j) =~= t.subrange(j, k));
        assert(y.subrange(k - j, y.len() as int) =~= t.subrange(k, len));
    }
}

/// Windowed ends of `item()`, with the content particles decided by `fcp`.
fn w_item<FC: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, fcp: &FC) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(fcp, s, p_cp()),
    ensures
        r.wf(),
        is_ends(s@, k as int, item(), r@),
{
    proof {
        lemma_dtd_gen();
    }
    let md = |s2: &[u32], k2: usize| -> (r: Ends)
        requires
            k2 <= s2@.len() < usize::MAX,
            wends_fn_at(fcp, s2, p_cp()),
        ensures
            r.wf(),
            is_ends(s2@, k2 as int, markupdecl_without_pe(), r@),
        {
            proof {
                lemma_dtd_gen();
            }
            w_markupdecl_gen(s2, k2, fcp, Ghost(p_cp()), &w_entity_value_without_pe, Ghost(crate::dtd::entity_value_without_pe()))
        };
    let sep = |s2: &[u32], k2: usize| -> (r: Ends)
        requires
            k2 <= s2@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s2@, k2 as int, alt(p_s(), p_pe_reference()), r@),
        { w_alt(s2, k2, &w_s, &w_pe_reference, Ghost(p_s()), Ghost(p_pe_reference())) };
    w_alt(s, k, &md, &sep, Ghost(markupdecl_without_pe()), Ghost(alt(p_s(), p_pe_reference())))
}

/// The suffixes of `t` that are `wfc_pes_in_internal_subset`.
pub open spec fn suf_ok(t: Seq<u32>, suf: Seq<bool>) -> bool {
    &&& suf.len() == t.len() + 1
    &&& forall|k: int| 0 <= k <= t.len() ==> #[trigger] suf[k] == wfc_pes_in_internal_subset()(t.subrange(k, t.len() as int))
}

/// Executable: which suffixes of `t` are `wfc_pes_in_internal_subset`, from the end: a suffix is
/// one when an item from its start ends where another one starts.
pub fn suf_table<FC: Fn(&[u32], usize) -> Ends>(t: &[u32], fcp: &FC) -> (suf: Vec<bool>)
    requires
        t@.len() < usize::MAX,
        wends_fn_at(fcp, t, p_cp()),
    ensures
        suf_ok(t@, suf@),
{
    let len = t.len();
    let mut suf: Vec<bool> = vec![false; len + 1];
    suf.set(len, true);
    proof {
        lemma_item_star(t@.subrange(len as int, len as int));
    }
    let mut j = len;
    while j > 0
        invariant
            t@.len() < usize::MAX,
            wends_fn_at(fcp, t, p_cp()),
            len == t@.len(),
            j <= len,
            suf@.len() == len + 1,
            forall|k: int| j <= k <= len ==> #[trigger] suf@[k] == in_star(item(), t@.subrange(k, len as int)),
        decreases j,
    {
        j -= 1;
        let e = w_item(t, j, fcp);
        // Only the window of `e` can hold an end: scan it, past `j`.
        let hi = e.hi();
        let mut k = if e.lo > j + 1 {
            e.lo
        } else {
            j + 1
        };
        let mut found = false;
        while k < hi && !found
            invariant
                e.wf(),
                e.n == len,
                hi == e.lo + e.bits@.len(),
                hi <= len + 1,
                j < len,
                len == t@.len(),
                j + 1 <= k,
                k >= e.lo,
                suf@.len() == len + 1,
                e@.len() == len + 1,
                found ==> exists|q: int| j < q <= len && #[trigger] e@[q] && suf@[q],
                !found ==> forall|q: int| j < q < k ==> !(#[trigger] e@[q] && suf@[q]),
            decreases hi - k + (if found { 0int } else { 1int }),
        {
            if e.get(k) && suf[k] {
                found = true;
            } else {
                k += 1;
            }
        }
        proof {
            if !found {
                assert forall|q: int| j < q <= len implies !(#[trigger] e@[q] && suf@[q]) by {
                    if q >= k {
                        assert(!win_at(e.lo, e.bits@, q));
                    }
                }
            }
        }
        proof {
            lemma_star_from(item(), t@, j as int);
            if found {
                let q = choose|q: int| j < q <= len && #[trigger] e@[q] && suf@[q];
                assert(item()(t@.subrange(j as int, q)) && in_star(item(), t@.subrange(q, len as int)));
            }
            if in_star(item(), t@.subrange(j as int, len as int)) {
                let q = choose|q: int| j < q <= t@.len() && #[trigger] item()(t@.subrange(j as int, q)) && in_star(item(), t@.subrange(q, t@.len() as int));
                assert(e@[q] && suf@[q]);
            }
        }
        suf.set(j, found);
    }
    proof {
        assert forall|k: int| 0 <= k <= t@.len() implies #[trigger] suf@[k] == wfc_pes_in_internal_subset()(t@.subrange(k, t@.len() as int)) by {
            lemma_item_star(t@.subrange(k, t@.len() as int));
        }
    }
    suf
}

/// The least split is `first_item`.
proof fn lemma_first_item_is(u: Seq<u32>, i: int)
    requires
        item_split(u, i),
        forall|j: int| 1 <= j < i ==> !#[trigger] item_split(u, j),
    ensures
        first_item(u) == i,
{
    let f = first_item(u);
    assert(item_split(u, f) && forall|j: int| 1 <= j < f ==> !#[trigger] item_split(u, j));
    if f < i {
        assert(!item_split(u, f));
    }
    if i < f {
        assert(!item_split(u, i));
    }
}

/// Executable: the length of the first item of the rest of `t` from `k` (`first_item`), if it
/// has a split at all (`item_split`).
pub fn first_item_at<FC: Fn(&[u32], usize) -> Ends>(t: &[u32], fcp: &FC, suf: &[bool], k: usize) -> (r: Option<usize>)
    requires
        t@.len() < usize::MAX,
        wends_fn_at(fcp, t, p_cp()),
        suf_ok(t@, suf@),
        k <= t@.len(),
    ensures
        ({
            let u = t@.subrange(k as int, t@.len() as int);
            match r {
                Some(i) => item_split(u, i as int) && first_item(u) == i as int,
                None => forall|i: int| !#[trigger] item_split(u, i),
            }
        }),
{
    let len = t.len();
    let ghost u = t@.subrange(k as int, len as int);
    if k == len {
        return None;
    }
    let e = w_item(t, k, fcp);
    proof {
        assert forall|i: int| 1 <= i <= u.len() implies #[trigger] item_split(u, i) == (e@[k + i] && suf@[k + i]) by {
            assert(u.subrange(0, i) =~= t@.subrange(k as int, k + i));
            assert(u.subrange(i, u.len() as int) =~= t@.subrange(k + i, len as int));
        }
    }
    // Only the window of `e` can hold an end: scan it, past `k`.
    let hi = e.hi();
    let mut q = if e.lo > k + 1 {
        e.lo
    } else {
        k + 1
    };
    proof {
        assert forall|i: int| 1 <= i < q - k implies !#[trigger] item_split(u, i) by {
            assert(!win_at(e.lo, e.bits@, k + i));
        }
    }
    while q < hi
        invariant
            e.wf(),
            e.n == len,
            hi == e.lo + e.bits@.len(),
            hi <= len + 1,
            len == t@.len(),
            k < q,
            u == t@.subrange(k as int, len as int),
            e@.len() == len + 1,
            suf@.len() == len + 1,
            forall|i: int| 1 <= i <= u.len() ==> #[trigger] item_split(u, i) == (e@[k + i] && suf@[k + i]),
            forall|i: int| 1 <= i < q - k ==> !#[trigger] item_split(u, i),
        decreases len + 1 - q,
    {
        if e.get(q) && suf[q] {
            let i = q - k;
            proof {
                assert(item_split(u, i as int));
                lemma_first_item_is(u, i as int);
            }
            return Some(i);
        }
        q += 1;
    }
    proof {
        assert forall|i: int| #[trigger] item_split(u, i) implies false by {
            if 1 <= i <= u.len() && i >= q - k {
                assert(!win_at(e.lo, e.bits@, k + i));
            }
        }
    }
    None
}

/// Executable: the length of the first item of `t` (`first_item`), if `t` has a split at all.
pub fn first_item_of(t: &[u32]) -> (r: Option<usize>)
    ensures
        match r {
            Some(i) => item_split(t@, i as int) && first_item(t@) == i as int,
            None => forall|i: int| !#[trigger] item_split(t@, i),
        },
{
    let tc = cp_wtable(t);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == t@,
            k2 <= _s2@.len(),
            tc@.len() == t@.len() + 1,
            forall|k: int| 0 <= k <= t@.len() ==> (#[trigger] tc@[k]).wf() && is_ends(t@, k, p_cp(), tc@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { tc[k2].copy() };
    let suf = suf_table(t, &cp);
    let r = first_item_at(t, &cp, &suf, 0);
    assert(t@.subrange(0, t@.len() as int) =~= t@);
    r
}

// --- The reading --------------------------------------------------------------------------------

/// The outcome of the executable reading: `Read`, with the output as a vector.
pub enum ReadX {
    Ok(Vec<u32>, bool),
    Fail(Rule),
    Fuel,
}

/// The `Read` an executable outcome stands for.
pub open spec fn rx_view(r: ReadX) -> Read {
    match r {
        ReadX::Ok(o, c) => Read::Ok(o@, c),
        ReadX::Fail(rule) => Read::Fail(rule),
        ReadX::Fuel => Read::Fuel,
    }
}

/// The names on an executable stack.
pub open spec fn sv(stack: Seq<Vec<u32>>) -> Seq<Seq<u32>> {
    stack.map_values(|v: Vec<u32>| v@)
}

/// `r` with `a` emitted before it.
pub open spec fn prepend(a: Seq<u32>, r: Read) -> Read {
    match r {
        Read::Ok(o, c) => Read::Ok(a + o, c),
        other => other,
    }
}

pub proof fn lemma_prepend(a: Seq<u32>, b: Seq<u32>, r: Read)
    ensures
        prepend(a, prepend(b, r)) == prepend(a + b, r),
        prepend(Seq::empty(), r) == r,
{
    match r {
        Read::Ok(o, c) => {
            assert((a + b) + o =~= a + (b + o));
            assert(Seq::<u32>::empty() + o =~= o);
        },
        _ => {},
    }
}

/// A text in `wfc_pes_in_internal_subset` that is not empty has a split.
pub proof fn lemma_has_split(u: Seq<u32>)
    requires
        u.len() > 0,
        wfc_pes_in_internal_subset()(u),
    ensures
        exists|i: int| #[trigger] item_split(u, i),
{
    lemma_item_star(u);
    let i = choose|i: int| 1 <= i <= u.len() && #[trigger] item()(u.subrange(0, i)) && in_star(item(), u.subrange(i, u.len() as int));
    lemma_item_star(u.subrange(i, u.len() as int));
    assert(item_split(u, i));
}

/// Executable: whether `s` is an entity or attribute-list declaration (`entity_or_attlist_decl`).
fn is_entity_or_attlist_decl(s: &[u32]) -> (r: bool)
    ensures
        r == entity_or_attlist_decl()(s@),
{
    let ed = |s2: &[u32], k2: usize| -> (r: Ends)
        requires
            k2 <= s2@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s2@, k2 as int, entity_decl_with(entity_value_without_pe()), r@),
        { w_entity_decl_with(s2, k2, &w_entity_value_without_pe, Ghost(entity_value_without_pe())) };
    let f = |s2: &[u32], k2: usize| -> (r: Ends)
        requires
            k2 <= s2@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s2@, k2 as int, entity_or_attlist_decl(), r@),
        { w_alt(s2, k2, &ed, &w_attlist_decl, Ghost(entity_decl_with(entity_value_without_pe())), Ghost(p_attlist_decl())) };
    len_below_max(s);
    w_matches(s, &f, Ghost(entity_or_attlist_decl()))
}

/// Executable: whether `n` is on the stack.
fn stack_contains(stack: &[Vec<u32>], n: &[u32]) -> (r: bool)
    ensures
        r == sv(stack@).contains(n@),
{
    let mut i: usize = 0;
    while i < stack.len()
        invariant
            i <= stack@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] sv(stack@)[j] != n@,
        decreases stack@.len() - i,
    {
        if seq_eq(stack[i].as_slice(), n) {
            proof {
                assert(sv(stack@)[i as int] == n@);
            }
            return true;
        }
        i += 1;
    }
    false
}

/// Executable: `a + b` as a new vector.
fn concat(a: &[u32], b: &[u32]) -> (r: Vec<u32>)
    ensures
        r@ == a@ + b@,
{
    let mut r = copy_slice(a);
    let mut i: usize = 0;
    while i < b.len()
        invariant
            i <= b@.len(),
            r@ == a@ + b@.subrange(0, i as int),
        decreases b@.len() - i,
    {
        r.push(b[i]);
        i += 1;
        proof {
            assert(a@ + b@.subrange(0, i as int) =~= (a@ + b@.subrange(0, i - 1)).push(b@[i - 1]));
        }
    }
    assert(b@.subrange(0, b@.len() as int) =~= b@);
    r
}

/// The name in a [69] `PEReference`.
pub proof fn lemma_ref_name(it: Seq<u32>)
    requires
        p_pe_reference()(it),
    ensures
        it.len() >= 2,
        p_name_grammar()(it.subrange(1, it.len() - 1)),
{
    reveal_strlit("%");
    reveal_strlit(";");
    lemma_delimited(str("%"), p_name_grammar(), str(";"), it);
}

/// Executable: one item `it` read with fuel `f` (`read_item`).
fn read_item_x(f: usize, sa: bool, pre: &[u32], own: &[u32], cut: bool, stack: &mut Vec<Vec<u32>>, it: &[u32]) -> (r: ReadX)
    ensures
        rx_view(r) == read_item(f as nat, sa, pre@, own@, cut, sv(old(stack)@), it@),
        final(stack)@ == old(stack)@,
    decreases f, it@.len(), 0nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(pe_binds);
    hide(pe_rt_of);
    hide(pe_rt);
    hide(entity_or_attlist_decl);
    hide(p_pe_reference);
    hide(p_name_grammar);
    proof {
        reveal_strlit(" ");
        assert(str(" ") =~= seq![0x20u32]);
    }
    if is_pe_reference(it) && it.len() >= 2 {
        let n = slice_subrange(it, 1, it.len() - 1);
        proof {
            lemma_ref_name(it@);
            assert(n@ == it@.subrange(1, it@.len() - 1));
        }
        if sa && stack.is_empty() {
            let (d, _) = pe_lookup(own, n);
            if !d {
                return ReadX::Fail(Rule::WfcEntityDeclared);
            }
        }
        let (_, rt) = pe_lookup(pre, n);
        match rt {
            Some(r) => {
                proof {
                    assert(pe_rt_of(pre@, n@, r@));
                }
                if f == 0 {
                    return ReadX::Fuel;
                }
                if stack_contains(stack.as_slice(), n) {
                    return ReadX::Fail(Rule::WfcNoRecursion);
                }
                if !is_pes_in_internal_subset(&r) {
                    return ReadX::Fail(Rule::WfcPeBetweenDeclarations);
                }
                let sp: [u32; 1] = [0x20];
                let pre2 = concat(pre, &sp);
                let ghost s0 = stack@;
                stack.push(copy_slice(n));
                proof {
                    assert(sv(stack@) =~= sv(s0).push(n@));
                }
                let res = read_text_x(f - 1, sa, &pre2, own, cut, stack, &r);
                let _ = stack.pop();
                proof {
                    assert(stack@ =~= s0);
                }
                proof {
                    assert(sp@ =~= str(" "));
                    assert(rx_view(res) == read_text((f - 1) as nat, sa, pre@ + str(" "), own@, cut, sv(s0).push(n@), pe_rt(pre@, n@)));
                }
                match res {
                    ReadX::Ok(o, c) => {
                        let o1 = concat(&sp, &o);
                        let o2 = concat(&o1, &sp);
                        assert(o2@ == str(" ") + o@ + str(" "));
                        ReadX::Ok(o2, c)
                    },
                    other => other,
                }
            },
            None => {
                ReadX::Ok(Vec::new(), cut || !sa)
            },
        }
    } else if cut && is_entity_or_attlist_decl(it) {
        ReadX::Ok(Vec::new(), cut)
    } else {
        ReadX::Ok(copy_slice(it), cut)
    }
}

/// The state `own` after reading `it` from `own` with the stack `stack` (`read_text`).
pub open spec fn own_after(stack: Seq<Seq<u32>>, own: Seq<u32>, it: Seq<u32>) -> Seq<u32> {
    if stack.len() == 0 && !p_pe_reference()(it) {
        own + it
    } else {
        own
    }
}

/// One step of `read_text` from `k`: the first item, then the rest.
pub proof fn lemma_text_step(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    t: Seq<u32>,
    k: int,
    i: int,
)
    requires
        0 <= k < t.len(),
        wfc_pes_in_internal_subset()(t.subrange(k, t.len() as int)),
        item_split(t.subrange(k, t.len() as int), i),
        first_item(t.subrange(k, t.len() as int)) == i,
    ensures
        1 <= i <= t.len() - k,
        wfc_pes_in_internal_subset()(t.subrange(k + i, t.len() as int)),
        read_text(f, sa, pre, own, cut, stack, t.subrange(k, t.len() as int)) == match read_item(
            f,
            sa,
            pre,
            own,
            cut,
            stack,
            t.subrange(k, k + i),
        ) {
            Read::Ok(o1, c1) => prepend(
                o1,
                read_text(f, sa, pre + o1, own_after(stack, own, t.subrange(k, k + i)), c1, stack, t.subrange(k + i, t.len() as int)),
            ),
            other => other,
        },
{
    hide(first_item);
    hide(markupdecl_without_pe);
    hide(item);
    hide(wfc_pes_in_internal_subset);
    hide(p_pe_reference);
    hide(entity_or_attlist_decl);
    hide(pe_rt_of);
    hide(pe_binds);
    let u = t.subrange(k, t.len() as int);
    assert(u.subrange(0, i) =~= t.subrange(k, k + i));
    assert(u.subrange(i, u.len() as int) =~= t.subrange(k + i, t.len() as int));
    let it = u.subrange(0, i);
    let rest = u.subrange(i, u.len() as int);
    assert(u.len() != 0);
    assert(first_item(u) == i);
    assert(wfc_pes_in_internal_subset()(u));
    assert(1 <= i <= u.len());
    assert(own_after(stack, own, it) == (if stack.len() == 0 && !p_pe_reference()(it) { own + it } else { own }));
    assert(read_text(f, sa, pre, own, cut, stack, u) == match read_item(f, sa, pre, own, cut, stack, it) {
        Read::Ok(o1, c1) => match read_text(f, sa, pre + o1, own_after(stack, own, it), c1, stack, rest) {
            Read::Ok(o2, c2) => Read::Ok(o1 + o2, c2),
            other => other,
        },
        other => other,
    });
}

/// Executable: the text `t` read with fuel `f` (`read_text`), item by item.
fn read_text_x(f: usize, sa: bool, pre: &[u32], own: &[u32], cut: bool, stack: &mut Vec<Vec<u32>>, t: &[u32]) -> (r: ReadX)
    ensures
        rx_view(r) == read_text(f as nat, sa, pre@, own@, cut, sv(old(stack)@), t@),
        final(stack)@ == old(stack)@,
    decreases f, t@.len(), 1nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(read_item);
    hide(first_item);
    hide(item_split);
    hide(p_pe_reference);
    if t.is_empty() || !is_pes_in_internal_subset(t) {
        return ReadX::Ok(Vec::new(), cut);
    }
    let tc = cp_wtable(t);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == t@,
            k2 <= _s2@.len(),
            tc@.len() == t@.len() + 1,
            forall|k: int| 0 <= k <= t@.len() ==> (#[trigger] tc@[k]).wf() && is_ends(t@, k, p_cp(), tc@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { tc[k2].copy() };
    let suf = suf_table(t, &cp);
    let len = t.len();
    let ghost st = sv(stack@);
    let ghost whole = read_text(f as nat, sa, pre@, own@, cut, st, t@);
    let mut k: usize = 0;
    let mut cur = copy_slice(pre);
    let mut acc: Vec<u32> = Vec::new();
    let mut ownl = copy_slice(own);
    let mut c = cut;
    proof {
        assert(t@.subrange(0, len as int) =~= t@);
        lemma_prepend(Seq::empty(), Seq::empty(), whole);
    }
    while k < len
        invariant
            len == t@.len(),
            k <= len,
            t@.len() < usize::MAX,
            wends_fn_at(&cp, t, p_cp()),
            suf_ok(t@, suf@),
            suf@[k as int],
            stack@ == old(stack)@,
            st == sv(stack@),
            cur@ == pre@ + acc@,
            whole == read_text(f as nat, sa, pre@, own@, cut, st, t@),
            prepend(acc@, read_text(f as nat, sa, cur@, ownl@, c, st, t@.subrange(k as int, len as int))) == whole,
        decreases len - k,
    {
        let ghost u = t@.subrange(k as int, len as int);
        let i = match first_item_at(t, &cp, &suf, k) {
            Some(i) => i,
            None => {
                proof {
                    lemma_has_split(u);
                }
                return ReadX::Fail(Rule::WfcPeBetweenDeclarations);
            },
        };
        proof {
            lemma_text_step(f as nat, sa, cur@, ownl@, c, st, t@, k as int, i as int);
        }
        let it = slice_subrange(t, k, k + i);
        let r = read_item_x(f, sa, &cur, &ownl, c, stack, it);
        match r {
            ReadX::Ok(o1, c1) => {
                let ghost cur0 = cur@;
                let ghost own0 = ownl@;
                let ghost acc0 = acc@;
                let cur2 = concat(&cur, &o1);
                cur = cur2;
                let acc2 = concat(&acc, &o1);
                acc = acc2;
                if stack.is_empty() && !is_pe_reference(it) {
                    let o2 = concat(&ownl, it);
                    ownl = o2;
                }
                c = c1;
                k += i;
                proof {
                    lemma_prepend(acc0, o1@, read_text(f as nat, sa, cur@, ownl@, c, st, t@.subrange(k as int, len as int)));
                    assert(cur@ =~= pre@ + acc@);
                }
            },
            other => {
                return other;
            },
        }
    }
    proof {
        assert(t@.subrange(len as int, len as int) =~= Seq::<u32>::empty());
    }
    ReadX::Ok(acc, c)
}

// --- Fuel ------------------------------------------------------------------------------------

/// More fuel does not change an item's reading that did not run out.
pub proof fn lemma_mono_item(f: nat, g: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, it: Seq<u32>)
    requires
        f <= g,
        !(read_item(f, sa, pre, own, cut, stack, it) is Fuel),
    ensures
        read_item(g, sa, pre, own, cut, stack, it) == read_item(f, sa, pre, own, cut, stack, it),
    decreases f, it.len(), 0nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(entity_or_attlist_decl);
    hide(pe_binds);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if !(sa && stack.len() == 0 && !pe_binds(own, n, p_pe_def())) && exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            if f > 0 && !stack.contains(n) && wfc_pes_in_internal_subset()(pe_rt(pre, n)) {
                lemma_mono_text((f - 1) as nat, (g - 1) as nat, sa, pre + str(" "), own, cut, stack.push(n), pe_rt(pre, n));
            }
        }
    }
}

/// More fuel does not change a text's reading that did not run out.
pub proof fn lemma_mono_text(f: nat, g: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, t: Seq<u32>)
    requires
        f <= g,
        !(read_text(f, sa, pre, own, cut, stack, t) is Fuel),
    ensures
        read_text(g, sa, pre, own, cut, stack, t) == read_text(f, sa, pre, own, cut, stack, t),
    decreases f, t.len(), 1nat,
{
    hide(item);
    hide(wfc_pes_in_internal_subset);
    hide(p_pe_reference);
    hide(entity_or_attlist_decl);
    hide(pe_rt_of);
    hide(pe_binds);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        let i = first_item(t);
        if 1 <= i <= t.len() {
            let it = t.subrange(0, i);
            lemma_mono_item(f, g, sa, pre, own, cut, stack, it);
            match read_item(f, sa, pre, own, cut, stack, it) {
                Read::Ok(o1, c1) => {
                    let own2 = if stack.len() == 0 && !p_pe_reference()(it) {
                        own + it
                    } else {
                        own
                    };
                    lemma_mono_text(f, g, sa, pre + o1, own2, c1, stack, t.subrange(i, t.len() as int));
                },
                _ => {},
            }
        }
    }
}

/// A fuel that does not run out has a least one below it.
proof fn lemma_least_fuel(sa: bool, x: Seq<u32>, f: nat) -> (m: nat)
    requires
        !(dtd_read_at(f, sa, x) is Fuel),
    ensures
        m <= f,
        !(dtd_read_at(m, sa, x) is Fuel),
        forall|g: nat| g < m ==> dtd_read_at(g, sa, x) is Fuel,
    decreases f,
{
    if exists|g: nat| g < f && !(#[trigger] dtd_read_at(g, sa, x) is Fuel) {
        let g = choose|g: nat| g < f && !(#[trigger] dtd_read_at(g, sa, x) is Fuel);
        lemma_least_fuel(sa, x, g)
    } else {
        f
    }
}

/// The reading at any fuel that does not run out is the reading (`dtd_read`).
pub proof fn lemma_dtd_read_at(sa: bool, x: Seq<u32>, f: nat)
    requires
        !(dtd_read_at(f, sa, x) is Fuel),
    ensures
        dtd_read(sa, x) == dtd_read_at(f, sa, x),
{
    let m0 = lemma_least_fuel(sa, x, f);
    assert(!(dtd_read_at(m0, sa, x) is Fuel) && forall|g: nat| g < m0 ==> dtd_read_at(g, sa, x) is Fuel);
    let m = choose|m: nat| !(#[trigger] dtd_read_at(m, sa, x) is Fuel) && forall|g: nat| g < m ==> dtd_read_at(g, sa, x) is Fuel;
    if m > f {
        assert(dtd_read_at(f, sa, x) is Fuel);
    }
    lemma_mono_text(m, f, sa, Seq::empty(), Seq::empty(), false, Seq::empty(), x);
}

/// Executable: the internal subset `x` as read (`dtd_read`), with fuel `x.len()`, which never
/// runs out (`interp::fuel::lemma_dtd_read_fuel`).
pub fn dtd_read_x(sa: bool, x: &[u32]) -> (r: ReadX)
    ensures
        rx_view(r) == dtd_read(sa, x@),
        !(rx_view(r) is Fuel),
{
    let mut stack: Vec<Vec<u32>> = Vec::new();
    proof {
        assert(sv(stack@) =~= Seq::<Seq<u32>>::empty());
    }
    let e: Vec<u32> = Vec::new();
    let r = read_text_x(x.len(), sa, e.as_slice(), e.as_slice(), false, &mut stack, x);
    proof {
        assert(e@ =~= Seq::<u32>::empty());
        crate::interp::fuel::lemma_dtd_read_fuel(sa, x@);
    }
    r
}

// --- The default values of the DTD as read (decision 0009) ---------------------------------

/// Executable: an `AttlistDecl` read, as the lengths of the DTD as read and of the internal
/// subset's own declarations before it, whether it is in the internal subset itself, and the
/// declaration (`DefaultRoot`).
pub type RootX = (usize, usize, bool, Vec<u32>);

/// The executable roots `xs` stand for `ys`, their prefixes taken from `p` (the DTD as read) and
/// `w` (the internal subset's own declarations).
pub open spec fn roots_ok(
    xs: Seq<RootX>,
    ys: Seq<(Seq<u32>, Seq<u32>, bool, Seq<u32>)>,
    p: Seq<u32>,
    w: Seq<u32>,
) -> bool {
    &&& xs.len() == ys.len()
    &&& forall|i: int|
        0 <= i < xs.len() ==> {
            &&& #[trigger] xs[i].0 <= p.len()
            &&& xs[i].1 <= w.len()
            &&& ys[i] == (p.subrange(0, xs[i].0 as int), w.subrange(0, xs[i].1 as int), xs[i].2, xs[i].3@)
        }
}

/// `a` begins `b`.
pub open spec fn begins(a: Seq<u32>, b: Seq<u32>) -> bool {
    a.len() <= b.len() && b.subrange(0, a.len() as int) == a
}

/// The prefixes stay the same when `p` and `w` grow.
proof fn lemma_roots_ok_grow(
    xs: Seq<RootX>,
    ys: Seq<(Seq<u32>, Seq<u32>, bool, Seq<u32>)>,
    p: Seq<u32>,
    w: Seq<u32>,
    p2: Seq<u32>,
    w2: Seq<u32>,
)
    requires
        roots_ok(xs, ys, p, w),
        begins(p, p2),
        begins(w, w2),
    ensures
        roots_ok(xs, ys, p2, w2),
{
    assert forall|i: int| 0 <= i < xs.len() implies {
        &&& #[trigger] xs[i].0 <= p2.len()
        &&& xs[i].1 <= w2.len()
        &&& ys[i] == (p2.subrange(0, xs[i].0 as int), w2.subrange(0, xs[i].1 as int), xs[i].2, xs[i].3@)
    } by {
        assert(xs[i].0 <= p.len());
        assert(p2.subrange(0, xs[i].0 as int) =~= p.subrange(0, xs[i].0 as int)) by {
            assert(p2.subrange(0, p.len() as int) == p);
            assert forall|j: int| 0 <= j < xs[i].0 implies p2[j] == p[j] by {
                assert(p2.subrange(0, p.len() as int)[j] == p2[j]);
            }
        }
        assert(w2.subrange(0, xs[i].1 as int) =~= w.subrange(0, xs[i].1 as int)) by {
            assert(w2.subrange(0, w.len() as int) == w);
            assert forall|j: int| 0 <= j < xs[i].1 implies w2[j] == w[j] by {
                assert(w2.subrange(0, w.len() as int)[j] == w2[j]);
            }
        }
    }
}

/// Roots side by side.
proof fn lemma_roots_ok_cat(
    xs1: Seq<RootX>,
    ys1: Seq<(Seq<u32>, Seq<u32>, bool, Seq<u32>)>,
    xs2: Seq<RootX>,
    ys2: Seq<(Seq<u32>, Seq<u32>, bool, Seq<u32>)>,
    p: Seq<u32>,
    w: Seq<u32>,
)
    requires
        roots_ok(xs1, ys1, p, w),
        roots_ok(xs2, ys2, p, w),
    ensures
        roots_ok(xs1 + xs2, ys1 + ys2, p, w),
{
    let xs = xs1 + xs2;
    let ys = ys1 + ys2;
    assert forall|i: int| 0 <= i < xs.len() implies {
        &&& #[trigger] xs[i].0 <= p.len()
        &&& xs[i].1 <= w.len()
        &&& ys[i] == (p.subrange(0, xs[i].0 as int), w.subrange(0, xs[i].1 as int), xs[i].2, xs[i].3@)
    } by {
        if i < xs1.len() {
            assert(xs[i] == xs1[i] && ys[i] == ys1[i]);
        } else {
            assert(xs[i] == xs2[i - xs1.len()] && ys[i] == ys2[i - xs1.len()]);
        }
    }
}

/// One step of `roots_text` from `k`: the first item, then the rest.
proof fn lemma_roots_step(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    t: Seq<u32>,
    k: int,
    i: int,
)
    requires
        0 <= k < t.len(),
        wfc_pes_in_internal_subset()(t.subrange(k, t.len() as int)),
        item_split(t.subrange(k, t.len() as int), i),
        first_item(t.subrange(k, t.len() as int)) == i,
    ensures
        1 <= i <= t.len() - k,
        roots_text(f, sa, pre, own, cut, stack, t.subrange(k, t.len() as int)) == match read_item(
            f,
            sa,
            pre,
            own,
            cut,
            stack,
            t.subrange(k, k + i),
        ) {
            Read::Ok(o1, c1) => roots_item(f, sa, pre, own, cut, stack, t.subrange(k, k + i)) + roots_text(
                f,
                sa,
                pre + o1,
                own_after(stack, own, t.subrange(k, k + i)),
                c1,
                stack,
                t.subrange(k + i, t.len() as int),
            ),
            _ => roots_item(f, sa, pre, own, cut, stack, t.subrange(k, k + i)),
        },
{
    hide(first_item);
    hide(markupdecl_without_pe);
    hide(item);
    hide(wfc_pes_in_internal_subset);
    hide(p_pe_reference);
    hide(entity_or_attlist_decl);
    hide(pe_rt_of);
    hide(pe_binds);
    hide(read_item);
    lemma_text_step(f, sa, pre, own, cut, stack, t, k, i);
    let u = t.subrange(k, t.len() as int);
    assert(u.subrange(0, i) =~= t.subrange(k, k + i));
    assert(u.subrange(i, u.len() as int) =~= t.subrange(k + i, t.len() as int));
    let it = u.subrange(0, i);
    assert(u.len() != 0);
    assert(first_item(u) == i);
    assert(wfc_pes_in_internal_subset()(u));
    let rest = u.subrange(i, u.len() as int);
    assert(own_after(stack, own, it) == (if stack.len() == 0 && !p_pe_reference()(it) { own + it } else { own }));
    assert(roots_text(f, sa, pre, own, cut, stack, u) == match read_item(f, sa, pre, own, cut, stack, it) {
        Read::Ok(o1, c1) => roots_item(f, sa, pre, own, cut, stack, it) + roots_text(f, sa, pre + o1, own_after(stack, own, it), c1, stack, rest),
        _ => roots_item(f, sa, pre, own, cut, stack, it),
    });
}

/// Executable: one item `it` read with fuel `f` (`read_item`), with its `AttlistDecl`s
/// (`roots_item`), their prefixes taken from `pre` followed by the output and from `own`.
#[allow(clippy::vec_init_then_push)]
fn roots_item_x(
    f: usize,
    sa: bool,
    pre: &[u32],
    own: &[u32],
    cut: bool,
    stack: &mut Vec<Vec<u32>>,
    it: &[u32],
) -> (r: (ReadX, Vec<RootX>))
    ensures
        rx_view(r.0) == read_item(f as nat, sa, pre@, own@, cut, sv(old(stack)@), it@),
        final(stack)@ == old(stack)@,
        match r.0 {
            ReadX::Ok(o, _) => roots_ok(r.1@, roots_item(f as nat, sa, pre@, own@, cut, sv(old(stack)@), it@), pre@ + o@, own@),
            _ => true,
        },
    decreases f, it@.len(), 0nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(pe_binds);
    hide(pe_rt_of);
    hide(pe_rt);
    hide(entity_or_attlist_decl);
    hide(p_pe_reference);
    hide(p_name_grammar);
    hide(p_attlist_decl);
    proof {
        reveal_strlit(" ");
        assert(str(" ") =~= seq![0x20u32]);
    }
    if is_pe_reference(it) && it.len() >= 2 {
        let n = slice_subrange(it, 1, it.len() - 1);
        proof {
            lemma_ref_name(it@);
            assert(n@ == it@.subrange(1, it@.len() - 1));
        }
        if sa && stack.is_empty() {
            let (d, _) = pe_lookup(own, n);
            if !d {
                return (ReadX::Fail(Rule::WfcEntityDeclared), Vec::new());
            }
        }
        let (_, rt) = pe_lookup(pre, n);
        match rt {
            Some(r) => {
                proof {
                    assert(pe_rt_of(pre@, n@, r@));
                }
                if f == 0 {
                    return (ReadX::Fuel, Vec::new());
                }
                if stack_contains(stack.as_slice(), n) {
                    return (ReadX::Fail(Rule::WfcNoRecursion), Vec::new());
                }
                if !is_pes_in_internal_subset(&r) {
                    return (ReadX::Fail(Rule::WfcPeBetweenDeclarations), Vec::new());
                }
                let sp: [u32; 1] = [0x20];
                let pre2 = concat(pre, &sp);
                let ghost s0 = stack@;
                stack.push(copy_slice(n));
                proof {
                    assert(sv(stack@) =~= sv(s0).push(n@));
                }
                let (res, rs, _ownf) = roots_text_x(f - 1, sa, &pre2, own, cut, stack, &r);
                let _ = stack.pop();
                proof {
                    assert(stack@ =~= s0);
                }
                proof {
                    assert(sp@ =~= str(" "));
                    assert(pe_rt(pre@, n@) == r@) by {
                        reveal(pe_rt);
                        reveal(pe_rt_of);
                    }
                    assert(rx_view(res) == read_text((f - 1) as nat, sa, pre@ + str(" "), own@, cut, sv(s0).push(n@), pe_rt(pre@, n@)));
                }
                match res {
                    ReadX::Ok(o, c) => {
                        let o1 = concat(&sp, &o);
                        let o2 = concat(&o1, &sp);
                        assert(o2@ == str(" ") + o@ + str(" "));
                        proof {
                            assert(_ownf@ == own@);
                            let big = pre@ + o2@;
                            let small = pre2@ + o@;
                            assert(big.subrange(0, small.len() as int) =~= small);
                            assert(own@.subrange(0, own@.len() as int) =~= own@);
                            lemma_roots_ok_grow(
                                rs@,
                                roots_text((f - 1) as nat, sa, pre@ + str(" "), own@, cut, sv(s0).push(n@), r@),
                                small,
                                own@,
                                big,
                                own@,
                            );
                        }
                        (ReadX::Ok(o2, c), rs)
                    },
                    other => (other, rs),
                }
            },
            None => {
                (ReadX::Ok(Vec::new(), cut || !sa), Vec::new())
            },
        }
    } else if cut && is_entity_or_attlist_decl(it) {
        (ReadX::Ok(Vec::new(), cut), Vec::new())
    } else if is_attlist_decl(it) {
        let d = copy_slice(it);
        let mut rs: Vec<RootX> = Vec::new();
        rs.push((pre.len(), own.len(), stack.is_empty(), copy_slice(it)));
        proof {
            let p = pre@ + d@;
            assert(p.subrange(0, pre@.len() as int) =~= pre@);
            assert(own@.subrange(0, own@.len() as int) =~= own@);
            assert(sv(stack@).len() == stack@.len());
            assert(roots_item(f as nat, sa, pre@, own@, cut, sv(stack@), it@) == seq![(pre@, own@, stack@.len() == 0, it@)]);
            assert(rs@[0].3@ == it@);
        }
        (ReadX::Ok(d, cut), rs)
    } else {
        (ReadX::Ok(copy_slice(it), cut), Vec::new())
    }
}

/// Executable: the text `t` read with fuel `f` (`read_text`), with its `AttlistDecl`s
/// (`roots_text`) and the internal subset's own declarations after it.
fn roots_text_x(
    f: usize,
    sa: bool,
    pre: &[u32],
    own: &[u32],
    cut: bool,
    stack: &mut Vec<Vec<u32>>,
    t: &[u32],
) -> (r: (ReadX, Vec<RootX>, Vec<u32>))
    ensures
        rx_view(r.0) == read_text(f as nat, sa, pre@, own@, cut, sv(old(stack)@), t@),
        final(stack)@ == old(stack)@,
        match r.0 {
            ReadX::Ok(o, _) => roots_ok(r.1@, roots_text(f as nat, sa, pre@, own@, cut, sv(old(stack)@), t@), pre@ + o@, r.2@),
            _ => true,
        },
        begins(own@, r.2@),
        old(stack)@.len() > 0 ==> r.2@ == own@,
    decreases f, t@.len(), 1nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(read_item);
    hide(roots_item);
    hide(first_item);
    hide(item_split);
    hide(p_pe_reference);
    proof {
        assert(own@.subrange(0, own@.len() as int) =~= own@);
    }
    if t.is_empty() || !is_pes_in_internal_subset(t) {
        return (ReadX::Ok(Vec::new(), cut), Vec::new(), copy_slice(own));
    }
    let tc = cp_wtable(t);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == t@,
            k2 <= _s2@.len(),
            tc@.len() == t@.len() + 1,
            forall|k: int| 0 <= k <= t@.len() ==> (#[trigger] tc@[k]).wf() && is_ends(t@, k, p_cp(), tc@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { tc[k2].copy() };
    let suf = suf_table(t, &cp);
    let len = t.len();
    let ghost st = sv(stack@);
    let ghost whole = read_text(f as nat, sa, pre@, own@, cut, st, t@);
    let ghost wroots = roots_text(f as nat, sa, pre@, own@, cut, st, t@);
    let mut k: usize = 0;
    let mut cur = copy_slice(pre);
    let mut acc: Vec<u32> = Vec::new();
    let mut ownl = copy_slice(own);
    let mut c = cut;
    let mut rs: Vec<RootX> = Vec::new();
    let ghost mut rsp: Seq<(Seq<u32>, Seq<u32>, bool, Seq<u32>)> = Seq::empty();
    proof {
        assert(t@.subrange(0, len as int) =~= t@);
        lemma_prepend(Seq::empty(), Seq::empty(), whole);
        assert(rsp + wroots =~= wroots);
    }
    while k < len
        invariant
            len == t@.len(),
            k <= len,
            t@.len() < usize::MAX,
            wends_fn_at(&cp, t, p_cp()),
            suf_ok(t@, suf@),
            suf@[k as int],
            stack@ == old(stack)@,
            st == sv(stack@),
            cur@ == pre@ + acc@,
            whole == read_text(f as nat, sa, pre@, own@, cut, st, t@),
            prepend(acc@, read_text(f as nat, sa, cur@, ownl@, c, st, t@.subrange(k as int, len as int))) == whole,
            wroots == roots_text(f as nat, sa, pre@, own@, cut, st, t@),
            rsp + roots_text(f as nat, sa, cur@, ownl@, c, st, t@.subrange(k as int, len as int)) == wroots,
            roots_ok(rs@, rsp, cur@, ownl@),
            begins(own@, ownl@),
            stack@.len() > 0 ==> ownl@ == own@,
        decreases len - k,
    {
        let ghost u = t@.subrange(k as int, len as int);
        let i = match first_item_at(t, &cp, &suf, k) {
            Some(i) => i,
            None => {
                proof {
                    lemma_has_split(u);
                }
                return (ReadX::Fail(Rule::WfcPeBetweenDeclarations), rs, ownl);
            },
        };
        proof {
            lemma_text_step(f as nat, sa, cur@, ownl@, c, st, t@, k as int, i as int);
            lemma_roots_step(f as nat, sa, cur@, ownl@, c, st, t@, k as int, i as int);
        }
        let it = slice_subrange(t, k, k + i);
        let (r, ri) = roots_item_x(f, sa, &cur, &ownl, c, stack, it);
        match r {
            ReadX::Ok(o1, c1) => {
                let ghost cur0 = cur@;
                let ghost own0 = ownl@;
                let ghost acc0 = acc@;
                let ghost rsp0 = rsp;
                let ghost rs0 = rs@;
                let ghost rit = roots_item(f as nat, sa, cur0, own0, c, st, it@);
                let cur2 = concat(&cur, &o1);
                cur = cur2;
                let acc2 = concat(&acc, &o1);
                acc = acc2;
                if stack.is_empty() && !is_pe_reference(it) {
                    let o2 = concat(&ownl, it);
                    ownl = o2;
                }
                c = c1;
                k += i;
                let mut ri2 = ri;
                rs.append(&mut ri2);
                proof {
                    rsp = rsp0 + rit;
                    lemma_prepend(acc0, o1@, read_text(f as nat, sa, cur@, ownl@, c, st, t@.subrange(k as int, len as int)));
                    assert(cur@ =~= pre@ + acc@);
                    assert(ownl@ == own_after(st, own0, it@));
                    assert(begins(cur0, cur@)) by {
                        assert(cur@.subrange(0, cur0.len() as int) =~= cur0);
                    }
                    assert(begins(own0, ownl@)) by {
                        assert(ownl@.subrange(0, own0.len() as int) =~= own0);
                    }
                    assert(begins(own@, ownl@)) by {
                        assert(ownl@.subrange(0, own@.len() as int) =~= own@) by {
                            assert(own0.subrange(0, own@.len() as int) == own@);
                            assert forall|j: int| 0 <= j < own@.len() implies ownl@[j] == own@[j] by {
                                assert(own0.subrange(0, own@.len() as int)[j] == own0[j]);
                                assert(ownl@.subrange(0, own0.len() as int)[j] == ownl@[j]);
                            }
                        }
                    }
                    lemma_roots_ok_grow(rs0, rsp0, cur0, own0, cur@, ownl@);
                    assert(cur@.subrange(0, cur@.len() as int) =~= cur@);
                    lemma_roots_ok_grow(ri@, rit, cur@, own0, cur@, ownl@);
                    lemma_roots_ok_cat(rs0, rsp0, ri@, rit, cur@, ownl@);
                    assert(rs@ =~= rs0 + ri@);
                    assert(rsp0 + (rit + roots_text(f as nat, sa, cur@, ownl@, c, st, t@.subrange(k as int, len as int))) =~= rsp
                        + roots_text(f as nat, sa, cur@, ownl@, c, st, t@.subrange(k as int, len as int)));
                }
            },
            other => {
                return (other, rs, ownl);
            },
        }
    }
    proof {
        assert(t@.subrange(len as int, len as int) =~= Seq::<u32>::empty());
        assert(rsp + Seq::empty() =~= rsp);
    }
    (ReadX::Ok(acc, c), rs, ownl)
}

/// More fuel does not change an item's `AttlistDecl`s when its reading did not run out.
proof fn lemma_mono_roots_item(f: nat, g: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, it: Seq<u32>)
    requires
        f <= g,
        !(read_item(f, sa, pre, own, cut, stack, it) is Fuel),
    ensures
        roots_item(g, sa, pre, own, cut, stack, it) == roots_item(f, sa, pre, own, cut, stack, it),
    decreases f, it.len(), 0nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(entity_or_attlist_decl);
    hide(pe_binds);
    hide(p_attlist_decl);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if !(sa && stack.len() == 0 && !pe_binds(own, n, p_pe_def())) && exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            if f > 0 && !stack.contains(n) && wfc_pes_in_internal_subset()(pe_rt(pre, n)) {
                lemma_mono_roots_text((f - 1) as nat, (g - 1) as nat, sa, pre + str(" "), own, cut, stack.push(n), pe_rt(pre, n));
            }
        }
    }
}

/// More fuel does not change a text's `AttlistDecl`s when its reading did not run out.
proof fn lemma_mono_roots_text(f: nat, g: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, t: Seq<u32>)
    requires
        f <= g,
        !(read_text(f, sa, pre, own, cut, stack, t) is Fuel),
    ensures
        roots_text(g, sa, pre, own, cut, stack, t) == roots_text(f, sa, pre, own, cut, stack, t),
    decreases f, t.len(), 1nat,
{
    hide(item);
    hide(wfc_pes_in_internal_subset);
    hide(p_pe_reference);
    hide(entity_or_attlist_decl);
    hide(pe_rt_of);
    hide(pe_binds);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        let i = first_item(t);
        if 1 <= i <= t.len() {
            let it = t.subrange(0, i);
            lemma_mono_item(f, g, sa, pre, own, cut, stack, it);
            lemma_mono_roots_item(f, g, sa, pre, own, cut, stack, it);
            match read_item(f, sa, pre, own, cut, stack, it) {
                Read::Ok(o1, c1) => {
                    let own2 = if stack.len() == 0 && !p_pe_reference()(it) {
                        own + it
                    } else {
                        own
                    };
                    let rest = t.subrange(i, t.len() as int);
                    assert(read_text(f, sa, pre, own, cut, stack, t) == prepend(o1, read_text(f, sa, pre + o1, own2, c1, stack, rest)));
                    lemma_mono_roots_text(f, g, sa, pre + o1, own2, c1, stack, rest);
                    assert(roots_text(f, sa, pre, own, cut, stack, t) == roots_item(f, sa, pre, own, cut, stack, it) + roots_text(f, sa, pre + o1, own2, c1, stack, rest));
                    assert(roots_text(g, sa, pre, own, cut, stack, t) == roots_item(g, sa, pre, own, cut, stack, it) + roots_text(g, sa, pre + o1, own2, c1, stack, rest));
                },
                _ => {
                    assert(roots_text(f, sa, pre, own, cut, stack, t) == roots_item(f, sa, pre, own, cut, stack, it));
                    assert(roots_text(g, sa, pre, own, cut, stack, t) == roots_item(g, sa, pre, own, cut, stack, it));
                },
            }
        }
    }
}

/// The `AttlistDecl`s at any fuel whose reading succeeds are `dtd_roots`.
pub proof fn lemma_dtd_roots_at(sa: bool, x: Seq<u32>, f: nat)
    requires
        dtd_read_at(f, sa, x) is Ok,
    ensures
        dtd_roots(sa, x) == roots_text(f, sa, Seq::empty(), Seq::empty(), false, Seq::empty(), x),
{
    lemma_dtd_read_at(sa, x, f);
    let m0 = lemma_least_fuel(sa, x, f);
    assert(!(dtd_read_at(m0, sa, x) is Fuel) && forall|g: nat| g < m0 ==> dtd_read_at(g, sa, x) is Fuel);
    let m = choose|m: nat| !(#[trigger] dtd_read_at(m, sa, x) is Fuel) && forall|g: nat| g < m ==> dtd_read_at(g, sa, x) is Fuel;
    if m > f {
        assert(dtd_read_at(f, sa, x) is Fuel);
    }
    lemma_mono_roots_text(m, f, sa, Seq::empty(), Seq::empty(), false, Seq::empty(), x);
}

/// Every root an item reads is an `AttlistDecl`.
proof fn lemma_roots_item_attlist(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, it: Seq<u32>)
    ensures
        forall|k: int| 0 <= k < roots_item(f, sa, pre, own, cut, stack, it).len() ==> p_attlist_decl()(#[trigger] roots_item(f, sa, pre, own, cut, stack, it)[k].3),
    decreases f, it.len(), 0nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(entity_or_attlist_decl);
    hide(pe_binds);
    hide(p_attlist_decl);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if !(sa && stack.len() == 0 && !pe_binds(own, n, p_pe_def())) && exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            if f > 0 && !stack.contains(n) && wfc_pes_in_internal_subset()(pe_rt(pre, n)) {
                lemma_roots_text_attlist((f - 1) as nat, sa, pre + str(" "), own, cut, stack.push(n), pe_rt(pre, n));
                assert(roots_item(f, sa, pre, own, cut, stack, it) == roots_text((f - 1) as nat, sa, pre + str(" "), own, cut, stack.push(n), pe_rt(pre, n)));
            } else {
                assert(roots_item(f, sa, pre, own, cut, stack, it).len() == 0);
            }
        } else {
            assert(roots_item(f, sa, pre, own, cut, stack, it).len() == 0);
        }
    } else if !(cut && entity_or_attlist_decl()(it)) && p_attlist_decl()(it) {
        let rt = seq![(pre, own, stack.len() == 0, it)];
        assert(roots_item(f, sa, pre, own, cut, stack, it) == rt);
        assert(rt[0].3 == it);
    } else {
        assert(roots_item(f, sa, pre, own, cut, stack, it).len() == 0);
    }
}

/// Every root a text reads is an `AttlistDecl`.
proof fn lemma_roots_text_attlist(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, t: Seq<u32>)
    ensures
        forall|k: int| 0 <= k < roots_text(f, sa, pre, own, cut, stack, t).len() ==> p_attlist_decl()(#[trigger] roots_text(f, sa, pre, own, cut, stack, t)[k].3),
    decreases f, t.len(), 1nat,
{
    hide(item);
    hide(wfc_pes_in_internal_subset);
    hide(p_pe_reference);
    hide(entity_or_attlist_decl);
    hide(pe_rt_of);
    hide(pe_binds);
    hide(p_attlist_decl);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        let i = first_item(t);
        if 1 <= i <= t.len() {
            let it = t.subrange(0, i);
            lemma_roots_item_attlist(f, sa, pre, own, cut, stack, it);
            let r1 = roots_item(f, sa, pre, own, cut, stack, it);
            match read_item(f, sa, pre, own, cut, stack, it) {
                Read::Ok(o1, c1) => {
                    let own2 = if stack.len() == 0 && !p_pe_reference()(it) {
                        own + it
                    } else {
                        own
                    };
                    let rest = t.subrange(i, t.len() as int);
                    lemma_roots_text_attlist(f, sa, pre + o1, own2, c1, stack, rest);
                    let r2 = roots_text(f, sa, pre + o1, own2, c1, stack, rest);
                    assert(roots_text(f, sa, pre, own, cut, stack, t) == r1 + r2);
                    assert forall|k: int| 0 <= k < (r1 + r2).len() implies p_attlist_decl()(#[trigger] (r1 + r2)[k].3) by {
                        if k < r1.len() {
                            assert((r1 + r2)[k] == r1[k]);
                        } else {
                            assert((r1 + r2)[k] == r2[k - r1.len()]);
                        }
                    }
                },
                _ => {
                    assert(roots_text(f, sa, pre, own, cut, stack, t) == r1);
                },
            }
        }
    }
}

/// Every default root of the DTD as read is an [52] `AttlistDecl`.
pub proof fn lemma_dtd_roots_attlist(sa: bool, x: Seq<u32>)
    ensures
        forall|k: int| 0 <= k < dtd_roots(sa, x).len() ==> p_attlist_decl()(#[trigger] dtd_roots(sa, x)[k].3),
{
    if dtd_read(sa, x) is Ok {
        let f = choose|f: nat| !(#[trigger] dtd_read_at(f, sa, x) is Fuel) && forall|g: nat| g < f ==> dtd_read_at(g, sa, x) is Fuel;
        lemma_roots_text_attlist(f, sa, Seq::empty(), Seq::empty(), false, Seq::empty(), x);
    }
}

/// Executable: the internal subset `x` as read (`dtd_read`), with its `AttlistDecl`s
/// (`dtd_roots`), their prefixes taken from the output and from the internal subset's own
/// declarations (the third component). A reading that fails returns no roots.
pub fn dtd_roots_x(sa: bool, x: &[u32]) -> (r: (ReadX, Vec<RootX>, Vec<u32>))
    ensures
        rx_view(r.0) == dtd_read(sa, x@),
        !(rx_view(r.0) is Fuel),
        match r.0 {
            ReadX::Ok(o, _) => roots_ok(r.1@, dtd_roots(sa, x@), o@, r.2@),
            _ => r.1@.len() == 0 && dtd_roots(sa, x@) == Seq::<DefaultRoot>::empty(),
        },
{
    let mut stack: Vec<Vec<u32>> = Vec::new();
    proof {
        assert(sv(stack@) =~= Seq::<Seq<u32>>::empty());
    }
    let e: Vec<u32> = Vec::new();
    let (res, rs, own) = roots_text_x(x.len(), sa, e.as_slice(), e.as_slice(), false, &mut stack, x);
    proof {
        assert(e@ =~= Seq::<u32>::empty());
        crate::interp::fuel::lemma_dtd_read_fuel(sa, x@);
    }
    match res {
        ReadX::Ok(o, c) => {
            proof {
                lemma_dtd_roots_at(sa, x@, x@.len() as nat);
                assert(e@ + o@ =~= o@);
            }
            (ReadX::Ok(o, c), rs, own)
        },
        // A failed reading has no roots (`dtd_roots`).
        other => (other, Vec::new(), own),
    }
}

// --- The budgeted reading (decision 0008) -----------------------------------------------------

/// The outcome of the executable budgeted reading: `ReadB`, with the output as a vector and the
/// measure in machine integers.
pub enum ReadBX {
    Ok(Vec<u32>, bool, (u64, u64, u64)),
    Fail(Rule),
    Limit(Limit),
    Fuel,
}

/// A measure in machine integers, as naturals.
pub open spec fn mv(u: (u64, u64, u64)) -> (nat, nat, nat) {
    (u.0 as nat, u.1 as nat, u.2 as nat)
}

/// The `ReadB` an executable outcome stands for.
pub open spec fn rbx_view(r: ReadBX) -> ReadB {
    match r {
        ReadBX::Ok(o, c, u) => ReadB::Ok(o@, c, mv(u)),
        ReadBX::Fail(rule) => ReadB::Fail(rule),
        ReadBX::Limit(l) => ReadB::Limit(l),
        ReadBX::Fuel => ReadB::Fuel,
    }
}

/// The measure `u` is within the budget `lim`.
pub open spec fn within(u: (nat, nat, nat), lim: (nat, nat, nat)) -> bool {
    u.0 <= lim.0 && u.1 <= lim.1 && u.2 <= lim.2
}

/// A successful outcome ends within the budget.
pub open spec fn ends_within(r: ReadB, lim: (nat, nat, nat)) -> bool {
    match r {
        ReadB::Ok(_, _, u) => within(u, lim),
        _ => true,
    }
}

/// `r` with `a` emitted before it.
pub open spec fn prepend_b(a: Seq<u32>, r: ReadB) -> ReadB {
    match r {
        ReadB::Ok(o, c, u) => ReadB::Ok(a + o, c, u),
        other => other,
    }
}

pub proof fn lemma_prepend_b(a: Seq<u32>, b: Seq<u32>, r: ReadB)
    ensures
        prepend_b(a, prepend_b(b, r)) == prepend_b(a + b, r),
        prepend_b(Seq::empty(), r) == r,
{
    match r {
        ReadB::Ok(o, c, u) => {
            assert((a + b) + o =~= a + (b + o));
            assert(Seq::<u32>::empty() + o =~= o);
        },
        _ => {},
    }
}

/// One step of `read_text_b` from `k`: the first item, then the rest.
pub proof fn lemma_text_step_b(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    t: Seq<u32>,
    k: int,
    i: int,
)
    requires
        0 <= k < t.len(),
        wfc_pes_in_internal_subset()(t.subrange(k, t.len() as int)),
        item_split(t.subrange(k, t.len() as int), i),
        first_item(t.subrange(k, t.len() as int)) == i,
    ensures
        1 <= i <= t.len() - k,
        wfc_pes_in_internal_subset()(t.subrange(k + i, t.len() as int)),
        read_text_b(f, sa, lim, pre, own, cut, stack, u, t.subrange(k, t.len() as int)) == match read_item_b(
            f,
            sa,
            lim,
            pre,
            own,
            cut,
            stack,
            u,
            t.subrange(k, k + i),
        ) {
            ReadB::Ok(o1, c1, u1) => prepend_b(
                o1,
                read_text_b(f, sa, lim, pre + o1, own_after(stack, own, t.subrange(k, k + i)), c1, stack, u1, t.subrange(k + i, t.len() as int)),
            ),
            other => other,
        },
{
    hide(first_item);
    hide(markupdecl_without_pe);
    hide(item);
    hide(wfc_pes_in_internal_subset);
    hide(p_pe_reference);
    hide(entity_or_attlist_decl);
    hide(pe_rt_of);
    hide(pe_binds);
    lemma_text_step(f, sa, pre, own, cut, stack, t, k, i);
    let u0 = t.subrange(k, t.len() as int);
    assert(u0.subrange(0, i) =~= t.subrange(k, k + i));
    assert(u0.subrange(i, u0.len() as int) =~= t.subrange(k + i, t.len() as int));
    let it = u0.subrange(0, i);
    let rest = u0.subrange(i, u0.len() as int);
    assert(u0.len() != 0);
    assert(first_item(u0) == i);
    assert(wfc_pes_in_internal_subset()(u0));
    assert(own_after(stack, own, it) == (if stack.len() == 0 && !p_pe_reference()(it) { own + it } else { own }));
    assert(read_text_b(f, sa, lim, pre, own, cut, stack, u, u0) == match read_item_b(f, sa, lim, pre, own, cut, stack, u, it) {
        ReadB::Ok(o1, c1, u1) => match read_text_b(f, sa, lim, pre + o1, own_after(stack, own, it), c1, stack, u1, rest) {
            ReadB::Ok(o2, c2, u2) => ReadB::Ok(o1 + o2, c2, u2),
            other => other,
        },
        other => other,
    });
}

/// Executable: one item `it` read with fuel `f` and the budget `lim` from the measure `u`
/// (`read_item_b`).
#[allow(clippy::too_many_arguments)]
fn read_item_bx(
    f: usize,
    sa: bool,
    lim: (u64, u64, u64),
    pre: &[u32],
    own: &[u32],
    cut: bool,
    stack: &mut Vec<Vec<u32>>,
    u: (u64, u64, u64),
    it: &[u32],
) -> (r: ReadBX)
    requires
        within(mv(u), mv(lim)),
    ensures
        rbx_view(r) == read_item_b(f as nat, sa, mv(lim), pre@, own@, cut, sv(old(stack)@), mv(u), it@),
        ends_within(rbx_view(r), mv(lim)),
        final(stack)@ == old(stack)@,
    decreases f, it@.len(), 0nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(pe_binds);
    hide(pe_rt_of);
    hide(pe_rt);
    hide(entity_or_attlist_decl);
    hide(p_pe_reference);
    hide(p_name_grammar);
    proof {
        reveal_strlit(" ");
        assert(str(" ") =~= seq![0x20u32]);
    }
    if is_pe_reference(it) && it.len() >= 2 {
        let n = slice_subrange(it, 1, it.len() - 1);
        proof {
            lemma_ref_name(it@);
            assert(n@ == it@.subrange(1, it@.len() - 1));
        }
        if sa && stack.is_empty() {
            let (d, _) = pe_lookup(own, n);
            if !d {
                return ReadBX::Fail(Rule::WfcEntityDeclared);
            }
        }
        let (_, rt) = pe_lookup(pre, n);
        match rt {
            Some(r) => {
                proof {
                    assert(pe_rt_of(pre@, n@, r@));
                }
                if f == 0 {
                    return ReadBX::Fuel;
                }
                if stack_contains(stack.as_slice(), n) {
                    return ReadBX::Fail(Rule::WfcNoRecursion);
                }
                if !is_pes_in_internal_subset(&r) {
                    return ReadBX::Fail(Rule::WfcPeBetweenDeclarations);
                }
                let ghost u1 = measure_inc(mv(u), (stack@.len() + 1) as nat, r@);
                proof {
                    assert(sv(stack@).len() == stack@.len());
                    assert(pe_rt(pre@, n@) == r@) by {
                        reveal(pe_rt);
                        reveal(pe_rt_of);
                    }
                }
                // The measure with this inclusion, in wide integers.
                let d1: u128 = stack.len() as u128 + 1;
                let c1: u128 = u.1 as u128 + 1;
                let s1: u128 = u.2 as u128 + r.len() as u128;
                let dm: u128 = if (u.0 as u128) < d1 {
                    d1
                } else {
                    u.0 as u128
                };
                proof {
                    assert(dm == u1.0 && c1 == u1.1 && s1 == u1.2);
                }
                if dm > lim.0 as u128 {
                    proof {
                        assert(first_over(u1, mv(lim)) == Some(Limit::EntityExpansionDepth));
                    }
                    return ReadBX::Limit(Limit::EntityExpansionDepth);
                }
                if c1 > lim.1 as u128 {
                    proof {
                        assert(first_over(u1, mv(lim)) == Some(Limit::EntityExpansionCount));
                    }
                    return ReadBX::Limit(Limit::EntityExpansionCount);
                }
                if s1 > lim.2 as u128 {
                    proof {
                        assert(first_over(u1, mv(lim)) == Some(Limit::EntityExpansionSize));
                    }
                    return ReadBX::Limit(Limit::EntityExpansionSize);
                }
                let un: (u64, u64, u64) = (dm as u64, c1 as u64, s1 as u64);
                proof {
                    assert(mv(un) == u1);
                    assert(first_over(u1, mv(lim)) is None);
                }
                let sp: [u32; 1] = [0x20];
                let pre2 = concat(pre, &sp);
                let ghost s0 = stack@;
                stack.push(copy_slice(n));
                proof {
                    assert(sv(stack@) =~= sv(s0).push(n@));
                }
                let res = read_text_bx(f - 1, sa, lim, &pre2, own, cut, stack, un, &r);
                let _ = stack.pop();
                proof {
                    assert(stack@ =~= s0);
                }
                proof {
                    assert(sp@ =~= str(" "));
                    assert(rbx_view(res) == read_text_b((f - 1) as nat, sa, mv(lim), pre@ + str(" "), own@, cut, sv(s0).push(n@), u1, pe_rt(pre@, n@)));
                }
                match res {
                    ReadBX::Ok(o, c, u2) => {
                        let o1 = concat(&sp, &o);
                        let o2 = concat(&o1, &sp);
                        assert(o2@ == str(" ") + o@ + str(" "));
                        ReadBX::Ok(o2, c, u2)
                    },
                    other => other,
                }
            },
            None => {
                ReadBX::Ok(Vec::new(), cut || !sa, u)
            },
        }
    } else if cut && is_entity_or_attlist_decl(it) {
        ReadBX::Ok(Vec::new(), cut, u)
    } else {
        ReadBX::Ok(copy_slice(it), cut, u)
    }
}

/// Executable: the text `t` read with fuel `f` and the budget `lim` from the measure `u`
/// (`read_text_b`), item by item.
#[allow(clippy::too_many_arguments)]
fn read_text_bx(
    f: usize,
    sa: bool,
    lim: (u64, u64, u64),
    pre: &[u32],
    own: &[u32],
    cut: bool,
    stack: &mut Vec<Vec<u32>>,
    u: (u64, u64, u64),
    t: &[u32],
) -> (r: ReadBX)
    requires
        within(mv(u), mv(lim)),
    ensures
        rbx_view(r) == read_text_b(f as nat, sa, mv(lim), pre@, own@, cut, sv(old(stack)@), mv(u), t@),
        ends_within(rbx_view(r), mv(lim)),
        final(stack)@ == old(stack)@,
    decreases f, t@.len(), 1nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(read_item_b);
    hide(first_item);
    hide(item_split);
    hide(p_pe_reference);
    if t.is_empty() || !is_pes_in_internal_subset(t) {
        return ReadBX::Ok(Vec::new(), cut, u);
    }
    let tc = cp_wtable(t);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == t@,
            k2 <= _s2@.len(),
            tc@.len() == t@.len() + 1,
            forall|k: int| 0 <= k <= t@.len() ==> (#[trigger] tc@[k]).wf() && is_ends(t@, k, p_cp(), tc@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { tc[k2].copy() };
    let suf = suf_table(t, &cp);
    let len = t.len();
    let ghost st = sv(stack@);
    let ghost limn = mv(lim);
    let ghost whole = read_text_b(f as nat, sa, limn, pre@, own@, cut, st, mv(u), t@);
    let mut k: usize = 0;
    let mut cur = copy_slice(pre);
    let mut acc: Vec<u32> = Vec::new();
    let mut ownl = copy_slice(own);
    let mut c = cut;
    let mut um = u;
    proof {
        assert(t@.subrange(0, len as int) =~= t@);
        lemma_prepend_b(Seq::empty(), Seq::empty(), whole);
    }
    while k < len
        invariant
            len == t@.len(),
            k <= len,
            t@.len() < usize::MAX,
            wends_fn_at(&cp, t, p_cp()),
            suf_ok(t@, suf@),
            suf@[k as int],
            stack@ == old(stack)@,
            st == sv(stack@),
            limn == mv(lim),
            within(mv(um), limn),
            cur@ == pre@ + acc@,
            whole == read_text_b(f as nat, sa, limn, pre@, own@, cut, st, mv(u), t@),
            prepend_b(acc@, read_text_b(f as nat, sa, limn, cur@, ownl@, c, st, mv(um), t@.subrange(k as int, len as int))) == whole,
        decreases len - k,
    {
        let ghost u0 = t@.subrange(k as int, len as int);
        let i = match first_item_at(t, &cp, &suf, k) {
            Some(i) => i,
            None => {
                proof {
                    lemma_has_split(u0);
                }
                return ReadBX::Fail(Rule::WfcPeBetweenDeclarations);
            },
        };
        proof {
            lemma_text_step_b(f as nat, sa, limn, cur@, ownl@, c, st, mv(um), t@, k as int, i as int);
        }
        let it = slice_subrange(t, k, k + i);
        let r = read_item_bx(f, sa, lim, &cur, &ownl, c, stack, um, it);
        match r {
            ReadBX::Ok(o1, c1, u1) => {
                let ghost acc0 = acc@;
                let cur2 = concat(&cur, &o1);
                cur = cur2;
                let acc2 = concat(&acc, &o1);
                acc = acc2;
                if stack.is_empty() && !is_pe_reference(it) {
                    let o2 = concat(&ownl, it);
                    ownl = o2;
                }
                c = c1;
                um = u1;
                k += i;
                proof {
                    lemma_prepend_b(acc0, o1@, read_text_b(f as nat, sa, limn, cur@, ownl@, c, st, mv(um), t@.subrange(k as int, len as int)));
                    assert(cur@ =~= pre@ + acc@);
                }
            },
            other => {
                return other;
            },
        }
    }
    proof {
        assert(t@.subrange(len as int, len as int) =~= Seq::<u32>::empty());
    }
    ReadBX::Ok(acc, c, um)
}

// --- The budgeted reading and the reading ----------------------------------------------------

/// The `Read` a budgeted outcome stands for, when it is not a limit.
pub open spec fn strip(r: ReadB) -> Read {
    match r {
        ReadB::Ok(o, c, _) => Read::Ok(o, c),
        ReadB::Fail(rule) => Read::Fail(rule),
        _ => Read::Fuel,
    }
}

/// The budgeted reading of an item stops at a limit, or agrees with `read_item`.
pub proof fn lemma_agree_item(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    it: Seq<u32>,
)
    ensures
        read_item_b(f, sa, lim, pre, own, cut, stack, u, it) is Limit || strip(read_item_b(f, sa, lim, pre, own, cut, stack, u, it))
            == read_item(f, sa, pre, own, cut, stack, it),
    decreases f, it.len(), 0nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(entity_or_attlist_decl);
    hide(pe_binds);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if !(sa && stack.len() == 0 && !pe_binds(own, n, p_pe_def())) && exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if f > 0 && !stack.contains(n) && wfc_pes_in_internal_subset()(r) {
                let u1 = measure_inc(u, stack.len() + 1, r);
                if first_over(u1, lim) is None {
                    lemma_agree_text((f - 1) as nat, sa, lim, pre + str(" "), own, cut, stack.push(n), u1, r);
                }
            }
        }
    }
}

/// The budgeted reading of a text stops at a limit, or agrees with `read_text`.
pub proof fn lemma_agree_text(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    t: Seq<u32>,
)
    ensures
        read_text_b(f, sa, lim, pre, own, cut, stack, u, t) is Limit || strip(read_text_b(f, sa, lim, pre, own, cut, stack, u, t))
            == read_text(f, sa, pre, own, cut, stack, t),
    decreases f, t.len(), 1nat,
{
    hide(item);
    hide(wfc_pes_in_internal_subset);
    hide(p_pe_reference);
    hide(entity_or_attlist_decl);
    hide(pe_rt_of);
    hide(pe_binds);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        let i = first_item(t);
        if 1 <= i <= t.len() {
            let it = t.subrange(0, i);
            lemma_agree_item(f, sa, lim, pre, own, cut, stack, u, it);
            match read_item_b(f, sa, lim, pre, own, cut, stack, u, it) {
                ReadB::Ok(o1, c1, u1) => {
                    let own2 = if stack.len() == 0 && !p_pe_reference()(it) {
                        own + it
                    } else {
                        own
                    };
                    lemma_agree_text(f, sa, lim, pre + o1, own2, c1, stack, u1, t.subrange(i, t.len() as int));
                },
                _ => {},
            }
        }
    }
}

/// More fuel does not change an item's budgeted reading that did not run out.
proof fn lemma_mono_item_b(
    f: nat,
    g: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    it: Seq<u32>,
)
    requires
        f <= g,
        !(read_item_b(f, sa, lim, pre, own, cut, stack, u, it) is Fuel),
    ensures
        read_item_b(g, sa, lim, pre, own, cut, stack, u, it) == read_item_b(f, sa, lim, pre, own, cut, stack, u, it),
    decreases f, it.len(), 0nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(entity_or_attlist_decl);
    hide(pe_binds);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if !(sa && stack.len() == 0 && !pe_binds(own, n, p_pe_def())) && exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if f > 0 && !stack.contains(n) && wfc_pes_in_internal_subset()(r) {
                let u1 = measure_inc(u, stack.len() + 1, r);
                if first_over(u1, lim) is None {
                    lemma_mono_text_b((f - 1) as nat, (g - 1) as nat, sa, lim, pre + str(" "), own, cut, stack.push(n), u1, r);
                }
            }
        }
    }
}

/// More fuel does not change a text's budgeted reading that did not run out.
proof fn lemma_mono_text_b(
    f: nat,
    g: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    t: Seq<u32>,
)
    requires
        f <= g,
        !(read_text_b(f, sa, lim, pre, own, cut, stack, u, t) is Fuel),
    ensures
        read_text_b(g, sa, lim, pre, own, cut, stack, u, t) == read_text_b(f, sa, lim, pre, own, cut, stack, u, t),
    decreases f, t.len(), 1nat,
{
    hide(item);
    hide(wfc_pes_in_internal_subset);
    hide(p_pe_reference);
    hide(entity_or_attlist_decl);
    hide(pe_rt_of);
    hide(pe_binds);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        let i = first_item(t);
        if 1 <= i <= t.len() {
            let it = t.subrange(0, i);
            lemma_mono_item_b(f, g, sa, lim, pre, own, cut, stack, u, it);
            match read_item_b(f, sa, lim, pre, own, cut, stack, u, it) {
                ReadB::Ok(o1, c1, u1) => {
                    let own2 = if stack.len() == 0 && !p_pe_reference()(it) {
                        own + it
                    } else {
                        own
                    };
                    lemma_mono_text_b(f, g, sa, lim, pre + o1, own2, c1, stack, u1, t.subrange(i, t.len() as int));
                },
                _ => {},
            }
        }
    }
}

/// Within the depth limit, fuel one more than the depth left never runs out.
proof fn lemma_depth_item_b(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    it: Seq<u32>,
)
    requires
        stack.len() <= lim.0,
        f + stack.len() >= lim.0 + 1,
    ensures
        !(read_item_b(f, sa, lim, pre, own, cut, stack, u, it) is Fuel),
    decreases f, it.len(), 0nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(entity_or_attlist_decl);
    hide(pe_binds);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if !(sa && stack.len() == 0 && !pe_binds(own, n, p_pe_def())) && exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if f > 0 && !stack.contains(n) && wfc_pes_in_internal_subset()(r) {
                let u1 = measure_inc(u, stack.len() + 1, r);
                if first_over(u1, lim) is None {
                    lemma_depth_text_b((f - 1) as nat, sa, lim, pre + str(" "), own, cut, stack.push(n), u1, r);
                }
            }
        }
    }
}

/// Within the depth limit, fuel one more than the depth left never runs out.
proof fn lemma_depth_text_b(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    t: Seq<u32>,
)
    requires
        stack.len() <= lim.0,
        f + stack.len() >= lim.0 + 1,
    ensures
        !(read_text_b(f, sa, lim, pre, own, cut, stack, u, t) is Fuel),
    decreases f, t.len(), 1nat,
{
    hide(item);
    hide(wfc_pes_in_internal_subset);
    hide(p_pe_reference);
    hide(entity_or_attlist_decl);
    hide(pe_rt_of);
    hide(pe_binds);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        let i = first_item(t);
        if 1 <= i <= t.len() {
            let it = t.subrange(0, i);
            lemma_depth_item_b(f, sa, lim, pre, own, cut, stack, u, it);
            match read_item_b(f, sa, lim, pre, own, cut, stack, u, it) {
                ReadB::Ok(o1, c1, u1) => {
                    let own2 = if stack.len() == 0 && !p_pe_reference()(it) {
                        own + it
                    } else {
                        own
                    };
                    lemma_depth_text_b(f, sa, lim, pre + o1, own2, c1, stack, u1, t.subrange(i, t.len() as int));
                },
                _ => {},
            }
        }
    }
}

/// The budgeted reading of the internal subset `x` never runs out of fuel, and it stops at a
/// limit or agrees with the reading (`dtd_read`).
pub proof fn lemma_dtd_read_b(sa: bool, lim: (nat, nat, nat), x: Seq<u32>)
    ensures
        !(dtd_read_b(sa, lim, x) is Fuel),
        dtd_read_b(sa, lim, x) is Limit || strip(dtd_read_b(sa, lim, x)) == dtd_read(sa, x),
{
    let e = Seq::<u32>::empty();
    let z = (0nat, 0nat, 0nat);
    lemma_depth_text_b(lim.0 + 1, sa, lim, e, e, false, Seq::empty(), z, x);
    crate::interp::fuel::lemma_dtd_read_fuel(sa, x);
    let g = if x.len() > lim.0 + 1 { x.len() as nat } else { lim.0 + 1 };
    lemma_mono_text_b(lim.0 + 1, g, sa, lim, e, e, false, Seq::empty(), z, x);
    lemma_agree_text(g, sa, lim, e, e, false, Seq::empty(), z, x);
    lemma_mono_text(x.len() as nat, g, sa, e, e, false, Seq::empty(), x);
}

/// The measure `a` is at most `b`, in every part.
pub open spec fn le3(a: (nat, nat, nat), b: (nat, nat, nat)) -> bool {
    a.0 <= b.0 && a.1 <= b.1 && a.2 <= b.2
}

/// The measure of a successful outcome, or none.
pub open spec fn ok_measure(r: ReadB) -> Option<(nat, nat, nat)> {
    match r {
        ReadB::Ok(_, _, u) => Some(u),
        _ => None,
    }
}

/// An item's budgeted reading only adds to the measure, and a successful one reads the same with
/// any budget `lim2` its measure fits.
proof fn lemma_budget_item(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    lim2: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    it: Seq<u32>,
)
    ensures
        read_item_b(f, sa, lim, pre, own, cut, stack, u, it) is Ok ==> le3(u, ok_measure(read_item_b(f, sa, lim, pre, own, cut, stack, u, it))->0),
        read_item_b(f, sa, lim, pre, own, cut, stack, u, it) is Ok && within(ok_measure(read_item_b(f, sa, lim, pre, own, cut, stack, u, it))->0, lim2)
            ==> read_item_b(f, sa, lim2, pre, own, cut, stack, u, it) == read_item_b(f, sa, lim, pre, own, cut, stack, u, it),
    decreases f, it.len(), 0nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(entity_or_attlist_decl);
    hide(pe_binds);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if !(sa && stack.len() == 0 && !pe_binds(own, n, p_pe_def())) && exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if f > 0 && !stack.contains(n) && wfc_pes_in_internal_subset()(r) {
                let u1 = measure_inc(u, stack.len() + 1, r);
                if first_over(u1, lim) is None {
                    lemma_budget_text((f - 1) as nat, sa, lim, lim2, pre + str(" "), own, cut, stack.push(n), u1, r);
                }
            }
        }
    }
}

/// A text's budgeted reading only adds to the measure, and a successful one reads the same with
/// any budget `lim2` its measure fits.
proof fn lemma_budget_text(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    lim2: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    t: Seq<u32>,
)
    ensures
        read_text_b(f, sa, lim, pre, own, cut, stack, u, t) is Ok ==> le3(u, ok_measure(read_text_b(f, sa, lim, pre, own, cut, stack, u, t))->0),
        read_text_b(f, sa, lim, pre, own, cut, stack, u, t) is Ok && within(ok_measure(read_text_b(f, sa, lim, pre, own, cut, stack, u, t))->0, lim2)
            ==> read_text_b(f, sa, lim2, pre, own, cut, stack, u, t) == read_text_b(f, sa, lim, pre, own, cut, stack, u, t),
    decreases f, t.len(), 1nat,
{
    hide(item);
    hide(wfc_pes_in_internal_subset);
    hide(p_pe_reference);
    hide(entity_or_attlist_decl);
    hide(pe_rt_of);
    hide(pe_binds);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        let i = first_item(t);
        if 1 <= i <= t.len() {
            let it = t.subrange(0, i);
            lemma_budget_item(f, sa, lim, lim2, pre, own, cut, stack, u, it);
            match read_item_b(f, sa, lim, pre, own, cut, stack, u, it) {
                ReadB::Ok(o1, c1, u1) => {
                    let own2 = if stack.len() == 0 && !p_pe_reference()(it) {
                        own + it
                    } else {
                        own
                    };
                    lemma_budget_text(f, sa, lim, lim2, pre + o1, own2, c1, stack, u1, t.subrange(i, t.len() as int));
                },
                _ => {},
            }
        }
    }
}

/// A budgeted reading of the internal subset that succeeds reads the same with any budget its
/// measure fits: in particular with any larger budget (decision 0008).
pub proof fn lemma_dtd_read_b_budget(sa: bool, lim: (nat, nat, nat), lim2: (nat, nat, nat), x: Seq<u32>)
    requires
        dtd_read_b(sa, lim, x) is Ok,
        within(ok_measure(dtd_read_b(sa, lim, x))->0, lim2),
    ensures
        dtd_read_b(sa, lim2, x) == dtd_read_b(sa, lim, x),
{
    let e = Seq::<u32>::empty();
    let st = Seq::<Seq<u32>>::empty();
    let z = (0nat, 0nat, 0nat);
    let g = if lim.0 > lim2.0 { lim.0 + 1 } else { lim2.0 + 1 };
    lemma_mono_text_b(lim.0 + 1, g, sa, lim, e, e, false, st, z, x);
    lemma_budget_text(g, sa, lim, lim2, e, e, false, st, z, x);
    lemma_depth_text_b(lim2.0 + 1, sa, lim2, e, e, false, st, z, x);
    lemma_mono_text_b(lim2.0 + 1, g, sa, lim2, e, e, false, st, z, x);
}

/// A successful budgeted reading of the internal subset ends within its budget.
pub proof fn lemma_dtd_read_b_within(sa: bool, lim: (nat, nat, nat), x: Seq<u32>)
    ensures
        ends_within(dtd_read_b(sa, lim, x), lim),
{
    lemma_within_text(lim.0 + 1, sa, lim, Seq::empty(), Seq::empty(), false, Seq::empty(), (0nat, 0nat, 0nat), x);
}

/// A budgeted reading from within the budget ends within it.
proof fn lemma_within_item(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    it: Seq<u32>,
)
    requires
        within(u, lim),
    ensures
        ends_within(read_item_b(f, sa, lim, pre, own, cut, stack, u, it), lim),
    decreases f, it.len(), 0nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(entity_or_attlist_decl);
    hide(pe_binds);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if !(sa && stack.len() == 0 && !pe_binds(own, n, p_pe_def())) && exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if f > 0 && !stack.contains(n) && wfc_pes_in_internal_subset()(r) {
                let u1 = measure_inc(u, stack.len() + 1, r);
                if first_over(u1, lim) is None {
                    lemma_within_text((f - 1) as nat, sa, lim, pre + str(" "), own, cut, stack.push(n), u1, r);
                }
            }
        }
    }
}

/// A budgeted reading from within the budget ends within it.
proof fn lemma_within_text(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    t: Seq<u32>,
)
    requires
        within(u, lim),
    ensures
        ends_within(read_text_b(f, sa, lim, pre, own, cut, stack, u, t), lim),
    decreases f, t.len(), 1nat,
{
    hide(item);
    hide(wfc_pes_in_internal_subset);
    hide(p_pe_reference);
    hide(entity_or_attlist_decl);
    hide(pe_rt_of);
    hide(pe_binds);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        let i = first_item(t);
        if 1 <= i <= t.len() {
            let it = t.subrange(0, i);
            lemma_within_item(f, sa, lim, pre, own, cut, stack, u, it);
            match read_item_b(f, sa, lim, pre, own, cut, stack, u, it) {
                ReadB::Ok(o1, c1, u1) => {
                    let own2 = if stack.len() == 0 && !p_pe_reference()(it) {
                        own + it
                    } else {
                        own
                    };
                    lemma_within_text(f, sa, lim, pre + o1, own2, c1, stack, u1, t.subrange(i, t.len() as int));
                },
                _ => {},
            }
        }
    }
}

/// The rules a reading can fail with (decision 0007).
pub open spec fn read_rule(r: Rule) -> bool {
    r == Rule::WfcEntityDeclared || r == Rule::WfcNoRecursion || r == Rule::WfcPeBetweenDeclarations
}

/// A budgeted reading of an item fails only with the rules of the reading.
proof fn lemma_fail_item_b(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    it: Seq<u32>,
)
    ensures
        match read_item_b(f, sa, lim, pre, own, cut, stack, u, it) {
            ReadB::Fail(r) => read_rule(r),
            _ => true,
        },
    decreases f, it.len(), 0nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(entity_or_attlist_decl);
    hide(pe_binds);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if !(sa && stack.len() == 0 && !pe_binds(own, n, p_pe_def())) && exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if f > 0 && !stack.contains(n) && wfc_pes_in_internal_subset()(r) {
                let u1 = measure_inc(u, stack.len() + 1, r);
                if first_over(u1, lim) is None {
                    lemma_fail_text_b((f - 1) as nat, sa, lim, pre + str(" "), own, cut, stack.push(n), u1, r);
                }
            }
        }
    }
}

/// A budgeted reading of a text fails only with the rules of the reading.
proof fn lemma_fail_text_b(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    t: Seq<u32>,
)
    ensures
        match read_text_b(f, sa, lim, pre, own, cut, stack, u, t) {
            ReadB::Fail(r) => read_rule(r),
            _ => true,
        },
    decreases f, t.len(), 1nat,
{
    hide(item);
    hide(wfc_pes_in_internal_subset);
    hide(p_pe_reference);
    hide(entity_or_attlist_decl);
    hide(pe_rt_of);
    hide(pe_binds);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        let i = first_item(t);
        if 1 <= i <= t.len() {
            let it = t.subrange(0, i);
            lemma_fail_item_b(f, sa, lim, pre, own, cut, stack, u, it);
            match read_item_b(f, sa, lim, pre, own, cut, stack, u, it) {
                ReadB::Ok(o1, c1, u1) => {
                    let own2 = if stack.len() == 0 && !p_pe_reference()(it) {
                        own + it
                    } else {
                        own
                    };
                    lemma_fail_text_b(f, sa, lim, pre + o1, own2, c1, stack, u1, t.subrange(i, t.len() as int));
                },
                _ => {},
            }
        }
    }
}

/// The budgeted reading of the internal subset fails only with the rules of the reading, and
/// otherwise succeeds or stops at a limit.
pub proof fn lemma_dtd_read_b_cases(sa: bool, lim: (nat, nat, nat), x: Seq<u32>)
    ensures
        dtd_read_b(sa, lim, x) is Ok || dtd_read_b(sa, lim, x) is Limit || (dtd_read_b(sa, lim, x) is Fail && read_rule(
            dtd_read_b(sa, lim, x)->Fail_0,
        )),
{
    lemma_dtd_read_b(sa, lim, x);
    lemma_fail_text_b(lim.0 + 1, sa, lim, Seq::empty(), Seq::empty(), false, Seq::empty(), (0nat, 0nat, 0nat), x);
}

/// Two budgeted readings of the internal subset that succeed have the same outcome.
pub proof fn lemma_dtd_read_b_same(sa: bool, lim1: (nat, nat, nat), lim2: (nat, nat, nat), x: Seq<u32>)
    requires
        dtd_read_b(sa, lim1, x) is Ok,
        dtd_read_b(sa, lim2, x) is Ok,
    ensures
        dtd_read_b(sa, lim1, x) == dtd_read_b(sa, lim2, x),
{
    let lim3 = (
        if lim1.0 < lim2.0 { lim2.0 } else { lim1.0 },
        if lim1.1 < lim2.1 { lim2.1 } else { lim1.1 },
        if lim1.2 < lim2.2 { lim2.2 } else { lim1.2 },
    );
    lemma_dtd_read_b_within(sa, lim1, x);
    lemma_dtd_read_b_within(sa, lim2, x);
    lemma_dtd_read_b_budget(sa, lim1, lim3, x);
    lemma_dtd_read_b_budget(sa, lim2, lim3, x);
}

/// Executable: the internal subset `x` read with the budget `lim` (`dtd_read_b`).
pub fn dtd_read_bx(sa: bool, lim: (u64, u64, u64), x: &[u32]) -> (r: ReadBX)
    ensures
        rbx_view(r) == dtd_read_b(sa, mv(lim), x@),
        !(rbx_view(r) is Fuel),
{
    let mut stack: Vec<Vec<u32>> = Vec::new();
    proof {
        assert(sv(stack@) =~= Seq::<Seq<u32>>::empty());
    }
    let e: Vec<u32> = Vec::new();
    let ghost limn = mv(lim);
    let ghost z = (0nat, 0nat, 0nat);
    // Fuel one more than the depth limit never runs out; so does fuel `x.len()`, which bounds
    // the nesting of any reading (`interp::fuel`). The smaller of the two fits a `usize`.
    let f: usize = if (lim.0 as u128) < (x.len() as u128) {
        lim.0 as usize + 1
    } else {
        x.len()
    };
    let r = read_text_bx(f, sa, lim, e.as_slice(), e.as_slice(), false, &mut stack, (0, 0, 0), x);
    proof {
        assert(e@ =~= Seq::<u32>::empty());
        assert(mv((0u64, 0u64, 0u64)) == z);
        let es = Seq::<u32>::empty();
        let st = Seq::<Seq<u32>>::empty();
        if (lim.0 as u128) < (x.len() as u128) {
            assert(f as nat == limn.0 + 1);
        } else {
            // At fuel `x.len()` the reading does not run out, so neither does the budgeted one.
            crate::interp::fuel::lemma_dtd_read_fuel(sa, x@);
            lemma_agree_text(f as nat, sa, limn, es, es, false, st, z, x@);
            lemma_mono_text_b(f as nat, limn.0 + 1, sa, limn, es, es, false, st, z, x@);
        }
        lemma_depth_text_b(limn.0 + 1, sa, limn, es, es, false, st, z, x@);
    }
    r
}

// --- In DTD -------------------------------------------------------------------------------------

/// WFC In DTD, XML 1.0 (Fifth Edition) §4.1: "Parameter-entity references MUST NOT appear outside
/// the DTD." Outside the DTD the grammar recognizes only [67] `Reference`: in [43] `content`
/// and in [10] `AttValue`, a `%` is character data. No [67] `Reference` is a [69]
/// `PEReference` (one starts with `&`, the other with `%`), so every document the grammar
/// accepts satisfies In DTD, and no rule ID is needed (decision 0007).
pub proof fn lemma_in_dtd(t: Seq<u32>)
    ensures
        p_reference()(t) ==> !p_pe_reference()(t),
{
    reveal_strlit("&");
    reveal_strlit("&#");
    reveal_strlit("&#x");
    reveal_strlit("%");
    lemma_cat_lit_left(str("%"), cat(p_name_grammar(), lit(str(";"))), t);
    lemma_cat_lit_left(str("&"), cat(p_name_grammar(), lit(str(";"))), t);
    lemma_cat_lit_left(str("&#"), cat(plus(class(digit())), lit(str(";"))), t);
    lemma_cat_lit_left(str("&#x"), cat(plus(class(hex_digit())), lit(str(";"))), t);
    if p_pe_reference()(t) {
        assert(t[0] == 0x25) by {
            assert(t.subrange(0, 1)[0] == t[0]);
        }
        if p_entity_ref()(t) {
            assert(t.subrange(0, 1)[0] == t[0]);
        }
        if p_char_ref()(t) {
            if t.len() >= 3 && t.subrange(0, 3) == str("&#x") {
                assert(t.subrange(0, 3)[0] == t[0]);
            }
            if t.len() >= 2 && t.subrange(0, 2) == str("&#") {
                assert(t.subrange(0, 2)[0] == t[0]);
            }
        }
    }
}

} // verus!
