//! Proofs and checkers for the names of NS §7 in the DTD (`crate::nsnames`).
//!
//! The checkers run in one of two modes, `m`: with `m`, the element and attribute names are
//! `QName`s and the other names `Name`s (`NS-P-7-QNAME`); without it, the element and attribute
//! names are `Name`s and the other names `NCName`s (`NS-P-4-NCNAME`). `qm(m)` and `ncm(m)` are the
//! two name languages. Content particles nest, so their checker is a table, as in
//! `interp::element_decl` (decision 0004), now with the names `q`.

#[cfg(verus_only)]
use crate::attlist::{p_enumeration, p_string_type, p_tokenized_type};
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::space;
#[cfg(verus_only)]
use crate::common::{entity_value_char_dquote, entity_value_char_squote};
#[cfg(verus_only)]
use crate::common::{p_att_value, p_s};
#[cfg(verus_only)]
use crate::dtd::p_int_subset;
#[cfg(verus_only)]
use crate::dtd::{markupdecl_without_pe, wfc_pes_in_internal_subset};
#[cfg(verus_only)]
use crate::element_decl::*;
#[cfg(verus_only)]
use crate::entities::{att_value_in, doctypedecl_with, entity_ref_in, prolog_with, reference_in};
#[cfg(verus_only)]
use crate::entities::{element_in, empty_when_empty, subset_part};
#[cfg(verus_only)]
use crate::entity_decl::p_external_id;
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::attlist::{
    w_enumeration, w_lit_attlist, w_lit_fixed, w_lit_implied, w_lit_notation, w_lit_required,
    w_string_type, w_tokenized_type,
};
use crate::interp::comment::w_comment;
use crate::interp::common::is_space;
use crate::interp::common::{w_opt_s, w_s};
use crate::interp::doctree::doc_tree_parts;
#[cfg(verus_only)]
use crate::interp::doctree::split_at_element;
use crate::interp::dtd::is_int_subset;
use crate::interp::dtd::{is_ev_char_dquote, is_ev_char_squote, w_lit_x22, w_lit_x27};
use crate::interp::element_decl::*;
#[cfg(verus_only)]
use crate::interp::ends::{is_ends, lemma_starts_with_lit};
use crate::interp::ends::{next_sep, no_ends};
use crate::interp::entities::{dtd_text_of, is_doc_standalone};
use crate::interp::entities::{
    element_in_table, w_att_value_in, w_empty_when_empty, w_gt, w_kw_doctype, w_opt_xml_decl,
    w_reference_in, w_s_external_id, w_semi, w_star_misc, w_subset_part,
};
use crate::interp::entity_decl::{w_external_id, w_kw_entity, w_kw_ndata, w_kw_percent};
#[cfg(verus_only)]
use crate::interp::grammar::lemma_delimited;
#[cfg(verus_only)]
use crate::interp::grammar::{
    avoids, free_of, lemma_avoids_alt, lemma_avoids_cat, lemma_avoids_lit,
};
use crate::interp::grammar::{has_prefix, has_suffix};
use crate::interp::names::is_name_grammar;
#[cfg(verus_only)]
use crate::interp::names::lemma_name_grammar;
use crate::interp::names::w_name;
use crate::interp::namespaces::{is_nc_name, w_nc_name, w_qname};
use crate::interp::notation::{w_kw_notation, w_public_id};
use crate::interp::pi::is_pi_content;
#[cfg(verus_only)]
use crate::interp::pi::{lemma_name_has_no_space, lemma_s_then_content, lemma_xml_any_case};
#[cfg(verus_only)]
use crate::interp::wends::wends_fn_at;
use crate::interp::wends::{
    Ends, embed_w, w_alt, w_cat, w_cat3, w_cat4, w_cat5, w_cat6, w_cat7, w_cat8, w_cat9, w_class,
    w_opt, w_star, w_whole_from,
};
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::namespaces::{ns_p_nc_name, ns_p_qname};
#[cfg(verus_only)]
use crate::notation::p_public_id;
#[cfg(verus_only)]
use crate::nsnames::*;
#[cfg(verus_only)]
use crate::params::dtd_text;
#[cfg(verus_only)]
use crate::pi::{pi_content, xml_any_case};
#[cfg(verus_only)]
use crate::prolog::{p_misc, p_xml_decl};
#[cfg(verus_only)]
use crate::references::{p_entity_ref, p_reference};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- With `Name` for every name, the productions are XML 1.0's ------------------------------------

/// With `Name` for the names, an entity reference is [67] `Reference`.
pub proof fn lemma_reference_name()
    ensures
        reference_in(names_of(p_name_grammar())) == p_reference(),
        att_value_in(names_of(p_name_grammar())) == p_att_value(),
{
    let n = p_name_grammar();
    let both = |m: Seq<u32>| p_name_grammar()(m) && names_of(n)(m);
    assert(both =~= n);
    assert(entity_ref_in(names_of(n)) == p_entity_ref());
}

/// With `Name` for the names, the content particles nested at most `d` deep are XML 1.0's.
proof fn lemma_cp_at_name(d: nat)
    ensures
        cp_at_n(p_name_grammar(), d) == cp_at(d),
    decreases d,
{
    if d > 0 {
        lemma_cp_at_name((d - 1) as nat);
    }
}

/// With `Name` for the names, [48] `cp` is XML 1.0's.
pub proof fn lemma_cp_name()
    ensures
        cp_n(p_name_grammar()) == p_cp(),
{
    assert forall|s: Seq<u32>| #[trigger] cp_n(p_name_grammar())(s) == p_cp()(s) by {
        if cp_n(p_name_grammar())(s) {
            let d = choose|d: nat| #[trigger] cp_at_n(p_name_grammar(), d)(s);
            lemma_cp_at_name(d);
            assert(cp_at(d)(s));
        }
        if p_cp()(s) {
            let d = choose|d: nat| #[trigger] cp_at(d)(s);
            lemma_cp_at_name(d);
            assert(cp_at_n(p_name_grammar(), d)(s));
        }
    }
    assert(cp_n(p_name_grammar()) =~= p_cp());
}

/// With `Name` for every name, the markup declarations and the runs of declarations are those of
/// the internal subset (`dtd::markupdecl_without_pe`, `dtd::wfc_pes_in_internal_subset`).
pub proof fn lemma_decls_name()
    ensures
        markupdecl_n(p_name_grammar(), p_name_grammar()) == markupdecl_without_pe(),
        decls_n(p_name_grammar(), p_name_grammar()) == wfc_pes_in_internal_subset(),
{
    lemma_reference_name();
    lemma_cp_name();
}

/// With `Name` for the `doctypedecl` name, the prolog is `entities::prolog_with`.
pub proof fn lemma_prolog_name(x: Seq<u32>)
    ensures
        doctypedecl_with_n(p_name_grammar(), x) == doctypedecl_with(x),
        prolog_with_n(p_name_grammar(), x) == prolog_with(x),
{
}

// --- The two modes ----------------------------------------------------------------------------------

/// The element and attribute names in mode `m`: `QName` with `m`, `Name` without.
pub open spec fn qm(m: bool) -> Lang {
    if m {
        ns_p_qname()
    } else {
        p_name_grammar()
    }
}

/// The other names in mode `m`: `Name` with `m`, `NCName` without.
pub open spec fn ncm(m: bool) -> Lang {
    if m {
        p_name_grammar()
    } else {
        ns_p_nc_name()
    }
}

/// Windowed ends of `ncm(m)`.
fn w_ncm(s: &[u32], k: usize, m: bool) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, ncm(m), r@),
{
    if m {
        w_name(s, k)
    } else {
        w_nc_name(s, k)
    }
}

/// Executable check of `names_of(ncm(m))`.
pub fn is_ncm(n: &[u32], m: bool) -> (r: bool)
    ensures
        r == names_of(ncm(m))(n@),
{
    if m {
        is_name_grammar(n)
    } else {
        is_nc_name(n)
    }
}

// --- Content particles with the names `q` (decision 0004) ------------------------------------------

/// Replacing the inner `cp` on strings with at most `n` `(` changes `cp_with_n` only on strings
/// with more than `n + 1` (as `interp::element_decl::lemma_sub_cp_with`).
pub proof fn lemma_sub_cp_with_n(q: Lang, a: Lang, b: Lang, n: int)
    requires
        sub_upto(a, b, n),
    ensures
        sub_upto(cp_with_n(q, a), cp_with_n(q, b), n + 1),
{
    lemma_sub_cp_with(a, b, n);
    lemma_sub_refl(q, n + 1);
    lemma_sub_refl(opt(quantifier()), n + 1);
    lemma_sub_alt(choice_with(a), seq_with(a), choice_with(b), seq_with(b), n + 1);
    lemma_sub_alt(q, alt(choice_with(a), seq_with(a)), q, alt(choice_with(b), seq_with(b)), n + 1);
    lemma_sub_cat(
        alt(q, alt(choice_with(a), seq_with(a))),
        opt(quantifier()),
        alt(q, alt(choice_with(b), seq_with(b))),
        opt(quantifier()),
        n + 1,
    );
}

/// Deeper is more: `cp_at_n(q, d)` is contained in `cp_at_n(q, d + 1)`.
pub proof fn lemma_cp_at_n_mono(q: Lang, d: nat)
    ensures
        forall|t: Seq<u32>| #[trigger] cp_at_n(q, d)(t) ==> cp_at_n(q, d + 1)(t),
    decreases d,
{
    if d > 0 {
        let dm = (d - 1) as nat;
        lemma_cp_at_n_mono(q, dm);
        assert(cp_at_n(q, d) == cp_with_n(q, cp_at_n(q, dm)));
        assert(cp_at_n(q, d + 1) == cp_with_n(q, cp_at_n(q, d)));
        assert forall|t: Seq<u32>| #[trigger] cp_at_n(q, d)(t) implies cp_at_n(q, d + 1)(t) by {
            let n = lparens(t) as int;
            assert(sub_upto(cp_at_n(q, dm), cp_at_n(q, d), n));
            lemma_sub_cp_with_n(q, cp_at_n(q, dm), cp_at_n(q, d), n);
        }
    }
}

pub proof fn lemma_cp_at_n_mono_le(q: Lang, d1: nat, d2: nat)
    requires
        d1 <= d2,
    ensures
        forall|t: Seq<u32>| #[trigger] cp_at_n(q, d1)(t) ==> cp_at_n(q, d2)(t),
    decreases d2 - d1,
{
    if d1 < d2 {
        lemma_cp_at_n_mono(q, d1);
        lemma_cp_at_n_mono_le(q, d1 + 1, d2);
    }
}

/// A content particle with `p` `(` is nested at most `p + 1` deep.
pub proof fn lemma_cp_at_n_bound(q: Lang, d: nat)
    ensures
        forall|t: Seq<u32>| #[trigger] cp_at_n(q, d)(t) ==> cp_at_n(q, lparens(t) + 1)(t),
    decreases d,
{
    if d > 0 {
        let dm = (d - 1) as nat;
        lemma_cp_at_n_bound(q, dm);
        assert(cp_at_n(q, d) == cp_with_n(q, cp_at_n(q, dm)));
        assert forall|t: Seq<u32>| #[trigger] cp_at_n(q, d)(t) implies cp_at_n(q, lparens(t) + 1)(t) by {
            let p = lparens(t);
            assert forall|u: Seq<u32>| lparens(u) <= p - 1 && #[trigger] cp_at_n(q, dm)(u) implies cp_at_n(q, p)(u) by {
                assert(cp_at_n(q, lparens(u) + 1)(u));
                lemma_cp_at_n_mono_le(q, lparens(u) + 1, p);
            }
            lemma_sub_cp_with_n(q, cp_at_n(q, dm), cp_at_n(q, p), p - 1);
            assert(cp_at_n(q, p + 1) == cp_with_n(q, cp_at_n(q, p)));
        }
    }
}

/// Within an input `s`, every part's `cp_n(q)` status is decided at depth `d` once
/// `d > lparens(s)`.
pub proof fn lemma_cp_n_in_input(q: Lang, s: Seq<u32>, d: nat)
    requires
        d >= lparens(s) + 1,
    ensures
        forall|i: int, j: int|
            0 <= i <= j <= s.len() ==> cp_n(q)(#[trigger] s.subrange(i, j)) == cp_at_n(q, d)(s.subrange(i, j)),
{
    assert forall|i: int, j: int| 0 <= i <= j <= s.len() implies cp_n(q)(#[trigger] s.subrange(i, j)) == cp_at_n(q, d)(
        s.subrange(i, j),
    ) by {
        let t = s.subrange(i, j);
        lemma_lparens_sub(s, i, j);
        if cp_n(q)(t) {
            let d0 = choose|d0: nat| #[trigger] cp_at_n(q, d0)(t);
            lemma_cp_at_n_bound(q, d0);
            lemma_cp_at_n_mono_le(q, lparens(t) + 1, d);
        }
        if cp_at_n(q, d)(t) {
            assert(cp_n(q)(t));
        }
    }
}

/// A string is in `cp_n(q)` exactly when it is in `cp_at_n(q, lparens + 1)`.
pub proof fn lemma_cp_n_iff(q: Lang, t: Seq<u32>)
    ensures
        cp_n(q)(t) == cp_at_n(q, lparens(t) + 1)(t),
{
    if cp_n(q)(t) {
        let d = choose|d: nat| #[trigger] cp_at_n(q, d)(t);
        lemma_cp_at_n_bound(q, d);
    }
}

/// **[48] with the names `q` holds as written** (decision 0004): the content particles of any
/// depth are exactly the strings of `cp_with_n(q, cp_n(q))`.
pub proof fn lemma_cp_n_fixpoint(q: Lang, t: Seq<u32>)
    ensures
        cp_n(q)(t) == cp_with_n(q, cp_n(q))(t),
{
    if cp_n(q)(t) {
        let d = choose|d: nat| #[trigger] cp_at_n(q, d)(t);
        assert(d > 0);
        let dm = (d - 1) as nat;
        assert(cp_at_n(q, d) == cp_with_n(q, cp_at_n(q, dm)));
        assert forall|u: Seq<u32>| lparens(u) <= lparens(t) && #[trigger] cp_at_n(q, dm)(u) implies cp_n(q)(u) by {}
        lemma_sub_cp_with_n(q, cp_at_n(q, dm), cp_n(q), lparens(t) as int);
    }
    if cp_with_n(q, cp_n(q))(t) {
        let p = lparens(t);
        assert forall|u: Seq<u32>| lparens(u) <= p - 1 && #[trigger] cp_n(q)(u) implies cp_at_n(q, p)(u) by {
            lemma_cp_n_iff(q, u);
            lemma_cp_at_n_mono_le(q, lparens(u) + 1, p);
        }
        lemma_sub_cp_with_n(q, cp_n(q), cp_at_n(q, p), p - 1);
        assert(cp_at_n(q, p + 1) == cp_with_n(q, cp_at_n(q, p)));
        assert(cp_at_n(q, p + 1)(t));
    }
}

/// Windowed ends of `qm(m)`.
fn w_qm(s: &[u32], k: usize, m: bool) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, qm(m), r@),
{
    if m {
        w_qname(s, k)
    } else {
        w_name(s, k)
    }
}

/// Windowed ends of `cp_with_n(qm(m), a)` with the inner `cp` decided by `f`: the shape of
/// [48] (`w_cp_shape`) with the names `qm(m)`.
fn w_cp_with_n<F: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, m: bool, f: &F, Ghost(a): Ghost<Lang>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(f, s, a),
    ensures
        r.wf(),
        is_ends(s@, k as int, cp_with_n(qm(m), a), r@),
{
    let q = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, qm(m), r@),
        { w_qm(s, k, m) };
    w_cp_shape(s, k, &q, Ghost(qm(m)), f, Ghost(a))
}

/// For every start position in `s`, the windowed ends of `cp_at_n(qm(m), d + 1)`, from the
/// table for depth `d`.
fn cp_table_step_n(s: &[u32], m: bool, prev: &[Ends], Ghost(d): Ghost<nat>) -> (t: Vec<Ends>)
    requires
        s@.len() < usize::MAX,
        prev@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] prev@[k]).wf() && is_ends(s@, k, cp_at_n(qm(m), d), prev@[k]@),
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] t@[k]).wf() && is_ends(s@, k, cp_at_n(qm(m), d + 1), t@[k]@),
{
    let _gd: Ghost<nat> = Ghost(d);
    let look = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            prev@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] prev@[k]).wf() && is_ends(s@, k, cp_at_n(qm(m), _gd@), prev@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, cp_at_n(qm(m), _gd@), r@),
        { prev[k2].copy() };
    assert(cp_at_n(qm(m), d + 1) == cp_with_n(qm(m), cp_at_n(qm(m), d)));
    assert forall|k2: usize| k2 <= s@.len() implies #[trigger] look.requires((s, k2)) by {}
    assert forall|k2: usize, r: Ends|
        k2 <= s@.len() && #[trigger] look.ensures((s, k2), r) implies r.wf() && is_ends(s@, k2 as int, cp_at_n(qm(m), _gd@), r@) by {}
    let mut t: Vec<Ends> = Vec::new();
    let mut k: usize = 0;
    while k < prev.len()
        invariant
            s@.len() < usize::MAX,
            wends_fn_at(&look, s, cp_at_n(qm(m), _gd@)),
            k <= prev@.len(),
            t@.len() == k,
            _gd@ == d,
            cp_at_n(qm(m), d + 1) == cp_with_n(qm(m), cp_at_n(qm(m), _gd@)),
            prev@.len() == s@.len() + 1,
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] t@[k2]).wf() && is_ends(s@, k2, cp_at_n(qm(m), d + 1), t@[k2]@),
        decreases prev@.len() - k,
    {
        let e = w_cp_with_n(s, k, m, &look, Ghost(cp_at_n(qm(m), _gd@)));
        t.push(e);
        k += 1;
    }
    t
}

/// For every start position in `s`, the windowed ends of `cp_n(qm(m))`: the table at depth
/// `lparens(s) + 1`, built one depth at a time. `cp_wtable_n` uses it on each window
/// between `>`s.
fn cp_table_whole_n(s: &[u32], m: bool) -> (t: Vec<Ends>)
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] t@[k]).wf() && is_ends(s@, k, cp_n(qm(m)), t@[k]@),
{
    let c = count_lparens(s);
    proof {
        lemma_lparens_len(s@);
    }
    let e = no_ends(s);
    let _el = e.len();
    let c1 = c + 1;
    let mut t: Vec<Ends> = Vec::new();
    let mut k: usize = 0;
    while k < e.len()
        invariant
            e@.len() == s@.len() + 1,
            s@.len() < usize::MAX,
            k <= e@.len(),
            t@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] t@[k2]).wf() && is_ends(s@, k2, cp_at_n(qm(m), 0), t@[k2]@),
        decreases e@.len() - k,
    {
        let r = Ends::empty(s.len());
        assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (k <= j && cp_at_n(qm(m), 0)(s@.subrange(k as int, j)))) by {}
        t.push(r);
        k += 1;
    }
    let mut i: usize = 0;
    while i < c1
        invariant
            c1 == c + 1,
            i <= c1,
            s@.len() < usize::MAX,
            t@.len() == s@.len() + 1,
            forall|k2: int| 0 <= k2 <= s@.len() ==> (#[trigger] t@[k2]).wf() && is_ends(s@, k2, cp_at_n(qm(m), i as nat), t@[k2]@),
        decreases c1 - i,
    {
        t = cp_table_step_n(s, m, &t, Ghost(i as nat));
        i += 1;
    }
    proof {
        let q = qm(m);
        lemma_cp_n_in_input(q, s@, (c + 1) as nat);
        assert forall|k: int| 0 <= k <= s@.len() implies (#[trigger] t@[k]).wf() && is_ends(s@, k, cp_n(q), t@[k]@) by {
            assert(is_ends(s@, k, cp_at_n(q, (c + 1) as nat), t@[k]@));
            assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] t@[k]@[j] <==> (k <= j && cp_n(q)(
                s@.subrange(k, j),
            ))) by {
                if k <= j {
                    assert(cp_n(q)(s@.subrange(k, j)) == cp_at_n(q, (c + 1) as nat)(s@.subrange(k, j)));
                }
            }
        }
    }
    t
}

/// `QName` and `Name`, the names `qm(m)`, avoid `>`.
proof fn lemma_qm_avoids_gt(m: bool)
    ensures
        avoids(qm(m), 0x3E),
{
    lemma_name_avoids_gt();
    if m {
        reveal_strlit(":");
        lemma_avoids_lit(str(":"), 0x3E);
        let nc = ns_p_nc_name();
        lemma_avoids_cat(lit(str(":")), nc, 0x3E);
        lemma_avoids_cat(nc, cat(lit(str(":")), nc), 0x3E);
        lemma_avoids_alt(cat(nc, cat(lit(str(":")), nc)), nc, 0x3E);
    }
}

/// No content particle of depth `d` with the names `q` contains `>`, when no name does.
proof fn lemma_cp_at_n_avoids_gt(q: Lang, d: nat)
    requires
        avoids(q, 0x3E),
    ensures
        avoids(cp_at_n(q, d), 0x3E),
    decreases d,
{
    if d > 0 {
        let a = cp_at_n(q, (d - 1) as nat);
        lemma_cp_at_n_avoids_gt(q, (d - 1) as nat);
        lemma_cp_shape_avoids_gt(q, a);
        assert(cp_at_n(q, d) == cp_with_n(q, a));
    }
}

/// No content particle with the names `qm(m)` contains `>`.
proof fn lemma_cp_n_avoids_gt(m: bool)
    ensures
        avoids(cp_n(qm(m)), 0x3E),
{
    lemma_qm_avoids_gt(m);
    assert forall|x: Seq<u32>| #[trigger] cp_n(qm(m))(x) implies free_of(x, 0x3E) by {
        let d = choose|d: nat| #[trigger] cp_at_n(qm(m), d)(x);
        lemma_cp_at_n_avoids_gt(qm(m), d);
    }
}

/// For every start position in `s`, the windowed ends of `cp_n(qm(m))`. As `cp_wtable`, window
/// by window between `>`s, since no content particle contains one (`lemma_cp_n_avoids_gt`); each
/// row is moved into place over `s` (`embed_w`), keeping its window.
pub fn cp_wtable_n(s: &[u32], m: bool) -> (t: Vec<Ends>)
    ensures
        s@.len() < usize::MAX,
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] t@[k]).wf() && is_ends(s@, k, cp_n(qm(m)), t@[k]@),
{
    proof {
        lemma_cp_n_avoids_gt(m);
    }
    let z = no_ends(s);
    let _zl = z.len();
    let mut t: Vec<Ends> = Vec::new();
    let mut a: usize = 0;
    let mut done = false;
    while !done
        invariant
            avoids(cp_n(qm(m)), 0x3E),
            s@.len() < usize::MAX,
            a <= s@.len(),
            done ==> t@.len() == s@.len() + 1,
            !done ==> t@.len() == a,
            forall|k: int| 0 <= k < t@.len() ==> (#[trigger] t@[k]).wf() && is_ends(s@, k, cp_n(qm(m)), t@[k]@),
        decreases s@.len() + 1 - t@.len(),
    {
        let b = next_sep(s, a, 0x3E);
        let w = vstd::slice::slice_subrange(s, a, b);
        let tw = cp_table_whole_n(w, m);
        let mut i: usize = 0;
        while i < tw.len()
            invariant
                avoids(cp_n(qm(m)), 0x3E),
                s@.len() < usize::MAX,
                a <= b <= s@.len(),
                b == s@.len() || s@[b as int] == 0x3E,
                w@ == s@.subrange(a as int, b as int),
                tw@.len() == w@.len() + 1,
                i <= tw@.len(),
                forall|k2: int| 0 <= k2 <= w@.len() ==> (#[trigger] tw@[k2]).wf() && is_ends(w@, k2, cp_n(qm(m)), tw@[k2]@),
                t@.len() == a + i,
                forall|k2: int| 0 <= k2 < t@.len() ==> (#[trigger] t@[k2]).wf() && is_ends(s@, k2, cp_n(qm(m)), t@[k2]@),
            decreases tw@.len() - i,
        {
            let row = embed_w(s, a, &tw[i], Ghost(b), Ghost((a + i) as usize), Ghost(cp_n(qm(m))), Ghost(0x3E));
            t.push(row);
            i += 1;
        }
        if b == s.len() {
            done = true;
        } else {
            a = b + 1;
        }
    }
    t
}

// --- Element type declarations -----------------------------------------------------------------------

/// Ends of `mixed_more_n(qm(m))`.
fn w_mixed_more_n(s: &[u32], k: usize, m: bool) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, mixed_more_n(qm(m)), r@),
{
    let q = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, qm(m), r@),
        { w_qm(s, k, m) };
    w_cat4(s, k, &w_opt_s, &w_lit_x7c, &w_opt_s, &q, Ghost(opt(p_s())), Ghost(lit(str("|"))), Ghost(opt(p_s())), Ghost(qm(m)))
}

/// Ends of `mixed_n(qm(m))`.
fn w_mixed_n(s: &[u32], k: usize, m: bool) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, mixed_n(qm(m)), r@),
{
    let more = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, star(mixed_more_n(qm(m))), r@),
        {
            let mm = |s: &[u32], k: usize| -> (r: Ends)
                requires
                    k <= s@.len() < usize::MAX,
                ensures
                    r.wf(),
                    is_ends(s@, k as int, mixed_more_n(qm(m)), r@),
                { w_mixed_more_n(s, k, m) };
            w_star(s, k, &mm, Ghost(mixed_more_n(qm(m))))
        };
    let first = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(
                s@,
                k as int,
                cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(star(mixed_more_n(qm(m))), cat(opt(p_s()), lit(str(")*"))))))),
                r@,
            ),
        {
            w_cat6(
                s,
                k,
                &w_lit_x28,
                &w_opt_s,
                &w_lit_pcdata,
                &more,
                &w_opt_s,
                &w_lit_x29_x2a,
                Ghost(lit(str("("))),
                Ghost(opt(p_s())),
                Ghost(lit(str("#PCDATA"))),
                Ghost(star(mixed_more_n(qm(m)))),
                Ghost(opt(p_s())),
                Ghost(lit(str(")*"))),
            )
        };
    let second = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")")))))), r@),
        {
            w_cat5(
                s,
                k,
                &w_lit_x28,
                &w_opt_s,
                &w_lit_pcdata,
                &w_opt_s,
                &w_lit_x29,
                Ghost(lit(str("("))),
                Ghost(opt(p_s())),
                Ghost(lit(str("#PCDATA"))),
                Ghost(opt(p_s())),
                Ghost(lit(str(")"))),
            )
        };
    w_alt(
        s,
        k,
        &first,
        &second,
        Ghost(cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(star(mixed_more_n(qm(m))), cat(opt(p_s()), lit(str(")*")))))))),
        Ghost(cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")"))))))),
    )
}

/// Ends of `content_spec_n(qm(m))`, with `cp_n(qm(m))` decided by `f`.
fn w_content_spec_n<F: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, m: bool, f: &F) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(f, s, cp_n(qm(m))),
    ensures
        r.wf(),
        is_ends(s@, k as int, content_spec_n(qm(m)), r@),
{
    let children = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f, s, cp_n(qm(m))),
        ensures
            r.wf(),
            is_ends(s@, k as int, children_n(qm(m)), r@),
        { w_children_with(s, k, f, Ghost(cp_n(qm(m)))) };
    let mixed = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, mixed_n(qm(m)), r@),
        { w_mixed_n(s, k, m) };
    let mc = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f, s, cp_n(qm(m))),
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(mixed_n(qm(m)), children_n(qm(m))), r@),
        { w_alt(s, k, &mixed, &children, Ghost(mixed_n(qm(m))), Ghost(children_n(qm(m)))) };
    let amc = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f, s, cp_n(qm(m))),
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(lit(str("ANY")), alt(mixed_n(qm(m)), children_n(qm(m)))), r@),
        { w_alt(s, k, &w_lit_any, &mc, Ghost(lit(str("ANY"))), Ghost(alt(mixed_n(qm(m)), children_n(qm(m))))) };
    w_alt(
        s,
        k,
        &w_lit_empty,
        &amc,
        Ghost(lit(str("EMPTY"))),
        Ghost(alt(lit(str("ANY")), alt(mixed_n(qm(m)), children_n(qm(m))))),
    )
}

/// Ends of `element_decl_n(qm(m))`, with `cp_n(qm(m))` decided by `f`.
fn w_element_decl_n<F: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, m: bool, f: &F) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(f, s, cp_n(qm(m))),
    ensures
        r.wf(),
        is_ends(s@, k as int, element_decl_n(qm(m)), r@),
{
    let q = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, qm(m), r@),
        { w_qm(s, k, m) };
    let cs = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f, s, cp_n(qm(m))),
        ensures
            r.wf(),
            is_ends(s@, k as int, content_spec_n(qm(m)), r@),
        { w_content_spec_n(s, k, m, f) };
    w_cat7(
        s,
        k,
        &w_lit_element,
        &w_s,
        &q,
        &w_s,
        &cs,
        &w_opt_s,
        &w_lit_x3e,
        Ghost(lit(str("<!ELEMENT"))),
        Ghost(p_s()),
        Ghost(qm(m)),
        Ghost(p_s()),
        Ghost(content_spec_n(qm(m))),
        Ghost(opt(p_s())),
        Ghost(lit(str(">"))),
    )
}

// --- Attribute-list declarations ---------------------------------------------------------------------

/// Ends of `notation_type_n(ncm(m))`.
fn w_notation_type_n(s: &[u32], k: usize, m: bool) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, notation_type_n(ncm(m)), r@),
{
    let nc = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, ncm(m), r@),
        { w_ncm(s, k, m) };
    let more = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, star(notation_type_more_n(ncm(m))), r@),
        {
            let one = |s: &[u32], k: usize| -> (r: Ends)
                requires
                    k <= s@.len() < usize::MAX,
                ensures
                    r.wf(),
                    is_ends(s@, k as int, notation_type_more_n(ncm(m)), r@),
                {
                    let nc = |s: &[u32], k: usize| -> (r: Ends)
                        requires
                            k <= s@.len() < usize::MAX,
                        ensures
                            r.wf(),
                            is_ends(s@, k as int, ncm(m), r@),
                        { w_ncm(s, k, m) };
                    w_cat4(s, k, &w_opt_s, &w_lit_x7c, &w_opt_s, &nc, Ghost(opt(p_s())), Ghost(lit(str("|"))), Ghost(opt(p_s())), Ghost(ncm(m)))
                };
            w_star(s, k, &one, Ghost(notation_type_more_n(ncm(m))))
        };
    w_cat8(
        s,
        k,
        &w_lit_notation,
        &w_s,
        &w_lit_x28,
        &w_opt_s,
        &nc,
        &more,
        &w_opt_s,
        &w_lit_x29,
        Ghost(lit(str("NOTATION"))),
        Ghost(p_s()),
        Ghost(lit(str("("))),
        Ghost(opt(p_s())),
        Ghost(ncm(m)),
        Ghost(star(notation_type_more_n(ncm(m)))),
        Ghost(opt(p_s())),
        Ghost(lit(str(")"))),
    )
}

/// Ends of `att_type_n(ncm(m))`.
fn w_att_type_n(s: &[u32], k: usize, m: bool) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, att_type_n(ncm(m)), r@),
{
    let nt = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, notation_type_n(ncm(m)), r@),
        { w_notation_type_n(s, k, m) };
    let ne = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(notation_type_n(ncm(m)), p_enumeration()), r@),
        { w_alt(s, k, &nt, &w_enumeration, Ghost(notation_type_n(ncm(m))), Ghost(p_enumeration())) };
    let tne = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(p_tokenized_type(), alt(notation_type_n(ncm(m)), p_enumeration())), r@),
        { w_alt(s, k, &w_tokenized_type, &ne, Ghost(p_tokenized_type()), Ghost(alt(notation_type_n(ncm(m)), p_enumeration()))) };
    w_alt(
        s,
        k,
        &w_string_type,
        &tne,
        Ghost(p_string_type()),
        Ghost(alt(p_tokenized_type(), alt(notation_type_n(ncm(m)), p_enumeration()))),
    )
}

/// Ends of `default_decl_n(ncm(m))`.
fn w_default_decl_n(s: &[u32], k: usize, m: bool) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, default_decl_n(ncm(m)), r@),
{
    let ok = |n: &[u32]| -> (r: bool)
        ensures
            r == names_of(ncm(m))(n@),
        { is_ncm(n, m) };
    let av = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, att_value_in(names_of(ncm(m))), r@),
        {
            w_att_value_in(s, k, &ok, Ghost(names_of(ncm(m))))
        };
    let fixed = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, opt(cat(lit(str("#FIXED")), p_s())), r@),
        {
            let fs = |s: &[u32], k: usize| -> (r: Ends)
                requires
                    k <= s@.len() < usize::MAX,
                ensures
                    r.wf(),
                    is_ends(s@, k as int, cat(lit(str("#FIXED")), p_s()), r@),
                { w_cat(s, k, &w_lit_fixed, &w_s, Ghost(lit(str("#FIXED"))), Ghost(p_s())) };
            w_opt(s, k, &fs, Ghost(cat(lit(str("#FIXED")), p_s())))
        };
    let value = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(opt(cat(lit(str("#FIXED")), p_s())), att_value_in(names_of(ncm(m)))), r@),
        { w_cat(s, k, &fixed, &av, Ghost(opt(cat(lit(str("#FIXED")), p_s()))), Ghost(att_value_in(names_of(ncm(m))))) };
    let iv = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(lit(str("#IMPLIED")), cat(opt(cat(lit(str("#FIXED")), p_s())), att_value_in(names_of(ncm(m))))), r@),
        {
            w_alt(
                s,
                k,
                &w_lit_implied,
                &value,
                Ghost(lit(str("#IMPLIED"))),
                Ghost(cat(opt(cat(lit(str("#FIXED")), p_s())), att_value_in(names_of(ncm(m))))),
            )
        };
    w_alt(
        s,
        k,
        &w_lit_required,
        &iv,
        Ghost(lit(str("#REQUIRED"))),
        Ghost(alt(lit(str("#IMPLIED")), cat(opt(cat(lit(str("#FIXED")), p_s())), att_value_in(names_of(ncm(m)))))),
    )
}

/// Ends of `att_def_n(qm(m), ncm(m))`.
fn w_att_def_n(s: &[u32], k: usize, m: bool) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, att_def_n(qm(m), ncm(m)), r@),
{
    let q = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, qm(m), r@),
        { w_qm(s, k, m) };
    let at = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, att_type_n(ncm(m)), r@),
        { w_att_type_n(s, k, m) };
    let dd = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, default_decl_n(ncm(m)), r@),
        { w_default_decl_n(s, k, m) };
    w_cat6(
        s,
        k,
        &w_s,
        &q,
        &w_s,
        &at,
        &w_s,
        &dd,
        Ghost(p_s()),
        Ghost(qm(m)),
        Ghost(p_s()),
        Ghost(att_type_n(ncm(m))),
        Ghost(p_s()),
        Ghost(default_decl_n(ncm(m))),
    )
}

/// Ends of `attlist_decl_n(qm(m), ncm(m))`.
fn w_attlist_decl_n(s: &[u32], k: usize, m: bool) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, attlist_decl_n(qm(m), ncm(m)), r@),
{
    let q = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, qm(m), r@),
        { w_qm(s, k, m) };
    let defs = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, star(att_def_n(qm(m), ncm(m))), r@),
        {
            let one = |s: &[u32], k: usize| -> (r: Ends)
                requires
                    k <= s@.len() < usize::MAX,
                ensures
                    r.wf(),
                    is_ends(s@, k as int, att_def_n(qm(m), ncm(m)), r@),
                { w_att_def_n(s, k, m) };
            w_star(s, k, &one, Ghost(att_def_n(qm(m), ncm(m))))
        };
    w_cat6(
        s,
        k,
        &w_lit_attlist,
        &w_s,
        &q,
        &defs,
        &w_opt_s,
        &w_lit_x3e,
        Ghost(lit(str("<!ATTLIST"))),
        Ghost(p_s()),
        Ghost(qm(m)),
        Ghost(star(att_def_n(qm(m), ncm(m)))),
        Ghost(opt(p_s())),
        Ghost(lit(str(">"))),
    )
}

// --- Entity and notation declarations ----------------------------------------------------------------

/// Ends of `entity_value_n(ncm(m))`.
fn w_entity_value_n(s: &[u32], k: usize, m: bool) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, entity_value_n(ncm(m)), r@),
{
    let _gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(names_of(ncm(m)));
    let rf = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, reference_in(names_of(ncm(m))), r@),
        {
            let ok = |n: &[u32]| -> (r: bool)
                ensures
                    r == names_of(ncm(m))(n@),
                { is_ncm(n, m) };
            w_reference_in(s, k, &ok, Ghost(names_of(ncm(m))))
        };
    let dq = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, star(alt(class(entity_value_char_dquote()), reference_in(_gok@))), r@),
        {
            let c = |s: &[u32], k: usize| -> (r: Ends)
                requires
                    k <= s@.len() < usize::MAX,
                ensures
                    r.wf(),
                    is_ends(s@, k as int, class(entity_value_char_dquote()), r@),
                { w_class(s, k, &is_ev_char_dquote, Ghost(entity_value_char_dquote())) };
            let one = |s: &[u32], k: usize| -> (r: Ends)
                requires
                    k <= s@.len() < usize::MAX,
                ensures
                    r.wf(),
                    is_ends(s@, k as int, alt(class(entity_value_char_dquote()), reference_in(_gok@)), r@),
                { w_alt(s, k, &c, &rf, Ghost(class(entity_value_char_dquote())), Ghost(reference_in(_gok@))) };
            w_star(s, k, &one, Ghost(alt(class(entity_value_char_dquote()), reference_in(_gok@))))
        };
    let sq = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, star(alt(class(entity_value_char_squote()), reference_in(_gok@))), r@),
        {
            let c = |s: &[u32], k: usize| -> (r: Ends)
                requires
                    k <= s@.len() < usize::MAX,
                ensures
                    r.wf(),
                    is_ends(s@, k as int, class(entity_value_char_squote()), r@),
                { w_class(s, k, &is_ev_char_squote, Ghost(entity_value_char_squote())) };
            let one = |s: &[u32], k: usize| -> (r: Ends)
                requires
                    k <= s@.len() < usize::MAX,
                ensures
                    r.wf(),
                    is_ends(s@, k as int, alt(class(entity_value_char_squote()), reference_in(_gok@)), r@),
                { w_alt(s, k, &c, &rf, Ghost(class(entity_value_char_squote())), Ghost(reference_in(_gok@))) };
            w_star(s, k, &one, Ghost(alt(class(entity_value_char_squote()), reference_in(_gok@))))
        };
    let d = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(lit(str("\"")), cat(star(alt(class(entity_value_char_dquote()), reference_in(_gok@))), lit(str("\"")))), r@),
        {
            w_cat3(
                s,
                k,
                &w_lit_x22,
                &dq,
                &w_lit_x22,
                Ghost(lit(str("\""))),
                Ghost(star(alt(class(entity_value_char_dquote()), reference_in(_gok@)))),
                Ghost(lit(str("\""))),
            )
        };
    let q = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(lit(str("'")), cat(star(alt(class(entity_value_char_squote()), reference_in(_gok@))), lit(str("'")))), r@),
        {
            w_cat3(
                s,
                k,
                &w_lit_x27,
                &sq,
                &w_lit_x27,
                Ghost(lit(str("'"))),
                Ghost(star(alt(class(entity_value_char_squote()), reference_in(_gok@)))),
                Ghost(lit(str("'"))),
            )
        };
    w_alt(
        s,
        k,
        &d,
        &q,
        Ghost(cat(lit(str("\"")), cat(star(alt(class(entity_value_char_dquote()), reference_in(_gok@))), lit(str("\""))))),
        Ghost(cat(lit(str("'")), cat(star(alt(class(entity_value_char_squote()), reference_in(_gok@))), lit(str("'"))))),
    )
}

/// Ends of `entity_decl_n(ncm(m))`.
fn w_entity_decl_n(s: &[u32], k: usize, m: bool) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, entity_decl_n(ncm(m)), r@),
{
    let nc = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, ncm(m), r@),
        { w_ncm(s, k, m) };
    let ev = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, entity_value_n(ncm(m)), r@),
        { w_entity_value_n(s, k, m) };
    let nd = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, opt(ndata_decl_n(ncm(m))), r@),
        {
            let one = |s: &[u32], k: usize| -> (r: Ends)
                requires
                    k <= s@.len() < usize::MAX,
                ensures
                    r.wf(),
                    is_ends(s@, k as int, ndata_decl_n(ncm(m)), r@),
                { w_cat4(s, k, &w_s, &w_kw_ndata, &w_s, &nc, Ghost(p_s()), Ghost(lit(str("NDATA"))), Ghost(p_s()), Ghost(ncm(m))) };
            w_opt(s, k, &one, Ghost(ndata_decl_n(ncm(m))))
        };
    let ext = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_external_id(), opt(ndata_decl_n(ncm(m)))), r@),
        { w_cat(s, k, &w_external_id, &nd, Ghost(p_external_id()), Ghost(opt(ndata_decl_n(ncm(m))))) };
    let ed = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, entity_def_n(ncm(m)), r@),
        { w_alt(s, k, &ev, &ext, Ghost(entity_value_n(ncm(m))), Ghost(cat(p_external_id(), opt(ndata_decl_n(ncm(m)))))) };
    let pd = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, pe_def_n(ncm(m)), r@),
        { w_alt(s, k, &ev, &w_external_id, Ghost(entity_value_n(ncm(m))), Ghost(p_external_id())) };
    let ge = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, ge_decl_n(ncm(m)), r@),
        {
            w_cat7(
                s,
                k,
                &w_kw_entity,
                &w_s,
                &nc,
                &w_s,
                &ed,
                &w_opt_s,
                &w_lit_x3e,
                Ghost(lit(str("<!ENTITY"))),
                Ghost(p_s()),
                Ghost(ncm(m)),
                Ghost(p_s()),
                Ghost(entity_def_n(ncm(m))),
                Ghost(opt(p_s())),
                Ghost(lit(str(">"))),
            )
        };
    let pe = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, pe_decl_n(ncm(m)), r@),
        {
            w_cat9(
                s,
                k,
                &w_kw_entity,
                &w_s,
                &w_kw_percent,
                &w_s,
                &nc,
                &w_s,
                &pd,
                &w_opt_s,
                &w_lit_x3e,
                Ghost(lit(str("<!ENTITY"))),
                Ghost(p_s()),
                Ghost(lit(str("%"))),
                Ghost(p_s()),
                Ghost(ncm(m)),
                Ghost(p_s()),
                Ghost(pe_def_n(ncm(m))),
                Ghost(opt(p_s())),
                Ghost(lit(str(">"))),
            )
        };
    w_alt(s, k, &ge, &pe, Ghost(ge_decl_n(ncm(m))), Ghost(pe_decl_n(ncm(m))))
}

/// Ends of `notation_decl_n(ncm(m))`.
fn w_notation_decl_n(s: &[u32], k: usize, m: bool) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, notation_decl_n(ncm(m)), r@),
{
    let nc = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, ncm(m), r@),
        { w_ncm(s, k, m) };
    let id = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(p_external_id(), p_public_id()), r@),
        { w_alt(s, k, &w_external_id, &w_public_id, Ghost(p_external_id()), Ghost(p_public_id())) };
    w_cat7(
        s,
        k,
        &w_kw_notation,
        &w_s,
        &nc,
        &w_s,
        &id,
        &w_opt_s,
        &w_lit_x3e,
        Ghost(lit(str("<!NOTATION"))),
        Ghost(p_s()),
        Ghost(ncm(m)),
        Ghost(p_s()),
        Ghost(alt(p_external_id(), p_public_id())),
        Ghost(opt(p_s())),
        Ghost(lit(str(">"))),
    )
}

/// Ends of `pe_reference_n(ncm(m))`.
fn w_pe_reference_n(s: &[u32], k: usize, m: bool) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, pe_reference_n(ncm(m)), r@),
{
    let nc = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, ncm(m), r@),
        { w_ncm(s, k, m) };
    w_cat3(s, k, &w_kw_percent, &nc, &w_semi, Ghost(lit(str("%"))), Ghost(ncm(m)), Ghost(lit(str(";"))))
}

// --- Processing instructions -------------------------------------------------------------------------

/// The names `nc` are `Name`s.
pub open spec fn names_are_names(nc: Lang) -> bool {
    forall|t: Seq<u32>| #[trigger] nc(t) ==> p_name_grammar()(t)
}

/// Both modes' other names are `Name`s.
proof fn lemma_ncm_names(m: bool)
    ensures
        names_are_names(ncm(m)),
{
}

/// Every way of reading `m` (the text between `<?` and `?>`) as
/// `(nc - xml) (S (Char* - (Char* '?>' Char*)))?`, with `nc` among the `Name`s, ends the target at
/// `k`, the first whitespace character (or the end), as `interp::pi::lemma_pi_middle`.
proof fn lemma_pi_n_middle(nc: Lang, m: Seq<u32>, k: int)
    requires
        names_are_names(nc),
        0 <= k <= m.len(),
        forall|j: int| 0 <= j < k ==> !space()(#[trigger] m[j]),
        k < m.len() ==> space()(m[k]),
    ensures
        cat(minus(nc, xml_any_case()), opt(cat(p_s(), pi_content())))(m) == (minus(nc, xml_any_case())(m.subrange(0, k)) && (k
            == m.len() || pi_content()(m.subrange(k + 1, m.len() as int)))),
{
    let tgt = m.subrange(0, k);
    let rest = m.subrange(k, m.len() as int);
    lemma_s_then_content(rest);
    if k < m.len() {
        assert(rest[0] == m[k]);
        assert(rest.subrange(1, rest.len() as int) =~= m.subrange(k + 1, m.len() as int));
    }
    if cat(minus(nc, xml_any_case()), opt(cat(p_s(), pi_content())))(m) {
        let i = choose|i: int|
            0 <= i <= m.len() && minus(nc, xml_any_case())(m.subrange(0, i)) && opt(cat(p_s(), pi_content()))(
                m.subrange(i, m.len() as int),
            );
        let t = m.subrange(0, i);
        let r = m.subrange(i, m.len() as int);
        assert(nc(t));
        lemma_name_grammar(t);
        lemma_name_has_no_space(t);
        lemma_s_then_content(r);
        if i < k {
            assert(r.len() > 0);
            assert(r[0] == m[i]);
        }
        if k < i {
            assert(t[k] == m[k]);
        }
        assert(i == k);
    }
    if minus(nc, xml_any_case())(tgt) && (k == m.len() || pi_content()(m.subrange(k + 1, m.len() as int))) {
        if k == m.len() {
            assert(rest.len() == 0);
        }
        assert(opt(cat(p_s(), pi_content()))(rest));
    }
}

/// Executable check of `pi_n(ncm(m))`.
fn is_pi_n(s: &[u32], m: bool) -> (r: bool)
    ensures
        r == pi_n(ncm(m))(s@),
{
    let open: [u32; 2] = [0x3C, 0x3F];
    let close: [u32; 2] = [0x3F, 0x3E];
    proof {
        reveal_strlit("<?");
        reveal_strlit("?>");
        assert(open@ =~= str("<?"));
        assert(close@ =~= str("?>"));
        lemma_delimited(str("<?"), cat(minus(ncm(m), xml_any_case()), opt(cat(p_s(), pi_content()))), str("?>"), s@);
    }
    if s.len() < 4 || !has_prefix(s, open.as_slice()) || !has_suffix(s, close.as_slice()) {
        return false;
    }
    let mid = slice_subrange(s, 2, s.len() - 2);
    // The target ends at the first whitespace character.
    let mut k: usize = 0;
    while k < mid.len() && !is_space(mid[k])
        invariant
            0 <= k <= mid@.len(),
            forall|j: int| 0 <= j < k ==> !space()(#[trigger] mid@[j]),
        decreases mid@.len() - k,
    {
        k += 1;
    }
    let tg = slice_subrange(mid, 0, k);
    proof {
        lemma_ncm_names(m);
        lemma_pi_n_middle(ncm(m), mid@, k as int);
        lemma_xml_any_case(tg@);
    }
    let xml = tg.len() == 3 && (tg[0] == 0x58 || tg[0] == 0x78) && (tg[1] == 0x4D || tg[1] == 0x6D) && (tg[2] == 0x4C
        || tg[2] == 0x6C);
    if !is_ncm(tg, m) || xml {
        return false;
    }
    k == mid.len() || is_pi_content(slice_subrange(mid, k + 1, mid.len()))
}

/// Ends of `pi_n(ncm(m))`.
fn w_pi_n(s: &[u32], k: usize, m: bool) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, pi_n(ncm(m)), r@),
{
    let w = |t: &[u32]| -> (r: bool)
        ensures
            r == pi_n(ncm(m))(t@),
        { is_pi_n(t, m) };
    proof {
        reveal_strlit("<?");
        lemma_starts_with_lit(str("<?"), cat(cat(minus(ncm(m), xml_any_case()), opt(cat(p_s(), pi_content()))), lit(str("?>"))));
    }
    w_whole_from(s, k, &w, Ghost(pi_n(ncm(m))), 0x3C)
}

// --- The DTD ----------------------------------------------------------------------------------------

/// Ends of `markupdecl_n(qm(m), ncm(m))`, with `cp_n(qm(m))` decided by `f`.
fn w_markupdecl_n<F: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, m: bool, f: &F) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(f, s, cp_n(qm(m))),
    ensures
        r.wf(),
        is_ends(s@, k as int, markupdecl_n(qm(m), ncm(m)), r@),
{
    let el = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f, s, cp_n(qm(m))),
        ensures
            r.wf(),
            is_ends(s@, k as int, element_decl_n(qm(m)), r@),
        { w_element_decl_n(s, k, m, f) };
    let al = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, attlist_decl_n(qm(m), ncm(m)), r@),
        { w_attlist_decl_n(s, k, m) };
    let en = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, entity_decl_n(ncm(m)), r@),
        { w_entity_decl_n(s, k, m) };
    let no = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, notation_decl_n(ncm(m)), r@),
        { w_notation_decl_n(s, k, m) };
    let pi = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, pi_n(ncm(m)), r@),
        { w_pi_n(s, k, m) };
    let pc = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(pi_n(ncm(m)), p_comment()), r@),
        { w_alt(s, k, &pi, &w_comment, Ghost(pi_n(ncm(m))), Ghost(p_comment())) };
    let npc = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(notation_decl_n(ncm(m)), alt(pi_n(ncm(m)), p_comment())), r@),
        { w_alt(s, k, &no, &pc, Ghost(notation_decl_n(ncm(m))), Ghost(alt(pi_n(ncm(m)), p_comment()))) };
    let enpc = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(entity_decl_n(ncm(m)), alt(notation_decl_n(ncm(m)), alt(pi_n(ncm(m)), p_comment()))), r@),
        {
            w_alt(
                s,
                k,
                &en,
                &npc,
                Ghost(entity_decl_n(ncm(m))),
                Ghost(alt(notation_decl_n(ncm(m)), alt(pi_n(ncm(m)), p_comment()))),
            )
        };
    let rest = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(
                s@,
                k as int,
                alt(attlist_decl_n(qm(m), ncm(m)), alt(entity_decl_n(ncm(m)), alt(notation_decl_n(ncm(m)), alt(pi_n(ncm(m)), p_comment())))),
                r@,
            ),
        {
            w_alt(
                s,
                k,
                &al,
                &enpc,
                Ghost(attlist_decl_n(qm(m), ncm(m))),
                Ghost(alt(entity_decl_n(ncm(m)), alt(notation_decl_n(ncm(m)), alt(pi_n(ncm(m)), p_comment())))),
            )
        };
    w_alt(
        s,
        k,
        &el,
        &rest,
        Ghost(element_decl_n(qm(m))),
        Ghost(alt(attlist_decl_n(qm(m), ncm(m)), alt(entity_decl_n(ncm(m)), alt(notation_decl_n(ncm(m)), alt(pi_n(ncm(m)), p_comment()))))),
    )
}

/// Executable check of `decls_n(qm(m), ncm(m))`.
pub fn is_decls_n(x: &[u32], m: bool) -> (r: bool)
    ensures
        r == decls_n(qm(m), ncm(m))(x@),
{
    let t = cp_wtable_n(x, m);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == x@,
            k2 <= _s2@.len() < usize::MAX,
            t@.len() == x@.len() + 1,
            forall|k: int| 0 <= k <= x@.len() ==> (#[trigger] t@[k]).wf() && is_ends(x@, k, cp_n(qm(m)), t@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, cp_n(qm(m)), r@),
        { t[k2].copy() };
    let md = |s: &[u32], k: usize| -> (r: Ends)
        requires
            s@ == x@,
            k <= s@.len() < usize::MAX,
            t@.len() == x@.len() + 1,
            forall|k: int| 0 <= k <= x@.len() ==> (#[trigger] t@[k]).wf() && is_ends(x@, k, cp_n(qm(m)), t@[k]@),
        ensures
            r.wf(),
            is_ends(s@, k as int, markupdecl_n(qm(m), ncm(m)), r@),
        { w_markupdecl_n(s, k, m, &cp) };
    let pr = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, pe_reference_n(ncm(m)), r@),
        { w_pe_reference_n(s, k, m) };
    let sep = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(pe_reference_n(ncm(m)), p_s()), r@),
        { w_alt(s, k, &pr, &w_s, Ghost(pe_reference_n(ncm(m))), Ghost(p_s())) };
    let item = |s: &[u32], k: usize| -> (r: Ends)
        requires
            s@ == x@,
            k <= s@.len() < usize::MAX,
            t@.len() == x@.len() + 1,
            forall|k: int| 0 <= k <= x@.len() ==> (#[trigger] t@[k]).wf() && is_ends(x@, k, cp_n(qm(m)), t@[k]@),
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(markupdecl_n(qm(m), ncm(m)), alt(pe_reference_n(ncm(m)), p_s())), r@),
        { w_alt(s, k, &md, &sep, Ghost(markupdecl_n(qm(m), ncm(m))), Ghost(alt(pe_reference_n(ncm(m)), p_s()))) };
    let e = w_star(x, 0, &item, Ghost(alt(markupdecl_n(qm(m), ncm(m)), alt(pe_reference_n(ncm(m)), p_s()))));
    assert(x@.subrange(0, x@.len() as int) =~= x@);
    e.get(x.len())
}

// --- The prolog -------------------------------------------------------------------------------------

/// Ends of `prolog_with_n(qm(m), x)`; `lx` says whether `x` is in [28b] `intSubset`.
fn w_prolog_with_n(s: &[u32], k: usize, x: &[u32], lx: bool, m: bool) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        lx == p_int_subset()(x@),
    ensures
        r.wf(),
        is_ends(s@, k as int, prolog_with_n(qm(m), x@), r@),
{
    let q = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, qm(m), r@),
        { w_qm(s, k, m) };
    let ew = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, empty_when_empty(x@), r@),
        { w_empty_when_empty(s, k, x) };
    let spx = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lx == p_int_subset()(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, subset_part(x@, p_int_subset()), r@),
        { w_subset_part(s, k, x, lx, Ghost(p_int_subset())) };
    let dw = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lx == p_int_subset()(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, doctypedecl_with_n(qm(m), x@), r@),
        {
            w_cat7(
                s,
                k,
                &w_kw_doctype,
                &w_s,
                &q,
                &w_s_external_id,
                &w_opt_s,
                &spx,
                &w_gt,
                Ghost(lit(str("<!DOCTYPE"))),
                Ghost(p_s()),
                Ghost(qm(m)),
                Ghost(opt(cat(p_s(), p_external_id()))),
                Ghost(opt(p_s())),
                Ghost(subset_part(x@, p_int_subset())),
                Ghost(lit(str(">"))),
            )
        };
    let dwm = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lx == p_int_subset()(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(cat(doctypedecl_with_n(qm(m), x@), star(p_misc())), empty_when_empty(x@)), r@),
        {
            let c = |s: &[u32], k: usize| -> (r: Ends)
                requires
                    k <= s@.len() < usize::MAX,
                    lx == p_int_subset()(x@),
                ensures
                    r.wf(),
                    is_ends(s@, k as int, cat(doctypedecl_with_n(qm(m), x@), star(p_misc())), r@),
                { w_cat(s, k, &dw, &w_star_misc, Ghost(doctypedecl_with_n(qm(m), x@)), Ghost(star(p_misc()))) };
            w_alt(s, k, &c, &ew, Ghost(cat(doctypedecl_with_n(qm(m), x@), star(p_misc()))), Ghost(empty_when_empty(x@)))
        };
    w_cat3(
        s,
        k,
        &w_opt_xml_decl,
        &w_star_misc,
        &dwm,
        Ghost(opt(p_xml_decl())),
        Ghost(star(p_misc())),
        Ghost(alt(cat(doctypedecl_with_n(qm(m), x@), star(p_misc())), empty_when_empty(x@))),
    )
}

// --- The two rules ----------------------------------------------------------------------------------

/// Executable check of `dtd_qnames(t, x, i)`, given the DTD as read `d`.
pub fn dtd_qnames_x(t: &[u32], x: &[u32], d: &[u32], i: usize) -> (r: bool)
    requires
        i <= t@.len(),
        d@ == dtd_text(t@, x@),
    ensures
        r == dtd_qnames(t@, x@, i as int),
{
    let lx = is_int_subset(x);
    let p = slice_subrange(t, 0, i);
    let z = no_ends(p);
    let _zl = z.len();
    let e = w_prolog_with_n(p, 0, x, lx, true);
    proof {
        assert(p@.subrange(0, p@.len() as int) =~= p@);
    }
    e.get(p.len()) && is_decls_n(x, true) && is_decls_n(d, true)
}

/// Executable check of `dtd_ncnames(t, x, i, j)`, given the DTD as read `d`.
pub fn dtd_ncnames_x(t: &[u32], x: &[u32], d: &[u32], i: usize, j: usize) -> (r: bool)
    requires
        i <= j <= t@.len(),
        d@ == dtd_text(t@, x@),
    ensures
        r == dtd_ncnames(t@, x@, i as int, j as int),
{
    if !is_decls_n(x, false) || !is_decls_n(d, false) {
        return false;
    }
    let el = slice_subrange(t, i, j);
    let ok = |n: &[u32]| -> (r: bool)
        ensures
            r == names_of(ns_p_nc_name())(n@),
        { is_nc_name(n) };
    let tb = element_in_table(el, &ok, Ghost(names_of(ns_p_nc_name())));
    proof {
        assert(el@.subrange(0, el@.len() as int) =~= el@);
    }
    tb[0][el.len()]
}

/// The two rules on the part of the document `s` that is not its tree (`dtd_qnames`,
/// `dtd_ncnames`), when `s` has a tree with the fuel `f` and the attribute fuel `fa`
/// (`interp::doctree::doc_tree_parts`); `None` otherwise.
pub fn doc_dtd_names(s: &[u32], f: usize, fa: usize) -> (r: Option<(bool, bool)>)
    ensures
        r is Some ==> exists|t: Seq<u32>, x: Seq<u32>, i: int, j: int|
            #[trigger] split_at_element(s@, t, x, i, j) && r->Some_0.0 == dtd_qnames(t, x, i) && r->Some_0.1 == dtd_ncnames(t, x, i, j),
{
    let (t, x, i, j, _ev) = doc_tree_parts(s, f, fa)?;
    proof {
        reveal(split_at_element);
    }
    let sa = is_doc_standalone(t.as_slice());
    let d = dtd_text_of(sa, x.as_slice(), Ghost(t@));
    let a = dtd_qnames_x(t.as_slice(), x.as_slice(), d.as_slice(), i);
    let b = dtd_ncnames_x(t.as_slice(), x.as_slice(), d.as_slice(), i, j);
    Some((a, b))
}

} // verus!
