//! Checkers for XML 1.0 (Fifth Edition) §2.8 document type declarations ([28]–[29]) and
//! WFC PEs in Internal Subset.
//!
//! A markup declaration can be an element type declaration, whose content particles are
//! recursive (decision 0004), so the checkers here take the content-particle table of
//! `interp::element_decl` as their `cp` operand, as the element-declaration checkers do. The
//! entity declarations inside also take their `EntityValue` as an operand: [9] for the
//! grammar, and [9] without `PEReference` for WFC PEs in Internal Subset.

#[cfg(verus_only)]
use crate::attlist::p_attlist_decl;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::*;
#[cfg(verus_only)]
use crate::dtd::*;
#[cfg(verus_only)]
use crate::element_decl::*;
#[cfg(verus_only)]
use crate::entity_decl::*;
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::attlist::ends_attlist_decl;
use crate::interp::chars::is_char;
use crate::interp::comment::ends_comment;
use crate::interp::common::{ends_entity_value, ends_opt_s, ends_s};
use crate::interp::element_decl::{copy_ends, cp_table_full, ends_element_decl_with};
#[cfg(verus_only)]
use crate::interp::element_decl::{element_decl_with, lemma_element_decl_with};
use crate::interp::ends::*;
#[cfg(verus_only)]
use crate::interp::entity_decl::lemma_entity_decl_with;
use crate::interp::entity_decl::{ends_entity_decl_with, ends_external_id};
use crate::interp::names::ends_name;
use crate::interp::notation::ends_notation_decl;
use crate::interp::pi::ends_pi;
use crate::interp::references::{ends_pe_reference, ends_reference};
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::notation::p_notation_decl;
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::references::{p_pe_reference, p_reference};
use crate::rules::{Rule, WfResult};
use vstd::prelude::*;

verus! {

/// Executable check for the class `[^%&"]` of [9].
pub fn is_ev_char_dquote(c: u32) -> (r: bool)
    ensures
        r == entity_value_char_dquote()(c),
{
    is_char(c) && c != 0x25 && c != 0x26 && c != 0x22
}

/// Executable check for the class `[^%&']` of [9].
pub fn is_ev_char_squote(c: u32) -> (r: bool)
    ensures
        r == entity_value_char_squote()(c),
{
    is_char(c) && c != 0x25 && c != 0x26 && c != 0x27
}

// --- Generated: literals, [9] without PEReference, [28a] DeclSep ------------------------------

/// Ends of `'<!DOCTYPE'`.
fn ends_lit_doctype(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("<!DOCTYPE")), r@),
{
    let t: &[u32] = &[0x3C, 0x21, 0x44, 0x4F, 0x43, 0x54, 0x59, 0x50, 0x45];
    proof {
        reveal_strlit("<!DOCTYPE");
        assert(t@ =~= str("<!DOCTYPE"));
    }
    ends_lit(s, k, t)
}

/// Ends of `'['`.
fn ends_lit_x5b(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("[")), r@),
{
    let t: &[u32] = &[0x5B];
    proof {
        reveal_strlit("[");
        assert(t@ =~= str("["));
    }
    ends_lit(s, k, t)
}

/// Ends of `']'`.
fn ends_lit_x5d(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("]")), r@),
{
    let t: &[u32] = &[0x5D];
    proof {
        reveal_strlit("]");
        assert(t@ =~= str("]"));
    }
    ends_lit(s, k, t)
}

/// Ends of `'>'`.
fn ends_lit_x3e(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str(">")), r@),
{
    let t: &[u32] = &[0x3E];
    proof {
        reveal_strlit(">");
        assert(t@ =~= str(">"));
    }
    ends_lit(s, k, t)
}

/// Ends of `'"'`.
pub(crate) fn ends_lit_x22(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("\"")), r@),
{
    let t: &[u32] = &[0x22];
    proof {
        reveal_strlit("\"");
        assert(t@ =~= str("\""));
    }
    ends_lit(s, k, t)
}

/// Ends of `class(entity_value_char_dquote())`.
fn ends_entity_value_without_pe_part_6(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, class(entity_value_char_dquote()), r@),
{
    ends_class(s, k, &is_ev_char_dquote, Ghost(entity_value_char_dquote()))
}

/// Ends of `alt(class(entity_value_char_dquote()), p_reference())`.
fn ends_entity_value_without_pe_part_5(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(class(entity_value_char_dquote()), p_reference()), r@),
{
    ends_alt(s, k, &ends_entity_value_without_pe_part_6, &ends_reference, Ghost(class(entity_value_char_dquote())), Ghost(p_reference()))
}

/// Ends of `star(alt(class(entity_value_char_dquote()), p_reference()))`.
fn ends_entity_value_without_pe_part_4(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, star(alt(class(entity_value_char_dquote()), p_reference())), r@),
{
    ends_star(s, k, &ends_entity_value_without_pe_part_5, Ghost(alt(class(entity_value_char_dquote()), p_reference())))
}

/// Ends of `cat(star(alt(class(entity_value_char_dquote()), p_reference())), lit(str("\"")))`.
fn ends_entity_value_without_pe_part_3(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(star(alt(class(entity_value_char_dquote()), p_reference())), lit(str("\""))), r@),
{
    ends_cat(s, k, &ends_entity_value_without_pe_part_4, &ends_lit_x22, Ghost(star(alt(class(entity_value_char_dquote()), p_reference()))), Ghost(lit(str("\""))))
}

/// Ends of `cat(lit(str("\"")), cat(star(alt(class(entity_value_char_dquote()), p_reference())), lit(str("\""))))`.
fn ends_entity_value_without_pe_part_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(lit(str("\"")), cat(star(alt(class(entity_value_char_dquote()), p_reference())), lit(str("\"")))), r@),
{
    ends_cat(s, k, &ends_lit_x22, &ends_entity_value_without_pe_part_3, Ghost(lit(str("\""))), Ghost(cat(star(alt(class(entity_value_char_dquote()), p_reference())), lit(str("\"")))))
}

/// Ends of `'''`.
pub(crate) fn ends_lit_x27(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("'")), r@),
{
    let t: &[u32] = &[0x27];
    proof {
        reveal_strlit("'");
        assert(t@ =~= str("'"));
    }
    ends_lit(s, k, t)
}

/// Ends of `class(entity_value_char_squote())`.
fn ends_entity_value_without_pe_part_11(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, class(entity_value_char_squote()), r@),
{
    ends_class(s, k, &is_ev_char_squote, Ghost(entity_value_char_squote()))
}

/// Ends of `alt(class(entity_value_char_squote()), p_reference())`.
fn ends_entity_value_without_pe_part_10(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(class(entity_value_char_squote()), p_reference()), r@),
{
    ends_alt(s, k, &ends_entity_value_without_pe_part_11, &ends_reference, Ghost(class(entity_value_char_squote())), Ghost(p_reference()))
}

/// Ends of `star(alt(class(entity_value_char_squote()), p_reference()))`.
fn ends_entity_value_without_pe_part_9(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, star(alt(class(entity_value_char_squote()), p_reference())), r@),
{
    ends_star(s, k, &ends_entity_value_without_pe_part_10, Ghost(alt(class(entity_value_char_squote()), p_reference())))
}

/// Ends of `cat(star(alt(class(entity_value_char_squote()), p_reference())), lit(str("'")))`.
fn ends_entity_value_without_pe_part_8(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(star(alt(class(entity_value_char_squote()), p_reference())), lit(str("'"))), r@),
{
    ends_cat(s, k, &ends_entity_value_without_pe_part_9, &ends_lit_x27, Ghost(star(alt(class(entity_value_char_squote()), p_reference()))), Ghost(lit(str("'"))))
}

/// Ends of `cat(lit(str("'")), cat(star(alt(class(entity_value_char_squote()), p_reference())), lit(str("'"))))`.
fn ends_entity_value_without_pe_part_7(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(lit(str("'")), cat(star(alt(class(entity_value_char_squote()), p_reference())), lit(str("'")))), r@),
{
    ends_cat(s, k, &ends_lit_x27, &ends_entity_value_without_pe_part_8, Ghost(lit(str("'"))), Ghost(cat(star(alt(class(entity_value_char_squote()), p_reference())), lit(str("'")))))
}

/// Ends of `alt(cat(lit(str("\"")), cat(star(alt(class(entity_value_char_dquote()), p_reference())), lit(str("\"")))), cat(lit(str("'")), cat(star(alt(class(entity_value_char_squote()), p_reference())), lit(str("'")))))`.
fn ends_entity_value_without_pe_part_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(cat(lit(str("\"")), cat(star(alt(class(entity_value_char_dquote()), p_reference())), lit(str("\"")))), cat(lit(str("'")), cat(star(alt(class(entity_value_char_squote()), p_reference())), lit(str("'"))))), r@),
{
    ends_alt(s, k, &ends_entity_value_without_pe_part_2, &ends_entity_value_without_pe_part_7, Ghost(cat(lit(str("\"")), cat(star(alt(class(entity_value_char_dquote()), p_reference())), lit(str("\""))))), Ghost(cat(lit(str("'")), cat(star(alt(class(entity_value_char_squote()), p_reference())), lit(str("'"))))))
}

/// Ends of [9] `EntityValue` without its `PEReference` alternative.
pub fn ends_entity_value_without_pe(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, entity_value_without_pe(), r@),
{
    ends_entity_value_without_pe_part_1(s, k)
}

/// Ends of `alt(p_pe_reference(), p_s())`.
fn ends_decl_sep_part_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(p_pe_reference(), p_s()), r@),
{
    ends_alt(s, k, &ends_pe_reference, &ends_s, Ghost(p_pe_reference()), Ghost(p_s()))
}

/// Ends of [28a] `DeclSep`.
pub fn ends_decl_sep(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_decl_sep(), r@),
{
    ends_decl_sep_part_1(s, k)
}

/// Executable check for production [28a] `DeclSep`.
pub fn is_decl_sep(s: &[u32]) -> (r: bool)
    ensures
        r == p_decl_sep()(s@),
{
    matches(s, &ends_decl_sep, Ghost(p_decl_sep()))
}

/// Ends of `cat(p_s(), p_external_id())`.
fn ends_s_external_id_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_s(), p_external_id()), r@),
{
    ends_cat(s, k, &ends_s, &ends_external_id, Ghost(p_s()), Ghost(p_external_id()))
}

/// Ends of `(S ExternalID)?`.
fn ends_opt_s_external_id(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, opt(cat(p_s(), p_external_id())), r@),
{
    ends_opt(s, k, &ends_s_external_id_1, Ghost(cat(p_s(), p_external_id())))
}

// --- With the content particle and the entity value as operands -----------------------------

/// [29] with the `cp` of its element declarations, the `EntityValue` of its entity
/// declarations and its [52] `AttlistDecl` as parameters.
pub open spec fn markupdecl_gen_a(cp: Lang, ev: Lang, al: Lang) -> Lang {
    alt(
        element_decl_with(cp),
        alt(al, alt(entity_decl_with(ev), alt(p_notation_decl(), alt(p_pi(), p_comment())))),
    )
}

/// [28b] with the same parameters.
pub open spec fn int_subset_gen_a(cp: Lang, ev: Lang, al: Lang) -> Lang {
    star(alt(markupdecl_gen_a(cp, ev, al), p_decl_sep()))
}

/// [29] with the `cp` of its element declarations and the `EntityValue` of its entity
/// declarations as parameters.
pub open spec fn markupdecl_gen(cp: Lang, ev: Lang) -> Lang {
    alt(
        element_decl_with(cp),
        alt(
            p_attlist_decl(),
            alt(entity_decl_with(ev), alt(p_notation_decl(), alt(p_pi(), p_comment()))),
        ),
    )
}

/// [28b] with the same parameters.
pub open spec fn int_subset_gen(cp: Lang, ev: Lang) -> Lang {
    star(alt(markupdecl_gen(cp, ev), p_decl_sep()))
}

/// [28] with the `cp` of its element declarations as a parameter.
pub open spec fn doctypedecl_gen(cp: Lang) -> Lang {
    cat(
        lit(str("<!DOCTYPE")),
        cat(
            p_s(),
            cat(
                p_name_grammar(),
                cat(
                    opt(cat(p_s(), p_external_id())),
                    cat(
                        opt(p_s()),
                        cat(
                            opt(
                                cat(
                                    lit(str("[")),
                                    cat(int_subset_gen(cp, p_entity_value()), cat(lit(str("]")), opt(p_s()))),
                                ),
                            ),
                            lit(str(">")),
                        ),
                    ),
                ),
            ),
        ),
    )
}

/// With [48] for `cp`, the parameterized forms are the productions and the constraint.
pub proof fn lemma_dtd_gen()
    ensures
        markupdecl_gen(p_cp(), p_entity_value()) == p_markupdecl(),
        markupdecl_gen(p_cp(), entity_value_without_pe()) == markupdecl_without_pe(),
        int_subset_gen(p_cp(), p_entity_value()) == p_int_subset(),
        int_subset_gen(p_cp(), entity_value_without_pe()) == wfc_pes_in_internal_subset(),
        doctypedecl_gen(p_cp()) == p_doctypedecl(),
{
    lemma_entity_decl_with();
    lemma_element_decl_with();
}

/// Ends of `PI | Comment`.
fn ends_pi_or_comment(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(p_pi(), p_comment()), r@),
{
    ends_alt(s, k, &ends_pi, &ends_comment, Ghost(p_pi()), Ghost(p_comment()))
}

/// Ends of `NotationDecl | PI | Comment`.
fn ends_notation_pi_comment(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(p_notation_decl(), alt(p_pi(), p_comment())), r@),
{
    ends_alt(
        s,
        k,
        &ends_notation_decl,
        &ends_pi_or_comment,
        Ghost(p_notation_decl()),
        Ghost(alt(p_pi(), p_comment())),
    )
}

/// Ends of `markupdecl_gen_a(cp, ev, al)`.
#[allow(clippy::too_many_arguments)]
pub fn ends_markupdecl_gen_a<
    FC: Fn(&[u32], usize) -> Vec<bool>,
    FE: Fn(&[u32], usize) -> Vec<bool>,
    FA: Fn(&[u32], usize) -> Vec<bool>,
>(
    s: &[u32],
    k: usize,
    fcp: &FC,
    Ghost(cp): Ghost<Lang>,
    fev: &FE,
    Ghost(ev): Ghost<Lang>,
    fal: &FA,
    Ghost(al): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fcp, s, cp),
        ends_fn_at(fev, s, ev),
        ends_fn_at(fal, s, al),
    ensures
        is_ends(s@, k as int, markupdecl_gen_a(cp, ev, al), r@),
{
    let gcp: Ghost<Lang> = Ghost(cp);
    let gev: Ghost<Lang> = Ghost(ev);
    let gal: Ghost<Lang> = Ghost(al);
    let el = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcp, s, gcp@),
        ensures
            is_ends(s@, k as int, element_decl_with(gcp@), r@),
        { ends_element_decl_with(s, k, fcp, gcp) };
    let ent = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fev, s, gev@),
        ensures
            is_ends(s@, k as int, entity_decl_with(gev@), r@),
        { ends_entity_decl_with(s, k, fev, gev) };
    let ent_or = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fev, s, gev@),
        ensures
            is_ends(s@, k as int, alt(entity_decl_with(gev@), alt(p_notation_decl(), alt(p_pi(), p_comment()))), r@),
        { ends_alt(s, k, &ent, &ends_notation_pi_comment, Ghost(entity_decl_with(gev@)), Ghost(alt(p_notation_decl(), alt(p_pi(), p_comment())))) };
    let att_or = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fev, s, gev@),
            ends_fn_at(fal, s, gal@),
        ensures
            is_ends(s@, k as int, alt(gal@, alt(entity_decl_with(gev@), alt(p_notation_decl(), alt(p_pi(), p_comment())))), r@),
        { ends_alt(s, k, fal, &ent_or, gal, Ghost(alt(entity_decl_with(gev@), alt(p_notation_decl(), alt(p_pi(), p_comment()))))) };
    ends_alt(
        s,
        k,
        &el,
        &att_or,
        Ghost(element_decl_with(cp)),
        Ghost(alt(al, alt(entity_decl_with(ev), alt(p_notation_decl(), alt(p_pi(), p_comment()))))),
    )
}

/// Ends of `int_subset_gen_a(cp, ev, al)`.
#[allow(clippy::too_many_arguments)]
pub fn ends_int_subset_gen_a<
    FC: Fn(&[u32], usize) -> Vec<bool>,
    FE: Fn(&[u32], usize) -> Vec<bool>,
    FA: Fn(&[u32], usize) -> Vec<bool>,
>(
    s: &[u32],
    k: usize,
    fcp: &FC,
    Ghost(cp): Ghost<Lang>,
    fev: &FE,
    Ghost(ev): Ghost<Lang>,
    fal: &FA,
    Ghost(al): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fcp, s, cp),
        ends_fn_at(fev, s, ev),
        ends_fn_at(fal, s, al),
    ensures
        is_ends(s@, k as int, int_subset_gen_a(cp, ev, al), r@),
{
    let gcp: Ghost<Lang> = Ghost(cp);
    let gev: Ghost<Lang> = Ghost(ev);
    let gal: Ghost<Lang> = Ghost(al);
    let md = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcp, s, gcp@),
            ends_fn_at(fev, s, gev@),
            ends_fn_at(fal, s, gal@),
        ensures
            is_ends(s@, k as int, markupdecl_gen_a(gcp@, gev@, gal@), r@),
        { ends_markupdecl_gen_a(s, k, fcp, gcp, fev, gev, fal, gal) };
    let item = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcp, s, gcp@),
            ends_fn_at(fev, s, gev@),
            ends_fn_at(fal, s, gal@),
        ensures
            is_ends(s@, k as int, alt(markupdecl_gen_a(gcp@, gev@, gal@), p_decl_sep()), r@),
        { ends_alt(s, k, &md, &ends_decl_sep, Ghost(markupdecl_gen_a(gcp@, gev@, gal@)), Ghost(p_decl_sep())) };
    ends_star(s, k, &item, Ghost(alt(markupdecl_gen_a(cp, ev, al), p_decl_sep())))
}

/// Ends of `markupdecl_gen(cp, ev)`.
pub fn ends_markupdecl_gen<FC: Fn(&[u32], usize) -> Vec<bool>, FE: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    k: usize,
    fcp: &FC,
    Ghost(cp): Ghost<Lang>,
    fev: &FE,
    Ghost(ev): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fcp, s, cp),
        ends_fn_at(fev, s, ev),
    ensures
        is_ends(s@, k as int, markupdecl_gen(cp, ev), r@),
{
    assert(markupdecl_gen(cp, ev) == markupdecl_gen_a(cp, ev, p_attlist_decl()));
    ends_markupdecl_gen_a(s, k, fcp, Ghost(cp), fev, Ghost(ev), &ends_attlist_decl, Ghost(p_attlist_decl()))
}

/// Ends of `int_subset_gen(cp, ev)`.
pub fn ends_int_subset_gen<FC: Fn(&[u32], usize) -> Vec<bool>, FE: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    k: usize,
    fcp: &FC,
    Ghost(cp): Ghost<Lang>,
    fev: &FE,
    Ghost(ev): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fcp, s, cp),
        ends_fn_at(fev, s, ev),
    ensures
        is_ends(s@, k as int, int_subset_gen(cp, ev), r@),
{
    assert(int_subset_gen(cp, ev) == int_subset_gen_a(cp, ev, p_attlist_decl()));
    ends_int_subset_gen_a(s, k, fcp, Ghost(cp), fev, Ghost(ev), &ends_attlist_decl, Ghost(p_attlist_decl()))
}

/// Ends of `doctypedecl_gen(cp)`.
pub fn ends_doctypedecl_gen<FC: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    k: usize,
    fcp: &FC,
    Ghost(cp): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fcp, s, cp),
    ensures
        is_ends(s@, k as int, doctypedecl_gen(cp), r@),
{
    let gcp: Ghost<Lang> = Ghost(cp);
    let isub = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcp, s, gcp@),
        ensures
            is_ends(s@, k as int, int_subset_gen(gcp@, p_entity_value()), r@),
        { ends_int_subset_gen(s, k, fcp, gcp, &ends_entity_value, Ghost(p_entity_value())) };
    let bracket = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcp, s, gcp@),
        ensures
            is_ends(s@, k as int, cat(lit(str("[")), cat(int_subset_gen(gcp@, p_entity_value()), cat(lit(str("]")), opt(p_s())))), r@),
        {
            ends_cat4(
                s,
                k,
                &ends_lit_x5b,
                &isub,
                &ends_lit_x5d,
                &ends_opt_s,
                Ghost(lit(str("["))),
                Ghost(int_subset_gen(gcp@, p_entity_value())),
                Ghost(lit(str("]"))),
                Ghost(opt(p_s())),
            )
         };
    let opt_bracket = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcp, s, gcp@),
        ensures
            is_ends(s@, k as int, opt(cat(lit(str("[")), cat(int_subset_gen(gcp@, p_entity_value()), cat(lit(str("]")), opt(p_s()))))), r@),
        { ends_opt(s, k, &bracket, Ghost(cat(lit(str("[")), cat(int_subset_gen(gcp@, p_entity_value()), cat(lit(str("]")), opt(p_s())))))) };
    ends_cat7(
        s,
        k,
        &ends_lit_doctype,
        &ends_s,
        &ends_name,
        &ends_opt_s_external_id,
        &ends_opt_s,
        &opt_bracket,
        &ends_lit_x3e,
        Ghost(lit(str("<!DOCTYPE"))),
        Ghost(p_s()),
        Ghost(p_name_grammar()),
        Ghost(opt(cat(p_s(), p_external_id()))),
        Ghost(opt(p_s())),
        Ghost(opt(cat(lit(str("[")), cat(int_subset_gen(cp, p_entity_value()), cat(lit(str("]")), opt(p_s())))))),
        Ghost(lit(str(">"))),
    )
}

// --- Checkers -------------------------------------------------------------------------------

/// Executable check for production [29] `markupdecl`.
pub fn is_markupdecl(s: &[u32]) -> (r: bool)
    ensures
        r == p_markupdecl()(s@),
{
    let t = cp_table_full(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_cp(), #[trigger] t@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { copy_ends(&t[k2]) };
    proof {
        lemma_dtd_gen();
    }
    let e = ends_markupdecl_gen(s, 0, &cp, Ghost(p_cp()), &ends_entity_value, Ghost(p_entity_value()));
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e[s.len()]
}

/// Executable check for production [28b] `intSubset`.
pub fn is_int_subset(s: &[u32]) -> (r: bool)
    ensures
        r == p_int_subset()(s@),
{
    let t = cp_table_full(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_cp(), #[trigger] t@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { copy_ends(&t[k2]) };
    proof {
        lemma_dtd_gen();
    }
    let e = ends_int_subset_gen(s, 0, &cp, Ghost(p_cp()), &ends_entity_value, Ghost(p_entity_value()));
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e[s.len()]
}

/// Executable check for the language of WFC PEs in Internal Subset.
pub fn is_pes_in_internal_subset(s: &[u32]) -> (r: bool)
    ensures
        r == wfc_pes_in_internal_subset()(s@),
{
    let t = cp_table_full(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_cp(), #[trigger] t@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { copy_ends(&t[k2]) };
    proof {
        lemma_dtd_gen();
    }
    let e = ends_int_subset_gen(s, 0, &cp, Ghost(p_cp()), &ends_entity_value_without_pe, Ghost(entity_value_without_pe()));
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e[s.len()]
}

/// Executable check for production [28] `doctypedecl`.
pub fn is_doctypedecl(s: &[u32]) -> (r: bool)
    ensures
        r == p_doctypedecl()(s@),
{
    let t = cp_table_full(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_cp(), #[trigger] t@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { copy_ends(&t[k2]) };
    proof {
        lemma_dtd_gen();
    }
    let e = ends_doctypedecl_gen(s, 0, &cp, Ghost(p_cp()));
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e[s.len()]
}

/// Executable check of an internal subset: [28b], then WFC PEs in Internal Subset.
pub fn check_int_subset(s: &[u32]) -> (r: WfResult)
    ensures
        r == spec_int_subset_result(s@),
{
    if !is_int_subset(s) {
        WfResult::NotWellFormed(Rule::P28bIntSubset)
    } else if !is_pes_in_internal_subset(s) {
        WfResult::NotWellFormed(Rule::WfcPEsInInternalSubset)
    } else {
        WfResult::WellFormed
    }
}

} // verus!
