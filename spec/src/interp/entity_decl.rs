//! Checkers for XML 1.0 (Fifth Edition) §4.2 entity declarations, built with the generic
//! matcher in [`crate::interp::ends`]: each ends function below is its production,
//! transcribed combinator for combinator.

#[cfg(verus_only)]
use crate::common::*;
#[cfg(verus_only)]
use crate::entity_decl::*;
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::common::{
    ends_opt_s, ends_s, w_entity_value, w_opt_s, w_pubid_literal, w_s, w_system_literal,
};
use crate::interp::ends::*;
use crate::interp::names::{ends_name, w_name};
use crate::interp::wends::*;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
use vstd::prelude::*;

verus! {

/// Ends of `'SYSTEM'`.
pub fn w_kw_system(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("SYSTEM")), r@),
{
    let t: &[u32] = &[0x53, 0x59, 0x53, 0x54, 0x45, 0x4D];
    proof {
        reveal_strlit("SYSTEM");
        assert(t@ =~= str("SYSTEM"));
    }
    w_lit(s, k, t)
}

/// Ends of `'PUBLIC'`.
pub fn w_kw_public(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("PUBLIC")), r@),
{
    let t: &[u32] = &[0x50, 0x55, 0x42, 0x4C, 0x49, 0x43];
    proof {
        reveal_strlit("PUBLIC");
        assert(t@ =~= str("PUBLIC"));
    }
    w_lit(s, k, t)
}

/// Ends of `'NDATA'`.
pub fn w_kw_ndata(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("NDATA")), r@),
{
    let t: &[u32] = &[0x4E, 0x44, 0x41, 0x54, 0x41];
    proof {
        reveal_strlit("NDATA");
        assert(t@ =~= str("NDATA"));
    }
    w_lit(s, k, t)
}

/// Ends of `'<!ENTITY'`.
pub fn w_kw_entity(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("<!ENTITY")), r@),
{
    let t: &[u32] = &[0x3C, 0x21, 0x45, 0x4E, 0x54, 0x49, 0x54, 0x59];
    proof {
        reveal_strlit("<!ENTITY");
        assert(t@ =~= str("<!ENTITY"));
    }
    w_lit(s, k, t)
}

/// Ends of `'%'`.
pub fn w_kw_percent(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("%")), r@),
{
    let t: &[u32] = &[0x25];
    proof {
        reveal_strlit("%");
        assert(t@ =~= str("%"));
    }
    w_lit(s, k, t)
}

/// Ends of `'>'`.
pub fn w_kw_gt(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str(">")), r@),
{
    let t: &[u32] = &[0x3E];
    proof {
        reveal_strlit(">");
        assert(t@ =~= str(">"));
    }
    w_lit(s, k, t)
}

/// Ends of `'SYSTEM' S SystemLiteral`.
fn w_external_id_system(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("SYSTEM")), cat(p_s(), p_system_literal())), r@),
{
    w_cat3(s, k, &w_kw_system, &w_s, &w_system_literal, Ghost(lit(str("SYSTEM"))), Ghost(p_s()), Ghost(p_system_literal()))
}

/// Ends of `'PUBLIC' S PubidLiteral S SystemLiteral`.
fn w_external_id_public(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("PUBLIC")), cat(p_s(), cat(p_pubid_literal(), cat(p_s(), p_system_literal())))), r@),
{
    w_cat5(s, k, &w_kw_public, &w_s, &w_pubid_literal, &w_s, &w_system_literal, Ghost(lit(str("PUBLIC"))), Ghost(p_s()), Ghost(p_pubid_literal()), Ghost(p_s()), Ghost(p_system_literal()))
}

/// Ends of [75] `ExternalID`.
pub fn w_external_id(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_external_id(), r@),
{
    w_alt(s, k, &w_external_id_system, &w_external_id_public, Ghost(cat(lit(str("SYSTEM")), cat(p_s(), p_system_literal()))), Ghost(cat(lit(str("PUBLIC")), cat(p_s(), cat(p_pubid_literal(), cat(p_s(), p_system_literal()))))))
}

/// Executable check for production [75] `ExternalID`.
pub fn is_external_id(s: &[u32]) -> (r: bool)
    ensures
        r == p_external_id()(s@),
{
    matches(s, &ends_external_id, Ghost(p_external_id()))
}

/// Ends of [76] `NDataDecl`.
pub fn w_ndata_decl(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_ndata_decl(), r@),
{
    w_cat4(s, k, &w_s, &w_kw_ndata, &w_s, &w_name, Ghost(p_s()), Ghost(lit(str("NDATA"))), Ghost(p_s()), Ghost(p_name_grammar()))
}

/// Executable check for production [76] `NDataDecl`.
pub fn is_ndata_decl(s: &[u32]) -> (r: bool)
    ensures
        r == p_ndata_decl()(s@),
{
    matches(s, &ends_ndata_decl, Ghost(p_ndata_decl()))
}

/// Ends of `NDataDecl?`.
fn w_opt_ndata_decl(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, opt(p_ndata_decl()), r@),
{
    w_opt(s, k, &w_ndata_decl, Ghost(p_ndata_decl()))
}

/// Ends of `ExternalID NDataDecl?`.
fn w_external_id_ndata(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(p_external_id(), opt(p_ndata_decl())), r@),
{
    w_cat(s, k, &w_external_id, &w_opt_ndata_decl, Ghost(p_external_id()), Ghost(opt(p_ndata_decl())))
}

/// Ends of [73] `EntityDef`.
pub fn w_entity_def(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_entity_def(), r@),
{
    w_alt(s, k, &w_entity_value, &w_external_id_ndata, Ghost(p_entity_value()), Ghost(cat(p_external_id(), opt(p_ndata_decl()))))
}

/// Executable check for production [73] `EntityDef`.
pub fn is_entity_def(s: &[u32]) -> (r: bool)
    ensures
        r == p_entity_def()(s@),
{
    matches(s, &ends_entity_def, Ghost(p_entity_def()))
}

/// Ends of [74] `PEDef`.
pub fn w_pe_def(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_pe_def(), r@),
{
    w_alt(s, k, &w_entity_value, &w_external_id, Ghost(p_entity_value()), Ghost(p_external_id()))
}

/// Executable check for production [74] `PEDef`.
pub fn is_pe_def(s: &[u32]) -> (r: bool)
    ensures
        r == p_pe_def()(s@),
{
    matches(s, &ends_pe_def, Ghost(p_pe_def()))
}

/// Ends of [71] `GEDecl`.
pub fn w_ge_decl(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_ge_decl(), r@),
{
    w_cat7(s, k, &w_kw_entity, &w_s, &w_name, &w_s, &w_entity_def, &w_opt_s, &w_kw_gt, Ghost(lit(str("<!ENTITY"))), Ghost(p_s()), Ghost(p_name_grammar()), Ghost(p_s()), Ghost(p_entity_def()), Ghost(opt(p_s())), Ghost(lit(str(">"))))
}

/// Executable check for production [71] `GEDecl`.
pub fn is_ge_decl(s: &[u32]) -> (r: bool)
    ensures
        r == p_ge_decl()(s@),
{
    matches(s, &ends_ge_decl, Ghost(p_ge_decl()))
}

/// Ends of [72] `PEDecl`.
pub fn w_pe_decl(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_pe_decl(), r@),
{
    w_cat9(s, k, &w_kw_entity, &w_s, &w_kw_percent, &w_s, &w_name, &w_s, &w_pe_def, &w_opt_s, &w_kw_gt, Ghost(lit(str("<!ENTITY"))), Ghost(p_s()), Ghost(lit(str("%"))), Ghost(p_s()), Ghost(p_name_grammar()), Ghost(p_s()), Ghost(p_pe_def()), Ghost(opt(p_s())), Ghost(lit(str(">"))))
}

/// Executable check for production [72] `PEDecl`.
pub fn is_pe_decl(s: &[u32]) -> (r: bool)
    ensures
        r == p_pe_decl()(s@),
{
    matches(s, &ends_pe_decl, Ghost(p_pe_decl()))
}

/// Ends of [70] `EntityDecl`.
pub fn w_entity_decl(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_entity_decl(), r@),
{
    w_alt(s, k, &w_ge_decl, &w_pe_decl, Ghost(p_ge_decl()), Ghost(p_pe_decl()))
}

/// Executable check for production [70] `EntityDecl`.
pub fn is_entity_decl(s: &[u32]) -> (r: bool)
    ensures
        r == p_entity_decl()(s@),
{
    matches(s, &ends_entity_decl, Ghost(p_entity_decl()))
}

// --- With the entity value as an operand ----------------------------------------------------

/// The productions with an `ev` parameter are the productions themselves when `ev` is [9].
pub proof fn lemma_entity_decl_with()
    ensures
        entity_def_with(p_entity_value()) == p_entity_def(),
        pe_def_with(p_entity_value()) == p_pe_def(),
        ge_decl_with(p_entity_value()) == p_ge_decl(),
        pe_decl_with(p_entity_value()) == p_pe_decl(),
        entity_decl_with(p_entity_value()) == p_entity_decl(),
{
}

/// Ends of [70] with its `EntityValue` decided by `fev`.
pub fn w_entity_decl_with<F: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    k: usize,
    fev: &F,
    Ghost(ev): Ghost<Lang>,
) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(fev, s, ev),
    ensures
        r.wf(),
        is_ends(s@, k as int, entity_decl_with(ev), r@),
{
    let gev: Ghost<Lang> = Ghost(ev);
    let def = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fev, s, gev@),
        ensures
            r.wf(),
            is_ends(s@, k as int, entity_def_with(gev@), r@),
        { w_alt(s, k, fev, &w_external_id_ndata, gev, Ghost(cat(p_external_id(), opt(p_ndata_decl())))) };
    let pedef = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fev, s, gev@),
        ensures
            r.wf(),
            is_ends(s@, k as int, pe_def_with(gev@), r@),
        { w_alt(s, k, fev, &w_external_id, gev, Ghost(p_external_id())) };
    let ge = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fev, s, gev@),
        ensures
            r.wf(),
            is_ends(s@, k as int, ge_decl_with(gev@), r@),
        {
            w_cat7(
                s,
                k,
                &w_kw_entity,
                &w_s,
                &w_name,
                &w_s,
                &def,
                &w_opt_s,
                &w_kw_gt,
                Ghost(lit(str("<!ENTITY"))),
                Ghost(p_s()),
                Ghost(p_name_grammar()),
                Ghost(p_s()),
                Ghost(entity_def_with(gev@)),
                Ghost(opt(p_s())),
                Ghost(lit(str(">"))),
            )
         };
    let pe = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fev, s, gev@),
        ensures
            r.wf(),
            is_ends(s@, k as int, pe_decl_with(gev@), r@),
        {
            w_cat9(
                s,
                k,
                &w_kw_entity,
                &w_s,
                &w_kw_percent,
                &w_s,
                &w_name,
                &w_s,
                &pedef,
                &w_opt_s,
                &w_kw_gt,
                Ghost(lit(str("<!ENTITY"))),
                Ghost(p_s()),
                Ghost(lit(str("%"))),
                Ghost(p_s()),
                Ghost(p_name_grammar()),
                Ghost(p_s()),
                Ghost(pe_def_with(gev@)),
                Ghost(opt(p_s())),
                Ghost(lit(str(">"))),
            )
         };
    w_alt(s, k, &ge, &pe, Ghost(ge_decl_with(ev)), Ghost(pe_decl_with(ev)))
}

/// Dense ends of `lit(str("SYSTEM"))`, for callers not yet migrated (decision 0015).
pub fn ends_kw_system(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("SYSTEM")), r@),
{
    dense_of_fn(s, k, &w_kw_system, Ghost(lit(str("SYSTEM"))))
}

/// Dense ends of `lit(str("PUBLIC"))`, for callers not yet migrated (decision 0015).
pub fn ends_kw_public(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("PUBLIC")), r@),
{
    dense_of_fn(s, k, &w_kw_public, Ghost(lit(str("PUBLIC"))))
}

/// Dense ends of `lit(str("NDATA"))`, for callers not yet migrated (decision 0015).
pub fn ends_kw_ndata(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("NDATA")), r@),
{
    dense_of_fn(s, k, &w_kw_ndata, Ghost(lit(str("NDATA"))))
}

/// Dense ends of `lit(str("<!ENTITY"))`, for callers not yet migrated (decision 0015).
pub fn ends_kw_entity(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("<!ENTITY")), r@),
{
    dense_of_fn(s, k, &w_kw_entity, Ghost(lit(str("<!ENTITY"))))
}

/// Dense ends of `lit(str("%"))`, for callers not yet migrated (decision 0015).
pub fn ends_kw_percent(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("%")), r@),
{
    dense_of_fn(s, k, &w_kw_percent, Ghost(lit(str("%"))))
}

/// Dense ends of `lit(str(">"))`, for callers not yet migrated (decision 0015).
pub fn ends_kw_gt(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str(">")), r@),
{
    dense_of_fn(s, k, &w_kw_gt, Ghost(lit(str(">"))))
}

/// Dense ends of `p_external_id()`, for callers not yet migrated (decision 0015).
pub fn ends_external_id(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_external_id(), r@),
{
    dense_of_fn(s, k, &w_external_id, Ghost(p_external_id()))
}

/// Dense ends of `p_ndata_decl()`, for callers not yet migrated (decision 0015).
pub fn ends_ndata_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_ndata_decl(), r@),
{
    dense_of_fn(s, k, &w_ndata_decl, Ghost(p_ndata_decl()))
}

/// Dense ends of `p_entity_def()`, for callers not yet migrated (decision 0015).
pub fn ends_entity_def(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_entity_def(), r@),
{
    dense_of_fn(s, k, &w_entity_def, Ghost(p_entity_def()))
}

/// Dense ends of `p_pe_def()`, for callers not yet migrated (decision 0015).
pub fn ends_pe_def(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_pe_def(), r@),
{
    dense_of_fn(s, k, &w_pe_def, Ghost(p_pe_def()))
}

/// Dense ends of `p_ge_decl()`, for callers not yet migrated (decision 0015).
pub fn ends_ge_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_ge_decl(), r@),
{
    dense_of_fn(s, k, &w_ge_decl, Ghost(p_ge_decl()))
}

/// Dense ends of `p_pe_decl()`, for callers not yet migrated (decision 0015).
pub fn ends_pe_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_pe_decl(), r@),
{
    dense_of_fn(s, k, &w_pe_decl, Ghost(p_pe_decl()))
}

/// Dense ends of `p_entity_decl()`, for callers not yet migrated (decision 0015).
pub fn ends_entity_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_entity_decl(), r@),
{
    dense_of_fn(s, k, &w_entity_decl, Ghost(p_entity_decl()))
}

/// Dense ends of `ExternalID NDataDecl?`, for the dense `ends_entity_decl_with`.
fn ends_external_id_ndata(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_external_id(), opt(p_ndata_decl())), r@),
{
    dense_of_fn(s, k, &w_external_id_ndata, Ghost(cat(p_external_id(), opt(p_ndata_decl()))))
}

/// Ends of [70] with its `EntityValue` decided by `fev`.
pub fn ends_entity_decl_with<F: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    k: usize,
    fev: &F,
    Ghost(ev): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fev, s, ev),
    ensures
        is_ends(s@, k as int, entity_decl_with(ev), r@),
{
    let gev: Ghost<Lang> = Ghost(ev);
    let def = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fev, s, gev@),
        ensures
            is_ends(s@, k as int, entity_def_with(gev@), r@),
        { ends_alt(s, k, fev, &ends_external_id_ndata, gev, Ghost(cat(p_external_id(), opt(p_ndata_decl())))) };
    let pedef = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fev, s, gev@),
        ensures
            is_ends(s@, k as int, pe_def_with(gev@), r@),
        { ends_alt(s, k, fev, &ends_external_id, gev, Ghost(p_external_id())) };
    let ge = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fev, s, gev@),
        ensures
            is_ends(s@, k as int, ge_decl_with(gev@), r@),
        {
            ends_cat7(
                s,
                k,
                &ends_kw_entity,
                &ends_s,
                &ends_name,
                &ends_s,
                &def,
                &ends_opt_s,
                &ends_kw_gt,
                Ghost(lit(str("<!ENTITY"))),
                Ghost(p_s()),
                Ghost(p_name_grammar()),
                Ghost(p_s()),
                Ghost(entity_def_with(gev@)),
                Ghost(opt(p_s())),
                Ghost(lit(str(">"))),
            )
         };
    let pe = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fev, s, gev@),
        ensures
            is_ends(s@, k as int, pe_decl_with(gev@), r@),
        {
            ends_cat9(
                s,
                k,
                &ends_kw_entity,
                &ends_s,
                &ends_kw_percent,
                &ends_s,
                &ends_name,
                &ends_s,
                &pedef,
                &ends_opt_s,
                &ends_kw_gt,
                Ghost(lit(str("<!ENTITY"))),
                Ghost(p_s()),
                Ghost(lit(str("%"))),
                Ghost(p_s()),
                Ghost(p_name_grammar()),
                Ghost(p_s()),
                Ghost(pe_def_with(gev@)),
                Ghost(opt(p_s())),
                Ghost(lit(str(">"))),
            )
         };
    ends_alt(s, k, &ge, &pe, Ghost(ge_decl_with(ev)), Ghost(pe_decl_with(ev)))
}


} // verus!
