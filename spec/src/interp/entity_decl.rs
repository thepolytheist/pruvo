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
    ends_entity_value, ends_opt_s, ends_pubid_literal, ends_s, ends_system_literal,
};
use crate::interp::ends::*;
use crate::interp::names::ends_name;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
use vstd::prelude::*;

verus! {

/// Ends of `'SYSTEM'`.
pub fn ends_kw_system(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("SYSTEM")), r@),
{
    let t: &[u32] = &[0x53, 0x59, 0x53, 0x54, 0x45, 0x4D];
    proof {
        reveal_strlit("SYSTEM");
        assert(t@ =~= str("SYSTEM"));
    }
    ends_lit(s, k, t)
}

/// Ends of `'PUBLIC'`.
pub fn ends_kw_public(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("PUBLIC")), r@),
{
    let t: &[u32] = &[0x50, 0x55, 0x42, 0x4C, 0x49, 0x43];
    proof {
        reveal_strlit("PUBLIC");
        assert(t@ =~= str("PUBLIC"));
    }
    ends_lit(s, k, t)
}

/// Ends of `'NDATA'`.
pub fn ends_kw_ndata(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("NDATA")), r@),
{
    let t: &[u32] = &[0x4E, 0x44, 0x41, 0x54, 0x41];
    proof {
        reveal_strlit("NDATA");
        assert(t@ =~= str("NDATA"));
    }
    ends_lit(s, k, t)
}

/// Ends of `'<!ENTITY'`.
pub fn ends_kw_entity(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("<!ENTITY")), r@),
{
    let t: &[u32] = &[0x3C, 0x21, 0x45, 0x4E, 0x54, 0x49, 0x54, 0x59];
    proof {
        reveal_strlit("<!ENTITY");
        assert(t@ =~= str("<!ENTITY"));
    }
    ends_lit(s, k, t)
}

/// Ends of `'%'`.
pub fn ends_kw_percent(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("%")), r@),
{
    let t: &[u32] = &[0x25];
    proof {
        reveal_strlit("%");
        assert(t@ =~= str("%"));
    }
    ends_lit(s, k, t)
}

/// Ends of `'>'`.
pub fn ends_kw_gt(s: &[u32], k: usize) -> (r: Vec<bool>)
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

/// Ends of `'SYSTEM' S SystemLiteral`.
fn ends_external_id_system(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(lit(str("SYSTEM")), cat(p_s(), p_system_literal())), r@),
{
    ends_cat3(s, k, &ends_kw_system, &ends_s, &ends_system_literal, Ghost(lit(str("SYSTEM"))), Ghost(p_s()), Ghost(p_system_literal()))
}

/// Ends of `'PUBLIC' S PubidLiteral S SystemLiteral`.
fn ends_external_id_public(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(lit(str("PUBLIC")), cat(p_s(), cat(p_pubid_literal(), cat(p_s(), p_system_literal())))), r@),
{
    ends_cat5(s, k, &ends_kw_public, &ends_s, &ends_pubid_literal, &ends_s, &ends_system_literal, Ghost(lit(str("PUBLIC"))), Ghost(p_s()), Ghost(p_pubid_literal()), Ghost(p_s()), Ghost(p_system_literal()))
}

/// Ends of [75] `ExternalID`.
pub fn ends_external_id(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_external_id(), r@),
{
    ends_alt(s, k, &ends_external_id_system, &ends_external_id_public, Ghost(cat(lit(str("SYSTEM")), cat(p_s(), p_system_literal()))), Ghost(cat(lit(str("PUBLIC")), cat(p_s(), cat(p_pubid_literal(), cat(p_s(), p_system_literal()))))))
}

/// Executable check for production [75] `ExternalID`.
pub fn is_external_id(s: &[u32]) -> (r: bool)
    ensures
        r == p_external_id()(s@),
{
    matches(s, &ends_external_id, Ghost(p_external_id()))
}

/// Ends of [76] `NDataDecl`.
pub fn ends_ndata_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_ndata_decl(), r@),
{
    ends_cat4(s, k, &ends_s, &ends_kw_ndata, &ends_s, &ends_name, Ghost(p_s()), Ghost(lit(str("NDATA"))), Ghost(p_s()), Ghost(p_name_grammar()))
}

/// Executable check for production [76] `NDataDecl`.
pub fn is_ndata_decl(s: &[u32]) -> (r: bool)
    ensures
        r == p_ndata_decl()(s@),
{
    matches(s, &ends_ndata_decl, Ghost(p_ndata_decl()))
}

/// Ends of `NDataDecl?`.
fn ends_opt_ndata_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, opt(p_ndata_decl()), r@),
{
    ends_opt(s, k, &ends_ndata_decl, Ghost(p_ndata_decl()))
}

/// Ends of `ExternalID NDataDecl?`.
fn ends_external_id_ndata(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_external_id(), opt(p_ndata_decl())), r@),
{
    ends_cat(s, k, &ends_external_id, &ends_opt_ndata_decl, Ghost(p_external_id()), Ghost(opt(p_ndata_decl())))
}

/// Ends of [73] `EntityDef`.
pub fn ends_entity_def(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_entity_def(), r@),
{
    ends_alt(s, k, &ends_entity_value, &ends_external_id_ndata, Ghost(p_entity_value()), Ghost(cat(p_external_id(), opt(p_ndata_decl()))))
}

/// Executable check for production [73] `EntityDef`.
pub fn is_entity_def(s: &[u32]) -> (r: bool)
    ensures
        r == p_entity_def()(s@),
{
    matches(s, &ends_entity_def, Ghost(p_entity_def()))
}

/// Ends of [74] `PEDef`.
pub fn ends_pe_def(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_pe_def(), r@),
{
    ends_alt(s, k, &ends_entity_value, &ends_external_id, Ghost(p_entity_value()), Ghost(p_external_id()))
}

/// Executable check for production [74] `PEDef`.
pub fn is_pe_def(s: &[u32]) -> (r: bool)
    ensures
        r == p_pe_def()(s@),
{
    matches(s, &ends_pe_def, Ghost(p_pe_def()))
}

/// Ends of [71] `GEDecl`.
pub fn ends_ge_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_ge_decl(), r@),
{
    ends_cat7(s, k, &ends_kw_entity, &ends_s, &ends_name, &ends_s, &ends_entity_def, &ends_opt_s, &ends_kw_gt, Ghost(lit(str("<!ENTITY"))), Ghost(p_s()), Ghost(p_name_grammar()), Ghost(p_s()), Ghost(p_entity_def()), Ghost(opt(p_s())), Ghost(lit(str(">"))))
}

/// Executable check for production [71] `GEDecl`.
pub fn is_ge_decl(s: &[u32]) -> (r: bool)
    ensures
        r == p_ge_decl()(s@),
{
    matches(s, &ends_ge_decl, Ghost(p_ge_decl()))
}

/// Ends of [72] `PEDecl`.
pub fn ends_pe_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_pe_decl(), r@),
{
    ends_cat9(s, k, &ends_kw_entity, &ends_s, &ends_kw_percent, &ends_s, &ends_name, &ends_s, &ends_pe_def, &ends_opt_s, &ends_kw_gt, Ghost(lit(str("<!ENTITY"))), Ghost(p_s()), Ghost(lit(str("%"))), Ghost(p_s()), Ghost(p_name_grammar()), Ghost(p_s()), Ghost(p_pe_def()), Ghost(opt(p_s())), Ghost(lit(str(">"))))
}

/// Executable check for production [72] `PEDecl`.
pub fn is_pe_decl(s: &[u32]) -> (r: bool)
    ensures
        r == p_pe_decl()(s@),
{
    matches(s, &ends_pe_decl, Ghost(p_pe_decl()))
}

/// Ends of [70] `EntityDecl`.
pub fn ends_entity_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_entity_decl(), r@),
{
    ends_alt(s, k, &ends_ge_decl, &ends_pe_decl, Ghost(p_ge_decl()), Ghost(p_pe_decl()))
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
