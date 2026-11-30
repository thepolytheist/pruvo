//! XML 1.0 (Fifth Edition) §4.2 Entity Declarations, including §4.2.2 External Entities.
//!
//! The syntax only. What a declared entity means (its replacement text, whether it is
//! parsed, the constraints on references to it) belongs to the entity layer (plan §4
//! step 4). External entities are out of scope for v1: their declarations are syntax the
//! spec must accept, but a reference to one will be a defined rejection, not a fetch.

#[cfg(verus_only)]
use crate::common::{p_entity_value, p_pubid_literal, p_s, p_system_literal};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
use vstd::prelude::*;

verus! {

/// Production [75] `ExternalID`, XML 1.0 (Fifth Edition) §4.2.2.
///
/// `ExternalID ::= 'SYSTEM' S SystemLiteral | 'PUBLIC' S PubidLiteral S SystemLiteral`
pub open spec fn p_external_id() -> Lang {
    alt(
        cat(lit(str("SYSTEM")), cat(p_s(), p_system_literal())),
        cat(
            lit(str("PUBLIC")),
            cat(p_s(), cat(p_pubid_literal(), cat(p_s(), p_system_literal()))),
        ),
    )
}

/// Production [76] `NDataDecl`, XML 1.0 (Fifth Edition) §4.2.2.
///
/// `NDataDecl ::= S 'NDATA' S Name`
pub open spec fn p_ndata_decl() -> Lang {
    cat(p_s(), cat(lit(str("NDATA")), cat(p_s(), p_name_grammar())))
}

/// Production [73] `EntityDef`, XML 1.0 (Fifth Edition) §4.2.
///
/// `EntityDef ::= EntityValue | (ExternalID NDataDecl?)`
pub open spec fn p_entity_def() -> Lang {
    alt(p_entity_value(), cat(p_external_id(), opt(p_ndata_decl())))
}

/// Production [74] `PEDef`, XML 1.0 (Fifth Edition) §4.2.
///
/// `PEDef ::= EntityValue | ExternalID`
pub open spec fn p_pe_def() -> Lang {
    alt(p_entity_value(), p_external_id())
}

/// Production [71] `GEDecl`, XML 1.0 (Fifth Edition) §4.2.
///
/// `GEDecl ::= '<!ENTITY' S Name S EntityDef S? '>'`
pub open spec fn p_ge_decl() -> Lang {
    cat(
        lit(str("<!ENTITY")),
        cat(
            p_s(),
            cat(
                p_name_grammar(),
                cat(p_s(), cat(p_entity_def(), cat(opt(p_s()), lit(str(">"))))),
            ),
        ),
    )
}

/// Production [72] `PEDecl`, XML 1.0 (Fifth Edition) §4.2.
///
/// `PEDecl ::= '<!ENTITY' S '%' S Name S PEDef S? '>'`
pub open spec fn p_pe_decl() -> Lang {
    cat(
        lit(str("<!ENTITY")),
        cat(
            p_s(),
            cat(
                lit(str("%")),
                cat(
                    p_s(),
                    cat(
                        p_name_grammar(),
                        cat(p_s(), cat(p_pe_def(), cat(opt(p_s()), lit(str(">"))))),
                    ),
                ),
            ),
        ),
    )
}

/// Production [70] `EntityDecl`, XML 1.0 (Fifth Edition) §4.2.
///
/// `EntityDecl ::= GEDecl | PEDecl`
pub open spec fn p_entity_decl() -> Lang {
    alt(p_ge_decl(), p_pe_decl())
}

// --- With the entity value as a parameter ---------------------------------------------------
//
// The same productions with the [9] `EntityValue` they contain as the parameter `ev`, for
// WFC PEs in Internal Subset (`crate::dtd`), which allows entity values without parameter-
// entity references only. With `ev = p_entity_value()` each is the production above
// (`interp::entity_decl::lemma_entity_decl_with`).

/// Production [73] `EntityDef` with its `EntityValue` as the parameter `ev`.
pub open spec fn entity_def_with(ev: Lang) -> Lang {
    alt(ev, cat(p_external_id(), opt(p_ndata_decl())))
}

/// Production [74] `PEDef` with its `EntityValue` as the parameter `ev`.
pub open spec fn pe_def_with(ev: Lang) -> Lang {
    alt(ev, p_external_id())
}

/// Production [71] `GEDecl` with its `EntityValue` as the parameter `ev`.
pub open spec fn ge_decl_with(ev: Lang) -> Lang {
    cat(
        lit(str("<!ENTITY")),
        cat(
            p_s(),
            cat(
                p_name_grammar(),
                cat(p_s(), cat(entity_def_with(ev), cat(opt(p_s()), lit(str(">"))))),
            ),
        ),
    )
}

/// Production [72] `PEDecl` with its `EntityValue` as the parameter `ev`.
pub open spec fn pe_decl_with(ev: Lang) -> Lang {
    cat(
        lit(str("<!ENTITY")),
        cat(
            p_s(),
            cat(
                lit(str("%")),
                cat(
                    p_s(),
                    cat(
                        p_name_grammar(),
                        cat(p_s(), cat(pe_def_with(ev), cat(opt(p_s()), lit(str(">"))))),
                    ),
                ),
            ),
        ),
    )
}

/// Production [70] `EntityDecl` with its `EntityValue` as the parameter `ev`.
pub open spec fn entity_decl_with(ev: Lang) -> Lang {
    alt(ge_decl_with(ev), pe_decl_with(ev))
}

} // verus!
