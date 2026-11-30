//! XML 1.0 (Fifth Edition) §2.8: the document type declaration, productions [28]–[29], and
//! WFC PEs in Internal Subset.
//!
//! [30] `extSubset` and [31] `extSubsetDecl` (the external subset) are out of scope for v1.
//! A [28] `doctypedecl` may still name one with an `ExternalID`; that it is never read is a
//! matter for the document layer, not for the syntax.

#[cfg(verus_only)]
use crate::attlist::p_attlist_decl;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::{entity_value_char_dquote, entity_value_char_squote, p_s};
#[cfg(verus_only)]
use crate::element_decl::p_element_decl;
#[cfg(verus_only)]
use crate::entity_decl::{entity_decl_with, p_entity_decl, p_external_id};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::notation::p_notation_decl;
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::references::{p_pe_reference, p_reference};
#[cfg(verus_only)]
use crate::rules::{Rule, WfResult};
use vstd::prelude::*;

verus! {

/// Production [28a] `DeclSep`, XML 1.0 (Fifth Edition) §2.8.
///
/// `DeclSep ::= PEReference | S`
pub open spec fn p_decl_sep() -> Lang {
    alt(p_pe_reference(), p_s())
}

/// Production [29] `markupdecl`, XML 1.0 (Fifth Edition) §2.8.
///
/// `markupdecl ::= elementdecl | AttlistDecl | EntityDecl | NotationDecl | PI | Comment`
pub open spec fn p_markupdecl() -> Lang {
    alt(
        p_element_decl(),
        alt(p_attlist_decl(), alt(p_entity_decl(), alt(p_notation_decl(), alt(p_pi(), p_comment())))),
    )
}

/// Production [28b] `intSubset`, XML 1.0 (Fifth Edition) §2.8.
///
/// `intSubset ::= (markupdecl | DeclSep)*`
pub open spec fn p_int_subset() -> Lang {
    star(alt(p_markupdecl(), p_decl_sep()))
}

/// Production [28] `doctypedecl`, XML 1.0 (Fifth Edition) §2.8.
///
/// `doctypedecl ::= '<!DOCTYPE' S Name (S ExternalID)? S? ('[' intSubset ']' S?)? '>'`
pub open spec fn p_doctypedecl() -> Lang {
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
                            opt(cat(lit(str("[")), cat(p_int_subset(), cat(lit(str("]")), opt(p_s()))))),
                            lit(str(">")),
                        ),
                    ),
                ),
            ),
        ),
    )
}

// --- WFC: PEs in Internal Subset --------------------------------------------------------------

/// Production [9] `EntityValue` without its `PEReference` alternative:
/// `'"' ([^%&"] | Reference)* '"' | "'" ([^%&'] | Reference)* "'"`.
pub open spec fn entity_value_without_pe() -> Lang {
    alt(
        cat(
            lit(str("\"")),
            cat(star(alt(class(entity_value_char_dquote()), p_reference())), lit(str("\""))),
        ),
        cat(
            lit(str("'")),
            cat(star(alt(class(entity_value_char_squote()), p_reference())), lit(str("'"))),
        ),
    )
}

/// Production [29] `markupdecl` with every [9] `EntityValue` in it free of [69]
/// `PEReference`.
pub open spec fn markupdecl_without_pe() -> Lang {
    alt(
        p_element_decl(),
        alt(
            p_attlist_decl(),
            alt(
                entity_decl_with(entity_value_without_pe()),
                alt(p_notation_decl(), alt(p_pi(), p_comment())),
            ),
        ),
    )
}

/// Well-formedness constraint: PEs in Internal Subset, XML 1.0 (Fifth Edition) §2.8:
/// parameter-entity references must not occur within markup declarations in the internal
/// subset, only where markup declarations can occur.
///
/// In the grammar, a [69] `PEReference` can occur within a markup declaration only inside a
/// [9] `EntityValue`; everywhere else in a declaration (comments, PIs, other literals) `%`
/// is data. So an internal subset satisfies the constraint when it matches [28b] with every
/// `EntityValue` free of `PEReference`, while `PEReference`s as [28a] `DeclSep` stay allowed.
pub open spec fn wfc_pes_in_internal_subset() -> Lang {
    star(alt(markupdecl_without_pe(), p_decl_sep()))
}

/// The spec's verdict on an internal subset: grammar first, then the constraint.
pub open spec fn spec_int_subset_result(s: Seq<u32>) -> WfResult {
    if !p_int_subset()(s) {
        WfResult::NotWellFormed(Rule::P28bIntSubset)
    } else if !wfc_pes_in_internal_subset()(s) {
        WfResult::NotWellFormed(Rule::WfcPEsInInternalSubset)
    } else {
        WfResult::WellFormed
    }
}

} // verus!
