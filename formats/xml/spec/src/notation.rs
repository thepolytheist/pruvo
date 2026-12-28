//! XML 1.0 (Fifth Edition) §4.7 Notation Declarations.

#[cfg(verus_only)]
use crate::common::{p_pubid_literal, p_s};
#[cfg(verus_only)]
use crate::entity_decl::p_external_id;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
use vstd::prelude::*;

verus! {

/// Production [83] `PublicID`, XML 1.0 (Fifth Edition) §4.7.
///
/// `PublicID ::= 'PUBLIC' S PubidLiteral`
pub open spec fn p_public_id() -> Lang {
    cat(lit(str("PUBLIC")), cat(p_s(), p_pubid_literal()))
}

/// Production [82] `NotationDecl`, XML 1.0 (Fifth Edition) §4.7.
///
/// `NotationDecl ::= '<!NOTATION' S Name S (ExternalID | PublicID) S? '>'`
pub open spec fn p_notation_decl() -> Lang {
    cat(
        lit(str("<!NOTATION")),
        cat(
            p_s(),
            cat(
                p_name_grammar(),
                cat(
                    p_s(),
                    cat(alt(p_external_id(), p_public_id()), cat(opt(p_s()), lit(str(">")))),
                ),
            ),
        ),
    )
}

} // verus!
