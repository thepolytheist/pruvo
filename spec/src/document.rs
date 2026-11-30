//! XML 1.0 (Fifth Edition) §2.1 Well-Formed XML Documents: production [1].
//!
//! The grammar only. Per §2.1, a document is well-formed when it matches [1], meets every
//! well-formedness constraint, and every parsed entity it references, directly or
//! indirectly, is well-formed: for an internal general entity, its replacement text must
//! match [43] `content`. The constraints are specified with the productions they apply to;
//! the verdict that combines them, including the referenced entities, comes with the
//! document and entity layers (plan §4 step 4).

#[cfg(verus_only)]
use crate::element::p_element;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::prolog::{p_misc, p_prolog};
use vstd::prelude::*;

verus! {

/// Production [1] `document`, XML 1.0 (Fifth Edition) §2.1.
///
/// `document ::= prolog element Misc*`
pub open spec fn p_document() -> Lang {
    cat(p_prolog(), cat(p_element(), star(p_misc())))
}

} // verus!
