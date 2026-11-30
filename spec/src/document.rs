//! XML 1.0 (Fifth Edition) §2.1 Well-Formed XML Documents: production [1].
//!
//! The grammar only. A document is well-formed when it matches [1] and meets every
//! well-formedness constraint (§2.1); the constraints are specified with the productions
//! they apply to, and the verdict that combines them comes with the document layer.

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
