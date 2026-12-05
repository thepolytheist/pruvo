//! Namespaces in XML 1.0 (Third Edition): the productions (decision 0011, point 1).
//!
//! "NS" below is Namespaces in XML 1.0 (Third Edition), W3C Recommendation 8 December 2009. Its
//! productions are named `ns_p_*` to keep them apart from XML 1.0's. The orphaned productions
//! [5] and [6] (NS appendix F) are not encoded, and the restated XML 1.0 productions [12] to
//! [21] are name constraints, not grammars (decision 0011, points 1 and 2).

#[cfg(verus_only)]
use crate::cdata::any_char;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
use vstd::prelude::*;

verus! {

/// Production [4] `NCName`, NS §3.
///
/// `NCName ::= Name - (Char* ':' Char*)`: an XML `Name` without a colon.
pub open spec fn ns_p_nc_name() -> Lang {
    minus(p_name_grammar(), cat(star(class(any_char())), cat(lit(str(":")), star(class(any_char())))))
}

/// Production [3] `DefaultAttName`, NS §3.
///
/// `DefaultAttName ::= 'xmlns'`
pub open spec fn ns_p_default_att_name() -> Lang {
    lit(str("xmlns"))
}

/// Production [2] `PrefixedAttName`, NS §3.
///
/// `PrefixedAttName ::= 'xmlns:' NCName`. Its constraint, Reserved Prefixes and Namespace
/// Names, is stated over the document's tree (decision 0011, point 3).
pub open spec fn ns_p_prefixed_att_name() -> Lang {
    cat(lit(str("xmlns:")), ns_p_nc_name())
}

/// Production [1] `NSAttName`, NS §3.
///
/// `NSAttName ::= PrefixedAttName | DefaultAttName`
pub open spec fn ns_p_ns_att_name() -> Lang {
    alt(ns_p_prefixed_att_name(), ns_p_default_att_name())
}

/// Production [10] `Prefix`, NS §4.
///
/// `Prefix ::= NCName`
pub open spec fn ns_p_prefix() -> Lang {
    ns_p_nc_name()
}

/// Production [11] `LocalPart`, NS §4.
///
/// `LocalPart ::= NCName`
pub open spec fn ns_p_local_part() -> Lang {
    ns_p_nc_name()
}

/// Production [8] `PrefixedName`, NS §4.
///
/// `PrefixedName ::= Prefix ':' LocalPart`
pub open spec fn ns_p_prefixed_name() -> Lang {
    cat(ns_p_prefix(), cat(lit(str(":")), ns_p_local_part()))
}

/// Production [9] `UnprefixedName`, NS §4.
///
/// `UnprefixedName ::= LocalPart`
pub open spec fn ns_p_unprefixed_name() -> Lang {
    ns_p_local_part()
}

/// Production [7] `QName`, NS §4.
///
/// `QName ::= PrefixedName | UnprefixedName`
pub open spec fn ns_p_qname() -> Lang {
    alt(ns_p_prefixed_name(), ns_p_unprefixed_name())
}

/// The parts of the qualified name `q` (NS §4): `Some(p)` and `l` when `q` is a [8]
/// `PrefixedName` with [10] `Prefix` `p` and [11] `LocalPart` `l`; `None` and `l == q` when it
/// is a [9] `UnprefixedName`.
pub open spec fn qname_parts(q: Seq<u32>, p: Option<Seq<u32>>, l: Seq<u32>) -> bool {
    match p {
        Some(p) => ns_p_prefix()(p) && ns_p_local_part()(l) && q == p + str(":") + l,
        None => ns_p_unprefixed_name()(q) && l == q,
    }
}

} // verus!
