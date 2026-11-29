//! XML 1.0 (Fifth Edition) §2.6 Processing Instructions.

#[cfg(verus_only)]
use crate::cdata::any_char;
#[cfg(verus_only)]
use crate::common::p_s;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
use vstd::prelude::*;

verus! {

/// `('X' | 'x') ('M' | 'm') ('L' | 'l')`: the reserved target `xml` in any letter case.
pub open spec fn xml_any_case() -> Lang {
    cat(
        alt(lit(str("X")), lit(str("x"))),
        cat(alt(lit(str("M")), lit(str("m"))), alt(lit(str("L")), lit(str("l")))),
    )
}

/// Production [17] `PITarget`, XML 1.0 (Fifth Edition) §2.6.
///
/// `PITarget ::= Name - (('X' | 'x') ('M' | 'm') ('L' | 'l'))`
pub open spec fn p_pi_target() -> Lang {
    minus(p_name_grammar(), xml_any_case())
}

/// The content part of production [16]: `Char* - (Char* '?>' Char*)`.
pub open spec fn pi_content() -> Lang {
    minus(
        star(class(any_char())),
        cat(star(class(any_char())), cat(lit(str("?>")), star(class(any_char())))),
    )
}

/// Production [16] `PI`, XML 1.0 (Fifth Edition) §2.6.
///
/// `PI ::= '<?' PITarget (S (Char* - (Char* '?>' Char*)))? '?>'`
///
/// Concatenation is associative, so the grouping below (target and optional content
/// together, between the delimiters) matches the same strings as any other grouping.
pub open spec fn p_pi() -> Lang {
    cat(lit(str("<?")), cat(cat(p_pi_target(), opt(cat(p_s(), pi_content()))), lit(str("?>"))))
}

} // verus!
