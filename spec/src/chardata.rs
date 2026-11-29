//! XML 1.0 (Fifth Edition) §2.4 Character Data and Markup.

#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::grammar::*;
use vstd::prelude::*;

verus! {

/// `[^<&]`: any `Char` except `<` and `&` (§6).
pub open spec fn not_lt_amp() -> spec_fn(u32) -> bool {
    |c: u32| p_char(c) && c != 0x3C && c != 0x26
}

/// Production [14] `CharData`, XML 1.0 (Fifth Edition) §2.4.
///
/// `CharData ::= [^<&]* - ([^<&]* ']]>' [^<&]*)`
pub open spec fn p_char_data() -> Lang {
    minus(
        star(class(not_lt_amp())),
        cat(star(class(not_lt_amp())), cat(lit(str("]]>")), star(class(not_lt_amp())))),
    )
}

} // verus!
