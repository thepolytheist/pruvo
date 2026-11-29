//! XML 1.0 (Fifth Edition) §2.7 CDATA Sections.

#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::grammar::*;
use vstd::prelude::*;

verus! {

/// `Char` as a character class.
pub open spec fn any_char() -> spec_fn(u32) -> bool {
    |c: u32| p_char(c)
}

/// Production [19] `CDStart`, XML 1.0 (Fifth Edition) §2.7.
///
/// `CDStart ::= '<![CDATA['`
pub open spec fn p_cd_start() -> Lang {
    lit(str("<![CDATA["))
}

/// Production [20] `CData`, XML 1.0 (Fifth Edition) §2.7.
///
/// `CData ::= (Char* - (Char* ']]>' Char*))`
pub open spec fn p_cdata() -> Lang {
    minus(
        star(class(any_char())),
        cat(star(class(any_char())), cat(lit(str("]]>")), star(class(any_char())))),
    )
}

/// Production [21] `CDEnd`, XML 1.0 (Fifth Edition) §2.7.
///
/// `CDEnd ::= ']]>'`
pub open spec fn p_cd_end() -> Lang {
    lit(str("]]>"))
}

/// Production [18] `CDSect`, XML 1.0 (Fifth Edition) §2.7.
///
/// `CDSect ::= CDStart CData CDEnd`
pub open spec fn p_cd_sect() -> Lang {
    cat(p_cd_start(), cat(p_cdata(), p_cd_end()))
}

} // verus!
