//! XML 1.0 (Fifth Edition) §2.8 Prolog and Document Type Declaration, plus [32] `SDDecl`
//! from §2.9 Standalone Document Declaration. The document type declaration itself, [28]
//! and the productions inside it, is in [`crate::dtd`].

#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::p_s;
#[cfg(verus_only)]
use crate::dtd::p_doctypedecl;
#[cfg(verus_only)]
use crate::encoding::p_encoding_decl;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::pi::p_pi;
use vstd::prelude::*;

verus! {

pub const ONE: u32 = 0x31; // '1'
pub const DOT: u32 = 0x2E; // '.'
pub const DIGIT_0: u32 = 0x30; // '0'
pub const DIGIT_9: u32 = 0x39; // '9'

/// Production [26] `VersionNum`, XML 1.0 (Fifth Edition) §2.8.
///
/// `VersionNum ::= '1.' [0-9]+`
pub open spec fn p_version_num(s: Seq<u32>) -> bool {
    s.len() >= 3 && s[0] == ONE && s[1] == DOT
        && forall|i: int| 2 <= i < s.len() ==> DIGIT_0 <= #[trigger] s[i] && s[i] <= DIGIT_9
}


/// `[0-9]`.
pub open spec fn digit() -> spec_fn(u32) -> bool {
    |c: u32| DIGIT_0 <= c && c <= DIGIT_9
}

/// Production [26] `VersionNum` transcribed with the grammar combinators. Proven equal to
/// `p_version_num` (`interp::prolog::lemma_version_num_grammar`).
///
/// `VersionNum ::= '1.' [0-9]+`
pub open spec fn p_version_num_grammar() -> Lang {
    cat(lit(str("1.")), plus(class(digit())))
}


/// Production [25] `Eq`, XML 1.0 (Fifth Edition) §2.8.
///
/// `Eq ::= S? '=' S?`
pub open spec fn p_eq() -> Lang {
    cat(opt(p_s()), cat(lit(str("=")), opt(p_s())))
}

/// Production [24] `VersionInfo`, XML 1.0 (Fifth Edition) §2.8.
///
/// `VersionInfo ::= S 'version' Eq ("'" VersionNum "'" | '"' VersionNum '"')`
pub open spec fn p_version_info() -> Lang {
    cat(
        p_s(),
        cat(
            lit(str("version")),
            cat(
                p_eq(),
                alt(
                    cat(lit(str("'")), cat(p_version_num_grammar(), lit(str("'")))),
                    cat(lit(str("\"")), cat(p_version_num_grammar(), lit(str("\"")))),
                ),
            ),
        ),
    )
}

/// `'yes' | 'no'`, the values of production [32] `SDDecl`, XML 1.0 (Fifth Edition) §2.9.
pub open spec fn yes_no() -> Lang {
    alt(lit(str("yes")), lit(str("no")))
}

/// Production [32] `SDDecl`, XML 1.0 (Fifth Edition) §2.9. It appears in [23] `XMLDecl`
/// (§2.8).
///
/// `SDDecl ::= S 'standalone' Eq (("'" ('yes' | 'no') "'") | ('"' ('yes' | 'no') '"'))`
pub open spec fn p_sd_decl() -> Lang {
    cat(
        p_s(),
        cat(
            lit(str("standalone")),
            cat(
                p_eq(),
                alt(
                    cat(lit(str("'")), cat(yes_no(), lit(str("'")))),
                    cat(lit(str("\"")), cat(yes_no(), lit(str("\"")))),
                ),
            ),
        ),
    )
}

/// Production [23] `XMLDecl`, XML 1.0 (Fifth Edition) §2.8.
///
/// `XMLDecl ::= '<?xml' VersionInfo EncodingDecl? SDDecl? S? '?>'`
pub open spec fn p_xml_decl() -> Lang {
    cat(
        lit(str("<?xml")),
        cat(
            p_version_info(),
            cat(opt(p_encoding_decl()), cat(opt(p_sd_decl()), cat(opt(p_s()), lit(str("?>"))))),
        ),
    )
}

/// Production [27] `Misc`, XML 1.0 (Fifth Edition) §2.8.
///
/// `Misc ::= Comment | PI | S`
pub open spec fn p_misc() -> Lang {
    alt(p_comment(), alt(p_pi(), p_s()))
}

/// Production [22] `prolog`, XML 1.0 (Fifth Edition) §2.8.
///
/// `prolog ::= XMLDecl? Misc* (doctypedecl Misc*)?`
pub open spec fn p_prolog() -> Lang {
    cat(opt(p_xml_decl()), cat(star(p_misc()), opt(cat(p_doctypedecl(), star(p_misc())))))
}

} // verus!
