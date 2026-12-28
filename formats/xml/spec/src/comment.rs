//! XML 1.0 (Fifth Edition) §2.5 Comments.

#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::grammar::*;
use vstd::prelude::*;

verus! {

/// `Char - '-'`: any `Char` except `-`.
pub open spec fn char_not_dash() -> spec_fn(u32) -> bool {
    |c: u32| p_char(c) && c != 0x2D
}

/// The repeated part of production [15]: `(Char - '-') | ('-' (Char - '-'))`.
pub open spec fn comment_piece() -> Lang {
    alt(class(char_not_dash()), cat(lit(str("-")), class(char_not_dash())))
}

/// Production [15] `Comment`, XML 1.0 (Fifth Edition) §2.5.
///
/// `Comment ::= '<!--' ((Char - '-') | ('-' (Char - '-')))* '-->'`
pub open spec fn p_comment() -> Lang {
    cat(lit(str("<!--")), cat(star(comment_piece()), lit(str("-->"))))
}

} // verus!
