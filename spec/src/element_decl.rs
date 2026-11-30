//! XML 1.0 (Fifth Edition) §3.2 Element Type Declarations.
//!
//! Productions [47]–[50] are recursive: a content particle [48] `cp` contains [49] `choice`
//! and [50] `seq`, which contain `cp`. The grammar combinators describe only non-recursive
//! languages, so the recursion is written by nesting depth (decision 0004):
//!
//! - [`cp_with`], [`choice_with`] and [`seq_with`] are productions [48], [49] and [50]
//!   transcribed symbol for symbol, with the inner `cp` as a parameter.
//! - [`cp_at`]`(d)` is the content particles nested at most `d` deep: nothing at depth 0,
//!   and [48] with `cp_at(d)` for the inner `cp` at depth `d + 1`.
//! - [`p_cp`] is every content particle of any depth, the union of all `cp_at(d)`: the
//!   least language that satisfies [48]. `interp::element_decl::lemma_cp_fixpoint` proves
//!   that it satisfies [48] as written, `p_cp == cp_with(p_cp)`.
//!
//! The constraints of §3.2 (Proper Group/PE Nesting, No Duplicate Types, Unique Element Type
//! Declaration) are validity constraints, out of scope for v1.

#[cfg(verus_only)]
use crate::common::p_s;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
use vstd::prelude::*;

verus! {

/// `('?' | '*' | '+')`, the occurrence indicator of productions [47] and [48].
pub open spec fn quantifier() -> Lang {
    alt(lit(str("?")), alt(lit(str("*")), lit(str("+"))))
}

/// Production [49] `choice`, XML 1.0 (Fifth Edition) §3.2.1, with the inner `cp` as the
/// parameter `cp`.
///
/// `choice ::= '(' S? cp ( S? '|' S? cp )+ S? ')'`
pub open spec fn choice_with(cp: Lang) -> Lang {
    cat(
        lit(str("(")),
        cat(
            opt(p_s()),
            cat(
                cp,
                cat(
                    plus(cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), cp)))),
                    cat(opt(p_s()), lit(str(")"))),
                ),
            ),
        ),
    )
}

/// Production [50] `seq`, XML 1.0 (Fifth Edition) §3.2.1, with the inner `cp` as the
/// parameter `cp`.
///
/// `seq ::= '(' S? cp ( S? ',' S? cp )* S? ')'`
pub open spec fn seq_with(cp: Lang) -> Lang {
    cat(
        lit(str("(")),
        cat(
            opt(p_s()),
            cat(
                cp,
                cat(
                    star(cat(opt(p_s()), cat(lit(str(",")), cat(opt(p_s()), cp)))),
                    cat(opt(p_s()), lit(str(")"))),
                ),
            ),
        ),
    )
}

/// Production [48] `cp`, XML 1.0 (Fifth Edition) §3.2.1, with the inner `cp` (inside
/// `choice` and `seq`) as the parameter `cp`.
///
/// `cp ::= (Name | choice | seq) ('?' | '*' | '+')?`
pub open spec fn cp_with(cp: Lang) -> Lang {
    cat(alt(p_name_grammar(), alt(choice_with(cp), seq_with(cp))), opt(quantifier()))
}

/// The content particles nested at most `d` deep: none at depth 0, and production [48] with
/// `cp_at(d)` for its inner `cp` at depth `d + 1`.
pub open spec fn cp_at(d: nat) -> Lang
    decreases d,
{
    if d == 0 {
        |s: Seq<u32>| false
    } else {
        cp_with(cp_at((d - 1) as nat))
    }
}

/// Production [48] `cp`, XML 1.0 (Fifth Edition) §3.2.1: a content particle nested to any
/// depth.
///
/// `cp ::= (Name | choice | seq) ('?' | '*' | '+')?`
pub open spec fn p_cp() -> Lang {
    |s: Seq<u32>| exists|d: nat| #[trigger] cp_at(d)(s)
}

/// Production [49] `choice`, XML 1.0 (Fifth Edition) §3.2.1.
///
/// `choice ::= '(' S? cp ( S? '|' S? cp )+ S? ')'`
pub open spec fn p_choice() -> Lang {
    choice_with(p_cp())
}

/// Production [50] `seq`, XML 1.0 (Fifth Edition) §3.2.1.
///
/// `seq ::= '(' S? cp ( S? ',' S? cp )* S? ')'`
pub open spec fn p_seq() -> Lang {
    seq_with(p_cp())
}

/// Production [47] `children`, XML 1.0 (Fifth Edition) §3.2.1.
///
/// `children ::= (choice | seq) ('?' | '*' | '+')?`
pub open spec fn p_children() -> Lang {
    cat(alt(p_choice(), p_seq()), opt(quantifier()))
}

/// The repeated part of production [51]: `S? '|' S? Name`.
pub open spec fn mixed_more() -> Lang {
    cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), p_name_grammar())))
}

/// Production [51] `Mixed`, XML 1.0 (Fifth Edition) §3.2.2.
///
/// `Mixed ::= '(' S? '#PCDATA' (S? '|' S? Name)* S? ')*' | '(' S? '#PCDATA' S? ')'`
pub open spec fn p_mixed() -> Lang {
    alt(
        cat(
            lit(str("(")),
            cat(
                opt(p_s()),
                cat(lit(str("#PCDATA")), cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*"))))),
            ),
        ),
        cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")")))))),
    )
}

/// Production [46] `contentspec`, XML 1.0 (Fifth Edition) §3.2.
///
/// `contentspec ::= 'EMPTY' | 'ANY' | Mixed | children`
pub open spec fn p_content_spec() -> Lang {
    alt(lit(str("EMPTY")), alt(lit(str("ANY")), alt(p_mixed(), p_children())))
}

/// Production [45] `elementdecl`, XML 1.0 (Fifth Edition) §3.2.
///
/// `elementdecl ::= '<!ELEMENT' S Name S contentspec S? '>'`
pub open spec fn p_element_decl() -> Lang {
    cat(
        lit(str("<!ELEMENT")),
        cat(
            p_s(),
            cat(p_name_grammar(), cat(p_s(), cat(p_content_spec(), cat(opt(p_s()), lit(str(">")))))),
        ),
    )
}

} // verus!
