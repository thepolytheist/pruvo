//! XML 1.0 (Fifth Edition) §3.3 Attribute-List Declarations.
//!
//! The syntax only. Attribute defaults are well-formedness-relevant through two constraints
//! on [60] `DefaultDecl` that depend on entity declarations (No `<` in Attribute Values, No
//! External Entity References); they come with the entity layer (plan §4 step 4). The
//! validity constraints of §3.3 are out of scope for v1.

#[cfg(verus_only)]
use crate::common::{p_att_value, p_nmtoken, p_s};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
use vstd::prelude::*;

verus! {

/// Production [55] `StringType`, XML 1.0 (Fifth Edition) §3.3.1.
///
/// `StringType ::= 'CDATA'`
pub open spec fn p_string_type() -> Lang {
    lit(str("CDATA"))
}

/// Production [56] `TokenizedType`, XML 1.0 (Fifth Edition) §3.3.1.
///
/// `TokenizedType ::= 'ID' | 'IDREF' | 'IDREFS' | 'ENTITY' | 'ENTITIES' | 'NMTOKEN' |
/// 'NMTOKENS'`
pub open spec fn p_tokenized_type() -> Lang {
    alt(
        lit(str("ID")),
        alt(
            lit(str("IDREF")),
            alt(
                lit(str("IDREFS")),
                alt(
                    lit(str("ENTITY")),
                    alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS")))),
                ),
            ),
        ),
    )
}

/// The repeated part of production [58]: `S? '|' S? Name`.
pub open spec fn notation_type_more() -> Lang {
    cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), p_name_grammar())))
}

/// Production [58] `NotationType`, XML 1.0 (Fifth Edition) §3.3.1.
///
/// `NotationType ::= 'NOTATION' S '(' S? Name (S? '|' S? Name)* S? ')'`
pub open spec fn p_notation_type() -> Lang {
    cat(
        lit(str("NOTATION")),
        cat(
            p_s(),
            cat(
                lit(str("(")),
                cat(
                    opt(p_s()),
                    cat(
                        p_name_grammar(),
                        cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")")))),
                    ),
                ),
            ),
        ),
    )
}

/// The repeated part of production [59]: `S? '|' S? Nmtoken`.
pub open spec fn enumeration_more() -> Lang {
    cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), p_nmtoken())))
}

/// Production [59] `Enumeration`, XML 1.0 (Fifth Edition) §3.3.1.
///
/// `Enumeration ::= '(' S? Nmtoken (S? '|' S? Nmtoken)* S? ')'`
pub open spec fn p_enumeration() -> Lang {
    cat(
        lit(str("(")),
        cat(
            opt(p_s()),
            cat(p_nmtoken(), cat(star(enumeration_more()), cat(opt(p_s()), lit(str(")"))))),
        ),
    )
}

/// Production [57] `EnumeratedType`, XML 1.0 (Fifth Edition) §3.3.1.
///
/// `EnumeratedType ::= NotationType | Enumeration`
pub open spec fn p_enumerated_type() -> Lang {
    alt(p_notation_type(), p_enumeration())
}

/// Production [54] `AttType`, XML 1.0 (Fifth Edition) §3.3.1.
///
/// `AttType ::= StringType | TokenizedType | EnumeratedType`
pub open spec fn p_att_type() -> Lang {
    alt(p_string_type(), alt(p_tokenized_type(), p_enumerated_type()))
}

/// Production [60] `DefaultDecl`, XML 1.0 (Fifth Edition) §3.3.2.
///
/// `DefaultDecl ::= '#REQUIRED' | '#IMPLIED' | (('#FIXED' S)? AttValue)`
pub open spec fn p_default_decl() -> Lang {
    alt(
        lit(str("#REQUIRED")),
        alt(lit(str("#IMPLIED")), cat(opt(cat(lit(str("#FIXED")), p_s())), p_att_value())),
    )
}

/// Production [53] `AttDef`, XML 1.0 (Fifth Edition) §3.3.
///
/// `AttDef ::= S Name S AttType S DefaultDecl`
pub open spec fn p_att_def() -> Lang {
    cat(
        p_s(),
        cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl())))),
    )
}

/// Production [52] `AttlistDecl`, XML 1.0 (Fifth Edition) §3.3.
///
/// `AttlistDecl ::= '<!ATTLIST' S Name AttDef* S? '>'`
pub open spec fn p_attlist_decl() -> Lang {
    cat(
        lit(str("<!ATTLIST")),
        cat(p_s(), cat(p_name_grammar(), cat(star(p_att_def()), cat(opt(p_s()), lit(str(">")))))),
    )
}

} // verus!
