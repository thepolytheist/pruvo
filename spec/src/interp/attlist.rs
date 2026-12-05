//! Checkers for XML 1.0 (Fifth Edition) §3.3 attribute-list declarations, built with the
//! generic matcher in [`crate::interp::ends`]: each ends function is a production, or a part
//! of one, transcribed combinator for combinator.

#[cfg(verus_only)]
use crate::attlist::*;
#[cfg(verus_only)]
use crate::common::{p_att_value, p_nmtoken, p_s};
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::common::{ends_att_value, ends_nmtoken, ends_opt_s, ends_s};
use crate::interp::ends::*;
use crate::interp::names::ends_name;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
use vstd::prelude::*;

verus! {

/// Ends of `'CDATA'`.
fn ends_lit_cdata(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("CDATA")), r@),
{
    let t: &[u32] = &[0x43, 0x44, 0x41, 0x54, 0x41];
    proof {
        reveal_strlit("CDATA");
        assert(t@ =~= str("CDATA"));
    }
    ends_lit(s, k, t)
}

/// Ends of [55] `StringType`.
pub fn ends_string_type(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_string_type(), r@),
{
    ends_lit_cdata(s, k)
}

/// Executable check for production [55] `StringType`.
pub fn is_string_type(s: &[u32]) -> (r: bool)
    ensures
        r == p_string_type()(s@),
{
    matches(s, &ends_string_type, Ghost(p_string_type()))
}

/// Ends of `'ID'`.
fn ends_lit_id(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("ID")), r@),
{
    let t: &[u32] = &[0x49, 0x44];
    proof {
        reveal_strlit("ID");
        assert(t@ =~= str("ID"));
    }
    ends_lit(s, k, t)
}

/// Ends of `'IDREF'`.
fn ends_lit_idref(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("IDREF")), r@),
{
    let t: &[u32] = &[0x49, 0x44, 0x52, 0x45, 0x46];
    proof {
        reveal_strlit("IDREF");
        assert(t@ =~= str("IDREF"));
    }
    ends_lit(s, k, t)
}

/// Ends of `'IDREFS'`.
fn ends_lit_idrefs(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("IDREFS")), r@),
{
    let t: &[u32] = &[0x49, 0x44, 0x52, 0x45, 0x46, 0x53];
    proof {
        reveal_strlit("IDREFS");
        assert(t@ =~= str("IDREFS"));
    }
    ends_lit(s, k, t)
}

/// Ends of `'ENTITY'`.
fn ends_lit_entity(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("ENTITY")), r@),
{
    let t: &[u32] = &[0x45, 0x4E, 0x54, 0x49, 0x54, 0x59];
    proof {
        reveal_strlit("ENTITY");
        assert(t@ =~= str("ENTITY"));
    }
    ends_lit(s, k, t)
}

/// Ends of `'ENTITIES'`.
fn ends_lit_entities(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("ENTITIES")), r@),
{
    let t: &[u32] = &[0x45, 0x4E, 0x54, 0x49, 0x54, 0x49, 0x45, 0x53];
    proof {
        reveal_strlit("ENTITIES");
        assert(t@ =~= str("ENTITIES"));
    }
    ends_lit(s, k, t)
}

/// Ends of `'NMTOKEN'`.
fn ends_lit_nmtoken(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("NMTOKEN")), r@),
{
    let t: &[u32] = &[0x4E, 0x4D, 0x54, 0x4F, 0x4B, 0x45, 0x4E];
    proof {
        reveal_strlit("NMTOKEN");
        assert(t@ =~= str("NMTOKEN"));
    }
    ends_lit(s, k, t)
}

/// Ends of `'NMTOKENS'`.
fn ends_lit_nmtokens(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("NMTOKENS")), r@),
{
    let t: &[u32] = &[0x4E, 0x4D, 0x54, 0x4F, 0x4B, 0x45, 0x4E, 0x53];
    proof {
        reveal_strlit("NMTOKENS");
        assert(t@ =~= str("NMTOKENS"));
    }
    ends_lit(s, k, t)
}

/// Ends of `alt(lit(str("NMTOKEN")), lit(str("NMTOKENS")))`.
fn ends_tokenized_type_part_6(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(lit(str("NMTOKEN")), lit(str("NMTOKENS"))), r@),
{
    ends_alt(s, k, &ends_lit_nmtoken, &ends_lit_nmtokens, Ghost(lit(str("NMTOKEN"))), Ghost(lit(str("NMTOKENS"))))
}

/// Ends of `alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS"))))`.
fn ends_tokenized_type_part_5(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS")))), r@),
{
    ends_alt(s, k, &ends_lit_entities, &ends_tokenized_type_part_6, Ghost(lit(str("ENTITIES"))), Ghost(alt(lit(str("NMTOKEN")), lit(str("NMTOKENS")))))
}

/// Ends of `alt(lit(str("ENTITY")), alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS")))))`.
fn ends_tokenized_type_part_4(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(lit(str("ENTITY")), alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS"))))), r@),
{
    ends_alt(s, k, &ends_lit_entity, &ends_tokenized_type_part_5, Ghost(lit(str("ENTITY"))), Ghost(alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS"))))))
}

/// Ends of `alt(lit(str("IDREFS")), alt(lit(str("ENTITY")), alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS"))))))`.
fn ends_tokenized_type_part_3(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(lit(str("IDREFS")), alt(lit(str("ENTITY")), alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS")))))), r@),
{
    ends_alt(s, k, &ends_lit_idrefs, &ends_tokenized_type_part_4, Ghost(lit(str("IDREFS"))), Ghost(alt(lit(str("ENTITY")), alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS")))))))
}

/// Ends of `alt(lit(str("IDREF")), alt(lit(str("IDREFS")), alt(lit(str("ENTITY")), alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS")))))))`.
fn ends_tokenized_type_part_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(lit(str("IDREF")), alt(lit(str("IDREFS")), alt(lit(str("ENTITY")), alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS"))))))), r@),
{
    ends_alt(s, k, &ends_lit_idref, &ends_tokenized_type_part_3, Ghost(lit(str("IDREF"))), Ghost(alt(lit(str("IDREFS")), alt(lit(str("ENTITY")), alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS"))))))))
}

/// Ends of `alt(lit(str("ID")), alt(lit(str("IDREF")), alt(lit(str("IDREFS")), alt(lit(str("ENTITY")), alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS"))))))))`.
fn ends_tokenized_type_part_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(lit(str("ID")), alt(lit(str("IDREF")), alt(lit(str("IDREFS")), alt(lit(str("ENTITY")), alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS")))))))), r@),
{
    ends_alt(s, k, &ends_lit_id, &ends_tokenized_type_part_2, Ghost(lit(str("ID"))), Ghost(alt(lit(str("IDREF")), alt(lit(str("IDREFS")), alt(lit(str("ENTITY")), alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS")))))))))
}

/// Ends of [56] `TokenizedType`.
pub fn ends_tokenized_type(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_tokenized_type(), r@),
{
    ends_tokenized_type_part_1(s, k)
}

/// Executable check for production [56] `TokenizedType`.
pub fn is_tokenized_type(s: &[u32]) -> (r: bool)
    ensures
        r == p_tokenized_type()(s@),
{
    matches(s, &ends_tokenized_type, Ghost(p_tokenized_type()))
}

/// Ends of `'|'`.
fn ends_lit_x7c(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("|")), r@),
{
    let t: &[u32] = &[0x7C];
    proof {
        reveal_strlit("|");
        assert(t@ =~= str("|"));
    }
    ends_lit(s, k, t)
}

/// Ends of `cat(opt(p_s()), p_name_grammar())`.
fn ends_notation_type_more_part_3(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(opt(p_s()), p_name_grammar()), r@),
{
    ends_cat(s, k, &ends_opt_s, &ends_name, Ghost(opt(p_s())), Ghost(p_name_grammar()))
}

/// Ends of `cat(lit(str("|")), cat(opt(p_s()), p_name_grammar()))`.
fn ends_notation_type_more_part_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(lit(str("|")), cat(opt(p_s()), p_name_grammar())), r@),
{
    ends_cat(s, k, &ends_lit_x7c, &ends_notation_type_more_part_3, Ghost(lit(str("|"))), Ghost(cat(opt(p_s()), p_name_grammar())))
}

/// Ends of `cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), p_name_grammar())))`.
fn ends_notation_type_more_part_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), p_name_grammar()))), r@),
{
    ends_cat(s, k, &ends_opt_s, &ends_notation_type_more_part_2, Ghost(opt(p_s())), Ghost(cat(lit(str("|")), cat(opt(p_s()), p_name_grammar()))))
}

/// Ends of `S? '|' S? Name`, the repeated part of [58].
fn ends_notation_type_more(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, notation_type_more(), r@),
{
    ends_notation_type_more_part_1(s, k)
}

/// Ends of `'NOTATION'`.
pub(crate) fn ends_lit_notation(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("NOTATION")), r@),
{
    let t: &[u32] = &[0x4E, 0x4F, 0x54, 0x41, 0x54, 0x49, 0x4F, 0x4E];
    proof {
        reveal_strlit("NOTATION");
        assert(t@ =~= str("NOTATION"));
    }
    ends_lit(s, k, t)
}

/// Ends of `'('`.
fn ends_lit_x28(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("(")), r@),
{
    let t: &[u32] = &[0x28];
    proof {
        reveal_strlit("(");
        assert(t@ =~= str("("));
    }
    ends_lit(s, k, t)
}

/// Ends of `star(notation_type_more())`.
fn ends_notation_type_part_7(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, star(notation_type_more()), r@),
{
    ends_star(s, k, &ends_notation_type_more, Ghost(notation_type_more()))
}

/// Ends of `')'`.
fn ends_lit_x29(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str(")")), r@),
{
    let t: &[u32] = &[0x29];
    proof {
        reveal_strlit(")");
        assert(t@ =~= str(")"));
    }
    ends_lit(s, k, t)
}

/// Ends of `cat(opt(p_s()), lit(str(")")))`.
fn ends_notation_type_part_8(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(opt(p_s()), lit(str(")"))), r@),
{
    ends_cat(s, k, &ends_opt_s, &ends_lit_x29, Ghost(opt(p_s())), Ghost(lit(str(")"))))
}

/// Ends of `cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")"))))`.
fn ends_notation_type_part_6(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")")))), r@),
{
    ends_cat(s, k, &ends_notation_type_part_7, &ends_notation_type_part_8, Ghost(star(notation_type_more())), Ghost(cat(opt(p_s()), lit(str(")")))))
}

/// Ends of `cat(p_name_grammar(), cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")")))))`.
fn ends_notation_type_part_5(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_name_grammar(), cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")"))))), r@),
{
    ends_cat(s, k, &ends_name, &ends_notation_type_part_6, Ghost(p_name_grammar()), Ghost(cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")"))))))
}

/// Ends of `cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")"))))))`.
fn ends_notation_type_part_4(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")")))))), r@),
{
    ends_cat(s, k, &ends_opt_s, &ends_notation_type_part_5, Ghost(opt(p_s())), Ghost(cat(p_name_grammar(), cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")")))))))
}

/// Ends of `cat(lit(str("(")), cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")")))))))`.
fn ends_notation_type_part_3(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(lit(str("(")), cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")"))))))), r@),
{
    ends_cat(s, k, &ends_lit_x28, &ends_notation_type_part_4, Ghost(lit(str("("))), Ghost(cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")"))))))))
}

/// Ends of `cat(p_s(), cat(lit(str("(")), cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")"))))))))`.
fn ends_notation_type_part_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_s(), cat(lit(str("(")), cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")")))))))), r@),
{
    ends_cat(s, k, &ends_s, &ends_notation_type_part_3, Ghost(p_s()), Ghost(cat(lit(str("(")), cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")")))))))))
}

/// Ends of `cat(lit(str("NOTATION")), cat(p_s(), cat(lit(str("(")), cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")")))))))))`.
fn ends_notation_type_part_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(lit(str("NOTATION")), cat(p_s(), cat(lit(str("(")), cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")"))))))))), r@),
{
    ends_cat(s, k, &ends_lit_notation, &ends_notation_type_part_2, Ghost(lit(str("NOTATION"))), Ghost(cat(p_s(), cat(lit(str("(")), cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")"))))))))))
}

/// Ends of [58] `NotationType`.
pub fn ends_notation_type(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_notation_type(), r@),
{
    ends_notation_type_part_1(s, k)
}

/// Executable check for production [58] `NotationType`.
pub fn is_notation_type(s: &[u32]) -> (r: bool)
    ensures
        r == p_notation_type()(s@),
{
    matches(s, &ends_notation_type, Ghost(p_notation_type()))
}

/// Ends of `cat(opt(p_s()), p_nmtoken())`.
fn ends_enumeration_more_part_3(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(opt(p_s()), p_nmtoken()), r@),
{
    ends_cat(s, k, &ends_opt_s, &ends_nmtoken, Ghost(opt(p_s())), Ghost(p_nmtoken()))
}

/// Ends of `cat(lit(str("|")), cat(opt(p_s()), p_nmtoken()))`.
fn ends_enumeration_more_part_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(lit(str("|")), cat(opt(p_s()), p_nmtoken())), r@),
{
    ends_cat(s, k, &ends_lit_x7c, &ends_enumeration_more_part_3, Ghost(lit(str("|"))), Ghost(cat(opt(p_s()), p_nmtoken())))
}

/// Ends of `cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), p_nmtoken())))`.
fn ends_enumeration_more_part_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), p_nmtoken()))), r@),
{
    ends_cat(s, k, &ends_opt_s, &ends_enumeration_more_part_2, Ghost(opt(p_s())), Ghost(cat(lit(str("|")), cat(opt(p_s()), p_nmtoken()))))
}

/// Ends of `S? '|' S? Nmtoken`, the repeated part of [59].
fn ends_enumeration_more(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, enumeration_more(), r@),
{
    ends_enumeration_more_part_1(s, k)
}

/// Ends of `star(enumeration_more())`.
fn ends_enumeration_part_5(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, star(enumeration_more()), r@),
{
    ends_star(s, k, &ends_enumeration_more, Ghost(enumeration_more()))
}

/// Ends of `cat(star(enumeration_more()), cat(opt(p_s()), lit(str(")"))))`.
fn ends_enumeration_part_4(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(star(enumeration_more()), cat(opt(p_s()), lit(str(")")))), r@),
{
    ends_cat(s, k, &ends_enumeration_part_5, &ends_notation_type_part_8, Ghost(star(enumeration_more())), Ghost(cat(opt(p_s()), lit(str(")")))))
}

/// Ends of `cat(p_nmtoken(), cat(star(enumeration_more()), cat(opt(p_s()), lit(str(")")))))`.
fn ends_enumeration_part_3(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_nmtoken(), cat(star(enumeration_more()), cat(opt(p_s()), lit(str(")"))))), r@),
{
    ends_cat(s, k, &ends_nmtoken, &ends_enumeration_part_4, Ghost(p_nmtoken()), Ghost(cat(star(enumeration_more()), cat(opt(p_s()), lit(str(")"))))))
}

/// Ends of `cat(opt(p_s()), cat(p_nmtoken(), cat(star(enumeration_more()), cat(opt(p_s()), lit(str(")"))))))`.
fn ends_enumeration_part_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(opt(p_s()), cat(p_nmtoken(), cat(star(enumeration_more()), cat(opt(p_s()), lit(str(")")))))), r@),
{
    ends_cat(s, k, &ends_opt_s, &ends_enumeration_part_3, Ghost(opt(p_s())), Ghost(cat(p_nmtoken(), cat(star(enumeration_more()), cat(opt(p_s()), lit(str(")")))))))
}

/// Ends of `cat(lit(str("(")), cat(opt(p_s()), cat(p_nmtoken(), cat(star(enumeration_more()), cat(opt(p_s()), lit(str(")")))))))`.
fn ends_enumeration_part_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(lit(str("(")), cat(opt(p_s()), cat(p_nmtoken(), cat(star(enumeration_more()), cat(opt(p_s()), lit(str(")"))))))), r@),
{
    ends_cat(s, k, &ends_lit_x28, &ends_enumeration_part_2, Ghost(lit(str("("))), Ghost(cat(opt(p_s()), cat(p_nmtoken(), cat(star(enumeration_more()), cat(opt(p_s()), lit(str(")"))))))))
}

/// Ends of [59] `Enumeration`.
pub fn ends_enumeration(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_enumeration(), r@),
{
    ends_enumeration_part_1(s, k)
}

/// Executable check for production [59] `Enumeration`.
pub fn is_enumeration(s: &[u32]) -> (r: bool)
    ensures
        r == p_enumeration()(s@),
{
    matches(s, &ends_enumeration, Ghost(p_enumeration()))
}

/// Ends of `alt(p_notation_type(), p_enumeration())`.
fn ends_enumerated_type_part_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(p_notation_type(), p_enumeration()), r@),
{
    ends_alt(s, k, &ends_notation_type, &ends_enumeration, Ghost(p_notation_type()), Ghost(p_enumeration()))
}

/// Ends of [57] `EnumeratedType`.
pub fn ends_enumerated_type(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_enumerated_type(), r@),
{
    ends_enumerated_type_part_1(s, k)
}

/// Executable check for production [57] `EnumeratedType`.
pub fn is_enumerated_type(s: &[u32]) -> (r: bool)
    ensures
        r == p_enumerated_type()(s@),
{
    matches(s, &ends_enumerated_type, Ghost(p_enumerated_type()))
}

/// Ends of `alt(p_tokenized_type(), p_enumerated_type())`.
fn ends_att_type_part_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(p_tokenized_type(), p_enumerated_type()), r@),
{
    ends_alt(s, k, &ends_tokenized_type, &ends_enumerated_type, Ghost(p_tokenized_type()), Ghost(p_enumerated_type()))
}

/// Ends of `alt(p_string_type(), alt(p_tokenized_type(), p_enumerated_type()))`.
fn ends_att_type_part_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(p_string_type(), alt(p_tokenized_type(), p_enumerated_type())), r@),
{
    ends_alt(s, k, &ends_string_type, &ends_att_type_part_2, Ghost(p_string_type()), Ghost(alt(p_tokenized_type(), p_enumerated_type())))
}

/// Ends of [54] `AttType`.
pub fn ends_att_type(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_att_type(), r@),
{
    ends_att_type_part_1(s, k)
}

/// Executable check for production [54] `AttType`.
pub fn is_att_type(s: &[u32]) -> (r: bool)
    ensures
        r == p_att_type()(s@),
{
    matches(s, &ends_att_type, Ghost(p_att_type()))
}

/// Ends of `'#REQUIRED'`.
pub(crate) fn ends_lit_required(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("#REQUIRED")), r@),
{
    let t: &[u32] = &[0x23, 0x52, 0x45, 0x51, 0x55, 0x49, 0x52, 0x45, 0x44];
    proof {
        reveal_strlit("#REQUIRED");
        assert(t@ =~= str("#REQUIRED"));
    }
    ends_lit(s, k, t)
}

/// Ends of `'#IMPLIED'`.
pub(crate) fn ends_lit_implied(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("#IMPLIED")), r@),
{
    let t: &[u32] = &[0x23, 0x49, 0x4D, 0x50, 0x4C, 0x49, 0x45, 0x44];
    proof {
        reveal_strlit("#IMPLIED");
        assert(t@ =~= str("#IMPLIED"));
    }
    ends_lit(s, k, t)
}

/// Ends of `'#FIXED'`.
pub(crate) fn ends_lit_fixed(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("#FIXED")), r@),
{
    let t: &[u32] = &[0x23, 0x46, 0x49, 0x58, 0x45, 0x44];
    proof {
        reveal_strlit("#FIXED");
        assert(t@ =~= str("#FIXED"));
    }
    ends_lit(s, k, t)
}

/// Ends of `cat(lit(str("#FIXED")), p_s())`.
fn ends_default_decl_part_5(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(lit(str("#FIXED")), p_s()), r@),
{
    ends_cat(s, k, &ends_lit_fixed, &ends_s, Ghost(lit(str("#FIXED"))), Ghost(p_s()))
}

/// Ends of `opt(cat(lit(str("#FIXED")), p_s()))`.
fn ends_default_decl_part_4(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, opt(cat(lit(str("#FIXED")), p_s())), r@),
{
    ends_opt(s, k, &ends_default_decl_part_5, Ghost(cat(lit(str("#FIXED")), p_s())))
}

/// Ends of `cat(opt(cat(lit(str("#FIXED")), p_s())), p_att_value())`.
fn ends_default_decl_part_3(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(opt(cat(lit(str("#FIXED")), p_s())), p_att_value()), r@),
{
    ends_cat(s, k, &ends_default_decl_part_4, &ends_att_value, Ghost(opt(cat(lit(str("#FIXED")), p_s()))), Ghost(p_att_value()))
}

/// Ends of `alt(lit(str("#IMPLIED")), cat(opt(cat(lit(str("#FIXED")), p_s())), p_att_value()))`.
fn ends_default_decl_part_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(lit(str("#IMPLIED")), cat(opt(cat(lit(str("#FIXED")), p_s())), p_att_value())), r@),
{
    ends_alt(s, k, &ends_lit_implied, &ends_default_decl_part_3, Ghost(lit(str("#IMPLIED"))), Ghost(cat(opt(cat(lit(str("#FIXED")), p_s())), p_att_value())))
}

/// Ends of `alt(lit(str("#REQUIRED")), alt(lit(str("#IMPLIED")), cat(opt(cat(lit(str("#FIXED")), p_s())), p_att_value())))`.
fn ends_default_decl_part_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(lit(str("#REQUIRED")), alt(lit(str("#IMPLIED")), cat(opt(cat(lit(str("#FIXED")), p_s())), p_att_value()))), r@),
{
    ends_alt(s, k, &ends_lit_required, &ends_default_decl_part_2, Ghost(lit(str("#REQUIRED"))), Ghost(alt(lit(str("#IMPLIED")), cat(opt(cat(lit(str("#FIXED")), p_s())), p_att_value()))))
}

/// Ends of [60] `DefaultDecl`.
pub fn ends_default_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_default_decl(), r@),
{
    ends_default_decl_part_1(s, k)
}

/// Executable check for production [60] `DefaultDecl`.
pub fn is_default_decl(s: &[u32]) -> (r: bool)
    ensures
        r == p_default_decl()(s@),
{
    matches(s, &ends_default_decl, Ghost(p_default_decl()))
}

/// Ends of `cat(p_s(), p_default_decl())`.
fn ends_att_def_part_5(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_s(), p_default_decl()), r@),
{
    ends_cat(s, k, &ends_s, &ends_default_decl, Ghost(p_s()), Ghost(p_default_decl()))
}

/// Ends of `cat(p_att_type(), cat(p_s(), p_default_decl()))`.
fn ends_att_def_part_4(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_att_type(), cat(p_s(), p_default_decl())), r@),
{
    ends_cat(s, k, &ends_att_type, &ends_att_def_part_5, Ghost(p_att_type()), Ghost(cat(p_s(), p_default_decl())))
}

/// Ends of `cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl())))`.
fn ends_att_def_part_3(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl()))), r@),
{
    ends_cat(s, k, &ends_s, &ends_att_def_part_4, Ghost(p_s()), Ghost(cat(p_att_type(), cat(p_s(), p_default_decl()))))
}

/// Ends of `cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl()))))`.
fn ends_att_def_part_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl())))), r@),
{
    ends_cat(s, k, &ends_name, &ends_att_def_part_3, Ghost(p_name_grammar()), Ghost(cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl())))))
}

/// Ends of `cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl())))))`.
fn ends_att_def_part_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl()))))), r@),
{
    ends_cat(s, k, &ends_s, &ends_att_def_part_2, Ghost(p_s()), Ghost(cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl()))))))
}

/// Ends of [53] `AttDef`.
pub fn ends_att_def(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_att_def(), r@),
{
    ends_att_def_part_1(s, k)
}

/// Executable check for production [53] `AttDef`.
pub fn is_att_def(s: &[u32]) -> (r: bool)
    ensures
        r == p_att_def()(s@),
{
    matches(s, &ends_att_def, Ghost(p_att_def()))
}

/// Ends of `'<!ATTLIST'`.
pub(crate) fn ends_lit_attlist(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("<!ATTLIST")), r@),
{
    let t: &[u32] = &[0x3C, 0x21, 0x41, 0x54, 0x54, 0x4C, 0x49, 0x53, 0x54];
    proof {
        reveal_strlit("<!ATTLIST");
        assert(t@ =~= str("<!ATTLIST"));
    }
    ends_lit(s, k, t)
}

/// Ends of `star(p_att_def())`.
fn ends_attlist_decl_part_5(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, star(p_att_def()), r@),
{
    ends_star(s, k, &ends_att_def, Ghost(p_att_def()))
}

/// Ends of `'>'`.
fn ends_lit_x3e(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str(">")), r@),
{
    let t: &[u32] = &[0x3E];
    proof {
        reveal_strlit(">");
        assert(t@ =~= str(">"));
    }
    ends_lit(s, k, t)
}

/// Ends of `cat(opt(p_s()), lit(str(">")))`.
fn ends_attlist_decl_part_6(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(opt(p_s()), lit(str(">"))), r@),
{
    ends_cat(s, k, &ends_opt_s, &ends_lit_x3e, Ghost(opt(p_s())), Ghost(lit(str(">"))))
}

/// Ends of `cat(star(p_att_def()), cat(opt(p_s()), lit(str(">"))))`.
fn ends_attlist_decl_part_4(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(star(p_att_def()), cat(opt(p_s()), lit(str(">")))), r@),
{
    ends_cat(s, k, &ends_attlist_decl_part_5, &ends_attlist_decl_part_6, Ghost(star(p_att_def())), Ghost(cat(opt(p_s()), lit(str(">")))))
}

/// Ends of `cat(p_name_grammar(), cat(star(p_att_def()), cat(opt(p_s()), lit(str(">")))))`.
fn ends_attlist_decl_part_3(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_name_grammar(), cat(star(p_att_def()), cat(opt(p_s()), lit(str(">"))))), r@),
{
    ends_cat(s, k, &ends_name, &ends_attlist_decl_part_4, Ghost(p_name_grammar()), Ghost(cat(star(p_att_def()), cat(opt(p_s()), lit(str(">"))))))
}

/// Ends of `cat(p_s(), cat(p_name_grammar(), cat(star(p_att_def()), cat(opt(p_s()), lit(str(">"))))))`.
fn ends_attlist_decl_part_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_s(), cat(p_name_grammar(), cat(star(p_att_def()), cat(opt(p_s()), lit(str(">")))))), r@),
{
    ends_cat(s, k, &ends_s, &ends_attlist_decl_part_3, Ghost(p_s()), Ghost(cat(p_name_grammar(), cat(star(p_att_def()), cat(opt(p_s()), lit(str(">")))))))
}

/// Ends of `cat(lit(str("<!ATTLIST")), cat(p_s(), cat(p_name_grammar(), cat(star(p_att_def()), cat(opt(p_s()), lit(str(">")))))))`.
fn ends_attlist_decl_part_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(lit(str("<!ATTLIST")), cat(p_s(), cat(p_name_grammar(), cat(star(p_att_def()), cat(opt(p_s()), lit(str(">"))))))), r@),
{
    ends_cat(s, k, &ends_lit_attlist, &ends_attlist_decl_part_2, Ghost(lit(str("<!ATTLIST"))), Ghost(cat(p_s(), cat(p_name_grammar(), cat(star(p_att_def()), cat(opt(p_s()), lit(str(">"))))))))
}

/// Ends of [52] `AttlistDecl`.
pub fn ends_attlist_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_attlist_decl(), r@),
{
    ends_attlist_decl_part_1(s, k)
}

/// Executable check for production [52] `AttlistDecl`.
pub fn is_attlist_decl(s: &[u32]) -> (r: bool)
    ensures
        r == p_attlist_decl()(s@),
{
    matches(s, &ends_attlist_decl, Ghost(p_attlist_decl()))
}

} // verus!
