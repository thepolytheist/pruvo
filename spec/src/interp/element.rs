//! Checkers for XML 1.0 (Fifth Edition) §3: productions [39] to [44].
//!
//! [39] `element` is recursive (decision 0004). Its checker is a table: for every start
//! position, the ends of `element_at(d)` for `d = 1, 2, ...`, each depth from the one below,
//! up to `count_of('<', s) + 1`, which decides [39] for every part of the input `s`
//! (`interp::depth`). The tags and the non-element parts of [43] are computed once per input
//! as tables too (`table_of`), so each depth only looks them up.

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::space;
#[cfg(verus_only)]
use crate::common::{p_att_value, p_s};
#[cfg(verus_only)]
use crate::element::*;
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::cdata::ends_cd_sect;
use crate::interp::cdata::w_cd_sect;
use crate::interp::chardata::ends_char_data;
use crate::interp::chardata::w_char_data;
use crate::interp::comment::ends_comment;
use crate::interp::comment::w_comment;
use crate::interp::common::w_att_value;
use crate::interp::common::w_opt_s;
use crate::interp::common::w_s;
use crate::interp::common::{ends_att_value, ends_opt_s, ends_s};
#[cfg(verus_only)]
use crate::interp::depth::*;
use crate::interp::ends::*;
#[cfg(verus_only)]
use crate::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use crate::interp::names::lemma_name_grammar;
use crate::interp::names::w_name;
use crate::interp::names::{ends_name, is_name, is_name_char};
use crate::interp::pi::ends_pi;
use crate::interp::pi::w_pi;
use crate::interp::references::ends_reference;
use crate::interp::references::w_reference;
use crate::interp::wends::*;
use crate::interp::xml_decl::ends_eq;
use crate::interp::xml_decl::w_eq;
#[cfg(verus_only)]
use crate::names::p_name_char;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::prolog::p_eq;
#[cfg(verus_only)]
use crate::references::p_reference;
use crate::rules::{Rule, WfResult};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- Generated: [40]–[42], [44] and the parts of [43] ---------------------------------------

/// Ends of `cat(p_eq(), p_att_value())`.
fn ends_attribute_part_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_eq(), p_att_value()), r@),
{
    ends_cat(s, k, &ends_eq, &ends_att_value, Ghost(p_eq()), Ghost(p_att_value()))
}

/// Windowed: Ends of `cat(p_eq(), p_att_value())`.
fn w_attribute_part_2(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(p_eq(), p_att_value()), r@),
{
    w_cat(s, k, &w_eq, &w_att_value, Ghost(p_eq()), Ghost(p_att_value()))
}

/// Ends of `cat(p_name_grammar(), cat(p_eq(), p_att_value()))`.
fn ends_attribute_part_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_name_grammar(), cat(p_eq(), p_att_value())), r@),
{
    ends_cat(s, k, &ends_name, &ends_attribute_part_2, Ghost(p_name_grammar()), Ghost(cat(p_eq(), p_att_value())))
}

/// Windowed: Ends of `cat(p_name_grammar(), cat(p_eq(), p_att_value()))`.
fn w_attribute_part_1(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(p_name_grammar(), cat(p_eq(), p_att_value())), r@),
{
    w_cat(s, k, &w_name, &w_attribute_part_2, Ghost(p_name_grammar()), Ghost(cat(p_eq(), p_att_value())))
}

/// Ends of [41] `Attribute`.
pub fn ends_attribute(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_attribute(), r@),
{
    ends_attribute_part_1(s, k)
}

/// Windowed: Ends of [41] `Attribute`.
pub fn w_attribute(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_attribute(), r@),
{
    w_attribute_part_1(s, k)
}

/// Executable check for production [41] `Attribute`.
pub fn is_attribute(s: &[u32]) -> (r: bool)
    ensures
        r == p_attribute()(s@),
{
    matches(s, &ends_attribute, Ghost(p_attribute()))
}

/// Ends of `cat(p_s(), p_attribute())`.
fn ends_atts_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_s(), p_attribute()), r@),
{
    ends_cat(s, k, &ends_s, &ends_attribute, Ghost(p_s()), Ghost(p_attribute()))
}

/// Windowed: Ends of `cat(p_s(), p_attribute())`.
fn w_atts_1(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(p_s(), p_attribute()), r@),
{
    w_cat(s, k, &w_s, &w_attribute, Ghost(p_s()), Ghost(p_attribute()))
}

/// Ends of `(S Attribute)*`.
fn ends_atts(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, star(cat(p_s(), p_attribute())), r@),
{
    ends_star(s, k, &ends_atts_1, Ghost(cat(p_s(), p_attribute())))
}

/// Windowed: Ends of `(S Attribute)*`.
fn w_atts(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, star(cat(p_s(), p_attribute())), r@),
{
    w_star(s, k, &w_atts_1, Ghost(cat(p_s(), p_attribute())))
}

/// Ends of `'<'`.
fn ends_lit_x3c(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("<")), r@),
{
    let t: &[u32] = &[0x3C];
    proof {
        reveal_strlit("<");
        assert(t@ =~= str("<"));
    }
    ends_lit(s, k, t)
}

/// Windowed: Ends of `'<'`.
fn w_lit_x3c(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("<")), r@),
{
    let t: &[u32] = &[0x3C];
    proof {
        reveal_strlit("<");
        assert(t@ =~= str("<"));
    }
    w_lit(s, k, t)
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

/// Windowed: Ends of `'>'`.
fn w_lit_x3e(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str(">")), r@),
{
    let t: &[u32] = &[0x3E];
    proof {
        reveal_strlit(">");
        assert(t@ =~= str(">"));
    }
    w_lit(s, k, t)
}

/// Ends of `cat(opt(p_s()), lit(str(">")))`.
fn ends_stag_part_4(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(opt(p_s()), lit(str(">"))), r@),
{
    ends_cat(s, k, &ends_opt_s, &ends_lit_x3e, Ghost(opt(p_s())), Ghost(lit(str(">"))))
}

/// Windowed: Ends of `cat(opt(p_s()), lit(str(">")))`.
fn w_stag_part_4(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(opt(p_s()), lit(str(">"))), r@),
{
    w_cat(s, k, &w_opt_s, &w_lit_x3e, Ghost(opt(p_s())), Ghost(lit(str(">"))))
}

/// Ends of `cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))`.
fn ends_stag_part_3(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">")))), r@),
{
    ends_cat(s, k, &ends_atts, &ends_stag_part_4, Ghost(star(cat(p_s(), p_attribute()))), Ghost(cat(opt(p_s()), lit(str(">")))))
}

/// Windowed: Ends of `cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))`.
fn w_stag_part_3(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">")))), r@),
{
    w_cat(s, k, &w_atts, &w_stag_part_4, Ghost(star(cat(p_s(), p_attribute()))), Ghost(cat(opt(p_s()), lit(str(">")))))
}

/// Ends of `cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">")))))`.
fn ends_stag_part_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))), r@),
{
    ends_cat(s, k, &ends_name, &ends_stag_part_3, Ghost(p_name_grammar()), Ghost(cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))))
}

/// Windowed: Ends of `cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">")))))`.
fn w_stag_part_2(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))), r@),
{
    w_cat(s, k, &w_name, &w_stag_part_3, Ghost(p_name_grammar()), Ghost(cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))))
}

/// Ends of `cat(lit(str("<")), cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))))`.
fn ends_stag_part_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(lit(str("<")), cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">")))))), r@),
{
    ends_cat(s, k, &ends_lit_x3c, &ends_stag_part_2, Ghost(lit(str("<"))), Ghost(cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">")))))))
}

/// Windowed: Ends of `cat(lit(str("<")), cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))))`.
fn w_stag_part_1(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("<")), cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">")))))), r@),
{
    w_cat(s, k, &w_lit_x3c, &w_stag_part_2, Ghost(lit(str("<"))), Ghost(cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">")))))))
}

/// Ends of [40] `STag`.
pub fn ends_stag(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_stag(), r@),
{
    ends_stag_part_1(s, k)
}

/// Windowed: Ends of [40] `STag`.
pub fn w_stag(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_stag(), r@),
{
    w_stag_part_1(s, k)
}

/// Executable check for production [40] `STag`.
pub fn is_stag(s: &[u32]) -> (r: bool)
    ensures
        r == p_stag()(s@),
{
    matches(s, &ends_stag, Ghost(p_stag()))
}

/// Ends of `'</'`.
fn ends_lit_x3c_x2f(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("</")), r@),
{
    let t: &[u32] = &[0x3C, 0x2F];
    proof {
        reveal_strlit("</");
        assert(t@ =~= str("</"));
    }
    ends_lit(s, k, t)
}

/// Windowed: Ends of `'</'`.
fn w_lit_x3c_x2f(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("</")), r@),
{
    let t: &[u32] = &[0x3C, 0x2F];
    proof {
        reveal_strlit("</");
        assert(t@ =~= str("</"));
    }
    w_lit(s, k, t)
}

/// Ends of `cat(p_name_grammar(), cat(opt(p_s()), lit(str(">"))))`.
fn ends_etag_part_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_name_grammar(), cat(opt(p_s()), lit(str(">")))), r@),
{
    ends_cat(s, k, &ends_name, &ends_stag_part_4, Ghost(p_name_grammar()), Ghost(cat(opt(p_s()), lit(str(">")))))
}

/// Windowed: Ends of `cat(p_name_grammar(), cat(opt(p_s()), lit(str(">"))))`.
fn w_etag_part_2(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(p_name_grammar(), cat(opt(p_s()), lit(str(">")))), r@),
{
    w_cat(s, k, &w_name, &w_stag_part_4, Ghost(p_name_grammar()), Ghost(cat(opt(p_s()), lit(str(">")))))
}

/// Ends of `cat(lit(str("</")), cat(p_name_grammar(), cat(opt(p_s()), lit(str(">")))))`.
fn ends_etag_part_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(lit(str("</")), cat(p_name_grammar(), cat(opt(p_s()), lit(str(">"))))), r@),
{
    ends_cat(s, k, &ends_lit_x3c_x2f, &ends_etag_part_2, Ghost(lit(str("</"))), Ghost(cat(p_name_grammar(), cat(opt(p_s()), lit(str(">"))))))
}

/// Windowed: Ends of `cat(lit(str("</")), cat(p_name_grammar(), cat(opt(p_s()), lit(str(">")))))`.
fn w_etag_part_1(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("</")), cat(p_name_grammar(), cat(opt(p_s()), lit(str(">"))))), r@),
{
    w_cat(s, k, &w_lit_x3c_x2f, &w_etag_part_2, Ghost(lit(str("</"))), Ghost(cat(p_name_grammar(), cat(opt(p_s()), lit(str(">"))))))
}

/// Ends of [42] `ETag`.
pub fn ends_etag(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_etag(), r@),
{
    ends_etag_part_1(s, k)
}

/// Windowed: Ends of [42] `ETag`.
pub fn w_etag(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_etag(), r@),
{
    w_etag_part_1(s, k)
}

/// Executable check for production [42] `ETag`.
pub fn is_etag(s: &[u32]) -> (r: bool)
    ensures
        r == p_etag()(s@),
{
    matches(s, &ends_etag, Ghost(p_etag()))
}

/// Ends of `'/>'`.
fn ends_lit_x2f_x3e(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("/>")), r@),
{
    let t: &[u32] = &[0x2F, 0x3E];
    proof {
        reveal_strlit("/>");
        assert(t@ =~= str("/>"));
    }
    ends_lit(s, k, t)
}

/// Windowed: Ends of `'/>'`.
fn w_lit_x2f_x3e(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("/>")), r@),
{
    let t: &[u32] = &[0x2F, 0x3E];
    proof {
        reveal_strlit("/>");
        assert(t@ =~= str("/>"));
    }
    w_lit(s, k, t)
}

/// Ends of `cat(opt(p_s()), lit(str("/>")))`.
fn ends_empty_elem_tag_part_4(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(opt(p_s()), lit(str("/>"))), r@),
{
    ends_cat(s, k, &ends_opt_s, &ends_lit_x2f_x3e, Ghost(opt(p_s())), Ghost(lit(str("/>"))))
}

/// Windowed: Ends of `cat(opt(p_s()), lit(str("/>")))`.
fn w_empty_elem_tag_part_4(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(opt(p_s()), lit(str("/>"))), r@),
{
    w_cat(s, k, &w_opt_s, &w_lit_x2f_x3e, Ghost(opt(p_s())), Ghost(lit(str("/>"))))
}

/// Ends of `cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>"))))`.
fn ends_empty_elem_tag_part_3(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>")))), r@),
{
    ends_cat(s, k, &ends_atts, &ends_empty_elem_tag_part_4, Ghost(star(cat(p_s(), p_attribute()))), Ghost(cat(opt(p_s()), lit(str("/>")))))
}

/// Windowed: Ends of `cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>"))))`.
fn w_empty_elem_tag_part_3(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>")))), r@),
{
    w_cat(s, k, &w_atts, &w_empty_elem_tag_part_4, Ghost(star(cat(p_s(), p_attribute()))), Ghost(cat(opt(p_s()), lit(str("/>")))))
}

/// Ends of `cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>")))))`.
fn ends_empty_elem_tag_part_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>"))))), r@),
{
    ends_cat(s, k, &ends_name, &ends_empty_elem_tag_part_3, Ghost(p_name_grammar()), Ghost(cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>"))))))
}

/// Windowed: Ends of `cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>")))))`.
fn w_empty_elem_tag_part_2(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>"))))), r@),
{
    w_cat(s, k, &w_name, &w_empty_elem_tag_part_3, Ghost(p_name_grammar()), Ghost(cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>"))))))
}

/// Ends of `cat(lit(str("<")), cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>"))))))`.
fn ends_empty_elem_tag_part_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(lit(str("<")), cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>")))))), r@),
{
    ends_cat(s, k, &ends_lit_x3c, &ends_empty_elem_tag_part_2, Ghost(lit(str("<"))), Ghost(cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>")))))))
}

/// Windowed: Ends of `cat(lit(str("<")), cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>"))))))`.
fn w_empty_elem_tag_part_1(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("<")), cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>")))))), r@),
{
    w_cat(s, k, &w_lit_x3c, &w_empty_elem_tag_part_2, Ghost(lit(str("<"))), Ghost(cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>")))))))
}

/// Ends of [44] `EmptyElemTag`.
pub fn ends_empty_elem_tag(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_empty_elem_tag(), r@),
{
    ends_empty_elem_tag_part_1(s, k)
}

/// Windowed: Ends of [44] `EmptyElemTag`.
pub fn w_empty_elem_tag(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_empty_elem_tag(), r@),
{
    w_empty_elem_tag_part_1(s, k)
}

/// Executable check for production [44] `EmptyElemTag`.
pub fn is_empty_elem_tag(s: &[u32]) -> (r: bool)
    ensures
        r == p_empty_elem_tag()(s@),
{
    matches(s, &ends_empty_elem_tag, Ghost(p_empty_elem_tag()))
}

/// Ends of `alt(p_pi(), p_comment())`.
fn ends_items_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(p_pi(), p_comment()), r@),
{
    ends_alt(s, k, &ends_pi, &ends_comment, Ghost(p_pi()), Ghost(p_comment()))
}

/// Windowed: Ends of `alt(p_pi(), p_comment())`.
fn w_items_2(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, alt(p_pi(), p_comment()), r@),
{
    w_alt(s, k, &w_pi, &w_comment, Ghost(p_pi()), Ghost(p_comment()))
}

/// Ends of `alt(p_cd_sect(), alt(p_pi(), p_comment()))`.
fn ends_items_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(p_cd_sect(), alt(p_pi(), p_comment())), r@),
{
    ends_alt(s, k, &ends_cd_sect, &ends_items_2, Ghost(p_cd_sect()), Ghost(alt(p_pi(), p_comment())))
}

/// Windowed: Ends of `alt(p_cd_sect(), alt(p_pi(), p_comment()))`.
fn w_items_1(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, alt(p_cd_sect(), alt(p_pi(), p_comment())), r@),
{
    w_alt(s, k, &w_cd_sect, &w_items_2, Ghost(p_cd_sect()), Ghost(alt(p_pi(), p_comment())))
}

/// Ends of `Reference | CDSect | PI | Comment`.
pub fn ends_items(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment()))), r@),
{
    ends_alt(s, k, &ends_reference, &ends_items_1, Ghost(p_reference()), Ghost(alt(p_cd_sect(), alt(p_pi(), p_comment()))))
}

/// Windowed: Ends of `Reference | CDSect | PI | Comment`.
pub fn w_items(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment()))), r@),
{
    w_alt(s, k, &w_reference, &w_items_1, Ghost(p_reference()), Ghost(alt(p_cd_sect(), alt(p_pi(), p_comment()))))
}

// --- Productions [39] to [44] -----------------------------------------------------------------

/// [39] as a function of its inner `element`, for the generic depth lemmas.
pub open spec fn element_fn() -> spec_fn(Lang) -> Lang {
    tags_fn(p_stag(), p_empty_elem_tag())
}

/// Every string in [40] contains a `<`.
proof fn lemma_stag_marker()
    ensures
        has_marker(0x3C, p_stag()),
{
    reveal_strlit("<");
    let lt = str("<");
    assert(lt.len() == 1 && lt[0] == 0x3Cu32 && lt.last() == 0x3Cu32 && lt.drop_last().len() == 0);
    assert(count_of(0x3C, lt.drop_last()) == 0);
    assert(count_of(0x3C, lt) == 1);
    lemma_has_marker_lit(
        0x3C,
        str("<"),
        cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))),
    );
}

/// [39] nests in `<`: every inner `element` follows the `<` of a start-tag.
pub proof fn lemma_element_nests()
    ensures
        nests(0x3C, element_fn()),
{
    lemma_stag_marker();
    lemma_tags_nests(p_stag(), p_empty_elem_tag());
}

/// `element_at` is the generic depth iteration of [39].
pub proof fn lemma_element_at_iter(d: nat)
    ensures
        element_at(d) == iter_at(element_fn(), d),
    decreases d,
{
    if d > 0 {
        lemma_element_at_iter((d - 1) as nat);
    }
}

/// `p_element` is the generic union over depths of [39].
pub proof fn lemma_element_fix()
    ensures
        p_element() == fix(element_fn()),
{
    assert forall|t: Seq<u32>| #[trigger] p_element()(t) == fix(element_fn())(t) by {
        if p_element()(t) {
            let d = choose|d: nat| #[trigger] element_at(d)(t);
            lemma_element_at_iter(d);
            assert(iter_at(element_fn(), d)(t));
        }
        if fix(element_fn())(t) {
            let d = choose|d: nat| #[trigger] iter_at(element_fn(), d)(t);
            lemma_element_at_iter(d);
            assert(element_at(d)(t));
        }
    }
    assert(p_element() =~= fix(element_fn()));
}

/// **[39] holds as written**: the elements of any depth are exactly the strings that match
/// `EmptyElemTag | STag content ETag` with elements of any depth in the content.
pub proof fn lemma_element_fixpoint(t: Seq<u32>)
    ensures
        p_element()(t) == element_with(p_element())(t),
{
    lemma_element_nests();
    lemma_element_fix();
    lemma_fix_point(0x3C, element_fn(), t);
}

/// Executable: the number of `c` in `s`.
pub fn count_char(s: &[u32], c: u32) -> (r: usize)
    ensures
        r == count_of(c, s@),
{
    let mut n: usize = 0;
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s@.len(),
            n <= i,
            n == count_of(c, s@.subrange(0, i as int)),
        decreases s@.len() - i,
    {
        proof {
            let x = s@.subrange(0, i + 1);
            assert(x.drop_last() =~= s@.subrange(0, i as int));
            assert(x.last() == s@[i as int]);
        }
        if s[i] == c {
            n += 1;
        }
        i += 1;
    }
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    n
}

/// Ends of `content_items_with(it, e)`, with `e` decided by `fe`, `it` by `fitems` and
/// `CharData` by `fcd`.
pub fn ends_content_items_with<
    FE: Fn(&[u32], usize) -> Vec<bool>,
    FI: Fn(&[u32], usize) -> Vec<bool>,
    FC: Fn(&[u32], usize) -> Vec<bool>,
>(
    s: &[u32],
    k: usize,
    fe: &FE,
    Ghost(e): Ghost<Lang>,
    fitems: &FI,
    Ghost(it): Ghost<Lang>,
    fcd: &FC,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fe, s, e),
        ends_fn_at(fitems, s, it),
        ends_fn_at(fcd, s, p_char_data()),
    ensures
        is_ends(s@, k as int, content_items_with(it, e), r@),
{
    let ge: Ghost<Lang> = Ghost(e);
    let git: Ghost<Lang> = Ghost(it);
    let item = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fe, s, ge@),
            ends_fn_at(fitems, s, git@),
        ensures
            is_ends(s@, k as int, alt(ge@, git@), r@),
        { ends_alt(s, k, fe, fitems, ge, git) };
    let ocd = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcd, s, p_char_data()),
        ensures
            is_ends(s@, k as int, opt(p_char_data()), r@),
        { ends_opt(s, k, fcd, Ghost(p_char_data())) };
    let piece = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fe, s, ge@),
            ends_fn_at(fitems, s, git@),
            ends_fn_at(fcd, s, p_char_data()),
        ensures
            is_ends(s@, k as int, cat(alt(ge@, git@), opt(p_char_data())), r@),
        { ends_cat(s, k, &item, &ocd, Ghost(alt(ge@, git@)), Ghost(opt(p_char_data()))) };
    let pieces = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fe, s, ge@),
            ends_fn_at(fitems, s, git@),
            ends_fn_at(fcd, s, p_char_data()),
        ensures
            is_ends(s@, k as int, star(cat(alt(ge@, git@), opt(p_char_data()))), r@),
        { ends_star(s, k, &piece, Ghost(cat(alt(ge@, git@), opt(p_char_data())))) };
    ends_cat(
        s,
        k,
        &ocd,
        &pieces,
        Ghost(opt(p_char_data())),
        Ghost(star(cat(alt(e, git@), opt(p_char_data())))),
    )
}

/// Ends of [43] with the inner `element` decided by `fe`, and the other parts by
/// `fitems` (`Reference | CDSect | PI | Comment`) and `fcd` (`CharData`).
pub fn ends_content_with<
    FE: Fn(&[u32], usize) -> Vec<bool>,
    FI: Fn(&[u32], usize) -> Vec<bool>,
    FC: Fn(&[u32], usize) -> Vec<bool>,
>(
    s: &[u32],
    k: usize,
    fe: &FE,
    Ghost(e): Ghost<Lang>,
    fitems: &FI,
    fcd: &FC,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fe, s, e),
        ends_fn_at(fitems, s, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
        ends_fn_at(fcd, s, p_char_data()),
    ensures
        is_ends(s@, k as int, content_with(e), r@),
{
    proof {
        lemma_content_items(e);
    }
    ends_content_items_with(s, k, fe, Ghost(e), fitems, Ghost(content_items()), fcd)
}

/// For every start position in `s`, the ends of [39]: the generic depth table (`tags_table`)
/// with the tags of [40] and [44].
pub fn element_table(s: &[u32]) -> (t: Vec<Vec<bool>>)
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] t@[k]@),
{
    proof {
        lemma_stag_marker();
        lemma_element_fix();
    }
    w_tags_table(s, &w_stag, Ghost(p_stag()), &w_empty_elem_tag, Ghost(p_empty_elem_tag()))
}

/// Executable check for production [39] `element`.
pub fn is_element(s: &[u32]) -> (r: bool)
    ensures
        r == p_element()(s@),
{
    let t = element_table(s);
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    t[0][s.len()]
}

/// Executable check for production [43] `content`.
pub fn is_content(s: &[u32]) -> (r: bool)
    ensures
        r == p_content()(s@),
{
    let t = element_table(s);
    let el = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] t@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_element(), r@),
        { copy_ends_of(&t[k2]) };
    let e = ends_content_with(s, 0, &el, Ghost(p_element()), &ends_items, &ends_char_data);
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e[s.len()]
}

// --- Stopping early -------------------------------------------------------------------------

/// [39] decides each part of an input from its operand's verdicts on parts of that input.
pub proof fn lemma_element_local()
    ensures
        local(element_fn()),
{
    lemma_tags_local(p_stag(), p_empty_elem_tag());
}

/// Executable: two tables are equal.
fn tables_equal(a: &[Vec<bool>], b: &[Vec<bool>]) -> (r: bool)
    ensures
        r == (a@.len() == b@.len() && forall|k: int| 0 <= k < a@.len() ==> #[trigger] a@[k]@ == b@[k]@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut k: usize = 0;
    while k < a.len()
        invariant
            a@.len() == b@.len(),
            k <= a@.len(),
            forall|k2: int| 0 <= k2 < k ==> #[trigger] a@[k2]@ == b@[k2]@,
        decreases a@.len() - k,
    {
        let x = &a[k];
        let y = &b[k];
        if x.len() != y.len() {
            assert(a@[k as int]@.len() != b@[k as int]@.len());
            return false;
        }
        let mut j: usize = 0;
        while j < x.len()
            invariant
                a@.len() == b@.len(),
                k < a@.len(),
                x@ == a@[k as int]@,
                y@ == b@[k as int]@,
                forall|k2: int| 0 <= k2 < k ==> #[trigger] a@[k2]@ == b@[k2]@,
                x@.len() == y@.len(),
                j <= x@.len(),
                forall|j2: int| 0 <= j2 < j ==> x@[j2] == y@[j2],
            decreases x@.len() - j,
        {
            if x[j] != y[j] {
                assert(a@[k as int]@[j as int] != b@[k as int]@[j as int]);
                return false;
            }
            j += 1;
        }
        assert(x@ =~= y@);
        k += 1;
    }
    true
}

// --- WFC: Element Type Match ----------------------------------------------------------------

/// The constraint's production as a function of its inner `element`, for the depth lemmas.
pub open spec fn element_match_fn() -> spec_fn(Lang) -> Lang {
    |e: Lang| element_match_with(e)
}

/// The `STag content ETag` branch with matching names.
pub open spec fn matched_with(e: Lang) -> Lang {
    |s: Seq<u32>|
        exists|n: Seq<u32>|
            p_name_grammar()(n) && #[trigger] cat(stag_named(n), cat(content_with(e), etag_named(n)))(s)
}

proof fn lemma_match_split(e: Lang)
    ensures
        element_match_with(e) == alt(p_empty_elem_tag(), matched_with(e)),
{
    assert(element_match_with(e) =~= alt(p_empty_elem_tag(), matched_with(e)));
}

/// [43] with the inner `element` as `e` and the other items as `it`: `CharData? ((e | it)
/// CharData?)*`. [43] itself is `content_items_with(ITEMS, e)`, with `it` its
/// `Reference | CDSect | PI | Comment`.
pub open spec fn content_items_with(it: Lang, e: Lang) -> Lang {
    cat(opt(p_char_data()), star(cat(alt(e, it), opt(p_char_data()))))
}

/// `Reference | CDSect | PI | Comment`, the items of [43] other than `element`.
pub open spec fn content_items() -> Lang {
    alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))
}

pub proof fn lemma_content_items(e: Lang)
    ensures
        content_with(e) == content_items_with(content_items(), e),
{
}

pub proof fn lemma_content_items_sub(it: Lang, a: Lang, b: Lang, n: int)
    requires
        sub_within(0x3C, a, b, n),
    ensures
        sub_within(0x3C, content_items_with(it, a), content_items_with(it, b), n),
{
    let cd = opt(p_char_data());
    lemma_sub_refl(0x3C, it, n);
    lemma_sub_refl(0x3C, cd, n);
    lemma_sub_alt(0x3C, a, it, b, it, n);
    lemma_sub_cat(0x3C, alt(a, it), cd, alt(b, it), cd, n);
    lemma_sub_star(0x3C, cat(alt(a, it), cd), cat(alt(b, it), cd), n);
    lemma_sub_cat(0x3C, cd, star(cat(alt(a, it), cd)), cd, star(cat(alt(b, it), cd)), n);
}

pub proof fn lemma_content_items_inside(it: Lang, s: Seq<u32>, a: Lang, b: Lang)
    requires
        inside(s, a, b),
    ensures
        inside(s, content_items_with(it, a), content_items_with(it, b)),
{
    let cd = opt(p_char_data());
    lemma_inside_refl(s, it);
    lemma_inside_refl(s, cd);
    lemma_inside_alt(s, a, it, b, it);
    lemma_inside_cat(s, alt(a, it), cd, alt(b, it), cd);
    lemma_inside_star(s, cat(alt(a, it), cd), cat(alt(b, it), cd));
    lemma_inside_cat(s, cd, star(cat(alt(a, it), cd)), cd, star(cat(alt(b, it), cd)));
}

proof fn lemma_content_sub(a: Lang, b: Lang, n: int)
    requires
        sub_within(0x3C, a, b, n),
    ensures
        sub_within(0x3C, content_with(a), content_with(b), n),
{
    lemma_content_items(a);
    lemma_content_items(b);
    lemma_content_items_sub(content_items(), a, b, n);
}

proof fn lemma_content_inside(s: Seq<u32>, a: Lang, b: Lang)
    requires
        inside(s, a, b),
    ensures
        inside(s, content_with(a), content_with(b)),
{
    lemma_content_items(a);
    lemma_content_items(b);
    lemma_content_items_inside(content_items(), s, a, b);
}

proof fn lemma_stag_named_marker(nm: Seq<u32>)
    ensures
        has_marker(0x3C, stag_named(nm)),
{
    reveal_strlit("<");
    let lt = str("<");
    assert(lt.len() == 1 && lt[0] == 0x3Cu32 && lt.last() == 0x3Cu32 && lt.drop_last().len() == 0);
    assert(count_of(0x3C, lt.drop_last()) == 0);
    lemma_has_marker_lit(0x3C, str("<"), cat(lit(nm), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))));
}

/// The constraint's production nests in `<`.
pub proof fn lemma_element_match_nests()
    ensures
        nests(0x3C, element_match_fn()),
{
    assert forall|a: Lang, b: Lang, n: int| #[trigger] sub_within(0x3C, a, b, n) implies sub_within(
        0x3C,
        element_match_fn()(a),
        element_match_fn()(b),
        n + 1,
    ) by {
        lemma_content_sub(a, b, n);
        assert forall|t: Seq<u32>| count_of(0x3C, t) <= n + 1 && #[trigger] element_match_fn()(a)(t) implies element_match_fn()(b)(t) by {
            if !p_empty_elem_tag()(t) {
                let nm = choose|nm: Seq<u32>| p_name_grammar()(nm) && #[trigger] cat(stag_named(nm), cat(content_with(a), etag_named(nm)))(t);
                lemma_sub_refl(0x3C, etag_named(nm), n);
                lemma_sub_cat(0x3C, content_with(a), etag_named(nm), content_with(b), etag_named(nm), n);
                lemma_stag_named_marker(nm);
                lemma_sub_lead(0x3C, stag_named(nm), cat(content_with(a), etag_named(nm)), cat(content_with(b), etag_named(nm)), n);
                assert(cat(stag_named(nm), cat(content_with(b), etag_named(nm)))(t));
            }
        }
    }
}

/// The constraint's production is local.
pub proof fn lemma_element_match_local()
    ensures
        local(element_match_fn()),
{
    assert forall|s: Seq<u32>, a: Lang, b: Lang| #[trigger] inside(s, a, b) implies inside(
        s,
        element_match_fn()(a),
        element_match_fn()(b),
    ) by {
        lemma_content_inside(s, a, b);
        assert forall|i: int, j: int| 0 <= i <= j <= s.len() && #[trigger] element_match_fn()(a)(s.subrange(i, j)) implies element_match_fn()(b)(s.subrange(i, j)) by {
            let t = s.subrange(i, j);
            if !p_empty_elem_tag()(t) {
                let nm = choose|nm: Seq<u32>| p_name_grammar()(nm) && #[trigger] cat(stag_named(nm), cat(content_with(a), etag_named(nm)))(t);
                lemma_inside_refl(s, etag_named(nm));
                lemma_inside_refl(s, stag_named(nm));
                lemma_inside_cat(s, content_with(a), etag_named(nm), content_with(b), etag_named(nm));
                lemma_inside_cat(s, stag_named(nm), cat(content_with(a), etag_named(nm)), stag_named(nm), cat(content_with(b), etag_named(nm)));
                assert(cat(stag_named(nm), cat(content_with(b), etag_named(nm)))(t));
            }
        }
    }
}

pub proof fn lemma_element_match_at_iter(d: nat)
    ensures
        element_match_at(d) == iter_at(element_match_fn(), d),
    decreases d,
{
    if d > 0 {
        lemma_element_match_at_iter((d - 1) as nat);
    }
}

pub proof fn lemma_element_match_fix()
    ensures
        wfc_element_type_match() == fix(element_match_fn()),
{
    assert forall|t: Seq<u32>| #[trigger] wfc_element_type_match()(t) == fix(element_match_fn())(t) by {
        if wfc_element_type_match()(t) {
            let d = choose|d: nat| #[trigger] element_match_at(d)(t);
            lemma_element_match_at_iter(d);
            assert(iter_at(element_match_fn(), d)(t));
        }
        if fix(element_match_fn())(t) {
            let d = choose|d: nat| #[trigger] iter_at(element_match_fn(), d)(t);
            lemma_element_match_at_iter(d);
            assert(element_match_at(d)(t));
        }
    }
    assert(wfc_element_type_match() =~= fix(element_match_fn()));
}

/// **The constraint holds at every level**: an element satisfies Element Type Match
/// exactly when it is an empty-element tag, or a start-tag, content and end-tag with the same
/// `Name` whose content's elements all satisfy it.
pub proof fn lemma_element_match_fixpoint(t: Seq<u32>)
    ensures
        wfc_element_type_match()(t) == element_match_with(wfc_element_type_match())(t),
{
    lemma_element_match_nests();
    lemma_element_match_fix();
    lemma_fix_point(0x3C, element_match_fn(), t);
}

// The Name after `<` is the longest run of name characters there: the character after a
// start-tag's Name is whitespace or `>`, never a name character.

/// The part of [40] after the Name starts with a character that is not a `NameChar`.
proof fn lemma_stag_rest_first(x: Seq<u32>)
    requires
        cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))(x),
    ensures
        x.len() > 0 && !p_name_char(x[0]),
{
    reveal_strlit(">");
    let i = choose|i: int| 0 <= i <= x.len() && star(cat(p_s(), p_attribute()))(x.subrange(0, i)) && cat(opt(p_s()), lit(str(">")))(x.subrange(i, x.len() as int));
    if i > 0 {
        let y = x.subrange(0, i);
        let j = choose|j: int| 1 <= j <= y.len() && #[trigger] cat(p_s(), p_attribute())(y.subrange(0, j)) && in_star(cat(p_s(), p_attribute()), y.subrange(j, y.len() as int));
        let piece = y.subrange(0, j);
        let q = choose|q: int| 0 <= q <= piece.len() && p_s()(piece.subrange(0, q)) && p_attribute()(piece.subrange(q, piece.len() as int));
        lemma_plus_class(space(), piece.subrange(0, q));
        assert(piece.subrange(0, q)[0] == x[0]);
        assert(space()(x[0]));
    } else {
        let z = x.subrange(0, x.len() as int);
        assert(z =~= x);
        let q = choose|q: int| 0 <= q <= z.len() && opt(p_s())(z.subrange(0, q)) && lit(str(">"))(z.subrange(q, z.len() as int));
        if q > 0 {
            lemma_plus_class(space(), z.subrange(0, q));
            assert(z.subrange(0, q)[0] == x[0]);
        } else {
            assert(z.subrange(q, z.len() as int) =~= z);
            assert(x[0] == 0x3Eu32);
        }
    }
}

/// A start-tag with Name `nm`: `<`, then `nm`, then a character that is not a `NameChar`.
proof fn lemma_stag_named_shape(x: Seq<u32>, nm: Seq<u32>)
    requires
        stag_named(nm)(x),
    ensures
        x.len() >= nm.len() + 2,
        x[0] == 0x3Cu32,
        x.subrange(1, 1 + nm.len() as int) == nm,
        !p_name_char(x[1 + nm.len() as int]),
{
    reveal_strlit("<");
    let rest = cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))));
    let i1 = choose|i: int| 0 <= i <= x.len() && lit(str("<"))(x.subrange(0, i)) && cat(lit(nm), rest)(x.subrange(i, x.len() as int));
    assert(str("<").len() == 1);
    assert(x.subrange(0, i1).len() == i1);
    assert(i1 == 1);
    assert(x.subrange(0, 1)[0] == x[0]);
    let y = x.subrange(1, x.len() as int);
    let i2 = choose|i: int| 0 <= i <= y.len() && lit(nm)(y.subrange(0, i)) && rest(y.subrange(i, y.len() as int));
    assert(i2 == nm.len());
    lemma_stag_rest_first(y.subrange(i2, y.len() as int));
    assert(y.subrange(i2, y.len() as int)[0] == x[1 + nm.len() as int]);
    assert(y.subrange(0, i2) =~= x.subrange(1, 1 + nm.len() as int));
}

/// Executable: the end of the run of `NameChar`s from `i`.
pub fn name_run(s: &[u32], i: usize) -> (r: usize)
    requires
        i <= s@.len(),
    ensures
        i <= r <= s@.len(),
        forall|q: int| i <= q < r ==> p_name_char(#[trigger] s@[q]),
        r < s@.len() ==> !p_name_char(s@[r as int]),
{
    let mut r = i;
    while r < s.len() && is_name_char(s[r])
        invariant
            i <= r <= s@.len(),
            forall|q: int| i <= q < r ==> p_name_char(#[trigger] s@[q]),
        decreases s@.len() - r,
    {
        r += 1;
    }
    r
}

/// Ends of [40] with its Name fixed to `n`.
fn ends_stag_named(s: &[u32], k: usize, n: &[u32]) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, stag_named(n@), r@),
{
    let ln = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, lit(n@), r@),
        { ends_lit(s, k, n) };
    ends_cat5(
        s,
        k,
        &ends_lit_x3c,
        &ln,
        &ends_atts,
        &ends_opt_s,
        &ends_lit_x3e,
        Ghost(lit(str("<"))),
        Ghost(lit(n@)),
        Ghost(star(cat(p_s(), p_attribute()))),
        Ghost(opt(p_s())),
        Ghost(lit(str(">"))),
    )
}

/// Ends of [42] with its Name fixed to `n`.
fn ends_etag_named(s: &[u32], k: usize, n: &[u32]) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, etag_named(n@), r@),
{
    let ln = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, lit(n@), r@),
        { ends_lit(s, k, n) };
    ends_cat4(
        s,
        k,
        &ends_lit_x3c_x2f,
        &ln,
        &ends_opt_s,
        &ends_lit_x3e,
        Ghost(lit(str("</"))),
        Ghost(lit(n@)),
        Ghost(opt(p_s())),
        Ghost(lit(str(">"))),
    )
}

/// A matched-names element at `k` takes its Name from the run of `NameChar`s after `<`.
proof fn lemma_matched_name(s: Seq<u32>, k: int, end: int, j: int, e: Lang)
    requires
        0 <= k < end <= s.len(),
        forall|q: int| k + 1 <= q < end ==> p_name_char(#[trigger] s[q]),
        end < s.len() ==> !p_name_char(s[end]),
        k <= j <= s.len(),
        matched_with(e)(s.subrange(k, j)),
    ensures
        p_name_grammar()(s.subrange(k + 1, end)),
        cat(stag_named(s.subrange(k + 1, end)), cat(content_with(e), etag_named(s.subrange(k + 1, end))))(s.subrange(k, j)),
{
    let x = s.subrange(k, j);
    let nm = choose|nm: Seq<u32>| p_name_grammar()(nm) && #[trigger] cat(stag_named(nm), cat(content_with(e), etag_named(nm)))(x);
    let i = choose|i: int| 0 <= i <= x.len() && stag_named(nm)(x.subrange(0, i)) && cat(content_with(e), etag_named(nm))(x.subrange(i, x.len() as int));
    let st_x = x.subrange(0, i);
    lemma_stag_named_shape(st_x, nm);
    lemma_name_grammar(nm);
    let m = nm.len() as int;
    assert forall|q: int| 0 <= q < m implies #[trigger] s[k + 1 + q] == nm[q] by {
        assert(st_x.subrange(1, 1 + m)[q] == st_x[1 + q]);
    }
    assert(st_x[1 + m] == s[k + 1 + m]);
    assert(p_name_char(nm[0]));
    assert forall|q: int| 0 <= q < m implies p_name_char(#[trigger] nm[q]) by {
        if q > 0 {
            assert(p_name_char(nm[q]));
        }
    }
    if end < k + 1 + m {
        assert(s[end] == nm[end - k - 1]);
        assert(p_name_char(nm[end - k - 1]));
    }
    if end > k + 1 + m {
        assert(p_name_char(s[k + 1 + m]));
    }
    assert(end == k + 1 + m);
    assert(nm =~= s.subrange(k + 1, end));
}

/// Ends of the matched-names branch, with the inner `element` decided by `fe`.
fn ends_matched_with<
    FE: Fn(&[u32], usize) -> Vec<bool>,
    FI: Fn(&[u32], usize) -> Vec<bool>,
    FC: Fn(&[u32], usize) -> Vec<bool>,
>(
    s: &[u32],
    k: usize,
    fe: &FE,
    Ghost(e): Ghost<Lang>,
    fitems: &FI,
    fcd: &FC,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fe, s, e),
        ends_fn_at(fitems, s, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
        ends_fn_at(fcd, s, p_char_data()),
    ensures
        is_ends(s@, k as int, matched_with(e), r@),
{
    if !(k < s.len() && s[k] == 0x3C) {
        let r = no_ends(s);
        proof {
            assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (k <= j && matched_with(e)(s@.subrange(k as int, j)))) by {
                if k <= j && matched_with(e)(s@.subrange(k as int, j)) {
                    let x = s@.subrange(k as int, j);
                    let nm = choose|nm: Seq<u32>| p_name_grammar()(nm) && #[trigger] cat(stag_named(nm), cat(content_with(e), etag_named(nm)))(x);
                    let i = choose|i: int| 0 <= i <= x.len() && stag_named(nm)(x.subrange(0, i)) && cat(content_with(e), etag_named(nm))(x.subrange(i, x.len() as int));
                    lemma_stag_named_shape(x.subrange(0, i), nm);
                    assert(x.subrange(0, i)[0] == s@[k as int]);
                }
            }
        }
        return r;
    }
    let end = name_run(s, k + 1);
    let n = slice_subrange(s, k + 1, end);
    let is_n = is_name(n);
    proof {
        lemma_name_grammar(n@);
    }
    let ge: Ghost<Lang> = Ghost(e);
    let st = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, stag_named(n@), r@),
        { ends_stag_named(s, k, n) };
    let ct = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fe, s, ge@),
            ends_fn_at(fitems, s, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
            ends_fn_at(fcd, s, p_char_data()),
        ensures
            is_ends(s@, k as int, content_with(ge@), r@),
        { ends_content_with(s, k, fe, ge, fitems, fcd) };
    let et = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, etag_named(n@), r@),
        { ends_etag_named(s, k, n) };
    let r = if is_n {
        ends_cat3(s, k, &st, &ct, &et, Ghost(stag_named(n@)), Ghost(content_with(e)), Ghost(etag_named(n@)))
    } else {
        no_ends(s)
    };
    proof {
        assert(n@ == s@.subrange(k + 1, end as int));
        assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (k <= j && matched_with(e)(s@.subrange(k as int, j)))) by {
            if k <= j && matched_with(e)(s@.subrange(k as int, j)) {
                lemma_matched_name(s@, k as int, end as int, j, e);
            }
            if is_n && r@[j] {
                assert(cat(stag_named(n@), cat(content_with(e), etag_named(n@)))(s@.subrange(k as int, j)));
            }
        }
    }
    r
}

/// Ends of the constraint's production, with the inner `element` decided by `fe`.
fn ends_element_match_with<
    FE: Fn(&[u32], usize) -> Vec<bool>,
    FM: Fn(&[u32], usize) -> Vec<bool>,
    FI: Fn(&[u32], usize) -> Vec<bool>,
    FC: Fn(&[u32], usize) -> Vec<bool>,
>(
    s: &[u32],
    k: usize,
    fe: &FE,
    Ghost(e): Ghost<Lang>,
    fempty: &FM,
    fitems: &FI,
    fcd: &FC,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fe, s, e),
        ends_fn_at(fempty, s, p_empty_elem_tag()),
        ends_fn_at(fitems, s, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
        ends_fn_at(fcd, s, p_char_data()),
    ensures
        is_ends(s@, k as int, element_match_with(e), r@),
{
    proof {
        lemma_match_split(e);
    }
    let ge: Ghost<Lang> = Ghost(e);
    let m = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fe, s, ge@),
            ends_fn_at(fitems, s, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
            ends_fn_at(fcd, s, p_char_data()),
        ensures
            is_ends(s@, k as int, matched_with(ge@), r@),
        { ends_matched_with(s, k, fe, ge, fitems, fcd) };
    ends_alt(s, k, fempty, &m, Ghost(p_empty_elem_tag()), Ghost(matched_with(e)))
}

/// For every start position, the ends of `element_match_at(d + 1)` from the table for `d`.
fn element_match_step<
    FM: Fn(&[u32], usize) -> Vec<bool>,
    FI: Fn(&[u32], usize) -> Vec<bool>,
    FC: Fn(&[u32], usize) -> Vec<bool>,
>(
    s: &[u32],
    prev: &[Vec<bool>],
    Ghost(d): Ghost<nat>,
    fempty: &FM,
    fitems: &FI,
    fcd: &FC,
) -> (t: Vec<Vec<bool>>)
    requires
        prev@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, element_match_at(d), #[trigger] prev@[k]@),
        ends_fn_at(fempty, s, p_empty_elem_tag()),
        ends_fn_at(fitems, s, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
        ends_fn_at(fcd, s, p_char_data()),
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, element_match_at(d + 1), #[trigger] t@[k]@),
{
    let _gd: Ghost<nat> = Ghost(d);
    let look = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            prev@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, element_match_at(_gd@), #[trigger] prev@[k]@),
        ensures
            is_ends(_s2@, k2 as int, element_match_at(_gd@), r@),
        { copy_ends_of(&prev[k2]) };
    assert(element_match_at(d + 1) == element_match_with(element_match_at(d)));
    assert forall|k2: usize| k2 <= s@.len() implies #[trigger] look.requires((s, k2)) by {}
    assert forall|k2: usize, r: Vec<bool>| k2 <= s@.len() && #[trigger] look.ensures((s, k2), r) implies is_ends(s@, k2 as int, element_match_at(_gd@), r@) by {}
    let mut t: Vec<Vec<bool>> = Vec::new();
    let mut k: usize = 0;
    while k < prev.len()
        invariant
            ends_fn_at(&look, s, element_match_at(_gd@)),
            k <= prev@.len(),
            t@.len() == k,
            _gd@ == d,
            element_match_at(d + 1) == element_match_with(element_match_at(_gd@)),
            prev@.len() == s@.len() + 1,
            ends_fn_at(fempty, s, p_empty_elem_tag()),
            ends_fn_at(fitems, s, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
            ends_fn_at(fcd, s, p_char_data()),
            forall|k2: int| 0 <= k2 < k ==> is_ends(s@, k2, element_match_at(d + 1), #[trigger] t@[k2]@),
        decreases prev@.len() - k,
    {
        let e = ends_element_match_with(s, k, &look, Ghost(element_match_at(_gd@)), fempty, fitems, fcd);
        t.push(e);
        k += 1;
    }
    t
}

/// If the tables for depths `d` and `d + 1` are equal, the one for `d` serves any deeper `e`.
proof fn lemma_element_match_stable(s: Seq<u32>, t: Seq<Vec<bool>>, next: Seq<Vec<bool>>, d: nat, e: nat)
    requires
        d <= e,
        t.len() == s.len() + 1,
        next.len() == s.len() + 1,
        forall|k: int| 0 <= k <= s.len() ==> #[trigger] t[k]@ == next[k]@,
        forall|k: int| 0 <= k <= s.len() ==> is_ends(s, k, element_match_at(d), #[trigger] t[k]@),
        forall|k: int| 0 <= k <= s.len() ==> is_ends(s, k, element_match_at(d + 1), #[trigger] next[k]@),
    ensures
        forall|k: int| 0 <= k <= s.len() ==> is_ends(s, k, element_match_at(e), #[trigger] t[k]@),
{
    lemma_element_match_at_iter(d);
    lemma_element_match_at_iter(d + 1);
    lemma_element_match_at_iter(e);
    assert forall|i: int, j: int| 0 <= i <= j <= s.len() implies element_match_at(d)(s.subrange(i, j)) == element_match_at(d + 1)(#[trigger] s.subrange(i, j)) by {
        assert(is_ends(s, i, element_match_at(d), t[i]@));
        assert(is_ends(s, i, element_match_at(d + 1), next[i]@));
        assert(t[i]@[j] == next[i]@[j]);
    }
    assert(agree_in(s, iter_at(element_match_fn(), d), iter_at(element_match_fn(), d + 1)));
    lemma_element_match_local();
    lemma_iter_stable(element_match_fn(), s, d, e);
    assert forall|k: int| 0 <= k <= s.len() implies is_ends(s, k, element_match_at(e), #[trigger] t[k]@) by {
        assert(is_ends(s, k, element_match_at(d), t[k]@));
        assert forall|j: int| 0 <= j <= s.len() implies (#[trigger] t[k]@[j] <==> (k <= j && element_match_at(e)(s.subrange(k, j)))) by {
            if k <= j {
                assert(element_match_at(d)(s.subrange(k, j)) == element_match_at(e)(s.subrange(k, j)));
            }
        }
    }
}

/// For every start position, the ends of the constraint's language.
pub fn element_match_table(s: &[u32]) -> (t: Vec<Vec<bool>>)
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, wfc_element_type_match(), #[trigger] t@[k]@),
{
    let tempty = table_of(s, &ends_empty_elem_tag, Ghost(p_empty_elem_tag()));
    let titems = table_of(s, &ends_items, Ghost(alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))));
    let tcd = table_of(s, &ends_char_data, Ghost(p_char_data()));
    let lempty = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tempty@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_empty_elem_tag(), #[trigger] tempty@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_empty_elem_tag(), r@),
        { copy_ends_of(&tempty[k2]) };
    let litems = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            titems@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment()))), #[trigger] titems@[k]@),
        ensures
            is_ends(_s2@, k2 as int, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment()))), r@),
        { copy_ends_of(&titems[k2]) };
    let lcd = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tcd@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_char_data(), #[trigger] tcd@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_char_data(), r@),
        { copy_ends_of(&tcd[k2]) };
    let z = no_ends(s);
    let _zl = z.len();
    let c = count_char(s, 0x3C);
    proof {
        lemma_count_len(0x3C, s@);
    }
    let mut t: Vec<Vec<bool>> = Vec::new();
    let mut k: usize = 0;
    while k < z.len()
        invariant
            z@.len() == s@.len() + 1,
            k <= z@.len(),
            t@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> is_ends(s@, k2, element_match_at(0), #[trigger] t@[k2]@),
        decreases z@.len() - k,
    {
        let r = no_ends(s);
        t.push(r);
        k += 1;
    }
    let mut i: usize = 0;
    let mut stable = false;
    while i < c + 1 && !stable
        invariant
            i <= c + 1,
            c + 1 <= usize::MAX,
            t@.len() == s@.len() + 1,
            forall|k2: int| 0 <= k2 <= s@.len() ==> is_ends(s@, k2, element_match_at(i as nat), #[trigger] t@[k2]@),
            stable ==> forall|k2: int| 0 <= k2 <= s@.len() ==> is_ends(s@, k2, element_match_at((c + 1) as nat), #[trigger] t@[k2]@),
            ends_fn_at(&lempty, s, p_empty_elem_tag()),
            ends_fn_at(&litems, s, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
            ends_fn_at(&lcd, s, p_char_data()),
        decreases c + 1 - i, if stable { 0int } else { 1int },
    {
        let next = element_match_step(s, &t, Ghost(i as nat), &lempty, &litems, &lcd);
        if tables_equal(&next, &t) {
            proof {
                lemma_element_match_stable(s@, t@, next@, i as nat, (c + 1) as nat);
            }
            stable = true;
        } else {
            t = next;
            i += 1;
        }
    }
    proof {
        lemma_element_match_nests();
        lemma_element_match_fix();
        lemma_fix_in_input(0x3C, element_match_fn(), s@, (c + 1) as nat);
        lemma_element_match_at_iter((c + 1) as nat);
        assert forall|k: int| 0 <= k <= s@.len() implies is_ends(s@, k, wfc_element_type_match(), #[trigger] t@[k]@) by {
            assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] t@[k]@[j] <==> (k <= j && wfc_element_type_match()(s@.subrange(k, j)))) by {
                if k <= j {
                    assert(wfc_element_type_match()(s@.subrange(k, j)) == element_match_at((c + 1) as nat)(s@.subrange(k, j)));
                }
            }
        }
    }
    t
}

/// Executable check for the language of WFC Element Type Match.
pub fn is_element_type_match(s: &[u32]) -> (r: bool)
    ensures
        r == wfc_element_type_match()(s@),
{
    let t = element_match_table(s);
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    t[0][s.len()]
}

/// Executable check for [43] `content` whose elements satisfy WFC Element Type Match at every
/// depth (`content_with(wfc_element_type_match())`): a replacement text read in content, for
/// `tree::entities_element_type_match` (ledger 0042).
pub fn is_content_type_match(s: &[u32]) -> (r: bool)
    ensures
        r == content_with(wfc_element_type_match())(s@),
{
    let t = element_match_table(s);
    let el = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, wfc_element_type_match(), #[trigger] t@[k]@),
        ensures
            is_ends(_s2@, k2 as int, wfc_element_type_match(), r@),
        { copy_ends_of(&t[k2]) };
    let e = ends_content_with(s, 0, &el, Ghost(wfc_element_type_match()), &ends_items, &ends_char_data);
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e[s.len()]
}

/// Executable check of an element: [39], then WFC Element Type Match.
pub fn check_element(s: &[u32]) -> (r: WfResult)
    ensures
        r == spec_element_result(s@),
{
    if !is_element(s) {
        WfResult::NotWellFormed(Rule::P39Element)
    } else if !is_element_type_match(s) {
        WfResult::NotWellFormed(Rule::WfcElementTypeMatch)
    } else {
        WfResult::WellFormed
    }
}

// --- [39] with other tags -------------------------------------------------------------------

// The constraints on tags (Unique Att Spec) restrict [39] by replacing its start-tag and
// empty-element tag languages. The depth table below works for any such pair.

/// [39] with its start-tag language `st`, empty-element tag language `em` and the other
/// items of its content `it`, as a function of its inner `element`.
pub open spec fn tags_items_fn(st: Lang, em: Lang, it: Lang) -> spec_fn(Lang) -> Lang {
    |e: Lang| alt(em, cat(st, cat(content_items_with(it, e), p_etag())))
}

/// [39] with its start-tag language `st` and empty-element tag language `em`, as a function
/// of its inner `element`.
pub open spec fn tags_fn(st: Lang, em: Lang) -> spec_fn(Lang) -> Lang {
    tags_items_fn(st, em, content_items())
}

/// Ends of `content_items_with(it, e)`, with `e` decided by `fe`, `it` by `fitems` and
/// `CharData` by `fcd`.
pub fn w_content_items_with<
    FE: Fn(&[u32], usize) -> Ends,
    FI: Fn(&[u32], usize) -> Ends,
    FC: Fn(&[u32], usize) -> Ends,
>(
    s: &[u32],
    k: usize,
    fe: &FE,
    Ghost(e): Ghost<Lang>,
    fitems: &FI,
    Ghost(it): Ghost<Lang>,
    fcd: &FC,
) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(fe, s, e),
        wends_fn_at(fitems, s, it),
        wends_fn_at(fcd, s, p_char_data()),
    ensures
        r.wf(),
        is_ends(s@, k as int, content_items_with(it, e), r@),
{
    let ge: Ghost<Lang> = Ghost(e);
    let git: Ghost<Lang> = Ghost(it);
    let item = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fe, s, ge@),
            wends_fn_at(fitems, s, git@),
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(ge@, git@), r@),
        { w_alt(s, k, fe, fitems, ge, git) };
    let ocd = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fcd, s, p_char_data()),
        ensures
            r.wf(),
            is_ends(s@, k as int, opt(p_char_data()), r@),
        { w_opt(s, k, fcd, Ghost(p_char_data())) };
    let piece = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fe, s, ge@),
            wends_fn_at(fitems, s, git@),
            wends_fn_at(fcd, s, p_char_data()),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(alt(ge@, git@), opt(p_char_data())), r@),
        { w_cat(s, k, &item, &ocd, Ghost(alt(ge@, git@)), Ghost(opt(p_char_data()))) };
    let pieces = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fe, s, ge@),
            wends_fn_at(fitems, s, git@),
            wends_fn_at(fcd, s, p_char_data()),
        ensures
            r.wf(),
            is_ends(s@, k as int, star(cat(alt(ge@, git@), opt(p_char_data()))), r@),
        { w_star(s, k, &piece, Ghost(cat(alt(ge@, git@), opt(p_char_data())))) };
    w_cat(
        s,
        k,
        &ocd,
        &pieces,
        Ghost(opt(p_char_data())),
        Ghost(star(cat(alt(e, git@), opt(p_char_data())))),
    )
}

/// Ends of [39] with other tags, with the inner `element` decided by `fe`.
#[allow(clippy::too_many_arguments)]
fn w_tags_items_with<
    FE: Fn(&[u32], usize) -> Ends,
    FS: Fn(&[u32], usize) -> Ends,
    FT: Fn(&[u32], usize) -> Ends,
    FM: Fn(&[u32], usize) -> Ends,
    FI: Fn(&[u32], usize) -> Ends,
    FC: Fn(&[u32], usize) -> Ends,
>(
    s: &[u32],
    k: usize,
    fe: &FE,
    Ghost(e): Ghost<Lang>,
    fstag: &FS,
    Ghost(st): Ghost<Lang>,
    fetag: &FT,
    fempty: &FM,
    Ghost(em): Ghost<Lang>,
    fitems: &FI,
    Ghost(it): Ghost<Lang>,
    fcd: &FC,
) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(fe, s, e),
        wends_fn_at(fstag, s, st),
        wends_fn_at(fetag, s, p_etag()),
        wends_fn_at(fempty, s, em),
        wends_fn_at(fitems, s, it),
        wends_fn_at(fcd, s, p_char_data()),
    ensures
        r.wf(),
        is_ends(s@, k as int, tags_items_fn(st, em, it)(e), r@),
{
    let ge: Ghost<Lang> = Ghost(e);
    let git: Ghost<Lang> = Ghost(it);
    let gst: Ghost<Lang> = Ghost(st);
    let content = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fe, s, ge@),
            wends_fn_at(fitems, s, git@),
            wends_fn_at(fcd, s, p_char_data()),
        ensures
            r.wf(),
            is_ends(s@, k as int, content_items_with(git@, ge@), r@),
        { w_content_items_with(s, k, fe, ge, fitems, git, fcd) };
    let full = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fe, s, ge@),
            wends_fn_at(fitems, s, git@),
            wends_fn_at(fcd, s, p_char_data()),
            wends_fn_at(fstag, s, gst@),
            wends_fn_at(fetag, s, p_etag()),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(gst@, cat(content_items_with(git@, ge@), p_etag())), r@),
        { w_cat3(s, k, fstag, &content, fetag, gst, Ghost(content_items_with(git@, ge@)), Ghost(p_etag())) };
    w_alt(s, k, fempty, &full, Ghost(em), Ghost(cat(st, cat(content_items_with(it, e), p_etag()))))
}

/// For every start position, the ends of depth `d + 1` of [39] with other tags, from the
/// table for depth `d`.
#[allow(clippy::too_many_arguments)]
fn w_tags_items_table_step<
    FS: Fn(&[u32], usize) -> Ends,
    FT: Fn(&[u32], usize) -> Ends,
    FM: Fn(&[u32], usize) -> Ends,
    FI: Fn(&[u32], usize) -> Ends,
    FC: Fn(&[u32], usize) -> Ends,
>(
    s: &[u32],
    prev: &[Ends],
    Ghost(d): Ghost<nat>,
    fstag: &FS,
    Ghost(st): Ghost<Lang>,
    fetag: &FT,
    fempty: &FM,
    Ghost(em): Ghost<Lang>,
    fitems: &FI,
    Ghost(it): Ghost<Lang>,
    fcd: &FC,
) -> (t: Vec<Ends>)
    requires
        s@.len() < usize::MAX,
        prev@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] prev@[k]).wf() && is_ends(s@, k, iter_at(tags_items_fn(st, em, it), d), prev@[k]@),
        wends_fn_at(fstag, s, st),
        wends_fn_at(fetag, s, p_etag()),
        wends_fn_at(fempty, s, em),
        wends_fn_at(fitems, s, it),
        wends_fn_at(fcd, s, p_char_data()),
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] t@[k]).wf() && is_ends(s@, k, iter_at(tags_items_fn(st, em, it), d + 1), t@[k]@),
{
    let _gl: Ghost<Lang> = Ghost(iter_at(tags_items_fn(st, em, it), d));
    let look = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len() < usize::MAX,
            prev@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] prev@[k]).wf() && is_ends(s@, k, _gl@, prev@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, _gl@, r@),
        { prev[k2].copy() };
    assert(iter_at(tags_items_fn(st, em, it), d + 1) == tags_items_fn(st, em, it)(iter_at(tags_items_fn(st, em, it), d)));
    assert forall|k2: usize| k2 <= s@.len() implies #[trigger] look.requires((s, k2)) by {}
    assert forall|k2: usize, r: Ends| k2 <= s@.len() && #[trigger] look.ensures((s, k2), r) implies r.wf() && is_ends(s@, k2 as int, _gl@, r@) by {}
    let mut t: Vec<Ends> = Vec::new();
    let mut k: usize = 0;
    while k < prev.len()
        invariant
            s@.len() < usize::MAX,
            wends_fn_at(&look, s, _gl@),
            k <= prev@.len(),
            t@.len() == k,
            _gl@ == iter_at(tags_items_fn(st, em, it), d),
            iter_at(tags_items_fn(st, em, it), d + 1) == tags_items_fn(st, em, it)(_gl@),
            prev@.len() == s@.len() + 1,
            wends_fn_at(fstag, s, st),
            wends_fn_at(fetag, s, p_etag()),
            wends_fn_at(fempty, s, em),
            wends_fn_at(fitems, s, it),
            wends_fn_at(fcd, s, p_char_data()),
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] t@[k2]).wf() && is_ends(s@, k2, iter_at(tags_items_fn(st, em, it), d + 1), t@[k2]@),
        decreases prev@.len() - k,
    {
        let e = w_tags_items_with(s, k, &look, Ghost(_gl@), fstag, Ghost(st), fetag, fempty, Ghost(em), fitems, Ghost(it), fcd);
        t.push(e);
        k += 1;
    }
    t
}

/// Executable: two windowed tables are equal entry by entry (`same_ends` on each row).
fn w_tables_equal(a: &[Ends], b: &[Ends]) -> (r: bool)
    requires
        a@.len() == b@.len(),
        forall|k: int| 0 <= k < a@.len() ==> (#[trigger] a@[k]).wf(),
        forall|k: int| 0 <= k < b@.len() ==> (#[trigger] b@[k]).wf(),
        forall|k: int| 0 <= k < a@.len() ==> (#[trigger] a@[k]).n == b@[k].n,
    ensures
        r == (forall|k: int| 0 <= k < a@.len() ==> #[trigger] a@[k]@ == b@[k]@),
{
    let mut k: usize = 0;
    while k < a.len()
        invariant
            a@.len() == b@.len(),
            forall|k2: int| 0 <= k2 < a@.len() ==> (#[trigger] a@[k2]).wf(),
            forall|k2: int| 0 <= k2 < b@.len() ==> (#[trigger] b@[k2]).wf(),
            forall|k2: int| 0 <= k2 < a@.len() ==> (#[trigger] a@[k2]).n == b@[k2].n,
            k <= a@.len(),
            forall|k2: int| 0 <= k2 < k ==> #[trigger] a@[k2]@ == b@[k2]@,
        decreases a@.len() - k,
    {
        if !same_ends(&a[k], &b[k]) {
            return false;
        }
        k += 1;
    }
    true
}

/// `lemma_tags_items_stable` for windowed tables.
proof fn lemma_tags_items_stable_w(st: Lang, em: Lang, it: Lang, s: Seq<u32>, t: Seq<Ends>, next: Seq<Ends>, d: nat, e: nat)
    requires
        d <= e,
        t.len() == s.len() + 1,
        next.len() == s.len() + 1,
        forall|k: int| 0 <= k <= s.len() ==> #[trigger] t[k]@ == next[k]@,
        forall|k: int| 0 <= k <= s.len() ==> is_ends(s, k, iter_at(tags_items_fn(st, em, it), d), #[trigger] t[k]@),
        forall|k: int| 0 <= k <= s.len() ==> is_ends(s, k, iter_at(tags_items_fn(st, em, it), d + 1), #[trigger] next[k]@),
    ensures
        forall|k: int| 0 <= k <= s.len() ==> is_ends(s, k, iter_at(tags_items_fn(st, em, it), e), #[trigger] t[k]@),
{
    let f = tags_items_fn(st, em, it);
    assert forall|i: int, j: int| 0 <= i <= j <= s.len() implies iter_at(f, d)(s.subrange(i, j)) == iter_at(f, d + 1)(#[trigger] s.subrange(i, j)) by {
        assert(is_ends(s, i, iter_at(f, d), t[i]@));
        assert(is_ends(s, i, iter_at(f, d + 1), next[i]@));
        assert(t[i]@[j] == next[i]@[j]);
    }
    assert(agree_in(s, iter_at(f, d), iter_at(f, d + 1)));
    lemma_tags_items_local(st, em, it);
    lemma_iter_stable(f, s, d, e);
    assert forall|k: int| 0 <= k <= s.len() implies is_ends(s, k, iter_at(f, e), #[trigger] t[k]@) by {
        assert(is_ends(s, k, iter_at(f, d), t[k]@));
        assert forall|j: int| 0 <= j <= s.len() implies (#[trigger] t[k]@[j] <==> (k <= j && iter_at(f, e)(s.subrange(k, j)))) by {
            if k <= j {
                assert(iter_at(f, d)(s.subrange(k, j)) == iter_at(f, e)(s.subrange(k, j)));
            }
        }
    }
}

/// The windowed [39] depth table (decision 0015): `tags_items_table` with windowed tag and item
/// operands, its lookup tables and depth iteration over windows, its rows widened at the end.
pub fn w_tags_items_table<
    FS: Fn(&[u32], usize) -> Ends,
    FM: Fn(&[u32], usize) -> Ends,
    FI: Fn(&[u32], usize) -> Ends,
>(
    s: &[u32],
    fstag: &FS,
    Ghost(st): Ghost<Lang>,
    fempty: &FM,
    Ghost(em): Ghost<Lang>,
    fitems: &FI,
    Ghost(it): Ghost<Lang>,
) -> (t: Vec<Vec<bool>>)
    requires
        has_marker(0x3C, st),
        wends_fn_at(fstag, s, st),
        wends_fn_at(fempty, s, em),
        wends_fn_at(fitems, s, it),
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, fix(tags_items_fn(st, em, it)), #[trigger] t@[k]@),
{
    let z0 = no_ends(s);
    let _z0l = z0.len();
    let tstag = w_table_of(s, fstag, Ghost(st));
    let tetag = w_table_of(s, &w_etag, Ghost(p_etag()));
    let tempty = w_table_of(s, fempty, Ghost(em));
    let titems = w_table_of(s, fitems, Ghost(it));
    let _gitems: Ghost<Lang> = Ghost(it);
    let tcd = w_table_of(s, &w_char_data, Ghost(p_char_data()));
    let _gstag: Ghost<Lang> = Ghost(st);
    let lstag = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len() < usize::MAX,
            tstag@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] tstag@[k]).wf() && is_ends(s@, k, _gstag@, tstag@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, _gstag@, r@),
        { tstag[k2].copy() };
    let letag = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len() < usize::MAX,
            tetag@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] tetag@[k]).wf() && is_ends(s@, k, p_etag(), tetag@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_etag(), r@),
        { tetag[k2].copy() };
    let _gempty: Ghost<Lang> = Ghost(em);
    let lempty = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len() < usize::MAX,
            tempty@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] tempty@[k]).wf() && is_ends(s@, k, _gempty@, tempty@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, _gempty@, r@),
        { tempty[k2].copy() };
    let litems = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len() < usize::MAX,
            titems@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] titems@[k]).wf() && is_ends(s@, k, _gitems@, titems@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, _gitems@, r@),
        { titems[k2].copy() };
    let lcd = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len() < usize::MAX,
            tcd@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] tcd@[k]).wf() && is_ends(s@, k, p_char_data(), tcd@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_char_data(), r@),
        { tcd[k2].copy() };
    let z = no_ends(s);
    let _zl = z.len();
    let c = count_char(s, 0x3C);
    proof {
        lemma_count_len(0x3C, s@);
    }
    let mut t: Vec<Ends> = Vec::new();
    let mut k: usize = 0;
    while k < z.len()
        invariant
            z@.len() == s@.len() + 1,
            s@.len() < usize::MAX,
            k <= z@.len(),
            t@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] t@[k2]).wf() && is_ends(s@, k2, iter_at(tags_items_fn(st, em, it), 0), t@[k2]@),
        decreases z@.len() - k,
    {
        let r = Ends::empty(s.len());
        assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (k <= j && iter_at(tags_items_fn(st, em, it), 0)(s@.subrange(k as int, j)))) by {}
        t.push(r);
        k += 1;
    }
    let mut i: usize = 0;
    let mut stable = false;
    while i < c + 1 && !stable
        invariant
            i <= c + 1,
            c + 1 <= usize::MAX,
            t@.len() == s@.len() + 1,
            s@.len() < usize::MAX,
            _gstag@ == st,
            _gempty@ == em,
            _gitems@ == it,
            forall|k2: int| 0 <= k2 <= s@.len() ==> (#[trigger] t@[k2]).wf() && is_ends(s@, k2, iter_at(tags_items_fn(st, em, it), i as nat), t@[k2]@),
            stable ==> forall|k2: int| 0 <= k2 <= s@.len() ==> (#[trigger] t@[k2]).wf() && is_ends(s@, k2, iter_at(tags_items_fn(st, em, it), (c + 1) as nat), t@[k2]@),
            wends_fn_at(&lstag, s, st),
            wends_fn_at(&letag, s, p_etag()),
            wends_fn_at(&lempty, s, em),
            wends_fn_at(&litems, s, it),
            wends_fn_at(&lcd, s, p_char_data()),
        decreases c + 1 - i, if stable { 0int } else { 1int },
    {
        let next = w_tags_items_table_step(s, &t, Ghost(i as nat), &lstag, Ghost(st), &letag, &lempty, Ghost(em), &litems, Ghost(it), &lcd);
        if w_tables_equal(&next, &t) {
            proof {
                lemma_tags_items_stable_w(st, em, it, s@, t@, next@, i as nat, (c + 1) as nat);
            }
            stable = true;
        } else {
            t = next;
            i += 1;
        }
    }
    proof {
        lemma_tags_items_nests(st, em, it);
        lemma_fix_in_input(0x3C, tags_items_fn(st, em, it), s@, (c + 1) as nat);
        if !stable {
            assert(i == c + 1);
        }
    }
    let mut out: Vec<Vec<bool>> = Vec::new();
    let mut k: usize = 0;
    while k < t.len()
        invariant
            t@.len() == s@.len() + 1,
            forall|k2: int| 0 <= k2 <= s@.len() ==> (#[trigger] t@[k2]).wf() && is_ends(s@, k2, iter_at(tags_items_fn(st, em, it), (c + 1) as nat), t@[k2]@),
            forall|i2: int, j2: int| 0 <= i2 <= j2 <= s@.len() ==> fix(tags_items_fn(st, em, it))(#[trigger] s@.subrange(i2, j2)) == iter_at(tags_items_fn(st, em, it), (c + 1) as nat)(s@.subrange(i2, j2)),
            k <= t@.len(),
            out@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> is_ends(s@, k2, fix(tags_items_fn(st, em, it)), #[trigger] out@[k2]@),
        decreases t@.len() - k,
    {
        let row = t[k].to_dense();
        proof {
            assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] row@[j] <==> (k <= j && fix(tags_items_fn(st, em, it))(s@.subrange(k as int, j)))) by {
                if k <= j {
                    assert(fix(tags_items_fn(st, em, it))(s@.subrange(k as int, j)) == iter_at(tags_items_fn(st, em, it), (c + 1) as nat)(s@.subrange(k as int, j)));
                }
            }
        }
        out.push(row);
        k += 1;
    }
    out
}

/// The windowed `tags_table`: [39] with the tag languages `st` and `em` decided by `fstag`
/// and `fempty`, to any depth, its rows widened at the end.
pub fn w_tags_table<FS: Fn(&[u32], usize) -> Ends, FM: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    fstag: &FS,
    Ghost(st): Ghost<Lang>,
    fempty: &FM,
    Ghost(em): Ghost<Lang>,
) -> (t: Vec<Vec<bool>>)
    requires
        has_marker(0x3C, st),
        s@.len() < usize::MAX ==> wends_fn_at(fstag, s, st),
        s@.len() < usize::MAX ==> wends_fn_at(fempty, s, em),
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, fix(tags_fn(st, em)), #[trigger] t@[k]@),
{
    let z = no_ends(s);
    let _zl = z.len();
    w_tags_items_table(s, fstag, Ghost(st), fempty, Ghost(em), &w_items, Ghost(content_items()))
}

/// [39] with other tags nests in `<` when every start-tag contains a `<`.
pub proof fn lemma_tags_items_nests(st: Lang, em: Lang, it: Lang)
    requires
        has_marker(0x3C, st),
    ensures
        nests(0x3C, tags_items_fn(st, em, it)),
{
    assert forall|a: Lang, b: Lang, n: int| #[trigger] sub_within(0x3C, a, b, n) implies sub_within(
        0x3C,
        tags_items_fn(st, em, it)(a),
        tags_items_fn(st, em, it)(b),
        n + 1,
    ) by {
        lemma_content_items_sub(it, a, b, n);
        lemma_sub_refl(0x3C, p_etag(), n);
        lemma_sub_refl(0x3C, em, n + 1);
        lemma_sub_cat(0x3C, content_items_with(it, a), p_etag(), content_items_with(it, b), p_etag(), n);
        lemma_sub_lead(0x3C, st, cat(content_items_with(it, a), p_etag()), cat(content_items_with(it, b), p_etag()), n);
        lemma_sub_alt(
            0x3C,
            em,
            cat(st, cat(content_items_with(it, a), p_etag())),
            em,
            cat(st, cat(content_items_with(it, b), p_etag())),
            n + 1,
        );
    }
}

/// [39] with other tags is local.
pub proof fn lemma_tags_items_local(st: Lang, em: Lang, it: Lang)
    ensures
        local(tags_items_fn(st, em, it)),
{
    assert forall|s: Seq<u32>, a: Lang, b: Lang| #[trigger] inside(s, a, b) implies inside(
        s,
        tags_items_fn(st, em, it)(a),
        tags_items_fn(st, em, it)(b),
    ) by {
        lemma_content_items_inside(it, s, a, b);
        lemma_inside_refl(s, p_etag());
        lemma_inside_refl(s, st);
        lemma_inside_refl(s, em);
        lemma_inside_cat(s, content_items_with(it, a), p_etag(), content_items_with(it, b), p_etag());
        lemma_inside_cat(s, st, cat(content_items_with(it, a), p_etag()), st, cat(content_items_with(it, b), p_etag()));
        lemma_inside_alt(s, em, cat(st, cat(content_items_with(it, a), p_etag())), em, cat(st, cat(content_items_with(it, b), p_etag())));
    }
}

/// Ends of [39] with other tags, with the inner `element` decided by `fe`.
#[allow(clippy::too_many_arguments)]
fn ends_tags_items_with<
    FE: Fn(&[u32], usize) -> Vec<bool>,
    FS: Fn(&[u32], usize) -> Vec<bool>,
    FT: Fn(&[u32], usize) -> Vec<bool>,
    FM: Fn(&[u32], usize) -> Vec<bool>,
    FI: Fn(&[u32], usize) -> Vec<bool>,
    FC: Fn(&[u32], usize) -> Vec<bool>,
>(
    s: &[u32],
    k: usize,
    fe: &FE,
    Ghost(e): Ghost<Lang>,
    fstag: &FS,
    Ghost(st): Ghost<Lang>,
    fetag: &FT,
    fempty: &FM,
    Ghost(em): Ghost<Lang>,
    fitems: &FI,
    Ghost(it): Ghost<Lang>,
    fcd: &FC,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fe, s, e),
        ends_fn_at(fstag, s, st),
        ends_fn_at(fetag, s, p_etag()),
        ends_fn_at(fempty, s, em),
        ends_fn_at(fitems, s, it),
        ends_fn_at(fcd, s, p_char_data()),
    ensures
        is_ends(s@, k as int, tags_items_fn(st, em, it)(e), r@),
{
    let ge: Ghost<Lang> = Ghost(e);
    let git: Ghost<Lang> = Ghost(it);
    let gst: Ghost<Lang> = Ghost(st);
    let content = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fe, s, ge@),
            ends_fn_at(fitems, s, git@),
            ends_fn_at(fcd, s, p_char_data()),
        ensures
            is_ends(s@, k as int, content_items_with(git@, ge@), r@),
        { ends_content_items_with(s, k, fe, ge, fitems, git, fcd) };
    let full = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fe, s, ge@),
            ends_fn_at(fitems, s, git@),
            ends_fn_at(fcd, s, p_char_data()),
            ends_fn_at(fstag, s, gst@),
            ends_fn_at(fetag, s, p_etag()),
        ensures
            is_ends(s@, k as int, cat(gst@, cat(content_items_with(git@, ge@), p_etag())), r@),
        { ends_cat3(s, k, fstag, &content, fetag, gst, Ghost(content_items_with(git@, ge@)), Ghost(p_etag())) };
    ends_alt(s, k, fempty, &full, Ghost(em), Ghost(cat(st, cat(content_items_with(it, e), p_etag()))))
}

/// For every start position, the ends of depth `d + 1` of [39] with other tags, from the
/// table for depth `d`.
#[allow(clippy::too_many_arguments)]
fn tags_items_table_step<
    FS: Fn(&[u32], usize) -> Vec<bool>,
    FT: Fn(&[u32], usize) -> Vec<bool>,
    FM: Fn(&[u32], usize) -> Vec<bool>,
    FI: Fn(&[u32], usize) -> Vec<bool>,
    FC: Fn(&[u32], usize) -> Vec<bool>,
>(
    s: &[u32],
    prev: &[Vec<bool>],
    Ghost(d): Ghost<nat>,
    fstag: &FS,
    Ghost(st): Ghost<Lang>,
    fetag: &FT,
    fempty: &FM,
    Ghost(em): Ghost<Lang>,
    fitems: &FI,
    Ghost(it): Ghost<Lang>,
    fcd: &FC,
) -> (t: Vec<Vec<bool>>)
    requires
        prev@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, iter_at(tags_items_fn(st, em, it), d), #[trigger] prev@[k]@),
        ends_fn_at(fstag, s, st),
        ends_fn_at(fetag, s, p_etag()),
        ends_fn_at(fempty, s, em),
        ends_fn_at(fitems, s, it),
        ends_fn_at(fcd, s, p_char_data()),
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, iter_at(tags_items_fn(st, em, it), d + 1), #[trigger] t@[k]@),
{
    let _gl: Ghost<Lang> = Ghost(iter_at(tags_items_fn(st, em, it), d));
    let look = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            prev@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, _gl@, #[trigger] prev@[k]@),
        ensures
            is_ends(_s2@, k2 as int, _gl@, r@),
        { copy_ends_of(&prev[k2]) };
    assert(iter_at(tags_items_fn(st, em, it), d + 1) == tags_items_fn(st, em, it)(iter_at(tags_items_fn(st, em, it), d)));
    assert forall|k2: usize| k2 <= s@.len() implies #[trigger] look.requires((s, k2)) by {}
    assert forall|k2: usize, r: Vec<bool>| k2 <= s@.len() && #[trigger] look.ensures((s, k2), r) implies is_ends(s@, k2 as int, _gl@, r@) by {}
    let mut t: Vec<Vec<bool>> = Vec::new();
    let mut k: usize = 0;
    while k < prev.len()
        invariant
            ends_fn_at(&look, s, _gl@),
            k <= prev@.len(),
            t@.len() == k,
            _gl@ == iter_at(tags_items_fn(st, em, it), d),
            iter_at(tags_items_fn(st, em, it), d + 1) == tags_items_fn(st, em, it)(_gl@),
            prev@.len() == s@.len() + 1,
            ends_fn_at(fstag, s, st),
            ends_fn_at(fetag, s, p_etag()),
            ends_fn_at(fempty, s, em),
            ends_fn_at(fitems, s, it),
            ends_fn_at(fcd, s, p_char_data()),
            forall|k2: int| 0 <= k2 < k ==> is_ends(s@, k2, iter_at(tags_items_fn(st, em, it), d + 1), #[trigger] t@[k2]@),
        decreases prev@.len() - k,
    {
        let e = ends_tags_items_with(s, k, &look, Ghost(_gl@), fstag, Ghost(st), fetag, fempty, Ghost(em), fitems, Ghost(it), fcd);
        t.push(e);
        k += 1;
    }
    t
}

/// If the tables for depths `d` and `d + 1` are equal, the one for `d` serves any deeper `e`.
proof fn lemma_tags_items_stable(st: Lang, em: Lang, it: Lang, s: Seq<u32>, t: Seq<Vec<bool>>, next: Seq<Vec<bool>>, d: nat, e: nat)
    requires
        d <= e,
        t.len() == s.len() + 1,
        next.len() == s.len() + 1,
        forall|k: int| 0 <= k <= s.len() ==> #[trigger] t[k]@ == next[k]@,
        forall|k: int| 0 <= k <= s.len() ==> is_ends(s, k, iter_at(tags_items_fn(st, em, it), d), #[trigger] t[k]@),
        forall|k: int| 0 <= k <= s.len() ==> is_ends(s, k, iter_at(tags_items_fn(st, em, it), d + 1), #[trigger] next[k]@),
    ensures
        forall|k: int| 0 <= k <= s.len() ==> is_ends(s, k, iter_at(tags_items_fn(st, em, it), e), #[trigger] t[k]@),
{
    let f = tags_items_fn(st, em, it);
    assert forall|i: int, j: int| 0 <= i <= j <= s.len() implies iter_at(f, d)(s.subrange(i, j)) == iter_at(f, d + 1)(#[trigger] s.subrange(i, j)) by {
        assert(is_ends(s, i, iter_at(f, d), t[i]@));
        assert(is_ends(s, i, iter_at(f, d + 1), next[i]@));
        assert(t[i]@[j] == next[i]@[j]);
    }
    assert(agree_in(s, iter_at(f, d), iter_at(f, d + 1)));
    lemma_tags_items_local(st, em, it);
    lemma_iter_stable(f, s, d, e);
    assert forall|k: int| 0 <= k <= s.len() implies is_ends(s, k, iter_at(f, e), #[trigger] t[k]@) by {
        assert(is_ends(s, k, iter_at(f, d), t[k]@));
        assert forall|j: int| 0 <= j <= s.len() implies (#[trigger] t[k]@[j] <==> (k <= j && iter_at(f, e)(s.subrange(k, j)))) by {
            if k <= j {
                assert(iter_at(f, d)(s.subrange(k, j)) == iter_at(f, e)(s.subrange(k, j)));
            }
        }
    }
}

/// For every start position, the ends of [39] with the tag languages `st` and `em` and the
/// other content items `it`, decided by `fstag`, `fempty` and `fitems`, to any depth.
pub fn tags_items_table<
    FS: Fn(&[u32], usize) -> Vec<bool>,
    FM: Fn(&[u32], usize) -> Vec<bool>,
    FI: Fn(&[u32], usize) -> Vec<bool>,
>(
    s: &[u32],
    fstag: &FS,
    Ghost(st): Ghost<Lang>,
    fempty: &FM,
    Ghost(em): Ghost<Lang>,
    fitems: &FI,
    Ghost(it): Ghost<Lang>,
) -> (t: Vec<Vec<bool>>)
    requires
        has_marker(0x3C, st),
        ends_fn_at(fstag, s, st),
        ends_fn_at(fempty, s, em),
        ends_fn_at(fitems, s, it),
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, fix(tags_items_fn(st, em, it)), #[trigger] t@[k]@),
{
    let tstag = table_of(s, fstag, Ghost(st));
    let tetag = table_of(s, &ends_etag, Ghost(p_etag()));
    let tempty = table_of(s, fempty, Ghost(em));
    let titems = table_of(s, fitems, Ghost(it));
    let _gitems: Ghost<Lang> = Ghost(it);
    let tcd = table_of(s, &ends_char_data, Ghost(p_char_data()));
    let _gstag: Ghost<Lang> = Ghost(st);
    let lstag = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tstag@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, _gstag@, #[trigger] tstag@[k]@),
        ensures
            is_ends(_s2@, k2 as int, _gstag@, r@),
        { copy_ends_of(&tstag[k2]) };
    let letag = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tetag@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_etag(), #[trigger] tetag@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_etag(), r@),
        { copy_ends_of(&tetag[k2]) };
    let _gempty: Ghost<Lang> = Ghost(em);
    let lempty = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tempty@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, _gempty@, #[trigger] tempty@[k]@),
        ensures
            is_ends(_s2@, k2 as int, _gempty@, r@),
        { copy_ends_of(&tempty[k2]) };
    let litems = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            titems@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, _gitems@, #[trigger] titems@[k]@),
        ensures
            is_ends(_s2@, k2 as int, _gitems@, r@),
        { copy_ends_of(&titems[k2]) };
    let lcd = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tcd@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_char_data(), #[trigger] tcd@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_char_data(), r@),
        { copy_ends_of(&tcd[k2]) };
    let z = no_ends(s);
    let c = count_char(s, 0x3C);
    proof {
        lemma_count_len(0x3C, s@);
    }
    let mut t: Vec<Vec<bool>> = Vec::new();
    let mut k: usize = 0;
    while k < z.len()
        invariant
            z@.len() == s@.len() + 1,
            k <= z@.len(),
            t@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> is_ends(s@, k2, iter_at(tags_items_fn(st, em, it), 0), #[trigger] t@[k2]@),
        decreases z@.len() - k,
    {
        let r = no_ends(s);
        t.push(r);
        k += 1;
    }
    let mut i: usize = 0;
    let mut stable = false;
    while i < c + 1 && !stable
        invariant
            i <= c + 1,
            c + 1 <= usize::MAX,
            t@.len() == s@.len() + 1,
            _gstag@ == st,
            _gempty@ == em,
            _gitems@ == it,
            forall|k2: int| 0 <= k2 <= s@.len() ==> is_ends(s@, k2, iter_at(tags_items_fn(st, em, it), i as nat), #[trigger] t@[k2]@),
            stable ==> forall|k2: int| 0 <= k2 <= s@.len() ==> is_ends(s@, k2, iter_at(tags_items_fn(st, em, it), (c + 1) as nat), #[trigger] t@[k2]@),
            ends_fn_at(&lstag, s, st),
            ends_fn_at(&letag, s, p_etag()),
            ends_fn_at(&lempty, s, em),
            ends_fn_at(&litems, s, it),
            ends_fn_at(&lcd, s, p_char_data()),
        decreases c + 1 - i, if stable { 0int } else { 1int },
    {
        let next = tags_items_table_step(s, &t, Ghost(i as nat), &lstag, Ghost(st), &letag, &lempty, Ghost(em), &litems, Ghost(it), &lcd);
        if tables_equal(&next, &t) {
            proof {
                lemma_tags_items_stable(st, em, it, s@, t@, next@, i as nat, (c + 1) as nat);
            }
            stable = true;
        } else {
            t = next;
            i += 1;
        }
    }
    proof {
        lemma_tags_items_nests(st, em, it);
        lemma_fix_in_input(0x3C, tags_items_fn(st, em, it), s@, (c + 1) as nat);
        assert forall|k: int| 0 <= k <= s@.len() implies is_ends(s@, k, fix(tags_items_fn(st, em, it)), #[trigger] t@[k]@) by {
            assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] t@[k]@[j] <==> (k <= j && fix(tags_items_fn(st, em, it))(s@.subrange(k, j)))) by {
                if k <= j {
                    assert(fix(tags_items_fn(st, em, it))(s@.subrange(k, j)) == iter_at(tags_items_fn(st, em, it), (c + 1) as nat)(s@.subrange(k, j)));
                }
            }
        }
    }
    t
}

/// For every start position, the ends of [39] with the tag languages `st` and `em` decided
/// by `fstag` and `fempty`, to any depth.
pub fn tags_table<FS: Fn(&[u32], usize) -> Vec<bool>, FM: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    fstag: &FS,
    Ghost(st): Ghost<Lang>,
    fempty: &FM,
    Ghost(em): Ghost<Lang>,
) -> (t: Vec<Vec<bool>>)
    requires
        has_marker(0x3C, st),
        ends_fn_at(fstag, s, st),
        ends_fn_at(fempty, s, em),
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, fix(tags_fn(st, em)), #[trigger] t@[k]@),
{
    tags_items_table(s, fstag, Ghost(st), fempty, Ghost(em), &ends_items, Ghost(content_items()))
}

/// [39] with other tags nests in `<` when every start-tag contains a `<`.
pub proof fn lemma_tags_nests(st: Lang, em: Lang)
    requires
        has_marker(0x3C, st),
    ensures
        nests(0x3C, tags_fn(st, em)),
{
    lemma_tags_items_nests(st, em, content_items());
}

/// [39] with other tags is local.
pub proof fn lemma_tags_local(st: Lang, em: Lang)
    ensures
        local(tags_fn(st, em)),
{
    lemma_tags_items_local(st, em, content_items());
}

// --- WFC: Unique Att Spec -------------------------------------------------------------------

/// `(S Attribute)*`, `S n Eq AttValue`, `(S Attribute)*`, `S n Eq AttValue`, `(S Attribute)*`:
/// an attribute list in which the `Name` `n` appears twice.
pub open spec fn repeating_named(n: Seq<u32>) -> Lang {
    cat(attributes(), cat(s_attribute_named(n), cat(attributes(), cat(s_attribute_named(n), attributes()))))
}

/// The first character of an `Eq` is whitespace or `=`.
proof fn lemma_eq_first(e: Seq<u32>)
    requires
        p_eq()(e),
    ensures
        e.len() > 0,
        space()(e[0]) || e[0] == 0x3Du32,
{
    reveal_strlit("=");
    let i = choose|i: int| 0 <= i <= e.len() && opt(p_s())(e.subrange(0, i)) && cat(lit(str("=")), opt(p_s()))(e.subrange(i, e.len() as int));
    if i > 0 {
        lemma_plus_class(space(), e.subrange(0, i));
        assert(e.subrange(0, i)[0] == e[0]);
    } else {
        let f = e.subrange(i, e.len() as int);
        let j = choose|j: int| 0 <= j <= f.len() && lit(str("="))(f.subrange(0, j)) && opt(p_s())(f.subrange(j, f.len() as int));
        assert(str("=").len() == 1);
        assert(f.subrange(0, j).len() == j);
        assert(f.subrange(0, 1)[0] == f[0]);
        assert(f[0] == e[0]);
    }
}

/// At `p`, after whitespace, the `Name` of `m` characters that `t[..j]` repeats: it is the
/// whole run of `NameChar`s from `p`.
pub open spec fn repeat_at(t: Seq<u32>, j: int, p: int, m: int) -> bool {
    &&& 1 <= p
    &&& 0 < m
    &&& p + m < j <= t.len()
    &&& space()(t[p - 1])
    &&& forall|q: int| p <= q < p + m ==> p_name_char(#[trigger] t[q])
    &&& !p_name_char(t[p + m])
    &&& p_name_grammar()(t.subrange(p, p + m))
    &&& repeating_named(t.subrange(p, p + m))(t.subrange(0, j))
}

/// `S n Eq AttValue` for a `Name` `n`: whitespace up to `q`, then `n`, then a character
/// that is not a `NameChar`.
proof fn lemma_s_attribute_named_shape(z: Seq<u32>, n: Seq<u32>) -> (q: int)
    requires
        p_name_grammar()(n),
        s_attribute_named(n)(z),
    ensures
        1 <= q,
        q + n.len() < z.len(),
        space()(z[q - 1]),
        z.subrange(q, q + n.len()) == n,
        !p_name_char(z[q + n.len()]),
        forall|k: int| 0 <= k < n.len() ==> p_name_char(#[trigger] n[k]),
{
    let q = choose|q: int| 0 <= q <= z.len() && p_s()(z.subrange(0, q)) && cat(lit(n), cat(p_eq(), p_att_value()))(z.subrange(q, z.len() as int));
    lemma_plus_class(space(), z.subrange(0, q));
    assert(z.subrange(0, q)[q - 1] == z[q - 1]);
    let w = z.subrange(q, z.len() as int);
    let r = choose|r: int| 0 <= r <= w.len() && lit(n)(w.subrange(0, r)) && cat(p_eq(), p_att_value())(w.subrange(r, w.len() as int));
    assert(w.subrange(0, r).len() == r);
    let w2 = w.subrange(r, w.len() as int);
    let u = choose|u: int| 0 <= u <= w2.len() && p_eq()(w2.subrange(0, u)) && p_att_value()(w2.subrange(u, w2.len() as int));
    lemma_eq_first(w2.subrange(0, u));
    assert(w2.subrange(0, u)[0] == w2[0]);
    assert(z[q + n.len()] == w2[0]);
    assert(z.subrange(q, q + n.len()) =~= w.subrange(0, r));
    lemma_name_grammar(n);
    assert forall|k: int| 0 <= k < n.len() implies p_name_char(#[trigger] n[k]) by {
        if k > 0 {
            assert(p_name_char(n[k]));
        }
    }
    q
}

/// The middle part of `a b c`.
proof fn lemma_cat_mid(a: Lang, b: Lang, c: Lang, x: Seq<u32>) -> (r: (int, int))
    requires
        cat(a, cat(b, c))(x),
    ensures
        0 <= r.0 <= r.1 <= x.len(),
        b(x.subrange(r.0, r.1)),
{
    let i = choose|i: int| 0 <= i <= x.len() && a(x.subrange(0, i)) && cat(b, c)(x.subrange(i, x.len() as int));
    let y = x.subrange(i, x.len() as int);
    let k = choose|k: int| 0 <= k <= y.len() && b(y.subrange(0, k)) && c(y.subrange(k, y.len() as int));
    assert(y.subrange(0, k) =~= x.subrange(i, i + k));
    (i, i + k)
}

/// Where a list that repeats `n` has its first `S n Eq AttValue`: whitespace before `p`,
/// then `n`, then a character that is not a `NameChar`.
proof fn lemma_repeat_pos(x: Seq<u32>, n: Seq<u32>) -> (p: int)
    requires
        p_name_grammar()(n),
        repeating_named(n)(x),
    ensures
        1 <= p,
        p + n.len() < x.len(),
        space()(x[p - 1]),
        x.subrange(p, p + n.len()) == n,
        !p_name_char(x[p + n.len()]),
        forall|k: int| 0 <= k < n.len() ==> p_name_char(#[trigger] n[k]),
{
    let san = s_attribute_named(n);
    let (i, k) = lemma_cat_mid(attributes(), san, cat(attributes(), cat(san, attributes())), x);
    let z = x.subrange(i, k);
    let q = lemma_s_attribute_named_shape(z, n);
    let m = n.len() as int;
    assert(x.subrange(i + q, i + q + m) =~= z.subrange(q, q + m));
    assert(x[i + q + m] == z[q + m]);
    assert(x[i + q - 1] == z[q - 1]);
    i + q
}

/// An attribute list that repeats a `Name` repeats one that starts after whitespace and runs
/// to the next character that is not a `NameChar`.
proof fn lemma_repeat_witness(t: Seq<u32>, j: int)
    requires
        0 <= j <= t.len(),
        attributes_repeating()(t.subrange(0, j)),
    ensures
        exists|p: int, m: int| #[trigger] repeat_at(t, j, p, m),
{
    let x = t.subrange(0, j);
    let n = choose|n: Seq<u32>|
        p_name_grammar()(n) && #[trigger] cat(
            attributes(),
            cat(s_attribute_named(n), cat(attributes(), cat(s_attribute_named(n), attributes()))),
        )(x);
    assert(repeating_named(n)(x));
    let p = lemma_repeat_pos(x, n);
    let m = n.len() as int;
    assert(t.subrange(p, p + m) =~= x.subrange(p, p + m));
    assert forall|k: int| p <= k < p + m implies p_name_char(#[trigger] t[k]) by {
        assert(x.subrange(p, p + m)[k - p] == t[k]);
    }
    assert(t[p + m] == x[p + m]);
    assert(t[p - 1] == x[p - 1]);
    assert(repeat_at(t, j, p, m));
}

/// Ends of `S n Eq AttValue`.
fn ends_s_attribute_named(s: &[u32], k: usize, n: &[u32]) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, s_attribute_named(n@), r@),
{
    let ln = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, lit(n@), r@),
        { ends_lit(s, k, n) };
    ends_cat4(s, k, &ends_s, &ln, &ends_eq, &ends_att_value, Ghost(p_s()), Ghost(lit(n@)), Ghost(p_eq()), Ghost(p_att_value()))
}

/// Ends of `repeating_named(n)`.
fn ends_repeating_named(s: &[u32], k: usize, n: &[u32]) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, repeating_named(n@), r@),
{
    let san = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, s_attribute_named(n@), r@),
        { ends_s_attribute_named(s, k, n) };
    ends_cat5(
        s,
        k,
        &ends_atts,
        &san,
        &ends_atts,
        &san,
        &ends_atts,
        Ghost(attributes()),
        Ghost(s_attribute_named(n@)),
        Ghost(attributes()),
        Ghost(s_attribute_named(n@)),
        Ghost(attributes()),
    )
}

/// The run of `NameChar`s from `p` ends where a repeat at `p` says its `Name` ends.
proof fn lemma_run_is_repeat(t: Seq<u32>, p: int, end: int, j: int, m: int)
    requires
        p <= end <= t.len(),
        forall|q: int| p <= q < end ==> p_name_char(#[trigger] t[q]),
        end < t.len() ==> !p_name_char(t[end]),
        repeat_at(t, j, p, m),
    ensures
        end == p + m,
{
    hide(p_name_grammar);
    hide(repeating_named);
    if end < p + m {
        assert(p_name_char(t[end]));
    }
    if end > p + m {
        assert(p_name_char(t[p + m]));
    }
}

/// One position of `ends_repeating`: the lists that repeat the `Name` starting at `p`, if one
/// does.
fn repeating_step(t: &[u32], p: usize, acc: &mut Vec<bool>)
    requires
        p < t@.len(),
        old(acc)@.len() == t@.len() + 1,
        forall|j: int| 0 <= j <= t@.len() && #[trigger] old(acc)@[j] ==> attributes_repeating()(t@.subrange(0, j)),
        forall|j: int, p2: int, m: int| p2 < p && #[trigger] repeat_at(t@, j, p2, m) ==> old(acc)@[j],
    ensures
        final(acc)@.len() == t@.len() + 1,
        forall|j: int| 0 <= j <= t@.len() && #[trigger] final(acc)@[j] ==> attributes_repeating()(t@.subrange(0, j)),
        forall|j: int, p2: int, m: int| p2 < p + 1 && #[trigger] repeat_at(t@, j, p2, m) ==> final(acc)@[j],
{
    if p >= 1 && (t[p - 1] == 0x20 || t[p - 1] == 0x9 || t[p - 1] == 0xD || t[p - 1] == 0xA) {
        let end = name_run(t, p);
        let n = slice_subrange(t, p, end);
        let is_n = is_name(n);
        proof {
            lemma_name_grammar(n@);
        }
        if is_n {
            let d = ends_repeating_named(t, 0, n);
            let ghost acc0 = acc@;
            or_into(acc, &d);
            proof {
                assert forall|j: int| 0 <= j <= t@.len() && #[trigger] acc@[j] implies attributes_repeating()(t@.subrange(0, j)) by {
                    if d@[j] {
                        assert(repeating_named(n@)(t@.subrange(0, j)));
                    } else {
                        assert(acc0[j]);
                    }
                }
                assert forall|j: int, p2: int, m: int| p2 < p + 1 && #[trigger] repeat_at(t@, j, p2, m) implies acc@[j] by {
                    if p2 < p {
                        assert(acc0[j]);
                    } else {
                        lemma_run_is_repeat(t@, p as int, end as int, j, m);
                        assert(n@ =~= t@.subrange(p as int, p + m));
                        assert(d@[j]);
                    }
                }
            }
        } else {
            proof {
                assert forall|j: int, p2: int, m: int| p2 < p + 1 && #[trigger] repeat_at(t@, j, p2, m) implies acc@[j] by {
                    if p2 == p {
                        lemma_run_is_repeat(t@, p as int, end as int, j, m);
                        assert(n@ =~= t@.subrange(p as int, p + m));
                    }
                }
            }
        }
    }
}

/// Ends from 0 of the attribute lists that repeat a `Name`: for each run of `NameChar`s after
/// whitespace that is a `Name`, the lists that repeat that `Name`.
fn ends_repeating(t: &[u32]) -> (r: Vec<bool>)
    ensures
        is_ends(t@, 0, attributes_repeating(), r@),
{
    let mut acc = no_ends(t);
    let mut p: usize = 0;
    while p < t.len()
        invariant
            p <= t@.len(),
            acc@.len() == t@.len() + 1,
            forall|j: int| 0 <= j <= t@.len() && #[trigger] acc@[j] ==> attributes_repeating()(t@.subrange(0, j)),
            forall|j: int, p2: int, m: int| p2 < p && #[trigger] repeat_at(t@, j, p2, m) ==> acc@[j],
        decreases t@.len() - p,
    {
        repeating_step(t, p, &mut acc);
        p += 1;
    }
    proof {
        assert forall|j: int| 0 <= j <= t@.len() implies (#[trigger] acc@[j] <==> (0 <= j && attributes_repeating()(t@.subrange(0, j)))) by {
            if attributes_repeating()(t@.subrange(0, j)) {
                lemma_repeat_witness(t@, j);
                let (p2, m) = choose|p2: int, m: int| #[trigger] repeat_at(t@, j, p2, m);
                assert(repeat_at(t@, j, p2, m));
            }
        }
    }
    acc
}

/// Windowed ends of the attribute lists with unique names: the ends of `(S Attribute)*` in
/// their window, less those that repeat a `Name`.
fn w_attributes_unique(s: &[u32], a: usize) -> (r: Ends)
    requires
        a <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, a as int, attributes_unique(), r@),
{
    let al = w_atts(s, a);
    let ah = al.hi();
    // Past the window there are no ends; the window may also end before `a`.
    let jmax = if ah > a + 1 {
        ah - 1
    } else {
        a
    };
    let t = slice_subrange(s, a, jmax);
    let rep = ends_repeating(t);
    let mut bits: Vec<bool> = Vec::new();
    let mut q: usize = al.lo;
    while q < ah
        invariant
            al.wf(),
            al.n == s@.len(),
            ah == al.lo + al.bits@.len(),
            ah <= s@.len() + 1,
            a <= jmax,
            jmax + 1 >= ah,
            rep@.len() == t@.len() + 1,
            t@.len() == jmax - a,
            al.lo <= q <= ah,
            bits@.len() == q - al.lo,
            forall|m: int| al.lo <= m < q ==> #[trigger] bits@[m - al.lo] == (al@[m] && !(a <= m <= jmax && rep@[m - a])),
        decreases ah - q,
    {
        let v = al.get(q) && !(a <= q && q <= jmax && rep[q - a]);
        bits.push(v);
        q += 1;
    }
    let r = Ends { n: s.len(), lo: al.lo, bits };
    proof {
        assert forall|q: int| 0 <= q <= s@.len() implies (#[trigger] r@[q] <==> (a <= q && attributes_unique()(s@.subrange(a as int, q)))) by {
            if al.lo <= q < ah {
                assert(r.bits@[q - al.lo] == (al@[q] && !(a <= q <= jmax && rep@[q - a])));
            } else {
                assert(!win_at(al.lo, al.bits@, q));
            }
            if al@[q] {
                assert(q <= jmax);
                assert(t@.subrange(0, q - a) =~= s@.subrange(a as int, q));
            }
        }
    }
    r
}

/// Windowed ends of [40] with unique attribute names.
fn w_stag_unique(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, stag_unique(), r@),
{
    w_cat5(
        s,
        k,
        &w_lit_x3c,
        &w_name,
        &w_attributes_unique,
        &w_opt_s,
        &w_lit_x3e,
        Ghost(lit(str("<"))),
        Ghost(p_name_grammar()),
        Ghost(attributes_unique()),
        Ghost(opt(p_s())),
        Ghost(lit(str(">"))),
    )
}

/// Windowed ends of [44] with unique attribute names.
fn w_empty_elem_tag_unique(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, empty_elem_tag_unique(), r@),
{
    w_cat5(
        s,
        k,
        &w_lit_x3c,
        &w_name,
        &w_attributes_unique,
        &w_opt_s,
        &w_lit_x2f_x3e,
        Ghost(lit(str("<"))),
        Ghost(p_name_grammar()),
        Ghost(attributes_unique()),
        Ghost(opt(p_s())),
        Ghost(lit(str("/>"))),
    )
}

proof fn lemma_stag_unique_marker()
    ensures
        has_marker(0x3C, stag_unique()),
{
    reveal_strlit("<");
    let lt = str("<");
    assert(lt.len() == 1 && lt[0] == 0x3Cu32 && lt.last() == 0x3Cu32 && lt.drop_last().len() == 0);
    assert(count_of(0x3C, lt.drop_last()) == 0);
    lemma_has_marker_lit(0x3C, str("<"), cat(p_name_grammar(), cat(attributes_unique(), cat(opt(p_s()), lit(str(">"))))));
}

pub proof fn lemma_unique_at_iter(d: nat)
    ensures
        element_unique_at(d) == iter_at(tags_fn(stag_unique(), empty_elem_tag_unique()), d),
    decreases d,
{
    if d > 0 {
        lemma_unique_at_iter((d - 1) as nat);
    }
}

pub proof fn lemma_unique_fix()
    ensures
        wfc_unique_att_spec() == fix(tags_fn(stag_unique(), empty_elem_tag_unique())),
{
    let f = tags_fn(stag_unique(), empty_elem_tag_unique());
    assert forall|t: Seq<u32>| #[trigger] wfc_unique_att_spec()(t) == fix(f)(t) by {
        if wfc_unique_att_spec()(t) {
            let d = choose|d: nat| #[trigger] element_unique_at(d)(t);
            lemma_unique_at_iter(d);
            assert(iter_at(f, d)(t));
        }
        if fix(f)(t) {
            let d = choose|d: nat| #[trigger] iter_at(f, d)(t);
            lemma_unique_at_iter(d);
            assert(element_unique_at(d)(t));
        }
    }
    assert(wfc_unique_att_spec() =~= fix(f));
}

/// **The constraint holds at every level**: an element satisfies Unique Att Spec exactly when
/// its tags have unique attribute names and every element in its content satisfies it.
pub proof fn lemma_unique_att_spec_fixpoint(t: Seq<u32>)
    ensures
        wfc_unique_att_spec()(t) == element_unique_with(wfc_unique_att_spec())(t),
{
    lemma_stag_unique_marker();
    lemma_tags_nests(stag_unique(), empty_elem_tag_unique());
    lemma_unique_fix();
    lemma_fix_point(0x3C, tags_fn(stag_unique(), empty_elem_tag_unique()), t);
}

/// For every start position, the ends of the language of WFC: Unique Att Spec.
pub fn unique_att_spec_table(s: &[u32]) -> (t: Vec<Vec<bool>>)
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, wfc_unique_att_spec(), #[trigger] t@[k]@),
{
    proof {
        lemma_stag_unique_marker();
        lemma_unique_fix();
    }
    w_tags_table(s, &w_stag_unique, Ghost(stag_unique()), &w_empty_elem_tag_unique, Ghost(empty_elem_tag_unique()))
}

/// Executable check for the language of WFC: Unique Att Spec.
pub fn is_unique_att_spec(s: &[u32]) -> (r: bool)
    ensures
        r == wfc_unique_att_spec()(s@),
{
    let t = unique_att_spec_table(s);
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    t[0][s.len()]
}

/// Executable check of an element: [39], then WFC: Unique Att Spec.
pub fn check_unique_att_spec(s: &[u32]) -> (r: WfResult)
    ensures
        r == spec_unique_att_spec_result(s@),
{
    if !is_element(s) {
        WfResult::NotWellFormed(Rule::P39Element)
    } else if !is_unique_att_spec(s) {
        WfResult::NotWellFormed(Rule::WfcUniqueAttSpec)
    } else {
        WfResult::WellFormed
    }
}

} // verus!
