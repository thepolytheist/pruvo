//! Checkers for the entity layer (`spec/src/entities.rs`, decision 0005).
//!
//! The grammar of §3 with entity references restricted to the names `ok` is checked with
//! the generic depth table of `interp::element` (`tags_items_table`). The checkers learn
//! `ok` from a list of names, `names_decide`: a name is in `ok` exactly when it is
//! predefined or in the list.

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::{att_value_char_dquote, att_value_char_squote, p_s};
#[cfg(verus_only)]
use crate::common::{p_entity_value, space};
#[cfg(verus_only)]
use crate::dtd::p_int_subset;
#[cfg(verus_only)]
use crate::dtd::{p_doctypedecl, p_markupdecl};
#[cfg(verus_only)]
use crate::element::{p_element, p_etag};
#[cfg(verus_only)]
use crate::element_decl::p_cp;
#[cfg(verus_only)]
use crate::encoding::p_encoding_decl;
#[cfg(verus_only)]
use crate::entities::*;
#[cfg(verus_only)]
use crate::entity_decl::p_entity_def;
#[cfg(verus_only)]
use crate::entity_decl::p_external_id;
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::cdata::ends_cd_sect;
use crate::interp::chars::is_char;
use crate::interp::comment::ends_comment;
use crate::interp::common::{ends_entity_value, ends_opt_s, ends_s, is_space};
#[cfg(verus_only)]
use crate::interp::depth::*;
use crate::interp::document::is_document;
use crate::interp::dtd::ends_int_subset_gen;
#[cfg(verus_only)]
use crate::interp::dtd::lemma_dtd_gen;
use crate::interp::dtd::{ends_doctypedecl_gen, ends_markupdecl_gen, is_int_subset};
use crate::interp::element::name_run;
#[cfg(verus_only)]
use crate::interp::element::{content_items_with, lemma_content_items, tags_items_fn};
use crate::interp::element::{element_table, tags_items_table};
use crate::interp::element_decl::cp_table_full;
use crate::interp::ends::*;
use crate::interp::entity_decl::ends_entity_def;
use crate::interp::entity_decl::ends_external_id;
#[cfg(verus_only)]
use crate::interp::grammar::{lemma_cat_lit_left, lemma_plus_class};
use crate::interp::names::ends_name;
use crate::interp::names::is_name;
#[cfg(verus_only)]
use crate::interp::names::lemma_name_grammar;
use crate::interp::pi::ends_pi;
use crate::interp::references::is_char_ref;
use crate::interp::xml_decl::{
    ends_eq, ends_misc, ends_xml_decl, is_encoding_decl, is_version_info,
};
#[cfg(verus_only)]
use crate::names::{p_name_char, p_name_grammar};
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::prolog::{digit, p_eq, p_misc, p_version_info, p_xml_decl};
#[cfg(verus_only)]
use crate::references::{hex_digit, p_char_ref};
use crate::rules::{Rule, WfResult};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- Names ----------------------------------------------------------------------------------

/// `ok` holds for a name exactly when it is predefined or one of `names`.
pub open spec fn names_decide(names: Seq<Vec<u32>>, ok: spec_fn(Seq<u32>) -> bool) -> bool {
    forall|n: Seq<u32>|
        #[trigger] ok(n) <==> (predefined_entity(n) || exists|i: int| 0 <= i < names.len() && names[i]@ == n)
}

/// Executable: two strings are equal.
pub fn seq_eq(a: &[u32], b: &[u32]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            a@.len() == b@.len(),
            i <= a@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

/// Executable: `n` is a predefined entity name.
pub fn is_predefined(n: &[u32]) -> (r: bool)
    ensures
        r == predefined_entity(n@),
{
    let amp: &[u32] = &[0x61, 0x6D, 0x70];
    let lt: &[u32] = &[0x6C, 0x74];
    let gt: &[u32] = &[0x67, 0x74];
    let apos: &[u32] = &[0x61, 0x70, 0x6F, 0x73];
    let quot: &[u32] = &[0x71, 0x75, 0x6F, 0x74];
    proof {
        reveal_strlit("amp");
        reveal_strlit("lt");
        reveal_strlit("gt");
        reveal_strlit("apos");
        reveal_strlit("quot");
        assert(amp@ =~= str("amp"));
        assert(lt@ =~= str("lt"));
        assert(gt@ =~= str("gt"));
        assert(apos@ =~= str("apos"));
        assert(quot@ =~= str("quot"));
    }
    seq_eq(n, amp) || seq_eq(n, lt) || seq_eq(n, gt) || seq_eq(n, apos) || seq_eq(n, quot)
}

/// Executable: `n` is one of `names`.
pub fn in_names(names: &[Vec<u32>], n: &[u32]) -> (r: bool)
    ensures
        r == exists|i: int| 0 <= i < names@.len() && names@[i]@ == n@,
{
    let mut i: usize = 0;
    while i < names.len()
        invariant
            i <= names@.len(),
            forall|j: int| 0 <= j < i ==> names@[j]@ != n@,
        decreases names@.len() - i,
    {
        if seq_eq(names[i].as_slice(), n) {
            return true;
        }
        i += 1;
    }
    false
}

/// `Name` restricted to `ok`.
pub open spec fn name_in(ok: spec_fn(Seq<u32>) -> bool) -> Lang {
    |n: Seq<u32>| p_name_grammar()(n) && ok(n)
}

proof fn lemma_entity_ref_in(ok: spec_fn(Seq<u32>) -> bool)
    ensures
        entity_ref_in(ok) == cat(lit(str("&")), cat(name_in(ok), lit(str(";")))),
{
    assert(name_in(ok) =~= (|n: Seq<u32>| p_name_grammar()(n) && ok(n)));
}

/// Ends of `Name` restricted to `ok`.
pub fn ends_name_in(s: &[u32], k: usize, names: &[Vec<u32>], Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        names_decide(names@, ok),
    ensures
        is_ends(s@, k as int, name_in(ok), r@),
{
    let en = ends_name(s, k);
    let mut r: Vec<bool> = Vec::new();
    let mut j: usize = 0;
    while j < en.len()
        invariant
            en@.len() == s@.len() + 1,
            is_ends(s@, k as int, p_name_grammar(), en@),
            names_decide(names@, ok),
            j <= en@.len(),
            r@.len() == j,
            forall|q: int| 0 <= q < j ==> (#[trigger] r@[q] <==> (k <= q && name_in(ok)(s@.subrange(k as int, q)))),
        decreases en@.len() - j,
    {
        let v = if en[j] {
            let n = slice_subrange(s, k, j);
            is_predefined(n) || in_names(names, n)
        } else {
            false
        };
        proof {
            if en@[j as int] {
                let n = s@.subrange(k as int, j as int);
                assert(ok(n) <==> (predefined_entity(n) || exists|i: int| 0 <= i < names@.len() && names@[i]@ == n));
            }
        }
        r.push(v);
        j += 1;
    }
    r
}

// --- Literals -------------------------------------------------------------------------------

fn ends_amp(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("&")), r@),
{
    let t: &[u32] = &[0x26];
    proof {
        reveal_strlit("&");
        assert(t@ =~= str("&"));
    }
    ends_lit(s, k, t)
}

fn ends_semi(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str(";")), r@),
{
    let t: &[u32] = &[0x3B];
    proof {
        reveal_strlit(";");
        assert(t@ =~= str(";"));
    }
    ends_lit(s, k, t)
}

fn ends_dq(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("\"")), r@),
{
    let t: &[u32] = &[0x22];
    proof {
        reveal_strlit("\"");
        assert(t@ =~= str("\""));
    }
    ends_lit(s, k, t)
}

fn ends_sq(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("'")), r@),
{
    let t: &[u32] = &[0x27];
    proof {
        reveal_strlit("'");
        assert(t@ =~= str("'"));
    }
    ends_lit(s, k, t)
}

fn ends_lt(s: &[u32], k: usize) -> (r: Vec<bool>)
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

fn ends_gt(s: &[u32], k: usize) -> (r: Vec<bool>)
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

fn ends_slash_gt(s: &[u32], k: usize) -> (r: Vec<bool>)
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

// --- References and attribute values --------------------------------------------------------

/// Ends of [66] `CharRef`.
fn ends_char_ref(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_char_ref(), r@),
{
    proof {
        reveal_strlit("&#");
        reveal_strlit("&#x");
        lemma_starts_with_lit(str("&#"), cat(plus(class(digit())), lit(str(";"))));
        lemma_starts_with_lit(str("&#x"), cat(plus(class(hex_digit())), lit(str(";"))));
        assert(starts_with(p_char_ref(), 0x26u32));
    }
    ends_whole_from(s, k, &is_char_ref, Ghost(p_char_ref()), 0x26)
}

/// Ends of [68] `EntityRef` with its `Name` in `ok`.
pub fn ends_entity_ref_in(s: &[u32], k: usize, names: &[Vec<u32>], Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        names_decide(names@, ok),
    ensures
        is_ends(s@, k as int, entity_ref_in(ok), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let nm = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, name_in(gok@), r@),
        { ends_name_in(s, k, names, gok) };
    proof {
        lemma_entity_ref_in(ok);
    }
    ends_cat3(s, k, &ends_amp, &nm, &ends_semi, Ghost(lit(str("&"))), Ghost(name_in(ok)), Ghost(lit(str(";"))))
}

/// Ends of [67] `Reference` with entity names in `ok`.
pub fn ends_reference_in(s: &[u32], k: usize, names: &[Vec<u32>], Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        names_decide(names@, ok),
    ensures
        is_ends(s@, k as int, reference_in(ok), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let er = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, entity_ref_in(gok@), r@),
        { ends_entity_ref_in(s, k, names, gok) };
    ends_alt(s, k, &er, &ends_char_ref, Ghost(entity_ref_in(ok)), Ghost(p_char_ref()))
}

/// Executable check for the class `att_value_char_dquote`.
fn is_att_value_char_dquote(c: u32) -> (r: bool)
    ensures
        r == att_value_char_dquote()(c),
{
    is_char(c) && c != 0x3C && c != 0x26 && c != 0x22
}

fn ends_class_dq(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, class(att_value_char_dquote()), r@),
{
    ends_class(s, k, &is_att_value_char_dquote, Ghost(att_value_char_dquote()))
}

/// Ends of the `\"`-quoted branch of [10] `AttValue` with entity names in `ok`.
fn ends_att_value_dq_in(s: &[u32], k: usize, names: &[Vec<u32>], Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        names_decide(names@, ok),
    ensures
        is_ends(s@, k as int, cat(lit(str("\"")), cat(star(alt(class(att_value_char_dquote()), reference_in(ok))), lit(str("\"")))), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let rf = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, reference_in(gok@), r@),
        { ends_reference_in(s, k, names, gok) };
    let piece = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, alt(class(att_value_char_dquote()), reference_in(gok@)), r@),
        { ends_alt(s, k, &ends_class_dq, &rf, Ghost(class(att_value_char_dquote())), Ghost(reference_in(gok@))) };
    let body = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, star(alt(class(att_value_char_dquote()), reference_in(gok@))), r@),
        { ends_star(s, k, &piece, Ghost(alt(class(att_value_char_dquote()), reference_in(gok@)))) };
    ends_cat3(
        s,
        k,
        &ends_dq,
        &body,
        &ends_dq,
        Ghost(lit(str("\""))),
        Ghost(star(alt(class(att_value_char_dquote()), reference_in(ok)))),
        Ghost(lit(str("\""))),
    )
}

/// Executable check for the class `att_value_char_squote`.
fn is_att_value_char_squote(c: u32) -> (r: bool)
    ensures
        r == att_value_char_squote()(c),
{
    is_char(c) && c != 0x3C && c != 0x26 && c != 0x27
}

fn ends_class_sq(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, class(att_value_char_squote()), r@),
{
    ends_class(s, k, &is_att_value_char_squote, Ghost(att_value_char_squote()))
}

/// Ends of the `'`-quoted branch of [10] `AttValue` with entity names in `ok`.
fn ends_att_value_sq_in(s: &[u32], k: usize, names: &[Vec<u32>], Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        names_decide(names@, ok),
    ensures
        is_ends(s@, k as int, cat(lit(str("'")), cat(star(alt(class(att_value_char_squote()), reference_in(ok))), lit(str("'")))), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let rf = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, reference_in(gok@), r@),
        { ends_reference_in(s, k, names, gok) };
    let piece = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, alt(class(att_value_char_squote()), reference_in(gok@)), r@),
        { ends_alt(s, k, &ends_class_sq, &rf, Ghost(class(att_value_char_squote())), Ghost(reference_in(gok@))) };
    let body = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, star(alt(class(att_value_char_squote()), reference_in(gok@))), r@),
        { ends_star(s, k, &piece, Ghost(alt(class(att_value_char_squote()), reference_in(gok@)))) };
    ends_cat3(
        s,
        k,
        &ends_sq,
        &body,
        &ends_sq,
        Ghost(lit(str("'"))),
        Ghost(star(alt(class(att_value_char_squote()), reference_in(ok)))),
        Ghost(lit(str("'"))),
    )
}

/// Ends of [10] `AttValue` with entity names in `ok`.
pub fn ends_att_value_in(s: &[u32], k: usize, names: &[Vec<u32>], Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        names_decide(names@, ok),
    ensures
        is_ends(s@, k as int, att_value_in(ok), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let d = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, cat(lit(str("\"")), cat(star(alt(class(att_value_char_dquote()), reference_in(gok@))), lit(str("\"")))), r@),
        { ends_att_value_dq_in(s, k, names, gok) };
    let q = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, cat(lit(str("'")), cat(star(alt(class(att_value_char_squote()), reference_in(gok@))), lit(str("'")))), r@),
        { ends_att_value_sq_in(s, k, names, gok) };
    ends_alt(
        s,
        k,
        &d,
        &q,
        Ghost(cat(lit(str("\"")), cat(star(alt(class(att_value_char_dquote()), reference_in(ok))), lit(str("\""))))),
        Ghost(cat(lit(str("'")), cat(star(alt(class(att_value_char_squote()), reference_in(ok))), lit(str("'"))))),
    )
}

// --- Tags -----------------------------------------------------------------------------------

/// Ends of [41] `Attribute` with entity names in `ok`.
pub fn ends_attribute_in(s: &[u32], k: usize, names: &[Vec<u32>], Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        names_decide(names@, ok),
    ensures
        is_ends(s@, k as int, attribute_in(ok), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let av = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, att_value_in(gok@), r@),
        { ends_att_value_in(s, k, names, gok) };
    ends_cat3(s, k, &ends_name, &ends_eq, &av, Ghost(p_name_grammar()), Ghost(p_eq()), Ghost(att_value_in(ok)))
}

/// Ends of `(S Attribute)*` with entity names in `ok`.
fn ends_atts_in(s: &[u32], k: usize, names: &[Vec<u32>], Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        names_decide(names@, ok),
    ensures
        is_ends(s@, k as int, star(cat(p_s(), attribute_in(ok))), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let at = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, attribute_in(gok@), r@),
        { ends_attribute_in(s, k, names, gok) };
    let sa = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, cat(p_s(), attribute_in(gok@)), r@),
        { ends_cat(s, k, &ends_s, &at, Ghost(p_s()), Ghost(attribute_in(gok@))) };
    ends_star(s, k, &sa, Ghost(cat(p_s(), attribute_in(ok))))
}

/// Ends of `stag_in(ok)`.
pub fn ends_stag_in(s: &[u32], k: usize, names: &[Vec<u32>], Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        names_decide(names@, ok),
    ensures
        is_ends(s@, k as int, stag_in(ok), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let atts = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, star(cat(p_s(), attribute_in(gok@))), r@),
        { ends_atts_in(s, k, names, gok) };
    ends_cat5(
        s,
        k,
        &ends_lt,
        &ends_name,
        &atts,
        &ends_opt_s,
        &ends_gt,
        Ghost(lit(str("<"))),
        Ghost(p_name_grammar()),
        Ghost(star(cat(p_s(), attribute_in(ok)))),
        Ghost(opt(p_s())),
        Ghost(lit(str(">"))),
    )
}

/// Ends of `empty_elem_tag_in(ok)`.
pub fn ends_empty_elem_tag_in(s: &[u32], k: usize, names: &[Vec<u32>], Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        names_decide(names@, ok),
    ensures
        is_ends(s@, k as int, empty_elem_tag_in(ok), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let atts = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, star(cat(p_s(), attribute_in(gok@))), r@),
        { ends_atts_in(s, k, names, gok) };
    ends_cat5(
        s,
        k,
        &ends_lt,
        &ends_name,
        &atts,
        &ends_opt_s,
        &ends_slash_gt,
        Ghost(lit(str("<"))),
        Ghost(p_name_grammar()),
        Ghost(star(cat(p_s(), attribute_in(ok)))),
        Ghost(opt(p_s())),
        Ghost(lit(str("/>"))),
    )
}

// --- [39] with entity names in `ok` ---------------------------------------------------------

/// `Reference | CDSect | PI | Comment`, the items of [43] other than `element`, with entity
/// names in `ok`.
pub open spec fn items_in(ok: spec_fn(Seq<u32>) -> bool) -> Lang {
    alt(reference_in(ok), alt(p_cd_sect(), alt(p_pi(), p_comment())))
}

fn ends_other_items(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(p_cd_sect(), alt(p_pi(), p_comment())), r@),
{
    let pc = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, alt(p_pi(), p_comment()), r@),
        { ends_alt(s, k, &ends_pi, &ends_comment, Ghost(p_pi()), Ghost(p_comment())) };
    ends_alt(s, k, &ends_cd_sect, &pc, Ghost(p_cd_sect()), Ghost(alt(p_pi(), p_comment())))
}

/// Ends of `items_in(ok)`.
fn ends_items_in(s: &[u32], k: usize, names: &[Vec<u32>], Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        names_decide(names@, ok),
    ensures
        is_ends(s@, k as int, items_in(ok), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let rf = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, reference_in(gok@), r@),
        { ends_reference_in(s, k, names, gok) };
    ends_alt(s, k, &rf, &ends_other_items, Ghost(reference_in(ok)), Ghost(alt(p_cd_sect(), alt(p_pi(), p_comment()))))
}

/// [39] with entity names in `ok`, as a function of its inner `element`.
pub open spec fn element_in_fn(ok: spec_fn(Seq<u32>) -> bool) -> spec_fn(Lang) -> Lang {
    tags_items_fn(stag_in(ok), empty_elem_tag_in(ok), items_in(ok))
}

proof fn lemma_element_in_with(ok: spec_fn(Seq<u32>) -> bool, e: Lang)
    ensures
        element_in_with(ok, e) == element_in_fn(ok)(e),
{
    assert(content_in_with(ok, e) == content_items_with(items_in(ok), e));
}

pub proof fn lemma_element_in_at_iter(ok: spec_fn(Seq<u32>) -> bool, d: nat)
    ensures
        element_in_at(ok, d) == iter_at(element_in_fn(ok), d),
    decreases d,
{
    if d > 0 {
        lemma_element_in_at_iter(ok, (d - 1) as nat);
        lemma_element_in_with(ok, element_in_at(ok, (d - 1) as nat));
    }
}

pub proof fn lemma_element_in_fix(ok: spec_fn(Seq<u32>) -> bool)
    ensures
        element_in(ok) == fix(element_in_fn(ok)),
{
    let f = element_in_fn(ok);
    assert forall|t: Seq<u32>| #[trigger] element_in(ok)(t) == fix(f)(t) by {
        if element_in(ok)(t) {
            let d = choose|d: nat| #[trigger] element_in_at(ok, d)(t);
            lemma_element_in_at_iter(ok, d);
            assert(iter_at(f, d)(t));
        }
        if fix(f)(t) {
            let d = choose|d: nat| #[trigger] iter_at(f, d)(t);
            lemma_element_in_at_iter(ok, d);
            assert(element_in_at(ok, d)(t));
        }
    }
    assert(element_in(ok) =~= fix(f));
}

proof fn lemma_stag_in_marker(ok: spec_fn(Seq<u32>) -> bool)
    ensures
        has_marker(0x3C, stag_in(ok)),
{
    reveal_strlit("<");
    let lt = str("<");
    assert(lt.len() == 1 && lt[0] == 0x3Cu32 && lt.last() == 0x3Cu32 && lt.drop_last().len() == 0);
    assert(count_of(0x3C, lt.drop_last()) == 0);
    lemma_has_marker_lit(
        0x3C,
        str("<"),
        cat(p_name_grammar(), cat(star(cat(p_s(), attribute_in(ok))), cat(opt(p_s()), lit(str(">"))))),
    );
}

/// **[39] with entity names in `ok` holds as written**: `element_in(ok)` is the least
/// language that satisfies `element_in_with(ok, _)`.
pub proof fn lemma_element_in_fixpoint(ok: spec_fn(Seq<u32>) -> bool, t: Seq<u32>)
    ensures
        element_in(ok)(t) == element_in_with(ok, element_in(ok))(t),
{
    lemma_stag_in_marker(ok);
    crate::interp::element::lemma_tags_items_nests(stag_in(ok), empty_elem_tag_in(ok), items_in(ok));
    lemma_element_in_fix(ok);
    lemma_element_in_with(ok, element_in(ok));
    lemma_fix_point(0x3C, element_in_fn(ok), t);
}

/// For every start position, the ends of `element_in(ok)`, with `ok` given by `names`.
pub fn element_in_table(s: &[u32], names: &[Vec<u32>], Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (t: Vec<Vec<bool>>)
    requires
        names_decide(names@, ok),
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, element_in(ok), #[trigger] t@[k]@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let st = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, stag_in(gok@), r@),
        { ends_stag_in(s, k, names, gok) };
    let em = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, empty_elem_tag_in(gok@), r@),
        { ends_empty_elem_tag_in(s, k, names, gok) };
    let it = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            names_decide(names@, gok@),
        ensures
            is_ends(s@, k as int, items_in(gok@), r@),
        { ends_items_in(s, k, names, gok) };
    proof {
        lemma_stag_in_marker(ok);
        lemma_element_in_fix(ok);
    }
    tags_items_table(s, &st, Ghost(stag_in(ok)), &em, Ghost(empty_elem_tag_in(ok)), &it, Ghost(items_in(ok)))
}

// --- The names an internal subset declares ------------------------------------------------

fn ends_kw_entity_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("<!ENTITY")), r@),
{
    let t: &[u32] = &[0x3C, 0x21, 0x45, 0x4E, 0x54, 0x49, 0x54, 0x59];
    proof {
        reveal_strlit("<!ENTITY");
        assert(t@ =~= str("<!ENTITY"));
    }
    ends_lit(s, k, t)
}

/// Ends of `GEDecl` with its `Name` fixed to `n`.
fn ends_ge_decl_named(s: &[u32], k: usize, n: &[u32]) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, ge_decl_named(n@), r@),
{
    let ln = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, lit(n@), r@),
        { ends_lit(s, k, n) };
    ends_cat7(
        s,
        k,
        &ends_kw_entity_decl,
        &ends_s,
        &ln,
        &ends_s,
        &ends_entity_def,
        &ends_opt_s,
        &ends_gt,
        Ghost(lit(str("<!ENTITY"))),
        Ghost(p_s()),
        Ghost(lit(n@)),
        Ghost(p_s()),
        Ghost(p_entity_def()),
        Ghost(opt(p_s())),
        Ghost(lit(str(">"))),
    )
}

/// `x` declares `n` with a `GEDecl` that starts at `i`.
#[verifier::opaque]
pub open spec fn ge_at(x: Seq<u32>, i: int, n: Seq<u32>) -> bool {
    &&& 0 <= i <= x.len()
    &&& p_name_grammar()(n)
    &&& p_int_subset()(x.subrange(0, i))
    &&& cat(ge_decl_named(n), p_int_subset())(x.subrange(i, x.len() as int))
}

proof fn lemma_ge_declared_at(x: Seq<u32>, n: Seq<u32>)
    ensures
        ge_declared_in(x, n) == exists|i: int| #[trigger] ge_at(x, i, n),
{
    reveal(ge_at);
    if ge_declared_in(x, n) {
        let i = choose|i: int| 0 <= i <= x.len() && p_int_subset()(x.subrange(0, i)) && cat(ge_decl_named(n), p_int_subset())(x.subrange(i, x.len() as int));
        assert(ge_at(x, i, n));
    }
    if exists|i: int| #[trigger] ge_at(x, i, n) {
        let i = choose|i: int| #[trigger] ge_at(x, i, n);
        assert(cat(p_int_subset(), cat(ge_decl_named(n), p_int_subset()))(x));
    }
}

/// A `GEDecl` named `n` at the start of `z`: `<!ENTITY`, whitespace up to `8 + q`, then `n`,
/// then whitespace.
proof fn lemma_ge_decl_shape(z: Seq<u32>, n: Seq<u32>) -> (q: int)
    requires
        p_name_grammar()(n),
        cat(ge_decl_named(n), p_int_subset())(z),
    ensures
        1 <= q,
        8 + q + n.len() < z.len(),
        z.subrange(0, 8) == str("<!ENTITY"),
        forall|j: int| 8 <= j < 8 + q ==> space()(#[trigger] z[j]),
        !space()(z[8 + q]),
        z.subrange(8 + q, 8 + q + n.len()) == n,
        space()(z[8 + q + n.len()]),
        forall|j: int| 0 <= j < n.len() ==> p_name_char(#[trigger] n[j]),
{
    reveal_strlit("<!ENTITY");
    let rest = cat(p_s(), cat(lit(n), cat(p_s(), cat(p_entity_def(), cat(opt(p_s()), lit(str(">")))))));
    let i = choose|i: int| 0 <= i <= z.len() && ge_decl_named(n)(z.subrange(0, i)) && p_int_subset()(z.subrange(i, z.len() as int));
    let g = z.subrange(0, i);
    lemma_cat_lit_left(str("<!ENTITY"), rest, g);
    let g1 = g.subrange(8, g.len() as int);
    let tail1 = cat(lit(n), cat(p_s(), cat(p_entity_def(), cat(opt(p_s()), lit(str(">"))))));
    let q = choose|q: int| 0 <= q <= g1.len() && p_s()(g1.subrange(0, q)) && tail1(g1.subrange(q, g1.len() as int));
    lemma_plus_class(space(), g1.subrange(0, q));
    let g2 = g1.subrange(q, g1.len() as int);
    lemma_cat_lit_left(n, cat(p_s(), cat(p_entity_def(), cat(opt(p_s()), lit(str(">"))))), g2);
    let g3 = g2.subrange(n.len() as int, g2.len() as int);
    let q2 = choose|q2: int| 0 <= q2 <= g3.len() && p_s()(g3.subrange(0, q2)) && cat(p_entity_def(), cat(opt(p_s()), lit(str(">"))))(g3.subrange(q2, g3.len() as int));
    lemma_plus_class(space(), g3.subrange(0, q2));
    assert(g3.subrange(0, q2)[0] == g3[0]);
    lemma_name_grammar(n);
    assert forall|j: int| 0 <= j < n.len() implies p_name_char(#[trigger] n[j]) by {
        if j > 0 {
            assert(p_name_char(n[j]));
        }
    }
    assert(z.subrange(0, 8) =~= g.subrange(0, 8));
    assert forall|j: int| 8 <= j < 8 + q implies space()(#[trigger] z[j]) by {
        assert(g1.subrange(0, q)[j - 8] == z[j]);
    }
    assert(z[8 + q] == n[0]);
    assert(z.subrange(8 + q, 8 + q + n.len()) =~= g2.subrange(0, n.len() as int));
    assert(z[8 + q + n.len()] == g3[0]);
    q
}

/// A `GEDecl` named `m` at `i` leaves more than 8 characters after `i`.
proof fn lemma_ge_at_len(x: Seq<u32>, i: int, m: Seq<u32>)
    requires
        ge_at(x, i, m),
    ensures
        x.len() - i > 8,
{
    lemma_ge_at_tl(x, i, m);
    let _q = lemma_ge_shape_at(x, i, m);
}

/// The part `[off, end)` of `u` is in `a b`: `a` ends at `mid`.
proof fn lemma_mid(a: Lang, b: Lang, u: Seq<u32>, off: int, end: int) -> (mid: int)
    requires
        0 <= off <= end <= u.len(),
        cat(a, b)(u.subrange(off, end)),
    ensures
        off <= mid <= end,
        a(u.subrange(off, mid)),
        b(u.subrange(mid, end)),
{
    let y = u.subrange(off, end);
    let i = choose|i: int| 0 <= i <= y.len() && a(y.subrange(0, i)) && b(y.subrange(i, y.len() as int));
    assert(y.subrange(i, y.len() as int) =~= u.subrange(off + i, end));
    assert(y.subrange(0, i) =~= u.subrange(off, off + i));
    off + i
}

/// The shape of `kw sl m sl r4` followed by `tl`, at `i` in `x`, where `sl` is whitespace:
/// stated over abstract languages so that the solver does not unfold them.
proof fn lemma_kw_name_shape(kw: Seq<u32>, sl: Lang, m: Seq<u32>, r4: Lang, tl: Lang, x: Seq<u32>, i: int) -> (o2: int)
    requires
        0 <= i <= x.len(),
        cat(cat(lit(kw), cat(sl, cat(lit(m), cat(sl, r4)))), tl)(x.subrange(i, x.len() as int)),
        forall|t: Seq<u32>| #[trigger] sl(t) ==> t.len() > 0 && forall|j: int| 0 <= j < t.len() ==> space()(t[j]),
    ensures
        i + kw.len() < o2,
        o2 + m.len() < x.len(),
        x.subrange(i, i + kw.len()) == kw,
        forall|j: int| i + kw.len() <= j < o2 ==> space()(#[trigger] x[j]),
        x.subrange(o2, o2 + m.len()) == m,
        space()(x[o2 + m.len()]),
{
    let r3 = cat(sl, r4);
    let r2 = cat(lit(m), r3);
    let r1 = cat(sl, r2);
    let e = lemma_mid(cat(lit(kw), r1), tl, x, i, x.len() as int);
    let o1 = lemma_mid(lit(kw), r1, x, i, e);
    assert(x.subrange(i, o1).len() == kw.len());
    let o2 = lemma_mid(sl, r2, x, o1, e);
    let t1 = x.subrange(o1, o2);
    assert(sl(t1));
    let o3 = lemma_mid(lit(m), r3, x, o2, e);
    assert(x.subrange(o2, o3).len() == m.len());
    let o4 = lemma_mid(sl, r4, x, o3, e);
    let t2 = x.subrange(o3, o4);
    assert(sl(t2));
    assert(t2[0] == x[o3]);
    assert forall|j: int| i + kw.len() <= j < o2 implies space()(#[trigger] x[j]) by {
        assert(t1[j - o1] == x[j]);
    }
    o2
}

/// The shape of a `GEDecl` named `m` at `i`, in the positions of `x`.
proof fn lemma_ge_shape_at(x: Seq<u32>, i: int, m: Seq<u32>) -> (q: int)
    requires
        0 <= i <= x.len(),
        p_name_grammar()(m),
        cat(ge_decl_named(m), p_int_subset())(x.subrange(i, x.len() as int)),
    ensures
        1 <= q,
        i + 8 + q + m.len() < x.len(),
        forall|j: int| i + 8 <= j < i + 8 + q ==> space()(#[trigger] x[j]),
        !space()(x[i + 8 + q]),
        x.subrange(i + 8 + q, i + 8 + q + m.len()) == m,
        space()(x[i + 8 + q + m.len()]),
        forall|j: int| 0 <= j < m.len() ==> p_name_char(#[trigger] m[j]),
{
    reveal_strlit("<!ENTITY");
    assert(str("<!ENTITY").len() == 8);
    assert forall|t: Seq<u32>| #[trigger] p_s()(t) implies t.len() > 0 && forall|j: int| 0 <= j < t.len() ==> space()(t[j]) by {
        lemma_plus_class(space(), t);
    }
    let o2 = lemma_kw_name_shape(
        str("<!ENTITY"),
        p_s(),
        m,
        cat(p_entity_def(), cat(opt(p_s()), lit(str(">")))),
        p_int_subset(),
        x,
        i,
    );
    lemma_name_grammar(m);
    assert(x.subrange(o2, o2 + m.len())[0] == x[o2]);
    assert forall|j: int| 0 <= j < m.len() implies p_name_char(#[trigger] m[j]) by {
        if j > 0 {
            assert(p_name_char(m[j]));
        }
    }
    o2 - i - 8
}

proof fn lemma_ge_at_tl(x: Seq<u32>, i: int, m: Seq<u32>)
    requires
        ge_at(x, i, m),
    ensures
        0 <= i <= x.len(),
        p_int_subset()(x.subrange(0, i)),
        p_name_grammar()(m),
        cat(ge_decl_named(m), p_int_subset())(x.subrange(i, x.len() as int)),
{
    reveal(ge_at);
}

proof fn lemma_ge_at_intro(x: Seq<u32>, i: int, m: Seq<u32>)
    requires
        0 <= i <= x.len(),
        p_int_subset()(x.subrange(0, i)),
        p_name_grammar()(m),
        cat(ge_decl_named(m), p_int_subset())(x.subrange(i, x.len() as int)),
    ensures
        ge_at(x, i, m),
{
    reveal(ge_at);
}

/// The name of a `GEDecl` at `i` is the run of `NameChar`s after the whitespace after
/// `<!ENTITY`.
proof fn lemma_ge_at_run(x: Seq<u32>, i: int, m: Seq<u32>, p: int, q: int)
    requires
        ge_at(x, i, m),
        i + 8 <= p <= x.len(),
        forall|j: int| i + 8 <= j < p ==> space()(#[trigger] x[j]),
        p < x.len() ==> !space()(x[p]),
        p <= q <= x.len(),
        forall|j: int| p <= j < q ==> p_name_char(#[trigger] x[j]),
        q < x.len() ==> !p_name_char(x[q]),
    ensures
        x.subrange(p, q) == m,
{
    lemma_ge_at_tl(x, i, m);
    let qq = lemma_ge_shape_at(x, i, m);
    if p < i + 8 + qq {
        assert(!space()(x[p]));
    }
    if p > i + 8 + qq {
        assert(space()(x[i + 8 + qq]));
    }
    assert(p == i + 8 + qq);
    assert forall|j: int| 0 <= j < m.len() implies #[trigger] x[p + j] == m[j] by {
        assert(x.subrange(i + 8 + qq, i + 8 + qq + m.len())[j] == x[i + 8 + qq + j]);
    }
    if q < p + m.len() {
        assert(x[q] == m[q - p]);
    }
    if q > p + m.len() {
        assert(p_name_char(x[p + m.len()]));
    }
    assert(x.subrange(p, q) =~= m);
}

/// Executable: a copy of `a`.
fn copy_slice(a: &[u32]) -> (r: Vec<u32>)
    ensures
        r@ == a@,
{
    let mut r: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            r@ == a@.subrange(0, i as int),
        decreases a@.len() - i,
    {
        r.push(a[i]);
        i += 1;
        assert(r@ =~= a@.subrange(0, i as int));
    }
    assert(a@.subrange(0, a@.len() as int) =~= a@);
    r
}

/// Executable: the end of the run of whitespace from `i`.
fn space_run(s: &[u32], i: usize) -> (r: usize)
    requires
        i <= s@.len(),
    ensures
        i <= r <= s@.len(),
        forall|q: int| i <= q < r ==> space()(#[trigger] s@[q]),
        r < s@.len() ==> !space()(s@[r as int]),
{
    let mut r = i;
    while r < s.len() && is_space(s[r])
        invariant
            i <= r <= s@.len(),
            forall|q: int| i <= q < r ==> space()(#[trigger] s@[q]),
        decreases s@.len() - r,
    {
        r += 1;
    }
    r
}

/// The names of the general entities that `x` declares, production [28b] `intSubset`.
pub fn declared_names_of(x: &[u32]) -> (names: Vec<Vec<u32>>)
    ensures
        forall|n: Seq<u32>| ge_declared_in(x@, n) <==> exists|j: int| 0 <= j < names@.len() && #[trigger] names@[j]@ == n,
{
    let tcp = cp_table_full(x);
    let cp = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == x@,
            k2 <= _s2@.len(),
            tcp@.len() == x@.len() + 1,
            forall|k: int| 0 <= k <= x@.len() ==> is_ends(x@, k, p_cp(), #[trigger] tcp@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { copy_ends_of(&tcp[k2]) };
    let isub = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == x@,
            k2 <= _s2@.len(),
            tcp@.len() == x@.len() + 1,
            forall|k: int| 0 <= k <= x@.len() ==> is_ends(x@, k, p_cp(), #[trigger] tcp@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_int_subset(), r@),
        {
            proof {
                lemma_dtd_gen();
            }
            ends_int_subset_gen(_s2, k2, &cp, Ghost(p_cp()), &ends_entity_value, Ghost(p_entity_value()))
        };
    assert forall|k2: usize| k2 <= x@.len() implies #[trigger] isub.requires((x, k2)) by {}
    assert(ends_fn_at(&isub, x, p_int_subset()));
    let tl = isub(x, 0);
    let mut names: Vec<Vec<u32>> = Vec::new();
    let mut i: usize = 0;
    while i < x.len()
        invariant
            i <= x@.len(),
            tl@.len() == x@.len() + 1,
            is_ends(x@, 0, p_int_subset(), tl@),
            ends_fn_at(&isub, x, p_int_subset()),
            forall|j: int| 0 <= j < names@.len() ==> ge_declared_in(x@, #[trigger] names@[j]@),
            forall|i2: int, n: Seq<u32>| 0 <= i2 < i && #[trigger] ge_at(x@, i2, n) ==> exists|j: int| 0 <= j < names@.len() && names@[j]@ == n,
        decreases x@.len() - i,
    {
        let ghost names0 = names@;
        if tl[i] && x.len() - i > 8 {
            let p = space_run(x, i + 8);
            let q = name_run(x, p);
            let n = slice_subrange(x, p, q);
            if is_name(n) {
                let ge = |s: &[u32], k: usize| -> (r: Vec<bool>)
                    requires
                        k <= s@.len(),
                    ensures
                        is_ends(s@, k as int, ge_decl_named(n@), r@),
                    { ends_ge_decl_named(s, k, n) };
                let d = ends_cat(x, i, &ge, &isub, Ghost(ge_decl_named(n@)), Ghost(p_int_subset()));
                if d[x.len()] {
                    proof {
                        lemma_name_grammar(n@);
                        lemma_ge_at_intro(x@, i as int, n@);
                        lemma_ge_declared_at(x@, n@);
                    }
                    names.push(copy_slice(n));
                }
                proof {
                    assert forall|m: Seq<u32>| #[trigger] ge_at(x@, i as int, m) implies names@.len() > 0 && names@[names@.len() - 1]@ == m by {
                        lemma_ge_at_run(x@, i as int, m, p as int, q as int);
                        assert(n@ == m);
                        lemma_name_grammar(m);
                        lemma_ge_at_tl(x@, i as int, m);
                        assert(x@.subrange(i as int, x@.len() as int).subrange(0, x@.len() - i) =~= x@.subrange(i as int, x@.len() as int));
                        assert(d@[x@.len() as int]);
                    }
                }
            } else {
                proof {
                    assert forall|m: Seq<u32>| #[trigger] ge_at(x@, i as int, m) implies false by {
                        lemma_ge_at_run(x@, i as int, m, p as int, q as int);
                        lemma_name_grammar(m);
                        lemma_ge_at_tl(x@, i as int, m);
                    }
                }
            }
        } else {
            proof {
                assert forall|m: Seq<u32>| #[trigger] ge_at(x@, i as int, m) implies false by {
                    lemma_ge_at_len(x@, i as int, m);
                    lemma_ge_at_tl(x@, i as int, m);
                    assert(tl@[i as int]);
                }
            }
        }
        proof {
            assert forall|i2: int, m: Seq<u32>| 0 <= i2 < i + 1 && #[trigger] ge_at(x@, i2, m) implies exists|j: int| 0 <= j < names@.len() && names@[j]@ == m by {
                if i2 < i {
                    let j = choose|j: int| 0 <= j < names0.len() && names0[j]@ == m;
                    assert(names@[j] == names0[j]);
                } else {
                    assert(names@[names@.len() - 1]@ == m);
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|n: Seq<u32>| ge_declared_in(x@, n) <==> exists|j: int| 0 <= j < names@.len() && #[trigger] names@[j]@ == n by {
            lemma_ge_declared_at(x@, n);
            if ge_declared_in(x@, n) {
                let i2 = choose|i2: int| #[trigger] ge_at(x@, i2, n);
                lemma_ge_at_len(x@, i2, n);
                lemma_ge_at_tl(x@, i2, n);
                assert(0 <= i2 < x@.len());
                assert(exists|j: int| 0 <= j < names@.len() && names@[j]@ == n);
            }
            if exists|j: int| 0 <= j < names@.len() && #[trigger] names@[j]@ == n {
                let j = choose|j: int| 0 <= j < names@.len() && #[trigger] names@[j]@ == n;
                assert(ge_declared_in(x@, names@[j]@));
            }
        }
    }
    names
}


// --- Where the constraint applies: checkers --------------------------------------------------

fn ends_kw_doctype(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("<!DOCTYPE")), r@),
{
    let t: &[u32] = &[0x3C, 0x21, 0x44, 0x4F, 0x43, 0x54, 0x59, 0x50, 0x45];
    proof {
        reveal_strlit("<!DOCTYPE");
        assert(t@ =~= str("<!DOCTYPE"));
    }
    ends_lit(s, k, t)
}

fn ends_lsq(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("[")), r@),
{
    let t: &[u32] = &[0x5B];
    proof {
        reveal_strlit("[");
        assert(t@ =~= str("["));
    }
    ends_lit(s, k, t)
}

fn ends_rsq(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("]")), r@),
{
    let t: &[u32] = &[0x5D];
    proof {
        reveal_strlit("]");
        assert(t@ =~= str("]"));
    }
    ends_lit(s, k, t)
}

fn ends_kw_xml(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("<?xml")), r@),
{
    let t: &[u32] = &[0x3C, 0x3F, 0x78, 0x6D, 0x6C];
    proof {
        reveal_strlit("<?xml");
        assert(t@ =~= str("<?xml"));
    }
    ends_lit(s, k, t)
}

fn ends_q_gt(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("?>")), r@),
{
    let t: &[u32] = &[0x3F, 0x3E];
    proof {
        reveal_strlit("?>");
        assert(t@ =~= str("?>"));
    }
    ends_lit(s, k, t)
}

fn ends_kw_standalone(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("standalone")), r@),
{
    let t: &[u32] = &[0x73, 0x74, 0x61, 0x6E, 0x64, 0x61, 0x6C, 0x6F, 0x6E, 0x65];
    proof {
        reveal_strlit("standalone");
        assert(t@ =~= str("standalone"));
    }
    ends_lit(s, k, t)
}

fn ends_kw_yes(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("yes")), r@),
{
    let t: &[u32] = &[0x79, 0x65, 0x73];
    proof {
        reveal_strlit("yes");
        assert(t@ =~= str("yes"));
    }
    ends_lit(s, k, t)
}

fn ends_version_info(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_version_info(), r@),
{
    ends_whole(s, k, &is_version_info, Ghost(p_version_info()))
}

fn ends_opt_encoding_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, opt(p_encoding_decl()), r@),
{
    let e = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, p_encoding_decl(), r@),
        { ends_whole(s, k, &is_encoding_decl, Ghost(p_encoding_decl())) };
    ends_opt(s, k, &e, Ghost(p_encoding_decl()))
}

fn ends_quoted_yes(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(
            s@,
            k as int,
            alt(cat(lit(str("'")), cat(lit(str("yes")), lit(str("'")))), cat(lit(str("\"")), cat(lit(str("yes")), lit(str("\""))))),
            r@,
        ),
{
    let a = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, cat(lit(str("'")), cat(lit(str("yes")), lit(str("'")))), r@),
        { ends_cat3(s, k, &ends_sq, &ends_kw_yes, &ends_sq, Ghost(lit(str("'"))), Ghost(lit(str("yes"))), Ghost(lit(str("'")))) };
    let b = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, cat(lit(str("\"")), cat(lit(str("yes")), lit(str("\"")))), r@),
        { ends_cat3(s, k, &ends_dq, &ends_kw_yes, &ends_dq, Ghost(lit(str("\""))), Ghost(lit(str("yes"))), Ghost(lit(str("\"")))) };
    ends_alt(
        s,
        k,
        &a,
        &b,
        Ghost(cat(lit(str("'")), cat(lit(str("yes")), lit(str("'"))))),
        Ghost(cat(lit(str("\"")), cat(lit(str("yes")), lit(str("\""))))),
    )
}

fn ends_sd_decl_yes(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, sd_decl_yes(), r@),
{
    ends_cat4(
        s,
        k,
        &ends_s,
        &ends_kw_standalone,
        &ends_eq,
        &ends_quoted_yes,
        Ghost(p_s()),
        Ghost(lit(str("standalone"))),
        Ghost(p_eq()),
        Ghost(alt(cat(lit(str("'")), cat(lit(str("yes")), lit(str("'")))), cat(lit(str("\"")), cat(lit(str("yes")), lit(str("\"")))))),
    )
}

fn ends_xml_decl_standalone(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, xml_decl_standalone(), r@),
{
    ends_cat6(
        s,
        k,
        &ends_kw_xml,
        &ends_version_info,
        &ends_opt_encoding_decl,
        &ends_sd_decl_yes,
        &ends_opt_s,
        &ends_q_gt,
        Ghost(lit(str("<?xml"))),
        Ghost(p_version_info()),
        Ghost(opt(p_encoding_decl())),
        Ghost(sd_decl_yes()),
        Ghost(opt(p_s())),
        Ghost(lit(str("?>"))),
    )
}

fn ends_opt_xml_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, opt(p_xml_decl()), r@),
{
    ends_opt(s, k, &ends_xml_decl, Ghost(p_xml_decl()))
}

fn ends_opt_xml_decl_not_standalone(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, opt(minus(p_xml_decl(), xml_decl_standalone())), r@),
{
    let m = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, minus(p_xml_decl(), xml_decl_standalone()), r@),
        { ends_minus(s, k, &ends_xml_decl, &ends_xml_decl_standalone, Ghost(p_xml_decl()), Ghost(xml_decl_standalone())) };
    ends_opt(s, k, &m, Ghost(minus(p_xml_decl(), xml_decl_standalone())))
}

fn ends_star_misc(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, star(p_misc()), r@),
{
    ends_star(s, k, &ends_misc, Ghost(p_misc()))
}

fn ends_s_external_id(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, opt(cat(p_s(), p_external_id())), r@),
{
    let c = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, cat(p_s(), p_external_id()), r@),
        { ends_cat(s, k, &ends_s, &ends_external_id, Ghost(p_s()), Ghost(p_external_id())) };
    ends_opt(s, k, &c, Ghost(cat(p_s(), p_external_id())))
}

/// Ends of [29] `markupdecl`, with the content particles decided by `fcp`.
fn ends_markupdecl_c<FC: Fn(&[u32], usize) -> Vec<bool>>(s: &[u32], k: usize, fcp: &FC) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fcp, s, p_cp()),
    ensures
        is_ends(s@, k as int, p_markupdecl(), r@),
{
    proof {
        lemma_dtd_gen();
    }
    ends_markupdecl_gen(s, k, fcp, Ghost(p_cp()), &ends_entity_value, Ghost(p_entity_value()))
}

/// Ends of [28b] `intSubset`, with the content particles decided by `fcp`.
fn ends_int_subset_c<FC: Fn(&[u32], usize) -> Vec<bool>>(s: &[u32], k: usize, fcp: &FC) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fcp, s, p_cp()),
    ensures
        is_ends(s@, k as int, p_int_subset(), r@),
{
    proof {
        lemma_dtd_gen();
    }
    ends_int_subset_gen(s, k, fcp, Ghost(p_cp()), &ends_entity_value, Ghost(p_entity_value()))
}

/// Ends of `(markupdecl | S)*`, with the content particles decided by `fcp`.
fn ends_int_subset_without_pe_c<FC: Fn(&[u32], usize) -> Vec<bool>>(s: &[u32], k: usize, fcp: &FC) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fcp, s, p_cp()),
    ensures
        is_ends(s@, k as int, int_subset_without_pe(), r@),
{
    let md = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcp, s, p_cp()),
        ensures
            is_ends(s@, k as int, p_markupdecl(), r@),
        { ends_markupdecl_c(s, k, fcp) };
    let it = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcp, s, p_cp()),
        ensures
            is_ends(s@, k as int, alt(p_markupdecl(), p_s()), r@),
        { ends_alt(s, k, &md, &ends_s, Ghost(p_markupdecl()), Ghost(p_s())) };
    ends_star(s, k, &it, Ghost(alt(p_markupdecl(), p_s())))
}

/// Ends of [28] `doctypedecl`, with the content particles decided by `fcp`.
fn ends_doctypedecl_c<FC: Fn(&[u32], usize) -> Vec<bool>>(s: &[u32], k: usize, fcp: &FC) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fcp, s, p_cp()),
    ensures
        is_ends(s@, k as int, p_doctypedecl(), r@),
{
    proof {
        lemma_dtd_gen();
    }
    ends_doctypedecl_gen(s, k, fcp, Ghost(p_cp()))
}

/// Ends of `doctypedecl_external()`.
fn ends_doctypedecl_external_c<FC: Fn(&[u32], usize) -> Vec<bool>>(s: &[u32], k: usize, fcp: &FC) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fcp, s, p_cp()),
    ensures
        is_ends(s@, k as int, doctypedecl_external(), r@),
{
    let nope = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcp, s, p_cp()),
        ensures
            is_ends(s@, k as int, int_subset_without_pe(), r@),
        { ends_int_subset_without_pe_c(s, k, fcp) };
    let br = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcp, s, p_cp()),
        ensures
            is_ends(s@, k as int, cat(lit(str("[")), cat(int_subset_without_pe(), cat(lit(str("]")), opt(p_s())))), r@),
        { ends_cat4(s, k, &ends_lsq, &nope, &ends_rsq, &ends_opt_s, Ghost(lit(str("["))), Ghost(int_subset_without_pe()), Ghost(lit(str("]"))), Ghost(opt(p_s()))) };
    let obr = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcp, s, p_cp()),
        ensures
            is_ends(s@, k as int, opt(cat(lit(str("[")), cat(int_subset_without_pe(), cat(lit(str("]")), opt(p_s()))))), r@),
        { ends_opt(s, k, &br, Ghost(cat(lit(str("[")), cat(int_subset_without_pe(), cat(lit(str("]")), opt(p_s())))))) };
    let internal = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcp, s, p_cp()),
        ensures
            is_ends(s@, k as int, cat(lit(str("<!DOCTYPE")), cat(p_s(), cat(p_name_grammar(), cat(opt(p_s()), cat(opt(cat(lit(str("[")), cat(int_subset_without_pe(), cat(lit(str("]")), opt(p_s()))))), lit(str(">"))))))), r@),
        { ends_cat6(s, k, &ends_kw_doctype, &ends_s, &ends_name, &ends_opt_s, &obr, &ends_gt, Ghost(lit(str("<!DOCTYPE"))), Ghost(p_s()), Ghost(p_name_grammar()), Ghost(opt(p_s())), Ghost(opt(cat(lit(str("[")), cat(int_subset_without_pe(), cat(lit(str("]")), opt(p_s())))))), Ghost(lit(str(">")))) };
    let dt = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcp, s, p_cp()),
        ensures
            is_ends(s@, k as int, p_doctypedecl(), r@),
        { ends_doctypedecl_c(s, k, fcp) };
    ends_minus(
        s,
        k,
        &dt,
        &internal,
        Ghost(p_doctypedecl()),
        Ghost(cat(lit(str("<!DOCTYPE")), cat(p_s(), cat(p_name_grammar(), cat(opt(p_s()), cat(opt(cat(lit(str("[")), cat(int_subset_without_pe(), cat(lit(str("]")), opt(p_s()))))), lit(str(">")))))))),
    )
}

/// Ends of `prolog_exempt()`.
fn ends_prolog_exempt_c<FC: Fn(&[u32], usize) -> Vec<bool>>(s: &[u32], k: usize, fcp: &FC) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fcp, s, p_cp()),
    ensures
        is_ends(s@, k as int, prolog_exempt(), r@),
{
    let de = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcp, s, p_cp()),
        ensures
            is_ends(s@, k as int, doctypedecl_external(), r@),
        { ends_doctypedecl_external_c(s, k, fcp) };
    let dem = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcp, s, p_cp()),
        ensures
            is_ends(s@, k as int, cat(doctypedecl_external(), star(p_misc())), r@),
        { ends_cat(s, k, &de, &ends_star_misc, Ghost(doctypedecl_external()), Ghost(star(p_misc()))) };
    ends_cat3(
        s,
        k,
        &ends_opt_xml_decl_not_standalone,
        &ends_star_misc,
        &dem,
        Ghost(opt(minus(p_xml_decl(), xml_decl_standalone()))),
        Ghost(star(p_misc())),
        Ghost(cat(doctypedecl_external(), star(p_misc()))),
    )
}

// --- With the internal subset `x` ------------------------------------------------------------

fn ends_empty_when_empty(s: &[u32], k: usize, x: &[u32]) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, empty_when_empty(x@), r@),
{
    let mut r = no_ends(s);
    if x.is_empty() {
        r.set(k, true);
    }
    proof {
        assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (k <= j && empty_when_empty(x@)(s@.subrange(k as int, j)))) by {
            if k <= j {
                assert(s@.subrange(k as int, j).len() == j - k);
            }
        }
    }
    r
}

fn ends_exactly(s: &[u32], k: usize, x: &[u32], lx: bool, Ghost(l): Ghost<Lang>) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        lx == l(x@),
    ensures
        is_ends(s@, k as int, exactly(x@, l), r@),
{
    if lx {
        ends_lit(s, k, x)
    } else {
        no_ends(s)
    }
}

fn ends_subset_part(s: &[u32], k: usize, x: &[u32], lx: bool, Ghost(l): Ghost<Lang>) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        lx == l(x@),
    ensures
        is_ends(s@, k as int, subset_part(x@, l), r@),
{
    let gl: Ghost<Lang> = Ghost(l);
    let ew = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, empty_when_empty(x@), r@),
        { ends_empty_when_empty(s, k, x) };
    let ex = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            lx == gl@(x@),
        ensures
            is_ends(s@, k as int, exactly(x@, gl@), r@),
        { ends_exactly(s, k, x, lx, gl) };
    let br = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            lx == gl@(x@),
        ensures
            is_ends(s@, k as int, cat(lit(str("[")), cat(exactly(x@, gl@), cat(lit(str("]")), opt(p_s())))), r@),
        { ends_cat4(s, k, &ends_lsq, &ex, &ends_rsq, &ends_opt_s, Ghost(lit(str("["))), Ghost(exactly(x@, gl@)), Ghost(lit(str("]"))), Ghost(opt(p_s()))) };
    ends_alt(s, k, &ew, &br, Ghost(empty_when_empty(x@)), Ghost(cat(lit(str("[")), cat(exactly(x@, l), cat(lit(str("]")), opt(p_s()))))))
}

/// Ends of `prolog_declaring(x)`; `lx` and `lnope` say whether `x` is in [28b] `intSubset`
/// and in `int_subset_without_pe()`.
fn ends_prolog_declaring(s: &[u32], k: usize, x: &[u32], lx: bool, lnope: bool) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        lx == p_int_subset()(x@),
        lnope == int_subset_without_pe()(x@),
    ensures
        is_ends(s@, k as int, prolog_declaring(x@), r@),
{
    let ew = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
        ensures
            is_ends(s@, k as int, empty_when_empty(x@), r@),
        { ends_empty_when_empty(s, k, x) };
    let spn = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            lnope == int_subset_without_pe()(x@),
        ensures
            is_ends(s@, k as int, subset_part(x@, int_subset_without_pe()), r@),
        { ends_subset_part(s, k, x, lnope, Ghost(int_subset_without_pe())) };
    let spx = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            lx == p_int_subset()(x@),
        ensures
            is_ends(s@, k as int, subset_part(x@, p_int_subset()), r@),
        { ends_subset_part(s, k, x, lx, Ghost(p_int_subset())) };
    let di = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            lnope == int_subset_without_pe()(x@),
        ensures
            is_ends(s@, k as int, doctypedecl_internal(x@), r@),
        {
            ends_cat6(
                s,
                k,
                &ends_kw_doctype,
                &ends_s,
                &ends_name,
                &ends_opt_s,
                &spn,
                &ends_gt,
                Ghost(lit(str("<!DOCTYPE"))),
                Ghost(p_s()),
                Ghost(p_name_grammar()),
                Ghost(opt(p_s())),
                Ghost(subset_part(x@, int_subset_without_pe())),
                Ghost(lit(str(">"))),
            )
        };
    let dw = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            lx == p_int_subset()(x@),
        ensures
            is_ends(s@, k as int, doctypedecl_with(x@), r@),
        {
            ends_cat7(
                s,
                k,
                &ends_kw_doctype,
                &ends_s,
                &ends_name,
                &ends_s_external_id,
                &ends_opt_s,
                &spx,
                &ends_gt,
                Ghost(lit(str("<!DOCTYPE"))),
                Ghost(p_s()),
                Ghost(p_name_grammar()),
                Ghost(opt(cat(p_s(), p_external_id()))),
                Ghost(opt(p_s())),
                Ghost(subset_part(x@, p_int_subset())),
                Ghost(lit(str(">"))),
            )
        };
    let dim = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            lnope == int_subset_without_pe()(x@),
        ensures
            is_ends(s@, k as int, alt(cat(doctypedecl_internal(x@), star(p_misc())), empty_when_empty(x@)), r@),
        {
            let c = |s: &[u32], k: usize| -> (r: Vec<bool>)
                requires
                    k <= s@.len(),
                    lnope == int_subset_without_pe()(x@),
                ensures
                    is_ends(s@, k as int, cat(doctypedecl_internal(x@), star(p_misc())), r@),
                { ends_cat(s, k, &di, &ends_star_misc, Ghost(doctypedecl_internal(x@)), Ghost(star(p_misc()))) };
            ends_alt(s, k, &c, &ew, Ghost(cat(doctypedecl_internal(x@), star(p_misc()))), Ghost(empty_when_empty(x@)))
        };
    let dwm = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            lx == p_int_subset()(x@),
        ensures
            is_ends(s@, k as int, alt(cat(doctypedecl_with(x@), star(p_misc())), empty_when_empty(x@)), r@),
        {
            let c = |s: &[u32], k: usize| -> (r: Vec<bool>)
                requires
                    k <= s@.len(),
                    lx == p_int_subset()(x@),
                ensures
                    is_ends(s@, k as int, cat(doctypedecl_with(x@), star(p_misc())), r@),
                { ends_cat(s, k, &dw, &ends_star_misc, Ghost(doctypedecl_with(x@)), Ghost(star(p_misc()))) };
            ends_alt(s, k, &c, &ew, Ghost(cat(doctypedecl_with(x@), star(p_misc()))), Ghost(empty_when_empty(x@)))
        };
    let b1 = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            lnope == int_subset_without_pe()(x@),
        ensures
            is_ends(s@, k as int, cat(opt(p_xml_decl()), cat(star(p_misc()), alt(cat(doctypedecl_internal(x@), star(p_misc())), empty_when_empty(x@)))), r@),
        {
            ends_cat3(
                s,
                k,
                &ends_opt_xml_decl,
                &ends_star_misc,
                &dim,
                Ghost(opt(p_xml_decl())),
                Ghost(star(p_misc())),
                Ghost(alt(cat(doctypedecl_internal(x@), star(p_misc())), empty_when_empty(x@))),
            )
        };
    let b2 = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            lx == p_int_subset()(x@),
        ensures
            is_ends(s@, k as int, cat(xml_decl_standalone(), cat(star(p_misc()), alt(cat(doctypedecl_with(x@), star(p_misc())), empty_when_empty(x@)))), r@),
        {
            ends_cat3(
                s,
                k,
                &ends_xml_decl_standalone,
                &ends_star_misc,
                &dwm,
                Ghost(xml_decl_standalone()),
                Ghost(star(p_misc())),
                Ghost(alt(cat(doctypedecl_with(x@), star(p_misc())), empty_when_empty(x@))),
            )
        };
    ends_alt(
        s,
        k,
        &b1,
        &b2,
        Ghost(cat(opt(p_xml_decl()), cat(star(p_misc()), alt(cat(doctypedecl_internal(x@), star(p_misc())), empty_when_empty(x@))))),
        Ghost(cat(xml_decl_standalone(), cat(star(p_misc()), alt(cat(doctypedecl_with(x@), star(p_misc())), empty_when_empty(x@))))),
    )
}

/// The document `s` satisfies the constraint with the internal subset `x`.
#[verifier::opaque]
pub open spec fn declares(s: Seq<u32>, x: Seq<u32>) -> bool {
    cat(prolog_declaring(x), cat(element_in(declared_names(x)), star(p_misc())))(s)
}

/// Executable check for `declares(s, x)`.
fn declares_with(s: &[u32], x: &[u32]) -> (r: bool)
    ensures
        r == declares(s@, x@),
{
    reveal(declares);
    let lx = is_int_subset(x);
    let lnope = is_int_subset_without_pe(x);
    // A candidate whose prolog does not fit is rejected before the element table is built.
    let pd0 = ends_prolog_declaring(s, 0, x, lx, lnope);
    let mut any = false;
    let mut k: usize = 0;
    while k < pd0.len()
        invariant
            pd0@.len() == s@.len() + 1,
            k <= pd0@.len(),
            !any ==> forall|j: int| 0 <= j < k ==> !#[trigger] pd0@[j],
        decreases pd0@.len() - k,
    {
        if pd0[k] {
            any = true;
        }
        k += 1;
    }
    if !any {
        proof {
            if cat(prolog_declaring(x@), cat(element_in(declared_names(x@)), star(p_misc())))(s@) {
                let i = choose|i: int| 0 <= i <= s@.len() && prolog_declaring(x@)(s@.subrange(0, i)) && cat(element_in(declared_names(x@)), star(p_misc()))(s@.subrange(i, s@.len() as int));
                assert(pd0@[i]);
            }
        }
        return false;
    }
    let names = declared_names_of(x);
    let ghost ok = declared_names(x@);
    proof {
        assert forall|n: Seq<u32>| #[trigger] ok(n) <==> (predefined_entity(n) || exists|i: int| 0 <= i < names@.len() && names@[i]@ == n) by {
            if ge_declared_in(x@, n) {
                let j = choose|j: int| 0 <= j < names@.len() && #[trigger] names@[j]@ == n;
            }
        }
    }
    let t = element_in_table(s, names.as_slice(), Ghost(ok));
    let pd = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            lx == p_int_subset()(x@),
            lnope == int_subset_without_pe()(x@),
        ensures
            is_ends(s@, k as int, prolog_declaring(x@), r@),
        { ends_prolog_declaring(s, k, x, lx, lnope) };
    let el = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, element_in(declared_names(x@)), #[trigger] t@[k]@),
        ensures
            is_ends(_s2@, k2 as int, element_in(declared_names(x@)), r@),
        { copy_ends_of(&t[k2]) };
    let e = ends_cat3(
        s,
        0,
        &pd,
        &el,
        &ends_star_misc,
        Ghost(prolog_declaring(x@)),
        Ghost(element_in(declared_names(x@))),
        Ghost(star(p_misc())),
    );
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e[s.len()]
}

/// Executable check for `int_subset_without_pe()`.
fn is_int_subset_without_pe(x: &[u32]) -> (r: bool)
    ensures
        r == int_subset_without_pe()(x@),
{
    let tcp = cp_table_full(x);
    let cp = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == x@,
            k2 <= _s2@.len(),
            tcp@.len() == x@.len() + 1,
            forall|k: int| 0 <= k <= x@.len() ==> is_ends(x@, k, p_cp(), #[trigger] tcp@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { copy_ends_of(&tcp[k2]) };
    let e = ends_int_subset_without_pe_c(x, 0, &cp);
    assert(x@.subrange(0, x@.len() as int) =~= x@);
    e[x.len()]
}


// --- Where the internal subset is --------------------------------------------------------

/// The part of `u` from `off` is in `a b`: `a` ends at `off2`.
proof fn lemma_tail(a: Lang, b: Lang, u: Seq<u32>, off: int) -> (off2: int)
    requires
        0 <= off <= u.len(),
        cat(a, b)(u.subrange(off, u.len() as int)),
    ensures
        off <= off2 <= u.len(),
        a(u.subrange(off, off2)),
        b(u.subrange(off2, u.len() as int)),
{
    let y = u.subrange(off, u.len() as int);
    let i = choose|i: int| 0 <= i <= y.len() && a(y.subrange(0, i)) && b(y.subrange(i, y.len() as int));
    assert(y.subrange(i, y.len() as int) =~= u.subrange(off + i, u.len() as int));
    assert(y.subrange(0, i) =~= u.subrange(off, off + i));
    off + i
}

/// Where `x` is in `subset_part(x, l) '>'`, for a non-empty `x`.
proof fn lemma_subset_part_pos(x: Seq<u32>, l: Lang, u: Seq<u32>, off: int)
    requires
        x.len() > 0,
        0 <= off <= u.len(),
        cat(subset_part(x, l), lit(str(">")))(u.subrange(off, u.len() as int)),
    ensures
        off + 1 + x.len() < u.len(),
        u[off] == 0x5Bu32,
        u.subrange(off + 1, off + 1 + x.len()) == x,
        u[off + 1 + x.len()] == 0x5Du32,
        l(x),
{
    reveal_strlit("[");
    reveal_strlit("]");
    let e = lemma_tail(subset_part(x, l), lit(str(">")), u, off);
    let v = u.subrange(off, e);
    assert(v.subrange(0, v.len() as int) =~= v);
    let o1 = lemma_tail(lit(str("[")), cat(exactly(x, l), cat(lit(str("]")), opt(p_s()))), v, 0);
    assert(v.subrange(0, o1).len() == 1);
    assert(v.subrange(0, o1)[0] == v[0]);
    let o2 = lemma_tail(exactly(x, l), cat(lit(str("]")), opt(p_s())), v, o1);
    lemma_cat_lit_left(str("]"), opt(p_s()), v.subrange(o2, v.len() as int));
    assert(v.subrange(o2, v.len() as int).subrange(0, 1)[0] == v[o2]);
    assert(u.subrange(off + 1, off + 1 + x.len()) =~= v.subrange(o1, o2));
    assert(v[0] == u[off]);
    assert(v[o2] == u[off + 1 + x.len()]);
}

/// Where a non-empty internal subset `x` is in a `doctypedecl_internal(x)`.
proof fn lemma_doctypedecl_internal_pos(x: Seq<u32>, u: Seq<u32>) -> (o: int)
    requires
        x.len() > 0,
        doctypedecl_internal(x)(u),
    ensures
        1 <= o,
        o + x.len() < u.len(),
        u[o - 1] == 0x5Bu32,
        u.subrange(o, o + x.len()) == x,
        u[o + x.len()] == 0x5Du32,
        int_subset_without_pe()(x),
{
    let sp = subset_part(x, int_subset_without_pe());
    assert(u.subrange(0, u.len() as int) =~= u);
    let a1 = lemma_tail(lit(str("<!DOCTYPE")), cat(p_s(), cat(p_name_grammar(), cat(opt(p_s()), cat(sp, lit(str(">")))))), u, 0);
    let a2 = lemma_tail(p_s(), cat(p_name_grammar(), cat(opt(p_s()), cat(sp, lit(str(">"))))), u, a1);
    let a3 = lemma_tail(p_name_grammar(), cat(opt(p_s()), cat(sp, lit(str(">")))), u, a2);
    let a4 = lemma_tail(opt(p_s()), cat(sp, lit(str(">"))), u, a3);
    lemma_subset_part_pos(x, int_subset_without_pe(), u, a4);
    a4 + 1
}

/// Where a non-empty internal subset `x` is in a `doctypedecl_with(x)`.
proof fn lemma_doctypedecl_with_pos(x: Seq<u32>, u: Seq<u32>) -> (o: int)
    requires
        x.len() > 0,
        doctypedecl_with(x)(u),
    ensures
        1 <= o,
        o + x.len() < u.len(),
        u[o - 1] == 0x5Bu32,
        u.subrange(o, o + x.len()) == x,
        u[o + x.len()] == 0x5Du32,
        p_int_subset()(x),
{
    let sp = subset_part(x, p_int_subset());
    let ext = opt(cat(p_s(), p_external_id()));
    assert(u.subrange(0, u.len() as int) =~= u);
    let a1 = lemma_tail(lit(str("<!DOCTYPE")), cat(p_s(), cat(p_name_grammar(), cat(ext, cat(opt(p_s()), cat(sp, lit(str(">"))))))), u, 0);
    let a2 = lemma_tail(p_s(), cat(p_name_grammar(), cat(ext, cat(opt(p_s()), cat(sp, lit(str(">")))))), u, a1);
    let a3 = lemma_tail(p_name_grammar(), cat(ext, cat(opt(p_s()), cat(sp, lit(str(">"))))), u, a2);
    let a4 = lemma_tail(ext, cat(opt(p_s()), cat(sp, lit(str(">")))), u, a3);
    let a5 = lemma_tail(opt(p_s()), cat(sp, lit(str(">"))), u, a4);
    lemma_subset_part_pos(x, p_int_subset(), u, a5);
    a5 + 1
}

/// The position of `x` in a document whose prolog is `prolog_declaring(x)`, for a non-empty
/// `x`: right after a `[`, right before a `]`, and `x` is an internal subset.
#[verifier::opaque]
pub open spec fn subset_at(s: Seq<u32>, a: int, b: int) -> bool {
    &&& 1 <= a <= b < s.len()
    &&& s[a - 1] == 0x5Bu32
    &&& s[b] == 0x5Du32
    &&& (p_int_subset()(s.subrange(a, b)) || int_subset_without_pe()(s.subrange(a, b)))
}

/// In `a b (d m | e)` with `e` empty, where `d` is.
proof fn lemma_branch(a: Lang, b: Lang, d: Lang, m: Lang, e: Lang, u: Seq<u32>) -> (r: (int, int))
    requires
        cat(a, cat(b, alt(cat(d, m), e)))(u),
        forall|t: Seq<u32>| !#[trigger] e(t),
    ensures
        0 <= r.0 <= r.1 <= u.len(),
        d(u.subrange(r.0, r.1)),
{
    assert(u.subrange(0, u.len() as int) =~= u);
    let c1 = lemma_tail(a, cat(b, alt(cat(d, m), e)), u, 0);
    let c2 = lemma_tail(b, alt(cat(d, m), e), u, c1);
    assert(!e(u.subrange(c2, u.len() as int)));
    let c3 = lemma_tail(d, m, u, c2);
    (c2, c3)
}

/// Where the doctype declaration is in `prolog_declaring(x)`, for a non-empty `x`.
proof fn lemma_prolog_doctype(x: Seq<u32>, u: Seq<u32>) -> (r: (int, int, bool))
    requires
        x.len() > 0,
        prolog_declaring(x)(u),
    ensures
        0 <= r.0 <= r.1 <= u.len(),
        r.2 ==> doctypedecl_internal(x)(u.subrange(r.0, r.1)),
        !r.2 ==> doctypedecl_with(x)(u.subrange(r.0, r.1)),
{
    assert forall|t: Seq<u32>| !#[trigger] empty_when_empty(x)(t) by {}
    let b1 = cat(opt(p_xml_decl()), cat(star(p_misc()), alt(cat(doctypedecl_internal(x), star(p_misc())), empty_when_empty(x))));
    if b1(u) {
        let (c2, c3) = lemma_branch(opt(p_xml_decl()), star(p_misc()), doctypedecl_internal(x), star(p_misc()), empty_when_empty(x), u);
        (c2, c3, true)
    } else {
        let (c2, c3) = lemma_branch(xml_decl_standalone(), star(p_misc()), doctypedecl_with(x), star(p_misc()), empty_when_empty(x), u);
        (c2, c3, false)
    }
}

/// Where a non-empty `x` is in either form of the doctype declaration.
proof fn lemma_doctype_pos(x: Seq<u32>, v: Seq<u32>, internal: bool) -> (o: int)
    requires
        x.len() > 0,
        internal ==> doctypedecl_internal(x)(v),
        !internal ==> doctypedecl_with(x)(v),
    ensures
        1 <= o,
        o + x.len() < v.len(),
        v[o - 1] == 0x5Bu32,
        v.subrange(o, o + x.len()) == x,
        v[o + x.len()] == 0x5Du32,
        p_int_subset()(x) || int_subset_without_pe()(x),
{
    if internal {
        lemma_doctypedecl_internal_pos(x, v)
    } else {
        lemma_doctypedecl_with_pos(x, v)
    }
}

proof fn lemma_subset_position(s: Seq<u32>, x: Seq<u32>, rest: Lang)
    requires
        x.len() > 0,
        cat(prolog_declaring(x), rest)(s),
    ensures
        exists|a: int| #[trigger] subset_at(s, a, a + x.len()) && s.subrange(a, a + x.len()) == x,
{
    assert(s.subrange(0, s.len() as int) =~= s);
    let e = lemma_tail(prolog_declaring(x), rest, s, 0);
    let (c2, c3, internal) = lemma_prolog_doctype(x, s.subrange(0, e));
    assert(s.subrange(0, e).subrange(c2, c3) =~= s.subrange(c2, c3));
    let o = lemma_doctype_pos(x, s.subrange(c2, c3), internal);
    lemma_pos_in(s, c2, c3, o, x);
    lemma_make_subset_at(s, x, c2 + o);
}

/// Positions in `s[c2..c3]` are positions in `s`.
proof fn lemma_pos_in(s: Seq<u32>, c2: int, c3: int, o: int, x: Seq<u32>)
    requires
        0 <= c2 <= c3 <= s.len(),
        1 <= o,
        o + x.len() < c3 - c2,
        s.subrange(c2, c3)[o - 1] == 0x5Bu32,
        s.subrange(c2, c3).subrange(o, o + x.len()) == x,
        s.subrange(c2, c3)[o + x.len()] == 0x5Du32,
    ensures
        s[c2 + o - 1] == 0x5Bu32,
        s.subrange(c2 + o, c2 + o + x.len()) == x,
        s[c2 + o + x.len()] == 0x5Du32,
{
    assert(s.subrange(c2, c3).subrange(o, o + x.len()) =~= s.subrange(c2 + o, c2 + o + x.len()));
}

proof fn lemma_make_subset_at(s: Seq<u32>, x: Seq<u32>, a: int)
    requires
        1 <= a,
        a + x.len() < s.len(),
        s[a - 1] == 0x5Bu32,
        s.subrange(a, a + x.len()) == x,
        s[a + x.len()] == 0x5Du32,
        p_int_subset()(x) || int_subset_without_pe()(x),
    ensures
        subset_at(s, a, a + x.len()),
{
    reveal(subset_at);
}

/// A candidate position is one the checker tries.
proof fn lemma_subset_at_ends(s: Seq<u32>, a: int, b: int, e1: Seq<bool>, e2: Seq<bool>)
    requires
        1 <= a <= s.len(),
        is_ends(s, a, p_int_subset(), e1),
        is_ends(s, a, int_subset_without_pe(), e2),
        subset_at(s, a, b),
    ensures
        a <= b < s.len(),
        e1[b] || e2[b],
        s[b] == 0x5Du32,
{
    reveal(subset_at);
}

/// Candidates start right after a `[`.
proof fn lemma_subset_at_open(s: Seq<u32>, a: int, b: int)
    requires
        subset_at(s, a, b),
    ensures
        1 <= a <= b < s.len(),
        s[a - 1] == 0x5Bu32,
{
    reveal(subset_at);
}

// --- The constraint -------------------------------------------------------------------------

/// The documents for which the constraint does not apply.
pub open spec fn exempt_doc() -> Lang {
    cat(prolog_exempt(), cat(p_element(), star(p_misc())))
}

/// Executable check for `exempt_doc()`.
fn is_exempt(s: &[u32]) -> (r: bool)
    ensures
        r == exempt_doc()(s@),
{
    let tcp = cp_table_full(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tcp@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_cp(), #[trigger] tcp@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { copy_ends_of(&tcp[k2]) };
    let tel = element_table(s);
    let el = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tel@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_element(), r@),
        { copy_ends_of(&tel[k2]) };
    let pe = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tcp@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_cp(), #[trigger] tcp@[k]@),
        ensures
            is_ends(_s2@, k2 as int, prolog_exempt(), r@),
        { ends_prolog_exempt_c(_s2, k2, &cp) };
    let ex = ends_cat3(s, 0, &pe, &el, &ends_star_misc, Ghost(prolog_exempt()), Ghost(p_element()), Ghost(star(p_misc())));
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    ex[s.len()]
}

/// Tries every candidate position of the internal subset.
fn search_subsets(s: &[u32]) -> (r: bool)
    requires
        !declares(s@, Seq::<u32>::empty()),
    ensures
        r ==> exists|x: Seq<u32>| declares(s@, x),
        !r ==> forall|a2: int, b2: int| #[trigger] subset_at(s@, a2, b2) ==> !declares(s@, s@.subrange(a2, b2)),
{
    let tcp = cp_table_full(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tcp@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_cp(), #[trigger] tcp@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { copy_ends_of(&tcp[k2]) };
    assert forall|k2: usize| k2 <= s@.len() implies #[trigger] cp.requires((s, k2)) by {}
    proof {
        assert forall|a2: int, b2: int| a2 <= 0 && #[trigger] subset_at(s@, a2, b2) implies !declares(s@, s@.subrange(a2, b2)) by {
            lemma_subset_at_open(s@, a2, b2);
        }
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s@.len(),
            ends_fn_at(&cp, s, p_cp()),
            !declares(s@, Seq::<u32>::empty()),
            forall|a2: int, b2: int| a2 <= i && #[trigger] subset_at(s@, a2, b2) ==> !declares(s@, s@.subrange(a2, b2)),
        decreases s@.len() - i,
    {
        let a = i + 1;
        if s[i] == 0x5B {
            let e1 = ends_int_subset_c(s, a, &cp);
            let e2 = ends_int_subset_without_pe_c(s, a, &cp);
            let mut b: usize = a;
            proof {
                assert forall|b2: int| b2 < b && #[trigger] subset_at(s@, a as int, b2) implies !declares(s@, s@.subrange(a as int, b2)) by {
                    lemma_subset_at_open(s@, a as int, b2);
                }
            }
            while b < s.len()
                invariant
                    a == i + 1,
                    i < s@.len(),
                    a <= b <= s@.len(),
                    ends_fn_at(&cp, s, p_cp()),
                    !declares(s@, Seq::<u32>::empty()),
                    is_ends(s@, a as int, p_int_subset(), e1@),
                    is_ends(s@, a as int, int_subset_without_pe(), e2@),
                    forall|b2: int| b2 < b && #[trigger] subset_at(s@, a as int, b2) ==> !declares(s@, s@.subrange(a as int, b2)),
                decreases s@.len() - b,
            {
                // The empty subset was tried before the search.
                if b > a && (e1[b] || e2[b]) && s[b] == 0x5D {
                    let x = slice_subrange(s, a, b);
                    if declares_with(s, x) {
                        return true;
                    }
                }
                proof {
                    assert forall|b2: int| b2 < b + 1 && #[trigger] subset_at(s@, a as int, b2) implies !declares(s@, s@.subrange(a as int, b2)) by {
                        if b2 == b {
                            lemma_subset_at_ends(s@, a as int, b2, e1@, e2@);
                            if b2 == a {
                                assert(s@.subrange(a as int, b2) =~= Seq::<u32>::empty());
                            }
                        }
                    }
                }
                b += 1;
            }
            proof {
                assert forall|a2: int, b2: int| a2 <= i + 1 && #[trigger] subset_at(s@, a2, b2) implies !declares(s@, s@.subrange(a2, b2)) by {
                    if a2 == i + 1 {
                        lemma_subset_at_open(s@, a2, b2);
                    }
                }
            }
        } else {
            proof {
                assert forall|a2: int, b2: int| a2 <= i + 1 && #[trigger] subset_at(s@, a2, b2) implies !declares(s@, s@.subrange(a2, b2)) by {
                    if a2 == i + 1 {
                        lemma_subset_at_open(s@, a2, b2);
                    }
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|a2: int, b2: int| #[trigger] subset_at(s@, a2, b2) implies !declares(s@, s@.subrange(a2, b2)) by {
            lemma_subset_at_open(s@, a2, b2);
        }
    }
    false
}

/// The constraint holds exactly when the document is exempt, or some internal subset
/// (empty, or at a candidate position) makes it hold.
proof fn lemma_wfc_cases(s: Seq<u32>)
    ensures
        wfc_entity_declared()(s) <==> (exempt_doc()(s) || exists|x: Seq<u32>| declares(s, x)),
        (exists|x: Seq<u32>| declares(s, x)) ==> (declares(s, Seq::<u32>::empty()) || exists|a2: int, b2: int| #[trigger] subset_at(s, a2, b2) && declares(s, s.subrange(a2, b2))),
{
    reveal(declares);
    if exists|x: Seq<u32>| declares(s, x) {
        let x = choose|x: Seq<u32>| declares(s, x);
        if x.len() == 0 {
            assert(x =~= Seq::<u32>::empty());
        } else {
            lemma_subset_position(s, x, cat(element_in(declared_names(x)), star(p_misc())));
            let a2 = choose|a2: int| #[trigger] subset_at(s, a2, a2 + x.len()) && s.subrange(a2, a2 + x.len()) == x;
            assert(subset_at(s, a2, a2 + x.len()) && declares(s, s.subrange(a2, a2 + x.len())));
        }
    }
    if wfc_entity_declared()(s) && !exempt_doc()(s) {
        let x = choose|x: Seq<u32>| #[trigger] cat(prolog_declaring(x), cat(element_in(declared_names(x)), star(p_misc())))(s);
        assert(declares(s, x));
    }
    if exists|x: Seq<u32>| declares(s, x) {
        let x = choose|x: Seq<u32>| declares(s, x);
        assert(cat(prolog_declaring(x), cat(element_in(declared_names(x)), star(p_misc())))(s));
    }
}

/// Executable check for WFC: Entity Declared on a document.
pub fn is_entity_declared(s: &[u32]) -> (r: bool)
    ensures
        r == wfc_entity_declared()(s@),
{
    proof {
        lemma_wfc_cases(s@);
    }
    if is_exempt(s) {
        return true;
    }
    let empty: &[u32] = &[];
    if declares_with(s, empty) {
        proof {
            assert(empty@ =~= Seq::<u32>::empty());
        }
        return true;
    }
    proof {
        assert(empty@ =~= Seq::<u32>::empty());
    }
    search_subsets(s)
}

/// Executable check of a document for WFC: Entity Declared: [1], then the constraint.
pub fn check_entity_declared(s: &[u32]) -> (r: WfResult)
    ensures
        r == spec_entity_declared_result(s@),
{
    if !is_document(s) {
        WfResult::NotWellFormed(Rule::P1Document)
    } else if !is_entity_declared(s) {
        WfResult::NotWellFormed(Rule::WfcEntityDeclared)
    } else {
        WfResult::WellFormed
    }
}

} // verus!
