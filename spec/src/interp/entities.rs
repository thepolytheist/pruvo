//! Checkers for the entity layer (`spec/src/entities.rs`, decision 0005).
//!
//! The grammar of §3 with entity references restricted to the names `ok` is checked with
//! the generic depth table of `interp::element` (`w_tags_items_table`). The checkers learn
//! `ok` from an executable test of a name, `okf` with `whole_fn(okf, ok)`.

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::{att_value_char_dquote, att_value_char_squote, p_s};
#[cfg(verus_only)]
use crate::common::{entity_value_char_dquote, entity_value_char_squote, p_entity_value, space};
#[cfg(verus_only)]
use crate::document::p_document;
#[cfg(verus_only)]
use crate::dtd::p_int_subset;
#[cfg(verus_only)]
use crate::dtd::{p_decl_sep, p_doctypedecl, p_markupdecl};
#[cfg(verus_only)]
use crate::element::{content_with, p_content, p_element, p_etag};
#[cfg(verus_only)]
use crate::element_decl::p_cp;
#[cfg(verus_only)]
use crate::encoding::p_encoding_decl;
#[cfg(verus_only)]
use crate::entities::*;
#[cfg(verus_only)]
use crate::entity_decl::{p_entity_def, p_ge_decl};
#[cfg(verus_only)]
use crate::entity_decl::{p_external_id, p_ndata_decl};
#[cfg(verus_only)]
use crate::expansion::combine_measures;
use crate::expansion::{Budget, DEFAULT_BUDGET, ExpansionResult};
#[cfg(verus_only)]
use crate::expansion::{
    attlist_default_refs, default_reachable, default_reachable_declaring, dflt_measures,
    root_measure,
};
#[cfg(verus_only)]
use crate::expansion::{
    budget_lim, combine_doc, doc_split, doc_split_raw, dtd_fails, dtd_limit, dtd_measure,
    element_refs, entities_att_no_external, entities_att_no_lt, entities_att_text,
    entities_content, entities_declared, entities_legal_characters, entities_parsed, reachable,
    reachable_declaring, ref_path, rt_refs, wfc_no_recursion,
};
#[cfg(verus_only)]
use crate::expansion::{
    doc_measures, exceeds, measure_at, measures_of, over, spec_expansion_result,
};
#[cfg(verus_only)]
use crate::expansion::{
    element_char_refs, int_subset_legal_chars, replacement_text, rt_char_refs, rt_of,
};
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::cdata::w_cd_sect;
use crate::interp::chars::is_char;
use crate::interp::comment::w_comment;
use crate::interp::common::w_entity_value;
use crate::interp::common::w_opt_s;
use crate::interp::common::w_s;
use crate::interp::common::{ends_opt_s, ends_s, is_space};
#[cfg(verus_only)]
use crate::interp::depth::*;
use crate::interp::document::{document_ends, is_document};
#[cfg(verus_only)]
use crate::interp::dtd::lemma_dtd_gen;
use crate::interp::dtd::w_doctypedecl_gen;
use crate::interp::dtd::w_int_subset_gen;
use crate::interp::dtd::w_markupdecl_gen;
use crate::interp::dtd::{
    is_ev_char_dquote, is_ev_char_squote, is_int_subset, is_pes_in_internal_subset,
};
use crate::interp::element::name_run;
#[cfg(verus_only)]
use crate::interp::element::{
    content_items_with, lemma_content_items, lemma_tags_nests, tags_fn, tags_items_fn,
};
use crate::interp::element::{element_table, w_tags_items_table, w_tags_table};
use crate::interp::element_decl::cp_wtable;
use crate::interp::ends::*;
use crate::interp::entity_decl::ends_external_id;
use crate::interp::entity_decl::{w_entity_def, w_external_id, w_ndata_decl};
use crate::interp::expansion::{is_int_subset_legal_chars, replacement_text_of};
#[cfg(verus_only)]
use crate::interp::grammar::{lemma_cat_lit_left, lemma_plus_class};
use crate::interp::measure::{Sx, join_sx, split_summary};
#[cfg(verus_only)]
use crate::interp::measure::{
    caps_of, cl, comb, comp, cv, join_o, le_c, lemma_comb_summ, lemma_measures_of_empty,
    lemma_summ_over, limit_comp, msr, split_exceeds, summ_ok, sv,
};
#[cfg(verus_only)]
use crate::interp::measure::{caps_ok, combine2};
use crate::interp::names::ends_name;
#[cfg(verus_only)]
use crate::interp::names::lemma_name_grammar;
use crate::interp::names::w_name;
use crate::interp::names::{is_name, is_name_start_char};
use crate::interp::params::{ReadBX, ReadX, RootX, dtd_read_bx, dtd_read_x, dtd_roots_x};
#[cfg(verus_only)]
use crate::interp::params::{
    lemma_dtd_read_b, lemma_dtd_read_b_cases, lemma_dtd_read_b_same, lemma_dtd_read_b_within, mv,
    read_rule, roots_ok, strip, within,
};
use crate::interp::pi::w_pi;
use crate::interp::references::{is_char_ref, is_char_ref_to, w_pe_reference, w_reference};
use crate::interp::refgraph::char_refs_ok;
use crate::interp::refgraph::{Lists, Tables, split_first_broken, tables_of};
#[cfg(verus_only)]
use crate::interp::refgraph::{
    cs_legal, from_roots, lists_ok, names_are, node_ok, split_ok, split_ok_where, tables_ok,
};
#[cfg(verus_only)]
use crate::interp::refscan::{
    RefT, items_ok, lemma_char_refs_are_char_refs, lemma_char_refs_scan, lemma_element_refs_iff,
    refs_view,
};
use crate::interp::refscan::{
    attlist_default_refs_of, element_char_refs_known, element_refs_known,
};
use crate::interp::wends::*;
use crate::interp::xml_decl::w_eq;
use crate::interp::xml_decl::w_misc;
use crate::interp::xml_decl::w_xml_decl;
use crate::interp::xml_decl::{ends_misc, ends_xml_decl, is_encoding_decl, is_version_info};
use crate::model::Limit;
#[cfg(verus_only)]
use crate::names::{p_name_char, p_name_grammar, p_name_start_char};
use crate::params::DefaultRoot;
#[cfg(verus_only)]
use crate::params::{Read, ReadB, doc_standalone, dtd_read, dtd_read_b, dtd_roots, dtd_text};
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::prolog::{digit, p_eq, p_misc, p_version_info, p_xml_decl};
#[cfg(verus_only)]
use crate::references::{
    hex_digit, p_char_ref, p_entity_ref, p_pe_reference, p_reference, wfc_legal_character,
};
use crate::rules::{Rule, WfResult};
use vstd::prelude::*;
use vstd::slice::{slice_subrange, slice_to_vec};

verus! {

// --- Names ----------------------------------------------------------------------------------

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
pub fn w_name_in<F: Fn(&[u32]) -> bool>(s: &[u32], k: usize, okf: &F, Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        whole_fn(okf, ok),
    ensures
        r.wf(),
        is_ends(s@, k as int, name_in(ok), r@),
{
    // The ends of `Name`, filtered by `okf` within their window.
    let en = w_name(s, k);
    let mut bits: Vec<bool> = Vec::new();
    let mut q: usize = 0;
    while q < en.bits.len()
        invariant
            en.wf(),
            en@.len() == s@.len() + 1,
            is_ends(s@, k as int, p_name_grammar(), en@),
            whole_fn(okf, ok),
            q <= en.bits@.len(),
            bits@.len() == q,
            forall|p: int| 0 <= p < q ==> (#[trigger] bits@[p] <==> (en.bits@[p] && name_in(ok)(s@.subrange(k as int, en.lo + p)))),
        decreases en.bits@.len() - q,
    {
        let j = en.lo + q;
        let v = if en.bits[q] {
            proof {
                assert(en@[j as int]);
            }
            let n = slice_subrange(s, k, j);
            okf(n)
        } else {
            false
        };
        bits.push(v);
        q += 1;
    }
    let r = Ends { n: en.n, lo: en.lo, bits };
    proof {
        assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (k <= j && name_in(ok)(s@.subrange(k as int, j)))) by {
            assert(en@[j] == win_at(en.lo, en.bits@, j));
            if en.lo <= j < en.lo + en.bits@.len() {
                assert(bits@[j - en.lo] <==> (en.bits@[j - en.lo] && name_in(ok)(s@.subrange(k as int, j))));
            }
        }
    }
    r
}

// --- Literals -------------------------------------------------------------------------------

fn w_amp(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("&")), r@),
{
    let t: &[u32] = &[0x26];
    proof {
        reveal_strlit("&");
        assert(t@ =~= str("&"));
    }
    w_lit(s, k, t)
}

pub(crate) fn ends_semi(s: &[u32], k: usize) -> (r: Vec<bool>)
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

pub(crate) fn w_semi(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str(";")), r@),
{
    let t: &[u32] = &[0x3B];
    proof {
        reveal_strlit(";");
        assert(t@ =~= str(";"));
    }
    w_lit(s, k, t)
}

fn w_dq(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("\"")), r@),
{
    let t: &[u32] = &[0x22];
    proof {
        reveal_strlit("\"");
        assert(t@ =~= str("\""));
    }
    w_lit(s, k, t)
}

fn w_sq(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("'")), r@),
{
    let t: &[u32] = &[0x27];
    proof {
        reveal_strlit("'");
        assert(t@ =~= str("'"));
    }
    w_lit(s, k, t)
}

fn w_lt(s: &[u32], k: usize) -> (r: Ends)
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

pub(crate) fn ends_gt(s: &[u32], k: usize) -> (r: Vec<bool>)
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

pub(crate) fn w_gt(s: &[u32], k: usize) -> (r: Ends)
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

fn w_slash_gt(s: &[u32], k: usize) -> (r: Ends)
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

// --- References and attribute values --------------------------------------------------------

/// Ends of [66] `CharRef`.
fn w_char_ref(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_char_ref(), r@),
{
    proof {
        reveal_strlit("&#");
        reveal_strlit("&#x");
        lemma_starts_with_lit(str("&#"), cat(plus(class(digit())), lit(str(";"))));
        lemma_starts_with_lit(str("&#x"), cat(plus(class(hex_digit())), lit(str(";"))));
        assert(starts_with(p_char_ref(), 0x26u32));
    }
    w_whole_from(s, k, &is_char_ref, Ghost(p_char_ref()), 0x26)
}

/// Ends of [68] `EntityRef` with its `Name` in `ok`.
pub fn w_entity_ref_in<F: Fn(&[u32]) -> bool>(s: &[u32], k: usize, okf: &F, Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        whole_fn(okf, ok),
    ensures
        r.wf(),
        is_ends(s@, k as int, entity_ref_in(ok), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let nm = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, name_in(gok@), r@),
        { w_name_in(s, k, okf, gok) };
    proof {
        lemma_entity_ref_in(ok);
    }
    w_cat3(s, k, &w_amp, &nm, &w_semi, Ghost(lit(str("&"))), Ghost(name_in(ok)), Ghost(lit(str(";"))))
}

/// Ends of [67] `Reference` with entity names in `ok`.
pub fn w_reference_in<F: Fn(&[u32]) -> bool>(s: &[u32], k: usize, okf: &F, Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        whole_fn(okf, ok),
    ensures
        r.wf(),
        is_ends(s@, k as int, reference_in(ok), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let er = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, entity_ref_in(gok@), r@),
        { w_entity_ref_in(s, k, okf, gok) };
    w_alt(s, k, &er, &w_char_ref, Ghost(entity_ref_in(ok)), Ghost(p_char_ref()))
}

/// Executable check for the class `att_value_char_dquote`.
fn is_att_value_char_dquote(c: u32) -> (r: bool)
    ensures
        r == att_value_char_dquote()(c),
{
    is_char(c) && c != 0x3C && c != 0x26 && c != 0x22
}

fn w_class_dq(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, class(att_value_char_dquote()), r@),
{
    w_class(s, k, &is_att_value_char_dquote, Ghost(att_value_char_dquote()))
}

/// Ends of the `\"`-quoted branch of [10] `AttValue` with entity names in `ok`.
fn w_att_value_dq_in<F: Fn(&[u32]) -> bool>(s: &[u32], k: usize, okf: &F, Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        whole_fn(okf, ok),
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("\"")), cat(star(alt(class(att_value_char_dquote()), reference_in(ok))), lit(str("\"")))), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let rf = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, reference_in(gok@), r@),
        { w_reference_in(s, k, okf, gok) };
    let piece = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(class(att_value_char_dquote()), reference_in(gok@)), r@),
        { w_alt(s, k, &w_class_dq, &rf, Ghost(class(att_value_char_dquote())), Ghost(reference_in(gok@))) };
    let body = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, star(alt(class(att_value_char_dquote()), reference_in(gok@))), r@),
        { w_star(s, k, &piece, Ghost(alt(class(att_value_char_dquote()), reference_in(gok@)))) };
    w_cat3(
        s,
        k,
        &w_dq,
        &body,
        &w_dq,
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

fn w_class_sq(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, class(att_value_char_squote()), r@),
{
    w_class(s, k, &is_att_value_char_squote, Ghost(att_value_char_squote()))
}

/// Ends of the `'`-quoted branch of [10] `AttValue` with entity names in `ok`.
fn w_att_value_sq_in<F: Fn(&[u32]) -> bool>(s: &[u32], k: usize, okf: &F, Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        whole_fn(okf, ok),
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("'")), cat(star(alt(class(att_value_char_squote()), reference_in(ok))), lit(str("'")))), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let rf = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, reference_in(gok@), r@),
        { w_reference_in(s, k, okf, gok) };
    let piece = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(class(att_value_char_squote()), reference_in(gok@)), r@),
        { w_alt(s, k, &w_class_sq, &rf, Ghost(class(att_value_char_squote())), Ghost(reference_in(gok@))) };
    let body = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, star(alt(class(att_value_char_squote()), reference_in(gok@))), r@),
        { w_star(s, k, &piece, Ghost(alt(class(att_value_char_squote()), reference_in(gok@)))) };
    w_cat3(
        s,
        k,
        &w_sq,
        &body,
        &w_sq,
        Ghost(lit(str("'"))),
        Ghost(star(alt(class(att_value_char_squote()), reference_in(ok)))),
        Ghost(lit(str("'"))),
    )
}

/// Ends of [10] `AttValue` with entity names in `ok`.
pub fn w_att_value_in<F: Fn(&[u32]) -> bool>(s: &[u32], k: usize, okf: &F, Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        whole_fn(okf, ok),
    ensures
        r.wf(),
        is_ends(s@, k as int, att_value_in(ok), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let d = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(lit(str("\"")), cat(star(alt(class(att_value_char_dquote()), reference_in(gok@))), lit(str("\"")))), r@),
        { w_att_value_dq_in(s, k, okf, gok) };
    let q = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(lit(str("'")), cat(star(alt(class(att_value_char_squote()), reference_in(gok@))), lit(str("'")))), r@),
        { w_att_value_sq_in(s, k, okf, gok) };
    w_alt(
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
pub fn w_attribute_in<F: Fn(&[u32]) -> bool>(s: &[u32], k: usize, okf: &F, Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        whole_fn(okf, ok),
    ensures
        r.wf(),
        is_ends(s@, k as int, attribute_in(ok), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let av = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, att_value_in(gok@), r@),
        { w_att_value_in(s, k, okf, gok) };
    w_cat3(s, k, &w_name, &w_eq, &av, Ghost(p_name_grammar()), Ghost(p_eq()), Ghost(att_value_in(ok)))
}

/// Ends of `(S Attribute)*` with entity names in `ok`.
fn w_atts_in<F: Fn(&[u32]) -> bool>(s: &[u32], k: usize, okf: &F, Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        whole_fn(okf, ok),
    ensures
        r.wf(),
        is_ends(s@, k as int, star(cat(p_s(), attribute_in(ok))), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let at = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, attribute_in(gok@), r@),
        { w_attribute_in(s, k, okf, gok) };
    let sa = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_s(), attribute_in(gok@)), r@),
        { w_cat(s, k, &w_s, &at, Ghost(p_s()), Ghost(attribute_in(gok@))) };
    w_star(s, k, &sa, Ghost(cat(p_s(), attribute_in(ok))))
}

/// Ends of `stag_in(ok)`.
pub fn w_stag_in<F: Fn(&[u32]) -> bool>(s: &[u32], k: usize, okf: &F, Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        whole_fn(okf, ok),
    ensures
        r.wf(),
        is_ends(s@, k as int, stag_in(ok), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let atts = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, star(cat(p_s(), attribute_in(gok@))), r@),
        { w_atts_in(s, k, okf, gok) };
    w_cat5(
        s,
        k,
        &w_lt,
        &w_name,
        &atts,
        &w_opt_s,
        &w_gt,
        Ghost(lit(str("<"))),
        Ghost(p_name_grammar()),
        Ghost(star(cat(p_s(), attribute_in(ok)))),
        Ghost(opt(p_s())),
        Ghost(lit(str(">"))),
    )
}

/// Ends of `empty_elem_tag_in(ok)`.
pub fn w_empty_elem_tag_in<F: Fn(&[u32]) -> bool>(s: &[u32], k: usize, okf: &F, Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        whole_fn(okf, ok),
    ensures
        r.wf(),
        is_ends(s@, k as int, empty_elem_tag_in(ok), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let atts = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, star(cat(p_s(), attribute_in(gok@))), r@),
        { w_atts_in(s, k, okf, gok) };
    w_cat5(
        s,
        k,
        &w_lt,
        &w_name,
        &atts,
        &w_opt_s,
        &w_slash_gt,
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

fn w_other_items(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, alt(p_cd_sect(), alt(p_pi(), p_comment())), r@),
{
    let pc = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(p_pi(), p_comment()), r@),
        { w_alt(s, k, &w_pi, &w_comment, Ghost(p_pi()), Ghost(p_comment())) };
    w_alt(s, k, &w_cd_sect, &pc, Ghost(p_cd_sect()), Ghost(alt(p_pi(), p_comment())))
}

/// Ends of `items_in(ok)`.
fn w_items_in<F: Fn(&[u32]) -> bool>(s: &[u32], k: usize, okf: &F, Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        whole_fn(okf, ok),
    ensures
        r.wf(),
        is_ends(s@, k as int, items_in(ok), r@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let rf = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, reference_in(gok@), r@),
        { w_reference_in(s, k, okf, gok) };
    w_alt(s, k, &rf, &w_other_items, Ghost(reference_in(ok)), Ghost(alt(p_cd_sect(), alt(p_pi(), p_comment()))))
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
pub fn element_in_table<F: Fn(&[u32]) -> bool>(s: &[u32], okf: &F, Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (t: Vec<Vec<bool>>)
    requires
        whole_fn(okf, ok),
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, element_in(ok), #[trigger] t@[k]@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let st = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, stag_in(gok@), r@),
        { w_stag_in(s, k, okf, gok) };
    let em = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, empty_elem_tag_in(gok@), r@),
        { w_empty_elem_tag_in(s, k, okf, gok) };
    let it = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, items_in(gok@), r@),
        { w_items_in(s, k, okf, gok) };
    proof {
        lemma_stag_in_marker(ok);
        lemma_element_in_fix(ok);
    }
    let z = no_ends(s);
    let _zl = z.len();
    w_tags_items_table(s, &st, Ghost(stag_in(ok)), &em, Ghost(empty_elem_tag_in(ok)), &it, Ghost(items_in(ok)))
}

// --- The names an internal subset declares ------------------------------------------------

fn w_kw_entity_decl(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("<!ENTITY")), r@),
{
    let t: &[u32] = &[0x3C, 0x21, 0x45, 0x4E, 0x54, 0x49, 0x54, 0x59];
    proof {
        reveal_strlit("<!ENTITY");
        assert(t@ =~= str("<!ENTITY"));
    }
    w_lit(s, k, t)
}

/// Windowed: Ends of `GEDecl` with its `Name` fixed to `n`.
fn w_ge_decl_named(s: &[u32], k: usize, n: &[u32]) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, ge_decl_named(n@), r@),
{
    let ln = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, lit(n@), r@),
        { w_lit(s, k, n) };
    w_cat7(
        s,
        k,
        &w_kw_entity_decl,
        &w_s,
        &ln,
        &w_s,
        &w_entity_def,
        &w_opt_s,
        &w_gt,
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
pub proof fn lemma_mid(a: Lang, b: Lang, u: Seq<u32>, off: int, end: int) -> (mid: int)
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
    lemma_ge_shape_tl(x, i, m, p_int_subset())
}

/// The shape of a `GEDecl` named `m` at `i`, followed by anything in `tl`.
proof fn lemma_ge_shape_tl(x: Seq<u32>, i: int, m: Seq<u32>, tl: Lang) -> (q: int)
    requires
        0 <= i <= x.len(),
        p_name_grammar()(m),
        cat(ge_decl_named(m), tl)(x.subrange(i, x.len() as int)),
    ensures
        1 <= q,
        i + 8 + q + m.len() < x.len(),
        x.subrange(i, i + 8) == str("<!ENTITY"),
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
        tl,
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
    lemma_ge_run_tl(x, i, m, p, q, p_int_subset());
}

/// The name of a `GEDecl` at `i`, followed by anything in `tl`, is the run of `NameChar`s
/// after the whitespace after `<!ENTITY`.
proof fn lemma_ge_run_tl(x: Seq<u32>, i: int, m: Seq<u32>, p: int, q: int, tl: Lang)
    requires
        0 <= i <= x.len(),
        p_name_grammar()(m),
        cat(ge_decl_named(m), tl)(x.subrange(i, x.len() as int)),
        i + 8 <= p <= x.len(),
        forall|j: int| i + 8 <= j < p ==> space()(#[trigger] x[j]),
        p < x.len() ==> !space()(x[p]),
        p <= q <= x.len(),
        forall|j: int| p <= j < q ==> p_name_char(#[trigger] x[j]),
        q < x.len() ==> !p_name_char(x[q]),
    ensures
        x.subrange(p, q) == m,
{
    let qq = lemma_ge_shape_tl(x, i, m, tl);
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
pub fn copy_slice(a: &[u32]) -> (r: Vec<u32>)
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
pub fn space_run(s: &[u32], i: usize) -> (r: usize)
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

// --- Where an element can start --------------------------------------------------------------

/// `<` then a `Name` starts with `<` and a `NameStartChar`.
proof fn lemma_lt_name(rest: Lang, u: Seq<u32>)
    requires
        cat(lit(str("<")), cat(p_name_grammar(), rest))(u),
    ensures
        u.len() >= 2,
        u[0] == 0x3C,
        p_name_start_char(u[1]),
{
    reveal_strlit("<");
    lemma_cat_lit_left(str("<"), cat(p_name_grammar(), rest), u);
    assert(u.subrange(0, 1)[0] == u[0]);
    let v = u.subrange(1, u.len() as int);
    let i = choose|i: int| 0 <= i <= v.len() && p_name_grammar()(v.subrange(0, i)) && rest(v.subrange(i, v.len() as int));
    lemma_name_grammar(v.subrange(0, i));
    assert(v.subrange(0, i)[0] == u[1]);
}

/// A start tag or an empty-element tag, with entity names in `ok`, starts with `<` and a
/// `NameStartChar`.
proof fn lemma_tag_start(ok: spec_fn(Seq<u32>) -> bool, r1: Lang, t: Seq<u32>)
    requires
        alt(empty_elem_tag_in(ok), cat(stag_in(ok), r1))(t),
    ensures
        t.len() >= 2,
        t[0] == 0x3C,
        p_name_start_char(t[1]),
{
    if empty_elem_tag_in(ok)(t) {
        lemma_lt_name(cat(star(cat(p_s(), attribute_in(ok))), cat(opt(p_s()), lit(str("/>")))), t);
    } else {
        let m = choose|m: int| 0 <= m <= t.len() && stag_in(ok)(t.subrange(0, m)) && r1(t.subrange(m, t.len() as int));
        let u = t.subrange(0, m);
        lemma_lt_name(cat(star(cat(p_s(), attribute_in(ok))), cat(opt(p_s()), lit(str(">")))), u);
        assert(u[0] == t[0] && u[1] == t[1]);
    }
}

/// An element of `kind_elem` starts with `<` and a `NameStartChar`.
proof fn lemma_kind_elem_start(kind: u8, x: Seq<u32>, t: Seq<u32>)
    requires
        kind_elem(kind, x)(t),
    ensures
        t.len() >= 2,
        t[0] == 0x3C,
        p_name_start_char(t[1]),
{
    let ok = not_bound(x, kind_def(kind));
    if kind == 0 {
        lemma_element_in_start(ok, t);
    } else {
        let d = choose|d: nat| #[trigger] element_att_in_at(ok, d)(t);
        assert(d != 0);
        let e = element_att_in_at(ok, (d - 1) as nat);
        assert(element_att_in_at(ok, d) == element_att_in_with(ok, e));
        lemma_tag_start(ok, cat(content_with(e), p_etag()), t);
    }
}

/// An element of `element_in(ok)` starts with `<` and a `NameStartChar`.
proof fn lemma_element_in_start(ok: spec_fn(Seq<u32>) -> bool, t: Seq<u32>)
    requires
        element_in(ok)(t),
    ensures
        t.len() >= 2,
        t[0] == 0x3C,
        p_name_start_char(t[1]),
{
    let d = choose|d: nat| #[trigger] element_in_at(ok, d)(t);
    assert(d != 0);
    let e = element_in_at(ok, (d - 1) as nat);
    assert(element_in_at(ok, d) == element_in_with(ok, e));
    lemma_tag_start(ok, cat(content_in_with(ok, e), p_etag()), t);
}

/// The part of `cat(a, b)` on `u[i..]` in `a` starts with `<` and a `NameStartChar` when every
/// string in `a` does.
proof fn lemma_starts_at(a: Lang, b: Lang, u: Seq<u32>, i: int)
    requires
        0 <= i <= u.len(),
        cat(a, b)(u.subrange(i, u.len() as int)),
        forall|t: Seq<u32>| #[trigger] a(t) ==> t.len() >= 2 && t[0] == 0x3C && p_name_start_char(t[1]),
    ensures
        i + 1 < u.len(),
        u[i] == 0x3C,
        p_name_start_char(u[i + 1]),
{
    let e = lemma_mid(a, b, u, i, u.len() as int);
    let t = u.subrange(i, e);
    assert(a(t));
    assert(t[0] == u[i] && t[1] == u[i + 1]);
}

/// Executable: an element can start at `k`: `<` then a `NameStartChar`.
fn elem_starts(s: &[u32], k: usize) -> (r: bool)
    ensures
        r == (k + 1 < s@.len() && s@[k as int] == 0x3C && p_name_start_char(s@[k + 1])),
{
    k < s.len() && s.len() - k > 1 && s[k] == 0x3C && is_name_start_char(s[k + 1])
}

/// No end of the prolog `pre` in `s` (its ends `e`) is where an element can start, so `s` is
/// not `pre el Misc*` when every `el` starts with `<` and a `NameStartChar`.
proof fn lemma_no_elem_start(s: Seq<u32>, pre: Lang, el: Lang, e: Seq<bool>)
    requires
        is_ends(s, 0, pre, e),
        forall|t: Seq<u32>| #[trigger] el(t) ==> t.len() >= 2 && t[0] == 0x3C && p_name_start_char(t[1]),
        !exists|j: int| 0 <= j <= s.len() && #[trigger] e[j] && j + 1 < s.len() && s[j] == 0x3C && p_name_start_char(s[j + 1]),
    ensures
        !cat(pre, cat(el, star(p_misc())))(s),
{
    if cat(pre, cat(el, star(p_misc())))(s) {
        let i = choose|i: int| 0 <= i <= s.len() && pre(s.subrange(0, i)) && cat(el, star(p_misc()))(s.subrange(i, s.len() as int));
        assert(e[i]);
        lemma_starts_at(el, star(p_misc()), s, i);
        assert(e[i] && i + 1 < s.len() && s[i] == 0x3C && p_name_start_char(s[i + 1]));
    }
}

/// Executable: an element can start at some end of `e`; only `e`'s window is read.
fn some_elem_start(s: &[u32], e: &Ends) -> (r: bool)
    requires
        e.wf(),
        e@.len() == s@.len() + 1,
    ensures
        r == exists|j: int| 0 <= j <= s@.len() && #[trigger] e@[j] && j + 1 < s@.len() && s@[j] == 0x3C && p_name_start_char(s@[j + 1]),
{
    let mut q: usize = 0;
    while q < e.bits.len()
        invariant
            e.wf(),
            e@.len() == s@.len() + 1,
            q <= e.bits@.len(),
            forall|j: int| 0 <= j < e.lo + q ==> !(#[trigger] e@[j] && j + 1 < s@.len() && s@[j] == 0x3C && p_name_start_char(s@[j + 1])),
        decreases e.bits@.len() - q,
    {
        let j = e.lo + q;
        proof {
            assert(e@[j as int] == e.bits@[q as int]);
        }
        if e.bits[q] && elem_starts(s, j) {
            return true;
        }
        proof {
            assert forall|j2: int| 0 <= j2 < e.lo + q + 1 implies !(#[trigger] e@[j2] && j2 + 1 < s@.len() && s@[j2] == 0x3C && p_name_start_char(s@[j2 + 1])) by {
                if j2 < e.lo {
                    assert(e@[j2] == win_at(e.lo, e.bits@, j2));
                }
            }
        }
        q += 1;
    }
    proof {
        assert forall|j: int| 0 <= j <= s@.len() implies !(#[trigger] e@[j] && j + 1 < s@.len() && s@[j] == 0x3C && p_name_start_char(s@[j + 1])) by {
            assert(e@[j] == win_at(e.lo, e.bits@, j));
        }
    }
    false
}

// --- Tables of an internal subset -----------------------------------------------------------
//
// The declared and bound names of an internal subset `x` are found from tables built once per
// subset: where `intSubset` reaches from the start (`tl`), the ends of each item there as a
// list (`b`), whether the rest from there is an `intSubset` (`suf`), the name each such
// position would declare (`nm`), and the item ends without a `GEDecl` of that name (`a`).
// Each check then costs one pass, not a parse of the rest of the subset.

/// [28a] `DeclSep` with its whitespace one character at a time: a star of items with it
/// matches the same strings as one with `DeclSep` (`lemma_star_sep1`), but a run of
/// whitespace has one end per position, not one per pair of positions.
pub open spec fn sep1() -> Lang {
    alt(p_pe_reference(), class(space()))
}

/// One item of [28b] `intSubset`, whitespace one character at a time.
pub open spec fn isub_item() -> Lang {
    alt(p_markupdecl(), sep1())
}

/// One item of `int_subset_without_ge(n)`, whitespace one character at a time.
pub open spec fn isub_item_without(n: Seq<u32>) -> Lang {
    alt(minus(p_markupdecl(), ge_decl_named(n)), sep1())
}

/// Whitespace `t` before a star of `b` items, where every single space is a `b` item, is a
/// star of `b` items.
proof fn lemma_spaces_star(b: Lang, t: Seq<u32>, u: Seq<u32>)
    requires
        forall|v: Seq<u32>| #[trigger] class(space())(v) ==> b(v),
        forall|i: int| 0 <= i < t.len() ==> space()(#[trigger] t[i]),
        in_star(b, u),
    ensures
        in_star(b, t + u),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(t + u =~= u);
    } else {
        let t2 = t.subrange(1, t.len() as int);
        lemma_spaces_star(b, t2, u);
        let w = t + u;
        assert(w.subrange(0, 1) =~= t.subrange(0, 1));
        assert(class(space())(w.subrange(0, 1)));
        assert(w.subrange(1, w.len() as int) =~= t2 + u);
        assert(b(w.subrange(0, 1)));
    }
}

/// A star of `m` or `DeclSep` items is a star of `m` or `sep1` items, and back.
proof fn lemma_star_sep1(m: Lang, t: Seq<u32>)
    ensures
        in_star(alt(m, p_decl_sep()), t) == in_star(alt(m, sep1()), t),
    decreases t.len(),
{
    let a = alt(m, p_decl_sep());
    let b = alt(m, sep1());
    if t.len() > 0 {
        if in_star(a, t) {
            let i = choose|i: int| 1 <= i <= t.len() && #[trigger] a(t.subrange(0, i)) && in_star(a, t.subrange(i, t.len() as int));
            let rest = t.subrange(i, t.len() as int);
            lemma_star_sep1(m, rest);
            let p = t.subrange(0, i);
            if b(p) {
                assert(in_star(b, t));
            } else {
                assert(p_s()(p));
                lemma_plus_class(space(), p);
                lemma_spaces_star(b, p, rest);
                assert(p + rest =~= t);
            }
        }
        if in_star(b, t) {
            let i = choose|i: int| 1 <= i <= t.len() && #[trigger] b(t.subrange(0, i)) && in_star(b, t.subrange(i, t.len() as int));
            let rest = t.subrange(i, t.len() as int);
            lemma_star_sep1(m, rest);
            let p = t.subrange(0, i);
            if class(space())(p) {
                lemma_plus_class(space(), p);
            }
            assert(a(p));
            assert(in_star(a, t));
        }
    }
}

/// `intSubset`, and `intSubset` without a `GEDecl` named `n`, as stars of the items above.
proof fn lemma_isub_star()
    ensures
        forall|u: Seq<u32>| #[trigger] p_int_subset()(u) == in_star(isub_item(), u),
        forall|n: Seq<u32>, u: Seq<u32>| #[trigger] int_subset_without_ge(n)(u) == in_star(isub_item_without(n), u),
{
    assert forall|u: Seq<u32>| #[trigger] p_int_subset()(u) == in_star(isub_item(), u) by {
        lemma_star_sep1(p_markupdecl(), u);
    }
    assert forall|n: Seq<u32>, u: Seq<u32>| #[trigger] int_subset_without_ge(n)(u) == in_star(isub_item_without(n), u) by {
        lemma_star_sep1(minus(p_markupdecl(), ge_decl_named(n)), u);
    }
}

/// Windowed: Ends of `sep1()`.
fn w_sep1(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, sep1(), r@),
{
    let sp = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, class(space()), r@),
        { w_class(s, k, &is_space, Ghost(space())) };
    w_alt(s, k, &w_pe_reference, &sp, Ghost(p_pe_reference()), Ghost(class(space())))
}

/// Any string.
pub open spec fn any_str() -> Lang {
    |t: Seq<u32>| true
}

/// `l` lists the ends of `a` from `j` in `s`, the empty match aside.
pub open spec fn lists_ends(s: Seq<u32>, j: int, a: Lang, l: Seq<usize>) -> bool {
    &&& forall|t: int| 0 <= t < l.len() ==> j < #[trigger] l[t] <= s.len() && a(s.subrange(j, l[t] as int))
    &&& forall|k: int| j < k <= s.len() && #[trigger] a(s.subrange(j, k)) ==> exists|t: int| 0 <= t < l.len() && l[t] == k
}

proof fn lemma_lists_ends_ext(s: Seq<u32>, j: int, a: Lang, b: Lang, l: Seq<usize>)
    requires
        lists_ends(s, j, a, l),
        forall|k: int| j < k <= s.len() ==> a(#[trigger] s.subrange(j, k)) == b(s.subrange(j, k)),
    ensures
        lists_ends(s, j, b, l),
{
    assert forall|t: int| 0 <= t < l.len() implies j < #[trigger] l[t] <= s.len() && b(s.subrange(j, l[t] as int)) by {
        assert(a(s.subrange(j, l[t] as int)));
    }
    assert forall|k: int| j < k <= s.len() && #[trigger] b(s.subrange(j, k)) implies exists|t: int| 0 <= t < l.len() && l[t] == k by {
        assert(a(s.subrange(j, k)));
    }
}

/// Executable: the ends `e` of `a` from `j`, as a list; only `e`'s window is read.
fn w_to_list(e: &Ends, j: usize, Ghost(s): Ghost<Seq<u32>>, Ghost(a): Ghost<Lang>) -> (l: Vec<usize>)
    requires
        j <= s.len(),
        e.wf(),
        is_ends(s, j as int, a, e@),
    ensures
        lists_ends(s, j as int, a, l@),
{
    let mut l: Vec<usize> = Vec::new();
    let mut q: usize = 0;
    while q < e.bits.len()
        invariant
            e.wf(),
            e@.len() == s.len() + 1,
            is_ends(s, j as int, a, e@),
            q <= e.bits@.len(),
            forall|t: int| 0 <= t < l@.len() ==> j < #[trigger] l@[t] < e.lo + q && l@[t] <= s.len() && a(s.subrange(j as int, l@[t] as int)),
            forall|p: int| e.lo <= p < e.lo + q && j < p <= s.len() && #[trigger] a(s.subrange(j as int, p)) ==> exists|t: int| 0 <= t < l@.len() && l@[t] == p,
        decreases e.bits@.len() - q,
    {
        let ghost l0 = l@;
        let k = e.lo + q;
        proof {
            assert(e@[k as int] == e.bits@[q as int]);
        }
        if e.bits[q] && k > j {
            l.push(k);
        }
        proof {
            assert forall|p: int| e.lo <= p < k + 1 && j < p <= s.len() && #[trigger] a(s.subrange(j as int, p)) implies exists|t: int| 0 <= t < l@.len() && l@[t] == p by {
                if p < k {
                    let t = choose|t: int| 0 <= t < l0.len() && l0[t] == p;
                    assert(l@[t] == l0[t]);
                } else {
                    assert(e@[p]);
                    assert(l@[l@.len() - 1] == p);
                }
            }
        }
        q += 1;
    }
    proof {
        assert forall|p: int| j < p <= s.len() && #[trigger] a(s.subrange(j as int, p)) implies exists|t: int| 0 <= t < l@.len() && l@[t] == p by {
            assert(e@[p]);
            assert(e@[p] == win_at(e.lo, e.bits@, p));
            assert(e.lo <= p < e.lo + e.bits@.len());
        }
    }
    l
}

/// Executable: `r` with every position in `l` set.
fn mark_all(r: &mut Vec<bool>, l: &[usize])
    requires
        forall|t: int| 0 <= t < l@.len() ==> #[trigger] l@[t] < old(r)@.len(),
    ensures
        final(r)@.len() == old(r)@.len(),
        forall|q: int| 0 <= q < old(r)@.len() ==> (#[trigger] final(r)@[q] <==> (old(r)@[q] || exists|t: int| 0 <= t < l@.len() && l@[t] == q)),
{
    let ghost r0 = r@;
    let mut t: usize = 0;
    while t < l.len()
        invariant
            t <= l@.len(),
            r@.len() == r0.len(),
            forall|t2: int| 0 <= t2 < l@.len() ==> #[trigger] l@[t2] < r0.len(),
            forall|q: int| 0 <= q < r0.len() ==> (#[trigger] r@[q] <==> (r0[q] || exists|t2: int| 0 <= t2 < t && l@[t2] == q)),
        decreases l@.len() - t,
    {
        let q = l[t];
        let ghost r1 = r@;
        r.set(q, true);
        proof {
            assert forall|q2: int| 0 <= q2 < r0.len() implies (#[trigger] r@[q2] <==> (r0[q2] || exists|t2: int| 0 <= t2 < t + 1 && l@[t2] == q2)) by {
                if q2 != q {
                    assert(r@[q2] == r1[q2]);
                    if exists|t2: int| 0 <= t2 < t + 1 && l@[t2] == q2 {
                        let t2 = choose|t2: int| 0 <= t2 < t + 1 && l@[t2] == q2;
                        assert(t2 < t);
                    }
                } else {
                    assert(l@[t as int] == q2);
                }
            }
        }
        t += 1;
    }
}

/// One step of a star: `in_star(a, s[0..j])` and `a(s[j..k])` give `in_star(a, s[0..k])`.
proof fn lemma_star_step(a: Lang, s: Seq<u32>, j: int, k: int)
    requires
        0 <= j < k <= s.len(),
        in_star(a, s.subrange(0, j)),
        a(s.subrange(j, k)),
    ensures
        in_star(a, s.subrange(0, k)),
{
    lemma_star_append(a, s.subrange(0, j), s.subrange(j, k));
    assert(s.subrange(0, j) + s.subrange(j, k) =~= s.subrange(0, k));
}

/// The ends of `star(a)` from 0, given the ends of `a` as lists at the positions the star
/// reaches: `la[j]` where `sel[j]`, else `lb[j]`.
spec fn pick(la: Seq<Vec<usize>>, lb: Seq<Vec<usize>>, sel: Seq<bool>, j: int) -> Seq<usize> {
    if sel[j] {
        la[j]@
    } else {
        lb[j]@
    }
}

fn star_lists(s: &[u32], la: &[Vec<usize>], lb: &[Vec<usize>], sel: &[bool], Ghost(a): Ghost<Lang>) -> (r: Vec<bool>)
    requires
        la@.len() == s@.len() + 1,
        lb@.len() == s@.len() + 1,
        sel@.len() == s@.len() + 1,
        forall|j: int| 0 <= j <= s@.len() && in_star(a, s@.subrange(0, j)) ==> lists_ends(s@, j, a, #[trigger] pick(la@, lb@, sel@, j)),
    ensures
        is_ends(s@, 0, star(a), r@),
{
    let mut r = no_ends(s);
    r.set(0, true);
    assert(in_star(a, s@.subrange(0, 0)));
    let mut k: usize = 0;
    while k < r.len()
        invariant
            la@.len() == s@.len() + 1,
            lb@.len() == s@.len() + 1,
            sel@.len() == s@.len() + 1,
            forall|j: int| 0 <= j <= s@.len() && in_star(a, s@.subrange(0, j)) ==> lists_ends(s@, j, a, #[trigger] pick(la@, lb@, sel@, j)),
            k <= r@.len(),
            r@.len() == s@.len() + 1,
            r@[0],
            forall|j: int| 0 <= j <= s@.len() && #[trigger] r@[j] ==> in_star(a, s@.subrange(0, j)),
            forall|j: int| 0 <= j < k && in_star(a, s@.subrange(0, j)) ==> #[trigger] r@[j],
            forall|m: int, j: int| 0 <= m < k && r@[m] && m < j <= s@.len() && #[trigger] a(s@.subrange(m, j)) ==> r@[j],
        decreases r@.len() - k,
    {
        proof {
            if k > 0 && in_star(a, s@.subrange(0, k as int)) {
                let x = s@.subrange(0, k as int);
                let m = lemma_star_last(a, x);
                assert(x.subrange(0, m) =~= s@.subrange(0, m));
                assert(x.subrange(m, x.len() as int) =~= s@.subrange(m, k as int));
                assert(r@[m]);
                assert(a(s@.subrange(m, k as int)));
            }
        }
        if r[k] {
            let l: &Vec<usize> = if sel[k] { &la[k] } else { &lb[k] };
            proof {
                assert(l@ == pick(la@, lb@, sel@, k as int));
                assert(lists_ends(s@, k as int, a, l@));
            }
            let ghost r0 = r@;
            mark_all(&mut r, l.as_slice());
            proof {
                assert forall|j: int| 0 <= j <= s@.len() && #[trigger] r@[j] implies in_star(a, s@.subrange(0, j)) by {
                    if !r0[j] {
                        let t = choose|t: int| 0 <= t < l@.len() && l@[t] == j;
                        assert(a(s@.subrange(k as int, l@[t] as int)));
                        lemma_star_step(a, s@, k as int, j);
                    }
                }
                assert forall|m: int, j: int| 0 <= m < k + 1 && r@[m] && m < j <= s@.len() && #[trigger] a(s@.subrange(m, j)) implies r@[j] by {
                    if m < k {
                        assert(!(exists|t: int| 0 <= t < l@.len() && l@[t] == m)) by {
                            if exists|t: int| 0 <= t < l@.len() && l@[t] == m {
                                let t = choose|t: int| 0 <= t < l@.len() && l@[t] == m;
                                assert(k < l@[t]);
                            }
                        }
                        assert(r0[m]);
                        assert(r0[j]);
                    } else {
                        assert(exists|t: int| 0 <= t < l@.len() && l@[t] == j);
                    }
                }
                assert forall|j: int| 0 <= j < k + 1 && in_star(a, s@.subrange(0, j)) implies #[trigger] r@[j] by {
                    assert(r0[j]);
                }
            }
        }
        k += 1;
    }
    r
}

/// Like `star_lists`, from a windowed ends function, also returning the lists at the positions the
/// star reaches.
fn w_star_lists<FA: Fn(&[u32], usize) -> Ends>(s: &[u32], fa: &FA, Ghost(a): Ghost<Lang>) -> (res: (Vec<bool>, Vec<Vec<usize>>))
    requires
        s@.len() < usize::MAX,
        wends_fn_at(fa, s, a),
    ensures
        is_ends(s@, 0, star(a), res.0@),
        res.1@.len() == s@.len() + 1,
        forall|j: int| 0 <= j <= s@.len() && res.0@[j] ==> lists_ends(s@, j, a, #[trigger] res.1@[j]@),
{
    let mut r = no_ends(s);
    let mut ls: Vec<Vec<usize>> = Vec::new();
    r.set(0, true);
    assert(in_star(a, s@.subrange(0, 0)));
    let mut k: usize = 0;
    while k < r.len()
        invariant
            s@.len() < usize::MAX,
            wends_fn_at(fa, s, a),
            k <= r@.len(),
            r@.len() == s@.len() + 1,
            ls@.len() == k,
            forall|j: int| 0 <= j < k && r@[j] ==> lists_ends(s@, j, a, #[trigger] ls@[j]@),
            r@[0],
            forall|j: int| 0 <= j <= s@.len() && #[trigger] r@[j] ==> in_star(a, s@.subrange(0, j)),
            forall|j: int| 0 <= j < k && in_star(a, s@.subrange(0, j)) ==> #[trigger] r@[j],
            forall|m: int, j: int| 0 <= m < k && r@[m] && m < j <= s@.len() && #[trigger] a(s@.subrange(m, j)) ==> r@[j],
        decreases r@.len() - k,
    {
        proof {
            if k > 0 && in_star(a, s@.subrange(0, k as int)) {
                let x = s@.subrange(0, k as int);
                let m = lemma_star_last(a, x);
                assert(x.subrange(0, m) =~= s@.subrange(0, m));
                assert(x.subrange(m, x.len() as int) =~= s@.subrange(m, k as int));
                assert(r@[m]);
                assert(a(s@.subrange(m, k as int)));
            }
        }
        let ghost r0 = r@;
        if r[k] {
            let e = fa(s, k);
            let l = w_to_list(&e, k, Ghost(s@), Ghost(a));
            mark_all(&mut r, l.as_slice());
            proof {
                assert forall|j: int| 0 <= j <= s@.len() && #[trigger] r@[j] implies in_star(a, s@.subrange(0, j)) by {
                    if !r0[j] {
                        let t = choose|t: int| 0 <= t < l@.len() && l@[t] == j;
                        assert(a(s@.subrange(k as int, l@[t] as int)));
                        lemma_star_step(a, s@, k as int, j);
                    }
                }
                assert forall|m: int, j: int| 0 <= m < k + 1 && r@[m] && m < j <= s@.len() && #[trigger] a(s@.subrange(m, j)) implies r@[j] by {
                    if m < k {
                        assert(!(exists|t: int| 0 <= t < l@.len() && l@[t] == m)) by {
                            if exists|t: int| 0 <= t < l@.len() && l@[t] == m {
                                let t = choose|t: int| 0 <= t < l@.len() && l@[t] == m;
                                assert(k < l@[t]);
                            }
                        }
                        assert(r0[m]);
                        assert(r0[j]);
                    } else {
                        assert(exists|t: int| 0 <= t < l@.len() && l@[t] == j);
                    }
                }
                assert forall|j: int| 0 <= j < k + 1 && in_star(a, s@.subrange(0, j)) implies #[trigger] r@[j] by {
                    assert(r0[j]);
                }
                assert forall|j: int| 0 <= j < k && r@[j] implies r0[j] by {
                    if !r0[j] {
                        let t = choose|t: int| 0 <= t < l@.len() && l@[t] == j;
                        assert(k < l@[t]);
                    }
                }
            }
            ls.push(l);
        } else {
            ls.push(Vec::new());
        }
        proof {
            assert forall|j: int| 0 <= j < k + 1 && r@[j] implies lists_ends(s@, j, a, #[trigger] ls@[j]@) by {
                if j < k {
                    assert(r0[j]);
                }
            }
        }
        k += 1;
    }
    (r, ls)
}

/// Windowed: Ends of an item of [28b] `intSubset`, with the content particles decided by `fcp`.
fn w_isub_item_c<FC: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, fcp: &FC) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(fcp, s, p_cp()),
    ensures
        r.wf(),
        is_ends(s@, k as int, isub_item(), r@),
{
    let md = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fcp, s, p_cp()),
        ensures
            r.wf(),
            is_ends(s@, k as int, p_markupdecl(), r@),
        { w_markupdecl_c(s, k, fcp) };
    w_alt(s, k, &md, &w_sep1, Ghost(p_markupdecl()), Ghost(sep1()))
}

/// Windowed: Ends of an item of `int_subset_without_ge(n)`, with the content particles decided by
/// `fcp`.
fn w_isub_item_without_c<FC: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, fcp: &FC, n: &[u32]) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(fcp, s, p_cp()),
    ensures
        r.wf(),
        is_ends(s@, k as int, isub_item_without(n@), r@),
{
    let md = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fcp, s, p_cp()),
        ensures
            r.wf(),
            is_ends(s@, k as int, p_markupdecl(), r@),
        { w_markupdecl_c(s, k, fcp) };
    let g = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, ge_decl_named(n@), r@),
        { w_ge_decl_named(s, k, n) };
    let mg = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fcp, s, p_cp()),
        ensures
            r.wf(),
            is_ends(s@, k as int, minus(p_markupdecl(), ge_decl_named(n@)), r@),
        { w_minus(s, k, &md, &g, Ghost(p_markupdecl()), Ghost(ge_decl_named(n@))) };
    w_alt(s, k, &mg, &w_sep1, Ghost(minus(p_markupdecl(), ge_decl_named(n@))), Ghost(sep1()))
}

/// The name a `GEDecl` at `j` in `x` would declare: `m`, or none if `m` is empty.
pub open spec fn nm_ok(x: Seq<u32>, j: int, m: Seq<u32>) -> bool {
    &&& m.len() > 0 ==> p_name_grammar()(m)
    &&& forall|k: int, n: Seq<u32>| j <= k <= x.len() && p_name_grammar()(n) && #[trigger] ge_decl_named(n)(x.subrange(j, k)) ==> m == n
}

/// The tables of an internal subset (see the top of this section).
struct SubsetTab {
    tl: Vec<bool>,
    b: Vec<Vec<usize>>,
    suf: Vec<bool>,
    nm: Vec<Vec<u32>>,
    a: Vec<Vec<usize>>,
}

spec fn tab_ok(x: Seq<u32>, t: SubsetTab) -> bool {
    &&& is_ends(x, 0, p_int_subset(), t.tl@)
    &&& t.b@.len() == x.len() + 1
    &&& forall|j: int| 0 <= j <= x.len() && t.tl@[j] ==> lists_ends(x, j, isub_item(), #[trigger] t.b@[j]@)
    &&& t.suf@.len() == x.len() + 1
    &&& forall|j: int| 0 <= j <= x.len() && t.tl@[j] ==> (#[trigger] t.suf@[j] == p_int_subset()(x.subrange(j, x.len() as int)))
    &&& t.nm@.len() == x.len() + 1
    &&& forall|j: int| 0 <= j <= x.len() && t.tl@[j] ==> nm_ok(x, j, #[trigger] t.nm@[j]@)
    &&& t.a@.len() == x.len() + 1
    &&& forall|j: int| 0 <= j <= x.len() && t.tl@[j] && t.nm@[j]@.len() > 0 ==> lists_ends(x, j, isub_item_without(t.nm@[j]@), #[trigger] t.a@[j]@)
}

/// A `GEDecl` named `n` is an item of `intSubset`, at least 8 characters long.
proof fn lemma_ge_named_item(t: Seq<u32>, n: Seq<u32>)
    requires
        p_name_grammar()(n),
        ge_decl_named(n)(t),
    ensures
        isub_item()(t),
        t.len() >= 8,
{
    reveal_strlit("<!ENTITY");
    let r4 = cat(p_s(), cat(p_entity_def(), cat(opt(p_s()), lit(str(">")))));
    lemma_cat_lit_left(str("<!ENTITY"), cat(p_s(), cat(lit(n), r4)), t);
    assert forall|i: int, j: int| 0 <= i <= j <= t.len() && #[trigger] lit(n)(t.subrange(i, j)) implies p_name_grammar()(t.subrange(i, j)) by {}
    lemma_inside_refl(t, r4);
    lemma_inside_refl(t, p_s());
    lemma_inside_refl(t, lit(str("<!ENTITY")));
    lemma_inside_cat(t, lit(n), r4, p_name_grammar(), r4);
    lemma_inside_cat(t, p_s(), cat(lit(n), r4), p_s(), cat(p_name_grammar(), r4));
    lemma_inside_cat(t, lit(str("<!ENTITY")), cat(p_s(), cat(lit(n), r4)), lit(str("<!ENTITY")), cat(p_s(), cat(p_name_grammar(), r4)));
    assert(t.subrange(0, t.len() as int) =~= t);
    assert(p_ge_decl()(t));
}

/// A `GEDecl` named `n` with its `EntityDef` in `def` is a `GEDecl` named `n`.
proof fn lemma_ge_def_named(t: Seq<u32>, n: Seq<u32>, def: Lang)
    requires
        ge_decl_def(n, def)(t),
    ensures
        ge_decl_named(n)(t),
{
    let r4 = cat(opt(p_s()), lit(str(">")));
    let ed = entity_def_and(def);
    lemma_inside_refl(t, r4);
    lemma_inside_refl(t, p_s());
    lemma_inside_refl(t, lit(n));
    lemma_inside_refl(t, lit(str("<!ENTITY")));
    assert(inside(t, ed, p_entity_def()));
    lemma_inside_cat(t, ed, r4, p_entity_def(), r4);
    lemma_inside_cat(t, p_s(), cat(ed, r4), p_s(), cat(p_entity_def(), r4));
    lemma_inside_cat(t, lit(n), cat(p_s(), cat(ed, r4)), lit(n), cat(p_s(), cat(p_entity_def(), r4)));
    lemma_inside_cat(t, p_s(), cat(lit(n), cat(p_s(), cat(ed, r4))), p_s(), cat(lit(n), cat(p_s(), cat(p_entity_def(), r4))));
    lemma_inside_cat(
        t,
        lit(str("<!ENTITY")),
        cat(p_s(), cat(lit(n), cat(p_s(), cat(ed, r4)))),
        lit(str("<!ENTITY")),
        cat(p_s(), cat(lit(n), cat(p_s(), cat(p_entity_def(), r4)))),
    );
    assert(t.subrange(0, t.len() as int) =~= t);
}

/// `a(x[i..k])` and `b(x[k..])` give `cat(a, b)(x[i..])`.
proof fn lemma_cat_from(a: Lang, b: Lang, x: Seq<u32>, i: int, k: int)
    requires
        0 <= i <= k <= x.len(),
        a(x.subrange(i, k)),
        b(x.subrange(k, x.len() as int)),
    ensures
        cat(a, b)(x.subrange(i, x.len() as int)),
{
    let y = x.subrange(i, x.len() as int);
    assert(y.subrange(0, k - i) =~= x.subrange(i, k));
    assert(y.subrange(k - i, y.len() as int) =~= x.subrange(k, x.len() as int));
}

/// A `GEDecl` named `n` at `j` up to `k`, followed by anything.
proof fn lemma_ge_any(x: Seq<u32>, j: int, k: int, n: Seq<u32>)
    requires
        0 <= j <= k <= x.len(),
        ge_decl_named(n)(x.subrange(j, k)),
    ensures
        cat(ge_decl_named(n), any_str())(x.subrange(j, x.len() as int)),
{
    lemma_cat_from(ge_decl_named(n), any_str(), x, j, k);
}

/// An item from a position `intSubset` reaches ends at a position it reaches.
proof fn lemma_tl_step(x: Seq<u32>, tl: Seq<bool>, j: int, k: int)
    requires
        is_ends(x, 0, p_int_subset(), tl),
        0 <= j < k <= x.len(),
        tl[j],
        isub_item()(x.subrange(j, k)),
    ensures
        tl[k],
{
    lemma_isub_star();
    lemma_star_step(isub_item(), x, j, k);
}

/// One backward step of the suffix table: `found` (some listed end has its rest in the
/// table) says whether the rest from `j` is a star of items.
proof fn lemma_suf_step(x: Seq<u32>, tl: Seq<bool>, l: Seq<usize>, suf: Seq<bool>, j: int, found: bool)
    requires
        is_ends(x, 0, p_int_subset(), tl),
        0 <= j < x.len(),
        tl[j],
        lists_ends(x, j, isub_item(), l),
        suf.len() == x.len() + 1,
        forall|q: int| j < q <= x.len() && tl[q] ==> (#[trigger] suf[q] == in_star(isub_item(), x.subrange(q, x.len() as int))),
        found == exists|t2: int| 0 <= t2 < l.len() && suf[#[trigger] l[t2] as int],
    ensures
        found == in_star(isub_item(), x.subrange(j, x.len() as int)),
{
    let y = x.subrange(j, x.len() as int);
    if found {
        let t2 = choose|t2: int| 0 <= t2 < l.len() && suf[#[trigger] l[t2] as int];
        let q = l[t2] as int;
        lemma_tl_step(x, tl, j, q);
        assert(y.subrange(0, q - j) =~= x.subrange(j, q));
        assert(y.subrange(q - j, y.len() as int) =~= x.subrange(q, x.len() as int));
        assert(in_star(isub_item(), y));
    }
    if in_star(isub_item(), y) {
        let i = choose|i: int| 1 <= i <= y.len() && #[trigger] isub_item()(y.subrange(0, i)) && in_star(isub_item(), y.subrange(i, y.len() as int));
        let q = j + i;
        assert(y.subrange(0, i) =~= x.subrange(j, q));
        assert(y.subrange(i, y.len() as int) =~= x.subrange(q, x.len() as int));
        lemma_tl_step(x, tl, j, q);
        let t2 = choose|t2: int| 0 <= t2 < l.len() && l[t2] == q;
        assert(suf[l[t2] as int]);
    }
}

/// Executable: the tables of the internal subset `x`.
fn subset_tab<FC: Fn(&[u32], usize) -> Ends>(x: &[u32], fcp: &FC) -> (t: SubsetTab)
    requires
        x@.len() < usize::MAX,
        wends_fn_at(fcp, x, p_cp()),
    ensures
        tab_ok(x@, t),
{
    let item = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fcp, s, p_cp()),
        ensures
            r.wf(),
            is_ends(s@, k as int, isub_item(), r@),
        { w_isub_item_c(s, k, fcp) };
    assert forall|k2: usize| k2 <= x@.len() implies #[trigger] item.requires((x, k2)) by {}
    assert(wends_fn_at(&item, x, isub_item()));
    let (tl, b) = w_star_lists(x, &item, Ghost(isub_item()));
    proof {
        lemma_isub_star();
        assert forall|q: int| 0 <= q <= x@.len() implies #[trigger] tl@[q] == (0 <= q && p_int_subset()(x@.subrange(0, q))) by {}
    }
    let len = x.len();
    // Backward: whether the rest from each position `tl` reaches is an `intSubset`.
    let mut suf = no_ends(x);
    suf.set(len, true);
    proof {
        assert(x@.subrange(len as int, len as int) =~= Seq::<u32>::empty());
        assert(in_star(isub_item(), Seq::<u32>::empty()));
    }
    let mut j: usize = len;
    while j > 0
        invariant
            len == x@.len(),
            j <= len,
            is_ends(x@, 0, p_int_subset(), tl@),
            b@.len() == len + 1,
            forall|q: int| 0 <= q <= len && tl@[q] ==> lists_ends(x@, q, isub_item(), #[trigger] b@[q]@),
            suf@.len() == len + 1,
            forall|q: int| j <= q <= len && tl@[q] ==> (#[trigger] suf@[q] == in_star(isub_item(), x@.subrange(q, len as int))),
        decreases j,
    {
        j -= 1;
        if tl[j] {
            let l: &Vec<usize> = &b[j];
            proof {
                assert(lists_ends(x@, j as int, isub_item(), l@));
            }
            let mut found = false;
            let mut t: usize = 0;
            while t < l.len()
                invariant
                    t <= l@.len(),
                    suf@.len() == len + 1,
                    lists_ends(x@, j as int, isub_item(), l@),
                    len == x@.len(),
                    found == exists|t2: int| 0 <= t2 < t && suf@[#[trigger] l@[t2] as int],
                decreases l@.len() - t,
            {
                if suf[l[t]] {
                    found = true;
                }
                t += 1;
            }
            proof {
                lemma_suf_step(x@, tl@, l@, suf@, j as int, found);
            }
            suf.set(j, found);
        }
    }
    proof {
        lemma_isub_star();
        assert forall|q: int| 0 <= q <= len && tl@[q] implies (#[trigger] suf@[q] == p_int_subset()(x@.subrange(q, len as int))) by {
            assert(suf@[q] == in_star(isub_item(), x@.subrange(q, len as int)));
        }
    }
    // Forward: the name each reached position would declare, and its item ends without it.
    let mut nm: Vec<Vec<u32>> = Vec::new();
    let mut a: Vec<Vec<usize>> = Vec::new();
    let mut j: usize = 0;
    while j < tl.len()
        invariant
            len == x@.len(),
            tl@.len() == len + 1,
            x@.len() < usize::MAX,
            wends_fn_at(fcp, x, p_cp()),
            j <= tl@.len(),
            nm@.len() == j,
            a@.len() == j,
            forall|q: int| 0 <= q < j && tl@[q] ==> nm_ok(x@, q, #[trigger] nm@[q]@),
            forall|q: int| 0 <= q < j && tl@[q] && nm@[q]@.len() > 0 ==> lists_ends(x@, q, isub_item_without(nm@[q]@), #[trigger] a@[q]@),
        decreases tl@.len() - j,
    {
        let mut pushed = false;
        // Only where `<!ENTITY` starts is a name read, so a long run of whitespace does not
        // copy the same name once per position.
        let kw = tl[j] && len - j > 8 && {
            let e = w_kw_entity_decl(x, j);
            e.get(j + 8)
        };
        if kw {
            let p = space_run(x, j + 8);
            let q = name_run(x, p);
            let n = slice_subrange(x, p, q);
            proof {
                assert forall|k: int, n2: Seq<u32>| j <= k <= len && p_name_grammar()(n2) && #[trigger] ge_decl_named(n2)(x@.subrange(j as int, k)) implies n@ == n2 by {
                    lemma_ge_any(x@, j as int, k, n2);
                    lemma_ge_run_tl(x@, j as int, n2, p as int, q as int, any_str());
                }
            }
            if is_name(n) {
                let e = w_isub_item_without_c(x, j, fcp, n);
                let l = w_to_list(&e, j, Ghost(x@), Ghost(isub_item_without(n@)));
                proof {
                    lemma_name_grammar(n@);
                }
                nm.push(copy_slice(n));
                a.push(l);
                pushed = true;
            } else {
                proof {
                    lemma_name_grammar(n@);
                }
            }
        } else {
            proof {
                if tl@[j as int] {
                    assert forall|k: int, n2: Seq<u32>| j <= k <= len && p_name_grammar()(n2) && #[trigger] ge_decl_named(n2)(x@.subrange(j as int, k)) implies false by {
                        lemma_ge_any(x@, j as int, k, n2);
                        let _q = lemma_ge_shape_tl(x@, j as int, n2, any_str());
                        assert(lit(str("<!ENTITY"))(x@.subrange(j as int, j + 8)));
                    }
                }
            }
        }
        if !pushed {
            nm.push(Vec::new());
            a.push(Vec::new());
            proof {
                assert(nm@[j as int]@ =~= Seq::<u32>::empty());
            }
        }
        j += 1;
    }
    SubsetTab { tl, b, suf, nm, a }
}

/// Executable: some position is set in both `p` and `q`; only `p`'s window is read.
fn some_both(p: &Ends, q: &[bool]) -> (r: bool)
    requires
        p.wf(),
        p@.len() == q@.len(),
    ensures
        r == exists|k: int| 0 <= k < p@.len() && #[trigger] p@[k] && q@[k],
{
    let mut i: usize = 0;
    while i < p.bits.len()
        invariant
            p.wf(),
            p@.len() == q@.len(),
            i <= p.bits@.len(),
            forall|k2: int| 0 <= k2 < p.lo + i ==> !(#[trigger] p@[k2] && q@[k2]),
        decreases p.bits@.len() - i,
    {
        let k = p.lo + i;
        proof {
            assert(p@[k as int] == p.bits@[i as int]);
        }
        if p.bits[i] && q[k] {
            return true;
        }
        proof {
            assert forall|k2: int| 0 <= k2 < p.lo + i + 1 implies !(#[trigger] p@[k2] && q@[k2]) by {
                if k2 < p.lo {
                    assert(p@[k2] == win_at(p.lo, p.bits@, k2));
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|k2: int| 0 <= k2 < p@.len() implies !(#[trigger] p@[k2] && q@[k2]) by {
            assert(p@[k2] == win_at(p.lo, p.bits@, k2));
        }
    }
    false
}

/// A `GEDecl` at `i` is at a position `intSubset` reaches, and names `nm[i]`.
proof fn lemma_ge_at_tab(x: Seq<u32>, t: SubsetTab, i: int, m: Seq<u32>) -> (k: int)
    requires
        tab_ok(x, t),
        ge_at(x, i, m),
    ensures
        0 <= i < k <= x.len(),
        t.tl@[i],
        t.nm@[i]@ == m,
        m.len() > 0,
        ge_decl_named(m)(x.subrange(i, k)),
        t.tl@[k],
        t.suf@[k],
{
    lemma_ge_at_tl(x, i, m);
    lemma_name_grammar(m);
    let k = lemma_mid(ge_decl_named(m), p_int_subset(), x, i, x.len() as int);
    lemma_ge_named_item(x.subrange(i, k), m);
    lemma_tl_step(x, t.tl@, i, k);
    k
}

/// Executable: whether a `GEDecl` of `x` starts at `i`, given the tables.
fn declares_at(x: &[u32], t: &SubsetTab, i: usize) -> (r: bool)
    requires
        tab_ok(x@, *t),
        i <= x@.len(),
    ensures
        r ==> ge_at(x@, i as int, t.nm@[i as int]@),
        forall|m: Seq<u32>| #[trigger] ge_at(x@, i as int, m) ==> r,
{
    if !t.tl[i] || t.nm[i].is_empty() {
        proof {
            assert forall|m: Seq<u32>| #[trigger] ge_at(x@, i as int, m) implies false by {
                let _k = lemma_ge_at_tab(x@, *t, i as int, m);
            }
        }
        return false;
    }
    let n = t.nm[i].as_slice();
    let _tl = t.tl.len();
    let ge = w_ge_decl_named(x, i, n);
    let r = some_both(&ge, t.suf.as_slice());
    proof {
        if r {
            let k = choose|k: int| 0 <= k < ge@.len() && #[trigger] ge@[k] && t.suf@[k];
            lemma_ge_named_item(x@.subrange(i as int, k), n@);
            lemma_tl_step(x@, t.tl@, i as int, k);
            lemma_cat_from(ge_decl_named(n@), p_int_subset(), x@, i as int, k);
            lemma_ge_at_intro(x@, i as int, n@);
        }
        assert forall|m: Seq<u32>| #[trigger] ge_at(x@, i as int, m) implies r by {
            let k = lemma_ge_at_tab(x@, *t, i as int, m);
            assert(ge@[k] && t.suf@[k]);
        }
    }
    r
}

/// Executable: the names `x` declares (`ge_declared_in`), one per declaration.
pub fn declared_names_of(x: &[u32]) -> (names: Vec<Vec<u32>>)
    ensures
        forall|n: Seq<u32>| ge_declared_in(x@, n) <==> exists|j: int| 0 <= j < names@.len() && #[trigger] names@[j]@ == n,
{
    let tcp = cp_wtable(x);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == x@,
            k2 <= _s2@.len(),
            tcp@.len() == x@.len() + 1,
            forall|k: int| 0 <= k <= x@.len() ==> (#[trigger] tcp@[k]).wf() && is_ends(x@, k, p_cp(), tcp@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { tcp[k2].copy() };
    assert forall|k2: usize| k2 <= x@.len() implies #[trigger] cp.requires((x, k2)) by {}
    let t = subset_tab(x, &cp);
    let mut names: Vec<Vec<u32>> = Vec::new();
    let mut i: usize = 0;
    while i < t.tl.len()
        invariant
            tab_ok(x@, t),
            i <= x@.len() + 1,
            forall|j: int| 0 <= j < names@.len() ==> ge_declared_in(x@, #[trigger] names@[j]@),
            forall|i2: int, n: Seq<u32>| 0 <= i2 < i && #[trigger] ge_at(x@, i2, n) ==> exists|j: int| 0 <= j < names@.len() && names@[j]@ == n,
        decreases t.tl@.len() - i,
    {
        let ghost names0 = names@;
        if declares_at(x, &t, i) {
            names.push(copy_slice(t.nm[i].as_slice()));
            proof {
                lemma_ge_declared_at(x@, t.nm@[i as int]@);
                assert(names@[names@.len() - 1]@ == t.nm@[i as int]@);
            }
        }
        proof {
            assert forall|i2: int, m: Seq<u32>| 0 <= i2 < i + 1 && #[trigger] ge_at(x@, i2, m) implies exists|j: int| 0 <= j < names@.len() && names@[j]@ == m by {
                if i2 < i {
                    let j = choose|j: int| 0 <= j < names0.len() && names0[j]@ == m;
                    assert(names@[j] == names0[j]);
                } else {
                    let _k = lemma_ge_at_tab(x@, t, i2, m);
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
                lemma_ge_at_tl(x@, i2, n);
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

pub(crate) fn ends_kw_doctype(s: &[u32], k: usize) -> (r: Vec<bool>)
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

pub(crate) fn w_kw_doctype(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("<!DOCTYPE")), r@),
{
    let t: &[u32] = &[0x3C, 0x21, 0x44, 0x4F, 0x43, 0x54, 0x59, 0x50, 0x45];
    proof {
        reveal_strlit("<!DOCTYPE");
        assert(t@ =~= str("<!DOCTYPE"));
    }
    w_lit(s, k, t)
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

fn w_lsq(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("[")), r@),
{
    let t: &[u32] = &[0x5B];
    proof {
        reveal_strlit("[");
        assert(t@ =~= str("["));
    }
    w_lit(s, k, t)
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

fn w_rsq(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("]")), r@),
{
    let t: &[u32] = &[0x5D];
    proof {
        reveal_strlit("]");
        assert(t@ =~= str("]"));
    }
    w_lit(s, k, t)
}

fn w_kw_xml(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("<?xml")), r@),
{
    let t: &[u32] = &[0x3C, 0x3F, 0x78, 0x6D, 0x6C];
    proof {
        reveal_strlit("<?xml");
        assert(t@ =~= str("<?xml"));
    }
    w_lit(s, k, t)
}

fn w_q_gt(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("?>")), r@),
{
    let t: &[u32] = &[0x3F, 0x3E];
    proof {
        reveal_strlit("?>");
        assert(t@ =~= str("?>"));
    }
    w_lit(s, k, t)
}

fn w_kw_standalone(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("standalone")), r@),
{
    let t: &[u32] = &[0x73, 0x74, 0x61, 0x6E, 0x64, 0x61, 0x6C, 0x6F, 0x6E, 0x65];
    proof {
        reveal_strlit("standalone");
        assert(t@ =~= str("standalone"));
    }
    w_lit(s, k, t)
}

fn w_kw_yes(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("yes")), r@),
{
    let t: &[u32] = &[0x79, 0x65, 0x73];
    proof {
        reveal_strlit("yes");
        assert(t@ =~= str("yes"));
    }
    w_lit(s, k, t)
}

fn w_version_info(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_version_info(), r@),
{
    w_whole(s, k, &is_version_info, Ghost(p_version_info()))
}

fn w_opt_encoding_decl(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, opt(p_encoding_decl()), r@),
{
    let e = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, p_encoding_decl(), r@),
        { w_whole(s, k, &is_encoding_decl, Ghost(p_encoding_decl())) };
    w_opt(s, k, &e, Ghost(p_encoding_decl()))
}

fn w_quoted_yes(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(
            s@,
            k as int,
            alt(cat(lit(str("'")), cat(lit(str("yes")), lit(str("'")))), cat(lit(str("\"")), cat(lit(str("yes")), lit(str("\""))))),
            r@,
        ),
{
    let a = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(lit(str("'")), cat(lit(str("yes")), lit(str("'")))), r@),
        { w_cat3(s, k, &w_sq, &w_kw_yes, &w_sq, Ghost(lit(str("'"))), Ghost(lit(str("yes"))), Ghost(lit(str("'")))) };
    let b = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(lit(str("\"")), cat(lit(str("yes")), lit(str("\"")))), r@),
        { w_cat3(s, k, &w_dq, &w_kw_yes, &w_dq, Ghost(lit(str("\""))), Ghost(lit(str("yes"))), Ghost(lit(str("\"")))) };
    w_alt(
        s,
        k,
        &a,
        &b,
        Ghost(cat(lit(str("'")), cat(lit(str("yes")), lit(str("'"))))),
        Ghost(cat(lit(str("\"")), cat(lit(str("yes")), lit(str("\""))))),
    )
}

fn w_sd_decl_yes(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, sd_decl_yes(), r@),
{
    w_cat4(
        s,
        k,
        &w_s,
        &w_kw_standalone,
        &w_eq,
        &w_quoted_yes,
        Ghost(p_s()),
        Ghost(lit(str("standalone"))),
        Ghost(p_eq()),
        Ghost(alt(cat(lit(str("'")), cat(lit(str("yes")), lit(str("'")))), cat(lit(str("\"")), cat(lit(str("yes")), lit(str("\"")))))),
    )
}

fn w_xml_decl_standalone(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, xml_decl_standalone(), r@),
{
    w_cat6(
        s,
        k,
        &w_kw_xml,
        &w_version_info,
        &w_opt_encoding_decl,
        &w_sd_decl_yes,
        &w_opt_s,
        &w_q_gt,
        Ghost(lit(str("<?xml"))),
        Ghost(p_version_info()),
        Ghost(opt(p_encoding_decl())),
        Ghost(sd_decl_yes()),
        Ghost(opt(p_s())),
        Ghost(lit(str("?>"))),
    )
}

pub(crate) fn ends_opt_xml_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, opt(p_xml_decl()), r@),
{
    ends_opt(s, k, &ends_xml_decl, Ghost(p_xml_decl()))
}

pub(crate) fn w_opt_xml_decl(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, opt(p_xml_decl()), r@),
{
    w_opt(s, k, &w_xml_decl, Ghost(p_xml_decl()))
}

fn w_opt_xml_decl_not_standalone(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, opt(minus(p_xml_decl(), xml_decl_standalone())), r@),
{
    let m = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, minus(p_xml_decl(), xml_decl_standalone()), r@),
        { w_minus(s, k, &w_xml_decl, &w_xml_decl_standalone, Ghost(p_xml_decl()), Ghost(xml_decl_standalone())) };
    w_opt(s, k, &m, Ghost(minus(p_xml_decl(), xml_decl_standalone())))
}

pub(crate) fn ends_star_misc(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, star(p_misc()), r@),
{
    ends_star(s, k, &ends_misc, Ghost(p_misc()))
}

pub(crate) fn w_star_misc(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, star(p_misc()), r@),
{
    w_star(s, k, &w_misc, Ghost(p_misc()))
}

pub(crate) fn ends_s_external_id(s: &[u32], k: usize) -> (r: Vec<bool>)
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

pub(crate) fn w_s_external_id(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, opt(cat(p_s(), p_external_id())), r@),
{
    let c = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_s(), p_external_id()), r@),
        { w_cat(s, k, &w_s, &w_external_id, Ghost(p_s()), Ghost(p_external_id())) };
    w_opt(s, k, &c, Ghost(cat(p_s(), p_external_id())))
}

/// Windowed: Ends of [29] `markupdecl`, with the content particles decided by `fcp`.
pub fn w_markupdecl_c<FC: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, fcp: &FC) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(fcp, s, p_cp()),
    ensures
        r.wf(),
        is_ends(s@, k as int, p_markupdecl(), r@),
{
    proof {
        lemma_dtd_gen();
    }
    w_markupdecl_gen(s, k, fcp, Ghost(p_cp()), &w_entity_value, Ghost(p_entity_value()))
}

/// Windowed: Ends of [28b] `intSubset`, with the content particles decided by `fcp`.
pub fn w_int_subset_c<FC: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, fcp: &FC) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(fcp, s, p_cp()),
    ensures
        r.wf(),
        is_ends(s@, k as int, p_int_subset(), r@),
{
    proof {
        lemma_dtd_gen();
    }
    w_int_subset_gen(s, k, fcp, Ghost(p_cp()), &w_entity_value, Ghost(p_entity_value()))
}

/// Windowed: Ends of `(markupdecl | S)*`, with the content particles decided by `fcp`.
fn w_int_subset_without_pe_c<FC: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, fcp: &FC) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(fcp, s, p_cp()),
    ensures
        r.wf(),
        is_ends(s@, k as int, int_subset_without_pe(), r@),
{
    let md = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fcp, s, p_cp()),
        ensures
            r.wf(),
            is_ends(s@, k as int, p_markupdecl(), r@),
        { w_markupdecl_c(s, k, fcp) };
    let it = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fcp, s, p_cp()),
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(p_markupdecl(), p_s()), r@),
        { w_alt(s, k, &md, &w_s, Ghost(p_markupdecl()), Ghost(p_s())) };
    w_star(s, k, &it, Ghost(alt(p_markupdecl(), p_s())))
}

/// Windowed: Ends of [28] `doctypedecl`, with the content particles decided by `fcp`.
fn w_doctypedecl_c<FC: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, fcp: &FC) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(fcp, s, p_cp()),
    ensures
        r.wf(),
        is_ends(s@, k as int, p_doctypedecl(), r@),
{
    proof {
        lemma_dtd_gen();
    }
    w_doctypedecl_gen(s, k, fcp, Ghost(p_cp()))
}

/// Windowed: Ends of `doctypedecl_external()`.
fn w_doctypedecl_external_c<FC: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, fcp: &FC) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(fcp, s, p_cp()),
    ensures
        r.wf(),
        is_ends(s@, k as int, doctypedecl_external(), r@),
{
    let nope = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fcp, s, p_cp()),
        ensures
            r.wf(),
            is_ends(s@, k as int, int_subset_without_pe(), r@),
        { w_int_subset_without_pe_c(s, k, fcp) };
    let br = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fcp, s, p_cp()),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(lit(str("[")), cat(int_subset_without_pe(), cat(lit(str("]")), opt(p_s())))), r@),
        { w_cat4(s, k, &w_lsq, &nope, &w_rsq, &w_opt_s, Ghost(lit(str("["))), Ghost(int_subset_without_pe()), Ghost(lit(str("]"))), Ghost(opt(p_s()))) };
    let obr = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fcp, s, p_cp()),
        ensures
            r.wf(),
            is_ends(s@, k as int, opt(cat(lit(str("[")), cat(int_subset_without_pe(), cat(lit(str("]")), opt(p_s()))))), r@),
        { w_opt(s, k, &br, Ghost(cat(lit(str("[")), cat(int_subset_without_pe(), cat(lit(str("]")), opt(p_s())))))) };
    let internal = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fcp, s, p_cp()),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(lit(str("<!DOCTYPE")), cat(p_s(), cat(p_name_grammar(), cat(opt(p_s()), cat(opt(cat(lit(str("[")), cat(int_subset_without_pe(), cat(lit(str("]")), opt(p_s()))))), lit(str(">"))))))), r@),
        { w_cat6(s, k, &w_kw_doctype, &w_s, &w_name, &w_opt_s, &obr, &w_gt, Ghost(lit(str("<!DOCTYPE"))), Ghost(p_s()), Ghost(p_name_grammar()), Ghost(opt(p_s())), Ghost(opt(cat(lit(str("[")), cat(int_subset_without_pe(), cat(lit(str("]")), opt(p_s())))))), Ghost(lit(str(">")))) };
    let dt = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fcp, s, p_cp()),
        ensures
            r.wf(),
            is_ends(s@, k as int, p_doctypedecl(), r@),
        { w_doctypedecl_c(s, k, fcp) };
    w_minus(
        s,
        k,
        &dt,
        &internal,
        Ghost(p_doctypedecl()),
        Ghost(cat(lit(str("<!DOCTYPE")), cat(p_s(), cat(p_name_grammar(), cat(opt(p_s()), cat(opt(cat(lit(str("[")), cat(int_subset_without_pe(), cat(lit(str("]")), opt(p_s()))))), lit(str(">")))))))),
    )
}

/// Windowed: Ends of `prolog_exempt()`.
fn w_prolog_exempt_c<FC: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, fcp: &FC) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(fcp, s, p_cp()),
    ensures
        r.wf(),
        is_ends(s@, k as int, prolog_exempt(), r@),
{
    let de = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fcp, s, p_cp()),
        ensures
            r.wf(),
            is_ends(s@, k as int, doctypedecl_external(), r@),
        { w_doctypedecl_external_c(s, k, fcp) };
    let dem = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fcp, s, p_cp()),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(doctypedecl_external(), star(p_misc())), r@),
        { w_cat(s, k, &de, &w_star_misc, Ghost(doctypedecl_external()), Ghost(star(p_misc()))) };
    w_cat3(
        s,
        k,
        &w_opt_xml_decl_not_standalone,
        &w_star_misc,
        &dem,
        Ghost(opt(minus(p_xml_decl(), xml_decl_standalone()))),
        Ghost(star(p_misc())),
        Ghost(cat(doctypedecl_external(), star(p_misc()))),
    )
}

// --- With the internal subset `x` ------------------------------------------------------------

pub(crate) fn ends_empty_when_empty(s: &[u32], k: usize, x: &[u32]) -> (r: Vec<bool>)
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

pub(crate) fn w_empty_when_empty(s: &[u32], k: usize, x: &[u32]) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, empty_when_empty(x@), r@),
{
    let r = if x.is_empty() {
        Ends::single(s.len(), k)
    } else {
        Ends::empty(s.len())
    };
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

fn w_exactly(s: &[u32], k: usize, x: &[u32], lx: bool, Ghost(l): Ghost<Lang>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        lx == l(x@),
    ensures
        r.wf(),
        is_ends(s@, k as int, exactly(x@, l), r@),
{
    if lx {
        w_lit(s, k, x)
    } else {
        Ends::empty(s.len())
    }
}

pub(crate) fn ends_subset_part(s: &[u32], k: usize, x: &[u32], lx: bool, Ghost(l): Ghost<Lang>) -> (r: Vec<bool>)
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

pub(crate) fn w_subset_part(s: &[u32], k: usize, x: &[u32], lx: bool, Ghost(l): Ghost<Lang>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        lx == l(x@),
    ensures
        r.wf(),
        is_ends(s@, k as int, subset_part(x@, l), r@),
{
    let gl: Ghost<Lang> = Ghost(l);
    let ew = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, empty_when_empty(x@), r@),
        { w_empty_when_empty(s, k, x) };
    let ex = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lx == gl@(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, exactly(x@, gl@), r@),
        { w_exactly(s, k, x, lx, gl) };
    let br = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lx == gl@(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(lit(str("[")), cat(exactly(x@, gl@), cat(lit(str("]")), opt(p_s())))), r@),
        { w_cat4(s, k, &w_lsq, &ex, &w_rsq, &w_opt_s, Ghost(lit(str("["))), Ghost(exactly(x@, gl@)), Ghost(lit(str("]"))), Ghost(opt(p_s()))) };
    w_alt(s, k, &ew, &br, Ghost(empty_when_empty(x@)), Ghost(cat(lit(str("[")), cat(exactly(x@, l), cat(lit(str("]")), opt(p_s()))))))
}

/// Ends of `prolog_declaring(x)`; `lx` and `lnope` say whether `x` is in [28b] `intSubset`
/// and in `int_subset_without_pe()`.
fn w_prolog_declaring(s: &[u32], k: usize, x: &[u32], lx: bool, lnope: bool) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        lx == p_int_subset()(x@),
        lnope == int_subset_without_pe()(x@),
    ensures
        r.wf(),
        is_ends(s@, k as int, prolog_declaring(x@), r@),
{
    let ew = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, empty_when_empty(x@), r@),
        { w_empty_when_empty(s, k, x) };
    let spn = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lnope == int_subset_without_pe()(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, subset_part(x@, int_subset_without_pe()), r@),
        { w_subset_part(s, k, x, lnope, Ghost(int_subset_without_pe())) };
    let spx = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lx == p_int_subset()(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, subset_part(x@, p_int_subset()), r@),
        { w_subset_part(s, k, x, lx, Ghost(p_int_subset())) };
    let di = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lnope == int_subset_without_pe()(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, doctypedecl_internal(x@), r@),
        {
            w_cat6(
                s,
                k,
                &w_kw_doctype,
                &w_s,
                &w_name,
                &w_opt_s,
                &spn,
                &w_gt,
                Ghost(lit(str("<!DOCTYPE"))),
                Ghost(p_s()),
                Ghost(p_name_grammar()),
                Ghost(opt(p_s())),
                Ghost(subset_part(x@, int_subset_without_pe())),
                Ghost(lit(str(">"))),
            )
        };
    let dw = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lx == p_int_subset()(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, doctypedecl_with(x@), r@),
        {
            w_cat7(
                s,
                k,
                &w_kw_doctype,
                &w_s,
                &w_name,
                &w_s_external_id,
                &w_opt_s,
                &spx,
                &w_gt,
                Ghost(lit(str("<!DOCTYPE"))),
                Ghost(p_s()),
                Ghost(p_name_grammar()),
                Ghost(opt(cat(p_s(), p_external_id()))),
                Ghost(opt(p_s())),
                Ghost(subset_part(x@, p_int_subset())),
                Ghost(lit(str(">"))),
            )
        };
    let dim = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lnope == int_subset_without_pe()(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(cat(doctypedecl_internal(x@), star(p_misc())), empty_when_empty(x@)), r@),
        {
            let c = |s: &[u32], k: usize| -> (r: Ends)
                requires
                    k <= s@.len() < usize::MAX,
                    lnope == int_subset_without_pe()(x@),
                ensures
                    r.wf(),
                    is_ends(s@, k as int, cat(doctypedecl_internal(x@), star(p_misc())), r@),
                { w_cat(s, k, &di, &w_star_misc, Ghost(doctypedecl_internal(x@)), Ghost(star(p_misc()))) };
            w_alt(s, k, &c, &ew, Ghost(cat(doctypedecl_internal(x@), star(p_misc()))), Ghost(empty_when_empty(x@)))
        };
    let dwm = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lx == p_int_subset()(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(cat(doctypedecl_with(x@), star(p_misc())), empty_when_empty(x@)), r@),
        {
            let c = |s: &[u32], k: usize| -> (r: Ends)
                requires
                    k <= s@.len() < usize::MAX,
                    lx == p_int_subset()(x@),
                ensures
                    r.wf(),
                    is_ends(s@, k as int, cat(doctypedecl_with(x@), star(p_misc())), r@),
                { w_cat(s, k, &dw, &w_star_misc, Ghost(doctypedecl_with(x@)), Ghost(star(p_misc()))) };
            w_alt(s, k, &c, &ew, Ghost(cat(doctypedecl_with(x@), star(p_misc()))), Ghost(empty_when_empty(x@)))
        };
    let b1 = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lnope == int_subset_without_pe()(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(opt(p_xml_decl()), cat(star(p_misc()), alt(cat(doctypedecl_internal(x@), star(p_misc())), empty_when_empty(x@)))), r@),
        {
            w_cat3(
                s,
                k,
                &w_opt_xml_decl,
                &w_star_misc,
                &dim,
                Ghost(opt(p_xml_decl())),
                Ghost(star(p_misc())),
                Ghost(alt(cat(doctypedecl_internal(x@), star(p_misc())), empty_when_empty(x@))),
            )
        };
    let b2 = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lx == p_int_subset()(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(xml_decl_standalone(), cat(star(p_misc()), alt(cat(doctypedecl_with(x@), star(p_misc())), empty_when_empty(x@)))), r@),
        {
            w_cat3(
                s,
                k,
                &w_xml_decl_standalone,
                &w_star_misc,
                &dwm,
                Ghost(xml_decl_standalone()),
                Ghost(star(p_misc())),
                Ghost(alt(cat(doctypedecl_with(x@), star(p_misc())), empty_when_empty(x@))),
            )
        };
    w_alt(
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
    requires
        s@.len() < usize::MAX,
    ensures
        r == declares(s@, x@),
{
    reveal(declares);
    let lx = is_int_subset(x);
    let lnope = is_int_subset_without_pe(x);
    // A candidate whose prolog does not fit is rejected before the element table is built.
    let pd0 = w_prolog_declaring(s, 0, x, lx, lnope);
    let any = some_elem_start(s, &pd0);
    if !any {
        proof {
            assert forall|t: Seq<u32>| #[trigger] element_in(declared_names(x@))(t) implies t.len() >= 2 && t[0] == 0x3C && p_name_start_char(t[1]) by {
                lemma_element_in_start(declared_names(x@), t);
            }
            lemma_no_elem_start(s@, prolog_declaring(x@), element_in(declared_names(x@)), pd0@);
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
    let okf = |n: &[u32]| -> (r: bool)
        ensures
            r == (predefined_entity(n@) || exists|i: int| 0 <= i < names@.len() && names@[i]@ == n@),
        { is_predefined(n) || in_names(names.as_slice(), n) };
    proof {
        assert forall|n: &[u32], b: bool| #[trigger] okf.ensures((n,), b) implies b == ok(n@) by {}
    }
    let t = element_in_table(s, &okf, Ghost(ok));
    let pd = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lx == p_int_subset()(x@),
            lnope == int_subset_without_pe()(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, prolog_declaring(x@), r@),
        { w_prolog_declaring(s, k, x, lx, lnope) };
    let el = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len() < usize::MAX,
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, element_in(declared_names(x@)), #[trigger] t@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, element_in(declared_names(x@)), r@),
        { from_dense(t[k2].as_slice()) };
    let e = w_cat3(
        s,
        0,
        &pd,
        &el,
        &w_star_misc,
        Ghost(prolog_declaring(x@)),
        Ghost(element_in(declared_names(x@))),
        Ghost(star(p_misc())),
    );
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e.get(s.len())
}

/// Executable check for `int_subset_without_pe()`.
fn is_int_subset_without_pe(x: &[u32]) -> (r: bool)
    ensures
        r == int_subset_without_pe()(x@),
{
    let tcp = cp_wtable(x);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == x@,
            k2 <= _s2@.len(),
            tcp@.len() == x@.len() + 1,
            forall|k: int| 0 <= k <= x@.len() ==> (#[trigger] tcp@[k]).wf() && is_ends(x@, k, p_cp(), tcp@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { tcp[k2].copy() };
    let e = w_int_subset_without_pe_c(x, 0, &cp);
    assert(x@.subrange(0, x@.len() as int) =~= x@);
    e.get(x.len())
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
        s@.len() < usize::MAX,
        r == exempt_doc()(s@),
{
    let tcp = cp_wtable(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tcp@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] tcp@[k]).wf() && is_ends(s@, k, p_cp(), tcp@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { tcp[k2].copy() };
    let tel = element_table(s);
    let el = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len() < usize::MAX,
            tel@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_element(), r@),
        { from_dense(tel[k2].as_slice()) };
    let pe = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len() < usize::MAX,
            tcp@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] tcp@[k]).wf() && is_ends(s@, k, p_cp(), tcp@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, prolog_exempt(), r@),
        { w_prolog_exempt_c(_s2, k2, &cp) };
    let ex = w_cat3(s, 0, &pe, &el, &w_star_misc, Ghost(prolog_exempt()), Ghost(p_element()), Ghost(star(p_misc())));
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    ex.get(s.len())
}

/// Tries every candidate position of the internal subset.
fn search_subsets(s: &[u32]) -> (r: bool)
    requires
        !declares(s@, Seq::<u32>::empty()),
    ensures
        r ==> exists|x: Seq<u32>| declares(s@, x),
        !r ==> forall|a2: int, b2: int| #[trigger] subset_at(s@, a2, b2) ==> !declares(s@, s@.subrange(a2, b2)),
{
    let tcp = cp_wtable(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tcp@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] tcp@[k]).wf() && is_ends(s@, k, p_cp(), tcp@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { tcp[k2].copy() };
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
            s@.len() < usize::MAX,
            wends_fn_at(&cp, s, p_cp()),
            !declares(s@, Seq::<u32>::empty()),
            forall|a2: int, b2: int| a2 <= i && #[trigger] subset_at(s@, a2, b2) ==> !declares(s@, s@.subrange(a2, b2)),
        decreases s@.len() - i,
    {
        let a = i + 1;
        if s[i] == 0x5B {
            let e1 = w_int_subset_c(s, a, &cp);
            let e2 = w_int_subset_without_pe_c(s, a, &cp);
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
                    s@.len() < usize::MAX,
                    wends_fn_at(&cp, s, p_cp()),
                    !declares(s@, Seq::<u32>::empty()),
                    is_ends(s@, a as int, p_int_subset(), e1@),
                    is_ends(s@, a as int, int_subset_without_pe(), e2@),
                    forall|b2: int| b2 < b && #[trigger] subset_at(s@, a as int, b2) ==> !declares(s@, s@.subrange(a as int, b2)),
                decreases s@.len() - b,
            {
                // The empty subset was tried before the search.
                if b > a && (e1.get(b) || e2.get(b)) && s[b] == 0x5D {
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


// --- Step 2: [39] with attribute values restricted -------------------------------------------

/// [39] with the entity names in attribute values in `ok`, as a function of its inner
/// `element`.
pub open spec fn element_att_in_fn(ok: spec_fn(Seq<u32>) -> bool) -> spec_fn(Lang) -> Lang {
    tags_fn(stag_in(ok), empty_elem_tag_in(ok))
}

proof fn lemma_element_att_in_with(ok: spec_fn(Seq<u32>) -> bool, e: Lang)
    ensures
        element_att_in_with(ok, e) == element_att_in_fn(ok)(e),
{
    lemma_content_items(e);
}

pub proof fn lemma_element_att_in_at_iter(ok: spec_fn(Seq<u32>) -> bool, d: nat)
    ensures
        element_att_in_at(ok, d) == iter_at(element_att_in_fn(ok), d),
    decreases d,
{
    if d > 0 {
        lemma_element_att_in_at_iter(ok, (d - 1) as nat);
        lemma_element_att_in_with(ok, element_att_in_at(ok, (d - 1) as nat));
    }
}

pub proof fn lemma_element_att_in_fix(ok: spec_fn(Seq<u32>) -> bool)
    ensures
        element_att_in(ok) == fix(element_att_in_fn(ok)),
{
    let f = element_att_in_fn(ok);
    assert forall|t: Seq<u32>| #[trigger] element_att_in(ok)(t) == fix(f)(t) by {
        if element_att_in(ok)(t) {
            let d = choose|d: nat| #[trigger] element_att_in_at(ok, d)(t);
            lemma_element_att_in_at_iter(ok, d);
            assert(iter_at(f, d)(t));
        }
        if fix(f)(t) {
            let d = choose|d: nat| #[trigger] iter_at(f, d)(t);
            lemma_element_att_in_at_iter(ok, d);
            assert(element_att_in_at(ok, d)(t));
        }
    }
    assert(element_att_in(ok) =~= fix(f));
}

/// **[39] with attribute values restricted to `ok` holds as written.**
pub proof fn lemma_element_att_in_fixpoint(ok: spec_fn(Seq<u32>) -> bool, t: Seq<u32>)
    ensures
        element_att_in(ok)(t) == element_att_in_with(ok, element_att_in(ok))(t),
{
    lemma_stag_in_marker(ok);
    lemma_tags_nests(stag_in(ok), empty_elem_tag_in(ok));
    lemma_element_att_in_fix(ok);
    lemma_element_att_in_with(ok, element_att_in(ok));
    lemma_fix_point(0x3C, element_att_in_fn(ok), t);
}

/// For every start position, the ends of `element_att_in(ok)`, with `ok` decided by `okf`.
pub fn element_att_in_table<F: Fn(&[u32]) -> bool>(s: &[u32], okf: &F, Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>) -> (t: Vec<Vec<bool>>)
    requires
        whole_fn(okf, ok),
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, element_att_in(ok), #[trigger] t@[k]@),
{
    let gok: Ghost<spec_fn(Seq<u32>) -> bool> = Ghost(ok);
    let st = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, stag_in(gok@), r@),
        { w_stag_in(s, k, okf, gok) };
    let em = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            whole_fn(okf, gok@),
        ensures
            r.wf(),
            is_ends(s@, k as int, empty_elem_tag_in(gok@), r@),
        { w_empty_elem_tag_in(s, k, okf, gok) };
    proof {
        lemma_stag_in_marker(ok);
        lemma_element_att_in_fix(ok);
    }
    w_tags_table(s, &st, Ghost(stag_in(ok)), &em, Ghost(empty_elem_tag_in(ok)))
}

// --- Step 2: the kinds of declaration -----------------------------------------------------------

/// `A* A*` is `A*`.
proof fn lemma_star_concat(a: Lang, x: Seq<u32>, y: Seq<u32>)
    requires
        in_star(a, x),
        in_star(a, y),
    ensures
        in_star(a, x + y),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
    } else {
        let m = lemma_star_last(a, y);
        lemma_star_concat(a, x, y.subrange(0, m));
        lemma_star_append(a, x + y.subrange(0, m), y.subrange(m, y.len() as int));
        assert(x + y.subrange(0, m) + y.subrange(m, y.len() as int) =~= x + y);
    }
}

proof fn lemma_unparsed_def(t: Seq<u32>)
    requires
        unparsed_def()(t),
    ensures
        p_entity_def()(t),
{
    let i = choose|i: int| 0 <= i <= t.len() && p_external_id()(t.subrange(0, i)) && p_ndata_decl()(t.subrange(i, t.len() as int));
    assert(opt(p_ndata_decl())(t.subrange(i, t.len() as int)));
    assert(external_def()(t));
}

/// `q star(P) X star(P) q` is `q star(P) q` when `X` is in `P`.
#[verifier::spinoff_prover]
proof fn lemma_quoted_with(q: Seq<u32>, p: Lang, x: Lang, t: Seq<u32>)
    requires
        cat(lit(q), cat(star(p), cat(x, cat(star(p), lit(q)))))(t),
        forall|u: Seq<u32>| #[trigger] x(u) ==> p(u) && u.len() > 0,
    ensures
        cat(lit(q), cat(star(p), lit(q)))(t),
{
    assert(t.subrange(0, t.len() as int) =~= t);
    let a1 = lemma_tail(lit(q), cat(star(p), cat(x, cat(star(p), lit(q)))), t, 0);
    let a2 = lemma_tail(star(p), cat(x, cat(star(p), lit(q))), t, a1);
    let a3 = lemma_tail(x, cat(star(p), lit(q)), t, a2);
    let a4 = lemma_tail(star(p), lit(q), t, a3);
    let u = t.subrange(a1, a2);
    let v = t.subrange(a2, a3);
    let w = t.subrange(a3, a4);
    lemma_star_append(p, u, v);
    lemma_star_concat(p, u + v, w);
    assert(u + v + w =~= t.subrange(a1, a4));
    let rest = t.subrange(a1, t.len() as int);
    assert(rest.subrange(0, a4 - a1) =~= t.subrange(a1, a4));
    assert(rest.subrange(a4 - a1, rest.len() as int) =~= t.subrange(a4, t.len() as int));
    assert(cat(star(p), lit(q))(rest));
    assert(t.subrange(0, a1) =~= t.subrange(0, a1));
}

proof fn lemma_entity_value_lt(t: Seq<u32>)
    requires
        entity_value_lt()(t),
    ensures
        p_entity_def()(t),
{
    reveal_strlit("<");
    let pd = alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference()));
    let ps = alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference()));
    let x = alt(lit(str("<")), char_ref_lt());
    assert(str("<") =~= seq![0x3Cu32]);
    assert forall|u: Seq<u32>| #[trigger] x(u) implies pd(u) && ps(u) && u.len() > 0 by {
        if lit(str("<"))(u) {
            assert(u == seq![0x3Cu32]);
            assert(u.len() == 1 && u[0] == 0x3Cu32);
            assert(class(entity_value_char_dquote())(u));
            assert(class(entity_value_char_squote())(u));
        } else {
            assert(p_char_ref()(u));
            reveal_strlit("&#");
            reveal_strlit("&#x");
            reveal_strlit(";");
            lemma_starts_with_lit(str("&#"), cat(plus(class(digit())), lit(str(";"))));
            lemma_starts_with_lit(str("&#x"), cat(plus(class(hex_digit())), lit(str(";"))));
        }
    }
    if cat(lit(str("\"")), cat(star(pd), cat(x, cat(star(pd), lit(str("\""))))))(t) {
        lemma_quoted_with(str("\""), pd, x, t);
    } else {
        lemma_quoted_with(str("'"), ps, x, t);
    }
}

/// Ends of `unparsed_def()`.
fn w_unparsed_def(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, unparsed_def(), r@),
{
    w_cat(s, k, &w_external_id, &w_ndata_decl, Ghost(p_external_id()), Ghost(p_ndata_decl()))
}

/// Ends of `external_def()`.
fn w_external_def(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, external_def(), r@),
{
    let o = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, opt(p_ndata_decl()), r@),
        { w_opt(s, k, &w_ndata_decl, Ghost(p_ndata_decl())) };
    w_cat(s, k, &w_external_id, &o, Ghost(p_external_id()), Ghost(opt(p_ndata_decl())))
}

fn is_char_ref_lt(s: &[u32]) -> (r: bool)
    ensures
        r == char_ref_lt()(s@),
{
    is_char_ref_to(s, 0x3C)
}

fn w_char_ref_lt(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, char_ref_lt(), r@),
{
    proof {
        reveal_strlit("&#");
        reveal_strlit("&#x");
        lemma_starts_with_lit(str("&#"), cat(plus(class(digit())), lit(str(";"))));
        lemma_starts_with_lit(str("&#x"), cat(plus(class(hex_digit())), lit(str(";"))));
        assert(starts_with(char_ref_lt(), 0x26u32));
    }
    w_whole_from(s, k, &is_char_ref_lt, Ghost(char_ref_lt()), 0x26)
}

fn w_lt_or_ref(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, alt(lit(str("<")), char_ref_lt()), r@),
{
    w_alt(s, k, &w_lt, &w_char_ref_lt, Ghost(lit(str("<"))), Ghost(char_ref_lt()))
}

fn w_ev_piece_or_refs(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, alt(p_pe_reference(), p_reference()), r@),
{
    w_alt(s, k, &w_pe_reference, &w_reference, Ghost(p_pe_reference()), Ghost(p_reference()))
}

fn w_ev_star_dq(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, star(alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference()))), r@),
{
    let c = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, class(entity_value_char_dquote()), r@),
        { w_class(s, k, &is_ev_char_dquote, Ghost(entity_value_char_dquote())) };
    let piece = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference())), r@),
        { w_alt(s, k, &c, &w_ev_piece_or_refs, Ghost(class(entity_value_char_dquote())), Ghost(alt(p_pe_reference(), p_reference()))) };
    w_star(s, k, &piece, Ghost(alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference()))))
}

fn w_entity_value_lt_dq(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("\"")), cat(star(alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference()))), cat(alt(lit(str("<")), char_ref_lt()), cat(star(alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference()))), lit(str("\"")))))), r@),
{
    w_cat5(
        s,
        k,
        &w_dq,
        &w_ev_star_dq,
        &w_lt_or_ref,
        &w_ev_star_dq,
        &w_dq,
        Ghost(lit(str("\""))),
        Ghost(star(alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference())))),
        Ghost(alt(lit(str("<")), char_ref_lt())),
        Ghost(star(alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference())))),
        Ghost(lit(str("\""))),
    )
}

fn w_ev_star_sq(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, star(alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference()))), r@),
{
    let c = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, class(entity_value_char_squote()), r@),
        { w_class(s, k, &is_ev_char_squote, Ghost(entity_value_char_squote())) };
    let piece = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference())), r@),
        { w_alt(s, k, &c, &w_ev_piece_or_refs, Ghost(class(entity_value_char_squote())), Ghost(alt(p_pe_reference(), p_reference()))) };
    w_star(s, k, &piece, Ghost(alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference()))))
}

fn w_entity_value_lt_sq(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("'")), cat(star(alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference()))), cat(alt(lit(str("<")), char_ref_lt()), cat(star(alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference()))), lit(str("'")))))), r@),
{
    w_cat5(
        s,
        k,
        &w_sq,
        &w_ev_star_sq,
        &w_lt_or_ref,
        &w_ev_star_sq,
        &w_sq,
        Ghost(lit(str("'"))),
        Ghost(star(alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference())))),
        Ghost(alt(lit(str("<")), char_ref_lt())),
        Ghost(star(alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference())))),
        Ghost(lit(str("'"))),
    )
}

/// Ends of `entity_value_lt()`.
fn w_entity_value_lt(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, entity_value_lt(), r@),
{
    w_alt(
        s,
        k,
        &w_entity_value_lt_dq,
        &w_entity_value_lt_sq,
        Ghost(cat(lit(str("\"")), cat(star(alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference()))), cat(alt(lit(str("<")), char_ref_lt()), cat(star(alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference()))), lit(str("\""))))))),
        Ghost(cat(lit(str("'")), cat(star(alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference()))), cat(alt(lit(str("<")), char_ref_lt()), cat(star(alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference()))), lit(str("'"))))))),
    )
}


// --- Step 2: which names a subset binds to a kind -------------------------------------------

/// Ends of `ge_decl_def(n, def)`, with `def` decided by `fdef`.
fn w_ge_decl_def<FD: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, n: &[u32], fdef: &FD, Ghost(def): Ghost<Lang>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(fdef, s, def),
    ensures
        r.wf(),
        is_ends(s@, k as int, ge_decl_def(n@, def), r@),
{
    let ln = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, lit(n@), r@),
        { w_lit(s, k, n) };
    let gdef: Ghost<Lang> = Ghost(def);
    let ed = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fdef, s, gdef@),
        ensures
            r.wf(),
            is_ends(s@, k as int, entity_def_and(gdef@), r@),
        { w_and(s, k, &w_entity_def, fdef, Ghost(p_entity_def()), gdef) };
    proof {
        assert(entity_def_and(def) =~= (|t: Seq<u32>| p_entity_def()(t) && def(t)));
    }
    w_cat7(
        s,
        k,
        &w_kw_entity_decl,
        &w_s,
        &ln,
        &w_s,
        &ed,
        &w_opt_s,
        &w_gt,
        Ghost(lit(str("<!ENTITY"))),
        Ghost(p_s()),
        Ghost(lit(n@)),
        Ghost(p_s()),
        Ghost(entity_def_and(def)),
        Ghost(opt(p_s())),
        Ghost(lit(str(">"))),
    )
}

/// Ends of the strings in both `a` and `b`: `b`'s ends read within `a`'s window.
fn w_and<FA: Fn(&[u32], usize) -> Ends, FB: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    k: usize,
    fa: &FA,
    fb: &FB,
    Ghost(a): Ghost<Lang>,
    Ghost(b): Ghost<Lang>,
) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(fa, s, a),
        wends_fn_at(fb, s, b),
    ensures
        r.wf(),
        is_ends(s@, k as int, |t: Seq<u32>| a(t) && b(t), r@),
{
    let ra = fa(s, k);
    if ra.bits.is_empty() {
        let r = Ends::empty(s.len());
        proof {
            assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (k <= j && (|t: Seq<u32>| a(t) && b(t))(s@.subrange(k as int, j)))) by {
                assert(ra@[j] == win_at(ra.lo, ra.bits@, j));
            }
        }
        return r;
    }
    let rb = fb(s, k);
    let mut bits: Vec<bool> = Vec::new();
    let mut q: usize = 0;
    while q < ra.bits.len()
        invariant
            ra.wf(),
            rb.wf(),
            ra@.len() == rb@.len() == s@.len() + 1,
            is_ends(s@, k as int, a, ra@),
            is_ends(s@, k as int, b, rb@),
            q <= ra.bits@.len(),
            bits@.len() == q,
            forall|p: int| 0 <= p < q ==> #[trigger] bits@[p] == (ra.bits@[p] && rb@[ra.lo + p]),
        decreases ra.bits@.len() - q,
    {
        let v = ra.bits[q] && rb.get(ra.lo + q);
        bits.push(v);
        q += 1;
    }
    let r = Ends { n: ra.n, lo: ra.lo, bits };
    proof {
        assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (k <= j && (|t: Seq<u32>| a(t) && b(t))(s@.subrange(k as int, j)))) by {
            assert(ra@[j] == win_at(ra.lo, ra.bits@, j));
            assert(rb@[j] <==> (k <= j && b(s@.subrange(k as int, j))));
            if ra.lo <= j < ra.lo + ra.bits@.len() {
                assert(bits@[j - ra.lo] == (ra.bits@[j - ra.lo] && rb@[j]));
            }
        }
    }
    r
}

/// The binding declaration of `m` in `x` starts at `i` and has its `EntityDef` in `def`.
#[verifier::opaque]
spec fn binds_at(x: Seq<u32>, i: int, m: Seq<u32>, def: Lang) -> bool {
    &&& 0 <= i <= x.len()
    &&& p_name_grammar()(m)
    &&& int_subset_without_ge(m)(x.subrange(0, i))
    &&& cat(ge_decl_def(m, def), p_int_subset())(x.subrange(i, x.len() as int))
}

/// `ge_binds`, opaque, for the loop of `bound_names`.
#[verifier::opaque]
spec fn binds_op(x: Seq<u32>, n: Seq<u32>, def: Lang) -> bool {
    ge_binds(x, n, def)
}

proof fn lemma_binds_at(x: Seq<u32>, m: Seq<u32>, def: Lang)
    ensures
        binds_op(x, m, def) == exists|i: int| #[trigger] binds_at(x, i, m, def),
{
    reveal(binds_at);
    reveal(binds_op);
    if ge_binds(x, m, def) {
        let i = choose|i: int| 0 <= i <= x.len() && int_subset_without_ge(m)(x.subrange(0, i)) && cat(ge_decl_def(m, def), p_int_subset())(x.subrange(i, x.len() as int));
        assert(binds_at(x, i, m, def));
    }
    if exists|i: int| #[trigger] binds_at(x, i, m, def) {
        let i = choose|i: int| #[trigger] binds_at(x, i, m, def);
        assert(cat(int_subset_without_ge(m), cat(ge_decl_def(m, def), p_int_subset()))(x));
    }
}

/// The items without a `GEDecl` named `n` are items.
proof fn lemma_without_inside(x: Seq<u32>, n: Seq<u32>)
    ensures
        inside(x, isub_item_without(n), isub_item()),
        inside(x, int_subset_without_ge(n), p_int_subset()),
{
    assert(inside(x, minus(p_markupdecl(), ge_decl_named(n)), p_markupdecl()));
    lemma_inside_refl(x, sep1());
    lemma_inside_alt(x, minus(p_markupdecl(), ge_decl_named(n)), sep1(), p_markupdecl(), sep1());
    lemma_inside_star(x, isub_item_without(n), isub_item());
    lemma_isub_star();
    assert forall|i: int, j: int| 0 <= i <= j <= x.len() && #[trigger] int_subset_without_ge(n)(x.subrange(i, j)) implies p_int_subset()(x.subrange(i, j)) by {
        assert(star(isub_item_without(n))(x.subrange(i, j)));
    }
}

/// A binding declaration at `i` is at a position `intSubset` reaches, and names `nm[i]`.
proof fn lemma_binds_at_tab(x: Seq<u32>, t: SubsetTab, i: int, m: Seq<u32>, def: Lang) -> (k: int)
    requires
        tab_ok(x, t),
        binds_at(x, i, m, def),
    ensures
        0 <= i < k <= x.len(),
        t.tl@[i],
        t.nm@[i]@ == m,
        m.len() > 0,
        int_subset_without_ge(m)(x.subrange(0, i)),
        ge_decl_def(m, def)(x.subrange(i, k)),
        t.tl@[k],
        t.suf@[k],
{
    reveal(binds_at);
    lemma_without_inside(x, m);
    assert(p_int_subset()(x.subrange(0, i)));
    lemma_name_grammar(m);
    let k = lemma_mid(ge_decl_def(m, def), p_int_subset(), x, i, x.len() as int);
    lemma_ge_def_named(x.subrange(i, k), m, def);
    lemma_ge_named_item(x.subrange(i, k), m);
    lemma_tl_step(x, t.tl@, i, k);
    assert(nm_ok(x, i, t.nm@[i]@));
    k
}

/// Executable: which positions name `n`.
fn select_name(t: &SubsetTab, n: &[u32]) -> (sel: Vec<bool>)
    requires
        t.tl@.len() == t.nm@.len(),
    ensures
        sel@.len() == t.tl@.len(),
        forall|j: int| 0 <= j < sel@.len() ==> #[trigger] sel@[j] == (t.tl@[j] && t.nm@[j]@ == n@),
{
    let mut sel: Vec<bool> = Vec::new();
    let mut j: usize = 0;
    while j < t.tl.len()
        invariant
            t.tl@.len() == t.nm@.len(),
            j <= t.tl@.len(),
            sel@.len() == j,
            forall|q: int| 0 <= q < j ==> #[trigger] sel@[q] == (t.tl@[q] && t.nm@[q]@ == n@),
        decreases t.tl@.len() - j,
    {
        sel.push(t.tl[j] && seq_eq(t.nm[j].as_slice(), n));
        j += 1;
    }
    sel
}

/// The lists `star_lists` takes for the items without a `GEDecl` named `n`: `a` where the
/// name is `n`, else `b`.
proof fn lemma_pick_ok(x: Seq<u32>, t: SubsetTab, n: Seq<u32>, sel: Seq<bool>)
    requires
        tab_ok(x, t),
        p_name_grammar()(n),
        sel.len() == x.len() + 1,
        forall|j: int| 0 <= j < sel.len() ==> #[trigger] sel[j] == (t.tl@[j] && t.nm@[j]@ == n),
    ensures
        forall|j: int| 0 <= j <= x.len() && in_star(isub_item_without(n), x.subrange(0, j)) ==> lists_ends(x, j, isub_item_without(n), #[trigger] pick(t.a@, t.b@, sel, j)),
{
    lemma_without_inside(x, n);
    lemma_name_grammar(n);
    lemma_isub_star();
    assert forall|j: int| 0 <= j <= x.len() && in_star(isub_item_without(n), x.subrange(0, j)) implies lists_ends(x, j, isub_item_without(n), #[trigger] pick(t.a@, t.b@, sel, j)) by {
        assert(int_subset_without_ge(n)(x.subrange(0, j)));
        assert(p_int_subset()(x.subrange(0, j)));
        assert(t.tl@[j]);
        if !sel[j] {
            assert(t.nm@[j]@ != n);
            assert(nm_ok(x, j, t.nm@[j]@));
            assert forall|k: int| j < k <= x.len() implies isub_item()(#[trigger] x.subrange(j, k)) == isub_item_without(n)(x.subrange(j, k)) by {
                if ge_decl_named(n)(x.subrange(j, k)) {
                    assert(t.nm@[j]@ == n);
                }
            }
            lemma_lists_ends_ext(x, j, isub_item(), isub_item_without(n), t.b@[j]@);
        }
    }
}

/// Executable: whether the binding declaration of `nm[i]` starts at `i` and has its
/// `EntityDef` in `def`.
fn binds_here<FD: Fn(&[u32], usize) -> Ends>(x: &[u32], t: &SubsetTab, i: usize, fdef: &FD, Ghost(def): Ghost<Lang>) -> (r: bool)
    requires
        tab_ok(x@, *t),
        i <= x@.len() < usize::MAX,
        wends_fn_at(fdef, x, def),
    ensures
        r ==> binds_at(x@, i as int, t.nm@[i as int]@, def),
        forall|m: Seq<u32>| #[trigger] binds_at(x@, i as int, m, def) ==> r,
{
    if !t.tl[i] || t.nm[i].is_empty() {
        proof {
            assert forall|m: Seq<u32>| #[trigger] binds_at(x@, i as int, m, def) implies false by {
                let _k = lemma_binds_at_tab(x@, *t, i as int, m, def);
            }
        }
        return false;
    }
    let n = t.nm[i].as_slice();
    let sel = select_name(t, n);
    proof {
        assert(nm_ok(x@, i as int, n@));
        lemma_pick_ok(x@, *t, n@, sel@);
    }
    let w = star_lists(x, t.a.as_slice(), t.b.as_slice(), sel.as_slice(), Ghost(isub_item_without(n@)));
    proof {
        lemma_isub_star();
        assert forall|q: int| 0 <= q <= x@.len() implies #[trigger] w@[q] == (0 <= q && int_subset_without_ge(n@)(x@.subrange(0, q))) by {}
    }
    if !w[i] {
        proof {
            assert forall|m: Seq<u32>| #[trigger] binds_at(x@, i as int, m, def) implies false by {
                let _k = lemma_binds_at_tab(x@, *t, i as int, m, def);
            }
        }
        return false;
    }
    let gd = w_ge_decl_def(x, i, n, fdef, Ghost(def));
    let r = some_both(&gd, t.suf.as_slice());
    proof {
        if r {
            let k = choose|k: int| 0 <= k < gd@.len() && #[trigger] gd@[k] && t.suf@[k];
            lemma_ge_def_named(x@.subrange(i as int, k), n@, def);
            lemma_ge_named_item(x@.subrange(i as int, k), n@);
            lemma_tl_step(x@, t.tl@, i as int, k);
            lemma_cat_from(ge_decl_def(n@, def), p_int_subset(), x@, i as int, k);
            reveal(binds_at);
        }
        assert forall|m: Seq<u32>| #[trigger] binds_at(x@, i as int, m, def) implies r by {
            let k = lemma_binds_at_tab(x@, *t, i as int, m, def);
            assert(gd@[k] && t.suf@[k]);
        }
    }
    r
}

/// The names whose binding declaration in `x` has its `EntityDef` in `def`.
fn bound_names<FD: Fn(&[u32], usize) -> Ends>(x: &[u32], fdef: &FD, Ghost(def): Ghost<Lang>) -> (names: Vec<Vec<u32>>)
    requires
        x@.len() < usize::MAX ==> wends_fn_at(fdef, x, def),
    ensures
        forall|n: Seq<u32>| ge_binds(x@, n, def) <==> exists|j: int| 0 <= j < names@.len() && #[trigger] names@[j]@ == n,
{
    let tcp = cp_wtable(x);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == x@,
            k2 <= _s2@.len(),
            tcp@.len() == x@.len() + 1,
            forall|k: int| 0 <= k <= x@.len() ==> (#[trigger] tcp@[k]).wf() && is_ends(x@, k, p_cp(), tcp@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { tcp[k2].copy() };
    assert forall|k2: usize| k2 <= x@.len() implies #[trigger] cp.requires((x, k2)) by {}
    let t = subset_tab(x, &cp);
    let mut names: Vec<Vec<u32>> = Vec::new();
    let mut i: usize = 0;
    while i < t.tl.len()
        invariant
            tab_ok(x@, t),
            x@.len() < usize::MAX,
            wends_fn_at(fdef, x, def),
            i <= x@.len() + 1,
            forall|l: int| 0 <= l < names@.len() ==> binds_op(x@, #[trigger] names@[l]@, def),
            forall|i2: int, m: Seq<u32>| 0 <= i2 < i && #[trigger] binds_at(x@, i2, m, def) ==> exists|l: int| 0 <= l < names@.len() && names@[l]@ == m,
        decreases t.tl@.len() - i,
    {
        let ghost names0 = names@;
        if binds_here(x, &t, i, fdef, Ghost(def)) {
            names.push(copy_slice(t.nm[i].as_slice()));
            proof {
                lemma_binds_at(x@, t.nm@[i as int]@, def);
                assert(names@[names@.len() - 1]@ == t.nm@[i as int]@);
            }
        }
        proof {
            assert forall|i2: int, m: Seq<u32>| 0 <= i2 < i + 1 && #[trigger] binds_at(x@, i2, m, def) implies exists|l: int| 0 <= l < names@.len() && names@[l]@ == m by {
                if i2 < i {
                    let l = choose|l: int| 0 <= l < names0.len() && names0[l]@ == m;
                    assert(names@[l] == names0[l]);
                } else {
                    let _k = lemma_binds_at_tab(x@, t, i2, m, def);
                    assert(names@[names@.len() - 1]@ == m);
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|n: Seq<u32>| ge_binds(x@, n, def) <==> exists|l: int| 0 <= l < names@.len() && #[trigger] names@[l]@ == n by {
            lemma_binds_at(x@, n, def);
            reveal(binds_op);
            if ge_binds(x@, n, def) {
                let i2 = choose|i2: int| #[trigger] binds_at(x@, i2, n, def);
                let _k = lemma_binds_at_tab(x@, t, i2, n, def);
                assert(exists|l: int| 0 <= l < names@.len() && names@[l]@ == n);
            }
            if exists|l: int| 0 <= l < names@.len() && #[trigger] names@[l]@ == n {
                let l = choose|l: int| 0 <= l < names@.len() && #[trigger] names@[l]@ == n;
                assert(binds_op(x@, names@[l]@, def));
            }
        }
    }
    names
}


// --- Step 2: the constraints on a document ---------------------------------------------------

/// The kind of declaration each step-2 constraint looks for: 0 unparsed (Parsed Entity), 1
/// external (No External Entity References), 2 internal with a `<` (No < in Attribute
/// Values).
pub open spec fn kind_def(kind: u8) -> Lang {
    if kind == 0 {
        unparsed_def()
    } else if kind == 1 {
        external_def()
    } else {
        entity_value_lt()
    }
}

/// The document element each step-2 constraint allows, with the internal subset `x`.
pub open spec fn kind_elem(kind: u8, x: Seq<u32>) -> Lang {
    if kind == 0 {
        element_in(not_bound(x, kind_def(kind)))
    } else {
        element_att_in(not_bound(x, kind_def(kind)))
    }
}

/// The document `s` satisfies the step-2 constraint `kind` with the internal subset `x`, whose
/// DTD as read binds the references (ledger 0015).
#[verifier::opaque]
pub open spec fn doc_ok(kind: u8, s: Seq<u32>, x: Seq<u32>) -> bool {
    cat(prolog_with(x), cat(kind_elem(kind, dtd_text(s, x)), star(p_misc())))(s)
}

/// The step-2 constraint `kind`.
pub open spec fn wfc_kind(kind: u8) -> Lang {
    if kind == 0 {
        wfc_parsed_entity()
    } else if kind == 1 {
        wfc_no_external_entity_references()
    } else {
        wfc_no_lt_in_attribute_values()
    }
}

proof fn lemma_kind_def(kind: u8)
    ensures
        forall|t: Seq<u32>| #[trigger] kind_def(kind)(t) ==> p_entity_def()(t),
{
    assert forall|t: Seq<u32>| #[trigger] kind_def(kind)(t) implies p_entity_def()(t) by {
        if kind == 0 {
            lemma_unparsed_def(t);
        } else if kind == 1 {
        } else {
            lemma_entity_value_lt(t);
        }
    }
}

proof fn lemma_wfc_kind(kind: u8, s: Seq<u32>)
    requires
        kind <= 2,
    ensures
        wfc_kind(kind)(s) <==> exists|x: Seq<u32>| doc_ok(kind, s, x),
{
    reveal(doc_ok);
    if wfc_kind(kind)(s) {
        if kind == 0 {
            let x = choose|x: Seq<u32>| #[trigger] cat(prolog_with(x), cat(element_in(not_bound(dtd_text(s, x), unparsed_def())), star(p_misc())))(s);
            assert(doc_ok(kind, s, x));
        } else if kind == 1 {
            let x = choose|x: Seq<u32>| #[trigger] cat(prolog_with(x), cat(element_att_in(not_bound(dtd_text(s, x), external_def())), star(p_misc())))(s);
            assert(doc_ok(kind, s, x));
        } else {
            let x = choose|x: Seq<u32>| #[trigger] cat(prolog_with(x), cat(element_att_in(not_bound(dtd_text(s, x), entity_value_lt())), star(p_misc())))(s);
            assert(doc_ok(kind, s, x));
        }
    }
    if exists|x: Seq<u32>| doc_ok(kind, s, x) {
        let x = choose|x: Seq<u32>| doc_ok(kind, s, x);
        if kind == 0 {
            assert(cat(prolog_with(x), cat(element_in(not_bound(dtd_text(s, x), unparsed_def())), star(p_misc())))(s));
        } else if kind == 1 {
            assert(cat(prolog_with(x), cat(element_att_in(not_bound(dtd_text(s, x), external_def())), star(p_misc())))(s));
        } else {
            assert(cat(prolog_with(x), cat(element_att_in(not_bound(dtd_text(s, x), entity_value_lt())), star(p_misc())))(s));
        }
    }
}

/// Ends of `doctypedecl_with(x)`; `lx` says whether `x` is in [28b] `intSubset`.
pub(crate) fn ends_doctypedecl_with(s: &[u32], k: usize, x: &[u32], lx: bool) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        lx == p_int_subset()(x@),
    ensures
        is_ends(s@, k as int, doctypedecl_with(x@), r@),
{
    let spx = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            lx == p_int_subset()(x@),
        ensures
            is_ends(s@, k as int, subset_part(x@, p_int_subset()), r@),
        { ends_subset_part(s, k, x, lx, Ghost(p_int_subset())) };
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
}

/// Ends of `prolog_with(x)`; `lx` says whether `x` is in [28b] `intSubset`.
fn w_prolog_with(s: &[u32], k: usize, x: &[u32], lx: bool) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        lx == p_int_subset()(x@),
    ensures
        r.wf(),
        is_ends(s@, k as int, prolog_with(x@), r@),
{
    let ew = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, empty_when_empty(x@), r@),
        { w_empty_when_empty(s, k, x) };
    let spx = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lx == p_int_subset()(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, subset_part(x@, p_int_subset()), r@),
        { w_subset_part(s, k, x, lx, Ghost(p_int_subset())) };
    let dw = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lx == p_int_subset()(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, doctypedecl_with(x@), r@),
        {
            w_cat7(
                s,
                k,
                &w_kw_doctype,
                &w_s,
                &w_name,
                &w_s_external_id,
                &w_opt_s,
                &spx,
                &w_gt,
                Ghost(lit(str("<!DOCTYPE"))),
                Ghost(p_s()),
                Ghost(p_name_grammar()),
                Ghost(opt(cat(p_s(), p_external_id()))),
                Ghost(opt(p_s())),
                Ghost(subset_part(x@, p_int_subset())),
                Ghost(lit(str(">"))),
            )
        };
    let dwm = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lx == p_int_subset()(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(cat(doctypedecl_with(x@), star(p_misc())), empty_when_empty(x@)), r@),
        {
            let c = |s: &[u32], k: usize| -> (r: Ends)
                requires
                    k <= s@.len() < usize::MAX,
                    lx == p_int_subset()(x@),
                ensures
                    r.wf(),
                    is_ends(s@, k as int, cat(doctypedecl_with(x@), star(p_misc())), r@),
                { w_cat(s, k, &dw, &w_star_misc, Ghost(doctypedecl_with(x@)), Ghost(star(p_misc()))) };
            w_alt(s, k, &c, &ew, Ghost(cat(doctypedecl_with(x@), star(p_misc()))), Ghost(empty_when_empty(x@)))
        };
    w_cat3(
        s,
        k,
        &w_opt_xml_decl,
        &w_star_misc,
        &dwm,
        Ghost(opt(p_xml_decl())),
        Ghost(star(p_misc())),
        Ghost(alt(cat(doctypedecl_with(x@), star(p_misc())), empty_when_empty(x@))),
    )
}

/// The names bound to the kind `kind` in `x`.
fn kind_names(x: &[u32], kind: u8) -> (names: Vec<Vec<u32>>)
    requires
        kind <= 2,
    ensures
        forall|n: Seq<u32>| ge_binds(x@, n, kind_def(kind)) <==> exists|j: int| 0 <= j < names@.len() && #[trigger] names@[j]@ == n,
{
    proof {
        lemma_kind_def(kind);
    }
    if kind == 0 {
        assert(kind_def(kind) == unparsed_def());
        bound_names(x, &w_unparsed_def, Ghost(unparsed_def()))
    } else if kind == 1 {
        assert(kind_def(kind) == external_def());
        bound_names(x, &w_external_def, Ghost(external_def()))
    } else {
        assert(kind_def(kind) == entity_value_lt());
        bound_names(x, &w_entity_value_lt, Ghost(entity_value_lt()))
    }
}

/// Executable check for `doc_ok(kind, s, x)`.
fn doc_ok_with(s: &[u32], x: &[u32], kind: u8, sa: bool) -> (r: bool)
    requires
        s@.len() < usize::MAX,
        kind <= 2,
        sa == doc_standalone(s@),
    ensures
        r == doc_ok(kind, s@, x@),
{
    reveal(doc_ok);
    let lx = is_int_subset(x);
    // A candidate whose prolog does not fit is rejected before the element table is built.
    let pw0 = w_prolog_with(s, 0, x, lx);
    let any = some_elem_start(s, &pw0);
    if !any {
        proof {
            if cat(prolog_with(x@), cat(kind_elem(kind, dtd_text(s@, x@)), star(p_misc())))(s@) {
                let i = choose|i: int| 0 <= i <= s@.len() && prolog_with(x@)(s@.subrange(0, i)) && cat(kind_elem(kind, dtd_text(s@, x@)), star(p_misc()))(s@.subrange(i, s@.len() as int));
                assert(pw0@[i]);
                assert forall|t: Seq<u32>| #[trigger] kind_elem(kind, dtd_text(s@, x@))(t) implies t.len() >= 2 && t[0] == 0x3C && p_name_start_char(t[1]) by {
                    lemma_kind_elem_start(kind, dtd_text(s@, x@), t);
                }
                lemma_starts_at(kind_elem(kind, dtd_text(s@, x@)), star(p_misc()), s@, i);
            }
        }
        return false;
    }
    let d = dtd_text_of(sa, x, Ghost(s@));
    let bad = kind_names(&d, kind);
    let ghost ok = not_bound(d@, kind_def(kind));
    let okf = |n: &[u32]| -> (r: bool)
        ensures
            r == !exists|i: int| 0 <= i < bad@.len() && bad@[i]@ == n@,
        { !in_names(bad.as_slice(), n) };
    proof {
        assert forall|n: &[u32], b: bool| #[trigger] okf.ensures((n,), b) implies b == ok(n@) by {}
    }
    let t = if kind == 0 {
        element_in_table(s, &okf, Ghost(ok))
    } else {
        element_att_in_table(s, &okf, Ghost(ok))
    };
    let pw = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            lx == p_int_subset()(x@),
        ensures
            r.wf(),
            is_ends(s@, k as int, prolog_with(x@), r@),
        { w_prolog_with(s, k, x, lx) };
    let el = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len() < usize::MAX,
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, kind_elem(kind, d@), #[trigger] t@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, kind_elem(kind, d@), r@),
        { from_dense(t[k2].as_slice()) };
    let e = w_cat3(s, 0, &pw, &el, &w_star_misc, Ghost(prolog_with(x@)), Ghost(kind_elem(kind, d@)), Ghost(star(p_misc())));
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e.get(s.len())
}

/// The position of a non-empty internal subset `x` in a document whose prolog is
/// `prolog_with(x)`.
proof fn lemma_subset_position_with(s: Seq<u32>, x: Seq<u32>, rest: Lang)
    requires
        x.len() > 0,
        cat(prolog_with(x), rest)(s),
    ensures
        exists|a: int| #[trigger] subset_at(s, a, a + x.len()) && s.subrange(a, a + x.len()) == x,
{
    assert(s.subrange(0, s.len() as int) =~= s);
    let e = lemma_tail(prolog_with(x), rest, s, 0);
    assert forall|t: Seq<u32>| !#[trigger] empty_when_empty(x)(t) by {}
    let (c2, c3) = lemma_branch(opt(p_xml_decl()), star(p_misc()), doctypedecl_with(x), star(p_misc()), empty_when_empty(x), s.subrange(0, e));
    assert(s.subrange(0, e).subrange(c2, c3) =~= s.subrange(c2, c3));
    let o = lemma_doctype_pos(x, s.subrange(c2, c3), false);
    lemma_pos_in(s, c2, c3, o, x);
    lemma_make_subset_at(s, x, c2 + o);
}

/// Tries every candidate position of the internal subset for the step-2 constraint `kind`.
fn search_kind(s: &[u32], kind: u8, sa: bool) -> (r: bool)
    requires
        kind <= 2,
        sa == doc_standalone(s@),
        !doc_ok(kind, s@, Seq::<u32>::empty()),
    ensures
        r ==> exists|x: Seq<u32>| doc_ok(kind, s@, x),
        !r ==> forall|a2: int, b2: int| #[trigger] subset_at(s@, a2, b2) ==> !doc_ok(kind, s@, s@.subrange(a2, b2)),
{
    let tcp = cp_wtable(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tcp@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] tcp@[k]).wf() && is_ends(s@, k, p_cp(), tcp@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { tcp[k2].copy() };
    assert forall|k2: usize| k2 <= s@.len() implies #[trigger] cp.requires((s, k2)) by {}
    proof {
        assert forall|a2: int, b2: int| a2 <= 0 && #[trigger] subset_at(s@, a2, b2) implies !doc_ok(kind, s@, s@.subrange(a2, b2)) by {
            lemma_subset_at_open(s@, a2, b2);
        }
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            kind <= 2,
            sa == doc_standalone(s@),
            i <= s@.len(),
            s@.len() < usize::MAX,
            wends_fn_at(&cp, s, p_cp()),
            !doc_ok(kind, s@, Seq::<u32>::empty()),
            forall|a2: int, b2: int| a2 <= i && #[trigger] subset_at(s@, a2, b2) ==> !doc_ok(kind, s@, s@.subrange(a2, b2)),
        decreases s@.len() - i,
    {
        let a = i + 1;
        if s[i] == 0x5B {
            let e1 = w_int_subset_c(s, a, &cp);
            let e2 = w_int_subset_without_pe_c(s, a, &cp);
            let mut b: usize = a;
            proof {
                assert forall|b2: int| b2 < b && #[trigger] subset_at(s@, a as int, b2) implies !doc_ok(kind, s@, s@.subrange(a as int, b2)) by {
                    lemma_subset_at_open(s@, a as int, b2);
                }
            }
            while b < s.len()
                invariant
                    kind <= 2,
                    sa == doc_standalone(s@),
                    a == i + 1,
                    i < s@.len(),
                    a <= b <= s@.len(),
                    s@.len() < usize::MAX,
                    wends_fn_at(&cp, s, p_cp()),
                    !doc_ok(kind, s@, Seq::<u32>::empty()),
                    is_ends(s@, a as int, p_int_subset(), e1@),
                    is_ends(s@, a as int, int_subset_without_pe(), e2@),
                    forall|b2: int| b2 < b && #[trigger] subset_at(s@, a as int, b2) ==> !doc_ok(kind, s@, s@.subrange(a as int, b2)),
                decreases s@.len() - b,
            {
                if b > a && (e1.get(b) || e2.get(b)) && s[b] == 0x5D {
                    let x = slice_subrange(s, a, b);
                    if doc_ok_with(s, x, kind, sa) {
                        return true;
                    }
                }
                proof {
                    assert forall|b2: int| b2 < b + 1 && #[trigger] subset_at(s@, a as int, b2) implies !doc_ok(kind, s@, s@.subrange(a as int, b2)) by {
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
                assert forall|a2: int, b2: int| a2 <= i + 1 && #[trigger] subset_at(s@, a2, b2) implies !doc_ok(kind, s@, s@.subrange(a2, b2)) by {
                    if a2 == i + 1 {
                        lemma_subset_at_open(s@, a2, b2);
                    }
                }
            }
        } else {
            proof {
                assert forall|a2: int, b2: int| a2 <= i + 1 && #[trigger] subset_at(s@, a2, b2) implies !doc_ok(kind, s@, s@.subrange(a2, b2)) by {
                    if a2 == i + 1 {
                        lemma_subset_at_open(s@, a2, b2);
                    }
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|a2: int, b2: int| #[trigger] subset_at(s@, a2, b2) implies !doc_ok(kind, s@, s@.subrange(a2, b2)) by {
            lemma_subset_at_open(s@, a2, b2);
        }
    }
    false
}

/// Every internal subset a document can have under `doc_ok` is empty or at a candidate
/// position.
proof fn lemma_kind_cases(kind: u8, s: Seq<u32>)
    ensures
        (exists|x: Seq<u32>| doc_ok(kind, s, x)) ==> (doc_ok(kind, s, Seq::<u32>::empty()) || exists|a2: int, b2: int| #[trigger] subset_at(s, a2, b2) && doc_ok(kind, s, s.subrange(a2, b2))),
{
    if exists|x: Seq<u32>| doc_ok(kind, s, x) {
        let x = choose|x: Seq<u32>| doc_ok(kind, s, x);
        if x.len() == 0 {
            assert(x =~= Seq::<u32>::empty());
        } else {
            reveal(doc_ok);
            lemma_subset_position_with(s, x, cat(kind_elem(kind, dtd_text(s, x)), star(p_misc())));
            let a2 = choose|a2: int| #[trigger] subset_at(s, a2, a2 + x.len()) && s.subrange(a2, a2 + x.len()) == x;
            assert(subset_at(s, a2, a2 + x.len()) && doc_ok(kind, s, s.subrange(a2, a2 + x.len())));
        }
    }
}

/// Executable check for the step-2 constraint `kind` on a document.
fn is_kind(s: &[u32], kind: u8) -> (r: bool)
    requires
        kind <= 2,
    ensures
        r == wfc_kind(kind)(s@),
{
    proof {
        lemma_wfc_kind(kind, s@);
        lemma_kind_cases(kind, s@);
    }
    let sa = is_doc_standalone(s);
    let empty: &[u32] = &[];
    if doc_ok_with(s, empty, kind, sa) {
        proof {
            assert(empty@ =~= Seq::<u32>::empty());
        }
        return true;
    }
    proof {
        assert(empty@ =~= Seq::<u32>::empty());
    }
    search_kind(s, kind, sa)
}

/// Executable check for WFC: Parsed Entity on a document.
pub fn is_parsed_entity(s: &[u32]) -> (r: bool)
    ensures
        r == wfc_parsed_entity()(s@),
{
    is_kind(s, 0)
}

/// Executable check for WFC: No External Entity References on a document.
pub fn is_no_external_entity_references(s: &[u32]) -> (r: bool)
    ensures
        r == wfc_no_external_entity_references()(s@),
{
    is_kind(s, 1)
}

/// Executable check for WFC: No < in Attribute Values on a document.
pub fn is_no_lt_in_attribute_values(s: &[u32]) -> (r: bool)
    ensures
        r == wfc_no_lt_in_attribute_values()(s@),
{
    is_kind(s, 2)
}

/// Executable check of a document for WFC: Parsed Entity: [1], then the constraint.
pub fn check_parsed_entity(s: &[u32]) -> (r: WfResult)
    ensures
        r == spec_parsed_entity_result(s@),
{
    if !is_document(s) {
        WfResult::NotWellFormed(Rule::P1Document)
    } else if !is_parsed_entity(s) {
        WfResult::NotWellFormed(Rule::WfcParsedEntity)
    } else {
        WfResult::WellFormed
    }
}

/// Executable check of a document for WFC: No External Entity References: [1], then the
/// constraint.
pub fn check_no_external_entity_references(s: &[u32]) -> (r: WfResult)
    ensures
        r == spec_no_external_entity_references_result(s@),
{
    if !is_document(s) {
        WfResult::NotWellFormed(Rule::P1Document)
    } else if !is_no_external_entity_references(s) {
        WfResult::NotWellFormed(Rule::WfcNoExternalEntityReferences)
    } else {
        WfResult::WellFormed
    }
}

/// Executable check of a document for WFC: No < in Attribute Values: [1], then the
/// constraint.
pub fn check_no_lt_in_attribute_values(s: &[u32]) -> (r: WfResult)
    ensures
        r == spec_no_lt_in_attribute_values_result(s@),
{
    if !is_document(s) {
        WfResult::NotWellFormed(Rule::P1Document)
    } else if !is_no_lt_in_attribute_values(s) {
        WfResult::NotWellFormed(Rule::WfcNoLtInAttributeValues)
    } else {
        WfResult::WellFormed
    }
}


// --- Step 3: the replacement texts of a subset's internal entities -----------------------------

/// No character of `t` is `c` when every piece of it, in `a`, has none.
proof fn lemma_star_without(a: Lang, t: Seq<u32>, c: u32)
    requires
        forall|u: Seq<u32>, j: int| #![trigger a(u), u[j]] a(u) && 0 <= j < u.len() ==> u[j] != c,
        in_star(a, t),
    ensures
        forall|j: int| 0 <= j < t.len() ==> #[trigger] t[j] != c,
    decreases t.len(),
{
    if t.len() > 0 {
        let i = choose|i: int| 1 <= i <= t.len() && #[trigger] a(t.subrange(0, i)) && in_star(a, t.subrange(i, t.len() as int));
        lemma_star_without(a, t.subrange(i, t.len() as int), c);
        assert forall|j: int| 0 <= j < t.len() implies #[trigger] t[j] != c by {
            if j < i {
                assert(t.subrange(0, i)[j] == t[j]);
            } else {
                assert(t.subrange(i, t.len() as int)[j - i] == t[j]);
            }
        }
    }
}

/// A reference, general or parameter, has no quote in it.
pub proof fn lemma_ref_no_quote(t: Seq<u32>, j: int)
    requires
        p_reference()(t) || p_pe_reference()(t),
        0 <= j < t.len(),
    ensures
        t[j] != 0x22,
        t[j] != 0x27,
{
    reveal_strlit("&");
    reveal_strlit("%");
    reveal_strlit("&#");
    reveal_strlit("&#x");
    reveal_strlit(";");
    assert(str("&") =~= seq![0x26u32]);
    assert(str("%") =~= seq![0x25u32]);
    assert(str("&#") =~= seq![0x26u32, 0x23]);
    assert(str("&#x") =~= seq![0x26u32, 0x23, 0x78]);
    assert(str(";") =~= seq![0x3Bu32]);
    if p_entity_ref()(t) || p_pe_reference()(t) {
        let o = if p_entity_ref()(t) { str("&") } else { str("%") };
        crate::interp::grammar::lemma_delimited(o, p_name_grammar(), str(";"), t);
        let name = t.subrange(1, t.len() - 1);
        lemma_name_grammar(name);
        if j == 0 {
            assert(t.subrange(0, 1)[0] == t[0]);
        } else if j == t.len() - 1 {
            assert(t.subrange(t.len() - 1, t.len() as int)[0] == t[j]);
        } else {
            assert(name[j - 1] == t[j]);
            if j > 1 {
                assert(p_name_char(name[j - 1]));
            }
        }
    } else {
        assert(p_char_ref()(t));
        crate::interp::grammar::lemma_delimited(str("&#"), plus(class(digit())), str(";"), t);
        crate::interp::grammar::lemma_delimited(str("&#x"), plus(class(hex_digit())), str(";"), t);
        if t.len() >= 3 && t.subrange(0, 3) == str("&#x") && plus(class(hex_digit()))(t.subrange(3, t.len() - 1)) {
            let ds = t.subrange(3, t.len() - 1);
            lemma_plus_class(hex_digit(), ds);
            if j < 3 {
                assert(t.subrange(0, 3)[j] == t[j]);
            } else if j == t.len() - 1 {
                assert(t.subrange(t.len() - 1, t.len() as int)[0] == t[j]);
            } else {
                assert(ds[j - 3] == t[j]);
            }
        } else {
            let ds = t.subrange(2, t.len() - 1);
            lemma_plus_class(digit(), ds);
            if j < 2 {
                assert(t.subrange(0, 2)[j] == t[j]);
            } else if j == t.len() - 1 {
                assert(t.subrange(t.len() - 1, t.len() as int)[0] == t[j]);
            } else {
                assert(ds[j - 2] == t[j]);
            }
        }
    }
}

/// An [9] `EntityValue` is a quote, then text without that quote, then the quote again.
pub proof fn lemma_ev_shape(v: Seq<u32>)
    requires
        p_entity_value()(v),
    ensures
        v.len() >= 2,
        v[0] == 0x22 || v[0] == 0x27,
        v[v.len() - 1] == v[0],
        forall|j: int| 0 < j < v.len() - 1 ==> #[trigger] v[j] != v[0],
{
    reveal_strlit("\"");
    reveal_strlit("'");
    assert(str("\"") =~= seq![0x22u32]);
    assert(str("'") =~= seq![0x27u32]);
    let dq = alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference()));
    let sq = alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference()));
    crate::interp::grammar::lemma_delimited(str("\""), star(dq), str("\""), v);
    crate::interp::grammar::lemma_delimited(str("'"), star(sq), str("'"), v);
    assert(v.subrange(0, 1)[0] == v[0]);
    assert(v.subrange(v.len() - 1, v.len() as int)[0] == v[v.len() - 1]);
    let inner = v.subrange(1, v.len() - 1);
    let c = v[0];
    assert forall|u: Seq<u32>, j: int| #![trigger dq(u), u[j]] dq(u) && 0 <= j < u.len() implies u[j] != 0x22 by {
        if !class(entity_value_char_dquote())(u) {
            lemma_ref_no_quote(u, j);
        }
    }
    assert forall|u: Seq<u32>, j: int| #![trigger sq(u), u[j]] sq(u) && 0 <= j < u.len() implies u[j] != 0x27 by {
        if !class(entity_value_char_squote())(u) {
            lemma_ref_no_quote(u, j);
        }
    }
    if c == 0x22 {
        lemma_star_without(dq, inner, 0x22);
    } else {
        lemma_star_without(sq, inner, 0x27);
    }
    assert forall|j: int| 0 < j < v.len() - 1 implies #[trigger] v[j] != v[0] by {
        assert(inner[j - 1] == v[j]);
    }
}

/// `a(x[lo..mid])` and `b(x[mid..hi])` give `cat(a, b)(x[lo..hi])`.
pub proof fn lemma_cat_in(a: Lang, b: Lang, x: Seq<u32>, lo: int, mid: int, hi: int)
    requires
        0 <= lo <= mid <= hi <= x.len(),
        a(x.subrange(lo, mid)),
        b(x.subrange(mid, hi)),
    ensures
        cat(a, b)(x.subrange(lo, hi)),
{
    let y = x.subrange(lo, hi);
    assert(y.subrange(0, mid - lo) =~= x.subrange(lo, mid));
    assert(y.subrange(mid - lo, y.len() as int) =~= x.subrange(mid, hi));
}

/// The positions of a `GEDecl` that starts at `i`: white space up to `o2`, a name of length
/// `nlen`, white space up to `vs`, and an internal entity's value from its quote at `vs` to the
/// next one, ending at `ve`.
spec fn gdd_positions(x: Seq<u32>, i: int, nlen: int, o2: int, vs: int, ve: int) -> bool {
    &&& i + 8 < o2
    &&& forall|j: int| i + 8 <= j < o2 ==> space()(#[trigger] x[j])
    &&& !space()(x[o2])
    &&& o2 + nlen < vs
    &&& forall|j: int| o2 + nlen <= j < vs ==> space()(#[trigger] x[j])
    &&& !space()(x[vs])
    &&& vs + 2 <= ve <= x.len()
    &&& x[ve - 1] == x[vs]
    &&& forall|j: int| vs < j < ve - 1 ==> #[trigger] x[j] != x[vs]
}

/// Where the `EntityDef` of a `GEDecl` named `n` that starts at `i` sits: after the white
/// space after `n`, from a quote to the next one (for an internal entity), at positions the
/// scanner finds. Any other `EntityDef` there gives a `GEDecl` too.
proof fn lemma_gdd_extent(x: Seq<u32>, i: int, n: Seq<u32>, d1: Lang, tl: Lang) -> (res: (int, int, int))
    requires
        0 <= i <= x.len(),
        p_name_grammar()(n),
        forall|t: Seq<u32>| #[trigger] d1(t) ==> p_entity_value()(t),
        cat(ge_decl_def(n, d1), tl)(x.subrange(i, x.len() as int)),
    ensures
        ({
            let (o2, vs, ve) = res;
            &&& gdd_positions(x, i, n.len() as int, o2, vs, ve)
            &&& x.subrange(o2, o2 + n.len()) == n
            &&& d1(x.subrange(vs, ve))
            &&& p_entity_value()(x.subrange(vs, ve))
            &&& forall|d2: Lang| #[trigger] entity_def_and(d2)(x.subrange(vs, ve)) ==> cat(ge_decl_def(n, d2), tl)(
                x.subrange(i, x.len() as int),
            )
        }),
{
    reveal_strlit("<!ENTITY");
    assert(str("<!ENTITY").len() == 8);
    let len = x.len() as int;
    let r5 = cat(opt(p_s()), lit(str(">")));
    let e = lemma_mid(ge_decl_def(n, d1), tl, x, i, len);
    let o1 = lemma_mid(lit(str("<!ENTITY")), cat(p_s(), cat(lit(n), cat(p_s(), cat(entity_def_and(d1), r5)))), x, i, e);
    assert(x.subrange(i, o1).len() == 8);
    let o2 = lemma_mid(p_s(), cat(lit(n), cat(p_s(), cat(entity_def_and(d1), r5))), x, o1, e);
    let o3 = lemma_mid(lit(n), cat(p_s(), cat(entity_def_and(d1), r5)), x, o2, e);
    assert(x.subrange(o2, o3).len() == n.len());
    let o4 = lemma_mid(p_s(), cat(entity_def_and(d1), r5), x, o3, e);
    let o5 = lemma_mid(entity_def_and(d1), r5, x, o4, e);
    let v = x.subrange(o4, o5);
    lemma_plus_class(space(), x.subrange(o1, o2));
    lemma_plus_class(space(), x.subrange(o3, o4));
    assert forall|j: int| i + 8 <= j < o2 implies space()(#[trigger] x[j]) by {
        assert(x.subrange(o1, o2)[j - o1] == x[j]);
    }
    assert forall|j: int| o3 <= j < o4 implies space()(#[trigger] x[j]) by {
        assert(x.subrange(o3, o4)[j - o3] == x[j]);
    }
    lemma_name_grammar(n);
    assert(x.subrange(o2, o3)[0] == x[o2]);
    assert(d1(v));
    lemma_ev_shape(v);
    assert(v[0] == x[o4]);
    assert(v[v.len() - 1] == x[o5 - 1]);
    assert forall|j: int| o4 < j < o5 - 1 implies #[trigger] x[j] != x[o4] by {
        assert(v[j - o4] == x[j]);
    }
    assert forall|d2: Lang| #[trigger] entity_def_and(d2)(x.subrange(o4, o5)) implies cat(ge_decl_def(n, d2), tl)(x.subrange(i, len)) by {
        lemma_cat_in(entity_def_and(d2), r5, x, o4, o5, e);
        lemma_cat_in(p_s(), cat(entity_def_and(d2), r5), x, o3, o4, e);
        lemma_cat_in(lit(n), cat(p_s(), cat(entity_def_and(d2), r5)), x, o2, o3, e);
        lemma_cat_in(p_s(), cat(lit(n), cat(p_s(), cat(entity_def_and(d2), r5))), x, o1, o2, e);
        lemma_cat_in(lit(str("<!ENTITY")), cat(p_s(), cat(lit(n), cat(p_s(), cat(entity_def_and(d2), r5)))), x, i, o1, e);
        lemma_cat_in(ge_decl_def(n, d2), tl, x, i, e, len);
    }
    (o2, o4, o5)
}

/// `ge_decl_def` is monotone in its `EntityDef`.
proof fn lemma_gdd_mono(t: Seq<u32>, n: Seq<u32>, d1: Lang, d2: Lang)
    requires
        forall|u: Seq<u32>| #[trigger] d1(u) ==> d2(u),
        ge_decl_def(n, d1)(t),
    ensures
        ge_decl_def(n, d2)(t),
{
    let r4 = cat(opt(p_s()), lit(str(">")));
    lemma_inside_refl(t, r4);
    lemma_inside_refl(t, p_s());
    lemma_inside_refl(t, lit(n));
    lemma_inside_refl(t, lit(str("<!ENTITY")));
    assert(inside(t, entity_def_and(d1), entity_def_and(d2)));
    lemma_inside_cat(t, entity_def_and(d1), r4, entity_def_and(d2), r4);
    lemma_inside_cat(t, p_s(), cat(entity_def_and(d1), r4), p_s(), cat(entity_def_and(d2), r4));
    lemma_inside_cat(t, lit(n), cat(p_s(), cat(entity_def_and(d1), r4)), lit(n), cat(p_s(), cat(entity_def_and(d2), r4)));
    lemma_inside_cat(
        t,
        p_s(),
        cat(lit(n), cat(p_s(), cat(entity_def_and(d1), r4))),
        p_s(),
        cat(lit(n), cat(p_s(), cat(entity_def_and(d2), r4))),
    );
    lemma_inside_cat(
        t,
        lit(str("<!ENTITY")),
        cat(p_s(), cat(lit(n), cat(p_s(), cat(entity_def_and(d1), r4)))),
        lit(str("<!ENTITY")),
        cat(p_s(), cat(lit(n), cat(p_s(), cat(entity_def_and(d2), r4)))),
    );
    assert(t.subrange(0, t.len() as int) =~= t);
}

/// The `EntityDef` languages of `rt_of`: an entity value with replacement text `r`.
spec fn def_rt(r: Seq<u32>) -> Lang {
    |t: Seq<u32>| replacement_text(t, r)
}

/// A binding declaration of `m` at `i` with an `EntityDef` in `d1` is one with an `EntityDef` in
/// any larger `d2`.
proof fn lemma_binds_at_mono(x: Seq<u32>, i: int, m: Seq<u32>, d1: Lang, d2: Lang)
    requires
        forall|u: Seq<u32>| #[trigger] d1(u) ==> d2(u),
        binds_at(x, i, m, d1),
    ensures
        binds_at(x, i, m, d2),
{
    reveal(binds_at);
    let len = x.len() as int;
    let k = lemma_mid(ge_decl_def(m, d1), p_int_subset(), x, i, len);
    lemma_gdd_mono(x.subrange(i, k), m, d1, d2);
    lemma_cat_in(ge_decl_def(m, d2), p_int_subset(), x, i, k, len);
}

/// Executable: the first position at or after `from` holding `c`, or the end.
pub fn find_char(s: &[u32], from: usize, c: u32) -> (r: usize)
    requires
        from <= s@.len(),
    ensures
        from <= r <= s@.len(),
        forall|j: int| from <= j < r ==> #[trigger] s@[j] != c,
        r < s@.len() ==> s@[r as int] == c,
{
    let mut r = from;
    while r < s.len() && s[r] != c
        invariant
            from <= r <= s@.len(),
            forall|j: int| from <= j < r ==> #[trigger] s@[j] != c,
        decreases s@.len() - r,
    {
        r += 1;
    }
    r
}

/// Executable: the value's positions in a `GEDecl` at `i` whose name has length `nlen`.
fn ev_extent(x: &[u32], i: usize, nlen: usize, Ghost(o2): Ghost<int>, Ghost(vs): Ghost<int>, Ghost(ve): Ghost<int>) -> (r: (usize, usize))
    requires
        gdd_positions(x@, i as int, nlen as int, o2, vs, ve),
    ensures
        r.0 == vs,
        r.1 == ve,
{
    let _xl = x.len();
    assert(i + 8 < _xl);
    let p = space_run(x, i + 8);
    proof {
        if p < o2 {
            assert(!space()(x@[p as int]));
        }
        if p > o2 {
            assert(space()(x@[o2]));
        }
        assert(p == o2);
    }
    assert(p + nlen < _xl);
    let a = space_run(x, p + nlen);
    proof {
        if a < vs {
            assert(!space()(x@[a as int]));
        }
        if a > vs {
            assert(space()(x@[vs]));
        }
        assert(a == vs);
    }
    assert(a + 1 < _xl);
    let b = find_char(x, a + 1, x[a]) + 1;
    (a, b)
}

/// Two position sets of the same `GEDecl` agree.
proof fn lemma_gdd_positions_unique(x: Seq<u32>, i: int, nlen: int, o2: int, vs: int, ve: int, p2: int, vs2: int, ve2: int)
    requires
        gdd_positions(x, i, nlen, o2, vs, ve),
        gdd_positions(x, i, nlen, p2, vs2, ve2),
    ensures
        o2 == p2,
        vs == vs2,
        ve == ve2,
{
    if p2 < o2 {
        assert(!space()(x[p2]));
    }
    if p2 > o2 {
        assert(space()(x[o2]));
    }
    if vs2 < vs {
        assert(!space()(x[vs2]));
    }
    if vs2 > vs {
        assert(space()(x[vs]));
    }
    if ve2 < ve {
        assert(x[ve2 - 1] != x[vs]);
    }
    if ve2 > ve {
        assert(x[ve - 1] != x[vs2]);
    }
}

/// Executable: the binding declaration at `i`, if it binds a name to an internal entity: the
/// name and its replacement text.
fn entity_at(x: &[u32], t: &SubsetTab, i: usize) -> (res: Option<(Vec<u32>, Vec<u32>)>)
    requires
        tab_ok(x@, *t),
        i <= x@.len(),
    ensures
        res.is_some() ==> binds_at(x@, i as int, res.unwrap().0@, def_rt(res.unwrap().1@)),
        forall|m: Seq<u32>, r: Seq<u32>| #[trigger] binds_at(x@, i as int, m, def_rt(r)) ==> res.is_some() && res.unwrap().0@ == m
            && res.unwrap().1@ == r,
{
    let _tl = t.tl.len();
    let here = binds_here(x, t, i, &w_entity_value, Ghost(p_entity_value()));
    if !here {
        proof {
            assert forall|m: Seq<u32>, r: Seq<u32>| #[trigger] binds_at(x@, i as int, m, def_rt(r)) implies false by {
                assert(forall|u: Seq<u32>| #[trigger] def_rt(r)(u) ==> p_entity_value()(u));
                lemma_binds_at_mono(x@, i as int, m, def_rt(r), p_entity_value());
            }
        }
        return None;
    }
    let n = t.nm[i].as_slice();
    let ghost len = x@.len() as int;
    proof {
        lemma_binds_at_tab(x@, *t, i as int, n@, p_entity_value());
        reveal(binds_at);
        assert(p_name_grammar()(n@));
        assert(int_subset_without_ge(n@)(x@.subrange(0, i as int)));
        assert(cat(ge_decl_def(n@, p_entity_value()), p_int_subset())(x@.subrange(i as int, len)));
        assert(forall|u: Seq<u32>| #[trigger] entity_def_and(p_entity_value())(u) ==> p_entity_value()(u));
        assert(ge_decl_def(n@, p_entity_value()) == ge_decl_def(n@, entity_def_and(p_entity_value())) || true);
    }
    let ghost ext = lemma_gdd_extent(x@, i as int, n@, p_entity_value(), p_int_subset());
    let (vs, ve) = ev_extent(x, i, n.len(), Ghost(ext.0), Ghost(ext.1), Ghost(ext.2));
    let v = slice_subrange(x, vs, ve);
    let res = match replacement_text_of(v) {
        Some(r) => {
            proof {
                let (o2, ovs, ove) = ext;
                assert(v@ == x@.subrange(ovs, ove));
                assert(entity_def_and(def_rt(r@))(v@));
                assert(cat(ge_decl_def(n@, def_rt(r@)), p_int_subset())(x@.subrange(i as int, len)));
                reveal(binds_at);
                assert(binds_at(x@, i as int, n@, def_rt(r@)));
            }
            Some((copy_slice(n), r))
        },
        None => None,
    };
    proof {
        assert forall|m: Seq<u32>, r: Seq<u32>| #[trigger] binds_at(x@, i as int, m, def_rt(r)) implies res.is_some() && res.unwrap().0@ == m
            && res.unwrap().1@ == r by {
            let _k = lemma_binds_at_tab(x@, *t, i as int, m, def_rt(r));
            assert(forall|u: Seq<u32>| #[trigger] def_rt(r)(u) ==> p_entity_value()(u));
            let e2 = lemma_gdd_extent(x@, i as int, m, def_rt(r), p_int_subset());
            lemma_gdd_positions_unique(x@, i as int, n@.len() as int, ext.0, ext.1, ext.2, e2.0, e2.1, e2.2);
            assert(def_rt(r)(v@));
        }
    }
    res
}

/// Executable: the names the internal subset `x` binds to an internal entity, each with its
/// replacement text (`rt_of`): one pair per binding declaration of an internal entity that has
/// a replacement text.
pub fn internal_entities_of(x: &[u32]) -> (res: (Vec<Vec<u32>>, Vec<Vec<u32>>))
    ensures
        res.0@.len() == res.1@.len(),
        forall|n: Seq<u32>, r: Seq<u32>|
            #[trigger] rt_of(x@, n, r) <==> exists|k: int| 0 <= k < res.0@.len() && res.0@[k]@ == n && res.1@[k]@ == r,
{
    let tcp = cp_wtable(x);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == x@,
            k2 <= _s2@.len(),
            tcp@.len() == x@.len() + 1,
            forall|k: int| 0 <= k <= x@.len() ==> (#[trigger] tcp@[k]).wf() && is_ends(x@, k, p_cp(), tcp@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { tcp[k2].copy() };
    assert forall|k2: usize| k2 <= x@.len() implies #[trigger] cp.requires((x, k2)) by {}
    let t = subset_tab(x, &cp);
    let mut names: Vec<Vec<u32>> = Vec::new();
    let mut rts: Vec<Vec<u32>> = Vec::new();
    let ghost mut poss: Seq<int> = Seq::empty();
    let mut i: usize = 0;
    while i < t.tl.len()
        invariant
            tab_ok(x@, t),
            i <= x@.len() + 1,
            names@.len() == rts@.len(),
            poss.len() == names@.len(),
            forall|k: int| 0 <= k < names@.len() ==> #[trigger] binds_at(x@, poss[k], names@[k]@, def_rt(rts@[k]@)),
            forall|i2: int, m: Seq<u32>, r: Seq<u32>|
                0 <= i2 < i && #[trigger] binds_at(x@, i2, m, def_rt(r)) ==> exists|k: int|
                    0 <= k < names@.len() && names@[k]@ == m && rts@[k]@ == r,
        decreases t.tl@.len() - i,
    {
        let ghost names0 = names@;
        let ghost rts0 = rts@;
        let ghost poss0 = poss;
        let e = entity_at(x, &t, i);
        if let Some((n, r)) = e {
            proof {
                assert(binds_at(x@, i as int, n@, def_rt(r@)));
            }
            names.push(n);
            rts.push(r);
            proof {
                poss = poss.push(i as int);
                assert forall|k: int| 0 <= k < names@.len() implies #[trigger] binds_at(x@, poss[k], names@[k]@, def_rt(rts@[k]@)) by {
                    if k < names0.len() {
                        assert(names@[k] == names0[k] && rts@[k] == rts0[k] && poss[k] == poss0[k]);
                    }
                }
            }
        }
        proof {
            assert forall|i2: int, m: Seq<u32>, r: Seq<u32>| 0 <= i2 < i + 1 && #[trigger] binds_at(x@, i2, m, def_rt(r)) implies exists|k: int|
                0 <= k < names@.len() && names@[k]@ == m && rts@[k]@ == r by {
                if i2 < i {
                    let k = choose|k: int| 0 <= k < names0.len() && names0[k]@ == m && rts0[k]@ == r;
                    assert(names@[k] == names0[k] && rts@[k] == rts0[k]);
                } else {
                    assert(names@[names@.len() - 1]@ == m && rts@[rts@.len() - 1]@ == r);
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|n: Seq<u32>, r: Seq<u32>| #[trigger] rt_of(x@, n, r) <==> exists|k: int|
            0 <= k < names@.len() && names@[k]@ == n && rts@[k]@ == r by {
            lemma_binds_at(x@, n, def_rt(r));
            reveal(binds_op);
            assert(rt_of(x@, n, r) == ge_binds(x@, n, def_rt(r)));
            if rt_of(x@, n, r) {
                let i2 = choose|i2: int| #[trigger] binds_at(x@, i2, n, def_rt(r));
                let _k = lemma_binds_at_tab(x@, t, i2, n, def_rt(r));
            }
            if exists|k: int| 0 <= k < names@.len() && names@[k]@ == n && rts@[k]@ == r {
                let k = choose|k: int| 0 <= k < names@.len() && names@[k]@ == n && rts@[k]@ == r;
                assert(binds_at(x@, poss[k], names@[k]@, def_rt(rts@[k]@)));
            }
        }
    }
    (names, rts)
}

// --- Step 3: the constraints on the entities a document references --------------------------
//
// The reference graph of one split of the document is `interp::refgraph`. Here every split is
// found: each candidate internal subset (empty, or at a `subset_at` position), each end of its
// prolog, each element there followed by `Misc*`.

/// The step-3 constraint `w` (`refgraph::node_ok`) as the spec states it.
#[verifier::opaque]
pub open spec fn constraint(w: int) -> Lang {
    if w == 0 {
        wfc_no_recursion()
    } else if w == 1 {
        entities_legal_characters()
    } else if w == 2 {
        entities_content()
    } else if w == 3 {
        entities_att_no_lt()
    } else if w == 4 {
        entities_att_text()
    } else if w == 5 {
        entities_declared()
    } else if w == 6 {
        entities_parsed()
    } else if w == 7 {
        entities_att_no_external()
    } else {
        |s: Seq<u32>| !dtd_fails_u(s, dtd_rule(w))
    }
}

/// The reading of the internal subset of `s` without a budget fails with `rule` (decision
/// 0007): what `spec_expansion_result` checked before decision 0008, kept for constraints 8 to
/// 10 of the search. Where the budgeted reading succeeds, this one does too
/// (`interp::params::lemma_dtd_read_b`).
pub open spec fn dtd_fails_u(s: Seq<u32>, rule: Rule) -> bool {
    exists|x0: Seq<u32>, i: int, j: int|
        #[trigger] doc_split_raw(s, x0, i, j) && p_element()(s.subrange(i, j)) && dtd_read(doc_standalone(s), x0) == Read::Fail(rule)
}

/// The rule of a failed reading of the internal subset that constraint `w` (8 to 10) excludes,
/// in the order of `spec_expansion_result` (ledger 0015).
pub open spec fn dtd_rule(w: int) -> Rule {
    if w == 8 {
        Rule::WfcEntityDeclared
    } else if w == 9 {
        Rule::WfcNoRecursion
    } else {
        Rule::WfcPeBetweenDeclarations
    }
}

/// The constraint `w` holds at every reference the document `s` reaches, in the DTD as read
/// `x` (`doc_split`). Entity Declared (5) is not stated this way (`lemma_reach_ok`).
#[verifier::opaque]
pub open spec fn reach_ok(w: int, s: Seq<u32>) -> bool {
    forall|x: Seq<u32>, a: bool, n: Seq<u32>| #[trigger] reachable(s, x, a, n) ==> node_ok(w, x, x, a, n)
}

/// Legal Character in the entity values of `x` itself (ledger 0011) and of the DTD as read
/// (ledger 0015), in every split of `s` with the internal subset `x`.
pub open spec fn x_legal_values(s: Seq<u32>, x: Seq<u32>) -> bool {
    forall|i: int, j: int|
        #[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) ==> int_subset_legal_chars()(x) && int_subset_legal_chars()(
            dtd_text(s, x),
        )
}

/// Legal Character on the character references of the document element, in every split of `s`
/// with the internal subset `x` (decision 0010).
pub open spec fn x_elem_legal(s: Seq<u32>, x: Seq<u32>) -> bool {
    forall|i: int, j: int, cs: Seq<RefT>|
        #[trigger] doc_split_raw(s, x, i, j) && #[trigger] element_char_refs()(s.subrange(i, j), cs) ==> cs_legal(cs)
}

/// The constraint `w` holds for every split of `s` with the internal subset `x`. Constraint 1,
/// Legal Character, is also about the entity values of `x` itself (ledger 0011) and of the DTD
/// as read (ledger 0015), and about the document element's character references (decision
/// 0010).
#[verifier::opaque]
pub open spec fn x_ok(w: int, s: Seq<u32>, x: Seq<u32>) -> bool {
    if w >= 8 {
        forall|i: int, j: int|
            #[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) ==> dtd_read(doc_standalone(s), x) != Read::Fail(dtd_rule(w))
    } else if w == 1 {
        x_legal_values(s, x) && x_elem_legal(s, x) && x_refs_ok(w, s, x) && x_dflt_ok(w, s, x)
    } else {
        x_refs_ok(w, s, x) && x_dflt_ok(w, s, x)
    }
}

/// The constraint `w` holds at the references reached in every split of `s` with the internal
/// subset `x`, whose DTD as read binds them; Entity Declared (5) only in the splits whose prolog
/// is `prolog_declaring(x)`, with the declarations of `x` itself.
#[verifier::opaque]
pub open spec fn x_refs_ok(w: int, s: Seq<u32>, x: Seq<u32>) -> bool {
    forall|i: int, j: int, ns: Seq<RefT>|
        #[trigger] doc_split_raw(s, x, i, j) && #[trigger] element_refs()(s.subrange(i, j), ns) ==> split_ok_where(
            w,
            gtext(w, s, x),
            x,
            ns,
            prolog_declaring(x)(s.subrange(0, i)),
        )
}

/// The text whose replacement texts the constraint `w` follows from a default root `r`
/// (decision 0009): the internal subset's own declarations before it for Entity Declared
/// (`default_reachable_declaring`), else the DTD as read before it (`default_reachable`).
pub open spec fn gdef(w: int, r: DefaultRoot) -> Seq<u32> {
    if w == 5 {
        r.1
    } else {
        r.0
    }
}

/// The constraint `w` holds at the references reached from every default value of the DTD as
/// read from `x` (`dtd_roots`), in every split of `s` with the internal subset `x`; Entity
/// Declared (5) only for the subset's own declarations, in the splits whose prolog is
/// `prolog_declaring(x)` (decision 0009).
#[verifier::opaque]
pub open spec fn x_dflt_ok(w: int, s: Seq<u32>, x: Seq<u32>) -> bool {
    forall|i: int, j: int, k: int, ns: Seq<RefT>|
        #[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) && 0 <= k < dtd_roots(doc_standalone(s), x).len()
            && #[trigger] attlist_default_refs()(dtd_roots(doc_standalone(s), x)[k].3, ns) ==> split_ok_where(
            w,
            gdef(w, dtd_roots(doc_standalone(s), x)[k]),
            gdef(w, dtd_roots(doc_standalone(s), x)[k]),
            ns,
            prolog_declaring(x)(s.subrange(0, i)) && dtd_roots(doc_standalone(s), x)[k].2,
        )
}

/// From the constraint at every reachable reference to the default roots of one subset.
proof fn lemma_dflt_from(w: int, s: Seq<u32>, x: Seq<u32>)
    requires
        w != 5,
        reach_ok(w, s),
    ensures
        x_dflt_ok(w, s, x),
{
    hide(doc_split_raw);
    hide(dtd_roots);
    reveal(x_dflt_ok);
    reveal(reach_ok);
    let sa = doc_standalone(s);
    assert forall|i: int, j: int, k: int, ns: Seq<RefT>|
        #[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) && 0 <= k < dtd_roots(sa, x).len()
            && #[trigger] attlist_default_refs()(dtd_roots(sa, x)[k].3, ns) implies split_ok_where(
        w,
        gdef(w, dtd_roots(sa, x)[k]),
        gdef(w, dtd_roots(sa, x)[k]),
        ns,
        prolog_declaring(x)(s.subrange(0, i)) && dtd_roots(sa, x)[k].2,
    ) by {
        let y = dtd_roots(sa, x)[k].0;
        assert forall|a: bool, n: Seq<u32>| #[trigger] from_roots(y, ns, a, n) implies node_ok(w, y, y, a, n) by {
            let kk = choose|kk: int| 0 <= kk < ns.len() && (ns[kk] == (a, n) || exists|p: nat| #[trigger] ref_path(y, ns[kk].0, ns[kk].1, a, n, p));
            assert(ns[kk] == ns[kk]);
            assert(default_reachable(s, y, a, n));
            assert(reachable(s, y, a, n));
        }
    }
}

/// From the default roots of every subset to the constraint at a reference reached from one.
proof fn lemma_dflt_to(w: int, s: Seq<u32>, y: Seq<u32>, a: bool, n: Seq<u32>)
    requires
        w != 5,
        forall|x: Seq<u32>| #[trigger] x_dflt_ok(w, s, x),
        default_reachable(s, y, a, n),
    ensures
        node_ok(w, y, y, a, n),
{
    hide(doc_split_raw);
    hide(dtd_roots);
    reveal(x_dflt_ok);
    let sa = doc_standalone(s);
    let (x0, i, j, k, ns, kk) = choose|x0: Seq<u32>, i: int, j: int, k: int, ns: Seq<RefT>, kk: int|
        #![trigger doc_split_raw(s, x0, i, j), dtd_roots(doc_standalone(s), x0)[k], attlist_default_refs()(dtd_roots(doc_standalone(s), x0)[k].3, ns), ns[kk]]
        doc_split_raw(s, x0, i, j) && p_element()(s.subrange(i, j)) && 0 <= k < dtd_roots(doc_standalone(s), x0).len() && y == dtd_roots(
            doc_standalone(s),
            x0,
        )[k].0 && attlist_default_refs()(dtd_roots(doc_standalone(s), x0)[k].3, ns) && 0 <= kk < ns.len() && (ns[kk] == (a, n)
            || exists|p: nat| ref_path(y, ns[kk].0, ns[kk].1, a, n, p));
    assert(x_dflt_ok(w, s, x0));
    assert(split_ok(w, y, y, ns));
    if ns[kk] != (a, n) {
        let p = choose|p: nat| ref_path(y, ns[kk].0, ns[kk].1, a, n, p);
        assert(ref_path(y, ns[kk].0, ns[kk].1, a, n, p));
    }
    assert(from_roots(y, ns, a, n));
}

/// Entity Declared at the default roots of one subset, from the constraint.
proof fn lemma_dflt_declared_from(s: Seq<u32>, x: Seq<u32>)
    requires
        entities_declared()(s),
    ensures
        x_dflt_ok(5, s, x),
{
    hide(doc_split_raw);
    hide(dtd_roots);
    hide(prolog_declaring);
    hide(declared_names);
    reveal(x_dflt_ok);
    let sa = doc_standalone(s);
    assert forall|i: int, j: int, k: int, ns: Seq<RefT>|
        #[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) && 0 <= k < dtd_roots(sa, x).len()
            && #[trigger] attlist_default_refs()(dtd_roots(sa, x)[k].3, ns) implies split_ok_where(
        5,
        gdef(5, dtd_roots(sa, x)[k]),
        gdef(5, dtd_roots(sa, x)[k]),
        ns,
        prolog_declaring(x)(s.subrange(0, i)) && dtd_roots(sa, x)[k].2,
    ) by {
        if prolog_declaring(x)(s.subrange(0, i)) && dtd_roots(sa, x)[k].2 {
            let y = dtd_roots(sa, x)[k].1;
            assert forall|a: bool, n: Seq<u32>| #[trigger] from_roots(y, ns, a, n) implies node_ok(5, y, y, a, n) by {
                let kk = choose|kk: int| 0 <= kk < ns.len() && (ns[kk] == (a, n) || exists|p: nat| #[trigger] ref_path(y, ns[kk].0, ns[kk].1, a, n, p));
                assert(ns[kk] == ns[kk]);
                assert(default_reachable_declaring(s, y, a, n));
                assert(reachable_declaring(s, y, a, n));
            }
        }
    }
}

/// Entity Declared at a reference reached from a default root, from the default roots of every
/// subset.
proof fn lemma_dflt_declared_to(s: Seq<u32>, y: Seq<u32>, a: bool, n: Seq<u32>)
    requires
        forall|x: Seq<u32>| #[trigger] x_dflt_ok(5, s, x),
        default_reachable_declaring(s, y, a, n),
    ensures
        declared_names(y)(n),
{
    hide(doc_split_raw);
    hide(dtd_roots);
    hide(prolog_declaring);
    hide(declared_names);
    reveal(x_dflt_ok);
    let (x0, i, j, k, ns, kk) = choose|x0: Seq<u32>, i: int, j: int, k: int, ns: Seq<RefT>, kk: int|
        #![trigger doc_split_raw(s, x0, i, j), dtd_roots(doc_standalone(s), x0)[k], attlist_default_refs()(dtd_roots(doc_standalone(s), x0)[k].3, ns), ns[kk]]
        doc_split_raw(s, x0, i, j) && p_element()(s.subrange(i, j)) && prolog_declaring(x0)(s.subrange(0, i)) && 0 <= k < dtd_roots(
            doc_standalone(s),
            x0,
        ).len() && dtd_roots(doc_standalone(s), x0)[k].2 && y == dtd_roots(doc_standalone(s), x0)[k].1 && attlist_default_refs()(
            dtd_roots(doc_standalone(s), x0)[k].3,
            ns,
        ) && 0 <= kk < ns.len() && (ns[kk] == (a, n) || exists|p: nat| ref_path(y, ns[kk].0, ns[kk].1, a, n, p));
    assert(x_dflt_ok(5, s, x0));
    assert(split_ok(5, y, y, ns));
    if ns[kk] != (a, n) {
        let p = choose|p: nat| ref_path(y, ns[kk].0, ns[kk].1, a, n, p);
        assert(ref_path(y, ns[kk].0, ns[kk].1, a, n, p));
    }
    assert(from_roots(y, ns, a, n));
    assert(node_ok(5, y, y, a, n));
}

/// The text whose replacement texts the constraint `w` follows from the internal subset `x`:
/// the subset itself for Entity Declared (`reachable_declaring`), else the DTD as read.
pub open spec fn gtext(w: int, s: Seq<u32>, x: Seq<u32>) -> Seq<u32> {
    if w == 5 {
        x
    } else {
        dtd_text(s, x)
    }
}

/// Outside Entity Declared, a node's constraint does not depend on the declarations' source.
proof fn lemma_node_ok_y(w: int, x: Seq<u32>, y1: Seq<u32>, y2: Seq<u32>, a: bool, n: Seq<u32>)
    requires
        w != 5,
    ensures
        node_ok(w, x, y1, a, n) == node_ok(w, x, y2, a, n),
{
}

proof fn lemma_reach_ok(w: int, s: Seq<u32>)
    requires
        0 <= w < 8,
        w != 1,
        w != 5,
    ensures
        constraint(w)(s) <==> reach_ok(w, s),
{
    reveal(constraint);
    reveal(reach_ok);
    if w == 0 {
        if constraint(w)(s) {
            assert forall|x: Seq<u32>, a: bool, n: Seq<u32>| #[trigger] reachable(s, x, a, n) implies node_ok(w, x, x, a, n) by {
                assert forall|b: bool, k: nat| !#[trigger] ref_path(x, a, n, b, n, k) by {}
            }
        }
        if reach_ok(w, s) {
            assert forall|x: Seq<u32>, a: bool, n: Seq<u32>, b: bool, k: nat| #[trigger] reachable(s, x, a, n) implies !#[trigger] ref_path(x, a, n, b, n, k) by {
                assert(node_ok(w, x, x, a, n));
            }
        }
    } else if w == 2 {
        if constraint(w)(s) {
            assert forall|x: Seq<u32>, a: bool, n: Seq<u32>| #[trigger] reachable(s, x, a, n) implies node_ok(w, x, x, a, n) by {
                if !a {
                    assert forall|r: Seq<u32>| #[trigger] rt_of(x, n, r) implies p_content()(r) by {}
                }
            }
        }
        if reach_ok(w, s) {
            assert forall|x: Seq<u32>, n: Seq<u32>, r: Seq<u32>| #[trigger] reachable(s, x, false, n) && #[trigger] rt_of(x, n, r) implies p_content()(r) by {
                assert(node_ok(w, x, x, false, n));
            }
        }
    } else if w == 3 {
        if constraint(w)(s) {
            assert forall|x: Seq<u32>, a: bool, n: Seq<u32>| #[trigger] reachable(s, x, a, n) implies node_ok(w, x, x, a, n) by {
                if a {
                    assert forall|r: Seq<u32>, k: int| #[trigger] rt_of(x, n, r) && 0 <= k < r.len() implies #[trigger] r[k] != 0x3C by {}
                }
            }
        }
        if reach_ok(w, s) {
            assert forall|x: Seq<u32>, n: Seq<u32>, r: Seq<u32>, k: int|
                #[trigger] reachable(s, x, true, n) && #[trigger] rt_of(x, n, r) && 0 <= k < r.len() implies #[trigger] r[k] != 0x3C by {
                assert(node_ok(w, x, x, true, n));
            }
        }
    } else if w == 6 {
        if constraint(w)(s) {
            assert forall|x: Seq<u32>, a: bool, n: Seq<u32>| #[trigger] reachable(s, x, a, n) implies node_ok(w, x, x, a, n) by {}
        }
        if reach_ok(w, s) {
            assert forall|x: Seq<u32>, a: bool, n: Seq<u32>| #[trigger] reachable(s, x, a, n) implies !ge_binds(x, n, unparsed_def()) by {
                assert(node_ok(w, x, x, a, n));
            }
        }
    } else if w == 7 {
        if constraint(w)(s) {
            assert forall|x: Seq<u32>, a: bool, n: Seq<u32>| #[trigger] reachable(s, x, a, n) implies node_ok(w, x, x, a, n) by {
                if a {
                    assert(!ge_binds(x, n, external_def()));
                }
            }
        }
        if reach_ok(w, s) {
            assert forall|x: Seq<u32>, n: Seq<u32>| #[trigger] reachable(s, x, true, n) implies !ge_binds(x, n, external_def()) by {
                assert(node_ok(w, x, x, true, n));
            }
        }
    } else {
        if constraint(w)(s) {
            assert forall|x: Seq<u32>, a: bool, n: Seq<u32>| #[trigger] reachable(s, x, a, n) implies node_ok(w, x, x, a, n) by {
                if a {
                    assert forall|r: Seq<u32>| #[trigger] rt_of(x, n, r) implies exists|ns: Seq<RefT>| rt_refs(true, r, ns) by {}
                }
            }
        }
        if reach_ok(w, s) {
            assert forall|x: Seq<u32>, n: Seq<u32>, r: Seq<u32>| #[trigger] reachable(s, x, true, n) && #[trigger] rt_of(x, n, r) implies exists|ns: Seq<RefT>| rt_refs(true, r, ns) by {
                assert(node_ok(w, x, x, true, n));
            }
        }
    }
}

proof fn lemma_x_ok_from(w: int, s: Seq<u32>, x: Seq<u32>)
    requires
        w != 5,
        reach_ok(w, s),
    ensures
        x_refs_ok(w, s, x),
{
    reveal(x_refs_ok);
    reveal(reach_ok);
    let d = dtd_text(s, x);
    assert forall|i: int, j: int, ns: Seq<RefT>| #[trigger] doc_split_raw(s, x, i, j) && #[trigger] element_refs()(s.subrange(i, j), ns) implies split_ok(w, d, x, ns) by {
        assert(doc_split(s, d, i, j));
        assert forall|a: bool, n: Seq<u32>| #[trigger] from_roots(d, ns, a, n) implies node_ok(w, d, x, a, n) by {
            let k = choose|k: int| 0 <= k < ns.len() && (ns[k] == (a, n) || exists|kk: nat| #[trigger] ref_path(d, ns[k].0, ns[k].1, a, n, kk));
            assert(ns[k] == ns[k]);
            assert(reachable(s, d, a, n));
            lemma_node_ok_y(w, d, d, x, a, n);
        }
    }
}

proof fn lemma_x_ok_to(w: int, s: Seq<u32>, d: Seq<u32>, a: bool, n: Seq<u32>)
    requires
        w != 5,
        forall|x: Seq<u32>| #[trigger] x_refs_ok(w, s, x),
        forall|x: Seq<u32>| #[trigger] x_dflt_ok(w, s, x),
        reachable(s, d, a, n),
    ensures
        node_ok(w, d, d, a, n),
{
    hide(default_reachable);
    if default_reachable(s, d, a, n) {
        lemma_dflt_to(w, s, d, a, n);
        return;
    }
    reveal(x_refs_ok);
    reveal(reach_ok);
    let (i, j, ns, k) = choose|i: int, j: int, ns: Seq<RefT>, k: int|
        #![trigger doc_split(s, d, i, j), element_refs()(s.subrange(i, j), ns), ns[k]]
        doc_split(s, d, i, j) && element_refs()(s.subrange(i, j), ns) && 0 <= k < ns.len() && (ns[k] == (a, n)
            || exists|kk: nat| ref_path(d, ns[k].0, ns[k].1, a, n, kk));
    let x = choose|x0: Seq<u32>| #[trigger] doc_split_raw(s, x0, i, j) && d == dtd_text(s, x0);
    assert(x_refs_ok(w, s, x));
    assert(split_ok_where(w, d, x, ns, prolog_declaring(x)(s.subrange(0, i))));
    assert(split_ok(w, d, x, ns));
    if ns[k] != (a, n) {
        let kk = choose|kk: nat| ref_path(d, ns[k].0, ns[k].1, a, n, kk);
        assert(ref_path(d, ns[k].0, ns[k].1, a, n, kk));
    }
    assert(from_roots(d, ns, a, n));
    lemma_node_ok_y(w, d, x, d, a, n);
}

proof fn lemma_x_ok(w: int, s: Seq<u32>)
    requires
        w != 5,
    ensures
        reach_ok(w, s) <==> forall|x: Seq<u32>| #[trigger] x_refs_ok(w, s, x) && x_dflt_ok(w, s, x),
{
    reveal(reach_ok);
    if reach_ok(w, s) {
        assert forall|x: Seq<u32>| #[trigger] x_refs_ok(w, s, x) && x_dflt_ok(w, s, x) by {
            lemma_x_ok_from(w, s, x);
            lemma_dflt_from(w, s, x);
        }
    }
    if forall|x: Seq<u32>| #[trigger] x_refs_ok(w, s, x) && x_dflt_ok(w, s, x) {
        assert forall|x: Seq<u32>| #[trigger] x_dflt_ok(w, s, x) by {
            assert(x_refs_ok(w, s, x) && x_dflt_ok(w, s, x));
        }
        assert forall|x: Seq<u32>, a: bool, n: Seq<u32>| #[trigger] reachable(s, x, a, n) implies node_ok(w, x, x, a, n) by {
            lemma_x_ok_to(w, s, x, a, n);
        }
    }
}

proof fn lemma_x_ok_refs(w: int, s: Seq<u32>, x: Seq<u32>)
    requires
        w != 1,
        w < 8,
    ensures
        x_ok(w, s, x) == (x_refs_ok(w, s, x) && x_dflt_ok(w, s, x)),
{
    reveal(x_ok);
}

/// Legal Character at the replacement texts the document reaches (decision 0010): the third
/// conjunct of `entities_legal_characters`.
pub open spec fn legal_reached(s: Seq<u32>) -> bool {
    forall|x: Seq<u32>, a: bool, n: Seq<u32>, r: Seq<u32>, cs: Seq<RefT>, k: int|
        #[trigger] reachable(s, x, a, n) && #[trigger] rt_of(x, n, r) && #[trigger] rt_char_refs(a, r, cs) && 0 <= k < cs.len()
            ==> wfc_legal_character(#[trigger] cs[k].1)
}

/// Legal Character in the entity values of every split.
pub open spec fn legal_values(s: Seq<u32>) -> bool {
    forall|x: Seq<u32>, i: int, j: int|
        #[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) ==> int_subset_legal_chars()(x) && int_subset_legal_chars()(
            dtd_text(s, x),
        )
}

/// Legal Character on the document element's character references, in every split.
pub open spec fn legal_elem(s: Seq<u32>) -> bool {
    forall|x: Seq<u32>, i: int, j: int, cs: Seq<RefT>, k: int|
        #[trigger] doc_split_raw(s, x, i, j) && #[trigger] element_char_refs()(s.subrange(i, j), cs) && 0 <= k < cs.len() ==> wfc_legal_character(
            #[trigger] cs[k].1,
        )
}

/// The three conjuncts of Legal Character.
proof fn lemma_legal_parts(s: Seq<u32>)
    ensures
        entities_legal_characters()(s) == (legal_values(s) && legal_elem(s) && legal_reached(s)),
{
}

/// Legal Character at the replacement texts the document reaches is the constraint 1 at every
/// reachable node.
proof fn lemma_reach_ok_1(s: Seq<u32>)
    ensures
        legal_reached(s) <==> reach_ok(1, s),
{
    reveal(reach_ok);
    if legal_reached(s) {
        assert forall|x: Seq<u32>, a: bool, n: Seq<u32>| #[trigger] reachable(s, x, a, n) implies node_ok(1, x, x, a, n) by {
            assert forall|r: Seq<u32>, cs: Seq<RefT>| #[trigger] rt_of(x, n, r) && #[trigger] rt_char_refs(a, r, cs) implies cs_legal(cs) by {
                assert forall|k: int| 0 <= k < cs.len() implies wfc_legal_character(#[trigger] cs[k].1) by {}
            }
        }
    }
    if reach_ok(1, s) {
        assert forall|x: Seq<u32>, a: bool, n: Seq<u32>, r: Seq<u32>, cs: Seq<RefT>, k: int|
            #[trigger] reachable(s, x, a, n) && #[trigger] rt_of(x, n, r) && #[trigger] rt_char_refs(a, r, cs) && 0 <= k < cs.len() implies wfc_legal_character(
            #[trigger] cs[k].1,
        ) by {
            assert(node_ok(1, x, x, a, n));
            assert(cs_legal(cs));
        }
    }
}

/// Legal Character holds exactly when every internal subset satisfies it.
proof fn lemma_constraint_legal(s: Seq<u32>)
    ensures
        entities_legal_characters()(s) <==> forall|x: Seq<u32>| #[trigger] x_ok(1, s, x),
{
    lemma_legal_parts(s);
    lemma_reach_ok_1(s);
    lemma_x_ok(1, s);
    reveal(x_ok);
    if entities_legal_characters()(s) {
        assert(legal_reached(s));
        assert(reach_ok(1, s));
        assert forall|x: Seq<u32>| #[trigger] x_ok(1, s, x) by {
            lemma_x_ok_from(1, s, x);
            lemma_dflt_from(1, s, x);
            assert(x_refs_ok(1, s, x) && x_dflt_ok(1, s, x));
            assert forall|i: int, j: int| #[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) implies int_subset_legal_chars()(x)
                && int_subset_legal_chars()(dtd_text(s, x)) by {}
            assert forall|i: int, j: int, cs: Seq<RefT>| #[trigger] doc_split_raw(s, x, i, j) && #[trigger] element_char_refs()(s.subrange(i, j), cs) implies cs_legal(
                cs,
            ) by {
                assert forall|k: int| 0 <= k < cs.len() implies wfc_legal_character(#[trigger] cs[k].1) by {}
            }
        }
    }
    if forall|x: Seq<u32>| #[trigger] x_ok(1, s, x) {
        assert forall|x: Seq<u32>, i: int, j: int| #[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) implies int_subset_legal_chars()(x)
            && int_subset_legal_chars()(dtd_text(s, x)) by {
            assert(x_ok(1, s, x));
        }
        assert forall|x: Seq<u32>, i: int, j: int, cs: Seq<RefT>, k: int|
            #[trigger] doc_split_raw(s, x, i, j) && #[trigger] element_char_refs()(s.subrange(i, j), cs) && 0 <= k < cs.len() implies wfc_legal_character(
            #[trigger] cs[k].1,
        ) by {
            assert(x_ok(1, s, x));
            assert(x_elem_legal(s, x));
            assert(cs_legal(cs));
        }
        assert forall|x: Seq<u32>| #[trigger] x_refs_ok(1, s, x) && x_dflt_ok(1, s, x) by {
            assert(x_ok(1, s, x));
        }
    }
}

proof fn lemma_constraint_x_legal(s: Seq<u32>)
    ensures
        constraint(1)(s) <==> forall|x: Seq<u32>| #[trigger] x_ok(1, s, x),
{
    lemma_constraint_legal(s);
    assert(constraint(1) == entities_legal_characters()) by {
        reveal(constraint);
    }
}

/// Entity Declared at the references of one internal subset, from the constraint.
proof fn lemma_declared_from(s: Seq<u32>, x: Seq<u32>)
    requires
        entities_declared()(s),
    ensures
        x_refs_ok(5, s, x),
{
    hide(prolog_declaring);
    hide(doc_split_raw);
    reveal(x_refs_ok);
    let d = x;
    assert forall|i: int, j: int, ns: Seq<RefT>| #[trigger] doc_split_raw(s, x, i, j) && #[trigger] element_refs()(s.subrange(i, j), ns) implies split_ok_where(
        5,
        d,
        x,
        ns,
        prolog_declaring(x)(s.subrange(0, i)),
    ) by {
        if prolog_declaring(x)(s.subrange(0, i)) {
            assert forall|a: bool, n: Seq<u32>| #[trigger] from_roots(d, ns, a, n) implies node_ok(5, d, x, a, n) by {
                let k = choose|k: int| 0 <= k < ns.len() && (ns[k] == (a, n) || exists|kk: nat| #[trigger] ref_path(d, ns[k].0, ns[k].1, a, n, kk));
                assert(ns[k] == ns[k]);
                assert(reachable_declaring(s, x, a, n));
            }
        }
    }
}

/// Entity Declared at one reference reached from a declaring split, from its internal subset.
proof fn lemma_declared_to(s: Seq<u32>, x: Seq<u32>, a: bool, n: Seq<u32>)
    requires
        x_refs_ok(5, s, x),
        forall|x2: Seq<u32>| #[trigger] x_dflt_ok(5, s, x2),
        reachable_declaring(s, x, a, n),
    ensures
        declared_names(x)(n),
{
    hide(default_reachable_declaring);
    hide(prolog_declaring);
    hide(doc_split_raw);
    hide(declared_names);
    if default_reachable_declaring(s, x, a, n) {
        lemma_dflt_declared_to(s, x, a, n);
        return;
    }
    reveal(x_refs_ok);
    let d = x;
    let (i, j, ns, k) = choose|i: int, j: int, ns: Seq<RefT>, k: int|
        #![trigger doc_split_raw(s, x, i, j), element_refs()(s.subrange(i, j), ns), ns[k]]
        doc_split_raw(s, x, i, j) && prolog_declaring(x)(s.subrange(0, i)) && element_refs()(s.subrange(i, j), ns) && 0 <= k < ns.len() && (ns[k]
            == (a, n) || exists|kk: nat| ref_path(d, ns[k].0, ns[k].1, a, n, kk));
    assert(split_ok_where(5, d, x, ns, prolog_declaring(x)(s.subrange(0, i))));
    if ns[k] != (a, n) {
        let kk = choose|kk: nat| ref_path(d, ns[k].0, ns[k].1, a, n, kk);
        assert(ref_path(d, ns[k].0, ns[k].1, a, n, kk));
    }
    assert(from_roots(d, ns, a, n));
    assert(node_ok(5, d, x, a, n));
}

/// Entity Declared holds at every reference reached from a declaring split exactly when it
/// holds for every internal subset.
#[verifier::spinoff_prover]
proof fn lemma_constraint_declared(s: Seq<u32>)
    ensures
        constraint(5)(s) <==> forall|x: Seq<u32>| #[trigger] x_refs_ok(5, s, x) && x_dflt_ok(5, s, x),
{
    reveal(constraint);
    assert(constraint(5) == entities_declared());
    if constraint(5)(s) {
        assert forall|x: Seq<u32>| #[trigger] x_refs_ok(5, s, x) && x_dflt_ok(5, s, x) by {
            lemma_declared_from(s, x);
            lemma_dflt_declared_from(s, x);
        }
    }
    if forall|x: Seq<u32>| #[trigger] x_refs_ok(5, s, x) && x_dflt_ok(5, s, x) {
        assert forall|x: Seq<u32>| #[trigger] x_dflt_ok(5, s, x) by {
            assert(x_refs_ok(5, s, x) && x_dflt_ok(5, s, x));
        }
        assert forall|x: Seq<u32>, a: bool, n: Seq<u32>| #[trigger] reachable_declaring(s, x, a, n) implies declared_names(x)(n) by {
            assert(x_refs_ok(5, s, x) && x_dflt_ok(5, s, x));
            lemma_declared_to(s, x, a, n);
        }
    }
}

proof fn lemma_constraint_x_refs(w: int, s: Seq<u32>)
    requires
        0 <= w < 8,
        w != 1,
    ensures
        constraint(w)(s) <==> forall|x: Seq<u32>| #[trigger] x_ok(w, s, x),
{
    if w == 5 {
        lemma_constraint_declared(s);
    } else {
        lemma_x_ok(w, s);
        lemma_reach_ok(w, s);
    }
    if constraint(w)(s) {
        assert forall|x: Seq<u32>| #[trigger] x_ok(w, s, x) by {
            lemma_x_ok_refs(w, s, x);
            assert(x_refs_ok(w, s, x) && x_dflt_ok(w, s, x));
        }
    }
    if forall|x: Seq<u32>| #[trigger] x_ok(w, s, x) {
        assert forall|x: Seq<u32>| #[trigger] x_refs_ok(w, s, x) && x_dflt_ok(w, s, x) by {
            lemma_x_ok_refs(w, s, x);
            assert(x_ok(w, s, x));
        }
    }
}

/// The reading of the internal subset fails with the rule of `w` (8 to 10) exactly when it
/// does for some internal subset.
proof fn lemma_constraint_x_dtd(w: int, s: Seq<u32>)
    requires
        8 <= w < 11,
    ensures
        constraint(w)(s) <==> forall|x: Seq<u32>| #[trigger] x_ok(w, s, x),
{
    reveal(constraint);
    reveal(x_ok);
    if constraint(w)(s) {
        assert forall|x: Seq<u32>| #[trigger] x_ok(w, s, x) by {
            assert forall|i: int, j: int| #[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) implies dtd_read(doc_standalone(s), x)
                != Read::Fail(dtd_rule(w)) by {
                if dtd_read(doc_standalone(s), x) == Read::Fail(dtd_rule(w)) {
                    assert(dtd_fails_u(s, dtd_rule(w)));
                }
            }
        }
    }
    if forall|x: Seq<u32>| #[trigger] x_ok(w, s, x) {
        if dtd_fails_u(s, dtd_rule(w)) {
            let (x, i, j) = choose|x0: Seq<u32>, i: int, j: int|
                #[trigger] doc_split_raw(s, x0, i, j) && p_element()(s.subrange(i, j)) && dtd_read(doc_standalone(s), x0) == Read::Fail(dtd_rule(w));
            assert(x_ok(w, s, x));
        }
    }
}

/// Each step-3 constraint holds exactly when it holds for every internal subset.
proof fn lemma_constraint_x(w: int, s: Seq<u32>)
    requires
        0 <= w < 11,
    ensures
        constraint(w)(s) <==> forall|x: Seq<u32>| #[trigger] x_ok(w, s, x),
{
    if w >= 8 {
        lemma_constraint_x_dtd(w, s);
    } else if w == 1 {
        lemma_constraint_x_legal(s);
    } else {
        lemma_constraint_x_refs(w, s);
    }
}

/// `doc_split_raw`, opaque, to keep the document grammar out of the search's proofs.
/// `doc_split_raw`, opaque.
#[verifier::opaque]
pub open spec fn dsplit(s: Seq<u32>, x: Seq<u32>, i: int, j: int) -> bool {
    doc_split_raw(s, x, i, j)
}

pub proof fn lemma_dsplit(s: Seq<u32>, x: Seq<u32>, i: int, j: int)
    ensures
        dsplit(s, x, i, j) <==> doc_split_raw(s, x, i, j),
        dsplit(s, x, i, j) ==> 0 <= i <= j <= s.len(),
        dsplit(s, x, i, j) ==> prolog_with(x)(s.subrange(0, i)),
{
    reveal(dsplit);
}

/// The splits with the prolog ending at `i`, added to `ps`.
fn splits_at(s: &[u32], row: &[bool], Ghost(x): Ghost<Seq<u32>>, i: usize, ps: &mut Vec<(usize, usize)>, Ghost(pw): Ghost<Seq<bool>>)
    requires
        p_document()(s@),
        is_ends(s@, i as int, p_element(), row@),
        is_ends(s@, 0, prolog_with(x), pw),
        i <= s@.len(),
        pw[i as int],
        forall|q: int| 0 <= q < old(ps)@.len() ==> dsplit(s@, x, #[trigger] old(ps)@[q].0 as int, old(ps)@[q].1 as int) && p_element()(s@.subrange(old(ps)@[q].0 as int, old(ps)@[q].1 as int)),
    ensures
        final(ps)@.len() >= old(ps)@.len(),
        forall|q: int| 0 <= q < old(ps)@.len() ==> #[trigger] final(ps)@[q] == old(ps)@[q],
        forall|q: int| 0 <= q < final(ps)@.len() ==> dsplit(s@, x, #[trigger] final(ps)@[q].0 as int, final(ps)@[q].1 as int) && p_element()(s@.subrange(final(ps)@[q].0 as int, final(ps)@[q].1 as int)),
        forall|j2: int| #[trigger] dsplit(s@, x, i as int, j2) && p_element()(s@.subrange(i as int, j2)) ==> exists|q: int| 0 <= q < final(ps)@.len() && final(ps)@[q] == (i, j2 as usize),
{
    let ghost ps0 = ps@;
    let _rl = row.len();
    let mut j: usize = i;
    proof {
        assert forall|j2: int| #[trigger] dsplit(s@, x, i as int, j2) implies i <= j2 <= s@.len() by {
            lemma_dsplit(s@, x, i as int, j2);
        }
    }
    while j < row.len()
        invariant
            p_document()(s@),
            is_ends(s@, i as int, p_element(), row@),
            is_ends(s@, 0, prolog_with(x), pw),
            pw[i as int],
            s@.len() < usize::MAX,
            i <= j <= row@.len(),
            row@.len() == s@.len() + 1,
            ps@.len() >= ps0.len(),
            forall|q: int| 0 <= q < ps0.len() ==> #[trigger] ps@[q] == ps0[q],
            forall|q: int| 0 <= q < ps@.len() ==> dsplit(s@, x, #[trigger] ps@[q].0 as int, ps@[q].1 as int) && p_element()(s@.subrange(ps@[q].0 as int, ps@[q].1 as int)),
            forall|j2: int| i <= j2 < j && #[trigger] dsplit(s@, x, i as int, j2) && p_element()(s@.subrange(i as int, j2)) ==> exists|q: int| 0 <= q < ps@.len() && ps@[q] == (i, j2 as usize),
        decreases row@.len() - j,
    {
        let ghost psj = ps@;
        if row[j] {
            let em = w_star_misc(s, j);
            proof {
                lemma_dsplit(s@, x, i as int, j as int);
                assert(s@.subrange(j as int, s@.len() as int) == s@.subrange(j as int, s@.len() as int));
            }
            if em.get(s.len()) {
                proof {
                    assert(pw[i as int]);
                    assert(dsplit(s@, x, i as int, j as int));
                }
                ps.push((i, j));
                proof {
                    assert(ps@[ps@.len() - 1] == (i, j));
                }
            } else {
                proof {
                    assert(!dsplit(s@, x, i as int, j as int));
                }
            }
        }
        proof {
            assert forall|j2: int| i <= j2 < j + 1 && #[trigger] dsplit(s@, x, i as int, j2) && p_element()(s@.subrange(i as int, j2)) implies exists|q: int| 0 <= q < ps@.len() && ps@[q] == (i, j2 as usize) by {
                if j2 == j {
                    assert(row@[j2]);
                    assert(ps@[ps@.len() - 1] == (i, j));
                } else {
                    let q = choose|q: int| 0 <= q < psj.len() && psj[q] == (i, j2 as usize);
                    assert(ps@[q] == psj[q]);
                }
            }
        }
        j += 1;
    }
}

/// One more prolog end covered by `splits_with`.
proof fn lemma_splits_cover(s: Seq<u32>, x: Seq<u32>, ps0: Seq<(usize, usize)>, ps: Seq<(usize, usize)>, i: int, pw: Seq<bool>)
    requires
        0 <= i < pw.len(),
        is_ends(s, 0, prolog_with(x), pw),
        ps.len() >= ps0.len(),
        forall|q: int| 0 <= q < ps0.len() ==> #[trigger] ps[q] == ps0[q],
        forall|i2: int, j: int| 0 <= i2 < i && #[trigger] dsplit(s, x, i2, j) && p_element()(s.subrange(i2, j)) ==> exists|q: int| 0 <= q < ps0.len() && ps0[q] == (i2 as usize, j as usize),
        pw[i] ==> forall|j2: int| #[trigger] dsplit(s, x, i, j2) && p_element()(s.subrange(i, j2)) ==> exists|q: int| 0 <= q < ps.len() && ps[q] == (i as usize, j2 as usize),
    ensures
        forall|i2: int, j: int| 0 <= i2 < i + 1 && #[trigger] dsplit(s, x, i2, j) && p_element()(s.subrange(i2, j)) ==> exists|q: int| 0 <= q < ps.len() && ps[q] == (i2 as usize, j as usize),
{
    assert forall|i2: int, j: int| 0 <= i2 < i + 1 && #[trigger] dsplit(s, x, i2, j) && p_element()(s.subrange(i2, j)) implies exists|q: int| 0 <= q < ps.len() && ps[q] == (i2 as usize, j as usize) by {
        if i2 < i {
            let q = choose|q: int| 0 <= q < ps0.len() && ps0[q] == (i2 as usize, j as usize);
            assert(ps[q] == ps0[q]);
        } else if !pw[i2] {
            lemma_dsplit(s, x, i2, j);
            assert(pw[i2]);
        }
    }
}

/// Executable: the splits of `s` with the internal subset `x` whose middle is an [39]
/// `element`, as `(i, j)`.
/// Executable: Legal Character on the document element's character references, in every split
/// `ps` of `s` with the internal subset `x` (`x_elem_legal`, decision 0010).
fn elements_legal(s: &[u32], Ghost(x): Ghost<Seq<u32>>, ps: &[(usize, usize)]) -> (r: bool)
    requires
        forall|q: int| 0 <= q < ps@.len() ==> dsplit(s@, x, #[trigger] ps@[q].0 as int, ps@[q].1 as int) && p_element()(s@.subrange(ps@[q].0 as int, ps@[q].1 as int)),
        forall|i: int, j: int| #[trigger] dsplit(s@, x, i, j) && p_element()(s@.subrange(i, j)) ==> exists|q: int| 0 <= q < ps@.len() && ps@[q] == (i as usize, j as usize),
    ensures
        r == x_elem_legal(s@, x),
{
    let _sl = s.len();
    let mut q: usize = 0;
    while q < ps.len()
        invariant
            s@.len() <= usize::MAX,
            forall|q: int| 0 <= q < ps@.len() ==> dsplit(s@, x, #[trigger] ps@[q].0 as int, ps@[q].1 as int) && p_element()(s@.subrange(ps@[q].0 as int, ps@[q].1 as int)),
            q <= ps@.len(),
            forall|q2: int, cs: Seq<RefT>| 0 <= q2 < q && #[trigger] element_char_refs()(s@.subrange(ps@[q2].0 as int, ps@[q2].1 as int), cs) ==> cs_legal(cs),
        decreases ps@.len() - q,
    {
        let (i, j) = ps[q];
        let ghost e0 = s@.subrange(i as int, j as int);
        proof {
            lemma_dsplit(s@, x, i as int, j as int);
            assert(dsplit(s@, x, ps@[q as int].0 as int, ps@[q as int].1 as int));
        }
        let e = slice_subrange(s, i, j);
        let ok = element_legal(e);
        if !ok {
            proof {
                assert(doc_split_raw(s@, x, i as int, j as int));
                let cs = choose|cs: Seq<RefT>| #[trigger] element_char_refs()(e@, cs) && !cs_legal(cs);
                assert(element_char_refs()(s@.subrange(i as int, j as int), cs));
                assert(!x_elem_legal(s@, x));
            }
            return false;
        }
        proof {
            assert forall|q2: int, cs2: Seq<RefT>| 0 <= q2 < q + 1 && #[trigger] element_char_refs()(
                s@.subrange(ps@[q2].0 as int, ps@[q2].1 as int),
                cs2,
            ) implies cs_legal(cs2) by {
                if q2 == q as int {
                    assert(s@.subrange(ps@[q2].0 as int, ps@[q2].1 as int) == e@);
                }
            }
        }
        q += 1;
    }
    proof {
        assert forall|i: int, j: int, cs: Seq<RefT>| #[trigger] doc_split_raw(s@, x, i, j) && #[trigger] element_char_refs()(s@.subrange(i, j), cs) implies cs_legal(
            cs,
        ) by {
            lemma_dsplit(s@, x, i, j);
            lemma_char_refs_scan();
            assert(p_element()(s@.subrange(i, j)));
            let q2 = choose|q2: int| 0 <= q2 < ps@.len() && ps@[q2] == (i as usize, j as usize);
            assert(ps@[q2].0 as int == i && ps@[q2].1 as int == j);
        }
    }
    true
}

/// Executable: every character reference of the [39] `element` `e` is legal, for every trace
/// of its character references (decision 0010).
fn element_legal(e: &[u32]) -> (r: bool)
    requires
        p_element()(e@),
    ensures
        r == forall|cs: Seq<RefT>| #[trigger] element_char_refs()(e@, cs) ==> cs_legal(cs),
{
    proof {
        lemma_char_refs_scan();
        lemma_char_refs_are_char_refs();
        assert(element_char_refs()(e@, crate::interp::refscan::scan(true, crate::interp::refscan::Sc::Content, e@).1));
    }
    let cs = element_char_refs_known(e);
    proof {
        assert(element_char_refs()(e@, refs_view(cs@)));
        assert(items_ok(true, refs_view(cs@)));
    }
    let r = char_refs_ok(cs.as_slice());
    proof {
        if !r {
            assert(element_char_refs()(e@, refs_view(cs@)) && !cs_legal(refs_view(cs@)));
        }
    }
    r
}

/// Executable: every split `(i, j)` of the document `s` with internal subset `x` whose middle is a
/// [39] `element`.
pub(crate) fn splits_with(s: &[u32], tel: &[Vec<bool>], x: &[u32]) -> (ps: Vec<(usize, usize)>)
    requires
        p_document()(s@),
        tel@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
    ensures
        forall|q: int| 0 <= q < ps@.len() ==> dsplit(s@, x@, #[trigger] ps@[q].0 as int, ps@[q].1 as int) && p_element()(s@.subrange(ps@[q].0 as int, ps@[q].1 as int)),
        forall|i: int, j: int| #[trigger] dsplit(s@, x@, i, j) && p_element()(s@.subrange(i, j)) ==> exists|q: int| 0 <= q < ps@.len() && ps@[q] == (i as usize, j as usize),
{
    let lx = is_int_subset(x);
    let _tl = tel.len();
    let pw = w_prolog_with(s, 0, x, lx);
    let mut ps: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    while i <= s.len()
        invariant
            p_document()(s@),
            s@.len() < usize::MAX,
            tel@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
            is_ends(s@, 0, prolog_with(x@), pw@),
            i <= pw@.len(),
            forall|q: int| 0 <= q < ps@.len() ==> dsplit(s@, x@, #[trigger] ps@[q].0 as int, ps@[q].1 as int) && p_element()(s@.subrange(ps@[q].0 as int, ps@[q].1 as int)),
            forall|i2: int, j: int| 0 <= i2 < i && #[trigger] dsplit(s@, x@, i2, j) && p_element()(s@.subrange(i2, j)) ==> exists|q: int| 0 <= q < ps@.len() && ps@[q] == (i2 as usize, j as usize),
        decreases pw@.len() - i,
    {
        let ghost ps0 = ps@;
        if pw.get(i) {
            splits_at(s, tel[i].as_slice(), Ghost(x@), i, &mut ps, Ghost(pw@));
        }
        proof {
            lemma_splits_cover(s@, x@, ps0, ps@, i as int, pw@);
        }
        i += 1;
    }
    proof {
        assert forall|i2: int, j: int| #[trigger] dsplit(s@, x@, i2, j) && p_element()(s@.subrange(i2, j)) implies exists|q: int| 0 <= q < ps@.len() && ps@[q] == (i2 as usize, j as usize) by {
            lemma_dsplit(s@, x@, i2, j);
        }
    }
    ps
}

/// One split `(i, j)` of `s` with the internal subset `x`, taken into the first broken
/// constraint from `lo` so far, `best`; `wd` says whether the split's prolog makes Entity
/// Declared apply.
#[allow(clippy::too_many_arguments)]
fn split_best(
    s: &[u32],
    Ghost(d): Ghost<Seq<u32>>,
    Ghost(x): Ghost<Seq<u32>>,
    t: &Tables,
    l: &Lists,
    tx: &Tables,
    lxs: &Lists,
    i: usize,
    j: usize,
    wd: bool,
    lo: u8,
    best: u8,
) -> (nb: u8)
    requires
        tables_ok(d, t.names@, t.rts@, t.rc@, t.ra@),
        lists_ok(d, x, l.decl@, l.unp@, l.ext@),
        tables_ok(x, tx.names@, tx.rts@, tx.rc@, tx.ra@),
        lists_ok(x, x, lxs.decl@, lxs.unp@, lxs.ext@),
        d == dtd_text(s@, x),
        dsplit(s@, x, i as int, j as int),
        p_element()(s@.subrange(i as int, j as int)),
        wd == prolog_declaring(x)(s@.subrange(0, i as int)),
        lo <= best <= 8,
        best < 8 ==> !x_ok(best as int, s@, x),
    ensures
        lo <= nb <= best,
        nb < 8 ==> !x_ok(nb as int, s@, x),
        forall|w: int, ns: Seq<RefT>| lo <= w < nb && #[trigger] element_refs()(s@.subrange(i as int, j as int), ns) ==> #[trigger] split_ok_where(w, gtext(w, s@, x), x, ns, wd),
{
    proof {
        lemma_dsplit(s@, x, i as int, j as int);
    }
    let roots = element_refs_known(slice_subrange(s, i, j));
    let ghost rv = refs_view(roots@);
    // Entity Declared (5) follows the subset's own replacement texts; the others the DTD as read.
    let r1 = split_first_broken(Ghost(d), Ghost(x), t, l, roots.as_slice(), lo, wd);
    let r = if lo > 5 || r1 < 5 {
        r1
    } else {
        let r2 = split_first_broken(Ghost(x), Ghost(x), tx, lxs, roots.as_slice(), 5, wd);
        if r2 == 5 {
            5
        } else if r1 > 5 {
            r1
        } else {
            split_first_broken(Ghost(d), Ghost(x), t, l, roots.as_slice(), 6, wd)
        }
    };
    proof {
        assert(forall|w: int| lo <= w < r ==> #[trigger] split_ok_where(w, gtext(w, s@, x), x, rv, wd));
        assert(r < 8 ==> !split_ok_where(r as int, gtext(r as int, s@, x), x, rv, wd));
    }
    proof {
        reveal(x_ok);
        reveal(x_refs_ok);
        assert(element_refs()(s@.subrange(i as int, j as int), rv));
        if r < 8 {
            assert(doc_split_raw(s@, x, i as int, j as int));
            assert(!split_ok_where(r as int, gtext(r as int, s@, x), x, rv, wd));
            assert(!x_refs_ok(r as int, s@, x));
            assert(!x_ok(r as int, s@, x));
        }
    }
    if r < best {
        r
    } else {
        best
    }
}

/// The constraint `w` holds at the references reached from the default root `r`, whose
/// references are `ns`, where `wd` says whether the split's prolog makes Entity Declared apply.
pub open spec fn dflt_root_ok(w: int, r: DefaultRoot, ns: Seq<RefT>, wd: bool) -> bool {
    split_ok_where(w, gdef(w, r), gdef(w, r), ns, wd && r.2)
}

/// One default root that breaks the constraint `w` breaks `x_dflt_ok`.
proof fn lemma_dflt_broken(s: Seq<u32>, x: Seq<u32>, i: int, j: int, k: int, ns: Seq<RefT>, w: int)
    requires
        doc_split_raw(s, x, i, j),
        p_element()(s.subrange(i, j)),
        0 <= k < dtd_roots(doc_standalone(s), x).len(),
        attlist_default_refs()(dtd_roots(doc_standalone(s), x)[k].3, ns),
        !dflt_root_ok(w, dtd_roots(doc_standalone(s), x)[k], ns, prolog_declaring(x)(s.subrange(0, i))),
    ensures
        !x_dflt_ok(w, s, x),
{
    hide(doc_split_raw);
    hide(dtd_roots);
    hide(prolog_declaring);
    hide(attlist_default_refs);
    reveal(x_dflt_ok);
}

/// `yo` for Entity Declared (5), else `y` (`gdef`).
pub open spec fn gsel(w: int, yo: Seq<u32>, y: Seq<u32>) -> Seq<u32> {
    if w == 5 {
        yo
    } else {
        y
    }
}

/// Executable: the first constraint from `lo` (0 to 7) that fails at the references reached
/// from the roots `roots` of one default value, or 8: with the replacement texts of `y`, the DTD
/// as read before its declaration, and for Entity Declared (5, only when `wd`) of `yo`, the
/// internal subset's own declarations before it (`gdef`, decision 0009).
fn root_first_broken(y: &[u32], yo: &[u32], roots: &[(bool, Vec<u32>)], wd: bool, lo: u8) -> (r: u8)
    requires
        lo <= 8,
    ensures
        lo <= r <= 8,
        forall|w: int| lo <= w < r ==> #[trigger] split_ok_where(w, gsel(w, yo@, y@), gsel(w, yo@, y@), refs_view(roots@), wd),
        r < 8 ==> !split_ok_where(r as int, gsel(r as int, yo@, y@), gsel(r as int, yo@, y@), refs_view(roots@), wd),
{
    let (names, rts) = internal_entities_of(y);
    let t = tables_of(Ghost(y@), names, rts);
    let l = lists_of(y, y);
    // Entity Declared is not checked here (`wd` false): it follows `yo`.
    let r1 = split_first_broken(Ghost(y@), Ghost(y@), &t, &l, roots, lo, false);
    let ghost rv = refs_view(roots@);
    proof {
        assert(r1 != 5);
    }
    if lo <= 5 && r1 > 5 && wd {
        let (onames, orts) = internal_entities_of(yo);
        let to = tables_of(Ghost(yo@), onames, orts);
        let lo2 = lists_of(yo, yo);
        let r2 = split_first_broken(Ghost(yo@), Ghost(yo@), &to, &lo2, roots, 5, true);
        if r2 == 5 {
            proof {
                assert forall|w: int| lo <= w < 5 implies #[trigger] split_ok_where(w, gsel(w, yo@, y@), gsel(w, yo@, y@), rv, wd) by {
                    assert(split_ok_where(w, y@, y@, rv, false));
                }
            }
            return 5;
        }
        proof {
            assert(split_ok_where(5, yo@, yo@, rv, true));
        }
    }
    proof {
        assert forall|w: int| lo <= w < r1 implies #[trigger] split_ok_where(w, gsel(w, yo@, y@), gsel(w, yo@, y@), rv, wd) by {
            assert(split_ok_where(w, y@, y@, rv, false));
        }
        if r1 < 8 {
            assert(!split_ok_where(r1 as int, y@, y@, rv, false));
        }
    }
    r1
}

/// One split's default roots, taken into the first broken constraint from `lo` so far,
/// `best` (`dflt_first_broken`).
#[allow(clippy::too_many_arguments, clippy::single_match)]
fn roots_best(
    Ghost(s): Ghost<Seq<u32>>,
    Ghost(x): Ghost<Seq<u32>>,
    Ghost(sa): Ghost<bool>,
    o: &[u32],
    own: &[u32],
    roots: &[RootX],
    Ghost(rts): Ghost<Seq<DefaultRoot>>,
    Ghost(i): Ghost<int>,
    Ghost(j): Ghost<int>,
    wd: bool,
    lo: u8,
    best: u8,
    Ghost(hi): Ghost<u8>,
) -> (nb: u8)
    requires
        lo <= best <= hi,
        hi <= 8,
        rts == dtd_roots(sa, x),
        sa == doc_standalone(s),
        roots_ok(roots@, rts, o@, own@),
        wd == prolog_declaring(x)(s.subrange(0, i)),
        dsplit(s, x, i, j),
        p_element()(s.subrange(i, j)),
        best < hi ==> !x_dflt_ok(best as int, s, x),
    ensures
        lo <= nb <= best,
        forall|w: int, k2: int, ns: Seq<RefT>|
            lo <= w < nb && 0 <= k2 < rts.len() && #[trigger] attlist_default_refs()(rts[k2].3, ns) ==> #[trigger] dflt_root_ok(w, rts[k2], ns, wd),
        nb < hi ==> !x_dflt_ok(nb as int, s, x),
{
    hide(dtd_roots);
    hide(prolog_declaring);
    hide(attlist_default_refs);
    hide(split_ok);
    hide(doc_split_raw);
    let ghost b0 = best;
    let mut best = best;
    let mut k: usize = 0;
    while k < roots.len() && best > lo
        invariant
            lo <= best <= b0,
            b0 <= hi,
            hi <= 8,
            rts == dtd_roots(sa, x),
            sa == doc_standalone(s),
            roots_ok(roots@, rts, o@, own@),
            wd == prolog_declaring(x)(s.subrange(0, i)),
            dsplit(s, x, i, j),
            p_element()(s.subrange(i, j)),
            k <= roots@.len(),
            forall|w: int, k2: int, ns: Seq<RefT>|
                lo <= w < best && 0 <= k2 < k && #[trigger] attlist_default_refs()(rts[k2].3, ns) ==> #[trigger] dflt_root_ok(w, rts[k2], ns, wd),
            best < hi ==> !x_dflt_ok(best as int, s, x),
        decreases roots@.len() - k,
    {
        let (pl, ol, top, ref decl) = roots[k];
        proof {
            assert(roots@[k as int].0 <= o@.len() && roots@[k as int].1 <= own@.len());
        }
        match attlist_default_refs_of(decl.as_slice()) {
            Some(refs) if refs.is_empty() => {
                // No reference: no constraint to break (`from_roots` is empty).
                proof {
                    assert forall|w: int, k2: int, ns: Seq<RefT>|
                        lo <= w < best && 0 <= k2 < k + 1 && #[trigger] attlist_default_refs()(rts[k2].3, ns) implies #[trigger] dflt_root_ok(w, rts[k2], ns, wd) by {
                        if k2 == k as int {
                            assert(rts[k as int].3 == decl@);
                            assert(ns == refs_view(refs@));
                            assert(ns.len() == 0);
                            reveal(split_ok);
                            assert forall|a: bool, n: Seq<u32>| !#[trigger] from_roots(gdef(w, rts[k2]), ns, a, n) by {}
                        }
                    }
                }
            },
            Some(refs) => {
                let y = slice_subrange(o, 0, pl);
                let yo = slice_subrange(own, 0, ol);
                let r = root_first_broken(y, yo, refs.as_slice(), wd && top, lo);
                let ghost rv = refs_view(refs@);
                proof {
                    assert(rts[k as int] == (o@.subrange(0, pl as int), own@.subrange(0, ol as int), top, decl@));
                    assert(gdef(5, rts[k as int]) == yo@);
                    assert forall|w: int| w != 5 implies gdef(w, rts[k as int]) == y@ by {}
                    assert(attlist_default_refs()(rts[k as int].3, rv));
                    if r < best {
                        assert(!split_ok_where(r as int, gsel(r as int, yo@, y@), gsel(r as int, yo@, y@), rv, wd && top));
                        assert(gsel(r as int, yo@, y@) == gdef(r as int, rts[k as int]));
                        lemma_dsplit(s, x, i as int, j as int);
                        lemma_dflt_broken(s, x, i as int, j as int, k as int, rv, r as int);
                    }
                }
                let ghost bb = best;
                best = take_min(best, r);
                proof {
                    assert forall|w: int, k2: int, ns: Seq<RefT>|
                        lo <= w < best && 0 <= k2 < k + 1 && #[trigger] attlist_default_refs()(rts[k2].3, ns) implies #[trigger] dflt_root_ok(w, rts[k2], ns, wd) by {
                        if k2 == k as int {
                            assert(ns == rv);
                            assert(w < r);
                            assert(split_ok_where(w, gsel(w, yo@, y@), gsel(w, yo@, y@), rv, wd && top));
                            assert(gsel(w, yo@, y@) == gdef(w, rts[k as int]));
                        } else {
                            assert(w < bb);
                        }
                    }
                }
            },
            None => {
                proof {
                    assert forall|w: int, k2: int, ns: Seq<RefT>|
                        lo <= w < best && 0 <= k2 < k + 1 && #[trigger] attlist_default_refs()(rts[k2].3, ns) implies #[trigger] dflt_root_ok(w, rts[k2], ns, wd) by {
                        if k2 == k as int {
                            assert(rts[k as int].3 == decl@);
                            assert(!attlist_default_refs()(decl@, ns));
                        }
                    }
                }
            },
        }
        k += 1;
    }
    best
}

/// Every split's default roots satisfy the constraints below `best`, so `x_dflt_ok` holds for
/// them.
proof fn lemma_dflt_all(s: Seq<u32>, x: Seq<u32>, ps: Seq<(usize, usize)>, rts: Seq<DefaultRoot>, lo: int, best: int)
    requires
        s.len() <= usize::MAX,
        rts == dtd_roots(doc_standalone(s), x),
        forall|i: int, j: int| #[trigger] dsplit(s, x, i, j) && p_element()(s.subrange(i, j)) ==> exists|q: int| 0 <= q < ps.len() && ps[q] == (i as usize, j as usize),
        forall|w: int, q2: int, k: int, ns: Seq<RefT>|
            lo <= w < best && 0 <= q2 < ps.len() && 0 <= k < rts.len() && #[trigger] attlist_default_refs()(rts[k].3, ns) ==> #[trigger] dflt_root_ok(
                w,
                rts[k],
                ns,
                prolog_declaring(x)(s.subrange(0, ps[q2].0 as int)),
            ),
    ensures
        forall|w: int| lo <= w < best ==> #[trigger] x_dflt_ok(w, s, x),
{
    hide(dtd_roots);
    hide(prolog_declaring);
    hide(attlist_default_refs);
    hide(split_ok);
    reveal(x_dflt_ok);
    assert forall|w: int| lo <= w < best implies #[trigger] x_dflt_ok(w, s, x) by {
        assert forall|i: int, j: int, k: int, ns: Seq<RefT>|
            #[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) && 0 <= k < rts.len() && #[trigger] attlist_default_refs()(rts[k].3, ns)
            implies dflt_root_ok(w, rts[k], ns, prolog_declaring(x)(s.subrange(0, i))) by {
            lemma_dsplit(s, x, i, j);
            let q2 = choose|q2: int| 0 <= q2 < ps.len() && ps[q2] == (i as usize, j as usize);
            assert(ps[q2].0 as int == i);
        }
    }
}

/// Executable: the first constraint from `lo` below `hi` that the default values of the DTD
/// as read from `x` break in some split `ps` of `s` (`x_dflt_ok`), or `hi`; `pd` gives where
/// the prolog makes Entity Declared apply.
#[allow(clippy::too_many_arguments)]
fn dflt_first_broken(s: &[u32], x: &[u32], sa: bool, ps: &[(usize, usize)], pd: &Ends, lo: u8, hi: u8) -> (r: u8)
    requires
        lo <= hi <= 8,
        sa == doc_standalone(s@),
        is_ends(s@, 0, prolog_declaring(x@), pd@),
        forall|q: int| 0 <= q < ps@.len() ==> dsplit(s@, x@, #[trigger] ps@[q].0 as int, ps@[q].1 as int) && p_element()(s@.subrange(ps@[q].0 as int, ps@[q].1 as int)),
        forall|i: int, j: int| #[trigger] dsplit(s@, x@, i, j) && p_element()(s@.subrange(i, j)) ==> exists|q: int| 0 <= q < ps@.len() && ps@[q] == (i as usize, j as usize),
    ensures
        lo <= r <= hi,
        forall|w: int| lo <= w < r ==> #[trigger] x_dflt_ok(w, s@, x@),
        r < hi ==> !x_dflt_ok(r as int, s@, x@),
{
    hide(dtd_roots);
    hide(prolog_declaring);
    hide(attlist_default_refs);
    hide(split_ok);
    hide(doc_split_raw);
    hide(dtd_read);
    hide(dtd_text);
    let _sl = s.len();
    let ghost rts = dtd_roots(sa, x@);
    // No constraint left to search: skip the read.
    if lo >= hi {
        return hi;
    }
    let (res, roots, own) = dtd_roots_x(sa, x);
    let o: Vec<u32> = match res {
        ReadX::Ok(o, _) => o,
        _ => {
            proof {
                reveal(x_dflt_ok);
                assert(rts.len() == 0);
            }
            return hi;
        },
    };
    proof {
        assert(roots_ok(roots@, rts, o@, own@));
    }
    let mut best: u8 = hi;
    let mut q: usize = 0;
    // Once `best` is `lo`, no earlier constraint can be found.
    while q < ps.len() && best > lo
        invariant
            lo <= best <= hi,
            hi <= 8,
            rts == dtd_roots(sa, x@),
            sa == doc_standalone(s@),
            roots_ok(roots@, rts, o@, own@),
            is_ends(s@, 0, prolog_declaring(x@), pd@),
            forall|q: int| 0 <= q < ps@.len() ==> dsplit(s@, x@, #[trigger] ps@[q].0 as int, ps@[q].1 as int) && p_element()(s@.subrange(ps@[q].0 as int, ps@[q].1 as int)),
            q <= ps@.len(),
            forall|w: int, q2: int, k: int, ns: Seq<RefT>|
                lo <= w < best && 0 <= q2 < q && 0 <= k < rts.len() && #[trigger] attlist_default_refs()(rts[k].3, ns) ==> #[trigger] dflt_root_ok(w, rts[k], ns, prolog_declaring(x@)(s@.subrange(0, ps@[q2].0 as int))),
            best < hi ==> !x_dflt_ok(best as int, s@, x@),
        decreases ps@.len() - q,
    {
        let (i, _j) = ps[q];
        let ghost j = _j;
        proof {
            lemma_dsplit(s@, x@, i as int, j as int);
            assert(s@.subrange(0, i as int) == s@.subrange(0, i as int));
        }
        let wd = pd.get(i);
        let ghost b0 = best;
        best = roots_best(Ghost(s@), Ghost(x@), Ghost(sa), o.as_slice(), own.as_slice(), roots.as_slice(), Ghost(rts), Ghost(i as int), Ghost(j as int), wd, lo, best, Ghost(hi));
        proof {
            assert forall|w: int, q2: int, k2: int, ns: Seq<RefT>|
                lo <= w < best && 0 <= q2 < q + 1 && 0 <= k2 < rts.len() && #[trigger] attlist_default_refs()(rts[k2].3, ns) implies #[trigger] dflt_root_ok(w, rts[k2], ns, prolog_declaring(x@)(s@.subrange(0, ps@[q2].0 as int))) by {
                if q2 == q as int {
                    assert(ps@[q2] == (i, j));
                    assert(k2 < roots@.len());
                } else {
                    assert(w < b0);
                }
            }
        }
        q += 1;
    }
    proof {
        lemma_dflt_all(s@, x@, ps@, rts, lo as int, best as int);
    }
    best
}

/// Executable: the first constraint from `lo` (0 to 10) that some split of `s` with the
/// internal subset `x` breaks, or 11: 0 to 7 at the references (`x_first_broken_refs`), 8 to 10
/// for the reading of `x` (`dtd_rule`).
fn x_first_broken(s: &[u32], tel: &[Vec<bool>], x: &[u32], sa: bool, lo: u8) -> (r: u8)
    requires
        lo <= 11,
        sa == doc_standalone(s@),
        p_document()(s@),
        tel@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
    ensures
        lo <= r <= 11,
        forall|w: int| lo <= w < r ==> #[trigger] x_ok(w, s@, x@),
        r < 11 ==> !x_ok(r as int, s@, x@),
{
    if lo < 8 {
        let r0 = x_first_broken_refs(s, tel, x, sa, lo);
        if r0 < 8 {
            return r0;
        }
    }
    let lo2: u8 = if lo < 8 {
        8
    } else {
        lo
    };
    let ps = splits_with(s, tel, x);
    // Without a split, no reading failure counts: skip the read.
    let w: u8 = if ps.is_empty() {
        11
    } else {
        match dtd_read_x(sa, x) {
            ReadX::Fail(Rule::WfcEntityDeclared) => 8,
            ReadX::Fail(Rule::WfcNoRecursion) => 9,
            ReadX::Fail(Rule::WfcPeBetweenDeclarations) => 10,
            _ => 11,
        }
    };
    let r = if !ps.is_empty() && lo2 <= w {
        w
    } else {
        11
    };
    proof {
        reveal(x_ok);
        assert forall|w2: int| lo2 <= w2 < r implies #[trigger] x_ok(w2, s@, x@) by {
            assert forall|i: int, j: int| #[trigger] doc_split_raw(s@, x@, i, j) && p_element()(s@.subrange(i, j)) implies dtd_read(doc_standalone(s@), x@)
                != Read::Fail(dtd_rule(w2)) by {
                lemma_dsplit(s@, x@, i, j);
                assert(dsplit(s@, x@, i, j));
            }
        }
        if r < 11 {
            let (i, j) = ps@[0];
            lemma_dsplit(s@, x@, i as int, j as int);
            assert(doc_split_raw(s@, x@, i as int, j as int));
        }
    }
    r
}

/// Executable: the first constraint from `lo` (0 to 7) that some split of `s` with the
/// internal subset `x` breaks, or 8.
fn x_first_broken_refs(s: &[u32], tel: &[Vec<bool>], x: &[u32], sa: bool, lo: u8) -> (r: u8)
    requires
        lo <= 8,
        sa == doc_standalone(s@),
        p_document()(s@),
        tel@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
    ensures
        lo <= r <= 8,
        forall|w: int| lo <= w < r ==> #[trigger] x_ok(w, s@, x@),
        r < 8 ==> !x_ok(r as int, s@, x@),
{
    hide(dtd_read);
    hide(attlist_default_refs);
    let _sl = s.len();
    let ps = splits_with(s, tel, x);
    if ps.is_empty() {
        proof {
            reveal(x_ok);
            reveal(x_refs_ok);
            assert forall|w: int| lo <= w < 8 implies #[trigger] x_ok(w, s@, x@) by {
                if w == 1 {
                    assert forall|i: int, j: int| #[trigger] doc_split_raw(s@, x@, i, j) && p_element()(s@.subrange(i, j)) implies int_subset_legal_chars()(x@)
                        && int_subset_legal_chars()(dtd_text(s@, x@)) by {
                        lemma_dsplit(s@, x@, i, j);
                        assert(dsplit(s@, x@, i, j));
                        assert(exists|q: int| 0 <= q < ps@.len() && ps@[q] == (i as usize, j as usize));
                    }
                    assert forall|i: int, j: int, cs: Seq<RefT>| #[trigger] doc_split_raw(s@, x@, i, j) && #[trigger] element_char_refs()(s@.subrange(i, j), cs) implies cs_legal(
                        cs,
                    ) by {
                        lemma_char_refs_scan();
                        assert(p_element()(s@.subrange(i, j)));
                        lemma_dsplit(s@, x@, i, j);
                        assert(dsplit(s@, x@, i, j));
                        assert(exists|q: int| 0 <= q < ps@.len() && ps@[q] == (i as usize, j as usize));
                    }
                }
                {
                    assert forall|i: int, j: int, ns: Seq<RefT>| #[trigger] doc_split_raw(s@, x@, i, j) && #[trigger] element_refs()(s@.subrange(i, j), ns) implies split_ok_where(
                        w,
                        gtext(w, s@, x@),
                        x@,
                        ns,
                        prolog_declaring(x@)(s@.subrange(0, i)),
                    ) by {
                        lemma_element_refs_iff(s@.subrange(i, j));
                        assert(p_element()(s@.subrange(i, j)));
                        lemma_dsplit(s@, x@, i, j);
                        assert(dsplit(s@, x@, i, j));
                        assert(exists|q: int| 0 <= q < ps@.len() && ps@[q] == (i as usize, j as usize));
                    }
                    reveal(x_dflt_ok);
                    assert forall|i: int, j: int| #[trigger] doc_split_raw(s@, x@, i, j) implies !p_element()(s@.subrange(i, j)) by {
                        lemma_dsplit(s@, x@, i, j);
                        if p_element()(s@.subrange(i, j)) {
                            assert(dsplit(s@, x@, i, j));
                            assert(exists|q: int| 0 <= q < ps@.len() && ps@[q] == (i as usize, j as usize));
                        }
                    }
                    assert(x_dflt_ok(w, s@, x@));
                }
            }
        }
        return 8;
    }
    let d = dtd_text_of(sa, x, Ghost(s@));
    let (names, rts) = internal_entities_of(&d);
    let t = tables_of(Ghost(d@), names, rts);
    let l = lists_of(&d, x);
    let (xnames, xrts) = internal_entities_of(x);
    let tx = tables_of(Ghost(x@), xnames, xrts);
    let lxs = lists_of(x, x);
    let lx = is_int_subset(x);
    let lnope = is_int_subset_without_pe(x);
    let _tl = tel.len();
    let pd = w_prolog_declaring(s, 0, x, lx, lnope);
    let mut best: u8 = 8;
    let mut q: usize = 0;
    while q < ps.len()
        invariant
            lo <= best <= 8,
            d@ == dtd_text(s@, x@),
            tables_ok(d@, t.names@, t.rts@, t.rc@, t.ra@),
            lists_ok(d@, x@, l.decl@, l.unp@, l.ext@),
            tables_ok(x@, tx.names@, tx.rts@, tx.rc@, tx.ra@),
            lists_ok(x@, x@, lxs.decl@, lxs.unp@, lxs.ext@),
            is_ends(s@, 0, prolog_declaring(x@), pd@),
            forall|q: int| 0 <= q < ps@.len() ==> dsplit(s@, x@, #[trigger] ps@[q].0 as int, ps@[q].1 as int) && p_element()(s@.subrange(ps@[q].0 as int, ps@[q].1 as int)),
            q <= ps@.len(),
            forall|w: int, q2: int, ns: Seq<RefT>|
                lo <= w < best && 0 <= q2 < q && #[trigger] element_refs()(s@.subrange(ps@[q2].0 as int, ps@[q2].1 as int), ns) ==> #[trigger] split_ok_where(
                    w,
                    gtext(w, s@, x@),
                    x@,
                    ns,
                    prolog_declaring(x@)(s@.subrange(0, ps@[q2].0 as int)),
                ),
            best < 8 ==> !x_ok(best as int, s@, x@),
        decreases ps@.len() - q,
    {
        let (i, j) = ps[q];
        proof {
            lemma_dsplit(s@, x@, i as int, j as int);
            assert(s@.subrange(0, i as int) == s@.subrange(0, i as int));
        }
        let wd = pd.get(i);
        let ghost b0 = best;
        best = split_best(s, Ghost(d@), Ghost(x@), &t, &l, &tx, &lxs, i, j, wd, lo, best);
        proof {
            assert forall|w: int, q2: int, ns: Seq<RefT>|
                lo <= w < best && 0 <= q2 < q + 1 && #[trigger] element_refs()(s@.subrange(ps@[q2].0 as int, ps@[q2].1 as int), ns) implies #[trigger] split_ok_where(
                w,
                gtext(w, s@, x@),
                x@,
                ns,
                prolog_declaring(x@)(s@.subrange(0, ps@[q2].0 as int)),
            ) by {
                if q2 == q {
                    assert(ps@[q2] == (i, j));
                } else {
                    assert(w < b0);
                }
            }
        }
        q += 1;
    }
    // Legal Character in entity values is about the subset itself (ledger 0011); on the
    // document element's character references, about each split (decision 0010).
    let ghost mut legal_parts = true;
    if lo <= 1 {
        let legal = is_int_subset_legal_chars(x) && is_int_subset_legal_chars(&d);
        if !legal {
            proof {
                reveal(x_ok);
                let (i, j) = ps@[0];
                assert(dsplit(s@, x@, i as int, j as int));
                lemma_dsplit(s@, x@, i as int, j as int);
                assert(!x_legal_values(s@, x@));
                assert(!x_ok(1, s@, x@));
            }
            best = take_min(best, 1);
            proof {
                legal_parts = false;
            }
        } else if !elements_legal(s, Ghost(x@), ps.as_slice()) {
            proof {
                reveal(x_ok);
                assert(!x_ok(1, s@, x@));
            }
            best = take_min(best, 1);
            proof {
                legal_parts = false;
            }
        }
    }
    proof {
        assert(legal_parts && lo <= 1 ==> x_legal_values(s@, x@) && x_elem_legal(s@, x@));
        assert(!legal_parts ==> best <= 1);
    }
    // The default values (decision 0009).
    let b1 = best;
    best = dflt_first_broken(s, x, sa, ps.as_slice(), &pd, lo, b1);
    proof {
        if best < b1 {
            reveal(x_ok);
            assert(!x_ok(best as int, s@, x@));
        }
    }
    proof {
        reveal(x_ok);
        reveal(x_refs_ok);
        assert forall|w: int| lo <= w < best implies #[trigger] x_ok(w, s@, x@) by {
            if w == 1 {
                assert(legal_parts);
                assert(x_legal_values(s@, x@) && x_elem_legal(s@, x@));
            }
            {
                assert(x_dflt_ok(w, s@, x@));
                assert forall|i: int, j: int, ns: Seq<RefT>| #[trigger] doc_split_raw(s@, x@, i, j) && #[trigger] element_refs()(s@.subrange(i, j), ns) implies split_ok_where(
                    w,
                    gtext(w, s@, x@),
                    x@,
                    ns,
                    prolog_declaring(x@)(s@.subrange(0, i)),
                ) by {
                    lemma_element_refs_iff(s@.subrange(i, j));
                    assert(p_element()(s@.subrange(i, j)));
                    lemma_dsplit(s@, x@, i, j);
                    assert(dsplit(s@, x@, i, j));
                    let q2 = choose|q2: int| 0 <= q2 < ps@.len() && ps@[q2] == (i as usize, j as usize);
                    assert(ps@[q2].0 as int == i && ps@[q2].1 as int == j);
                    assert(element_refs()(s@.subrange(ps@[q2].0 as int, ps@[q2].1 as int), ns));
                }
            }
        }
    }
    best
}

/// Executable: the lists of names the constraints 5 to 7 need: the names the internal subset
/// `x` itself declares, and those the DTD as read `d` binds to unparsed and external entities.
fn lists_of(d: &[u32], x: &[u32]) -> (l: Lists)
    ensures
        lists_ok(d@, x@, l.decl@, l.unp@, l.ext@),
{
    let decl = declared_names_of(x);
    let unp = kind_names(d, 0);
    let ext = kind_names(d, 1);
    proof {
        assert(kind_def(0) == unparsed_def());
        assert(kind_def(1) == external_def());
    }
    Lists { decl, unp, ext }
}

/// Executable: whether the document starts with an `XMLDecl` with `standalone='yes'`
/// (`doc_standalone`).
pub(crate) fn is_doc_standalone(s: &[u32]) -> (r: bool)
    ensures
        s@.len() < usize::MAX,
        r == doc_standalone(s@),
{
    let z = no_ends(s);
    let _zl = z.len();
    let e = w_xml_decl_standalone(s, 0);
    let mut q: usize = 0;
    let mut found = false;
    while q < e.bits.len()
        invariant
            e.wf(),
            is_ends(s@, 0, xml_decl_standalone(), e@),
            q <= e.bits@.len(),
            found == exists|p: int| 0 <= p < q && #[trigger] e.bits@[p],
        decreases e.bits@.len() - q,
    {
        if e.bits[q] {
            found = true;
        }
        q += 1;
    }
    proof {
        if found {
            let p = choose|p: int| 0 <= p < q && #[trigger] e.bits@[p];
            assert(e@[e.lo + p]);
            assert(xml_decl_standalone()(s@.subrange(0, e.lo + p)));
        } else {
            assert forall|i: int| 0 <= i <= s@.len() implies !#[trigger] xml_decl_standalone()(s@.subrange(0, i)) by {
                assert(e@[i] == win_at(e.lo, e.bits@, i));
                if e.lo <= i < e.lo + e.bits@.len() {
                    assert(!e.bits@[i - e.lo]);
                }
            }
        }
    }
    found
}

/// Executable: the DTD as read from the internal subset `x` of the document `s`, whose
/// standalone flag is `sa` (`dtd_text`).
pub(crate) fn dtd_text_of(sa: bool, x: &[u32], Ghost(s): Ghost<Seq<u32>>) -> (d: Vec<u32>)
    requires
        sa == doc_standalone(s),
    ensures
        d@ == dtd_text(s, x@),
{
    if !is_pes_in_internal_subset(x) {
        return slice_to_vec(x);
    }
    match dtd_read_x(sa, x) {
        ReadX::Ok(o, _) => o,
        _ => Vec::new(),
    }
}

/// Legal Character fails in entity values or the document element only at a split.
proof fn lemma_legal_split(s: Seq<u32>, x: Seq<u32>)
    requires
        !(x_legal_values(s, x) && x_elem_legal(s, x)),
    ensures
        exists|i: int, j: int| #[trigger] doc_split_raw(s, x, i, j),
{
    if !x_legal_values(s, x) {
        let (i, j) = choose|i: int, j: int| !(#[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) ==> int_subset_legal_chars()(x)
            && int_subset_legal_chars()(dtd_text(s, x)));
        assert(doc_split_raw(s, x, i, j));
    } else {
        let (i, j, cs) = choose|i: int, j: int, cs: Seq<RefT>|
            !(#[trigger] doc_split_raw(s, x, i, j) && #[trigger] element_char_refs()(s.subrange(i, j), cs) ==> cs_legal(cs));
        assert(doc_split_raw(s, x, i, j));
    }
}

/// A non-empty internal subset with a split of the document is at a candidate position.
// Checked in its own solver: run after the rest of the module, this proof is sensitive to the
// solver state the module leaves (it passes on its own within the default limit).
#[verifier::spinoff_prover]
proof fn lemma_x_position(w: int, s: Seq<u32>, x: Seq<u32>)
    requires
        x.len() > 0,
        !x_ok(w, s, x),
    ensures
        exists|a: int| #[trigger] subset_at(s, a, a + x.len()) && s.subrange(a, a + x.len()) == x,
{
    hide(dtd_roots);
    hide(attlist_default_refs);
    hide(x_legal_values);
    hide(x_elem_legal);
    reveal(x_ok);
    reveal(x_refs_ok);
    let i = if w >= 8 {
        let (i, j) = choose|i: int, j: int| !(#[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) ==> dtd_read(doc_standalone(s), x)
            != Read::Fail(dtd_rule(w)));
        assert(doc_split_raw(s, x, i, j));
        i
    } else if w == 1 && !(x_legal_values(s, x) && x_elem_legal(s, x)) {
        lemma_legal_split(s, x);
        let (i, j) = choose|i: int, j: int| #[trigger] doc_split_raw(s, x, i, j);
        i
    } else if !x_refs_ok(w, s, x) {
        let (i, j, ns) = choose|i: int, j: int, ns: Seq<RefT>|
            !(#[trigger] doc_split_raw(s, x, i, j) && #[trigger] element_refs()(s.subrange(i, j), ns) ==> split_ok_where(
                w,
                gtext(w, s, x),
                x,
                ns,
                prolog_declaring(x)(s.subrange(0, i)),
            ));
        assert(doc_split_raw(s, x, i, j));
        i
    } else {
        reveal(x_dflt_ok);
        let sa = doc_standalone(s);
        let (i, j, k, ns) = choose|i: int, j: int, k: int, ns: Seq<RefT>|
            !(#[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) && 0 <= k < dtd_roots(sa, x).len()
                && #[trigger] attlist_default_refs()(dtd_roots(sa, x)[k].3, ns) ==> split_ok_where(
                w,
                gdef(w, dtd_roots(sa, x)[k]),
                gdef(w, dtd_roots(sa, x)[k]),
                ns,
                prolog_declaring(x)(s.subrange(0, i)) && dtd_roots(sa, x)[k].2,
            ));
        assert(doc_split_raw(s, x, i, j));
        i
    };
    assert(prolog_with(x)(s.subrange(0, i)));
    assert(any_str()(s.subrange(i, s.len() as int)));
    assert(s.subrange(0, s.len() as int) =~= s);
    assert(cat(prolog_with(x), any_str())(s));
    lemma_subset_position_with(s, x, any_str());
}

/// The first broken constraint so far, `best`, and the next candidate's, `r`.
fn take_min(best: u8, r: u8) -> (nb: u8)
    ensures
        nb == if r < best { r } else { best },
{
    if r < best {
        r
    } else {
        best
    }
}

/// Executable: the first of the step-3 constraints (`constraint`) from `lo` that the document
/// `s` breaks, or 11 when it breaks none. Constraints 0 to 7 are those of `x_refs_ok` and
/// Legal Character; 8, 9 and 10 are the unbudgeted reading's failures (`dtd_fails_u`) for
/// `WFC-ENTITY-DECLARED`, `WFC-NO-RECURSION` and `WFC-PE-BETWEEN-DECLARATIONS`.
pub fn expansion_first_broken(s: &[u32], lo: u8) -> (r: u8)
    requires
        lo <= 11,
    ensures
        lo <= r <= 11,
        forall|w: int| lo <= w < r ==> #[trigger] constraint(w)(s@),
        r < 11 ==> !constraint(r as int)(s@),
{
    let tel = element_table(s);
    if !document_ends(s, tel.as_slice(), Ghost(p_element())) {
        proof {
            assert forall|w: int| lo <= w < 11 implies #[trigger] constraint(w)(s@) by {
                assert forall|x: Seq<u32>| #[trigger] x_ok(w, s@, x) by {
                    reveal(x_ok);
                    reveal(x_refs_ok);
                    reveal(x_dflt_ok);
                }
                lemma_constraint_x(w, s@);
            }
        }
        return 11;
    }
    first_broken_with(s, tel.as_slice(), lo)
}

/// `expansion_first_broken` for a document, with its element table `tel`.
fn first_broken_with(s: &[u32], tel: &[Vec<bool>], lo: u8) -> (r: u8)
    requires
        lo <= 11,
        p_document()(s@),
        tel@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
    ensures
        lo <= r <= 11,
        forall|w: int| lo <= w < r ==> #[trigger] constraint(w)(s@),
        r < 11 ==> !constraint(r as int)(s@),
{
    let sa = is_doc_standalone(s);
    let empty: &[u32] = &[];
    let mut best = x_first_broken(s, tel, empty, sa, lo);
    let ghost mut bx: Seq<u32> = empty@;
    proof {
        assert(empty@ =~= Seq::<u32>::empty());
    }
    let tcp = cp_wtable(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tcp@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] tcp@[k]).wf() && is_ends(s@, k, p_cp(), tcp@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { tcp[k2].copy() };
    assert forall|k2: usize| k2 <= s@.len() implies #[trigger] cp.requires((s, k2)) by {}
    proof {
        assert forall|w: int, a2: int, b2: int| lo <= w < best && a2 <= 0 && #[trigger] subset_at(s@, a2, b2) implies #[trigger] x_ok(w, s@, s@.subrange(a2, b2)) by {
            lemma_subset_at_open(s@, a2, b2);
        }
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            p_document()(s@),
            sa == doc_standalone(s@),
            tel@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
            i <= s@.len(),
            s@.len() < usize::MAX,
            wends_fn_at(&cp, s, p_cp()),
            lo <= best <= 11,
            best < 11 ==> !x_ok(best as int, s@, bx),
            forall|w: int| lo <= w < best ==> #[trigger] x_ok(w, s@, Seq::<u32>::empty()),
            forall|w: int, a2: int, b2: int| lo <= w < best && a2 <= i && #[trigger] subset_at(s@, a2, b2) ==> #[trigger] x_ok(w, s@, s@.subrange(a2, b2)),
        decreases s@.len() - i,
    {
        let a = i + 1;
        if s[i] == 0x5B {
            let e1 = w_int_subset_c(s, a, &cp);
            let e2 = w_int_subset_without_pe_c(s, a, &cp);
            let mut b: usize = a;
            proof {
                assert forall|w: int, b2: int| lo <= w < best && b2 < b && #[trigger] subset_at(s@, a as int, b2) implies #[trigger] x_ok(w, s@, s@.subrange(a as int, b2)) by {
                    lemma_subset_at_open(s@, a as int, b2);
                }
            }
            while b < s.len()
                invariant
                    p_document()(s@),
                    sa == doc_standalone(s@),
                    tel@.len() == s@.len() + 1,
                    forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
                    a == i + 1,
                    i < s@.len(),
                    a <= b <= s@.len(),
                    s@.len() < usize::MAX,
                    wends_fn_at(&cp, s, p_cp()),
                    is_ends(s@, a as int, p_int_subset(), e1@),
                    is_ends(s@, a as int, int_subset_without_pe(), e2@),
                    lo <= best <= 11,
                    best < 11 ==> !x_ok(best as int, s@, bx),
                    forall|w: int| lo <= w < best ==> #[trigger] x_ok(w, s@, Seq::<u32>::empty()),
                    forall|w: int, a2: int, b2: int| lo <= w < best && a2 <= i && #[trigger] subset_at(s@, a2, b2) ==> #[trigger] x_ok(w, s@, s@.subrange(a2, b2)),
                    forall|w: int, b2: int| lo <= w < best && b2 < b && #[trigger] subset_at(s@, a as int, b2) ==> #[trigger] x_ok(w, s@, s@.subrange(a as int, b2)),
                decreases s@.len() - b,
            {
                let ghost b0 = best;
                if b > a && (e1.get(b) || e2.get(b)) && s[b] == 0x5D {
                    let x = slice_subrange(s, a, b);
                    let r = x_first_broken(s, tel, x, sa, lo);
                    proof {
                        if r < best {
                            bx = x@;
                        }
                    }
                    best = take_min(best, r);
                }
                proof {
                    assert forall|w: int, b2: int| lo <= w < best && b2 < b + 1 && #[trigger] subset_at(s@, a as int, b2) implies #[trigger] x_ok(w, s@, s@.subrange(a as int, b2)) by {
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
                assert forall|w: int, a2: int, b2: int| lo <= w < best && a2 <= i + 1 && #[trigger] subset_at(s@, a2, b2) implies #[trigger] x_ok(w, s@, s@.subrange(a2, b2)) by {
                    if a2 == i + 1 {
                        lemma_subset_at_open(s@, a2, b2);
                    }
                }
            }
        } else {
            proof {
                assert forall|w: int, a2: int, b2: int| lo <= w < best && a2 <= i + 1 && #[trigger] subset_at(s@, a2, b2) implies #[trigger] x_ok(w, s@, s@.subrange(a2, b2)) by {
                    if a2 == i + 1 {
                        lemma_subset_at_open(s@, a2, b2);
                    }
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|w: int| lo <= w < best implies #[trigger] constraint(w)(s@) by {
            assert forall|x: Seq<u32>| #[trigger] x_ok(w, s@, x) by {
                if x.len() == 0 {
                    assert(x =~= Seq::<u32>::empty());
                } else if !x_ok(w, s@, x) {
                    lemma_x_position(w, s@, x);
                    let a2 = choose|a2: int| #[trigger] subset_at(s@, a2, a2 + x.len()) && s@.subrange(a2, a2 + x.len()) == x;
                    lemma_subset_at_open(s@, a2, a2 + x.len());
                    assert(x_ok(w, s@, s@.subrange(a2, a2 + x.len())));
                }
            }
            lemma_constraint_x(w, s@);
        }
        if best < 11 {
            lemma_constraint_x(best as int, s@);
        }
    }
    best
}

/// The rule that names the step-3 constraint `w` in `spec_expansion_result`.
pub open spec fn constraint_rule(w: int) -> Rule {
    if w == 0 {
        Rule::WfcNoRecursion
    } else if w == 1 {
        Rule::WfcLegalCharacter
    } else if w == 2 {
        Rule::P43Content
    } else if w == 3 {
        Rule::WfcNoLtInAttributeValues
    } else if w == 4 {
        Rule::P10AttValue
    } else if w == 5 {
        Rule::WfcEntityDeclared
    } else if w == 6 {
        Rule::WfcParsedEntity
    } else {
        Rule::WfcNoExternalEntityReferences
    }
}

/// The reading of the internal subset of the document `s` with `DEFAULT_BUDGET` stops at a
/// limit before any failure (decision 0008). The checkers without a budget
/// (`check_expansion_constraints`, `check_entity_refs`) then report nothing, so that their work
/// stays bounded; `check_expansion` reports the limit.
pub open spec fn dtd_stops(s: Seq<u32>) -> bool {
    &&& p_document()(s)
    &&& exists|k: int| 3 <= k < 6 && #[trigger] doc_event(s, DEFAULT_BUDGET, k) && forall|k2: int| 0 <= k2 < k ==> !doc_event(s, DEFAULT_BUDGET, k2)
}

/// Executable: `dtd_stops`: whether `check_expansion_constraints` and `check_entity_refs`
/// return `None` because the reading of the DTD stopped at a limit, not because the document
/// breaks none of their constraints.
pub fn stops_default(s: &[u32]) -> (r: bool)
    ensures
        r == dtd_stops(s@),
{
    let tel = element_table(s);
    if !document_ends(s, tel.as_slice(), Ghost(p_element())) {
        return false;
    }
    let ev = dtd_events(s, tel.as_slice(), DEFAULT_BUDGET);
    proof {
        if dtd_stops(s@) {
            let k = choose|k: int| 3 <= k < 6 && #[trigger] doc_event(s@, DEFAULT_BUDGET, k) && forall|k2: int| 0 <= k2 < k ==> !doc_event(s@, DEFAULT_BUDGET, k2);
            if ev < k {
                assert(doc_event(s@, DEFAULT_BUDGET, ev as int));
            }
        }
        if 3 <= ev && ev < 6 {
            assert(doc_event(s@, DEFAULT_BUDGET, ev as int));
        }
    }
    3 <= ev && ev < 6
}

/// Executable: the first of the five step-3 constraints (`constraint` 0 to 4) that the document
/// `s` breaks, by its rule, in the order of `spec_expansion_result`; `None` when it breaks none,
/// or when its reading of the DTD stops at a limit of `DEFAULT_BUDGET` (`dtd_stops`).
pub fn check_expansion_constraints(s: &[u32]) -> (r: Option<Rule>)
    ensures
        dtd_stops(s@) ==> r is None,
        !dtd_stops(s@) ==> (r is None <==> forall|w: int| 0 <= w < 5 ==> #[trigger] constraint(w)(s@)),
        r is Some ==> exists|w: int|
            0 <= w < 5 && r->Some_0 == constraint_rule(w) && !constraint(w)(s@) && forall|w2: int| 0 <= w2 < w ==> #[trigger] constraint(w2)(s@),
{
    if stops_default(s) {
        return None;
    }
    let w = expansion_first_broken(s, 0);
    if w >= 5 {
        None
    } else {
        proof {
            assert(!constraint(w as int)(s@));
            assert(exists|w2: int|
                0 <= w2 < 5 && constraint_rule(w as int) == constraint_rule(w2) && !constraint(w2)(s@) && forall|w3: int| 0 <= w3 < w2 ==> #[trigger] constraint(w3)(s@));
        }
        Some(
            if w == 0 {
                Rule::WfcNoRecursion
            } else if w == 1 {
                Rule::WfcLegalCharacter
            } else if w == 2 {
                Rule::P43Content
            } else if w == 3 {
                Rule::WfcNoLtInAttributeValues
            } else {
                Rule::P10AttValue
            },
        )
    }
}

/// Executable: the first of Entity Declared, Parsed Entity and No External Entity References
/// on the references the document `s` reaches (`constraint` 5 to 7), by its rule; `None` when
/// it breaks none, or when its reading of the DTD stops at a limit of `DEFAULT_BUDGET`
/// (`dtd_stops`).
pub fn check_entity_refs(s: &[u32]) -> (r: Option<Rule>)
    ensures
        dtd_stops(s@) ==> r is None,
        !dtd_stops(s@) ==> (r is None <==> forall|w: int| 5 <= w < 8 ==> #[trigger] constraint(w)(s@)),
        r is Some ==> exists|w: int|
            5 <= w < 8 && r->Some_0 == constraint_rule(w) && !constraint(w)(s@) && forall|w2: int| 5 <= w2 < w ==> #[trigger] constraint(w2)(s@),
{
    if stops_default(s) {
        return None;
    }
    let w = expansion_first_broken(s, 5);
    if w >= 8 {
        None
    } else {
        proof {
            assert(!constraint(w as int)(s@));
            assert(exists|w2: int|
                5 <= w2 < 8 && constraint_rule(w as int) == constraint_rule(w2) && !constraint(w2)(s@) && forall|w3: int| 5 <= w3 < w2 ==> #[trigger] constraint(w3)(s@));
        }
        Some(
            if w == 5 {
                Rule::WfcEntityDeclared
            } else if w == 6 {
                Rule::WfcParsedEntity
            } else {
                Rule::WfcNoExternalEntityReferences
            },
        )
    }
}

// --- Step 3: the budgeted reading of the internal subset (decision 0008) --------------------

/// The rule of the reading's failure `k` (0 to 2), in the order of `spec_expansion_result`.
pub open spec fn ev_rule(k: int) -> Rule {
    if k == 0 {
        Rule::WfcEntityDeclared
    } else if k == 1 {
        Rule::WfcNoRecursion
    } else {
        Rule::WfcPeBetweenDeclarations
    }
}

/// The limit of the reading's event `k` (3 to 5), in the order of `spec_expansion_result`.
pub open spec fn ev_limit(k: int) -> Limit {
    if k == 3 {
        Limit::EntityExpansionDepth
    } else if k == 4 {
        Limit::EntityExpansionCount
    } else {
        Limit::EntityExpansionSize
    }
}

/// The outcome `r` of a budgeted reading is its event `k`: a failure (0 to 2) or a limit (3
/// to 5).
pub open spec fn read_event(r: ReadB, k: int) -> bool {
    if k < 3 {
        r == ReadB::Fail(ev_rule(k))
    } else {
        r == ReadB::Limit(ev_limit(k))
    }
}

/// The document `s` has the reading event `k` with the budget `b` (`dtd_fails`, `dtd_limit`).
pub open spec fn doc_event(s: Seq<u32>, b: Budget, k: int) -> bool {
    if k < 3 {
        dtd_fails(s, b, ev_rule(k))
    } else {
        dtd_limit(s, b, ev_limit(k))
    }
}

/// Some split of `s` with the internal subset `x` has the reading event `k`.
pub open spec fn x_event(s: Seq<u32>, b: Budget, x: Seq<u32>, k: int) -> bool {
    exists|i: int, j: int|
        #[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) && read_event(
            dtd_read_b(doc_standalone(s), budget_lim(b), x),
            k,
        )
}

/// A reading event of the document is one of some internal subset.
proof fn lemma_doc_event_x(s: Seq<u32>, b: Budget, k: int)
    requires
        0 <= k < 6,
    ensures
        doc_event(s, b, k) <==> exists|x: Seq<u32>| #[trigger] x_event(s, b, x, k),
{
    if doc_event(s, b, k) {
        let (x, i, j) = choose|x0: Seq<u32>, i: int, j: int|
            #[trigger] doc_split_raw(s, x0, i, j) && p_element()(s.subrange(i, j)) && read_event(
                dtd_read_b(doc_standalone(s), budget_lim(b), x0),
                k,
            );
        assert(x_event(s, b, x, k));
    }
    if exists|x: Seq<u32>| #[trigger] x_event(s, b, x, k) {
        let x = choose|x: Seq<u32>| #[trigger] x_event(s, b, x, k);
        let (i, j) = choose|i: int, j: int|
            #[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) && read_event(
                dtd_read_b(doc_standalone(s), budget_lim(b), x),
                k,
            );
        assert(doc_split_raw(s, x, i, j));
    }
}

/// A non-empty internal subset with a split is at a candidate position.
proof fn lemma_split_position(s: Seq<u32>, x: Seq<u32>, i: int, j: int)
    requires
        x.len() > 0,
        doc_split_raw(s, x, i, j),
    ensures
        exists|a: int| #[trigger] subset_at(s, a, a + x.len()) && s.subrange(a, a + x.len()) == x,
{
    assert(prolog_with(x)(s.subrange(0, i)));
    assert(any_str()(s.subrange(i, s.len() as int)));
    assert(s.subrange(0, s.len() as int) =~= s);
    assert(cat(prolog_with(x), any_str())(s));
    lemma_subset_position_with(s, x, any_str());
}

/// Executable: the first reading event of the splits of `s` with the internal subset `x`, or 6.
fn x_events(s: &[u32], tel: &[Vec<bool>], x: &[u32], sa: bool, b: Budget) -> (r: u8)
    requires
        p_document()(s@),
        sa == doc_standalone(s@),
        tel@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
    ensures
        r <= 6,
        forall|k: int| 0 <= k < r ==> !#[trigger] x_event(s@, b, x@, k),
        r < 6 ==> x_event(s@, b, x@, r as int),
{
    let ps = splits_with(s, tel, x);
    if ps.is_empty() {
        proof {
            assert forall|k: int| 0 <= k < 6 implies !#[trigger] x_event(s@, b, x@, k) by {
                if x_event(s@, b, x@, k) {
                    let (i, j) = choose|i: int, j: int|
                        #[trigger] doc_split_raw(s@, x@, i, j) && p_element()(s@.subrange(i, j)) && read_event(
                            dtd_read_b(doc_standalone(s@), budget_lim(b), x@),
                            k,
                        );
                    lemma_dsplit(s@, x@, i, j);
                    assert(dsplit(s@, x@, i, j));
                }
            }
        }
        return 6;
    }
    let lim = (b.max_depth, b.max_count, b.max_size);
    let rd = dtd_read_bx(sa, lim, x);
    let ghost r0 = dtd_read_b(doc_standalone(s@), budget_lim(b), x@);
    proof {
        assert(mv(lim) == budget_lim(b));
    }
    let r: u8 = match rd {
        ReadBX::Fail(Rule::WfcEntityDeclared) => 0,
        ReadBX::Fail(Rule::WfcNoRecursion) => 1,
        ReadBX::Fail(Rule::WfcPeBetweenDeclarations) => 2,
        ReadBX::Limit(Limit::EntityExpansionDepth) => 3,
        ReadBX::Limit(Limit::EntityExpansionCount) => 4,
        ReadBX::Limit(Limit::EntityExpansionSize) => 5,
        _ => 6,
    };
    proof {
        assert forall|k: int| 0 <= k < r implies !#[trigger] x_event(s@, b, x@, k) by {
            assert(!read_event(r0, k));
        }
        if r < 6 {
            let (i, j) = ps@[0];
            lemma_dsplit(s@, x@, i as int, j as int);
            assert(doc_split_raw(s@, x@, i as int, j as int));
            assert(read_event(r0, r as int));
        }
    }
    r
}

/// Executable: the first reading event of the document `s` with the budget `b`
/// (`doc_event`, 0 to 5), or 6 when the reading of every internal subset succeeds.
#[verifier::spinoff_prover]
fn dtd_events(s: &[u32], tel: &[Vec<bool>], b: Budget) -> (r: u8)
    requires
        p_document()(s@),
        tel@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
    ensures
        r <= 6,
        forall|k: int| 0 <= k < r ==> !#[trigger] doc_event(s@, b, k),
        r < 6 ==> doc_event(s@, b, r as int),
{
    let sa = is_doc_standalone(s);
    let empty: &[u32] = &[];
    let mut best = x_events(s, tel, empty, sa, b);
    let ghost mut bx: Seq<u32> = empty@;
    proof {
        assert(empty@ =~= Seq::<u32>::empty());
    }
    let tcp = cp_wtable(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tcp@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] tcp@[k]).wf() && is_ends(s@, k, p_cp(), tcp@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { tcp[k2].copy() };
    assert forall|k2: usize| k2 <= s@.len() implies #[trigger] cp.requires((s, k2)) by {}
    assert forall|k2: usize, r: Ends| k2 <= s@.len() && #[trigger] cp.ensures((s, k2), r) implies r.wf() && is_ends(s@, k2 as int, p_cp(), r@) by {}
    assert(wends_fn_at(&cp, s, p_cp()));
    proof {
        assert forall|k: int, a2: int, b2: int| 0 <= k < best && a2 <= 0 && #[trigger] subset_at(s@, a2, b2) implies !#[trigger] x_event(
            s@,
            b,
            s@.subrange(a2, b2),
            k,
        ) by {
            lemma_subset_at_open(s@, a2, b2);
        }
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            p_document()(s@),
            sa == doc_standalone(s@),
            tel@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
            i <= s@.len(),
            s@.len() < usize::MAX,
            wends_fn_at(&cp, s, p_cp()),
            best <= 6,
            best < 6 ==> x_event(s@, b, bx, best as int),
            forall|k: int| 0 <= k < best ==> !#[trigger] x_event(s@, b, Seq::<u32>::empty(), k),
            forall|k: int, a2: int, b2: int| 0 <= k < best && a2 <= i && #[trigger] subset_at(s@, a2, b2) ==> !#[trigger] x_event(s@, b, s@.subrange(a2, b2), k),
        decreases s@.len() - i,
    {
        let a = i + 1;
        if s[i] == 0x5B {
            let e1 = w_int_subset_c(s, a, &cp);
            let e2 = w_int_subset_without_pe_c(s, a, &cp);
            let mut bb: usize = a;
            proof {
                assert forall|k: int, b2: int| 0 <= k < best && b2 < bb && #[trigger] subset_at(s@, a as int, b2) implies !#[trigger] x_event(
                    s@,
                    b,
                    s@.subrange(a as int, b2),
                    k,
                ) by {
                    lemma_subset_at_open(s@, a as int, b2);
                }
            }
            while bb < s.len()
                invariant
                    p_document()(s@),
                    sa == doc_standalone(s@),
                    tel@.len() == s@.len() + 1,
                    forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
                    a == i + 1,
                    i < s@.len(),
                    a <= bb <= s@.len(),
                    s@.len() < usize::MAX,
                    wends_fn_at(&cp, s, p_cp()),
                    is_ends(s@, a as int, p_int_subset(), e1@),
                    is_ends(s@, a as int, int_subset_without_pe(), e2@),
                    best <= 6,
                    best < 6 ==> x_event(s@, b, bx, best as int),
                    forall|k: int| 0 <= k < best ==> !#[trigger] x_event(s@, b, Seq::<u32>::empty(), k),
                    forall|k: int, a2: int, b2: int| 0 <= k < best && a2 <= i && #[trigger] subset_at(s@, a2, b2) ==> !#[trigger] x_event(s@, b, s@.subrange(a2, b2), k),
                    forall|k: int, b2: int| 0 <= k < best && b2 < bb && #[trigger] subset_at(s@, a as int, b2) ==> !#[trigger] x_event(s@, b, s@.subrange(a as int, b2), k),
                decreases s@.len() - bb,
            {
                if bb > a && (e1.get(bb) || e2.get(bb)) && s[bb] == 0x5D {
                    let x = slice_subrange(s, a, bb);
                    let r = x_events(s, tel, x, sa, b);
                    proof {
                        if r < best {
                            bx = x@;
                        }
                    }
                    best = take_min(best, r);
                }
                proof {
                    assert forall|k: int, b2: int| 0 <= k < best && b2 < bb + 1 && #[trigger] subset_at(s@, a as int, b2) implies !#[trigger] x_event(
                        s@,
                        b,
                        s@.subrange(a as int, b2),
                        k,
                    ) by {
                        if b2 == bb {
                            lemma_subset_at_ends(s@, a as int, b2, e1@, e2@);
                            if b2 == a {
                                assert(s@.subrange(a as int, b2) =~= Seq::<u32>::empty());
                            }
                        }
                    }
                }
                bb += 1;
            }
            proof {
                assert forall|k: int, a2: int, b2: int| 0 <= k < best && a2 <= i + 1 && #[trigger] subset_at(s@, a2, b2) implies !#[trigger] x_event(
                    s@,
                    b,
                    s@.subrange(a2, b2),
                    k,
                ) by {
                    if a2 == i + 1 {
                        lemma_subset_at_open(s@, a2, b2);
                    }
                }
            }
        } else {
            proof {
                assert forall|k: int, a2: int, b2: int| 0 <= k < best && a2 <= i + 1 && #[trigger] subset_at(s@, a2, b2) implies !#[trigger] x_event(
                    s@,
                    b,
                    s@.subrange(a2, b2),
                    k,
                ) by {
                    if a2 == i + 1 {
                        lemma_subset_at_open(s@, a2, b2);
                    }
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|k: int| 0 <= k < best implies !#[trigger] doc_event(s@, b, k) by {
            lemma_doc_event_x(s@, b, k);
            assert forall|x: Seq<u32>| !#[trigger] x_event(s@, b, x, k) by {
                if x.len() == 0 {
                    assert(x =~= Seq::<u32>::empty());
                } else if x_event(s@, b, x, k) {
                    let (i, j) = choose|i: int, j: int|
                        #[trigger] doc_split_raw(s@, x, i, j) && p_element()(s@.subrange(i, j)) && read_event(
                            dtd_read_b(doc_standalone(s@), budget_lim(b), x),
                            k,
                        );
                    lemma_split_position(s@, x, i, j);
                    let a2 = choose|a2: int| #[trigger] subset_at(s@, a2, a2 + x.len()) && s@.subrange(a2, a2 + x.len()) == x;
                    lemma_subset_at_open(s@, a2, a2 + x.len());
                    assert(!x_event(s@, b, s@.subrange(a2, a2 + x.len()), k));
                }
            }
        }
        if best < 6 {
            lemma_doc_event_x(s@, b, best as int);
        }
    }
    best
}

/// Every split's budgeted reading of its internal subset succeeds.
#[verifier::opaque]
pub open spec fn all_ok(s: Seq<u32>, b: Budget) -> bool {
    forall|x: Seq<u32>, i: int, j: int|
        #[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) ==> dtd_read_b(doc_standalone(s), budget_lim(b), x) is Ok
}

/// Without a reading event, every reading succeeds; and then the reading without a budget
/// fails nowhere (constraints 8 to 10 hold).
pub proof fn lemma_no_event(s: Seq<u32>, b: Budget)
    requires
        forall|k: int| 0 <= k < 6 ==> !#[trigger] doc_event(s, b, k),
    ensures
        all_ok(s, b),
        constraint(8)(s) && constraint(9)(s) && constraint(10)(s),
{
    reveal(all_ok);
    assert forall|x: Seq<u32>, i: int, j: int| #[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) implies dtd_read_b(
        doc_standalone(s),
        budget_lim(b),
        x,
    ) is Ok by {
        let r = dtd_read_b(doc_standalone(s), budget_lim(b), x);
        lemma_dtd_read_b_cases(doc_standalone(s), budget_lim(b), x);
        if r is Limit {
            let l = r->Limit_0;
            let k: int = match l {
                Limit::EntityExpansionDepth => 3,
                Limit::EntityExpansionCount => 4,
                Limit::EntityExpansionSize => 5,
            };
            assert(read_event(r, k));
            assert(doc_event(s, b, k));
        } else if r is Fail {
            let rule = r->Fail_0;
            let k: int = if rule == Rule::WfcEntityDeclared {
                0
            } else if rule == Rule::WfcNoRecursion {
                1
            } else {
                2
            };
            assert(read_event(r, k));
            assert(doc_event(s, b, k));
        }
    }
    reveal(constraint);
    assert forall|w: int| 8 <= w < 11 implies !#[trigger] dtd_fails_u(s, dtd_rule(w)) by {
        if dtd_fails_u(s, dtd_rule(w)) {
            let (x, i, j) = choose|x0: Seq<u32>, i: int, j: int|
                #[trigger] doc_split_raw(s, x0, i, j) && p_element()(s.subrange(i, j)) && dtd_read(doc_standalone(s), x0) == Read::Fail(
                    dtd_rule(w),
                );
            lemma_dtd_read_b(doc_standalone(s), budget_lim(b), x);
        }
    }
    assert(!dtd_fails_u(s, dtd_rule(8)));
    assert(!dtd_fails_u(s, dtd_rule(9)));
    assert(!dtd_fails_u(s, dtd_rule(10)));
}

// --- Step 3: the expansion budget -------------------------------------------------------------

/// `p` and `q` hold of the same measures.
pub open spec fn same_m(p: spec_fn((nat, nat, nat)) -> bool, q: spec_fn((nat, nat, nat)) -> bool) -> bool {
    forall|m: (nat, nat, nat)| #![trigger p(m)] #![trigger q(m)] p(m) <==> q(m)
}

/// A summary of `p` is one of any `q` holding of the same measures.
proof fn lemma_summ_same(p: spec_fn((nat, nat, nat)) -> bool, q: spec_fn((nat, nat, nat)) -> bool, o: Option<(nat, nat, nat)>, c: (nat, nat, nat))
    requires
        summ_ok(p, o, c),
        same_m(p, q),
    ensures
        summ_ok(q, o, c),
{
    if exists|m: (nat, nat, nat)| #[trigger] q(m) {
        let m = choose|m: (nat, nat, nat)| #[trigger] q(m);
        assert(p(m));
    }
    if o is Some {
        assert forall|k: int| 0 <= k < 3 implies {
            &&& forall|m: (nat, nat, nat)| #[trigger] q(m) ==> cl(comp(m, k), comp(c, k)) <= comp(o->Some_0, k)
            &&& exists|m: (nat, nat, nat)| #[trigger] q(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k)
        } by {
            assert forall|m: (nat, nat, nat)| #[trigger] q(m) implies cl(comp(m, k), comp(c, k)) <= comp(o->Some_0, k) by {
                assert(p(m));
            }
            let m = choose|m: (nat, nat, nat)| #[trigger] p(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k);
            assert(q(m));
        }
    }
}

/// The measure `u` alone.
pub open spec fn point_m(u: (nat, nat, nat)) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)| m == u
}

/// The summary of one measure within the caps is that measure.
proof fn lemma_point_summ(u: (nat, nat, nat), c: (nat, nat, nat))
    requires
        u.0 <= c.0 && u.1 <= c.1 && u.2 <= c.2,
    ensures
        summ_ok(point_m(u), Some(u), c),
{
    assert(point_m(u)(u));
    assert forall|k: int| 0 <= k < 3 implies {
        &&& forall|m: (nat, nat, nat)| #[trigger] point_m(u)(m) ==> cl(comp(m, k), comp(c, k)) <= comp(u, k)
        &&& exists|m: (nat, nat, nat)| #[trigger] point_m(u)(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(u, k)
    } by {
        assert(cl(comp(u, k), comp(c, k)) == comp(u, k));
    }
}

/// `combine_doc` is `combine2`.
proof fn lemma_combine_doc(a: (nat, nat, nat), b: (nat, nat, nat))
    ensures
        combine_doc(a, b) == combine2(a, b),
{
}

/// Combining one more measure at the end.
proof fn lemma_combine_push(ms: Seq<(nat, nat, nat)>, x: (nat, nat, nat))
    ensures
        combine_measures(ms.push(x)) == combine2(combine_measures(ms), x),
    decreases ms.len(),
{
    let p = ms.push(x);
    if ms.len() == 0 {
        assert(p.subrange(1, p.len() as int) =~= Seq::<(nat, nat, nat)>::empty());
        reveal_with_fuel(combine_measures, 2);
    } else {
        let rest = ms.subrange(1, ms.len() as int);
        lemma_combine_push(rest, x);
        assert(p.subrange(1, p.len() as int) =~= rest.push(x));
    }
}

/// The measures of the default roots `rs[0..k]`, combined (`dflt_measures` when `k` is all of
/// them).
pub open spec fn dflt_upto(rs: Seq<DefaultRoot>, k: int) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)|
        exists|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == k && (forall|i: int| 0 <= i < k ==> root_measure(rs[i], #[trigger] ms[i])) && m == combine_measures(ms)
}

/// The measures of one default root.
pub open spec fn root_p(r: DefaultRoot) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)| root_measure(r, m)
}

/// No default roots: the empty combination.
proof fn lemma_dflt_zero(rs: Seq<DefaultRoot>)
    ensures
        same_m(dflt_upto(rs, 0), point_m((0nat, 0nat, 0nat))),
{
    let e = Seq::<(nat, nat, nat)>::empty();
    assert(combine_measures(e) == (0nat, 0nat, 0nat));
    assert forall|m: (nat, nat, nat)| #![trigger dflt_upto(rs, 0)(m)] #![trigger point_m((0nat, 0nat, 0nat))(m)] dflt_upto(rs, 0)(m) <==> point_m(
        (0nat, 0nat, 0nat),
    )(m) by {
        if dflt_upto(rs, 0)(m) {
            let ms = choose|ms: Seq<(nat, nat, nat)>|
                #![trigger combine_measures(ms)]
                ms.len() == 0 && (forall|i: int| 0 <= i < 0 ==> root_measure(rs[i], #[trigger] ms[i])) && m == combine_measures(ms);
            assert(ms =~= e);
        }
        if m == (0nat, 0nat, 0nat) {
            assert(e.len() == 0 && m == combine_measures(e));
        }
    }
}

/// One more default root.
#[verifier::spinoff_prover]
proof fn lemma_dflt_step(rs: Seq<DefaultRoot>, k: int)
    requires
        0 <= k,
    ensures
        same_m(dflt_upto(rs, k + 1), comb(dflt_upto(rs, k), root_p(rs[k]))),
{
    assert forall|m: (nat, nat, nat)| #![trigger dflt_upto(rs, k + 1)(m)] #![trigger comb(dflt_upto(rs, k), root_p(rs[k]))(m)] dflt_upto(rs, k + 1)(m)
        <==> comb(dflt_upto(rs, k), root_p(rs[k]))(m) by {
        if dflt_upto(rs, k + 1)(m) {
            let ms = choose|ms: Seq<(nat, nat, nat)>|
                #![trigger combine_measures(ms)]
                ms.len() == k + 1 && (forall|i: int| 0 <= i < k + 1 ==> root_measure(rs[i], #[trigger] ms[i])) && m == combine_measures(ms);
            let ms0 = ms.subrange(0, k);
            assert(ms0.len() == k);
            assert(ms =~= ms0.push(ms[k]));
            lemma_combine_push(ms0, ms[k]);
            assert forall|i: int| 0 <= i < k implies root_measure(rs[i], #[trigger] ms0[i]) by {
                assert(ms0[i] == ms[i]);
            }
            assert(dflt_upto(rs, k)(combine_measures(ms0)));
            assert(root_p(rs[k])(ms[k]));
        }
        if comb(dflt_upto(rs, k), root_p(rs[k]))(m) {
            let (m1, m2) = choose|m1: (nat, nat, nat), m2: (nat, nat, nat)|
                #[trigger] dflt_upto(rs, k)(m1) && #[trigger] root_p(rs[k])(m2) && m == combine2(m1, m2);
            let ms0 = choose|ms: Seq<(nat, nat, nat)>|
                #![trigger combine_measures(ms)]
                ms.len() == k && (forall|i: int| 0 <= i < k ==> root_measure(rs[i], #[trigger] ms[i])) && m1 == combine_measures(ms);
            let ms = ms0.push(m2);
            lemma_combine_push(ms0, m2);
            assert forall|i: int| 0 <= i < k + 1 implies root_measure(rs[i], #[trigger] ms[i]) by {
                if i < k {
                    assert(ms[i] == ms0[i]);
                }
            }
        }
    }
}

/// The measures of a default root are those of its references, which are `ns0`.
proof fn lemma_root_p(r: DefaultRoot, ns0: Seq<RefT>)
    requires
        forall|ns: Seq<RefT>| #[trigger] attlist_default_refs()(r.3, ns) <==> ns == ns0,
    ensures
        same_m(root_p(r), msr(r.0, ns0)),
{
    assert(attlist_default_refs()(r.3, ns0));
    assert forall|m: (nat, nat, nat)| #![trigger root_p(r)(m)] #![trigger msr(r.0, ns0)(m)] root_p(r)(m) <==> msr(r.0, ns0)(m) by {
        if root_p(r)(m) {
            let (ns, f) = choose|ns: Seq<RefT>, f: nat| #[trigger] attlist_default_refs()(r.3, ns) && #[trigger] measures_of(measure_at(r.0, f), ns, m);
            assert(ns == ns0);
        }
        if msr(r.0, ns0)(m) {
            let f = choose|f: nat| #[trigger] measures_of(measure_at(r.0, f), ns0, m);
        }
    }
}

/// Executable: the summary of `dflt_upto(rts, rts.len())`, the measures of the default values,
/// capped by `b`, from the roots read as `dtd_roots_x` gives them.
fn dflt_summary(o: &[u32], Ghost(own): Ghost<Seq<u32>>, roots: &[RootX], Ghost(rts): Ghost<Seq<DefaultRoot>>, b: Budget) -> (r: Sx)
    requires
        roots_ok(roots@, rts, o@, own),
    ensures
        summ_ok(dflt_upto(rts, rts.len() as int), sv(r), caps_of(b)),
        le_c(sv(r), caps_of(b)),
{
    hide(attlist_default_refs);
    hide(root_measure);
    let c: (u128, u128, u128) = (b.max_depth as u128 + 1, b.max_count as u128 + 1, b.max_size as u128 + 1);
    let ghost cc = caps_of(b);
    let mut acc: Sx = Some((0, 0, 0));
    proof {
        assert(cv(c) == cc);
        lemma_point_summ((0nat, 0nat, 0nat), cc);
        lemma_dflt_zero(rts);
        lemma_summ_same(point_m((0nat, 0nat, 0nat)), dflt_upto(rts, 0), sv(acc), cc);
    }
    let mut k: usize = 0;
    while k < roots.len()
        invariant
            k <= roots@.len(),
            roots_ok(roots@, rts, o@, own),
            cv(c) == cc,
            cc == caps_of(b),
            caps_ok(c),
            summ_ok(dflt_upto(rts, k as int), sv(acc), cc),
            le_c(sv(acc), cc),
        decreases roots@.len() - k,
    {
        let (pl, _ol, _top, ref decl) = roots[k];
        proof {
            assert(roots@[k as int].0 <= o@.len());
            assert(rts[k as int] == (o@.subrange(0, pl as int), own.subrange(0, roots@[k as int].1 as int), roots@[k as int].2, decl@));
        }
        match attlist_default_refs_of(decl.as_slice()) {
            None => {
                proof {
                    let p = dflt_upto(rts, rts.len() as int);
                    assert forall|m: (nat, nat, nat)| !#[trigger] p(m) by {
                        if p(m) {
                            let ms = choose|ms: Seq<(nat, nat, nat)>|
                                #![trigger combine_measures(ms)]
                                ms.len() == rts.len() && (forall|i: int| 0 <= i < rts.len() ==> root_measure(rts[i], #[trigger] ms[i])) && m
                                    == combine_measures(ms);
                            assert(root_measure(rts[k as int], ms[k as int]));
                            reveal(root_measure);
                            let (ns, f) = choose|ns: Seq<RefT>, f: nat| #[trigger] attlist_default_refs()(rts[k as int].3, ns) && #[trigger] measures_of(
                                measure_at(rts[k as int].0, f),
                                ns,
                                m,
                            );
                            assert(attlist_default_refs()(decl@, ns));
                        }
                    }
                }
                return None;
            },
            Some(refs) => {
                let y = slice_subrange(o, 0, pl);
                let sk: Sx = if refs.is_empty() {
                    proof {
                        assert forall|m: (nat, nat, nat)| #![trigger msr(y@, refs_view(refs@))(m)] #![trigger point_m((0nat, 0nat, 0nat))(m)] msr(
                            y@,
                            refs_view(refs@),
                        )(m) <==> point_m((0nat, 0nat, 0nat))(m) by {
                            lemma_measures_of_empty(measure_at(y@, 0), refs_view(refs@), m);
                            if msr(y@, refs_view(refs@))(m) {
                                let f = choose|f: nat| #[trigger] measures_of(measure_at(y@, f), refs_view(refs@), m);
                                lemma_measures_of_empty(measure_at(y@, f), refs_view(refs@), m);
                            }
                            if m == (0nat, 0nat, 0nat) {
                                assert(measures_of(measure_at(y@, 0), refs_view(refs@), m));
                            }
                        }
                        lemma_point_summ((0nat, 0nat, 0nat), cc);
                        lemma_summ_same(point_m((0nat, 0nat, 0nat)), msr(y@, refs_view(refs@)), Some((0nat, 0nat, 0nat)), cc);
                    }
                    Some((0, 0, 0))
                } else {
                    let (names, rtx) = internal_entities_of(y);
                    let t = tables_of(Ghost(y@), names, rtx);
                    split_summary(Ghost(y@), &t, refs.as_slice(), b)
                };
                let ghost a0 = acc;
                acc = join_sx(acc, sk, c);
                proof {
                    lemma_root_p(rts[k as int], refs_view(refs@));
                    lemma_summ_same(msr(y@, refs_view(refs@)), root_p(rts[k as int]), sv(sk), cc);
                    lemma_comb_summ(dflt_upto(rts, k as int), root_p(rts[k as int]), sv(a0), sv(sk), cc);
                    lemma_dflt_step(rts, k as int);
                    lemma_summ_same(comb(dflt_upto(rts, k as int), root_p(rts[k as int])), dflt_upto(rts, k as int + 1), sv(acc), cc);
                }
            },
        }
        k += 1;
    }
    acc
}

/// The measures of the default values (`dflt_measures`).
pub open spec fn dflt_p(s: Seq<u32>, x: Seq<u32>) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)| dflt_measures(s, x, m)
}

/// The measures of the document whose internal subset `x` reads with the measure `u`, whose
/// default values' are `dflt_measures`, and whose element's roots are `ns` (`doc_measures`).
pub open spec fn doc_part(s: Seq<u32>, x: Seq<u32>, ns: Seq<RefT>, u: (nat, nat, nat)) -> spec_fn((nat, nat, nat)) -> bool {
    comb(comb(point_m(u), dflt_p(s, x)), msr(dtd_text(s, x), ns))
}

/// The measure of a successful reading, else zero.
pub open spec fn ok_m(r: ReadB) -> (nat, nat, nat) {
    match r {
        ReadB::Ok(_, _, u) => u,
        _ => (0nat, 0nat, 0nat),
    }
}

/// Some split of `s` with the internal subset `x`, whose budgeted reading succeeds, has a
/// measure over the limit `l` of `b` (decisions 0008 and 0009).
#[verifier::opaque]
pub open spec fn x_exceeds(l: Limit, s: Seq<u32>, x: Seq<u32>, b: Budget) -> bool {
    dtd_read_b(doc_standalone(s), budget_lim(b), x) is Ok && exists|i: int, j: int, ns: Seq<RefT>, m: (nat, nat, nat)|
        #[trigger] doc_split_raw(s, x, i, j) && #[trigger] element_refs()(s.subrange(i, j), ns) && #[trigger] doc_part(
            s,
            x,
            ns,
            ok_m(dtd_read_b(doc_standalone(s), budget_lim(b), x)),
        )(m) && over(l, m, b)
}

/// A non-empty internal subset with a split over a limit is at a candidate position.
#[verifier::spinoff_prover]
proof fn lemma_x_exceeds_position(l: Limit, s: Seq<u32>, x: Seq<u32>, b: Budget)
    requires
        x.len() > 0,
        x_exceeds(l, s, x, b),
    ensures
        exists|a: int| #[trigger] subset_at(s, a, a + x.len()) && s.subrange(a, a + x.len()) == x,
{
    reveal(x_exceeds);
    let u = ok_m(dtd_read_b(doc_standalone(s), budget_lim(b), x));
    let (i, j, ns, m) = choose|i: int, j: int, ns: Seq<RefT>, m: (nat, nat, nat)|
        #[trigger] doc_split_raw(s, x, i, j) && #[trigger] element_refs()(s.subrange(i, j), ns) && #[trigger] doc_part(s, x, ns, u)(m) && over(l, m, b);
    assert(prolog_with(x)(s.subrange(0, i)));
    assert(any_str()(s.subrange(i, s.len() as int)));
    assert(s.subrange(0, s.len() as int) =~= s);
    assert(cat(prolog_with(x), any_str())(s));
    lemma_subset_position_with(s, x, any_str());
}

/// The three limits at once.
pub open spec fn lim3(s: Seq<u32>, x: Seq<u32>, b: Budget, r: (bool, bool, bool)) -> bool {
    &&& r.0 == x_exceeds(Limit::EntityExpansionDepth, s, x, b)
    &&& r.1 == x_exceeds(Limit::EntityExpansionCount, s, x, b)
    &&& r.2 == x_exceeds(Limit::EntityExpansionSize, s, x, b)
}

/// `exceeds` is a union over the internal subsets, when every reading succeeds.
proof fn lemma_exceeds_x(s: Seq<u32>, b: Budget, l: Limit)
    requires
        all_ok(s, b),
    ensures
        exceeds(s, b, l) <==> exists|x: Seq<u32>| #[trigger] x_exceeds(l, s, x, b),
{
    hide(dflt_measures);
    reveal(all_ok);
    reveal(x_exceeds);
    let sa = doc_standalone(s);
    let lb = budget_lim(b);
    if exceeds(s, b, l) {
        let m = choose|m: (nat, nat, nat)| #[trigger] doc_measures(s, m) && over(l, m, b);
        let (x, i, j, ns, f, md, mdf, me) = choose|
            x0: Seq<u32>,
            i: int,
            j: int,
            ns: Seq<RefT>,
            f: nat,
            md: (nat, nat, nat),
            mdf: (nat, nat, nat),
            me: (nat, nat, nat),
        |
            #![trigger doc_split_raw(s, x0, i, j), measures_of(measure_at(dtd_text(s, x0), f), ns, me), dtd_measure(s, x0, md), dflt_measures(s, x0, mdf)]
            doc_split_raw(s, x0, i, j) && dtd_measure(s, x0, md) && dflt_measures(s, x0, mdf) && element_refs()(s.subrange(i, j), ns)
                && measures_of(measure_at(dtd_text(s, x0), f), ns, me) && m == combine_doc(combine_doc(md, mdf), me);
        let lim1 = choose|lim: (nat, nat, nat)|
            match #[trigger] dtd_read_b(sa, lim, x) {
                ReadB::Ok(_, _, u) => u == md,
                _ => false,
            };
        lemma_element_refs_iff(s.subrange(i, j));
        assert(dtd_read_b(sa, lb, x) is Ok);
        lemma_dtd_read_b_same(sa, lim1, lb, x);
        let u = ok_m(dtd_read_b(sa, lb, x));
        assert(u == md);
        lemma_combine_doc(md, mdf);
        lemma_combine_doc(combine_doc(md, mdf), me);
        let m1 = combine2(u, mdf);
        assert(point_m(u)(u));
        assert(dflt_p(s, x)(mdf));
        assert(comb(point_m(u), dflt_p(s, x))(m1));
        assert(msr(dtd_text(s, x), ns)(me));
        assert(doc_part(s, x, ns, u)(m));
        assert(x_exceeds(l, s, x, b));
    }
    if exists|x: Seq<u32>| #[trigger] x_exceeds(l, s, x, b) {
        let x = choose|x: Seq<u32>| #[trigger] x_exceeds(l, s, x, b);
        let u = ok_m(dtd_read_b(sa, lb, x));
        let (i, j, ns, m) = choose|i: int, j: int, ns: Seq<RefT>, m: (nat, nat, nat)|
            #[trigger] doc_split_raw(s, x, i, j) && #[trigger] element_refs()(s.subrange(i, j), ns) && #[trigger] doc_part(s, x, ns, u)(m) && over(l, m, b);
        let (m1, me) = choose|m1: (nat, nat, nat), me: (nat, nat, nat)|
            #[trigger] comb(point_m(u), dflt_p(s, x))(m1) && #[trigger] msr(dtd_text(s, x), ns)(me) && m == combine2(m1, me);
        let (u2, mdf) = choose|u2: (nat, nat, nat), mdf: (nat, nat, nat)|
            #[trigger] point_m(u)(u2) && #[trigger] dflt_p(s, x)(mdf) && m1 == combine2(u2, mdf);
        let f = choose|f: nat| #[trigger] measures_of(measure_at(dtd_text(s, x), f), ns, me);
        lemma_dtd_read_b_within(sa, lb, x);
        assert(dtd_measure(s, x, u));
        assert(dflt_measures(s, x, mdf));
        lemma_combine_doc(u, mdf);
        lemma_combine_doc(combine_doc(u, mdf), me);
        assert(doc_measures(s, combine_doc(combine_doc(u, mdf), me)));
    }
}

/// The capped summary `o` of a document's measures decides each limit.
fn flags_of(o: Sx, b: Budget) -> (r: (bool, bool, bool))
    ensures
        r.0 == (sv(o) is Some && comp(sv(o)->Some_0, 0) > comp(caps_of(b), 0) - 1),
        r.1 == (sv(o) is Some && comp(sv(o)->Some_0, 1) > comp(caps_of(b), 1) - 1),
        r.2 == (sv(o) is Some && comp(sv(o)->Some_0, 2) > comp(caps_of(b), 2) - 1),
{
    match o {
        None => (false, false, false),
        Some(t) => (t.0 > b.max_depth as u128, t.1 > b.max_count as u128, t.2 > b.max_size as u128),
    }
}

/// Executable: the limits of `b` that some split of `s` with the internal subset `x` exceeds,
/// with the measures of reading `x` (decision 0008) and of its default values (decision 0009)
/// counted.
fn x_limits(s: &[u32], tel: &[Vec<bool>], x: &[u32], sa: bool, b: Budget) -> (r: (bool, bool, bool))
    requires
        p_document()(s@),
        sa == doc_standalone(s@),
        tel@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
    ensures
        lim3(s@, x@, b, r),
{
    hide(dflt_measures);
    hide(doc_part);
    // Without a split, no limit counts: skip the read.
    let ps = splits_with(s, tel, x);
    let _sl = s.len();
    if ps.is_empty() {
        proof {
            reveal(x_exceeds);
            assert forall|i: int, j: int, ns: Seq<RefT>| #[trigger] doc_split_raw(s@, x@, i, j) && #[trigger] element_refs()(s@.subrange(i, j), ns) implies false by {
                lemma_element_refs_iff(s@.subrange(i, j));
                lemma_dsplit(s@, x@, i, j);
                assert(dsplit(s@, x@, i, j));
                assert(exists|q: int| 0 <= q < ps@.len() && ps@[q] == (i as usize, j as usize));
            }
        }
        return (false, false, false);
    }
    let lim = (b.max_depth, b.max_count, b.max_size);
    let rd = dtd_read_bx(sa, lim, x);
    proof {
        assert(mv(lim) == budget_lim(b));
        lemma_dtd_read_b_within(sa, mv(lim), x@);
    }
    let u = match rd {
        ReadBX::Ok(_, _, u) => u,
        _ => {
            proof {
                reveal(x_exceeds);
            }
            return (false, false, false);
        },
    };
    let ghost ug = ok_m(dtd_read_b(doc_standalone(s@), budget_lim(b), x@));
    let c: (u128, u128, u128) = (b.max_depth as u128 + 1, b.max_count as u128 + 1, b.max_size as u128 + 1);
    let ghost cc = caps_of(b);
    let su: Sx = Some((u.0 as u128, u.1 as u128, u.2 as u128));
    proof {
        assert(cv(c) == cc);
        assert(ug == mv(u));
        assert(sv(su) == Some(ug));
        lemma_point_summ(ug, cc);
    }
    // The default values' measures (decision 0009).
    let ghost rts = dtd_roots(sa, x@);
    let (rr, roots, _own) = dtd_roots_x(sa, x);
    let sd: Sx = match rr {
        ReadX::Ok(o, _) => dflt_summary(o.as_slice(), Ghost(_own@), roots.as_slice(), Ghost(rts), b),
        _ => {
            proof {
                assert(rts.len() == 0);
                lemma_dflt_zero(rts);
                lemma_point_summ((0nat, 0nat, 0nat), cc);
                lemma_summ_same(point_m((0nat, 0nat, 0nat)), dflt_upto(rts, 0), Some((0nat, 0nat, 0nat)), cc);
            }
            Some((0, 0, 0))
        },
    };
    let sud = join_sx(su, sd, c);
    proof {
        let pd = dflt_p(s@, x@);
        reveal(dflt_measures);
        assert(same_m(dflt_upto(rts, rts.len() as int), pd));
        lemma_summ_same(dflt_upto(rts, rts.len() as int), pd, sv(sd), cc);
        lemma_comb_summ(point_m(ug), pd, sv(su), sv(sd), cc);
    }
    let d = dtd_text_of(sa, x, Ghost(s@));
    let (names, rtx) = internal_entities_of(&d);
    let t = tables_of(Ghost(d@), names, rtx);
    let mut acc = (false, false, false);
    let mut q: usize = 0;
    while q < ps.len()
        invariant
            d@ == dtd_text(s@, x@),
            tables_ok(d@, t.names@, t.rts@, t.rc@, t.ra@),
            forall|q: int| 0 <= q < ps@.len() ==> dsplit(s@, x@, #[trigger] ps@[q].0 as int, ps@[q].1 as int) && p_element()(s@.subrange(ps@[q].0 as int, ps@[q].1 as int)),
            q <= ps@.len(),
            cv(c) == cc,
            cc == caps_of(b),
            caps_ok(c),
            ug == ok_m(dtd_read_b(doc_standalone(s@), budget_lim(b), x@)),
            dtd_read_b(doc_standalone(s@), budget_lim(b), x@) is Ok,
            summ_ok(comb(point_m(ug), dflt_p(s@, x@)), sv(sud), cc),
            le_c(sv(sud), cc),
            acc.0 ==> x_exceeds(Limit::EntityExpansionDepth, s@, x@, b),
            acc.1 ==> x_exceeds(Limit::EntityExpansionCount, s@, x@, b),
            acc.2 ==> x_exceeds(Limit::EntityExpansionSize, s@, x@, b),
            forall|q2: int, ns: Seq<RefT>, l: Limit|
                0 <= q2 < q && #[trigger] element_refs()(s@.subrange(ps@[q2].0 as int, ps@[q2].1 as int), ns) && (exists|m: (nat, nat, nat)|
                    #[trigger] doc_part(s@, x@, ns, ug)(m) && over(l, m, b)) ==> #[trigger] lim_of(acc, l),
        decreases ps@.len() - q,
    {
        let (i, j) = ps[q];
        proof {
            lemma_dsplit(s@, x@, i as int, j as int);
        }
        let roots_e = element_refs_known(slice_subrange(s, i, j));
        let se = split_summary(Ghost(d@), &t, roots_e.as_slice(), b);
        let tot = join_sx(sud, se, c);
        let fl = flags_of(tot, b);
        let ghost a0 = acc;
        acc = or3(acc, fl);
        proof {
            let ns = refs_view(roots_e@);
            reveal(doc_part);
            lemma_comb_summ(comb(point_m(ug), dflt_p(s@, x@)), msr(d@, ns), sv(sud), sv(se), cc);
            assert(doc_part(s@, x@, ns, ug) == comb(comb(point_m(ug), dflt_p(s@, x@)), msr(d@, ns)));
            lemma_summ_over(doc_part(s@, x@, ns, ug), sv(tot), b, Limit::EntityExpansionDepth);
            lemma_summ_over(doc_part(s@, x@, ns, ug), sv(tot), b, Limit::EntityExpansionCount);
            lemma_summ_over(doc_part(s@, x@, ns, ug), sv(tot), b, Limit::EntityExpansionSize);
            assert(element_refs()(s@.subrange(i as int, j as int), ns));
            reveal(x_exceeds);
            assert forall|l: Limit| lim_of(fl, l) implies x_exceeds(l, s@, x@, b) by {
                lemma_lim_of(fl, sv(tot), b, l);
                let m = choose|m: (nat, nat, nat)| #[trigger] doc_part(s@, x@, ns, ug)(m) && over(l, m, b);
                assert(doc_split_raw(s@, x@, i as int, j as int));
            }
            assert forall|q2: int, ns2: Seq<RefT>, l: Limit|
                0 <= q2 < q + 1 && #[trigger] element_refs()(s@.subrange(ps@[q2].0 as int, ps@[q2].1 as int), ns2) && (exists|m: (nat, nat, nat)|
                    #[trigger] doc_part(s@, x@, ns2, ug)(m) && over(l, m, b)) implies #[trigger] lim_of(acc, l) by {
                if q2 == q as int {
                    assert(ps@[q2] == (i, j));
                    assert(ns2 == ns);
                    lemma_lim_of(fl, sv(tot), b, l);
                } else {
                    assert(lim_of(a0, l));
                }
            }
        }
        q += 1;
    }
    proof {
        reveal(x_exceeds);
        assert forall|l: Limit| x_exceeds(l, s@, x@, b) implies lim_of(acc, l) by {
            let (i, j, ns, m) = choose|i: int, j: int, ns: Seq<RefT>, m: (nat, nat, nat)|
                #[trigger] doc_split_raw(s@, x@, i, j) && #[trigger] element_refs()(s@.subrange(i, j), ns) && #[trigger] doc_part(s@, x@, ns, ug)(m) && over(
                    l,
                    m,
                    b,
                );
            lemma_element_refs_iff(s@.subrange(i, j));
            lemma_dsplit(s@, x@, i, j);
            assert(dsplit(s@, x@, i, j));
            let q2 = choose|q2: int| 0 <= q2 < ps@.len() && ps@[q2] == (i as usize, j as usize);
            assert(ps@[q2].0 as int == i && ps@[q2].1 as int == j);
            assert(element_refs()(s@.subrange(ps@[q2].0 as int, ps@[q2].1 as int), ns));
        }
        assert(lim_of(acc, Limit::EntityExpansionDepth) == acc.0);
        assert(lim_of(acc, Limit::EntityExpansionCount) == acc.1);
        assert(lim_of(acc, Limit::EntityExpansionSize) == acc.2);
    }
    acc
}

/// The measures of a document (`doc_measures`) are those of its one split, when its budgeted
/// reading succeeds: `doc_part` with the references `ns` of its document element.
#[verifier::spinoff_prover]
proof fn lemma_doc_part_iff(s: Seq<u32>, x: Seq<u32>, i: int, j: int, ns: Seq<RefT>, b: Budget, m: (nat, nat, nat))
    requires
        doc_split_raw(s, x, i, j),
        p_element()(s.subrange(i, j)),
        forall|ns2: Seq<RefT>| #[trigger] element_refs()(s.subrange(i, j), ns2) <==> ns2 == ns,
        dtd_read_b(doc_standalone(s), budget_lim(b), x) is Ok,
    ensures
        doc_measures(s, m) <==> doc_part(s, x, ns, ok_m(dtd_read_b(doc_standalone(s), budget_lim(b), x)))(m),
{
    hide(dflt_measures);
    let sa = doc_standalone(s);
    let lb = budget_lim(b);
    let u = ok_m(dtd_read_b(sa, lb, x));
    if doc_measures(s, m) {
        let (x1, i1, j1, ns1, f, md, mdf, me) = choose|
            x0: Seq<u32>,
            i: int,
            j: int,
            ns: Seq<RefT>,
            f: nat,
            md: (nat, nat, nat),
            mdf: (nat, nat, nat),
            me: (nat, nat, nat),
        |
            #![trigger doc_split_raw(s, x0, i, j), measures_of(measure_at(dtd_text(s, x0), f), ns, me), dtd_measure(s, x0, md), dflt_measures(s, x0, mdf)]
            doc_split_raw(s, x0, i, j) && dtd_measure(s, x0, md) && dflt_measures(s, x0, mdf) && element_refs()(s.subrange(i, j), ns)
                && measures_of(measure_at(dtd_text(s, x0), f), ns, me) && m == combine_doc(combine_doc(md, mdf), me);
        lemma_element_refs_iff(s.subrange(i1, j1));
        crate::interp::split::lemma_doc_split_unique(s, x, i, j, x1, i1, j1);
        assert(ns1 == ns);
        let lim1 = choose|lim: (nat, nat, nat)|
            match #[trigger] dtd_read_b(sa, lim, x) {
                ReadB::Ok(_, _, u) => u == md,
                _ => false,
            };
        lemma_dtd_read_b_same(sa, lim1, lb, x);
        assert(u == md);
        lemma_combine_doc(md, mdf);
        lemma_combine_doc(combine_doc(md, mdf), me);
        let m1 = combine2(u, mdf);
        assert(point_m(u)(u));
        assert(dflt_p(s, x)(mdf));
        assert(comb(point_m(u), dflt_p(s, x))(m1));
        assert(msr(dtd_text(s, x), ns)(me));
    }
    if doc_part(s, x, ns, u)(m) {
        let (m1, me) = choose|m1: (nat, nat, nat), me: (nat, nat, nat)|
            #[trigger] comb(point_m(u), dflt_p(s, x))(m1) && #[trigger] msr(dtd_text(s, x), ns)(me) && m == combine2(m1, me);
        let (u2, mdf) = choose|u2: (nat, nat, nat), mdf: (nat, nat, nat)|
            #[trigger] point_m(u)(u2) && #[trigger] dflt_p(s, x)(mdf) && m1 == combine2(u2, mdf);
        let f = choose|f: nat| #[trigger] measures_of(measure_at(dtd_text(s, x), f), ns, me);
        assert(element_refs()(s.subrange(i, j), ns));
        assert(dtd_measure(s, x, u));
        assert(dflt_measures(s, x, mdf));
        lemma_combine_doc(u, mdf);
        lemma_combine_doc(combine_doc(u, mdf), me);
        assert(doc_measures(s, combine_doc(combine_doc(u, mdf), me)));
    }
}

/// `lemma_doc_part_iff` for every measure.
proof fn lemma_doc_part_all(s: Seq<u32>, x: Seq<u32>, i: int, j: int, ns: Seq<RefT>, b: Budget)
    requires
        doc_split_raw(s, x, i, j),
        p_element()(s.subrange(i, j)),
        forall|ns2: Seq<RefT>| #[trigger] element_refs()(s.subrange(i, j), ns2) <==> ns2 == ns,
        dtd_read_b(doc_standalone(s), budget_lim(b), x) is Ok,
    ensures
        forall|m: (nat, nat, nat)| #[trigger] doc_part(s, x, ns, ok_m(dtd_read_b(doc_standalone(s), budget_lim(b), x)))(m) <==> doc_measures(s, m),
{
    assert forall|m: (nat, nat, nat)| #[trigger] doc_part(s, x, ns, ok_m(dtd_read_b(doc_standalone(s), budget_lim(b), x)))(m) <==> doc_measures(s, m) by {
        lemma_doc_part_iff(s, x, i, j, ns, b, m);
    }
}

/// Executable: the summary of the measures of reading the internal subset `x` with the budget and
/// of the default values (`comb(point_m(..), dflt_p(..))`), when the budgeted reading succeeds.
#[verifier::spinoff_prover]
fn head_summary(Ghost(s): Ghost<Seq<u32>>, x: &[u32], sa: bool, b: Budget) -> (r: Sx)
    requires
        sa == doc_standalone(s),
        dtd_read_b(doc_standalone(s), budget_lim(b), x@) is Ok,
    ensures
        summ_ok(comb(point_m(ok_m(dtd_read_b(doc_standalone(s), budget_lim(b), x@))), dflt_p(s, x@)), sv(r), caps_of(b)),
        le_c(sv(r), caps_of(b)),
{
    hide(dflt_measures);
    let lim = (b.max_depth, b.max_count, b.max_size);
    let rd = dtd_read_bx(sa, lim, x);
    proof {
        assert(mv(lim) == budget_lim(b));
        lemma_dtd_read_b_within(sa, mv(lim), x@);
    }
    let u = match rd {
        ReadBX::Ok(_, _, u) => u,
        _ => {
            proof {
                assert(false);
            }
            (0, 0, 0)
        },
    };
    let ghost ug = ok_m(dtd_read_b(doc_standalone(s), budget_lim(b), x@));
    let c: (u128, u128, u128) = (b.max_depth as u128 + 1, b.max_count as u128 + 1, b.max_size as u128 + 1);
    let ghost cc = caps_of(b);
    let su: Sx = Some((u.0 as u128, u.1 as u128, u.2 as u128));
    proof {
        assert(cv(c) == cc);
        assert(ug == mv(u));
        assert(sv(su) == Some(ug));
        lemma_point_summ(ug, cc);
    }
    let ghost rts = dtd_roots(sa, x@);
    let (rr, roots, _own) = dtd_roots_x(sa, x);
    let sd: Sx = match rr {
        ReadX::Ok(o, _) => dflt_summary(o.as_slice(), Ghost(_own@), roots.as_slice(), Ghost(rts), b),
        _ => {
            proof {
                assert(rts.len() == 0);
                lemma_dflt_zero(rts);
                lemma_point_summ((0nat, 0nat, 0nat), cc);
                lemma_summ_same(point_m((0nat, 0nat, 0nat)), dflt_upto(rts, 0), Some((0nat, 0nat, 0nat)), cc);
            }
            Some((0, 0, 0))
        },
    };
    let sud = join_sx(su, sd, c);
    proof {
        let pd = dflt_p(s, x@);
        reveal(dflt_measures);
        assert(same_m(dflt_upto(rts, rts.len() as int), pd));
        lemma_summ_same(dflt_upto(rts, rts.len() as int), pd, sv(sd), cc);
        lemma_comb_summ(point_m(ug), pd, sv(su), sv(sd), cc);
    }
    sud
}

/// Executable: the summary of the measures of the document `s` (`doc_measures`), capped by `b`,
/// given its one split (`x`, `s[i..j]`) and that its budgeted reading succeeds.
#[verifier::spinoff_prover]
pub fn doc_summary(s: &[u32], x: &[u32], i: usize, j: usize, sa: bool, b: Budget) -> (r: Sx)
    requires
        i <= j <= s@.len(),
        sa == doc_standalone(s@),
        doc_split_raw(s@, x@, i as int, j as int),
        p_element()(s@.subrange(i as int, j as int)),
        dtd_read_b(doc_standalone(s@), budget_lim(b), x@) is Ok,
    ensures
        summ_ok(|m: (nat, nat, nat)| doc_measures(s@, m), sv(r), caps_of(b)),
        le_c(sv(r), caps_of(b)),
{
    hide(dflt_measures);
    hide(doc_part);
    hide(doc_measures);
    hide(dtd_text);
    let ghost ug = ok_m(dtd_read_b(doc_standalone(s@), budget_lim(b), x@));
    let c: (u128, u128, u128) = (b.max_depth as u128 + 1, b.max_count as u128 + 1, b.max_size as u128 + 1);
    let ghost cc = caps_of(b);
    proof {
        assert(cv(c) == cc);
    }
    let sud = head_summary(Ghost(s@), x, sa, b);
    let d = dtd_text_of(sa, x, Ghost(s@));
    let (names, rtx) = internal_entities_of(&d);
    let t = tables_of(Ghost(d@), names, rtx);
    let roots_e = element_refs_known(slice_subrange(s, i, j));
    let se = split_summary(Ghost(d@), &t, roots_e.as_slice(), b);
    let tot = join_sx(sud, se, c);
    proof {
        let ns = refs_view(roots_e@);
        reveal(doc_part);
        lemma_comb_summ(comb(point_m(ug), dflt_p(s@, x@)), msr(d@, ns), sv(sud), sv(se), cc);
        assert(doc_part(s@, x@, ns, ug) == comb(comb(point_m(ug), dflt_p(s@, x@)), msr(d@, ns)));
        lemma_doc_part_all(s@, x@, i as int, j as int, ns, b);
        crate::interp::measure::lemma_summ_ext(doc_part(s@, x@, ns, ug), |m: (nat, nat, nat)| doc_measures(s@, m), sv(tot), cc);
    }
    tot
}

/// The flags of a summary, per limit.
proof fn lemma_lim_of(fl: (bool, bool, bool), o: Option<(nat, nat, nat)>, b: Budget, l: Limit)
    requires
        fl.0 == (o is Some && comp(o->Some_0, 0) > comp(caps_of(b), 0) - 1),
        fl.1 == (o is Some && comp(o->Some_0, 1) > comp(caps_of(b), 1) - 1),
        fl.2 == (o is Some && comp(o->Some_0, 2) > comp(caps_of(b), 2) - 1),
    ensures
        lim_of(fl, l) == (o is Some && comp(o->Some_0, limit_comp(l)) > comp(caps_of(b), limit_comp(l)) - 1),
{
    match l {
        Limit::EntityExpansionDepth => {},
        Limit::EntityExpansionCount => {},
        Limit::EntityExpansionSize => {},
    }
}

/// The flag of the limit `l`.
pub open spec fn lim_of(r: (bool, bool, bool), l: Limit) -> bool {
    match l {
        Limit::EntityExpansionDepth => r.0,
        Limit::EntityExpansionCount => r.1,
        Limit::EntityExpansionSize => r.2,
    }
}

/// The limits `acc` reports are each exceeded with some internal subset.
pub open spec fn lims_sound(acc: (bool, bool, bool), s: Seq<u32>, b: Budget) -> bool {
    &&& acc.0 ==> exists|x: Seq<u32>| #[trigger] x_exceeds(Limit::EntityExpansionDepth, s, x, b)
    &&& acc.1 ==> exists|x: Seq<u32>| #[trigger] x_exceeds(Limit::EntityExpansionCount, s, x, b)
    &&& acc.2 ==> exists|x: Seq<u32>| #[trigger] x_exceeds(Limit::EntityExpansionSize, s, x, b)
}

/// `acc` reports every limit the internal subset `x` exceeds.
pub open spec fn lims_cover(acc: (bool, bool, bool), s: Seq<u32>, x: Seq<u32>, b: Budget) -> bool {
    &&& x_exceeds(Limit::EntityExpansionDepth, s, x, b) ==> acc.0
    &&& x_exceeds(Limit::EntityExpansionCount, s, x, b) ==> acc.1
    &&& x_exceeds(Limit::EntityExpansionSize, s, x, b) ==> acc.2
}

fn or3(a: (bool, bool, bool), r: (bool, bool, bool)) -> (o: (bool, bool, bool))
    ensures
        o == (a.0 || r.0, a.1 || r.1, a.2 || r.2),
{
    (a.0 || r.0, a.1 || r.1, a.2 || r.2)
}

/// Executable: the limits of the budget `b` that the document `s` exceeds, `(depth, count,
/// size)` (`exceeds`).
fn expansion_limits(s: &[u32], tel: &[Vec<bool>], b: Budget) -> (r: (bool, bool, bool))
    requires
        all_ok(s@, b),
        p_document()(s@),
        tel@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
    ensures
        r.0 == exceeds(s@, b, Limit::EntityExpansionDepth),
        r.1 == exceeds(s@, b, Limit::EntityExpansionCount),
        r.2 == exceeds(s@, b, Limit::EntityExpansionSize),
{
    let empty: &[u32] = &[];
    let sa = is_doc_standalone(s);
    let mut acc = x_limits(s, tel, empty, sa, b);
    proof {
        assert(empty@ =~= Seq::<u32>::empty());
    }
    let tcp = cp_wtable(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tcp@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] tcp@[k]).wf() && is_ends(s@, k, p_cp(), tcp@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { tcp[k2].copy() };
    assert forall|k2: usize| k2 <= s@.len() implies #[trigger] cp.requires((s, k2)) by {}
    proof {
        assert forall|a2: int, b2: int| a2 <= 0 && #[trigger] subset_at(s@, a2, b2) implies lims_cover(acc, s@, s@.subrange(a2, b2), b) by {
            lemma_subset_at_open(s@, a2, b2);
        }
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            p_document()(s@),
            sa == doc_standalone(s@),
            tel@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
            i <= s@.len(),
            s@.len() < usize::MAX,
            wends_fn_at(&cp, s, p_cp()),
            lims_sound(acc, s@, b),
            lims_cover(acc, s@, Seq::<u32>::empty(), b),
            forall|a2: int, b2: int| a2 <= i && #[trigger] subset_at(s@, a2, b2) ==> lims_cover(acc, s@, s@.subrange(a2, b2), b),
        decreases s@.len() - i,
    {
        let a = i + 1;
        if s[i] == 0x5B {
            let e1 = w_int_subset_c(s, a, &cp);
            let e2 = w_int_subset_without_pe_c(s, a, &cp);
            let mut bb: usize = a;
            proof {
                assert forall|b2: int| b2 < bb && #[trigger] subset_at(s@, a as int, b2) implies lims_cover(acc, s@, s@.subrange(a as int, b2), b) by {
                    lemma_subset_at_open(s@, a as int, b2);
                }
            }
            while bb < s.len()
                invariant
                    p_document()(s@),
                    sa == doc_standalone(s@),
                    tel@.len() == s@.len() + 1,
                    forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
                    a == i + 1,
                    i < s@.len(),
                    a <= bb <= s@.len(),
                    s@.len() < usize::MAX,
                    wends_fn_at(&cp, s, p_cp()),
                    is_ends(s@, a as int, p_int_subset(), e1@),
                    is_ends(s@, a as int, int_subset_without_pe(), e2@),
                    lims_sound(acc, s@, b),
                    lims_cover(acc, s@, Seq::<u32>::empty(), b),
                    forall|a2: int, b2: int| a2 <= i && #[trigger] subset_at(s@, a2, b2) ==> lims_cover(acc, s@, s@.subrange(a2, b2), b),
                    forall|b2: int| b2 < bb && #[trigger] subset_at(s@, a as int, b2) ==> lims_cover(acc, s@, s@.subrange(a as int, b2), b),
                decreases s@.len() - bb,
            {
                if bb > a && (e1.get(bb) || e2.get(bb)) && s[bb] == 0x5D {
                    let x = slice_subrange(s, a, bb);
                    let r = x_limits(s, tel, x, sa, b);
                    acc = or3(acc, r);
                }
                proof {
                    assert forall|b2: int| b2 < bb + 1 && #[trigger] subset_at(s@, a as int, b2) implies lims_cover(acc, s@, s@.subrange(a as int, b2), b) by {
                        if b2 == bb {
                            lemma_subset_at_ends(s@, a as int, b2, e1@, e2@);
                            if b2 == a {
                                assert(s@.subrange(a as int, b2) =~= Seq::<u32>::empty());
                            }
                        }
                    }
                }
                bb += 1;
            }
            proof {
                assert forall|a2: int, b2: int| a2 <= i + 1 && #[trigger] subset_at(s@, a2, b2) implies lims_cover(acc, s@, s@.subrange(a2, b2), b) by {
                    if a2 == i + 1 {
                        lemma_subset_at_open(s@, a2, b2);
                    }
                }
            }
        } else {
            proof {
                assert forall|a2: int, b2: int| a2 <= i + 1 && #[trigger] subset_at(s@, a2, b2) implies lims_cover(acc, s@, s@.subrange(a2, b2), b) by {
                    if a2 == i + 1 {
                        lemma_subset_at_open(s@, a2, b2);
                    }
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|a2: int, b2: int| #[trigger] subset_at(s@, a2, b2) implies lims_cover(acc, s@, s@.subrange(a2, b2), b) by {
            lemma_subset_at_open(s@, a2, b2);
        }
        lemma_lims_end(s@, b, acc, Limit::EntityExpansionDepth, acc.0);
        lemma_lims_end(s@, b, acc, Limit::EntityExpansionCount, acc.1);
        lemma_lims_end(s@, b, acc, Limit::EntityExpansionSize, acc.2);
    }
    acc
}

/// Every internal subset was a candidate, so `acc` reports exactly the limits exceeded.
proof fn lemma_lims_end(s: Seq<u32>, b: Budget, acc: (bool, bool, bool), l: Limit, seen: bool)
    requires
        all_ok(s, b),
        seen == match l {
            Limit::EntityExpansionDepth => acc.0,
            Limit::EntityExpansionCount => acc.1,
            Limit::EntityExpansionSize => acc.2,
        },
        lims_sound(acc, s, b),
        lims_cover(acc, s, Seq::<u32>::empty(), b),
        forall|a2: int, b2: int| #[trigger] subset_at(s, a2, b2) ==> lims_cover(acc, s, s.subrange(a2, b2), b),
    ensures
        seen == exceeds(s, b, l),
{
    lemma_exceeds_x(s, b, l);
    if exists|x: Seq<u32>| #[trigger] x_exceeds(l, s, x, b) {
        let x = choose|x: Seq<u32>| #[trigger] x_exceeds(l, s, x, b);
        if x.len() == 0 {
            assert(x =~= Seq::<u32>::empty());
        } else {
            lemma_x_exceeds_position(l, s, x, b);
            let a2 = choose|a2: int| #[trigger] subset_at(s, a2, a2 + x.len()) && s.subrange(a2, a2 + x.len()) == x;
            assert(lims_cover(acc, s, s.subrange(a2, a2 + x.len()), b));
        }
    }
}

/// `spec_expansion_result` in terms of `constraint`.
proof fn lemma_result_shape(s: Seq<u32>, b: Budget)
    ensures
        spec_expansion_result(s, b) == if !p_document()(s) {
            ExpansionResult::NotWellFormed(Rule::P1Document)
        } else if doc_event(s, b, 0) {
            ExpansionResult::NotWellFormed(Rule::WfcEntityDeclared)
        } else if doc_event(s, b, 1) {
            ExpansionResult::NotWellFormed(Rule::WfcNoRecursion)
        } else if doc_event(s, b, 2) {
            ExpansionResult::NotWellFormed(Rule::WfcPeBetweenDeclarations)
        } else if doc_event(s, b, 3) {
            ExpansionResult::ResourceLimit(Limit::EntityExpansionDepth)
        } else if doc_event(s, b, 4) {
            ExpansionResult::ResourceLimit(Limit::EntityExpansionCount)
        } else if doc_event(s, b, 5) {
            ExpansionResult::ResourceLimit(Limit::EntityExpansionSize)
        } else if !constraint(0)(s) {
            ExpansionResult::NotWellFormed(Rule::WfcNoRecursion)
        } else if !constraint(1)(s) {
            ExpansionResult::NotWellFormed(Rule::WfcLegalCharacter)
        } else if !constraint(2)(s) {
            ExpansionResult::NotWellFormed(Rule::P43Content)
        } else if !constraint(3)(s) {
            ExpansionResult::NotWellFormed(Rule::WfcNoLtInAttributeValues)
        } else if !constraint(4)(s) {
            ExpansionResult::NotWellFormed(Rule::P10AttValue)
        } else if !constraint(5)(s) {
            ExpansionResult::NotWellFormed(Rule::WfcEntityDeclared)
        } else if !constraint(6)(s) {
            ExpansionResult::NotWellFormed(Rule::WfcParsedEntity)
        } else if !constraint(7)(s) {
            ExpansionResult::NotWellFormed(Rule::WfcNoExternalEntityReferences)
        } else if exceeds(s, b, Limit::EntityExpansionDepth) {
            ExpansionResult::ResourceLimit(Limit::EntityExpansionDepth)
        } else if exceeds(s, b, Limit::EntityExpansionCount) {
            ExpansionResult::ResourceLimit(Limit::EntityExpansionCount)
        } else if exceeds(s, b, Limit::EntityExpansionSize) {
            ExpansionResult::ResourceLimit(Limit::EntityExpansionSize)
        } else {
            ExpansionResult::WithinBudget
        },
{
    reveal(constraint);
}

/// Executable check for `spec_expansion_result`: [1] `document`, then the reading of the
/// internal subset with the budget `b`, whose first event decides (`dtd_events`, decision
/// 0008), then the eight constraints (`constraint` 0 to 7), then the three limits of `b`, in
/// that order. Once every reading succeeds within `b`, the work that follows is bounded by it.
pub fn check_expansion(s: &[u32], b: Budget) -> (r: ExpansionResult)
    ensures
        r == spec_expansion_result(s@, b),
{
    let tel = element_table(s);
    if !document_ends(s, tel.as_slice(), Ghost(p_element())) {
        return ExpansionResult::NotWellFormed(Rule::P1Document);
    }
    proof {
        lemma_result_shape(s@, b);
    }
    let ev = dtd_events(s, tel.as_slice(), b);
    if ev == 0 {
        return ExpansionResult::NotWellFormed(Rule::WfcEntityDeclared);
    } else if ev == 1 {
        return ExpansionResult::NotWellFormed(Rule::WfcNoRecursion);
    } else if ev == 2 {
        return ExpansionResult::NotWellFormed(Rule::WfcPeBetweenDeclarations);
    } else if ev == 3 {
        return ExpansionResult::ResourceLimit(Limit::EntityExpansionDepth);
    } else if ev == 4 {
        return ExpansionResult::ResourceLimit(Limit::EntityExpansionCount);
    } else if ev == 5 {
        return ExpansionResult::ResourceLimit(Limit::EntityExpansionSize);
    }
    proof {
        lemma_no_event(s@, b);
    }
    let w = first_broken_with(s, tel.as_slice(), 0);
    if w == 0 {
        return ExpansionResult::NotWellFormed(Rule::WfcNoRecursion);
    } else if w == 1 {
        return ExpansionResult::NotWellFormed(Rule::WfcLegalCharacter);
    } else if w == 2 {
        return ExpansionResult::NotWellFormed(Rule::P43Content);
    } else if w == 3 {
        return ExpansionResult::NotWellFormed(Rule::WfcNoLtInAttributeValues);
    } else if w == 4 {
        return ExpansionResult::NotWellFormed(Rule::P10AttValue);
    } else if w == 5 {
        return ExpansionResult::NotWellFormed(Rule::WfcEntityDeclared);
    } else if w == 6 {
        return ExpansionResult::NotWellFormed(Rule::WfcParsedEntity);
    } else if w == 7 {
        return ExpansionResult::NotWellFormed(Rule::WfcNoExternalEntityReferences);
    }
    proof {
        assert(constraint(0)(s@) && constraint(1)(s@) && constraint(2)(s@) && constraint(3)(s@) && constraint(4)(s@));
        assert(constraint(5)(s@) && constraint(6)(s@) && constraint(7)(s@));
    }
    let (d, c, z) = expansion_limits(s, tel.as_slice(), b);
    if d {
        ExpansionResult::ResourceLimit(Limit::EntityExpansionDepth)
    } else if c {
        ExpansionResult::ResourceLimit(Limit::EntityExpansionCount)
    } else if z {
        ExpansionResult::ResourceLimit(Limit::EntityExpansionSize)
    } else {
        ExpansionResult::WithinBudget
    }
}

// --- One binding declaration per name -----------------------------------------------------------

/// The first item of an `intSubset` without a `GEDecl` named `n`: a [29] `markupdecl`, which
/// starts with `<`; a [69] `PEReference`, which starts with `%` and ends at its first `;`; or one
/// white-space character.
proof fn lemma_isub_first(n: Seq<u32>, t: Seq<u32>)
    requires
        isub_item_without(n)(t),
    ensures
        t.len() > 0,
        p_markupdecl()(t) ==> t[0] == 0x3C,
        p_pe_reference()(t) ==> crate::interp::references::ref_shape(t, 0x25),
        !p_markupdecl()(t) && !p_pe_reference()(t) ==> t.len() == 1 && space()(t[0]),
{
    if p_markupdecl()(t) {
        crate::interp::unique::lemma_markupdecl_lt(t);
    }
    if p_pe_reference()(t) {
        crate::interp::references::lemma_pe_reference_shape(t);
    }
}

/// Two items of an `intSubset` without a `GEDecl` named `n` that start at `q` end at the same
/// place.
proof fn lemma_isub_same_end(x: Seq<u32>, n: Seq<u32>, q: int, j: int, k: int)
    requires
        0 <= q < j <= x.len(),
        q < k <= x.len(),
        isub_item_without(n)(x.subrange(q, j)),
        isub_item_without(n)(x.subrange(q, k)),
    ensures
        j == k,
{
    let t1 = x.subrange(q, j);
    let t2 = x.subrange(q, k);
    lemma_isub_first(n, t1);
    lemma_isub_first(n, t2);
    assert(t1[0] == x[q] && t2[0] == x[q]);
    if p_markupdecl()(t1) && p_markupdecl()(t2) {
        crate::interp::unique::lemma_markupdecl_det(crate::interp::unique::anything());
        crate::interp::unique::lemma_starts(crate::interp::unique::anything(), x, j, j);
        crate::interp::unique::lemma_starts(crate::interp::unique::anything(), x, k, k);
        crate::interp::unique::lemma_det2(
            p_markupdecl(),
            p_markupdecl(),
            crate::interp::unique::anything(),
            x,
            q,
            j,
            k,
        );
    } else if p_pe_reference()(t1) && p_pe_reference()(t2) {
        if j < k {
            assert(t1[t1.len() - 1] == x[j - 1]);
            assert(t2[j - 1 - q] == x[j - 1]);
        }
        if k < j {
            assert(t2[t2.len() - 1] == x[k - 1]);
            assert(t1[k - 1 - q] == x[k - 1]);
        }
    }
}

/// Two parses without a `GEDecl` named `n`, from `q` to `i1` and from `q` to a later `i2`, while a
/// `GEDecl` named `n` starts at `i1`: impossible. Their items start at the same places
/// (`lemma_isub_same_end`), so the second would hold that declaration as an item.
#[verifier::spinoff_prover]
proof fn lemma_no_earlier_binding(x: Seq<u32>, n: Seq<u32>, q: int, i1: int, k1: int, i2: int)
    requires
        0 <= q <= i1 < i2 <= x.len(),
        i1 < k1 <= x.len(),
        in_star(isub_item_without(n), x.subrange(q, i2)),
        in_star(isub_item_without(n), x.subrange(q, i1)),
        p_markupdecl()(x.subrange(i1, k1)),
        ge_decl_named(n)(x.subrange(i1, k1)),
    ensures
        false,
    decreases i2 - q,
{
    let u = x.subrange(q, i2);
    let m = choose|m: int|
        1 <= m <= u.len() && #[trigger] isub_item_without(n)(u.subrange(0, m)) && in_star(
            isub_item_without(n),
            u.subrange(m, u.len() as int),
        );
    assert(u.subrange(0, m) =~= x.subrange(q, q + m));
    assert(u.subrange(m, u.len() as int) =~= x.subrange(q + m, i2));
    if q == i1 {
        let d = x.subrange(i1, k1);
        assert(isub_item_without(n)(d) || !isub_item_without(n)(d));
        crate::interp::unique::lemma_markupdecl_lt(d);
        assert(d[0] == x[q]);
        let t = x.subrange(q, q + m);
        lemma_isub_first(n, t);
        assert(t[0] == x[q]);
        if p_markupdecl()(t) {
            crate::interp::unique::lemma_markupdecl_det(crate::interp::unique::anything());
            crate::interp::unique::lemma_starts(crate::interp::unique::anything(), x, q + m, q + m);
            crate::interp::unique::lemma_starts(crate::interp::unique::anything(), x, k1, k1);
            crate::interp::unique::lemma_det2(
                p_markupdecl(),
                p_markupdecl(),
                crate::interp::unique::anything(),
                x,
                q,
                q + m,
                k1,
            );
            assert(t == d);
        }
    } else {
        let v = x.subrange(q, i1);
        let m2 = choose|m2: int|
            1 <= m2 <= v.len() && #[trigger] isub_item_without(n)(v.subrange(0, m2)) && in_star(
                isub_item_without(n),
                v.subrange(m2, v.len() as int),
            );
        assert(v.subrange(0, m2) =~= x.subrange(q, q + m2));
        assert(v.subrange(m2, v.len() as int) =~= x.subrange(q + m2, i1));
        lemma_isub_same_end(x, n, q, q + m, q + m2);
        lemma_no_earlier_binding(x, n, q + m, i1, k1, i2);
    }
}

/// The general entity `n` has at most one binding declaration in `x` (§4.2): two binding
/// declarations, with `EntityDef`s in `d1` and `d2`, start at the same place.
proof fn lemma_binds_at_unique(x: Seq<u32>, n: Seq<u32>, i1: int, d1: Lang, i2: int, d2: Lang)
    requires
        binds_at(x, i1, n, d1),
        binds_at(x, i2, n, d2),
    ensures
        i1 == i2,
{
    reveal(binds_at);
    lemma_isub_star();
    let len = x.len() as int;
    if i1 != i2 {
        let (a, b, da) = if i1 < i2 {
            (i1, i2, d1)
        } else {
            (i2, i1, d2)
        };
        assert(binds_at(x, a, n, da));
        let k = lemma_mid(ge_decl_def(n, da), p_int_subset(), x, a, len);
        lemma_ge_def_named(x.subrange(a, k), n, da);
        lemma_ge_named_item(x.subrange(a, k), n);
        lemma_markupdecl_starts_lt_named(x.subrange(a, k), n);
        assert(x.subrange(0, b).subrange(0, b) =~= x.subrange(0, b));
        lemma_no_earlier_binding(x, n, 0, a, k, b);
    }
}

/// A `GEDecl` named `n` that is an item of `intSubset` is a [29] `markupdecl`: it starts with `<`,
/// not with `%` or white space.
proof fn lemma_markupdecl_starts_lt_named(t: Seq<u32>, n: Seq<u32>)
    requires
        ge_decl_named(n)(t),
        isub_item()(t),
    ensures
        p_markupdecl()(t),
{
    reveal_strlit("<!ENTITY");
    lemma_cat_lit_left(str("<!ENTITY"), cat(p_s(), cat(lit(n), cat(p_s(), cat(p_entity_def(), cat(opt(p_s()), lit(str(">"))))))), t);
    assert(str("<!ENTITY")[0] == 0x3C);
    assert(t.subrange(0, 8)[0] == t[0]);
    if p_pe_reference()(t) {
        crate::interp::references::lemma_pe_reference_shape(t);
    }
}

/// The replacement text of the general entity `n` in `x` (`rt_of`) is unique: its binding
/// declaration is (`lemma_binds_at_unique`), and so is the replacement text of its value
/// (`fuel::lemma_rt_unique`).
pub proof fn lemma_rt_of_unique(x: Seq<u32>, n: Seq<u32>, r1: Seq<u32>, r2: Seq<u32>)
    requires
        rt_of(x, n, r1),
        rt_of(x, n, r2),
    ensures
        r1 == r2,
{
    lemma_binds_at(x, n, def_rt(r1));
    lemma_binds_at(x, n, def_rt(r2));
    reveal(binds_op);
    assert(rt_of(x, n, r1) == ge_binds(x, n, def_rt(r1)));
    assert(rt_of(x, n, r2) == ge_binds(x, n, def_rt(r2)));
    let i1 = choose|i: int| #[trigger] binds_at(x, i, n, def_rt(r1));
    let i2 = choose|i: int| #[trigger] binds_at(x, i, n, def_rt(r2));
    lemma_binds_at_unique(x, n, i1, def_rt(r1), i2, def_rt(r2));
    reveal(binds_at);
    let len = x.len() as int;
    let p1 = lemma_gdd_extent(x, i1, n, def_rt(r1), p_int_subset());
    let p2 = lemma_gdd_extent(x, i1, n, def_rt(r2), p_int_subset());
    lemma_gdd_positions_unique(x, i1, n.len() as int, p1.0, p1.1, p1.2, p2.0, p2.1, p2.2);
    let v = x.subrange(p1.1, p1.2);
    assert(replacement_text(v, r1) && replacement_text(v, r2));
    crate::interp::fuel::lemma_rt_unique(v.subrange(1, v.len() - 1), r1, r2);
}

} // verus!
