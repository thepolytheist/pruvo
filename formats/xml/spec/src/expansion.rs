//! XML 1.0 (Fifth Edition) §4.4 and §4.5: entity expansion, WFC No Recursion, and the
//! expansion budget (decision 0006, step 3 of decision 0005).
//!
//! The expansion is specified semantically, over the grammar: the references of a string are
//! the trace of a traced grammar (`traced.rs`) whose entity-reference leaves emit their names,
//! and its expansion is the trace of the same grammar whose leaves emit their expansions. So a
//! `&x;` inside a CDATA section or a comment is not a reference, here as in §3.
//!
//! Every constraint here is decided per entity, without expanding the document, and
//! `spec_expansion_result` checks them before the budget. It checks only [1] `document` and the
//! eight constraints of this module (five of step 3, and three of steps 1 and 2 on the
//! references reached through replacement texts, ledger 0013), not the other constraints of
//! earlier steps: the outcome of a whole document, which checks every rule before the budget,
//! comes with tree construction (decision 0006). T4a, the bound the budget guarantees, is stated at the end
//! (`t4a_statement`) and proven in `interp::t4a::lemma_t4a`.

#[cfg(verus_only)]
use crate::attlist::{p_att_type, p_attlist_decl};
#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::{
    att_value_char_dquote, att_value_char_squote, entity_value_char_dquote,
    entity_value_char_squote, p_entity_value, p_s,
};
#[cfg(verus_only)]
use crate::document::p_document;
#[cfg(verus_only)]
use crate::dtd::p_decl_sep;
#[cfg(verus_only)]
use crate::element::{p_content, p_element, p_etag};
#[cfg(verus_only)]
use crate::element_decl::p_element_decl;
#[cfg(verus_only)]
use crate::entities::{
    declared_names, external_def, ge_binds, ge_declared_in, predefined_entity, prolog_declaring,
    prolog_with, unparsed_def,
};
#[cfg(verus_only)]
use crate::entity_decl::entity_decl_with;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::model::Limit;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::notation::p_notation_decl;
#[cfg(verus_only)]
use crate::params::{DefaultRoot, ReadB, doc_standalone, dtd_read_b, dtd_roots, dtd_text};
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::prolog::{p_eq, p_misc};
#[cfg(verus_only)]
use crate::references::{
    char_ref_value, p_char_ref, p_entity_ref, p_pe_reference, p_reference, wfc_legal_character,
};
use crate::rules::Rule;
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;

verus! {

// --- The budget and the outcome --------------------------------------------------------------

/// The expansion budget (plan §4 step 4, §6.1): how deeply entity references may nest, how
/// many may be expanded, and how many characters of replacement text may be copied, for one
/// document. A parameter of the spec, not a constant of it (decision 0006).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Budget {
    pub max_depth: u64,
    pub max_count: u64,
    pub max_size: u64,
}

/// The default expansion budget (decision 0006, PR 2f): nesting depth 64, 100,000 expansions,
/// 10,000,000 characters of copied replacement text. The W3C suite's well-formed documents
/// need at most depth 2, 1,182 expansions and 4,634 characters
/// (`formats/xml/oracle/spike/budget_survey.py`); a billion laughs needs over a billion expansions.
pub const DEFAULT_BUDGET: Budget = Budget { max_depth: 64, max_count: 100_000, max_size: 10_000_000 };

/// What the spec says about a document's entity expansion: not well-formed (naming the rule),
/// over the budget (naming the limit), or expandable within it.
pub enum ExpansionResult {
    WithinBudget,
    NotWellFormed(Rule),
    ResourceLimit(Limit),
}

// --- Emitters ---------------------------------------------------------------------------------

/// Emits nothing.
pub open spec fn nothing<A>() -> spec_fn(Seq<u32>) -> Seq<A> {
    |s: Seq<u32>| Seq::<A>::empty()
}

/// Emits the string itself.
pub open spec fn copy() -> spec_fn(Seq<u32>) -> Seq<u32> {
    |s: Seq<u32>| s
}

/// Emits the character a [66] `CharRef` refers to (§4.1).
pub open spec fn char_of_ref() -> spec_fn(Seq<u32>) -> Seq<u32> {
    |s: Seq<u32>| seq![char_ref_value(s) as u32]
}

/// The `Name` of a [68] `EntityRef` `&Name;`.
pub open spec fn ref_name(s: Seq<u32>) -> Seq<u32> {
    s.subrange(1, s.len() - 1)
}

/// The [68] `EntityRef` naming `n`.
pub open spec fn ref_text(n: Seq<u32>) -> Seq<u32> {
    str("&") + n + str(";")
}

/// The character a predefined entity stands for (§4.6): `&`, `<`, `>`, `'`, `"`.
pub open spec fn predefined_char(n: Seq<u32>) -> u32 {
    if n == str("amp") {
        0x26
    } else if n == str("lt") {
        0x3C
    } else if n == str("gt") {
        0x3E
    } else if n == str("apos") {
        0x27
    } else {
        0x22
    }
}

// --- Replacement text, §4.5 ------------------------------------------------------------------

/// A character of an [9] `EntityValue` other than a quote: `[^%&]`, a `Char` (§6).
pub open spec fn ev_char() -> spec_fn(u32) -> bool {
    |c: u32| p_char(c) && c != 0x25 && c != 0x26
}

/// A [66] `CharRef` to a character that satisfies WFC Legal Character, XML 1.0 (Fifth Edition)
/// §4.1: "Characters referred to using character references MUST match the production for
/// Char."
pub open spec fn legal_char_ref() -> Lang {
    |t: Seq<u32>| p_char_ref()(t) && wfc_legal_character(t)
}

/// One item of an [9] `EntityValue` and its part of the replacement text, XML 1.0 (Fifth
/// Edition) §4.5: a character stands for itself, a [66] `CharRef` to a legal character for
/// that character (§4.4.5, Included in Literal), and a [68] `EntityRef` for itself (§4.4.7,
/// Bypassed). A [69] `PEReference` has none: WFC PEs in Internal Subset (§2.8) forbids it in
/// the internal subset, the only one v1 reads. Nor has a `CharRef` to an illegal character
/// (ledger 0010).
pub open spec fn rt_item() -> Traced<u32> {
    t_alt(
        t_lang(class(ev_char()), copy()),
        t_alt(t_lang(legal_char_ref(), char_of_ref()), t_lang(p_entity_ref(), copy())),
    )
}

/// The replacement text of an internal entity whose literal entity value is `v`, XML 1.0
/// (Fifth Edition) §4.5: `r` is `v` between its quotes, item by item as in `rt_item`.
pub open spec fn replacement_text(v: Seq<u32>, r: Seq<u32>) -> bool {
    p_entity_value()(v) && v.len() >= 2 && t_star(rt_item())(v.subrange(1, v.len() - 1), r)
}

/// The binding declaration of the general entity `n` in the internal subset `x` (§4.2, decision
/// 0005) is internal, with replacement text `r`.
pub open spec fn rt_of(x: Seq<u32>, n: Seq<u32>, r: Seq<u32>) -> bool {
    ge_binds(x, n, |t: Seq<u32>| replacement_text(t, r))
}

// --- The grammar of §3, traced ---------------------------------------------------------------
//
// Productions [67], [10], [41], [40], [44], [43] and [39] as traced grammars, symbol for symbol,
// with four emitters: `p` for plain text, `c` for a [66] `CharRef`, and `ec` and `ea` for a [68]
// `EntityRef` in content and in an attribute value. Forgetting the trace gives the productions
// of `element.rs` and `common.rs`.

/// Production [67] `Reference`, XML 1.0 (Fifth Edition) §4.1, traced, with `e` for its
/// `EntityRef`.
pub open spec fn reference_t<A>(c: spec_fn(Seq<u32>) -> Seq<A>, e: Traced<A>) -> Traced<A> {
    t_alt(e, t_lang(p_char_ref(), c))
}

/// Production [10] `AttValue`, XML 1.0 (Fifth Edition) §2.3, traced.
pub open spec fn att_value_t<A>(p: spec_fn(Seq<u32>) -> Seq<A>, c: spec_fn(Seq<u32>) -> Seq<A>, ea: Traced<A>) -> Traced<A> {
    t_alt(
        t_cat(
            t_lang(lit(str("\"")), p),
            t_cat(t_star(t_alt(t_lang(class(att_value_char_dquote()), p), reference_t(c, ea))), t_lang(lit(str("\"")), p)),
        ),
        t_cat(
            t_lang(lit(str("'")), p),
            t_cat(t_star(t_alt(t_lang(class(att_value_char_squote()), p), reference_t(c, ea))), t_lang(lit(str("'")), p)),
        ),
    )
}

/// Production [41] `Attribute`, XML 1.0 (Fifth Edition) §3.1, traced.
pub open spec fn attribute_t<A>(p: spec_fn(Seq<u32>) -> Seq<A>, c: spec_fn(Seq<u32>) -> Seq<A>, ea: Traced<A>) -> Traced<A> {
    t_cat(t_lang(p_name_grammar(), p), t_cat(t_lang(p_eq(), p), att_value_t(p, c, ea)))
}

/// Production [40] `STag`, XML 1.0 (Fifth Edition) §3.1, traced.
pub open spec fn stag_t<A>(p: spec_fn(Seq<u32>) -> Seq<A>, c: spec_fn(Seq<u32>) -> Seq<A>, ea: Traced<A>) -> Traced<A> {
    t_cat(
        t_lang(lit(str("<")), p),
        t_cat(
            t_lang(p_name_grammar(), p),
            t_cat(
                t_star(t_cat(t_lang(p_s(), p), attribute_t(p, c, ea))),
                t_cat(t_opt(t_lang(p_s(), p)), t_lang(lit(str(">")), p)),
            ),
        ),
    )
}

/// Production [44] `EmptyElemTag`, XML 1.0 (Fifth Edition) §3.1, traced.
pub open spec fn empty_elem_tag_t<A>(p: spec_fn(Seq<u32>) -> Seq<A>, c: spec_fn(Seq<u32>) -> Seq<A>, ea: Traced<A>) -> Traced<A> {
    t_cat(
        t_lang(lit(str("<")), p),
        t_cat(
            t_lang(p_name_grammar(), p),
            t_cat(
                t_star(t_cat(t_lang(p_s(), p), attribute_t(p, c, ea))),
                t_cat(t_opt(t_lang(p_s(), p)), t_lang(lit(str("/>")), p)),
            ),
        ),
    )
}

/// Production [43] `content`, XML 1.0 (Fifth Edition) §3.1, traced, with the inner `element`
/// as the parameter `element`.
pub open spec fn content_t_with<A>(
    p: spec_fn(Seq<u32>) -> Seq<A>,
    c: spec_fn(Seq<u32>) -> Seq<A>,
    ec: Traced<A>,
    element: Traced<A>,
) -> Traced<A> {
    t_cat(
        t_opt(t_lang(p_char_data(), p)),
        t_star(
            t_cat(
                t_alt(
                    element,
                    t_alt(reference_t(c, ec), t_alt(t_lang(p_cd_sect(), p), t_alt(t_lang(p_pi(), p), t_lang(p_comment(), p)))),
                ),
                t_opt(t_lang(p_char_data(), p)),
            ),
        ),
    )
}

/// Production [39] `element`, XML 1.0 (Fifth Edition) §3, traced, with the inner `element` as
/// the parameter `element`.
pub open spec fn element_t_with<A>(
    p: spec_fn(Seq<u32>) -> Seq<A>,
    c: spec_fn(Seq<u32>) -> Seq<A>,
    ec: Traced<A>,
    ea: Traced<A>,
    element: Traced<A>,
) -> Traced<A> {
    t_alt(
        empty_elem_tag_t(p, c, ea),
        t_cat(stag_t(p, c, ea), t_cat(content_t_with(p, c, ec, element), t_lang(p_etag(), p))),
    )
}

/// Production [39], traced: the elements nested at most `d` deep (decision 0004).
pub open spec fn element_t_at<A>(
    p: spec_fn(Seq<u32>) -> Seq<A>,
    c: spec_fn(Seq<u32>) -> Seq<A>,
    ec: Traced<A>,
    ea: Traced<A>,
    d: nat,
) -> Traced<A>
    decreases d,
{
    if d == 0 {
        |s: Seq<u32>, o: Seq<A>| false
    } else {
        element_t_with(p, c, ec, ea, element_t_at(p, c, ec, ea, (d - 1) as nat))
    }
}

/// Production [39] `element`, traced, nested to any depth.
pub open spec fn element_t<A>(p: spec_fn(Seq<u32>) -> Seq<A>, c: spec_fn(Seq<u32>) -> Seq<A>, ec: Traced<A>, ea: Traced<A>) -> Traced<A> {
    |s: Seq<u32>, o: Seq<A>| exists|d: nat| #[trigger] element_t_at(p, c, ec, ea, d)(s, o)
}

/// Production [43] `content`, traced, with elements nested to any depth.
pub open spec fn content_t<A>(p: spec_fn(Seq<u32>) -> Seq<A>, c: spec_fn(Seq<u32>) -> Seq<A>, ec: Traced<A>, ea: Traced<A>) -> Traced<A> {
    |s: Seq<u32>, o: Seq<A>| exists|d: nat| #[trigger] content_t_with(p, c, ec, element_t_at(p, c, ec, ea, d))(s, o)
}

/// A character the replacement text of an entity referenced in an attribute value may hold
/// as itself: a `Char` other than `<` and `&` (§3.3.3; quotes do not end the value, §4.4.5).
pub open spec fn att_text_char() -> spec_fn(u32) -> bool {
    |c: u32| p_char(c) && c != 0x3C && c != 0x26
}

/// The replacement text of an entity referenced in an attribute value, traced: what [10]
/// `AttValue` allows between its quotes, with quotes allowed (§3.3.3, §4.4.5).
pub open spec fn att_text_t<A>(p: spec_fn(Seq<u32>) -> Seq<A>, c: spec_fn(Seq<u32>) -> Seq<A>, ea: Traced<A>) -> Traced<A> {
    t_star(t_alt(t_lang(class(att_text_char()), p), reference_t(c, ea)))
}

// --- The references of a string ---------------------------------------------------------------
//
// A reference in the trace is `(in_att, name)`: in an attribute value or in content.

/// Emits the reference `(in_att, Name)` of a [68] `EntityRef`.
pub open spec fn name_leaf(in_att: bool) -> Traced<(bool, Seq<u32>)> {
    |s: Seq<u32>, o: Seq<(bool, Seq<u32>)>| p_entity_ref()(s) && o == seq![(in_att, ref_name(s))]
}

/// The references of an element, in document order.
pub open spec fn element_refs() -> Traced<(bool, Seq<u32>)> {
    element_t(nothing(), nothing(), name_leaf(false), name_leaf(true))
}

/// Production [60] `DefaultDecl`, XML 1.0 (Fifth Edition) §3.3.2, traced: its [10]
/// `AttValue`, if any, is an attribute value (decision 0009).
pub open spec fn default_decl_t<A>(p: spec_fn(Seq<u32>) -> Seq<A>, c: spec_fn(Seq<u32>) -> Seq<A>, ea: Traced<A>) -> Traced<A> {
    t_alt(
        t_lang(lit(str("#REQUIRED")), p),
        t_alt(
            t_lang(lit(str("#IMPLIED")), p),
            t_cat(t_opt(t_cat(t_lang(lit(str("#FIXED")), p), t_lang(p_s(), p))), att_value_t(p, c, ea)),
        ),
    )
}

/// Production [53] `AttDef`, XML 1.0 (Fifth Edition) §3.3, traced.
pub open spec fn att_def_t<A>(p: spec_fn(Seq<u32>) -> Seq<A>, c: spec_fn(Seq<u32>) -> Seq<A>, ea: Traced<A>) -> Traced<A> {
    t_cat(
        t_lang(p_s(), p),
        t_cat(
            t_lang(p_name_grammar(), p),
            t_cat(t_lang(p_s(), p), t_cat(t_lang(p_att_type(), p), t_cat(t_lang(p_s(), p), default_decl_t(p, c, ea)))),
        ),
    )
}

/// Production [52] `AttlistDecl`, XML 1.0 (Fifth Edition) §3.3, traced.
pub open spec fn attlist_decl_t<A>(p: spec_fn(Seq<u32>) -> Seq<A>, c: spec_fn(Seq<u32>) -> Seq<A>, ea: Traced<A>) -> Traced<A> {
    t_cat(
        t_lang(lit(str("<!ATTLIST")), p),
        t_cat(
            t_lang(p_s(), p),
            t_cat(t_lang(p_name_grammar(), p), t_cat(t_star(att_def_t(p, c, ea)), t_cat(t_opt(t_lang(p_s(), p)), t_lang(lit(str(">")), p)))),
        ),
    )
}

/// The references in the default values of an attribute-list declaration, in order: each is
/// in an attribute value (XML 1.0 (Fifth Edition) §3.3.2 [60]; decision 0009).
pub open spec fn attlist_default_refs() -> Traced<(bool, Seq<u32>)> {
    attlist_decl_t(nothing(), nothing(), name_leaf(true))
}

/// The references in the replacement text `r` of an entity referenced in an attribute value
/// (`in_att`) or in content: `r` must be in the grammar of that context (§3.3.3, §4.3.2).
pub open spec fn rt_refs(in_att: bool, r: Seq<u32>, ns: Seq<(bool, Seq<u32>)>) -> bool {
    if in_att {
        att_text_t(nothing(), nothing(), name_leaf(true))(r, ns)
    } else {
        content_t(nothing(), nothing(), name_leaf(false), name_leaf(true))(r, ns)
    }
}

// --- The character references of a string (decision 0010) ---------------------------------------
//
// The [66] `CharRef`s a string holds as references, as the traced grammar reads them: not those
// in a CDATA section, a comment or a PI, which are text. A `CharRef` in the trace is
// `(false, the CharRef)`, in the type of the entity references' trace; its flag says nothing.

/// Emits the [66] `CharRef` itself, XML 1.0 (Fifth Edition) §4.1, production [66]: the
/// reference WFC Legal Character constrains.
pub open spec fn char_leaf() -> spec_fn(Seq<u32>) -> Seq<(bool, Seq<u32>)> {
    |s: Seq<u32>| seq![(false, s)]
}

/// A [68] `EntityRef`, XML 1.0 (Fifth Edition) §4.1, production [68], emitting nothing.
pub open spec fn entity_ref_quiet() -> Traced<(bool, Seq<u32>)> {
    t_lang(p_entity_ref(), nothing())
}

/// The character references of an [39] `element` (XML 1.0 (Fifth Edition) §3, production
/// [39]), in its [43] `content` and its [10] `AttValue`s, in document order (§4.1, WFC Legal
/// Character; decision 0010).
pub open spec fn element_char_refs() -> Traced<(bool, Seq<u32>)> {
    element_t(nothing(), char_leaf(), entity_ref_quiet(), entity_ref_quiet())
}

/// The character references in the replacement text `r` of an entity referenced in an
/// attribute value (`in_att`), as [10] `AttValue` text (§2.3, §3.3.3), or in content, as [43]
/// `content` (§3.1), read in that context's grammar (§4.4.2, §4.4.5; decision 0010).
pub open spec fn rt_char_refs(in_att: bool, r: Seq<u32>, cs: Seq<(bool, Seq<u32>)>) -> bool {
    if in_att {
        att_text_t(nothing(), char_leaf(), entity_ref_quiet())(r, cs)
    } else {
        content_t(nothing(), char_leaf(), entity_ref_quiet(), entity_ref_quiet())(r, cs)
    }
}

/// The entity reference `(b, m)` is in the replacement text of the internal entity `n`
/// referenced in context `a`, with internal subset `x`.
pub open spec fn ref_edge(x: Seq<u32>, a: bool, n: Seq<u32>, b: bool, m: Seq<u32>) -> bool {
    exists|r: Seq<u32>, ns: Seq<(bool, Seq<u32>)>, k: int|
        rt_of(x, n, r) && #[trigger] rt_refs(a, r, ns) && 0 <= k < ns.len() && #[trigger] ns[k] == (b, m)
}

/// A path of `k >= 1` edges from `(a, n)` to `(b, m)`.
pub open spec fn ref_path(x: Seq<u32>, a: bool, n: Seq<u32>, b: bool, m: Seq<u32>, k: nat) -> bool
    decreases k,
{
    if k <= 1 {
        k == 1 && ref_edge(x, a, n, b, m)
    } else {
        exists|a2: bool, n2: Seq<u32>| ref_edge(x, a, n, a2, n2) && ref_path(x, a2, n2, b, m, (k - 1) as nat)
    }
}

// --- The document -----------------------------------------------------------------------------

/// The document `s` splits into a prolog with internal subset `x` (empty when there is none),
/// the document element `s[i..j]`, and `Misc*` (production [1]).
pub open spec fn doc_split_raw(s: Seq<u32>, x: Seq<u32>, i: int, j: int) -> bool {
    &&& 0 <= i <= j <= s.len()
    &&& prolog_with(x)(s.subrange(0, i))
    &&& p_document()(s)
    &&& star(p_misc())(s.subrange(j, s.len() as int))
}

/// The document `s` splits as in `doc_split_raw`, with `x` the DTD as read from its internal
/// subset (`dtd_text`): the declarations that bind and expand entities, those in parameter
/// entities included (decision 0007, ledger 0015).
pub open spec fn doc_split(s: Seq<u32>, x: Seq<u32>, i: int, j: int) -> bool {
    exists|x0: Seq<u32>| #[trigger] doc_split_raw(s, x0, i, j) && x == dtd_text(s, x0)
}

/// The budget `b` as the limits `(depth, count, size)` of a reading (decision 0008).
pub open spec fn budget_lim(b: Budget) -> (nat, nat, nat) {
    (b.max_depth as nat, b.max_count as nat, b.max_size as nat)
}

/// The reading of the internal subset of the document `s` with the budget `b` fails with `rule`
/// before any limit is exceeded (decision 0007: `WFC-PE-BETWEEN-DECLARATIONS`,
/// `WFC-PES-IN-INTERNAL-SUBSET`, ledger 0066, `WFC-NO-RECURSION`; decision 0008: the first event in document order).
pub open spec fn dtd_fails(s: Seq<u32>, b: Budget, rule: Rule) -> bool {
    exists|x0: Seq<u32>, i: int, j: int|
        #[trigger] doc_split_raw(s, x0, i, j) && p_element()(s.subrange(i, j)) && dtd_read_b(doc_standalone(s), budget_lim(b), x0)
            == ReadB::Fail(rule)
}

/// The reading of the internal subset of the document `s` with the budget `b` exceeds the
/// limit `l` before any failure (decision 0008): a prefix of the reading in document order
/// already exceeds the budget's `l` measure.
pub open spec fn dtd_limit(s: Seq<u32>, b: Budget, l: Limit) -> bool {
    exists|x0: Seq<u32>, i: int, j: int|
        #[trigger] doc_split_raw(s, x0, i, j) && p_element()(s.subrange(i, j)) && dtd_read_b(doc_standalone(s), budget_lim(b), x0)
            == ReadB::Limit(l)
}

/// The measure `m` of reading the internal subset `x0` of the document `s`: that of a budgeted
/// reading that succeeds, the same under every budget it fits (decision 0008;
/// `interp::params::lemma_dtd_read_b_budget`).
pub open spec fn dtd_measure(s: Seq<u32>, x0: Seq<u32>, m: (nat, nat, nat)) -> bool {
    exists|lim: (nat, nat, nat)|
        match #[trigger] dtd_read_b(doc_standalone(s), lim, x0) {
            ReadB::Ok(_, _, u) => u == m,
            _ => false,
        }
}

/// The entity reference `(a, n)` is in a default value of an [52] `AttlistDecl` of the DTD as
/// read of `s` (`dtd_roots`), or reached from one through replacement texts, where `y` is the DTD
/// as read before that declaration: the references bind there (XML 1.0 (Fifth Edition) §3.3.2,
/// §4.1; decision 0009).
pub open spec fn default_reachable(s: Seq<u32>, y: Seq<u32>, a: bool, n: Seq<u32>) -> bool {
    exists|x0: Seq<u32>, i: int, j: int, k: int, ns: Seq<(bool, Seq<u32>)>, kk: int|
        #![trigger doc_split_raw(s, x0, i, j), dtd_roots(doc_standalone(s), x0)[k], attlist_default_refs()(dtd_roots(doc_standalone(s), x0)[k].3, ns), ns[kk]]
        doc_split_raw(s, x0, i, j) && p_element()(s.subrange(i, j)) && 0 <= k < dtd_roots(doc_standalone(s), x0).len() && y == dtd_roots(
            doc_standalone(s),
            x0,
        )[k].0 && attlist_default_refs()(dtd_roots(doc_standalone(s), x0)[k].3, ns) && 0 <= kk < ns.len() && (ns[kk] == (a, n)
            || exists|p: nat| ref_path(y, ns[kk].0, ns[kk].1, a, n, p))
}

/// The entity reference `(a, n)` is in the document element of `s`, whose DTD as read is `x`,
/// or reached from one through replacement texts; or it is in a default value, whose
/// declarations before it are `x` (`default_reachable`, decision 0009, ledger 0021).
pub open spec fn reachable(s: Seq<u32>, x: Seq<u32>, a: bool, n: Seq<u32>) -> bool {
    (exists|i: int, j: int, ns: Seq<(bool, Seq<u32>)>, k: int|
        #![trigger doc_split(s, x, i, j), element_refs()(s.subrange(i, j), ns), ns[k]]
        doc_split(s, x, i, j) && element_refs()(s.subrange(i, j), ns) && 0 <= k < ns.len() && (ns[k] == (a, n)
            || exists|kk: nat| ref_path(x, ns[k].0, ns[k].1, a, n, kk))) || default_reachable(s, x, a, n)
}

/// Well-formedness constraint: No Recursion, XML 1.0 (Fifth Edition) §4.1: "A parsed entity
/// MUST NOT contain a recursive reference to itself, either directly or indirectly." Applied,
/// per §4.3.2, to the entities the document element references directly or indirectly; a
/// reference in content and one in an attribute value name the same entity.
pub open spec fn wfc_no_recursion() -> Lang {
    |s: Seq<u32>|
        forall|x: Seq<u32>, a: bool, n: Seq<u32>, b: bool, k: nat|
            #[trigger] reachable(s, x, a, n) ==> !#[trigger] ref_path(x, a, n, b, n, k)
}

/// A [67] `Reference` that satisfies WFC Legal Character, XML 1.0 (Fifth Edition) §4.1: an
/// `EntityRef`, or a `CharRef` to a legal character.
pub open spec fn reference_legal() -> Lang {
    alt(p_entity_ref(), legal_char_ref())
}

/// Production [9] `EntityValue`, XML 1.0 (Fifth Edition) §2.3, with every [66] `CharRef` in it
/// to a legal character (§4.1, WFC: Legal Character).
pub open spec fn entity_value_legal() -> Lang {
    alt(
        cat(
            lit(str("\"")),
            cat(star(alt(class(entity_value_char_dquote()), alt(p_pe_reference(), reference_legal()))), lit(str("\""))),
        ),
        cat(
            lit(str("'")),
            cat(star(alt(class(entity_value_char_squote()), alt(p_pe_reference(), reference_legal()))), lit(str("'"))),
        ),
    )
}

/// Production [10] `AttValue`, XML 1.0 (Fifth Edition) §2.3, with every [66] `CharRef` in it to
/// a legal character (§4.1, WFC: Legal Character; decision 0009).
pub open spec fn att_value_legal() -> Lang {
    alt(
        cat(lit(str("\"")), cat(star(alt(class(att_value_char_dquote()), reference_legal())), lit(str("\"")))),
        cat(lit(str("'")), cat(star(alt(class(att_value_char_squote()), reference_legal())), lit(str("'")))),
    )
}

/// Production [60] `DefaultDecl`, XML 1.0 (Fifth Edition) §3.3.2, with its [10] `AttValue` in
/// `att_value_legal` (decision 0009).
pub open spec fn default_decl_legal() -> Lang {
    alt(lit(str("#REQUIRED")), alt(lit(str("#IMPLIED")), cat(opt(cat(lit(str("#FIXED")), p_s())), att_value_legal())))
}

/// Production [53] `AttDef`, XML 1.0 (Fifth Edition) §3.3, with its [60] `DefaultDecl` in
/// `default_decl_legal` (decision 0009).
pub open spec fn att_def_legal() -> Lang {
    cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), default_decl_legal())))))
}

/// Production [52] `AttlistDecl`, XML 1.0 (Fifth Edition) §3.3, with every default value in
/// `att_value_legal` (§4.1, WFC: Legal Character; decision 0009).
pub open spec fn attlist_decl_legal() -> Lang {
    cat(lit(str("<!ATTLIST")), cat(p_s(), cat(p_name_grammar(), cat(star(att_def_legal()), cat(opt(p_s()), lit(str(">")))))))
}

/// Production [29] `markupdecl`, XML 1.0 (Fifth Edition) §2.8, with every [9] `EntityValue` in
/// it in `entity_value_legal` and every default value of an [52] `AttlistDecl` in
/// `att_value_legal` (decision 0009, ledger 0021).
pub open spec fn markupdecl_legal_chars() -> Lang {
    alt(
        p_element_decl(),
        alt(
            attlist_decl_legal(),
            alt(
                entity_decl_with(entity_value_legal()),
                alt(p_notation_decl(), alt(p_pi(), p_comment())),
            ),
        ),
    )
}

/// Production [28b] `intSubset`, XML 1.0 (Fifth Edition) §2.8, with every [9] `EntityValue`
/// in its entity declarations in `entity_value_legal` and every default value in
/// `att_value_legal`.
pub open spec fn int_subset_legal_chars() -> Lang {
    star(alt(markupdecl_legal_chars(), p_decl_sep()))
}

/// Well-formedness constraint: Legal Character, XML 1.0 (Fifth Edition) §4.1. Every character
/// reference refers to a legal character:
///
/// - in the entity values of the internal subset, in every general and parameter entity
///   declaration, whether the document references the entity or not (ledger 0011), and in the
///   default values of every attribute-list declaration, whether the document uses it or not
///   (decision 0009, ledger 0021). An entity value with an illegal character reference has no
///   replacement text (`rt_item`, ledger 0010);
/// - read as a reference (`wfc_legal_character`) in the document element, in content and in attribute values
///   (`element_char_refs`; decision 0010, ledger 0025);
/// - read as a reference in the replacement text of every internal entity the document reaches,
///   in the context where it is read (`reachable`, `rt_char_refs`; §4.4.2, §4.4.5; decision
///   0010, ledger 0025). A replacement text not in that context's grammar has no trace, and
///   P-43-CONTENT or P-10-ATTVALUE rejects it.
///
/// The internal subset is `x` in every split of the document into a prolog, the document
/// element and `Misc*`.
pub open spec fn entities_legal_characters() -> Lang {
    |s: Seq<u32>|
        (forall|x: Seq<u32>, i: int, j: int|
            #[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) ==> int_subset_legal_chars()(x)
                && int_subset_legal_chars()(dtd_text(s, x))) && (forall|x: Seq<u32>, i: int, j: int, cs: Seq<(bool, Seq<u32>)>, k: int|
            #[trigger] doc_split_raw(s, x, i, j) && #[trigger] element_char_refs()(s.subrange(i, j), cs) && 0 <= k < cs.len() ==> wfc_legal_character(#[trigger] cs[k].1)) && (
        forall|x: Seq<u32>, a: bool, n: Seq<u32>, r: Seq<u32>, cs: Seq<(bool, Seq<u32>)>, k: int|
            #[trigger] reachable(s, x, a, n) && #[trigger] rt_of(x, n, r) && #[trigger] rt_char_refs(a, r, cs) && 0 <= k < cs.len() ==> wfc_legal_character(#[trigger] cs[k].1))
}

/// §4.3.2: "An internal general parsed entity is well-formed if its replacement text matches
/// the production labeled content": for every internal entity the document references,
/// directly or indirectly, in content.
pub open spec fn entities_content() -> Lang {
    |s: Seq<u32>|
        forall|x: Seq<u32>, n: Seq<u32>, r: Seq<u32>|
            #[trigger] reachable(s, x, false, n) && #[trigger] rt_of(x, n, r) ==> p_content()(r)
}

/// Well-formedness constraint: No < in Attribute Values, XML 1.0 (Fifth Edition) §3.1, for the
/// entities referenced indirectly: "The replacement text of any entity referred to directly or
/// indirectly in an attribute value MUST NOT contain a <."
pub open spec fn entities_att_no_lt() -> Lang {
    |s: Seq<u32>|
        forall|x: Seq<u32>, n: Seq<u32>, r: Seq<u32>, k: int|
            #[trigger] reachable(s, x, true, n) && #[trigger] rt_of(x, n, r) && 0 <= k < r.len() ==> #[trigger] r[k] != 0x3C
}

/// The replacement text of every internal entity the document references, directly or
/// indirectly, in an attribute value is, read in place of the reference, text that [10]
/// `AttValue` allows (§3.3.3, §4.4.5).
pub open spec fn entities_att_text() -> Lang {
    |s: Seq<u32>|
        forall|x: Seq<u32>, n: Seq<u32>, r: Seq<u32>|
            #[trigger] reachable(s, x, true, n) && #[trigger] rt_of(x, n, r) ==> exists|ns: Seq<(bool, Seq<u32>)>| rt_refs(true, r, ns)
}

// --- The constraints of steps 1 and 2 on indirect references (decision 0006, PR 4) -------------
//
// Decision 0005 checked WFC Entity Declared, Parsed Entity and No External Entity References on
// the references in the document element only. These predicates apply them to every reference
// the document reaches, through replacement texts too, with the same rule IDs.

/// The entity reference `(a, n)` is reached from the document element of `s` as in
/// `reachable`, in a split whose prolog is `prolog_declaring(x)`, with internal subset `x`:
/// where WFC Entity Declared applies (decision 0005). Replacement texts are those the internal
/// subset `x` itself declares, not the DTD as read: the WFC concerns references and
/// declarations that do not occur within a parameter entity (§4.1, ledger 0015). Or it is in a
/// default value of the internal subset itself, whose own declarations before it are `x`
/// (`default_reachable_declaring`, decision 0009, ledger 0021).
pub open spec fn reachable_declaring(s: Seq<u32>, x: Seq<u32>, a: bool, n: Seq<u32>) -> bool {
    (exists|i: int, j: int, ns: Seq<(bool, Seq<u32>)>, k: int|
        #![trigger doc_split_raw(s, x, i, j), element_refs()(s.subrange(i, j), ns), ns[k]]
        doc_split_raw(s, x, i, j) && prolog_declaring(x)(s.subrange(0, i)) && element_refs()(s.subrange(i, j), ns) && 0 <= k
            < ns.len() && (ns[k] == (a, n) || exists|kk: nat| ref_path(x, ns[k].0, ns[k].1, a, n, kk)))
        || default_reachable_declaring(s, x, a, n)
}

/// The entity reference `(a, n)` is in a default value of an [52] `AttlistDecl` of the internal
/// subset itself, not in a parameter entity (`dtd_roots`, `top`), in a split whose prolog is
/// `prolog_declaring`, or reached from one through the replacement texts of the declarations
/// `y` of the internal subset itself before it: §4.1, WFC Entity Declared, "The declaration of
/// a general entity MUST precede any reference to it which appears in a default value in an
/// attribute-list declaration" (decision 0009).
pub open spec fn default_reachable_declaring(s: Seq<u32>, y: Seq<u32>, a: bool, n: Seq<u32>) -> bool {
    exists|x0: Seq<u32>, i: int, j: int, k: int, ns: Seq<(bool, Seq<u32>)>, kk: int|
        #![trigger doc_split_raw(s, x0, i, j), dtd_roots(doc_standalone(s), x0)[k], attlist_default_refs()(dtd_roots(doc_standalone(s), x0)[k].3, ns), ns[kk]]
        doc_split_raw(s, x0, i, j) && p_element()(s.subrange(i, j)) && prolog_declaring(x0)(s.subrange(0, i)) && 0 <= k < dtd_roots(
            doc_standalone(s),
            x0,
        ).len() && dtd_roots(doc_standalone(s), x0)[k].2 && y == dtd_roots(doc_standalone(s), x0)[k].1 && attlist_default_refs()(
            dtd_roots(doc_standalone(s), x0)[k].3,
            ns,
        ) && 0 <= kk < ns.len() && (ns[kk] == (a, n) || exists|p: nat| ref_path(y, ns[kk].0, ns[kk].1, a, n, p))
}

/// Well-formedness constraint: Entity Declared, XML 1.0 (Fifth Edition) §4.1, on every entity
/// reference the document reaches, directly or through replacement texts (§4.4): where it
/// applies, "the Name given in the entity reference MUST match that in an entity declaration"
/// of the internal subset, or be a predefined entity (`declared_names`, decision 0005).
pub open spec fn entities_declared() -> Lang {
    |s: Seq<u32>|
        forall|x: Seq<u32>, a: bool, n: Seq<u32>| #[trigger] reachable_declaring(s, x, a, n) ==> declared_names(x)(n)
}

/// Well-formedness constraint: Parsed Entity, XML 1.0 (Fifth Edition) §4.1, on every entity
/// reference the document reaches, directly or through replacement texts: "An entity reference
/// MUST NOT contain the name of an unparsed entity."
pub open spec fn entities_parsed() -> Lang {
    |s: Seq<u32>| forall|x: Seq<u32>, a: bool, n: Seq<u32>| #[trigger] reachable(s, x, a, n) ==> !ge_binds(x, n, unparsed_def())
}

/// Well-formedness constraint: No External Entity References, XML 1.0 (Fifth Edition) §3.1,
/// on every entity reference the document reaches in an attribute value: "Attribute values
/// MUST NOT contain direct or indirect entity references to external entities."
pub open spec fn entities_att_no_external() -> Lang {
    |s: Seq<u32>| forall|x: Seq<u32>, n: Seq<u32>| #[trigger] reachable(s, x, true, n) ==> !ge_binds(x, n, external_def())
}

// --- Expansion --------------------------------------------------------------------------------

/// Emits the expansion of a [68] `EntityRef` in context `in_att`, given the expansions `inner`
/// of names.
pub open spec fn exp_leaf(inner: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool, in_att: bool) -> Traced<u32> {
    |s: Seq<u32>, o: Seq<u32>| p_entity_ref()(s) && inner(in_att, ref_name(s), o)
}

/// One level of expansion (§4.4): the expansion `t` of a reference to `n` in context `in_att`,
/// given the expansions `inner` of the references in replacement texts. An internal entity
/// expands to its replacement text with each reference in it expanded; a predefined entity
/// the subset does not declare, to its character (§4.6). Any other reference stays as it is
/// (decision 0005): external and unparsed entities are not read, and an undeclared name is
/// allowed only where WFC Entity Declared does not apply.
pub open spec fn exp_with(x: Seq<u32>, inner: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool) -> spec_fn(bool, Seq<u32>, Seq<u32>) -> bool {
    |in_att: bool, n: Seq<u32>, t: Seq<u32>|
        if exists|r: Seq<u32>| rt_of(x, n, r) {
            exists|r: Seq<u32>|
                rt_of(x, n, r) && if in_att {
                    att_text_t(copy(), char_of_ref(), exp_leaf(inner, true))(r, t)
                } else {
                    content_t(copy(), char_of_ref(), exp_leaf(inner, false), exp_leaf(inner, true))(r, t)
                }
        } else if predefined_entity(n) && !ge_declared_in(x, n) {
            t == seq![predefined_char(n)]
        } else {
            t == ref_text(n)
        }
}

/// The expansions of references nested at most `f` deep.
pub open spec fn exp_at(x: Seq<u32>, f: nat) -> spec_fn(bool, Seq<u32>, Seq<u32>) -> bool
    decreases f,
{
    if f == 0 {
        |in_att: bool, n: Seq<u32>, t: Seq<u32>| false
    } else {
        exp_with(x, exp_at(x, (f - 1) as nat))
    }
}

/// The expansion `e` of the document `s`: `s` with each entity reference in its document
/// element expanded.
pub open spec fn doc_expansion(s: Seq<u32>, e: Seq<u32>) -> bool {
    exists|x: Seq<u32>, i: int, j: int, f: nat, t: Seq<u32>|
        #![trigger doc_split(s, x, i, j), exp_at(x, f), t.len()]
        doc_split(s, x, i, j) && element_t(
            copy(),
            char_of_ref(),
            exp_leaf(exp_at(x, f), false),
            exp_leaf(exp_at(x, f), true),
        )(s.subrange(i, j), t) && e == s.subrange(0, i) + t + s.subrange(j, s.len() as int)
}

// --- Measures ---------------------------------------------------------------------------------
//
// A measure is `(depth, count, size)`: how deeply expansions nest, how many references are
// expanded, and how many characters of replacement text are copied.

/// The measures `ms` of a list of references combined: the deepest depth, and the sums of
/// counts and sizes.
pub open spec fn combine_measures(ms: Seq<(nat, nat, nat)>) -> (nat, nat, nat)
    decreases ms.len(),
{
    if ms.len() == 0 {
        (0nat, 0nat, 0nat)
    } else {
        let a = ms[0];
        let b = combine_measures(ms.subrange(1, ms.len() as int));
        (
            if a.0 >= b.0 {
                a.0
            } else {
                b.0
            },
            a.1 + b.1,
            a.2 + b.2,
        )
    }
}

/// The measures of the references `ns`, given those of single references, `inner`: one
/// measure per reference, combined (`combine_measures`; ledger 0012).
pub open spec fn measures_of(inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool, ns: Seq<(bool, Seq<u32>)>, m: (nat, nat, nat)) -> bool {
    exists|ms: Seq<(nat, nat, nat)>|
        #![trigger combine_measures(ms)]
        ms.len() == ns.len() && (forall|i: int| 0 <= i < ns.len() ==> inner(ns[i].0, ns[i].1, #[trigger] ms[i]))
            && m == combine_measures(ms)
}

/// One level of measures: expanding a reference to an internal entity `n` with replacement
/// text `r` is one expansion, one level deeper than those of the references in `r`, and copies
/// `r`. Other references expand nothing (`exp_with`).
pub open spec fn measure_with(x: Seq<u32>, inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool) -> spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool {
    |a: bool, n: Seq<u32>, m: (nat, nat, nat)|
        if exists|r: Seq<u32>| rt_of(x, n, r) {
            exists|r: Seq<u32>, ns: Seq<(bool, Seq<u32>)>, mm: (nat, nat, nat)|
                rt_of(x, n, r) && rt_refs(a, r, ns) && measures_of(inner, ns, mm) && m == (mm.0 + 1, mm.1 + 1, mm.2 + r.len())
        } else {
            m == (0nat, 0nat, 0nat)
        }
}

/// The measures of references nested at most `f` deep.
pub open spec fn measure_at(x: Seq<u32>, f: nat) -> spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool
    decreases f,
{
    if f == 0 {
        |a: bool, n: Seq<u32>, m: (nat, nat, nat)| false
    } else {
        measure_with(x, measure_at(x, (f - 1) as nat))
    }
}

/// The measures of reading the DTD, `md`, and of expanding the document element, `me`,
/// together: the deeper depth (the two expansions are independent), and the sums of counts and
/// sizes (decision 0008).
pub open spec fn combine_doc(md: (nat, nat, nat), me: (nat, nat, nat)) -> (nat, nat, nat) {
    (if md.0 < me.0 { me.0 } else { md.0 }, md.1 + me.1, md.2 + me.2)
}

/// The measure `m` of expanding the references in the default values of the [52] `AttlistDecl`
/// `r` of the DTD as read, over the declarations read before it (decision 0009, decision 5).
pub open spec fn root_measure(r: DefaultRoot, m: (nat, nat, nat)) -> bool {
    exists|ns: Seq<(bool, Seq<u32>)>, f: nat| #[trigger] attlist_default_refs()(r.3, ns) && #[trigger] measures_of(measure_at(r.0, f), ns, m)
}

/// The measures `m` of expanding the default values of the DTD as read from the internal
/// subset `x0` of `s` (`dtd_roots`): a measure for each `AttlistDecl`, combined as references
/// side by side are (`combine_measures`). Each default value is expanded when its declaration
/// is processed, whether or not the document uses it (decision 0009, decision 5).
pub open spec fn dflt_measures(s: Seq<u32>, x0: Seq<u32>, m: (nat, nat, nat)) -> bool {
    exists|ms: Seq<(nat, nat, nat)>|
        #![trigger combine_measures(ms)]
        ms.len() == dtd_roots(doc_standalone(s), x0).len() && (forall|k: int|
            0 <= k < ms.len() ==> root_measure(dtd_roots(doc_standalone(s), x0)[k], #[trigger] ms[k])) && m == combine_measures(ms)
}

/// The measures `m` of the document `s`: of reading its internal subset `x0` (`dtd_measure`),
/// of expanding the default values of the DTD as read (`dflt_measures`, decision 0009, ledger
/// 0022), and of expanding its document element over the DTD as read (decision 0008).
pub open spec fn doc_measures(s: Seq<u32>, m: (nat, nat, nat)) -> bool {
    exists|
        x0: Seq<u32>,
        i: int,
        j: int,
        ns: Seq<(bool, Seq<u32>)>,
        f: nat,
        md: (nat, nat, nat),
        mdf: (nat, nat, nat),
        me: (nat, nat, nat),
    |
        #![trigger doc_split_raw(s, x0, i, j), measures_of(measure_at(dtd_text(s, x0), f), ns, me), dtd_measure(s, x0, md), dflt_measures(s, x0, mdf)]
        doc_split_raw(s, x0, i, j) && dtd_measure(s, x0, md) && dflt_measures(s, x0, mdf) && element_refs()(s.subrange(i, j), ns)
            && measures_of(measure_at(dtd_text(s, x0), f), ns, me) && m == combine_doc(combine_doc(md, mdf), me)
}

// --- The outcome ------------------------------------------------------------------------------

/// The measure the limit `l` bounds, and its budget.
pub open spec fn over(l: Limit, m: (nat, nat, nat), b: Budget) -> bool {
    match l {
        Limit::EntityExpansionDepth => m.0 > b.max_depth as nat,
        Limit::EntityExpansionCount => m.1 > b.max_count as nat,
        Limit::EntityExpansionSize => m.2 > b.max_size as nat,
    }
}

/// The document's measures exceed the budget's limit `l`.
pub open spec fn exceeds(s: Seq<u32>, b: Budget, l: Limit) -> bool {
    exists|m: (nat, nat, nat)| #[trigger] doc_measures(s, m) && over(l, m, b)
}

/// The outcome of expanding the document `s` within the budget `b`: [1] `document`; then the
/// reading of its internal subset with the budget, whose first event decides (a failure,
/// `dtd_fails`, or a limit, `dtd_limit`; decisions 0007 and 0008, ledgers 0015 and 0016); then
/// the first of the eight constraints of this module that it breaks, else the first limit its
/// measures exceed (depth, count, size), else within budget. The other constraints of earlier
/// steps are not checked here; the outcome of a whole document checks them too (decision 0006).
pub open spec fn spec_expansion_result(s: Seq<u32>, b: Budget) -> ExpansionResult {
    if !p_document()(s) {
        ExpansionResult::NotWellFormed(Rule::P1Document)
    } else if dtd_fails(s, b, Rule::WfcNoRecursion) {
        ExpansionResult::NotWellFormed(Rule::WfcNoRecursion)
    } else if dtd_fails(s, b, Rule::WfcPeBetweenDeclarations) {
        ExpansionResult::NotWellFormed(Rule::WfcPeBetweenDeclarations)
    } else if dtd_fails(s, b, Rule::WfcPEsInInternalSubset) {
        ExpansionResult::NotWellFormed(Rule::WfcPEsInInternalSubset)
    } else if dtd_limit(s, b, Limit::EntityExpansionDepth) {
        ExpansionResult::ResourceLimit(Limit::EntityExpansionDepth)
    } else if dtd_limit(s, b, Limit::EntityExpansionCount) {
        ExpansionResult::ResourceLimit(Limit::EntityExpansionCount)
    } else if dtd_limit(s, b, Limit::EntityExpansionSize) {
        ExpansionResult::ResourceLimit(Limit::EntityExpansionSize)
    } else if !wfc_no_recursion()(s) {
        ExpansionResult::NotWellFormed(Rule::WfcNoRecursion)
    } else if !entities_legal_characters()(s) {
        ExpansionResult::NotWellFormed(Rule::WfcLegalCharacter)
    } else if !entities_content()(s) {
        ExpansionResult::NotWellFormed(Rule::P43Content)
    } else if !entities_att_no_lt()(s) {
        ExpansionResult::NotWellFormed(Rule::WfcNoLtInAttributeValues)
    } else if !entities_att_text()(s) {
        ExpansionResult::NotWellFormed(Rule::P10AttValue)
    } else if !entities_declared()(s) {
        ExpansionResult::NotWellFormed(Rule::WfcEntityDeclared)
    } else if !entities_parsed()(s) {
        ExpansionResult::NotWellFormed(Rule::WfcParsedEntity)
    } else if !entities_att_no_external()(s) {
        ExpansionResult::NotWellFormed(Rule::WfcNoExternalEntityReferences)
    } else if exceeds(s, b, Limit::EntityExpansionDepth) {
        ExpansionResult::ResourceLimit(Limit::EntityExpansionDepth)
    } else if exceeds(s, b, Limit::EntityExpansionCount) {
        ExpansionResult::ResourceLimit(Limit::EntityExpansionCount)
    } else if exceeds(s, b, Limit::EntityExpansionSize) {
        ExpansionResult::ResourceLimit(Limit::EntityExpansionSize)
    } else {
        ExpansionResult::WithinBudget
    }
}

// --- T4a: bounded expansion -------------------------------------------------------------------

/// Theorem T4a (plan §6.2 T4, spec part; decision 0006, part 2 amended by decision 0008),
/// proven in `interp::t4a::lemma_t4a`. For every document `s` and budget `b`, about
/// `spec_expansion_result`, which checks [1] `document` and the constraints of this module only:
///
/// 1. Within budget, the document's expansion exists, and every expansion is at most
///    `|s| + max_size` long, with every measure (the DTD's reading and the document element's
///    expansion together) within the budget.
/// 2. `ResourceLimit(l)` only when the reading of the DTD exceeded `l` first (`dtd_limit`), or
///    when the expansion exists and is well defined (no recursion, every replacement text
///    well-formed where it is used) and its measure for `l` exceeds the budget.
/// 3. A larger budget never turns a document within budget into one over it.
pub open spec fn t4a_statement() -> bool {
    forall|s: Seq<u32>, b: Budget|
        {
            &&& spec_expansion_result(s, b) == ExpansionResult::WithinBudget ==> {
                &&& exists|e: Seq<u32>| doc_expansion(s, e)
                &&& forall|e: Seq<u32>| #[trigger] doc_expansion(s, e) ==> e.len() <= s.len() + b.max_size as nat
                &&& forall|m: (nat, nat, nat)|
                    #[trigger] doc_measures(s, m) ==> m.0 <= b.max_depth as nat && m.1 <= b.max_count as nat && m.2
                        <= b.max_size as nat
            }
            &&& forall|l: Limit|
                #[trigger] spec_expansion_result(s, b) == ExpansionResult::ResourceLimit(l) ==> dtd_limit(s, b, l) || ((exists|e: Seq<u32>|
                    doc_expansion(s, e)) && wfc_no_recursion()(s) && entities_content()(s) && entities_att_text()(s) && exceeds(s, b, l))
            &&& forall|b2: Budget|
                spec_expansion_result(s, b) == ExpansionResult::WithinBudget && b.max_depth <= b2.max_depth && b.max_count
                    <= b2.max_count && b.max_size <= b2.max_size ==> #[trigger] spec_expansion_result(s, b2)
                    == ExpansionResult::WithinBudget
        }
}

} // verus!
