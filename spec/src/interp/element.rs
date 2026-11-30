//! Checkers for XML 1.0 (Fifth Edition) §3: the spike's bare-element fragment, and
//! productions [39] to [44].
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
use crate::common::{p_att_value, p_s};
#[cfg(verus_only)]
use crate::element::*;
use crate::element::{GT, LT, SLASH};
#[cfg(verus_only)]
use crate::element::{
    bare_element, p_bare_element, spec_bare_element_result, wfc_element_type_match,
};
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::cdata::ends_cd_sect;
use crate::interp::chardata::ends_char_data;
use crate::interp::comment::ends_comment;
use crate::interp::common::{ends_att_value, ends_opt_s, ends_s};
#[cfg(verus_only)]
use crate::interp::depth::*;
use crate::interp::ends::*;
use crate::interp::names::ends_name;
use crate::interp::names::is_name;
use crate::interp::pi::ends_pi;
use crate::interp::references::ends_reference;
use crate::interp::xml_decl::ends_eq;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::names::{p_name, p_name_char, p_name_start_char};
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

/// `>` is never part of a name, so the first `>` after `<` ends the start-tag name.
proof fn lemma_gt_not_name_char()
    ensures
        !p_name_start_char(GT),
        !p_name_char(GT),
{
}

/// Every way of reading `s` as `<start></end>` agrees on where the pieces are, given the
/// position `k` of the first `>` at or after index 1 (or `k == s.len()` if there is none).
proof fn lemma_decomposition_is_unique(s: Seq<u32>, k: int)
    requires
        1 <= k <= s.len(),
        forall|j: int| 1 <= j < k ==> s[j] != GT,
        k < s.len() ==> s[k] == GT,
    ensures
        forall|start: Seq<u32>, end: Seq<u32>|
            p_name(start) && p_name(end) && s == #[trigger] bare_element(start, end) ==> {
                &&& k < s.len()
                &&& start.len() + 1 == k
                &&& start == s.subrange(1, k)
                &&& end == s.subrange(k + 3, s.len() - 1)
                &&& s[0] == LT && s[k + 1] == LT && s[k + 2] == SLASH && s[s.len() - 1] == GT
                &&& k + 4 < s.len()
            },
{
    lemma_gt_not_name_char();
    assert forall|start: Seq<u32>, end: Seq<u32>|
        p_name(start) && p_name(end) && s == #[trigger] bare_element(start, end) implies {
            &&& k < s.len()
            &&& start.len() + 1 == k
            &&& start == s.subrange(1, k)
            &&& end == s.subrange(k + 3, s.len() - 1)
            &&& s[0] == LT && s[k + 1] == LT && s[k + 2] == SLASH && s[s.len() - 1] == GT
            &&& k + 4 < s.len()
        } by {
        let kd: int = start.len() as int + 1;
        assert(s.len() == start.len() + end.len() + 5);
        assert(s[kd] == GT);
        assert forall|j: int| 1 <= j < kd implies s[j] != GT by {
            assert(s[j] == start[j - 1]);
            if j == 1 {
                assert(p_name_start_char(start[0]));
            } else {
                assert(p_name_char(start[j - 1]));
            }
        }
        assert(kd == k);
        assert(start =~= s.subrange(1, k));
        assert(end =~= s.subrange(k + 3, s.len() - 1));
    }
}

/// Executable equality of two code-point slices.
fn slices_equal(a: &[u32], b: &[u32]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a@.len(),
            a@.len() == b@.len(),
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

/// Executable check for the bare-element fragment, proven equal to
/// `spec_bare_element_result`.
pub fn check_bare_element(s: &[u32]) -> (r: WfResult)
    ensures
        r == spec_bare_element_result(s@),
{
    let n = s.len();
    if n == 0 {
        assert(!p_bare_element(s@)) by {
            if p_bare_element(s@) {
                let (a, b) = choose|a: Seq<u32>, b: Seq<u32>|
                    p_name(a) && p_name(b) && s@ == #[trigger] bare_element(a, b);
                assert(bare_element(a, b).len() >= 5);
            }
        }
        return WfResult::NotWellFormed(Rule::P39Element);
    }
    // Find the first '>' at or after index 1.
    let mut k: usize = 1;
    while k < n && s[k] != GT
        invariant
            1 <= k <= n,
            n == s@.len(),
            forall|j: int| 1 <= j < k ==> s@[j] != GT,
        decreases n - k,
    {
        k += 1;
    }
    proof {
        lemma_decomposition_is_unique(s@, k as int);
    }
    if k == n || s[0] != LT || n - k <= 4 || s[k + 1] != LT || s[k + 2] != SLASH
        || s[n - 1] != GT
    {
        return WfResult::NotWellFormed(Rule::P39Element);
    }
    let start = slice_subrange(s, 1, k);
    let end = slice_subrange(s, k + 3, n - 1);
    if !is_name(start) || !is_name(end) {
        return WfResult::NotWellFormed(Rule::P39Element);
    }
    assert(s@ =~= bare_element(start@, end@));
    assert(p_bare_element(s@));
    if !slices_equal(start, end) {
        assert(!wfc_element_type_match(s@));
        return WfResult::NotWellFormed(Rule::WfcElementTypeMatch);
    }
    WfResult::WellFormed
}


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

/// Ends of `cat(p_name_grammar(), cat(p_eq(), p_att_value()))`.
fn ends_attribute_part_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_name_grammar(), cat(p_eq(), p_att_value())), r@),
{
    ends_cat(s, k, &ends_name, &ends_attribute_part_2, Ghost(p_name_grammar()), Ghost(cat(p_eq(), p_att_value())))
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

/// Ends of `(S Attribute)*`.
fn ends_atts(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, star(cat(p_s(), p_attribute())), r@),
{
    ends_star(s, k, &ends_atts_1, Ghost(cat(p_s(), p_attribute())))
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
fn ends_stag_part_4(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(opt(p_s()), lit(str(">"))), r@),
{
    ends_cat(s, k, &ends_opt_s, &ends_lit_x3e, Ghost(opt(p_s())), Ghost(lit(str(">"))))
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

/// Ends of `cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">")))))`.
fn ends_stag_part_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))), r@),
{
    ends_cat(s, k, &ends_name, &ends_stag_part_3, Ghost(p_name_grammar()), Ghost(cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))))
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

/// Ends of [40] `STag`.
pub fn ends_stag(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_stag(), r@),
{
    ends_stag_part_1(s, k)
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

/// Ends of `cat(p_name_grammar(), cat(opt(p_s()), lit(str(">"))))`.
fn ends_etag_part_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_name_grammar(), cat(opt(p_s()), lit(str(">")))), r@),
{
    ends_cat(s, k, &ends_name, &ends_stag_part_4, Ghost(p_name_grammar()), Ghost(cat(opt(p_s()), lit(str(">")))))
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

/// Ends of [42] `ETag`.
pub fn ends_etag(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_etag(), r@),
{
    ends_etag_part_1(s, k)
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

/// Ends of `cat(opt(p_s()), lit(str("/>")))`.
fn ends_empty_elem_tag_part_4(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(opt(p_s()), lit(str("/>"))), r@),
{
    ends_cat(s, k, &ends_opt_s, &ends_lit_x2f_x3e, Ghost(opt(p_s())), Ghost(lit(str("/>"))))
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

/// Ends of `cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>")))))`.
fn ends_empty_elem_tag_part_2(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>"))))), r@),
{
    ends_cat(s, k, &ends_name, &ends_empty_elem_tag_part_3, Ghost(p_name_grammar()), Ghost(cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>"))))))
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

/// Ends of [44] `EmptyElemTag`.
pub fn ends_empty_elem_tag(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_empty_elem_tag(), r@),
{
    ends_empty_elem_tag_part_1(s, k)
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

/// Ends of `alt(p_cd_sect(), alt(p_pi(), p_comment()))`.
fn ends_items_1(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(p_cd_sect(), alt(p_pi(), p_comment())), r@),
{
    ends_alt(s, k, &ends_cd_sect, &ends_items_2, Ghost(p_cd_sect()), Ghost(alt(p_pi(), p_comment())))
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

// --- Productions [39] to [44] -----------------------------------------------------------------

/// [39] as a function of its inner `element`, for the generic depth lemmas.
pub open spec fn element_fn() -> spec_fn(Lang) -> Lang {
    |e: Lang| element_with(e)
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
    assert forall|a: Lang, b: Lang, n: int| #[trigger] sub_within(0x3C, a, b, n) implies sub_within(
        0x3C,
        element_fn()(a),
        element_fn()(b),
        n + 1,
    ) by {
        let items = alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())));
        let cd = opt(p_char_data());
        lemma_sub_refl(0x3C, items, n);
        lemma_sub_refl(0x3C, cd, n);
        lemma_sub_refl(0x3C, p_etag(), n);
        lemma_sub_refl(0x3C, p_empty_elem_tag(), n + 1);
        lemma_sub_alt(0x3C, a, items, b, items, n);
        lemma_sub_cat(0x3C, alt(a, items), cd, alt(b, items), cd, n);
        lemma_sub_star(0x3C, cat(alt(a, items), cd), cat(alt(b, items), cd), n);
        lemma_sub_cat(0x3C, cd, star(cat(alt(a, items), cd)), cd, star(cat(alt(b, items), cd)), n);
        lemma_sub_cat(0x3C, content_with(a), p_etag(), content_with(b), p_etag(), n);
        lemma_sub_lead(0x3C, p_stag(), cat(content_with(a), p_etag()), cat(content_with(b), p_etag()), n);
        lemma_sub_alt(
            0x3C,
            p_empty_elem_tag(),
            cat(p_stag(), cat(content_with(a), p_etag())),
            p_empty_elem_tag(),
            cat(p_stag(), cat(content_with(b), p_etag())),
            n + 1,
        );
    }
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
    let ge: Ghost<Lang> = Ghost(e);
    let item = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fe, s, ge@),
            ends_fn_at(fitems, s, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
        ensures
            is_ends(s@, k as int, alt(ge@, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))), r@),
        { ends_alt(s, k, fe, fitems, ge, Ghost(alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment()))))) };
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
            ends_fn_at(fitems, s, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
            ends_fn_at(fcd, s, p_char_data()),
        ensures
            is_ends(s@, k as int, cat(alt(ge@, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))), opt(p_char_data())), r@),
        { ends_cat(s, k, &item, &ocd, Ghost(alt(ge@, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment()))))), Ghost(opt(p_char_data()))) };
    let pieces = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fe, s, ge@),
            ends_fn_at(fitems, s, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
            ends_fn_at(fcd, s, p_char_data()),
        ensures
            is_ends(s@, k as int, star(cat(alt(ge@, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))), opt(p_char_data()))), r@),
        { ends_star(s, k, &piece, Ghost(cat(alt(ge@, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))), opt(p_char_data())))) };
    ends_cat(
        s,
        k,
        &ocd,
        &pieces,
        Ghost(opt(p_char_data())),
        Ghost(star(cat(alt(e, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))), opt(p_char_data())))),
    )
}

/// Ends of [39] with the inner `element` decided by `fe` and the tags and the other parts of
/// [43] by the leaf operands.
// Leaf operands are passed separately so that tables can stand in for them.
#[allow(clippy::too_many_arguments)]
pub fn ends_element_with<FE: Fn(&[u32], usize) -> Vec<bool>, FS: Fn(&[u32], usize) -> Vec<bool>, FT: Fn(&[u32], usize) -> Vec<bool>, FM: Fn(&[u32], usize) -> Vec<bool>, FI: Fn(&[u32], usize) -> Vec<bool>, FC: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    k: usize,
    fe: &FE,
    Ghost(e): Ghost<Lang>,
    fstag: &FS,
    fetag: &FT,
    fempty: &FM,
    fitems: &FI,
    fcd: &FC,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fe, s, e),
        ends_fn_at(fstag, s, p_stag()),
        ends_fn_at(fetag, s, p_etag()),
        ends_fn_at(fempty, s, p_empty_elem_tag()),
        ends_fn_at(fitems, s, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
        ends_fn_at(fcd, s, p_char_data()),
    ensures
        is_ends(s@, k as int, element_with(e), r@),
{
    let ge: Ghost<Lang> = Ghost(e);
    let content = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fe, s, ge@),
            ends_fn_at(fitems, s, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
            ends_fn_at(fcd, s, p_char_data()),
        ensures
            is_ends(s@, k as int, content_with(ge@), r@),
        { ends_content_with(s, k, fe, ge, fitems, fcd) };
    let full = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fe, s, ge@),
            ends_fn_at(fitems, s, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
            ends_fn_at(fcd, s, p_char_data()),
            ends_fn_at(fstag, s, p_stag()),
            ends_fn_at(fetag, s, p_etag()),
        ensures
            is_ends(s@, k as int, cat(p_stag(), cat(content_with(ge@), p_etag())), r@),
        { ends_cat3(s, k, fstag, &content, fetag, Ghost(p_stag()), Ghost(content_with(ge@)), Ghost(p_etag())) };
    ends_alt(
        s,
        k,
        fempty,
        &full,
        Ghost(p_empty_elem_tag()),
        Ghost(cat(p_stag(), cat(content_with(e), p_etag()))),
    )
}

/// For every start position in `s`, the ends of `element_at(d + 1)`, from the table for
/// `element_at(d)`.
#[allow(clippy::too_many_arguments)]
fn element_table_step<FS: Fn(&[u32], usize) -> Vec<bool>, FT: Fn(&[u32], usize) -> Vec<bool>, FM: Fn(&[u32], usize) -> Vec<bool>, FI: Fn(&[u32], usize) -> Vec<bool>, FC: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    prev: &[Vec<bool>],
    Ghost(d): Ghost<nat>,
    fstag: &FS,
    fetag: &FT,
    fempty: &FM,
    fitems: &FI,
    fcd: &FC,
) -> (t: Vec<Vec<bool>>)
    requires
        prev@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, element_at(d), #[trigger] prev@[k]@),
        ends_fn_at(fstag, s, p_stag()),
        ends_fn_at(fetag, s, p_etag()),
        ends_fn_at(fempty, s, p_empty_elem_tag()),
        ends_fn_at(fitems, s, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
        ends_fn_at(fcd, s, p_char_data()),
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, element_at(d + 1), #[trigger] t@[k]@),
{
    let _gd: Ghost<nat> = Ghost(d);
    let look = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            prev@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, element_at(_gd@), #[trigger] prev@[k]@),
        ensures
            is_ends(_s2@, k2 as int, element_at(_gd@), r@),
        { copy_ends_of(&prev[k2]) };
    assert(element_at(d + 1) == element_with(element_at(d)));
    assert forall|k2: usize| k2 <= s@.len() implies #[trigger] look.requires((s, k2)) by {}
    assert forall|k2: usize, r: Vec<bool>|
        k2 <= s@.len() && #[trigger] look.ensures((s, k2), r) implies is_ends(
            s@,
            k2 as int,
            element_at(_gd@),
            r@,
        ) by {}
    let mut t: Vec<Vec<bool>> = Vec::new();
    let mut k: usize = 0;
    while k < prev.len()
        invariant
            ends_fn_at(&look, s, element_at(_gd@)),
            k <= prev@.len(),
            t@.len() == k,
            _gd@ == d,
            element_at(d + 1) == element_with(element_at(_gd@)),
            prev@.len() == s@.len() + 1,
            ends_fn_at(fstag, s, p_stag()),
            ends_fn_at(fetag, s, p_etag()),
            ends_fn_at(fempty, s, p_empty_elem_tag()),
            ends_fn_at(fitems, s, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
            ends_fn_at(fcd, s, p_char_data()),
            forall|k2: int| 0 <= k2 < k ==> is_ends(s@, k2, element_at(d + 1), #[trigger] t@[k2]@),
        decreases prev@.len() - k,
    {
        let e = ends_element_with(s, k, &look, Ghost(element_at(_gd@)), fstag, fetag, fempty, fitems, fcd);
        t.push(e);
        k += 1;
    }
    t
}

/// For every start position in `s`, the ends of [39], from a table at depth
/// `count_of('<', s) + 1`, which decides [39] for every part of `s`.
pub fn element_table(s: &[u32]) -> (t: Vec<Vec<bool>>)
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] t@[k]@),
{
    let tstag = table_of(s, &ends_stag, Ghost(p_stag()));
    let tetag = table_of(s, &ends_etag, Ghost(p_etag()));
    let tempty = table_of(s, &ends_empty_elem_tag, Ghost(p_empty_elem_tag()));
    let titems = table_of(s, &ends_items, Ghost(alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))));
    let tcd = table_of(s, &ends_char_data, Ghost(p_char_data()));
    let lstag = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tstag@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_stag(), #[trigger] tstag@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_stag(), r@),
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
            forall|k2: int| 0 <= k2 < k ==> is_ends(s@, k2, element_at(0), #[trigger] t@[k2]@),
        decreases z@.len() - k,
    {
        let r = no_ends(s);
        t.push(r);
        k += 1;
    }
    // Iterate up to depth `c + 1`, but stop as soon as a depth's table equals the previous
    // one: [39] is local (`lemma_element_local`), so no deeper depth can change it.
    let mut i: usize = 0;
    let mut stable = false;
    while i < c + 1 && !stable
        invariant
            i <= c + 1,
            c + 1 <= usize::MAX,
            t@.len() == s@.len() + 1,
            forall|k2: int| 0 <= k2 <= s@.len() ==> is_ends(s@, k2, element_at(i as nat), #[trigger] t@[k2]@),
            stable ==> forall|k2: int| 0 <= k2 <= s@.len() ==> is_ends(s@, k2, element_at((c + 1) as nat), #[trigger] t@[k2]@),
            ends_fn_at(&lstag, s, p_stag()),
            ends_fn_at(&letag, s, p_etag()),
            ends_fn_at(&lempty, s, p_empty_elem_tag()),
            ends_fn_at(&litems, s, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
            ends_fn_at(&lcd, s, p_char_data()),
        decreases c + 1 - i, if stable { 0int } else { 1int },
    {
        let next = element_table_step(s, &t, Ghost(i as nat), &lstag, &letag, &lempty, &litems, &lcd);
        if tables_equal(&next, &t) {
            proof {
                lemma_element_stable(s@, t@, next@, i as nat, (c + 1) as nat);
            }
            stable = true;
        } else {
            t = next;
            i += 1;
        }
    }
    proof {
        lemma_element_nests();
        lemma_element_fix();
        lemma_fix_in_input(0x3C, element_fn(), s@, (c + 1) as nat);
        lemma_element_at_iter((c + 1) as nat);
        assert forall|k: int| 0 <= k <= s@.len() implies is_ends(s@, k, p_element(), #[trigger] t@[k]@) by {
            assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] t@[k]@[j] <==> (k <= j
                && p_element()(s@.subrange(k, j)))) by {
                if k <= j {
                    assert(p_element()(s@.subrange(k, j)) == element_at((c + 1) as nat)(s@.subrange(k, j)));
                }
            }
        }
    }
    t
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
    assert forall|s: Seq<u32>, a: Lang, b: Lang| #[trigger] inside(s, a, b) implies inside(
        s,
        element_fn()(a),
        element_fn()(b),
    ) by {
        let items = alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())));
        let cd = opt(p_char_data());
        lemma_inside_refl(s, items);
        lemma_inside_refl(s, cd);
        lemma_inside_refl(s, p_stag());
        lemma_inside_refl(s, p_etag());
        lemma_inside_refl(s, p_empty_elem_tag());
        lemma_inside_alt(s, a, items, b, items);
        lemma_inside_cat(s, alt(a, items), cd, alt(b, items), cd);
        lemma_inside_star(s, cat(alt(a, items), cd), cat(alt(b, items), cd));
        lemma_inside_cat(s, cd, star(cat(alt(a, items), cd)), cd, star(cat(alt(b, items), cd)));
        lemma_inside_cat(s, content_with(a), p_etag(), content_with(b), p_etag());
        lemma_inside_cat(s, p_stag(), cat(content_with(a), p_etag()), p_stag(), cat(content_with(b), p_etag()));
        lemma_inside_alt(
            s,
            p_empty_elem_tag(),
            cat(p_stag(), cat(content_with(a), p_etag())),
            p_empty_elem_tag(),
            cat(p_stag(), cat(content_with(b), p_etag())),
        );
    }
}

/// If the tables for depths `d` and `d + 1` are equal, the one for `d` is also the table for
/// any deeper depth `e`.
proof fn lemma_element_stable(s: Seq<u32>, t: Seq<Vec<bool>>, next: Seq<Vec<bool>>, d: nat, e: nat)
    requires
        d <= e,
        t.len() == s.len() + 1,
        next.len() == s.len() + 1,
        forall|k: int| 0 <= k <= s.len() ==> #[trigger] t[k]@ == next[k]@,
        forall|k: int| 0 <= k <= s.len() ==> is_ends(s, k, element_at(d), #[trigger] t[k]@),
        forall|k: int| 0 <= k <= s.len() ==> is_ends(s, k, element_at(d + 1), #[trigger] next[k]@),
    ensures
        forall|k: int| 0 <= k <= s.len() ==> is_ends(s, k, element_at(e), #[trigger] t[k]@),
{
    lemma_element_at_iter(d);
    lemma_element_at_iter(d + 1);
    lemma_element_at_iter(e);
    assert forall|i: int, j: int| 0 <= i <= j <= s.len() implies element_at(d)(s.subrange(i, j)) == element_at(d + 1)(#[trigger] s.subrange(i, j)) by {
        assert(is_ends(s, i, element_at(d), t[i]@));
        assert(is_ends(s, i, element_at(d + 1), next[i]@));
        assert(t[i]@[j] == next[i]@[j]);
    }
    assert(agree_in(s, iter_at(element_fn(), d), iter_at(element_fn(), d + 1)));
    lemma_element_local();
    lemma_iter_stable(element_fn(), s, d, e);
    assert forall|k: int| 0 <= k <= s.len() implies is_ends(s, k, element_at(e), #[trigger] t[k]@) by {
        assert(is_ends(s, k, element_at(d), t[k]@));
        assert forall|j: int| 0 <= j <= s.len() implies (#[trigger] t[k]@[j] <==> (k <= j && element_at(e)(s.subrange(k, j)))) by {
            if k <= j {
                assert(element_at(d)(s.subrange(k, j)) == element_at(e)(s.subrange(k, j)));
            }
        }
    }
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

} // verus!
