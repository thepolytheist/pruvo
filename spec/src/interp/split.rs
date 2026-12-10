//! The document splits one way (decision 0012, PR 4b.4a): in `expansion::doc_split_raw`, the
//! end of the prolog and the internal subset are fixed by where the document element starts.
//!
//! The pieces: a run of items and white space (`Misc*`, [28b] `intSubset`) ends at one place
//! (`lemma_det_star_ws`); the XML declaration ends at its only `>` (`lemma_xml_decl_det`); the
//! document type declaration ends at one place and holds one internal subset
//! (`lemma_doctype_unique`); and so the prolog does (`lemma_prolog_unique`).

#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::*;
#[cfg(verus_only)]
use crate::document::p_document;
#[cfg(verus_only)]
use crate::dtd::*;
#[cfg(verus_only)]
use crate::element::{element_at, p_element};
#[cfg(verus_only)]
use crate::encoding::*;
#[cfg(verus_only)]
use crate::entities::{doctypedecl_with, empty_when_empty, exactly, prolog_with, subset_part};
#[cfg(verus_only)]
use crate::entity_decl::p_external_id;
#[cfg(verus_only)]
use crate::expansion::doc_split_raw;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::document::document_ends;
use crate::interp::element::element_table;
use crate::interp::element_decl::cp_wtable;
#[cfg(verus_only)]
use crate::interp::ends::is_ends;
#[cfg(verus_only)]
use crate::interp::entities::{dsplit, lemma_cat_in, lemma_dsplit, lemma_mid};
use crate::interp::entities::{splits_with, w_int_subset_c};
#[cfg(verus_only)]
use crate::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use crate::interp::unique::*;
use crate::interp::wends::Ends;
#[cfg(verus_only)]
use crate::names::*;
#[cfg(verus_only)]
use crate::pi::*;
#[cfg(verus_only)]
use crate::prolog::*;
#[cfg(verus_only)]
use crate::references::p_pe_reference;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- Runs of items and white space -------------------------------------------------------------

/// Characters that are not white space.
pub open spec fn nonspace() -> spec_fn(u32) -> bool {
    |c: u32| !space()(c)
}

/// The facts `lemma_det_star_ws` needs: the items of `m` are `S` and the strings of `a`, which end
/// at one place, start with a character that is not white space, and cannot start where `h` does.
pub open spec fn star_ws_ok(m: Lang, a: Lang, h: Lang) -> bool {
    &&& forall|t: Seq<u32>| #[trigger] m(t) ==> a(t) || p_s()(t)
    &&& forall|t: Seq<u32>| #[trigger] p_s()(t) ==> m(t)
    &&& det(a, anything())
    &&& firsts(a, nonspace())
    &&& excl(a, h)
    &&& firsts(h, nonspace())
}

/// White space after its first character is white space, or nothing.
proof fn lemma_s_tail(t: Seq<u32>)
    requires
        p_s()(t),
    ensures
        t.len() > 0,
        space()(t[0]),
        t.len() > 1 ==> p_s()(t.subrange(1, t.len() as int)),
{
    lemma_plus_class(space(), t);
    let r = t.subrange(1, t.len() as int);
    lemma_plus_class(space(), r);
    assert forall|q: int| 0 <= q < r.len() implies space()(#[trigger] r[q]) by {
        assert(r[q] == t[q + 1]);
    }
}

proof fn lemma_dsw_at(m: Lang, a: Lang, h: Lang, s: Seq<u32>, i: int, j: int, k: int)
    requires
        star_ws_ok(m, a, h),
        0 <= i <= j <= s.len(),
        i <= k <= s.len(),
        in_star(m, s.subrange(i, j)),
        in_star(m, s.subrange(i, k)),
        starts(h, s, j),
        starts(h, s, k),
    ensures
        j == k,
    decreases s.len() - i,
{
    if j == i && k == i {
        return;
    }
    if j == i || k == i {
        // `h` starts at `i`, and so does an item.
        let (e, o) = if j == i { (j, k) } else { (k, j) };
        let t = s.subrange(i, o);
        let p = choose|p: int| 1 <= p <= t.len() && #[trigger] m(t.subrange(0, p)) && in_star(m, t.subrange(p, t.len() as int));
        assert(t.subrange(0, p) =~= s.subrange(i, i + p));
        let w = choose|w: int| i <= w <= s.len() && #[trigger] h(s.subrange(i, w));
        assert(s.subrange(i, w)[0] == s[i]);
        if a(s.subrange(i, i + p)) {
            lemma_excl_use(a, h, s, i, i + p, w);
        } else {
            lemma_s_tail(s.subrange(i, i + p));
            assert(s.subrange(i, i + p)[0] == s[i]);
        }
        return;
    }
    let t1 = s.subrange(i, j);
    let t2 = s.subrange(i, k);
    let p1 = choose|p: int| 1 <= p <= t1.len() && #[trigger] m(t1.subrange(0, p)) && in_star(m, t1.subrange(p, t1.len() as int));
    let p2 = choose|p: int| 1 <= p <= t2.len() && #[trigger] m(t2.subrange(0, p)) && in_star(m, t2.subrange(p, t2.len() as int));
    assert(t1.subrange(0, p1) =~= s.subrange(i, i + p1));
    assert(t2.subrange(0, p2) =~= s.subrange(i, i + p2));
    assert(t1.subrange(p1, t1.len() as int) =~= s.subrange(i + p1, j));
    assert(t2.subrange(p2, t2.len() as int) =~= s.subrange(i + p2, k));
    assert(s.subrange(i, i + p1)[0] == s[i]);
    assert(s.subrange(i, i + p2)[0] == s[i]);
    if space()(s[i]) {
        // Both first items are white space: drop its first character.
        assert(!a(s.subrange(i, i + p1)));
        assert(!a(s.subrange(i, i + p2)));
        lemma_peel(m, s, i, i + p1, j);
        lemma_peel(m, s, i, i + p2, k);
        lemma_dsw_at(m, a, h, s, i + 1, j, k);
    } else {
        // Both first items are strings of `a`, which end at one place.
        lemma_s_not(s.subrange(i, i + p1));
        lemma_s_not(s.subrange(i, i + p2));
        lemma_starts(anything(), s, i + p1, i + p1);
        lemma_starts(anything(), s, i + p2, i + p2);
        lemma_det2(a, a, anything(), s, i, i + p1, i + p2);
        lemma_dsw_at(m, a, h, s, i + p1, j, k);
    }
}

/// White space starts with white space.
proof fn lemma_s_not(t: Seq<u32>)
    ensures
        p_s()(t) ==> t.len() > 0 && space()(t[0]),
{
    if p_s()(t) {
        lemma_s_tail(t);
    }
}

/// A run that starts with white space `s[i..p]` is still a run without its first character.
proof fn lemma_peel(m: Lang, s: Seq<u32>, i: int, p: int, j: int)
    requires
        forall|t: Seq<u32>| #[trigger] p_s()(t) ==> m(t),
        0 <= i < p <= j <= s.len(),
        p_s()(s.subrange(i, p)),
        in_star(m, s.subrange(p, j)),
    ensures
        in_star(m, s.subrange(i + 1, j)),
{
    if p > i + 1 {
        lemma_s_tail(s.subrange(i, p));
        let u = s.subrange(i + 1, j);
        assert(s.subrange(i, p).subrange(1, p - i) =~= u.subrange(0, p - i - 1));
        assert(u.subrange(p - i - 1, u.len() as int) =~= s.subrange(p, j));
        assert(m(u.subrange(0, p - i - 1)));
    } else {
        assert(s.subrange(p, j) =~= s.subrange(i + 1, j));
    }
}

/// A run of items and white space ends at one place, before a string of `h`
/// (`star_ws_ok`).
pub proof fn lemma_det_star_ws(m: Lang, a: Lang, h: Lang)
    requires
        star_ws_ok(m, a, h),
    ensures
        det(star(m), h),
{
    reveal(det2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && star(m)(s.subrange(i, j)) && star(m)(s.subrange(i, k)) && starts(h, s, j)
            && starts(h, s, k) implies j == k by {
        lemma_dsw_at(m, a, h, s, i, j, k);
    }
}

// --- The XML declaration ------------------------------------------------------------------------

/// No `>` in these literals.
proof fn lemma_nochar_gt_lits()
    ensures
        nochar(lit(str("<?xml")), 0x3E),
        nochar(lit(str("version")), 0x3E),
        nochar(lit(str("encoding")), 0x3E),
        nochar(lit(str("standalone")), 0x3E),
        nochar(lit(str("=")), 0x3E),
        nochar(lit(str("'")), 0x3E),
        nochar(lit(str("\"")), 0x3E),
        nochar(lit(str("1.")), 0x3E),
        nochar(lit(str("yes")), 0x3E),
        nochar(lit(str("no")), 0x3E),
        only_last(lit(str("?>")), 0x3E),
{
    reveal_strlit("<?xml");
    reveal_strlit("version");
    reveal_strlit("encoding");
    reveal_strlit("standalone");
    reveal_strlit("=");
    reveal_strlit("'");
    reveal_strlit("\"");
    reveal_strlit("1.");
    reveal_strlit("yes");
    reveal_strlit("no");
    reveal_strlit("?>");
    lemma_nochar_lit(str("<?xml"), 0x3E);
    lemma_nochar_lit(str("version"), 0x3E);
    lemma_nochar_lit(str("encoding"), 0x3E);
    lemma_nochar_lit(str("standalone"), 0x3E);
    lemma_nochar_lit(str("="), 0x3E);
    lemma_nochar_lit(str("'"), 0x3E);
    lemma_nochar_lit(str("\""), 0x3E);
    lemma_nochar_lit(str("1."), 0x3E);
    lemma_nochar_lit(str("yes"), 0x3E);
    lemma_nochar_lit(str("no"), 0x3E);
}

/// `S? 'kw' Eq` and white space have no `>`.
proof fn lemma_nochar_gt_ws()
    ensures
        nochar(p_s(), 0x3E),
        nochar(opt(p_s()), 0x3E),
        nochar(p_eq(), 0x3E),
{
    lemma_nochar_gt_lits();
    lemma_nochar_class(space(), 0x3E);
    lemma_nochar_star(class(space()), 0x3E);
    lemma_nochar_opt(p_s(), 0x3E);
    lemma_nochar_cat(lit(str("=")), opt(p_s()), 0x3E);
    lemma_nochar_cat(opt(p_s()), cat(lit(str("=")), opt(p_s())), 0x3E);
}

/// `S 'kw' Eq ("'" v "'" | '"' v '"')` has no `>` when `v` has none.
proof fn lemma_nochar_gt_kv(kw: Seq<u32>, v: Lang)
    requires
        nochar(lit(kw), 0x3E),
        nochar(v, 0x3E),
    ensures
        nochar(cat(p_s(), cat(lit(kw), cat(p_eq(), alt(cat(lit(str("'")), cat(v, lit(str("'")))), cat(lit(str("\"")), cat(v, lit(str("\"")))))))), 0x3E),
        nochar(cat(p_s(), cat(lit(kw), cat(p_eq(), alt(cat(lit(str("\"")), cat(v, lit(str("\"")))), cat(lit(str("'")), cat(v, lit(str("'")))))))), 0x3E),
{
    lemma_nochar_gt_lits();
    lemma_nochar_gt_ws();
    let q1 = lit(str("'"));
    let q2 = lit(str("\""));
    lemma_nochar_cat(v, q1, 0x3E);
    lemma_nochar_cat(q1, cat(v, q1), 0x3E);
    lemma_nochar_cat(v, q2, 0x3E);
    lemma_nochar_cat(q2, cat(v, q2), 0x3E);
    lemma_nochar_alt(cat(q1, cat(v, q1)), cat(q2, cat(v, q2)), 0x3E);
    lemma_nochar_alt(cat(q2, cat(v, q2)), cat(q1, cat(v, q1)), 0x3E);
    let a1 = alt(cat(q1, cat(v, q1)), cat(q2, cat(v, q2)));
    let a2 = alt(cat(q2, cat(v, q2)), cat(q1, cat(v, q1)));
    lemma_nochar_cat(p_eq(), a1, 0x3E);
    lemma_nochar_cat(lit(kw), cat(p_eq(), a1), 0x3E);
    lemma_nochar_cat(p_s(), cat(lit(kw), cat(p_eq(), a1)), 0x3E);
    lemma_nochar_cat(p_eq(), a2, 0x3E);
    lemma_nochar_cat(lit(kw), cat(p_eq(), a2), 0x3E);
    lemma_nochar_cat(p_s(), cat(lit(kw), cat(p_eq(), a2)), 0x3E);
}

/// The only `>` of an [23] `XMLDecl` is its last character.
proof fn lemma_xml_decl_only_last()
    ensures
        only_last(p_xml_decl(), 0x3E),
{
    lemma_nochar_gt_lits();
    lemma_nochar_gt_ws();
    // VersionNum, EncName, yes or no.
    lemma_nochar_class(digit(), 0x3E);
    lemma_nochar_star(class(digit()), 0x3E);
    lemma_nochar_cat(lit(str("1.")), plus(class(digit())), 0x3E);
    lemma_nochar_class(ascii_letter(), 0x3E);
    lemma_nochar_class(enc_name_rest(), 0x3E);
    lemma_nochar_star(class(enc_name_rest()), 0x3E);
    lemma_nochar_cat(class(ascii_letter()), star(class(enc_name_rest())), 0x3E);
    lemma_nochar_alt(lit(str("yes")), lit(str("no")), 0x3E);
    lemma_nochar_gt_kv(str("version"), p_version_num_grammar());
    lemma_nochar_gt_kv(str("encoding"), p_enc_name_grammar());
    lemma_nochar_gt_kv(str("standalone"), yes_no());
    lemma_nochar_opt(p_encoding_decl(), 0x3E);
    lemma_nochar_opt(p_sd_decl(), 0x3E);
    let close = lit(str("?>"));
    lemma_only_last_cat(opt(p_s()), close, 0x3E);
    lemma_only_last_cat(opt(p_sd_decl()), cat(opt(p_s()), close), 0x3E);
    lemma_only_last_cat(opt(p_encoding_decl()), cat(opt(p_sd_decl()), cat(opt(p_s()), close)), 0x3E);
    lemma_only_last_cat(p_version_info(), cat(opt(p_encoding_decl()), cat(opt(p_sd_decl()), cat(opt(p_s()), close))), 0x3E);
    lemma_only_last_cat(
        lit(str("<?xml")),
        cat(p_version_info(), cat(opt(p_encoding_decl()), cat(opt(p_sd_decl()), cat(opt(p_s()), close)))),
        0x3E,
    );
}

/// An [23] `XMLDecl` ends at one place, whatever follows it.
pub proof fn lemma_xml_decl_det(f: Lang)
    ensures
        det(p_xml_decl(), f),
{
    lemma_xml_decl_only_last();
    lemma_det_only_last(p_xml_decl(), 0x3E, f);
}

// --- The internal subset ------------------------------------------------------------------------

/// A string whose first character is in `p`.
pub open spec fn first_is(p: spec_fn(u32) -> bool) -> Lang {
    |t: Seq<u32>| t.len() > 0 && p(t[0])
}

/// `first_is(p)` starts where `s` has a character in `p`.
pub proof fn lemma_starts_first(p: spec_fn(u32) -> bool, s: Seq<u32>, j: int)
    requires
        0 <= j < s.len(),
        p(s[j]),
    ensures
        starts(first_is(p), s, j),
{
    assert(s.subrange(j, j + 1)[0] == s[j]);
    lemma_starts(first_is(p), s, j, j + 1);
}

/// `]`.
pub open spec fn rsq_c() -> spec_fn(u32) -> bool {
    |c: u32| c == 0x5D
}

/// `>`.
pub open spec fn gt1_c() -> spec_fn(u32) -> bool {
    |c: u32| c == 0x3E
}

/// `[` or `>`.
pub open spec fn bg_c() -> spec_fn(u32) -> bool {
    |c: u32| c == 0x5B || c == 0x3E
}

/// White space, `[` or `>`.
pub open spec fn after_name_c() -> spec_fn(u32) -> bool {
    |c: u32| space()(c) || c == 0x5B || c == 0x3E
}

/// `S` or `P`.
pub open spec fn sp_c() -> spec_fn(u32) -> bool {
    |c: u32| c == 0x53 || c == 0x50
}

/// The items of [28b] `intSubset` other than white space: [29] `markupdecl` and [69]
/// `PEReference`.
pub open spec fn subset_item() -> Lang {
    alt(p_markupdecl(), p_pe_reference())
}

/// A [69] `PEReference` ends at its only `;`.
proof fn lemma_pe_reference_det()
    ensures
        det(p_pe_reference(), anything()),
        firsts(p_pe_reference(), |c: u32| c == 0x25),
{
    reveal_strlit("%");
    reveal_strlit(";");
    lemma_nochar_lit(str("%"), 0x3B);
    lemma_nochar_class(name_start_char(), 0x3B);
    lemma_nochar_class(name_char(), 0x3B);
    lemma_nochar_star(class(name_char()), 0x3B);
    lemma_nochar_cat(class(name_start_char()), star(class(name_char())), 0x3B);
    assert(only_last(lit(str(";")), 0x3B));
    lemma_only_last_cat(p_name_grammar(), lit(str(";")), 0x3B);
    lemma_only_last_cat(lit(str("%")), cat(p_name_grammar(), lit(str(";"))), 0x3B);
    lemma_det_only_last(p_pe_reference(), 0x3B, anything());
    assert forall|t: Seq<u32>| #[trigger] p_pe_reference()(t) implies t.len() > 0 && t[0] == 0x25 by {
        let m = choose|m: int| 0 <= m <= t.len() && lit(str("%"))(t.subrange(0, m)) && cat(p_name_grammar(), lit(str(";")))(
            t.subrange(m, t.len() as int),
        );
        assert(t.subrange(0, m)[0] == t[0]);
    }
}

/// The non-space items of the internal subset end at one place and start with `<` or `%`.
proof fn lemma_subset_item()
    ensures
        det(subset_item(), anything()),
        firsts(subset_item(), |c: u32| c == 0x3C || c == 0x25),
{
    lemma_pe_reference_det();
    lemma_markupdecl_det(anything());
    assert forall|t: Seq<u32>| #[trigger] p_markupdecl()(t) implies t.len() > 0 && t[0] == 0x3C by {
        lemma_markupdecl_lt(t);
    }
    lemma_excl_at(p_markupdecl(), p_pe_reference(), 0, |c: u32| c == 0x3C, |c: u32| c == 0x25);
    lemma_det2_of_excl(p_markupdecl(), p_pe_reference(), anything());
    lemma_det_alt(p_markupdecl(), p_pe_reference(), anything());
}

/// [28b] `intSubset` ends at one place before a `]`.
pub proof fn lemma_int_subset_det()
    ensures
        det(p_int_subset(), first_is(rsq_c())),
{
    let m = alt(p_markupdecl(), p_decl_sep());
    let a = subset_item();
    let h = first_is(rsq_c());
    lemma_subset_item();
    lemma_excl_at(a, h, 0, |c: u32| c == 0x3C || c == 0x25, rsq_c());
    assert(star_ws_ok(m, a, h));
    lemma_det_star_ws(m, a, h);
}

// --- The document type declaration --------------------------------------------------------------

/// `(S ExternalID)?` in [28].
pub open spec fn dt_oe() -> Lang {
    opt(cat(p_s(), p_external_id()))
}

/// Where the parts of a [28] `doctypedecl` with internal subset `x` at `s[b..c]` end: the white
/// space after `<!DOCTYPE` at `p.0`, the name at `p.1`, `(S ExternalID)?` at `p.2`, `S?` at `p.3`,
/// the subset part at `p.4`, then `>`.
pub open spec fn dt_parts(x: Seq<u32>, s: Seq<u32>, b: int, c: int, p: (int, int, int, int, int)) -> bool {
    &&& 0 <= b && b + 9 < p.0 <= p.1 <= p.2 <= p.3 <= p.4 && p.4 + 1 == c && c <= s.len()
    &&& s[b] == 0x3C && s[b + 1] == 0x21 && s[b + 2] == 0x44
    &&& p_s()(s.subrange(b + 9, p.0))
    &&& p_name_grammar()(s.subrange(p.0, p.1))
    &&& dt_oe()(s.subrange(p.1, p.2))
    &&& opt(p_s())(s.subrange(p.2, p.3))
    &&& subset_part(x, p_int_subset())(s.subrange(p.3, p.4))
    &&& s[p.4] == 0x3E
}

/// `<!DOCTYPE` at `s[b..a0]`.
proof fn lemma_doctype_kw(s: Seq<u32>, b: int, a0: int)
    requires
        0 <= b <= a0 <= s.len(),
        lit(str("<!DOCTYPE"))(s.subrange(b, a0)),
    ensures
        a0 == b + 9,
        s[b] == 0x3C && s[b + 1] == 0x21 && s[b + 2] == 0x44,
{
    reveal_strlit("<!DOCTYPE");
    assert(s.subrange(b, a0).len() == 9);
    assert(s.subrange(b, a0)[0] == s[b] && s.subrange(b, a0)[1] == s[b + 1] && s.subrange(b, a0)[2] == s[b + 2]);
}

/// A one-character literal `[t0]` at `s[v..m]`.
proof fn lemma_lit1(t: Seq<u32>, s: Seq<u32>, v: int, m: int)
    requires
        t.len() == 1,
        0 <= v <= m <= s.len(),
        lit(t)(s.subrange(v, m)),
    ensures
        m == v + 1,
        s[v] == t[0],
{
    assert(s.subrange(v, m).len() == 1);
    assert(s.subrange(v, m)[0] == s[v]);
}

/// The parts of a [28] `doctypedecl`.
#[verifier::spinoff_prover]
proof fn lemma_dt_parts(x: Seq<u32>, s: Seq<u32>, b: int, c: int) -> (p: (int, int, int, int, int))
    requires
        0 <= b <= c <= s.len(),
        doctypedecl_with(x)(s.subrange(b, c)),
    ensures
        dt_parts(x, s, b, c, p),
{
    reveal_strlit(">");
    let l = lit(str("<!DOCTYPE"));
    let r5 = cat(subset_part(x, p_int_subset()), lit(str(">")));
    let r4 = cat(opt(p_s()), r5);
    let r3 = cat(dt_oe(), r4);
    let r2 = cat(p_name_grammar(), r3);
    let r1 = cat(p_s(), r2);
    let a0 = lemma_mid(l, r1, s, b, c);
    lemma_doctype_kw(s, b, a0);
    let q = lemma_mid(p_s(), r2, s, a0, c);
    let r = lemma_mid(p_name_grammar(), r3, s, q, c);
    let u = lemma_mid(dt_oe(), r4, s, r, c);
    let v = lemma_mid(opt(p_s()), r5, s, u, c);
    let w = lemma_mid(subset_part(x, p_int_subset()), lit(str(">")), s, v, c);
    lemma_lit1(str(">"), s, w, c);
    lemma_s_not(s.subrange(a0, q));
    (q, r, u, v, w)
}

/// What the subset part of [28] starts with, and its parts when it has brackets.
#[verifier::spinoff_prover]
proof fn lemma_sp_parts(x: Seq<u32>, s: Seq<u32>, v: int, w: int) -> (y: int)
    requires
        0 <= v <= w <= s.len(),
        subset_part(x, p_int_subset())(s.subrange(v, w)),
    ensures
        v == w ==> x.len() == 0,
        v < w ==> s[v] == 0x5B && v + 1 <= y < w && s.subrange(v + 1, y) == x && p_int_subset()(x) && s[y] == 0x5D && opt(p_s())(
            s.subrange(y + 1, w),
        ),
{
    reveal_strlit("[");
    reveal_strlit("]");
    let br = cat(lit(str("[")), cat(exactly(x, p_int_subset()), cat(lit(str("]")), opt(p_s()))));
    if br(s.subrange(v, w)) {
        let m = lemma_mid(lit(str("[")), cat(exactly(x, p_int_subset()), cat(lit(str("]")), opt(p_s()))), s, v, w);
        lemma_lit1(str("["), s, v, m);
        let y = lemma_mid(exactly(x, p_int_subset()), cat(lit(str("]")), opt(p_s())), s, m, w);
        let z = lemma_mid(lit(str("]")), opt(p_s()), s, y, w);
        lemma_lit1(str("]"), s, y, z);
        y
    } else {
        0
    }
}

/// A subset part before `>` holds one internal subset and ends at one place.
proof fn lemma_sp_unique(s: Seq<u32>, v: int, w1: int, w2: int, x1: Seq<u32>, x2: Seq<u32>)
    requires
        0 <= v <= w1 < s.len(),
        v <= w2 < s.len(),
        subset_part(x1, p_int_subset())(s.subrange(v, w1)),
        subset_part(x2, p_int_subset())(s.subrange(v, w2)),
        s[w1] == 0x3E,
        s[w2] == 0x3E,
    ensures
        w1 == w2,
        x1 == x2,
{
    let y1 = lemma_sp_parts(x1, s, v, w1);
    let y2 = lemma_sp_parts(x2, s, v, w2);
    if v < w1 && v < w2 {
        lemma_int_subset_det();
        lemma_starts_first(rsq_c(), s, y1);
        lemma_starts_first(rsq_c(), s, y2);
        lemma_det2(p_int_subset(), p_int_subset(), first_is(rsq_c()), s, v + 1, y1, y2);
        lemma_runs();
        lemma_starts_first(gt1_c(), s, w1);
        lemma_starts_first(gt1_c(), s, w2);
        lemma_det_run(opt(p_s()), opt(p_s()), space(), first_is(gt1_c()));
        lemma_det2(opt(p_s()), opt(p_s()), first_is(gt1_c()), s, y1 + 1, w1, w2);
    }
}

/// The characters after the name, after `(S ExternalID)?` and after `S?` of a [28]
/// `doctypedecl`.
proof fn lemma_after_name(x: Seq<u32>, s: Seq<u32>, b: int, c: int, p: (int, int, int, int, int))
    requires
        dt_parts(x, s, b, c, p),
    ensures
        after_name_c()(s[p.1]),
        after_name_c()(s[p.2]),
        bg_c()(s[p.3]),
{
    let y = lemma_sp_parts(x, s, p.3, p.4);
    if p.2 > p.1 {
        let k = lemma_mid(p_s(), p_external_id(), s, p.1, p.2);
        lemma_s_not(s.subrange(p.1, k));
        assert(s.subrange(p.1, k)[0] == s[p.1]);
    }
    if p.3 > p.2 {
        lemma_s_not(s.subrange(p.2, p.3));
        assert(s.subrange(p.2, p.3)[0] == s[p.2]);
    }
}

/// The name of a [28] `doctypedecl` ends at one place.
proof fn lemma_dt_name(s: Seq<u32>, b: int, x1: Seq<u32>, x2: Seq<u32>, p1: (int, int, int, int, int), p2: (int, int, int, int, int), c1: int, c2: int)
    requires
        dt_parts(x1, s, b, c1, p1),
        dt_parts(x2, s, b, c2, p2),
    ensures
        p1.1 == p2.1,
{
    lemma_runs();
    lemma_after_name(x1, s, b, c1, p1);
    lemma_after_name(x2, s, b, c2, p2);
    assert(s.subrange(p1.0, p1.1)[0] == s[p1.0]);
    assert(s.subrange(p2.0, p2.1)[0] == s[p2.0]);
    lemma_firsts_basic();
    lemma_starts_first(name_start_char(), s, p1.0);
    lemma_starts_first(name_start_char(), s, p2.0);
    lemma_det_run(p_s(), p_s(), space(), first_is(name_start_char()));
    lemma_det2(p_s(), p_s(), first_is(name_start_char()), s, b + 9, p1.0, p2.0);
    lemma_starts_first(after_name_c(), s, p1.1);
    lemma_starts_first(after_name_c(), s, p2.1);
    lemma_det_run(p_name_grammar(), p_name_grammar(), name_char(), first_is(after_name_c()));
    lemma_det2(p_name_grammar(), p_name_grammar(), first_is(after_name_c()), s, p1.0, p1.1, p2.1);
}

/// `(S ExternalID)?` of a [28] `doctypedecl` ends at one place.
#[verifier::spinoff_prover]
proof fn lemma_dt_oe(s: Seq<u32>, b: int, x1: Seq<u32>, x2: Seq<u32>, p1: (int, int, int, int, int), p2: (int, int, int, int, int), c1: int, c2: int)
    requires
        dt_parts(x1, s, b, c1, p1),
        dt_parts(x2, s, b, c2, p2),
        p1.1 == p2.1,
    ensures
        p1.2 == p2.2,
{
    let r = p1.1;
    let se = cat(p_s(), p_external_id());
    lemma_runs();
    lemma_firsts_basic();
    lemma_external_id_det(anything());
    assert(firsts(p_external_id(), sp_c()));
    if p1.2 > r && p2.2 > r {
        lemma_det_cat_run(p_s(), p_external_id(), anything(), space(), sp_c());
        lemma_starts(anything(), s, p1.2, p1.2);
        lemma_starts(anything(), s, p2.2, p2.2);
        lemma_det2(se, se, anything(), s, r, p1.2, p2.2);
    } else if p1.2 > r {
        lemma_dt_oe_mixed(s, b, x2, p2, c2, r, p1.2);
    } else if p2.2 > r {
        lemma_dt_oe_mixed(s, b, x1, p1, c1, r, p2.2);
    }
}

/// `S ExternalID` at `s[r..uo]` cannot start where a doctype's `S?`, subset part and `>` do.
#[verifier::spinoff_prover]
proof fn lemma_dt_oe_mixed(s: Seq<u32>, b: int, x: Seq<u32>, pe: (int, int, int, int, int), ce: int, r: int, uo: int)
    requires
        dt_parts(x, s, b, ce, pe),
        pe.1 == r,
        pe.2 == r,
        r <= uo <= s.len(),
        cat(p_s(), p_external_id())(s.subrange(r, uo)),
    ensures
        false,
{
    let se = cat(p_s(), p_external_id());
    lemma_runs();
    lemma_firsts_basic();
    lemma_external_id_det(anything());
    assert(firsts(p_external_id(), sp_c()));
    lemma_after_name(x, s, b, ce, pe);
    lemma_ws_of_firsts(p_external_id(), sp_c());
    lemma_ws_cat_run(p_s(), p_external_id(), sp_c());
    let tl = cat(opt(p_s()), first_is(bg_c()));
    assert(s.subrange(pe.3, ce)[0] == s[pe.3]);
    lemma_cat_in(opt(p_s()), first_is(bg_c()), s, r, pe.3, ce);
    assert(firsts(first_is(bg_c()), bg_c()));
    lemma_ws_of_firsts(first_is(bg_c()), bg_c());
    lemma_ws_cat_run(opt(p_s()), first_is(bg_c()), bg_c());
    lemma_excl(se, tl, sp_c(), bg_c(), s, r, uo, ce);
}

/// A [28] `doctypedecl` ends at one place and holds one internal subset.
pub proof fn lemma_doctype_unique(s: Seq<u32>, b: int, c1: int, c2: int, x1: Seq<u32>, x2: Seq<u32>)
    requires
        0 <= b <= c1 <= s.len(),
        b <= c2 <= s.len(),
        doctypedecl_with(x1)(s.subrange(b, c1)),
        doctypedecl_with(x2)(s.subrange(b, c2)),
    ensures
        c1 == c2,
        x1 == x2,
{
    let p1 = lemma_dt_parts(x1, s, b, c1);
    let p2 = lemma_dt_parts(x2, s, b, c2);
    lemma_dt_name(s, b, x1, x2, p1, p2, c1, c2);
    lemma_dt_oe(s, b, x1, x2, p1, p2, c1, c2);
    lemma_after_name(x1, s, b, c1, p1);
    lemma_after_name(x2, s, b, c2, p2);
    lemma_runs();
    lemma_starts_first(bg_c(), s, p1.3);
    lemma_starts_first(bg_c(), s, p2.3);
    lemma_det_run(opt(p_s()), opt(p_s()), space(), first_is(bg_c()));
    lemma_det2(opt(p_s()), opt(p_s()), first_is(bg_c()), s, p1.2, p1.3, p2.3);
    lemma_sp_unique(s, p1.3, p1.4, p2.4, x1, x2);
}

// --- The prolog ---------------------------------------------------------------------------------

/// What can follow `Misc*` in a prolog before the document element: a [28] `doctypedecl` or the
/// element.
pub open spec fn tail_start() -> Lang {
    |t: Seq<u32>| t.len() >= 2 && t[0] == 0x3C && ((t.len() >= 3 && t[1] == 0x21 && t[2] == 0x44) || name_start_char()(t[1]))
}

/// A comment starts with `<!-`.
pub(crate) proof fn lemma_comment_lt(t: Seq<u32>)
    requires
        p_comment()(t),
    ensures
        t.len() >= 3 && t[0] == 0x3C && t[1] == 0x21 && t[2] == 0x2D,
{
    reveal_strlit("<!--");
    assert(t.subrange(0, t.len() as int) =~= t);
    let m = lemma_mid(lit(str("<!--")), cat(star(crate::comment::comment_piece()), lit(str("-->"))), t, 0, t.len() as int);
    assert(t.subrange(0, m).len() == 4);
    assert(t.subrange(0, m)[0] == t[0] && t.subrange(0, m)[1] == t[1] && t.subrange(0, m)[2] == t[2]);
}

/// A PI starts with `<?`.
pub(crate) proof fn lemma_pi_lt(t: Seq<u32>) -> (m1: int)
    requires
        p_pi()(t),
    ensures
        t.len() >= 2 && t[0] == 0x3C && t[1] == 0x3F,
        2 <= m1 <= t.len() - 2,
        cat(p_pi_target(), opt(cat(p_s(), pi_content())))(t.subrange(2, m1)),
        t[m1] == 0x3F,
{
    reveal_strlit("<?");
    reveal_strlit("?>");
    assert(t.subrange(0, t.len() as int) =~= t);
    let tc = cat(p_pi_target(), opt(cat(p_s(), pi_content())));
    let m = lemma_mid(lit(str("<?")), cat(tc, lit(str("?>"))), t, 0, t.len() as int);
    assert(t.subrange(0, m).len() == 2);
    assert(t.subrange(0, m)[0] == t[0] && t.subrange(0, m)[1] == t[1]);
    let m1 = lemma_mid(tc, lit(str("?>")), t, 2, t.len() as int);
    assert(t.subrange(m1, t.len() as int).len() == 2);
    assert(t.subrange(m1, t.len() as int)[0] == t[m1]);
    m1
}

/// A PI's target is not `xml`: a PI does not start with `<?xml` and white space.
proof fn lemma_pi_not_xml(t: Seq<u32>)
    requires
        p_pi()(t),
        t.len() > 5,
        t[2] == 0x78 && t[3] == 0x6D && t[4] == 0x6C,
        space()(t[5]),
    ensures
        false,
{
    reveal_strlit("X");
    reveal_strlit("x");
    reveal_strlit("M");
    reveal_strlit("m");
    reveal_strlit("L");
    reveal_strlit("l");
    let m1 = lemma_pi_lt(t);
    let o = opt(cat(p_s(), pi_content()));
    let m2 = lemma_mid(p_pi_target(), o, t, 2, m1);
    // The target is a name, followed by white space or `?`.
    lemma_runs();
    let nm = t.subrange(2, m2);
    assert(p_name_grammar()(nm));
    if m2 < m1 {
        let k = lemma_mid(p_s(), pi_content(), t, m2, m1);
        lemma_s_not(t.subrange(m2, k));
        assert(t.subrange(m2, k)[0] == t[m2]);
    }
    assert(space()(t[m2]) || t[m2] == 0x3F);
    crate::interp::names::lemma_name_grammar(nm);
    if m2 > 5 {
        assert(nm[3] == t[5]);
    }
    assert(nm.len() > 0);
    assert(m2 == 5);
    assert(t.subrange(2, 3) =~= str("x"));
    assert(t.subrange(3, 4) =~= str("m"));
    assert(t.subrange(4, 5) =~= str("l"));
    lemma_cat_in(alt(lit(str("M")), lit(str("m"))), alt(lit(str("L")), lit(str("l"))), t, 3, 4, 5);
    lemma_cat_in(alt(lit(str("X")), lit(str("x"))), cat(alt(lit(str("M")), lit(str("m"))), alt(lit(str("L")), lit(str("l")))), t, 2, 3, 5);
}

/// The [23] `XMLDecl` starts with `<?xml` and white space.
proof fn lemma_xml_decl_start(t: Seq<u32>)
    requires
        p_xml_decl()(t),
    ensures
        t.len() > 5,
        t[0] == 0x3C && t[1] == 0x3F && t[2] == 0x78 && t[3] == 0x6D && t[4] == 0x6C,
        space()(t[5]),
{
    reveal_strlit("<?xml");
    assert(t.subrange(0, t.len() as int) =~= t);
    let r = cat(p_version_info(), cat(opt(p_encoding_decl()), cat(opt(p_sd_decl()), cat(opt(p_s()), lit(str("?>"))))));
    let m = lemma_mid(lit(str("<?xml")), r, t, 0, t.len() as int);
    let u = t.subrange(0, m);
    assert(u.len() == 5);
    assert(u[0] == t[0] && u[1] == t[1] && u[2] == t[2] && u[3] == t[3] && u[4] == t[4]);
    let k = lemma_mid(p_version_info(), cat(opt(p_encoding_decl()), cat(opt(p_sd_decl()), cat(opt(p_s()), lit(str("?>"))))), t, 5, t.len() as int);
    let k2 = lemma_mid(p_s(), cat(lit(str("version")), cat(p_eq(), alt(cat(lit(str("'")), cat(p_version_num_grammar(), lit(str("'")))), cat(
        lit(str("\"")),
        cat(p_version_num_grammar(), lit(str("\""))),
    )))), t, 5, k);
    lemma_s_not(t.subrange(5, k2));
    assert(t.subrange(5, k2)[0] == t[5]);
}

/// [27] `Misc` items other than white space: comments and PIs.
pub open spec fn misc_item() -> Lang {
    alt(p_comment(), p_pi())
}

/// A comment or PI cannot start where a document type declaration or the element does.
proof fn lemma_misc_item_excl()
    ensures
        excl(misc_item(), tail_start()),
{
    reveal(excl);
    assert forall|s: Seq<u32>, i: int, j: int, e: int|
        #![trigger misc_item()(s.subrange(i, j)), tail_start()(s.subrange(i, e))]
        0 <= i <= j <= s.len() && i <= e <= s.len() && misc_item()(s.subrange(i, j)) && tail_start()(s.subrange(i, e)) implies false by {
        let u = s.subrange(i, j);
        let v = s.subrange(i, e);
        if p_comment()(u) {
            lemma_comment_lt(u);
        } else {
            let _ = lemma_pi_lt(u);
        }
        assert(u[1] == v[1]);
        if v.len() >= 3 {
            assert(u.len() >= 3 ==> u[2] == v[2]);
        }
    }
}

/// `Misc*` ends at one place before a [28] `doctypedecl` or the document element.
proof fn lemma_misc_star_det()
    ensures
        det(star(p_misc()), tail_start()),
{
    let a = misc_item();
    let h = tail_start();
    lemma_comment_det(anything());
    lemma_pi_det(anything());
    assert forall|t: Seq<u32>| #[trigger] p_comment()(t) implies t.len() > 1 && t[1] == 0x21 by {
        lemma_comment_lt(t);
    }
    assert forall|t: Seq<u32>| #[trigger] p_pi()(t) implies t.len() > 1 && t[1] == 0x3F by {
        let _ = lemma_pi_lt(t);
    }
    lemma_excl_at(p_comment(), p_pi(), 1, |c: u32| c == 0x21, |c: u32| c == 0x3F);
    lemma_det2_of_excl(p_comment(), p_pi(), anything());
    lemma_det_alt(p_comment(), p_pi(), anything());
    assert forall|t: Seq<u32>| #[trigger] a(t) implies t.len() > 0 && nonspace()(t[0]) by {
        if p_comment()(t) {
            lemma_comment_lt(t);
        } else {
            let _ = lemma_pi_lt(t);
        }
    }
    lemma_misc_item_excl();
    assert(star_ws_ok(p_misc(), a, h));
    lemma_det_star_ws(p_misc(), a, h);
}

/// The parts of a prolog `s[0..i]` with internal subset `x`: `XMLDecl?` to `p.0`, `Misc*` to `p.1`,
/// then either nothing (no internal subset; `p.2 == p.1 == i`) or a [28] `doctypedecl` to `p.2`
/// and `Misc*` to `i`.
pub open spec fn prolog_parts(x: Seq<u32>, s: Seq<u32>, i: int, p: (int, int, int)) -> bool {
    &&& 0 <= p.0 <= p.1 <= p.2 <= i <= s.len()
    &&& opt(p_xml_decl())(s.subrange(0, p.0))
    &&& star(p_misc())(s.subrange(p.0, p.1))
    &&& if p.2 == p.1 {
        x.len() == 0 && i == p.1
    } else {
        doctypedecl_with(x)(s.subrange(p.1, p.2)) && star(p_misc())(s.subrange(p.2, i))
    }
}

pub(crate) proof fn lemma_prolog_parts(x: Seq<u32>, s: Seq<u32>, i: int) -> (p: (int, int, int))
    requires
        0 <= i <= s.len(),
        prolog_with(x)(s.subrange(0, i)),
    ensures
        prolog_parts(x, s, i, p),
{
    let d = doctypedecl_with(x);
    let tl = alt(cat(d, star(p_misc())), empty_when_empty(x));
    let a = lemma_mid(opt(p_xml_decl()), cat(star(p_misc()), tl), s, 0, i);
    let b = lemma_mid(star(p_misc()), tl, s, a, i);
    if cat(d, star(p_misc()))(s.subrange(b, i)) {
        let c = lemma_mid(d, star(p_misc()), s, b, i);
        let pp = lemma_dt_parts(x, s, b, c);
        (a, b, c)
    } else {
        (a, b, b)
    }
}

/// What starts the prolog when it has no XML declaration.
proof fn lemma_no_xml_decl(x: Seq<u32>, s: Seq<u32>, i: int, p: (int, int, int))
    requires
        prolog_parts(x, s, i, p),
        p.0 == 0,
        i + 1 < s.len(),
        s[i] == 0x3C && name_start_char()(s[i + 1]),
        s.len() > 5,
        s[0] == 0x3C && s[1] == 0x3F && s[2] == 0x78 && s[3] == 0x6D && s[4] == 0x6C,
        space()(s[5]),
    ensures
        false,
{
    if p.1 > 0 {
        let t = s.subrange(0, p.1);
        let k = choose|k: int| 1 <= k <= t.len() && #[trigger] p_misc()(t.subrange(0, k)) && in_star(p_misc(), t.subrange(k, t.len() as int));
        let u = t.subrange(0, k);
        assert(u[0] == s[0]);
        if p_comment()(u) {
            lemma_comment_lt(u);
            assert(u[1] == s[1]);
        } else if p_pi()(u) {
            let _ = lemma_pi_lt(u);
            if u.len() > 5 {
                assert(u[2] == s[2] && u[3] == s[3] && u[4] == s[4] && u[5] == s[5]);
                lemma_pi_not_xml(u);
            } else {
                // A PI is longer than `<?xml`: its target is a name, then `?>`.
                let m1 = lemma_pi_lt(u);
                let m2 = lemma_mid(p_pi_target(), opt(cat(p_s(), pi_content())), u, 2, m1);
                lemma_runs();
                crate::interp::names::lemma_name_grammar(u.subrange(2, m2));
                assert(u.subrange(2, m2)[0] == u[2]);
                if m2 >= 3 {
                    assert(u.subrange(2, m2)[1] == u[3]);
                }
                if m2 >= 4 {
                    assert(u.subrange(2, m2)[2] == u[4]);
                }
            }
        } else {
            lemma_s_not(u);
        }
    } else if p.2 > p.1 {
        let pp = lemma_dt_parts(x, s, p.1, p.2);
    } else {
    }
}

/// The prolog before the document element at `i1` and at `i2` ends at one place and holds one
/// internal subset.
pub proof fn lemma_prolog_unique(s: Seq<u32>, x1: Seq<u32>, i1: int, x2: Seq<u32>, i2: int)
    requires
        0 <= i1,
        i1 + 1 < s.len(),
        0 <= i2,
        i2 + 1 < s.len(),
        prolog_with(x1)(s.subrange(0, i1)),
        prolog_with(x2)(s.subrange(0, i2)),
        s[i1] == 0x3C && name_start_char()(s[i1 + 1]),
        s[i2] == 0x3C && name_start_char()(s[i2 + 1]),
    ensures
        i1 == i2,
        x1 == x2,
{
    let p1 = lemma_prolog_parts(x1, s, i1);
    let p2 = lemma_prolog_parts(x2, s, i2);
    // The XML declaration.
    if p1.0 > 0 && p2.0 > 0 {
        lemma_xml_decl_det(anything());
        lemma_starts(anything(), s, p1.0, p1.0);
        lemma_starts(anything(), s, p2.0, p2.0);
        lemma_det2(p_xml_decl(), p_xml_decl(), anything(), s, 0, p1.0, p2.0);
    } else if p1.0 > 0 {
        lemma_xml_decl_start(s.subrange(0, p1.0));
        assert(s.subrange(0, p1.0)[5] == s[5]);
        assert(s.subrange(0, p1.0)[0] == s[0] && s.subrange(0, p1.0)[1] == s[1] && s.subrange(0, p1.0)[2] == s[2]);
        assert(s.subrange(0, p1.0)[3] == s[3] && s.subrange(0, p1.0)[4] == s[4]);
        lemma_no_xml_decl(x2, s, i2, p2);
    } else if p2.0 > 0 {
        lemma_xml_decl_start(s.subrange(0, p2.0));
        assert(s.subrange(0, p2.0)[5] == s[5]);
        assert(s.subrange(0, p2.0)[0] == s[0] && s.subrange(0, p2.0)[1] == s[1] && s.subrange(0, p2.0)[2] == s[2]);
        assert(s.subrange(0, p2.0)[3] == s[3] && s.subrange(0, p2.0)[4] == s[4]);
        lemma_no_xml_decl(x1, s, i1, p1);
    }
    // `Misc*`, before the document type declaration or the element.
    lemma_misc_star_det();
    lemma_tail_starts(x1, s, i1, p1);
    lemma_tail_starts(x2, s, i2, p2);
    lemma_det2(star(p_misc()), star(p_misc()), tail_start(), s, p1.0, p1.1, p2.1);
    let b = p1.1;
    if p1.2 > b && p2.2 > b {
        lemma_doctype_unique(s, b, p1.2, p2.2, x1, x2);
        lemma_elem_starts(s, i1);
        lemma_elem_starts(s, i2);
        lemma_det2(star(p_misc()), star(p_misc()), tail_start(), s, p1.2, i1, i2);
    } else if p1.2 > b || p2.2 > b {
        let (xd, pd) = if p1.2 > b { (x1, p1) } else { (x2, p2) };
        let pp = lemma_dt_parts(xd, s, b, pd.2);
    }
}

/// The prolog before the document element at `i`, with the internal subset `x`, has one set of
/// parts (`prolog_parts`): the end of the XML declaration, the start of the document type
/// declaration and its end.
pub(crate) proof fn lemma_prolog_parts_unique(x: Seq<u32>, s: Seq<u32>, i: int, p1: (int, int, int), p2: (int, int, int))
    requires
        0 <= i,
        i + 1 < s.len(),
        prolog_parts(x, s, i, p1),
        prolog_parts(x, s, i, p2),
        s[i] == 0x3C && name_start_char()(s[i + 1]),
    ensures
        p1 == p2,
{
    if p1.0 > 0 && p2.0 > 0 {
        lemma_xml_decl_det(anything());
        lemma_starts(anything(), s, p1.0, p1.0);
        lemma_starts(anything(), s, p2.0, p2.0);
        lemma_det2(p_xml_decl(), p_xml_decl(), anything(), s, 0, p1.0, p2.0);
    } else if p1.0 > 0 {
        lemma_xml_decl_start(s.subrange(0, p1.0));
        assert(s.subrange(0, p1.0)[5] == s[5]);
        assert(s.subrange(0, p1.0)[0] == s[0] && s.subrange(0, p1.0)[1] == s[1] && s.subrange(0, p1.0)[2] == s[2]);
        assert(s.subrange(0, p1.0)[3] == s[3] && s.subrange(0, p1.0)[4] == s[4]);
        lemma_no_xml_decl(x, s, i, p2);
    } else if p2.0 > 0 {
        lemma_xml_decl_start(s.subrange(0, p2.0));
        assert(s.subrange(0, p2.0)[5] == s[5]);
        assert(s.subrange(0, p2.0)[0] == s[0] && s.subrange(0, p2.0)[1] == s[1] && s.subrange(0, p2.0)[2] == s[2]);
        assert(s.subrange(0, p2.0)[3] == s[3] && s.subrange(0, p2.0)[4] == s[4]);
        lemma_no_xml_decl(x, s, i, p1);
    }
    lemma_misc_star_det();
    lemma_tail_starts(x, s, i, p1);
    lemma_tail_starts(x, s, i, p2);
    lemma_det2(star(p_misc()), star(p_misc()), tail_start(), s, p1.0, p1.1, p2.1);
    let b = p1.1;
    if p1.2 > b && p2.2 > b {
        lemma_doctype_unique(s, b, p1.2, p2.2, x, x);
    } else if p1.2 > b || p2.2 > b {
        let pd = if p1.2 > b { p1 } else { p2 };
        let pp = lemma_dt_parts(x, s, b, pd.2);
    }
}

/// The XML declaration of the prolog before the document element at `i` ends at `k`, if one ends
/// there.
pub(crate) proof fn lemma_prolog_decl_at(x: Seq<u32>, s: Seq<u32>, i: int, p: (int, int, int), k: int)
    requires
        0 <= i,
        i + 1 < s.len(),
        prolog_parts(x, s, i, p),
        s[i] == 0x3C && name_start_char()(s[i + 1]),
        0 < k <= s.len(),
        p_xml_decl()(s.subrange(0, k)),
    ensures
        p.0 == k,
{
    lemma_xml_decl_start(s.subrange(0, k));
    if p.0 > 0 {
        lemma_xml_decl_det(anything());
        lemma_starts(anything(), s, p.0, p.0);
        lemma_starts(anything(), s, k, k);
        lemma_det2(p_xml_decl(), p_xml_decl(), anything(), s, 0, p.0, k);
    } else {
        assert(s.subrange(0, k)[5] == s[5]);
        assert(s.subrange(0, k)[0] == s[0] && s.subrange(0, k)[1] == s[1] && s.subrange(0, k)[2] == s[2]);
        assert(s.subrange(0, k)[3] == s[3] && s.subrange(0, k)[4] == s[4]);
        lemma_no_xml_decl(x, s, i, p);
    }
}

/// The `Misc*` after the XML declaration of the prolog before the document element at `i` ends at
/// `b`, if it reaches `b` and `tail_start` follows.
pub(crate) proof fn lemma_prolog_misc_at(x: Seq<u32>, s: Seq<u32>, i: int, p: (int, int, int), b: int)
    requires
        0 <= i,
        i + 1 < s.len(),
        prolog_parts(x, s, i, p),
        s[i] == 0x3C && name_start_char()(s[i + 1]),
        p.0 <= b <= s.len(),
        star(p_misc())(s.subrange(p.0, b)),
        starts(tail_start(), s, b),
    ensures
        p.1 == b,
{
    lemma_misc_star_det();
    lemma_tail_starts(x, s, i, p);
    lemma_det2(star(p_misc()), star(p_misc()), tail_start(), s, p.0, p.1, b);
}

/// The document type declaration of the prolog before the document element at `i`, if any, starts
/// with `<!` and ends at `c`, if one ends there.
pub(crate) proof fn lemma_prolog_doctype_at(x: Seq<u32>, s: Seq<u32>, i: int, p: (int, int, int))
    requires
        0 <= i,
        i + 1 < s.len(),
        prolog_parts(x, s, i, p),
        s[i] == 0x3C && name_start_char()(s[i + 1]),
    ensures
        p.2 > p.1 ==> p.1 + 1 < s.len() && s[p.1 + 1] == 0x21,
        p.2 == p.1 ==> p.1 == i && x.len() == 0,
        p.1 + 1 < s.len() && s[p.1] == 0x3C && ((p.1 + 2 < s.len() && s[p.1 + 1] == 0x21 && s[p.1 + 2] == 0x44) || name_start_char()(
            s[p.1 + 1],
        )),
        forall|c: int| p.1 < c <= s.len() && #[trigger] doctypedecl_with(x)(s.subrange(p.1, c)) ==> p.2 == c,
{
    if p.2 > p.1 {
        let pp = lemma_dt_parts(x, s, p.1, p.2);
    }
    assert forall|c: int| p.1 < c <= s.len() && #[trigger] doctypedecl_with(x)(s.subrange(p.1, c)) implies p.2 == c by {
        if p.2 > p.1 {
            lemma_doctype_unique(s, p.1, p.2, c, x, x);
        } else {
            let pp = lemma_dt_parts(x, s, p.1, c);
        }
    }
}

/// A document type declaration is not empty.
pub(crate) proof fn lemma_doctype_nonempty(x: Seq<u32>, w: Seq<u32>)
    requires
        doctypedecl_with(x)(w),
    ensures
        w.len() > 9,
{
    assert(w.subrange(0, w.len() as int) =~= w);
    let pp = lemma_dt_parts(x, w, 0, w.len() as int);
}

/// The document element starts with `tail_start`.
proof fn lemma_elem_starts(s: Seq<u32>, i: int)
    requires
        0 <= i,
        i + 1 < s.len(),
        s[i] == 0x3C && name_start_char()(s[i + 1]),
    ensures
        starts(tail_start(), s, i),
{
    let t = s.subrange(i, i + 2);
    assert(t[0] == s[i] && t[1] == s[i + 1]);
    lemma_starts(tail_start(), s, i, i + 2);
}

/// After `Misc*` comes `tail_start`.
proof fn lemma_tail_starts(x: Seq<u32>, s: Seq<u32>, i: int, p: (int, int, int))
    requires
        prolog_parts(x, s, i, p),
        i + 1 < s.len(),
        s[i] == 0x3C && name_start_char()(s[i + 1]),
    ensures
        starts(tail_start(), s, p.1),
{
    if p.2 > p.1 {
        let pp = lemma_dt_parts(x, s, p.1, p.2);
        let t = s.subrange(p.1, p.1 + 3);
        assert(t[0] == s[p.1] && t[1] == s[p.1 + 1] && t[2] == s[p.1 + 2]);
        lemma_starts(tail_start(), s, p.1, p.1 + 3);
    } else {
        lemma_elem_starts(s, i);
    }
}

// --- The document -------------------------------------------------------------------------------

/// The internal subset `x` is at `s[a..a + x.len()]`, between `[` and `]`.
pub open spec fn x_at(s: Seq<u32>, x: Seq<u32>, a: int) -> bool {
    &&& 1 <= a
    &&& a + x.len() < s.len()
    &&& s[a - 1] == 0x5B
    &&& s.subrange(a, a + x.len()) == x
    &&& s[a + x.len()] == 0x5D
}

/// A non-empty internal subset of a prolog is between `[` and `]` in it, and is an [28b]
/// `intSubset`.
#[verifier::spinoff_prover]
proof fn lemma_split_subset(s: Seq<u32>, x: Seq<u32>, i: int) -> (a: int)
    requires
        0 <= i <= s.len(),
        prolog_with(x)(s.subrange(0, i)),
        x.len() > 0,
    ensures
        x_at(s, x, a),
        p_int_subset()(x),
{
    hide(prolog_with);
    hide(doctypedecl_with);
    let p = lemma_prolog_parts(x, s, i);
    let pp = lemma_dt_parts(x, s, p.1, p.2);
    let y = lemma_sp_parts(x, s, pp.3, pp.4);
    assert(y - (pp.3 + 1) == x.len());
    pp.3 + 1
}

/// Where the document element of a split starts.
pub(crate) proof fn lemma_elem_start(s: Seq<u32>, i: int, j: int) -> (d: nat)
    requires
        0 <= i <= j <= s.len(),
        p_element()(s.subrange(i, j)),
    ensures
        element_at(d)(s.subrange(i, j)),
        i + 1 < j,
        s[i] == 0x3C && name_start_char()(s[i + 1]),
{
    let d = choose|d: nat| #[trigger] element_at(d)(s.subrange(i, j));
    crate::interp::content::lemma_element_at_det(d);
    assert(s.subrange(i, j)[0] == s[i] && s.subrange(i, j)[1] == s[i + 1]);
    d
}

/// The document splits one way: the internal subset and the document element are the same in
/// any two splits of `s` whose middle is a [39] `element`.
#[verifier::spinoff_prover]
pub proof fn lemma_doc_split_unique(s: Seq<u32>, x1: Seq<u32>, i1: int, j1: int, x2: Seq<u32>, i2: int, j2: int)
    requires
        doc_split_raw(s, x1, i1, j1),
        p_element()(s.subrange(i1, j1)),
        doc_split_raw(s, x2, i2, j2),
        p_element()(s.subrange(i2, j2)),
    ensures
        x1 == x2,
        i1 == i2,
        j1 == j2,
{
    hide(p_document);
    hide(element_at);
    hide(prolog_with);
    hide(star);
    let d1 = lemma_elem_start(s, i1, j1);
    let d2 = lemma_elem_start(s, i2, j2);
    lemma_prolog_unique(s, x1, i1, x2, i2);
    let d = if d1 <= d2 { d2 } else { d1 };
    crate::interp::build::lemma_element_at_mono(d1, d);
    crate::interp::build::lemma_element_at_mono(d2, d);
    crate::interp::content::lemma_element_at_det(d);
    assert(det(element_at(d), anything()));
    lemma_starts(anything(), s, j1, j1);
    lemma_starts(anything(), s, j2, j2);
    lemma_det2(element_at(d), element_at(d), anything(), s, i1, j1, j2);
}

/// Executable: the split of the document `s` (`doc_split_raw`) whose middle is a [39] `element`,
/// as `(a, b, i, j)`, with an internal subset whose value is `s[a..b]`; there is at most one
/// (`lemma_doc_split_unique`). `tel` is `s`'s `element_table`. Only the value of `s[a..b]` is
/// promised: the range need not be that of the document type declaration's brackets (a comment
/// before it can hold the same text). Callers use `document_split`.
#[verifier::spinoff_prover]
pub(crate) fn doc_split_of(s: &[u32], tel: &[Ends]) -> (r: Option<(usize, usize, usize, usize)>)
    requires
        p_document()(s@),
        tel@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] tel@[k]).wf() && is_ends(s@, k, p_element(), tel@[k]@),
    ensures
        r.is_some() ==> r.unwrap().0 <= r.unwrap().1 <= s@.len() && doc_split_raw(
            s@,
            s@.subrange(r.unwrap().0 as int, r.unwrap().1 as int),
            r.unwrap().2 as int,
            r.unwrap().3 as int,
        ) && p_element()(s@.subrange(r.unwrap().2 as int, r.unwrap().3 as int)),
        r.is_none() ==> forall|x: Seq<u32>, i: int, j: int| #[trigger] doc_split_raw(s@, x, i, j) ==> !p_element()(s@.subrange(i, j)),
{
    hide(p_document);
    hide(prolog_with);
    hide(star);
    let empty: &[u32] = &[];
    let ps = splits_with(s, tel, empty);
    if !ps.is_empty() {
        let (i, j) = ps[0];
        proof {
            lemma_dsplit(s@, empty@, i as int, j as int);
            assert(s@.subrange(0, 0) =~= empty@);
        }
        return Some((0, 0, i, j));
    }
    let tcp = cp_wtable(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: crate::interp::wends::Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tcp@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] tcp@[k]).wf() && is_ends(s@, k, crate::element_decl::p_cp(), tcp@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, crate::element_decl::p_cp(), r@),
        { tcp[k2].copy() };
    // Every split has a non-empty internal subset, between `[` and `]`.
    proof {
        assert forall|x: Seq<u32>, i: int, j: int| #[trigger] doc_split_raw(s@, x, i, j) && p_element()(s@.subrange(i, j)) implies x.len() > 0 by {
            if x.len() == 0 {
                assert(x =~= empty@);
                lemma_dsplit(s@, x, i, j);
            }
        }
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            p_document()(s@),
            tel@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] tel@[k]).wf() && is_ends(s@, k, p_element(), tel@[k]@),
            s@.len() < usize::MAX,
            crate::interp::wends::wends_fn_at(&cp, s, crate::element_decl::p_cp()),
            i <= s@.len(),
            forall|x: Seq<u32>, i2: int, j: int| #[trigger] doc_split_raw(s@, x, i2, j) && p_element()(s@.subrange(i2, j)) ==> x.len() > 0,
            forall|x: Seq<u32>, i2: int, j: int, a: int|
                #![trigger doc_split_raw(s@, x, i2, j), x_at(s@, x, a)]
                doc_split_raw(s@, x, i2, j) && p_element()(s@.subrange(i2, j)) && x_at(s@, x, a) ==> a > i,
        decreases s@.len() - i,
    {
        if s[i] == 0x5B {
            let a = i + 1;
            let e1 = w_int_subset_c(s, a, &cp);
            let mut bb: usize = a;
            while bb < s.len()
                invariant
                    p_document()(s@),
                    tel@.len() == s@.len() + 1,
                    forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] tel@[k]).wf() && is_ends(s@, k, p_element(), tel@[k]@),
                    a == i + 1,
                    i < s@.len(),
                    a <= bb <= s@.len(),
                    is_ends(s@, a as int, p_int_subset(), e1@),
                    forall|x: Seq<u32>, i2: int, j: int| #[trigger] doc_split_raw(s@, x, i2, j) && p_element()(s@.subrange(i2, j)) ==> x.len() > 0,
                    forall|x: Seq<u32>, i2: int, j: int, a2: int|
                        #![trigger doc_split_raw(s@, x, i2, j), x_at(s@, x, a2)]
                        doc_split_raw(s@, x, i2, j) && p_element()(s@.subrange(i2, j)) && x_at(s@, x, a2) ==> a2 > a || (a2 == a && a + x.len()
                            >= bb),
                decreases s@.len() - bb,
            {
                if bb > a && e1.get(bb) && s[bb] == 0x5D {
                    let x = slice_subrange(s, a, bb);
                    let ps = splits_with(s, tel, x);
                    if !ps.is_empty() {
                        let (i2, j) = ps[0];
                        proof {
                            lemma_dsplit(s@, x@, i2 as int, j as int);
                        }
                        return Some((a, bb, i2, j));
                    }
                    proof {
                        assert forall|x2: Seq<u32>, i2: int, j: int| #[trigger] doc_split_raw(s@, x2, i2, j) && p_element()(s@.subrange(i2, j))
                            implies x2 != x@ by {
                            if x2 == x@ {
                                lemma_dsplit(s@, x2, i2, j);
                            }
                        }
                    }
                }
                proof {
                    assert forall|x2: Seq<u32>, i2: int, j: int, a2: int|
                        #![trigger doc_split_raw(s@, x2, i2, j), x_at(s@, x2, a2)]
                        doc_split_raw(s@, x2, i2, j) && p_element()(s@.subrange(i2, j)) && x_at(s@, x2, a2) implies a2 > a || (a2 == a
                            && a + x2.len() >= bb + 1) by {
                        if a2 == a && a + x2.len() == bb {
                            let a3 = lemma_split_subset(s@, x2, i2);
                            assert(e1@[bb as int]);
                            assert(s@.subrange(a as int, bb as int) == x2);
                        }
                    }
                }
                bb += 1;
            }
            proof {
                assert forall|x2: Seq<u32>, i2: int, j: int, a2: int|
                    #![trigger doc_split_raw(s@, x2, i2, j), x_at(s@, x2, a2)]
                    doc_split_raw(s@, x2, i2, j) && p_element()(s@.subrange(i2, j)) && x_at(s@, x2, a2) implies a2 > i + 1 by {}
            }
        }
        proof {
            assert forall|x2: Seq<u32>, i2: int, j: int, a2: int|
                #![trigger doc_split_raw(s@, x2, i2, j), x_at(s@, x2, a2)]
                doc_split_raw(s@, x2, i2, j) && p_element()(s@.subrange(i2, j)) && x_at(s@, x2, a2) implies a2 > i + 1 by {
                if a2 == i + 1 {
                    assert(s@[a2 - 1] == 0x5B);
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|x: Seq<u32>, i2: int, j: int| #[trigger] doc_split_raw(s@, x, i2, j) implies !p_element()(s@.subrange(i2, j)) by {
            if p_element()(s@.subrange(i2, j)) {
                lemma_dsplit(s@, x, i2, j);
                let a = lemma_split_subset(s@, x, i2);
            }
        }
    }
    None
}

/// Executable: the split of the document `s` (`doc_split_raw`) whose middle is a [39] `element`, as
/// `(x, i, j)`: the internal subset `x` (empty when the document has none, or `[]`) and the
/// document element `s[i..j]`. There is at most one (`lemma_doc_split_unique`). `None` when there
/// is none, as when `s` is not a [1] `document`.
pub fn document_split(s: &[u32]) -> (r: Option<(Vec<u32>, usize, usize)>)
    ensures
        r.is_some() ==> doc_split_raw(s@, r.unwrap().0@, r.unwrap().1 as int, r.unwrap().2 as int) && p_element()(
            s@.subrange(r.unwrap().1 as int, r.unwrap().2 as int),
        ),
        r.is_none() ==> forall|x: Seq<u32>, i: int, j: int| #[trigger] doc_split_raw(s@, x, i, j) ==> !p_element()(s@.subrange(i, j)),
{
    let tel = element_table(s);
    if !document_ends(s, tel.as_slice(), Ghost(p_element())) {
        proof {
            assert forall|x: Seq<u32>, i: int, j: int| #[trigger] doc_split_raw(s@, x, i, j) implies !p_element()(s@.subrange(i, j)) by {}
        }
        return None;
    }
    match doc_split_of(s, tel.as_slice()) {
        Some((a, b, i, j)) => {
            let x = crate::interp::entities::copy_slice(slice_subrange(s, a, b));
            Some((x, i, j))
        },
        None => None,
    }
}

} // verus!
