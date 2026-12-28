//! WFC Entity Declared on the document element (decision 0018, step 5), and the walk WFC Parsed
//! Entity, No External Entity References and No `<` in Attribute Values share with it (`kindwalk`):
//! a walk over its events, as in `uniqueatt`, that looks up the name of every entity reference in
//! content (`Ref` events, unless only attribute values are checked) and in attribute values
//! (`entdecl::atts_names_ok`) in a sorted list of names. It is proven equal to `ein(okc, oka)`, [39]
//! with the names of content references in `okc` and those in attribute values in `oka`: with both
//! the names `entdecl::dn` allows, that is `entities::element_in` (`lemma_ein_element_in`).
//!
//! The walk's invariant has the shape of `uniqueatt`'s: from the event at `k`, inside `n` open
//! elements, the element from `i` has its references' names allowed and ends at `e` exactly when
//! `remd(okc, oka, n)` spans `t[k..e]`.

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::{
    atts_tile, bd, lemma_att_at, lemma_bd_mono, lemma_tag_unique, lemma_unique_forms, tag_with,
};
use crate::element::Kind;
#[cfg(verus_only)]
use crate::element::{
    Event, all_in_class, content_of, event_ok, kind_lang, lemma_content_cd, lemma_content_facts,
    lemma_content_item, lemma_content_x, lemma_element_like, starts_outside, tags_atts, tiles,
};
use crate::entdecl::{atts_names_ok, find_in, is_predef};
#[cfg(verus_only)]
use crate::entdecl::{
    dn, lemma_in_forms, lemma_ref_in, lemma_tag_in, lemma_value_in_sub, lk, rate, sa_in,
};
use crate::entnames::declared_list;
#[cfg(verus_only)]
use crate::lex::longest_run;
#[cfg(verus_only)]
use crate::seq::{lemma_cat_at, lemma_cat_sub, lemma_star_sub, sub_lang};
use crate::skeleton::{Body, Skeleton};
#[cfg(verus_only)]
use crate::skeleton::{body_ok, skel_subset, skeleton_ok, sub_x, subset_ok};
use crate::sortnames::sort_atts;
#[cfg(verus_only)]
use crate::sortnames::{clog, sorted_perm, spans_ok};
#[cfg(verus_only)]
use crate::sortnames::{lemma_clog_mono, sort_bound, wrange};
#[cfg(verus_only)]
use crate::tags::{cl_of, tag_parts};
#[cfg(verus_only)]
use crate::typematch::{
    lemma_ev_at, lemma_event_tag, lemma_first_tag, lemma_tiles_nonempty, tag_at,
};
#[cfg(verus_only)]
use crate::uniqueatt::{is_tag, lemma_ev_parts, lemma_rate_add, lemma_spans, mulc, next_n};
#[cfg(verus_only)]
use pruvo_xml_spec::cdata::p_cd_sect;
#[cfg(verus_only)]
use pruvo_xml_spec::chardata::{not_lt_amp, p_char_data};
#[cfg(verus_only)]
use pruvo_xml_spec::comment::p_comment;
#[cfg(verus_only)]
use pruvo_xml_spec::common::p_s;
#[cfg(verus_only)]
use pruvo_xml_spec::element::*;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::element_att_in;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{
    attribute_in, content_in_with, element_in, element_in_at, element_in_with, empty_elem_tag_in,
    reference_in, stag_in,
};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{declared_names, ge_decl_named, ge_declared_in, predefined_entity};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::{item_with, lemma_item_starts};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::depth::{fix, iter_at};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::element::{content_items_with, tags_items_fn};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::{items_in, lemma_mid};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_cat_assoc;
#[cfg(verus_only)]
use pruvo_xml_spec::names::{name_start_char, p_name_grammar};
#[cfg(verus_only)]
use pruvo_xml_spec::outcome::subset_of;
#[cfg(verus_only)]
use pruvo_xml_spec::pi::p_pi;
#[cfg(verus_only)]
use pruvo_xml_spec::references::p_reference;
use vstd::prelude::*;

verus! {

// --- The constraint's elements are elements ---------------------------------------------------------

/// [39] as a function of its inner `element`, with the entity names of the references in content in
/// `okc` and those in attribute values in `oka`.
pub open spec fn efn(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool) -> spec_fn(Lang) -> Lang {
    tags_items_fn(stag_in(oka), empty_elem_tag_in(oka), items_in(okc))
}

/// [39] with the entity names of the references in content in `okc` and those in attribute values
/// in `oka`, nested to any depth: `entities::element_in(ok)` when both are `ok`
/// (`lemma_ein_element_in`), `entities::element_att_in(ok)` when `okc` allows every name
/// (`lemma_ein_element_att_in`).
pub open spec fn ein(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool) -> Lang {
    fix(efn(okc, oka))
}

/// [43] `content` with its elements in `ein(okc, oka)` and its references' names in `okc`.
pub open spec fn cin(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool) -> Lang {
    content_in_with(okc, ein(okc, oka))
}

/// `efn` with the inner element `e`, written out.
proof fn lemma_efn(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, e: Lang)
    ensures
        efn(okc, oka)(e) == alt(empty_elem_tag_in(oka), cat(stag_in(oka), cat(content_in_with(okc, e), p_etag()))),
{
    assert(content_in_with(okc, e) == content_items_with(items_in(okc), e));
}

/// [39] holds as written of `ein`: an empty-element tag, or a start tag, content and an end tag.
pub proof fn lemma_ein_fixpoint(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, w: Seq<u32>)
    ensures
        ein(okc, oka)(w) == alt(empty_elem_tag_in(oka), cat(stag_in(oka), cat(cin(okc, oka), p_etag())))(w),
{
    pruvo_xml_spec::interp::entities::lemma_stag_in_marker(oka);
    pruvo_xml_spec::interp::element::lemma_tags_items_nests(stag_in(oka), empty_elem_tag_in(oka), items_in(okc));
    pruvo_xml_spec::interp::depth::lemma_fix_point(0x3C, efn(okc, oka), w);
    lemma_efn(okc, oka, ein(okc, oka));
}

/// With one set of names for both, `ein` is WFC Entity Declared's and WFC Parsed Entity's
/// `entities::element_in`.
pub proof fn lemma_ein_element_in(ok: spec_fn(Seq<u32>) -> bool)
    ensures
        ein(ok, ok) == element_in(ok),
{
    pruvo_xml_spec::interp::entities::lemma_element_in_fix(ok);
}

/// Every name allowed.
pub open spec fn all_names() -> spec_fn(Seq<u32>) -> bool {
    |n: Seq<u32>| true
}

/// With every name allowed in content, `ein` is the `entities::element_att_in` of WFC No External
/// Entity References and No `<` in Attribute Values.
pub proof fn lemma_ein_element_att_in(ok: spec_fn(Seq<u32>) -> bool)
    ensures
        ein(all_names(), ok) == element_att_in(ok),
{
    pruvo_xml_spec::interp::entities::lemma_element_att_in_fix(ok);
    let named = |n: Seq<u32>| p_name_grammar()(n) && all_names()(n);
    assert(named =~= p_name_grammar());
    assert(pruvo_xml_spec::entities::entity_ref_in(all_names()) == pruvo_xml_spec::references::p_entity_ref());
    assert(reference_in(all_names()) == p_reference());
    assert(items_in(all_names()) == pruvo_xml_spec::interp::element::content_items());
}

/// The items of `cin(okc, oka)`.
pub open spec fn itin(ok: spec_fn(Seq<u32>) -> bool, e: Lang) -> Lang {
    alt(e, alt(reference_in(ok), alt(p_cd_sect(), alt(p_pi(), p_comment()))))
}

/// The tags with their references' names in `ok` are tags.
proof fn lemma_tags_in_sub(ok: spec_fn(Seq<u32>) -> bool)
    ensures
        sub_lang(stag_in(ok), p_stag()),
        sub_lang(empty_elem_tag_in(ok), p_empty_elem_tag()),
{
    lemma_in_forms(ok);
    lemma_unique_forms();
    crate::tags::lemma_tag_forms();
    crate::entdecl::lemma_sa_in_sub(ok);
    let a1 = star(sa_in(ok));
    let a2 = attributes();
    let cl1 = seq![0x3Eu32];
    let cl2 = seq![0x2Fu32, 0x3Eu32];
    assert(sub_lang(crate::tags::close_of(cl1), crate::tags::close_of(cl1)));
    assert(sub_lang(crate::tags::close_of(cl2), crate::tags::close_of(cl2)));
    assert(sub_lang(p_name_grammar(), p_name_grammar()));
    assert(sub_lang(lit(str("<")), lit(str("<"))));
    lemma_cat_sub(a1, a2, crate::tags::close_of(cl1), crate::tags::close_of(cl1));
    lemma_cat_sub(p_name_grammar(), p_name_grammar(), cat(a1, crate::tags::close_of(cl1)), cat(a2, crate::tags::close_of(cl1)));
    lemma_cat_sub(
        lit(str("<")),
        lit(str("<")),
        cat(p_name_grammar(), cat(a1, crate::tags::close_of(cl1))),
        cat(p_name_grammar(), cat(a2, crate::tags::close_of(cl1))),
    );
    lemma_cat_sub(a1, a2, crate::tags::close_of(cl2), crate::tags::close_of(cl2));
    lemma_cat_sub(p_name_grammar(), p_name_grammar(), cat(a1, crate::tags::close_of(cl2)), cat(a2, crate::tags::close_of(cl2)));
    lemma_cat_sub(
        lit(str("<")),
        lit(str("<")),
        cat(p_name_grammar(), cat(a1, crate::tags::close_of(cl2))),
        cat(p_name_grammar(), cat(a2, crate::tags::close_of(cl2))),
    );
}

/// Content with its references' names in `ok`, and elements in `e1`, is content with elements in
/// `e2` when `e1` is in `e2`.
proof fn lemma_cin_sub(ok: spec_fn(Seq<u32>) -> bool, e1: Lang, e2: Lang)
    requires
        sub_lang(e1, e2),
    ensures
        sub_lang(content_in_with(ok, e1), content_with(e2)),
{
    lemma_value_in_sub(ok);
    let cd = opt(p_char_data());
    let i1 = itin(ok, e1);
    let i2 = item_with(e2);
    assert(sub_lang(i1, i2));
    assert(sub_lang(cd, cd));
    lemma_cat_sub(i1, i2, cd, cd);
    assert forall|w: Seq<u32>| #[trigger] star(cat(i1, cd))(w) implies star(cat(i2, cd))(w) by {
        lemma_star_sub(cat(i1, cd), cat(i2, cd), w);
    }
    lemma_cat_sub(cd, cd, star(cat(i1, cd)), star(cat(i2, cd)));
    lemma_content_facts();
    assert(content_with(e2) == cat(cd, star(cat(i2, cd))));
    assert(content_in_with(ok, e1) == cat(cd, star(cat(i1, cd))));
}

/// The constraint's elements nested `d` deep are elements nested `d` deep.
proof fn lemma_ein_at_sub(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, d: nat)
    ensures
        sub_lang(iter_at(efn(okc, oka), d), element_at(d)),
    decreases d,
{
    if d > 0 {
        let e1 = iter_at(efn(okc, oka), (d - 1) as nat);
        let e2 = element_at((d - 1) as nat);
        lemma_ein_at_sub(okc, oka, (d - 1) as nat);
        lemma_cin_sub(okc, e1, e2);
        lemma_tags_in_sub(oka);
        lemma_efn(okc, oka, e1);
        assert(sub_lang(p_etag(), p_etag()));
        lemma_cat_sub(content_in_with(okc, e1), content_with(e2), p_etag(), p_etag());
        lemma_cat_sub(stag_in(oka), p_stag(), cat(content_in_with(okc, e1), p_etag()), cat(content_with(e2), p_etag()));
        assert forall|w: Seq<u32>| #[trigger] iter_at(efn(okc, oka), d)(w) implies element_at(d)(w) by {
            assert(efn(okc, oka)(e1)(w));
        }
    }
}

/// The constraint's elements are [39] elements.
pub proof fn lemma_ein_sub(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool)
    ensures
        sub_lang(ein(okc, oka), p_element()),
{
    assert forall|w: Seq<u32>| #[trigger] ein(okc, oka)(w) implies p_element()(w) by {
        let d = choose|d: nat| #[trigger] iter_at(efn(okc, oka), d)(w);
        lemma_ein_at_sub(okc, oka, d);
        assert(element_at(d)(w));
    }
}

/// The items of `cin(okc, oka)` are items of [43].
proof fn lemma_itin_sub(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool)
    ensures
        sub_lang(itin(okc, ein(okc, oka)), item_with(p_element())),
{
    lemma_value_in_sub(okc);
    lemma_value_in_sub(oka);
    lemma_ein_sub(okc, oka);
}

// --- What is left inside open elements ----------------------------------------------------------------

/// Inside `n` open elements, what is left of the outermost element: the rest of the innermost
/// content (whose elements and references meet the constraint), its end tag, and so on out.
pub open spec fn remd(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, n: nat) -> Lang
    decreases n,
{
    if n == 0 {
        |s: Seq<u32>| s.len() == 0
    } else {
        cat(cin(okc, oka), cat(p_etag(), remd(okc, oka, (n - 1) as nat)))
    }
}

/// After the innermost content: its end tag, then what is left further out.
pub open spec fn xd(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, n: nat) -> Lang {
    cat(p_etag(), remd(okc, oka, (n - 1) as nat))
}

/// The facts the steps share, as in `uniqueatt::lemma_u_facts`.
pub proof fn lemma_d_facts(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, n: nat)
    requires
        n > 0,
    ensures
        cin(okc, oka) == content_of(p_char_data(), itin(okc, ein(okc, oka))),
        remd(okc, oka, n) == cat(content_of(p_char_data(), itin(okc, ein(okc, oka))), xd(okc, oka, n)),
        all_in_class(p_char_data(), not_lt_amp()),
        starts_outside(itin(okc, ein(okc, oka)), not_lt_amp()),
        starts_outside(xd(okc, oka, n), not_lt_amp()),
        forall|w: Seq<u32>| #[trigger] xd(okc, oka, n)(w) ==> w.len() >= 2 && w[0] == 0x3C && w[1] == 0x2F,
        forall|w: Seq<u32>| #[trigger] ein(okc, oka)(w) ==> w.len() >= 2 && w[0] == 0x3C && name_start_char()(w[1]),
{
    lemma_content_facts();
    lemma_element_like();
    lemma_ein_sub(okc, oka);
    lemma_itin_sub(okc, oka);
    assert forall|w: Seq<u32>| #[trigger] xd(okc, oka, n)(w) implies w.len() >= 2 && w[0] == 0x3C && w[1] == 0x2F by {
        let l = w.len() as int;
        assert(w.subrange(0, l) =~= w);
        let q = lemma_mid(p_etag(), remd(okc, oka, (n - 1) as nat), w, 0, l);
        crate::element::lemma_etag_starts(w.subrange(0, q));
        assert(w.subrange(0, q)[0] == w[0] && w.subrange(0, q)[1] == w[1]);
    }
    assert forall|w: Seq<u32>| #[trigger] itin(okc, ein(okc, oka))(w) implies w.len() >= 1 && !not_lt_amp()(w[0]) by {
        assert(item_with(p_element())(w));
    }
}

/// Nothing is left inside an open element in the empty string.
pub proof fn lemma_remd_empty(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, n: nat, w: Seq<u32>)
    requires
        w.len() == 0,
    ensures
        remd(okc, oka, n)(w) == (n == 0),
{
    if n > 0 && remd(okc, oka, n)(w) {
        lemma_d_facts(okc, oka, n);
        let q = lemma_mid(cin(okc, oka), xd(okc, oka, n), w, 0, 0);
        assert(w.subrange(0, 0) =~= w.subrange(q, 0));
    }
}

/// From `k`, inside `n` open elements, what is left is read up to `k2`, inside `n2`, when `c`
/// holds; when it does not, nothing is left from `k`.
pub open spec fn d_step(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, t: Seq<u32>, k: int, n: nat, c: bool, k2: int, n2: nat) -> bool {
    forall|e: int| k <= e <= t.len() ==> #[trigger] remd(okc, oka, n)(t.subrange(k, e)) == (c && k2 <= e && remd(okc, oka, n2)(t.subrange(k2, e)))
}

/// Character data from `k` to the end `m` of the run of `[^<&]`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_d_cd(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, t: Seq<u32>, k: int, m: int, n: nat)
    requires
        n > 0,
        0 <= k < m <= t.len(),
        longest_run(not_lt_amp(), t, k, m),
        p_char_data()(t.subrange(k, m)),
    ensures
        d_step(okc, oka, t, k, n, true, m, n),
{
    lemma_d_facts(okc, oka, n);
    let cd = p_char_data();
    let it = itin(okc, ein(okc, oka));
    let x = xd(okc, oka, n);
    assert forall|e: int| k <= e <= t.len() implies #[trigger] remd(okc, oka, n)(t.subrange(k, e)) == (true && m <= e && remd(okc, oka, n)(t.subrange(m, e))) by {
        let z = t.subrange(k, e);
        if e < m {
            if remd(okc, oka, n)(z) {
                assert(z.subrange(0, z.len() as int) =~= z);
                let q = lemma_mid(content_of(cd, it), x, z, 0, z.len() as int);
                assert(x(z.subrange(q, z.len() as int)));
                assert(z.subrange(q, z.len() as int)[0] == t[k + q]);
            }
        } else {
            assert forall|q: int| 0 <= q < m - k implies not_lt_amp()(#[trigger] z[q]) by {
                assert(z[q] == t[k + q]);
            }
            if m - k < z.len() {
                assert(z[m - k] == t[m]);
            }
            lemma_content_cd(cd, it, x, not_lt_amp(), z, m - k);
            assert(z.subrange(0, m - k) =~= t.subrange(k, m));
            assert(z.subrange(m - k, z.len() as int) =~= t.subrange(m, e));
        }
    }
}

/// An item from `k` that is the only one there, ending only at `p`, and only when `c` holds.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_d_item(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, t: Seq<u32>, k: int, p: int, n: nat, c: bool)
    requires
        n > 0,
        0 <= k < p <= t.len(),
        k + 1 < t.len(),
        !not_lt_amp()(t[k]),
        t[k] == 0x3C ==> t[k + 1] != 0x2F,
        forall|x: int| k <= x <= t.len() ==> #[trigger] itin(okc, ein(okc, oka))(t.subrange(k, x)) == (c && x == p),
    ensures
        d_step(okc, oka, t, k, n, c, p, n),
{
    lemma_d_facts(okc, oka, n);
    let cd = p_char_data();
    let it = itin(okc, ein(okc, oka));
    let x = xd(okc, oka, n);
    assert forall|e: int| k <= e <= t.len() implies #[trigger] remd(okc, oka, n)(t.subrange(k, e)) == (c && p <= e && remd(okc, oka, n)(t.subrange(p, e))) by {
        let z = t.subrange(k, e);
        if e == k {
            lemma_remd_empty(okc, oka, n, z);
        } else {
            assert(z[0] == t[k]);
            lemma_content_item(cd, it, x, not_lt_amp(), z);
            if x(z) {
                assert(z[1] == t[k + 1]);
            }
            assert forall|p2: int| 1 <= p2 <= z.len() implies #[trigger] it(z.subrange(0, p2)) == (c && k + p2 == p) by {
                assert(z.subrange(0, p2) =~= t.subrange(k, k + p2));
            }
            if c && p <= e && remd(okc, oka, n)(t.subrange(p, e)) {
                let p2 = p - k;
                assert(z.subrange(p2, z.len() as int) =~= t.subrange(p, e));
                assert(it(z.subrange(0, p2)));
            }
            if remd(okc, oka, n)(z) && !x(z) {
                let p2 = choose|p2: int| 1 <= p2 <= z.len() && #[trigger] it(z.subrange(0, p2)) && cat(content_of(cd, it), x)(z.subrange(p2, z.len() as int));
                assert(z.subrange(p2, z.len() as int) =~= t.subrange(k + p2, e));
            }
        }
    }
}

/// An end tag from `k` to `p`: what is left goes on from `p` one element further out.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_d_etag(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, t: Seq<u32>, k: int, p: int, n: nat)
    requires
        n > 0,
        0 <= k < p <= t.len(),
        p_etag()(t.subrange(k, p)),
        forall|x: int| k <= x <= t.len() && #[trigger] p_etag()(t.subrange(k, x)) ==> x == p,
    ensures
        d_step(okc, oka, t, k, n, true, p, (n - 1) as nat),
{
    lemma_d_facts(okc, oka, n);
    crate::element::lemma_etag_starts(t.subrange(k, p));
    assert(t.subrange(k, p)[0] == t[k] && t.subrange(k, p)[1] == t[k + 1]);
    let cd = p_char_data();
    let it = itin(okc, ein(okc, oka));
    let x = xd(okc, oka, n);
    let r = remd(okc, oka, (n - 1) as nat);
    assert forall|e: int| k <= e <= t.len() implies #[trigger] remd(okc, oka, n)(t.subrange(k, e)) == (true && p <= e && r(t.subrange(p, e))) by {
        let z = t.subrange(k, e);
        if e == k {
            lemma_remd_empty(okc, oka, n, z);
        } else {
            assert(z[0] == t[k]);
            assert forall|p2: int| 1 <= p2 <= z.len() implies !#[trigger] it(z.subrange(0, p2)) by {
                let w = z.subrange(0, p2);
                lemma_item_starts(w);
                if it(w) {
                    assert(item_with(p_element())(w));
                    assert(w[0] == t[k]);
                    if w.len() >= 2 {
                        assert(w[1] == t[k + 1]);
                    }
                }
            }
            lemma_content_x(cd, it, x, not_lt_amp(), z);
            if x(z) {
                let q = lemma_mid(p_etag(), r, t, k, e);
            }
            if p <= e && r(t.subrange(p, e)) {
                lemma_cat_at(p_etag(), r, t, k, p, e);
            }
        }
    }
}

/// An element of the constraint from `k`, where a tag was found with its attributes `v[lo..hi]`:
/// its attributes have their references' names in `ok`, and an empty-element tag is the whole
/// element; after a start tag come content and an end tag.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ein_tag(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, t: Seq<u32>, k: int, j: int, ne: int, empty: bool, v: Seq<Att>, lo: int, hi: int)
    requires
        tag_at(t, k, j, ne, empty),
        tag_parts(t, k, ne, v, lo, hi, cl_of(empty), j),
    ensures
        forall|e: int| k <= e <= t.len() ==> #[trigger] ein(okc, oka)(t.subrange(k, e)) == ((forall|z: int|
            lo <= z < hi ==> #[trigger] attribute_in(oka)(t.subrange(v[z].start as int, v[z].end as int))) && if empty {
            e == j
        } else {
            j <= e && cat(cin(okc, oka), p_etag())(t.subrange(j, e))
        }),
{
    lemma_in_forms(oka);
    lemma_tags_in_sub(oka);
    lemma_tag_in(t, k, ne, v, lo, hi, cl_of(empty), j, oka);
    let aok = forall|z: int| lo <= z < hi ==> #[trigger] attribute_in(oka)(t.subrange(v[z].start as int, v[z].end as int));
    let rest = cat(cin(okc, oka), p_etag());
    if empty {
        assert(empty_elem_tag_in(oka)(t.subrange(k, j)) == aok);
    } else {
        assert(stag_in(oka)(t.subrange(k, j)) == aok);
    }
    assert forall|e: int| k <= e <= t.len() implies #[trigger] ein(okc, oka)(t.subrange(k, e)) == (aok && if empty {
        e == j
    } else {
        j <= e && rest(t.subrange(j, e))
    }) by {
        let w = t.subrange(k, e);
        lemma_ein_fixpoint(okc, oka, w);
        if empty_elem_tag_in(oka)(w) {
            assert(p_empty_elem_tag()(w));
        }
        if cat(stag_in(oka), rest)(w) {
            let q = lemma_mid(stag_in(oka), rest, t, k, e);
            assert(p_stag()(t.subrange(k, q)));
        }
        if aok && !empty && j <= e && rest(t.subrange(j, e)) {
            lemma_cat_at(stag_in(oka), rest, t, k, j, e);
        }
    }
}

/// The items from `k`, where a tag was found, are the constraint's elements there.
proof fn lemma_items_at_tag(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, t: Seq<u32>, k: int, j: int, ne: int, empty: bool, x: int)
    requires
        tag_at(t, k, j, ne, empty),
        k <= x <= t.len(),
    ensures
        itin(okc, ein(okc, oka))(t.subrange(k, x)) == ein(okc, oka)(t.subrange(k, x)),
        t[k] == 0x3C,
        name_start_char()(t[k + 1]),
{
    let w = t.subrange(k, x);
    pruvo_xml_spec::interp::names::lemma_name_grammar(t.subrange(k + 1, ne));
    assert(t.subrange(k + 1, ne)[0] == t[k + 1]);
    reveal_strlit("<");
    assert(str("<") =~= seq![0x3Cu32]);
    if empty {
        crate::seq::lemma_lit_char(str("<"), cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>"))))), t, k, j, 0);
    } else {
        crate::seq::lemma_lit_char(str("<"), cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))), t, k, j, 0);
    }
    lemma_item_starts(w);
    lemma_value_in_sub(okc);
    lemma_value_in_sub(oka);
    if w.len() >= 2 {
        assert(w[0] == t[k] && w[1] == t[k + 1]);
    } else if w.len() == 1 {
        assert(w[0] == t[k]);
    }
}

/// A tag inside `n` open elements from `k` to `j`, with its attributes `v[lo..hi]`: when they have
/// their references' names in `ok`, an empty-element tag is an item, and a start tag opens one
/// more element; otherwise nothing is left.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
pub proof fn lemma_d_tag(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, t: Seq<u32>, k: int, j: int, ne: int, empty: bool, n: nat, v: Seq<Att>, lo: int, hi: int)
    requires
        n > 0,
        tag_at(t, k, j, ne, empty),
        tag_parts(t, k, ne, v, lo, hi, cl_of(empty), j),
    ensures
        d_step(
            okc, oka,
            t,
            k,
            n,
            forall|z: int| lo <= z < hi ==> #[trigger] attribute_in(oka)(t.subrange(v[z].start as int, v[z].end as int)),
            j,
            if empty { n } else { n + 1 },
        ),
{
    hide(tag_parts);
    hide(attribute_in);
    hide(ein);
    lemma_d_facts(okc, oka, n);
    lemma_ein_tag(okc, oka, t, k, j, ne, empty, v, lo, hi);
    let aok = forall|z: int| lo <= z < hi ==> #[trigger] attribute_in(oka)(t.subrange(v[z].start as int, v[z].end as int));
    let cd = p_char_data();
    let it = itin(okc, ein(okc, oka));
    let x = xd(okc, oka, n);
    let et = p_etag();
    let n2: nat = if empty { n } else { n + 1 };
    assert(remd(okc, oka, n + 1) == cat(cin(okc, oka), cat(et, remd(okc, oka, n))));
    assert forall|e: int| k <= e <= t.len() implies #[trigger] remd(okc, oka, n)(t.subrange(k, e)) == (aok && j <= e && remd(okc, oka, n2)(t.subrange(j, e))) by {
        let z = t.subrange(k, e);
        lemma_items_at_tag(okc, oka, t, k, j, ne, empty, e);
        if e == k {
            lemma_remd_empty(okc, oka, n, z);
        } else {
            assert(z[0] == t[k]);
            lemma_content_item(cd, it, x, not_lt_amp(), z);
            if x(z) {
                assert(z[1] == t[k + 1]);
            }
            assert forall|p2: int| 1 <= p2 <= z.len() implies #[trigger] it(z.subrange(0, p2)) == ein(okc, oka)(t.subrange(k, k + p2)) by {
                assert(z.subrange(0, p2) =~= t.subrange(k, k + p2));
                lemma_items_at_tag(okc, oka, t, k, j, ne, empty, k + p2);
            }
            if remd(okc, oka, n)(z) && !x(z) {
                let p2 = choose|p2: int| 1 <= p2 <= z.len() && #[trigger] it(z.subrange(0, p2)) && cat(content_of(cd, it), x)(z.subrange(p2, z.len() as int));
                let q = k + p2;
                assert(z.subrange(p2, z.len() as int) =~= t.subrange(q, e));
                if !empty {
                    lemma_cat_at(cat(cin(okc, oka), et), remd(okc, oka, n), t, j, q, e);
                    lemma_cat_assoc(cin(okc, oka), et, remd(okc, oka, n), t.subrange(j, e));
                }
            }
            if aok && j <= e {
                if empty && remd(okc, oka, n)(t.subrange(j, e)) {
                    assert(z.subrange(j - k, z.len() as int) =~= t.subrange(j, e));
                    assert(it(z.subrange(0, j - k)));
                }
                if !empty && remd(okc, oka, n + 1)(t.subrange(j, e)) {
                    lemma_cat_assoc(cin(okc, oka), et, remd(okc, oka, n), t.subrange(j, e));
                    let q = lemma_mid(cat(cin(okc, oka), et), remd(okc, oka, n), t, j, e);
                    assert(ein(okc, oka)(t.subrange(k, q)));
                    assert(z.subrange(q - k, z.len() as int) =~= t.subrange(q, e));
                    assert(it(z.subrange(0, q - k)));
                }
            }
        }
    }
}

/// The element from `i`, read up to `k`, inside `n` open elements: it has its references' names in
/// `ok` and ends at `e` exactly when `c` holds and what is left spans `t[k..e]`.
pub open spec fn at_d(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, t: Seq<u32>, i: int, c: bool, k: int, n: nat) -> bool {
    forall|e: int| i <= e <= t.len() ==> #[trigger] ein(okc, oka)(t.subrange(i, e)) == (c && k <= e && remd(okc, oka, n)(t.subrange(k, e)))
}

/// The element from `i`, where its first tag was found with its attributes `v[lo..hi]`.
pub proof fn lemma_d_root(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, t: Seq<u32>, i: int, j: int, ne: int, empty: bool, v: Seq<Att>, lo: int, hi: int)
    requires
        tag_at(t, i, j, ne, empty),
        tag_parts(t, i, ne, v, lo, hi, cl_of(empty), j),
    ensures
        at_d(
            okc, oka,
            t,
            i,
            forall|z: int| lo <= z < hi ==> #[trigger] attribute_in(oka)(t.subrange(v[z].start as int, v[z].end as int)),
            j,
            if empty { 0 } else { 1 },
        ),
{
    lemma_ein_tag(okc, oka, t, i, j, ne, empty, v, lo, hi);
    let aok = forall|z: int| lo <= z < hi ==> #[trigger] attribute_in(oka)(t.subrange(v[z].start as int, v[z].end as int));
    let et = p_etag();
    let r0 = remd(okc, oka, 0);
    assert forall|w: Seq<u32>| #[trigger] cat(et, r0)(w) == et(w) by {
        if cat(et, r0)(w) {
            let n = w.len() as int;
            assert(w.subrange(0, n) =~= w);
            let q = lemma_mid(et, r0, w, 0, n);
        }
        if et(w) {
            assert(w.subrange(w.len() as int, w.len() as int).len() == 0);
            assert(w.subrange(0, w.len() as int) =~= w);
        }
    }
    assert(cat(et, r0) =~= et);
    assert(remd(okc, oka, 1) == cat(cin(okc, oka), cat(et, r0)));
    let n0: nat = if empty { 0 } else { 1 };
    assert forall|e: int| i <= e <= t.len() implies #[trigger] ein(okc, oka)(t.subrange(i, e)) == (aok && j <= e && remd(okc, oka, n0)(t.subrange(j, e))) by {
        if empty && j <= e {
            assert(r0(t.subrange(j, e)) == (e == j));
        }
    }
}

// --- The walk ---------------------------------------------------------------------------------------------

/// A reference event has its name allowed: a character reference, or an entity reference with its
/// name in `ok`.
pub open spec fn ref_ok(ok: spec_fn(Seq<u32>) -> bool, t: Seq<u32>, ev: Event) -> bool {
    t[ev.start + 1] == 0x23 || ok(t.subrange(ev.start + 1, ev.end - 1))
}

/// What the event `ev` asks of the element: a tag's attributes with their references' names in
/// `ok`, a reference's name in `ok`, nothing otherwise.
pub open spec fn ev_okd(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, t: Seq<u32>, v: Seq<Att>, ev: Event) -> bool {
    if is_tag(ev) {
        forall|z: int| ev.att_lo <= z < ev.att_hi ==> #[trigger] attribute_in(oka)(t.subrange(v[z].start as int, v[z].end as int))
    } else if ev.kind == Kind::Ref {
        ref_ok(okc, t, ev)
    } else {
        true
    }
}

/// A reference event: the only item there, ending at its end, when its name is allowed.
pub proof fn lemma_event_ref(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, t: Seq<u32>, ev: Event)
    requires
        event_ok(t, ev),
        ev.kind == Kind::Ref,
    ensures
        ev.start + 3 <= ev.end,
        ev.start + 1 < t.len(),
        !not_lt_amp()(t[ev.start as int]),
        t[ev.start as int] == 0x26,
        forall|x: int| ev.start <= x <= t.len() ==> #[trigger] itin(okc, ein(okc, oka))(t.subrange(ev.start as int, x)) == (ref_ok(okc, t, ev)
            && x == ev.end),
{
    let k = ev.start as int;
    let p = ev.end as int;
    lemma_value_in_sub(okc);
    lemma_value_in_sub(oka);
    lemma_ein_sub(okc, oka);
    lemma_element_like();
    let y = t.subrange(k, p);
    lemma_ref_in(okc, y);
    assert(y[0] == t[k] && y[1] == t[k + 1]);
    assert(y.subrange(1, y.len() - 1) =~= t.subrange(k + 1, p - 1));
    assert forall|x: int| k <= x <= t.len() implies #[trigger] itin(okc, ein(okc, oka))(t.subrange(k, x)) == (ref_ok(okc, t, ev) && x == p) by {
        let w = t.subrange(k, x);
        lemma_item_starts(w);
        if w.len() >= 1 {
            assert(w[0] == t[k]);
        }
        if ein(okc, oka)(w) {
            assert(p_element()(w));
        }
        if reference_in(okc)(w) {
            assert(p_reference()(w));
            assert(kind_lang(ev.kind)(w));
        }
    }
}

/// A CDATA section, PI or comment: the only item there, ending at its end.
proof fn lemma_event_leaf(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, t: Seq<u32>, ev: Event)
    requires
        event_ok(t, ev),
        ev.kind == Kind::CData || ev.kind == Kind::PI || ev.kind == Kind::Comment,
    ensures
        ev.start + 1 < t.len(),
        !not_lt_amp()(t[ev.start as int]),
        t[ev.start as int] == 0x3C ==> t[ev.start + 1] != 0x2F,
        forall|x: int| ev.start <= x <= t.len() ==> #[trigger] itin(okc, ein(okc, oka))(t.subrange(ev.start as int, x)) == (x == ev.end),
{
    let k = ev.start as int;
    let p = ev.end as int;
    lemma_value_in_sub(okc);
    lemma_value_in_sub(oka);
    lemma_ein_sub(okc, oka);
    lemma_element_like();
    lemma_item_starts(t.subrange(k, p));
    assert(t.subrange(k, p)[0] == t[k]);
    assert(t.subrange(k, p)[1] == t[k + 1]);
    assert forall|x: int| k <= x <= t.len() implies #[trigger] itin(okc, ein(okc, oka))(t.subrange(k, x)) == (x == p) by {
        let w = t.subrange(k, x);
        lemma_item_starts(w);
        if w.len() >= 1 {
            assert(w[0] == t[k]);
        }
        if w.len() >= 2 {
            assert(w[1] == t[k + 1]);
        }
        if ein(okc, oka)(w) {
            assert(p_element()(w));
        }
        if reference_in(okc)(w) {
            assert(p_reference()(w));
        }
    }
}

/// One event of the walk, inside at least one open element: the state goes on from its end, under
/// what the event asks.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_walk_step(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, t: Seq<u32>, i: int, ev: Event, n: nat, v: Seq<Att>)
    requires
        0 <= i <= ev.start,
        event_ok(t, ev),
        at_d(okc, oka, t, i, true, ev.start as int, n),
        n > 0,
        is_tag(ev) ==> tag_parts(t, ev.start as int, ev.name_end as int, v, ev.att_lo as int, ev.att_hi as int, cl_of(ev.kind == Kind::EmptyTag), ev.end as int),
    ensures
        at_d(okc, oka, t, i, ev_okd(okc, oka, t, v, ev), ev.end as int, next_n(ev, n)),
{
    let k = ev.start as int;
    let p = ev.end as int;
    match ev.kind {
        Kind::CharData => {
            lemma_d_cd(okc, oka, t, k, p, n);
        },
        Kind::STag => {
            lemma_event_tag(t, ev);
            lemma_d_tag(okc, oka, t, k, p, ev.name_end as int, false, n, v, ev.att_lo as int, ev.att_hi as int);
        },
        Kind::EmptyTag => {
            lemma_event_tag(t, ev);
            lemma_d_tag(okc, oka, t, k, p, ev.name_end as int, true, n, v, ev.att_lo as int, ev.att_hi as int);
        },
        Kind::ETag => {
            lemma_d_etag(okc, oka, t, k, p, n);
        },
        Kind::Ref => {
            lemma_event_ref(okc, oka, t, ev);
            lemma_d_item(okc, oka, t, k, p, n, ref_ok(okc, t, ev));
        },
        _ => {
            lemma_event_leaf(okc, oka, t, ev);
            lemma_d_item(okc, oka, t, k, p, n, true);
        },
    }
    let c = ev_okd(okc, oka, t, v, ev);
    let n2 = next_n(ev, n);
    assert(d_step(okc, oka, t, k, n, c, p, n2));
    assert forall|e: int| i <= e <= t.len() implies #[trigger] ein(okc, oka)(t.subrange(i, e)) == (c && p <= e && remd(okc, oka, n2)(
        t.subrange(p, e),
    )) by {
        if k <= e {
            assert(remd(okc, oka, n)(t.subrange(k, e)) == (c && p <= e && remd(okc, oka, n2)(t.subrange(p, e))));
        }
    }
}

/// Outside all open elements with text left to read, the element does not meet the constraint.
pub proof fn lemma_walk_out(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, t: Seq<u32>, i: int, k: int, j: int)
    requires
        at_d(okc, oka, t, i, true, k, 0),
        0 <= i <= k < j <= t.len(),
    ensures
        !ein(okc, oka)(t.subrange(i, j)),
{
    assert(!remd(okc, oka, 0)(t.subrange(k, j)));
}

/// At the end of the events, the element meets the constraint exactly when no element is open.
pub proof fn lemma_walk_end(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, t: Seq<u32>, i: int, j: int, n: nat)
    requires
        at_d(okc, oka, t, i, true, j, n),
        0 <= i <= j <= t.len(),
    ensures
        ein(okc, oka)(t.subrange(i, j)) == (n == 0),
{
    lemma_remd_empty(okc, oka, n, t.subrange(j, j));
}

/// An event whose names are not allowed: the element does not meet the constraint.
pub proof fn lemma_walk_fail(okc: spec_fn(Seq<u32>) -> bool, oka: spec_fn(Seq<u32>) -> bool, t: Seq<u32>, i: int, k: int, n: nat, j: int)
    requires
        at_d(okc, oka, t, i, false, k, n),
        0 <= i <= j <= t.len(),
    ensures
        !ein(okc, oka)(t.subrange(i, j)),
{
}

// --- Cost and the walk ------------------------------------------------------------------------------------

/// The steps per character of the walk: `rate` of the number of declared names, plus the walk's own.
pub open spec fn wrate(m: nat) -> nat {
    rate(m) + 12
}

/// A tag's check, and a step of the walk, fit the walk's rate per character of the tag.
proof fn lemma_tag_cost(k: int, ne: int, bh: int, j: int, m: nat, c: nat)
    requires
        k + 1 < ne <= bh <= j,
        c <= (rate(m) + 2) * (bh - ne) + 1,
    ensures
        c + 10 <= mulc(wrate(m), j - k),
{
    let r = rate(m);
    let d = j - k;
    let w = bh - ne;
    assert(c + 10 <= (r + 12) * d) by (nonlinear_arith)
        requires
            c <= (r + 2) * w + 1,
            0 <= w <= d,
            d >= 2,
    ;
}

/// A reference's lookup, and a step of the walk, fit the walk's rate per character of the
/// reference.
proof fn lemma_ref_cost(k: int, p: int, m: nat, c: nat)
    requires
        k + 3 <= p,
        c <= (clog(m) + 1) * (p - 1 - (k + 1) + 4) + 1 + 1,
    ensures
        c + 10 <= mulc(wrate(m), p - k),
{
    let d = p - k;
    assert(c + 10 <= (rate(m) + 12) * d) by (nonlinear_arith)
        requires
            c <= (clog(m) + 1) * (d + 2) + 2,
            rate(m) == 3 * (clog(m) + 2),
            d >= 3,
    ;
}

/// The names allowed in content references: every name when only attribute values are checked
/// (`att`), otherwise those `lk` allows.
pub open spec fn lkc(u: Seq<u32>, v: Seq<Att>, neg: bool, att: bool) -> spec_fn(Seq<u32>) -> bool {
    |n: Seq<u32>| att || lk(u, v, neg)(n)
}

/// The entity names of the references of the document element of `b` against the list `v` of names
/// in `u` (in the order `s` of their names), allowed as `lk(u, v, neg)` says: WFC Entity Declared
/// with the declared names (`!neg`), or WFC Parsed Entity, No External Entity References and No `<`
/// in Attribute Values with the names bound in the kind each forbids (`neg`). Each reference's name
/// is looked up, in attribute values, and in content unless `att`, and a depth counter follows the
/// nesting. At most `wrate(|v|)` steps per character of the
/// element, plus 21.
#[verifier::spinoff_prover]
#[verifier::rlimit(600)]
pub fn names_walk(t: &[u32], b: &Body, u: &[u32], v: &[Att], s: &[usize], neg: bool, att: bool) -> (r: (bool, Ghost<nat>))
    requires
        body_ok(t@, *b),
        sorted_perm(u@, v@, s@, 0, v@.len() as int),
        spans_ok(u@, v@, 0, v@.len() as int),
    ensures
        r.0 == ein(lkc(u@, v@, neg, att), lk(u@, v@, neg))(t@.subrange(b.el_start as int, b.el_end as int)),
        r.1@ <= mulc(wrate(v@.len() as nat), b.el_end - b.el_start) + 21,
{
    hide(mulc);
    hide(at_d);
    hide(tiles);
    hide(event_ok);
    hide(ein);
    hide(tags_atts);
    hide(tag_parts);
    hide(attribute_in);
    hide(lk);
    hide(lkc);
    // No name is forbidden: every element meets the constraint.
    if neg && v.is_empty() {
        proof {
            reveal(mulc);
            reveal(ein);
            reveal(lk);
            reveal(lkc);
            assert(lk(u@, v@, neg) =~= all_names());
            assert(lkc(u@, v@, neg, att) =~= all_names());
            lemma_ein_element_in(all_names());
            crate::nodtd::lemma_all_in(all_names());
            assert(mulc(wrate(v@.len() as nat), b.el_end - b.el_start) >= 0) by (nonlinear_arith)
                requires
                    b.el_end >= b.el_start,
                    mulc(wrate(v@.len() as nat), b.el_end - b.el_start) == wrate(v@.len() as nat) * (b.el_end - b.el_start),
            ;
        }
        return (true, Ghost(1));
    }
    let ghost okc = lkc(u@, v@, neg, att);
    let ghost oka = lk(u@, v@, neg);
    let ghost i = b.el_start;
    let ghost j = b.el_end;
    let ghost m = v@.len() as nat;
    let ghost a = wrate(m);
    let evs = &b.events;
    let atts = b.atts.as_slice();
    let n = evs.len();
    proof {
        crate::document::lemma_element_head(t@.subrange(i as int, j as int));
        lemma_tiles_nonempty(t@, evs@, i as int, j as int);
    }
    let e0 = evs[0];
    proof {
        lemma_ev_at(t@, evs@, i as int, j as int, 0);
        lemma_first_tag(t@, e0, j as int);
        lemma_ev_parts(t@, evs@, b.atts@, 0);
        reveal(tag_parts);
        lemma_spans(t@, b.atts@, e0.att_lo as int, e0.att_hi as int, e0.name_end as int);
        lemma_bd_mono(t@, b.atts@, e0.att_lo as int, e0.att_hi as int, e0.name_end as int, e0.att_lo as int, e0.att_hi as int);
    }
    let (d0, Ghost(c0)) = atts_names_ok(t, atts, e0.att_lo, e0.att_hi, e0.name_end, u, v, s, neg);
    proof {
        lemma_tag_cost(e0.start as int, e0.name_end as int, bd(b.atts@, e0.att_lo as int, e0.name_end as int, e0.att_hi as int), e0.end as int, m, c0);
        lemma_event_tag(t@, e0);
        lemma_d_root(okc, oka, t@, i as int, e0.end as int, e0.name_end as int, e0.kind == Kind::EmptyTag, b.atts@, e0.att_lo as int, e0.att_hi as int);
    }
    proof {
        if e0.end < j {
            lemma_rate_add(a, i as int, e0.end as int, j as int, (c0 + 10) as nat, 0);
        }
    }
    if !d0 {
        proof {
            lemma_walk_fail(okc, oka, t@, i as int, e0.end as int, if e0.kind == Kind::EmptyTag { 0 } else { 1 }, j as int);
        }
        return (false, Ghost(c0 + 1));
    }
    let mut depth: usize = match e0.kind {
        Kind::STag => 1,
        _ => 0,
    };
    let ghost mut cost: nat = c0 + 10;
    let mut q: usize = 1;
    let ghost mut k = e0.end;
    loop
        invariant
            evs@ == b.events@,
            atts@ == b.atts@,
            n == evs@.len(),
            i == b.el_start,
            j == b.el_end,
            j <= t@.len(),
            okc == lkc(u@, v@, neg, att),
            oka == lk(u@, v@, neg),
            m == v@.len(),
            a == wrate(m),
            sorted_perm(u@, v@, s@, 0, v@.len() as int),
            spans_ok(u@, v@, 0, v@.len() as int),
            tiles(t@, evs@, i as int, j as int),
            tags_atts(t@, evs@, atts@),
            1 <= q <= n,
            depth <= q,
            k == evs@[q - 1].end,
            i < k <= j,
            at_d(okc, oka, t@, i as int, true, k as int, depth as nat),
            cost <= mulc(a, k - i),
        decreases n - q,
    {
        proof {
            lemma_ev_at(t@, evs@, i as int, j as int, (q - 1) as int);
        }
        if q == n {
            proof {
                lemma_walk_end(okc, oka, t@, i as int, j as int, depth as nat);
            }
            return (depth == 0, Ghost(cost + 1));
        }
        let ev = evs[q];
        proof {
            lemma_ev_at(t@, evs@, i as int, j as int, q as int);
            lemma_rate_add(a, i as int, k as int, ev.end as int, cost, 0);
            if ev.end < j {
                lemma_rate_add(a, i as int, ev.end as int, j as int, 0, 0);
            }
        }
        if depth == 0 {
            proof {
                lemma_walk_out(okc, oka, t@, i as int, k as int, j as int);
            }
            return (false, Ghost(cost + 1));
        }
        let ghost c1: nat;
        match ev.kind {
            Kind::STag | Kind::EmptyTag => {
                proof {
                    lemma_ev_parts(t@, evs@, atts@, q as int);
                    reveal(tag_parts);
                    lemma_spans(t@, atts@, ev.att_lo as int, ev.att_hi as int, ev.name_end as int);
                    lemma_bd_mono(t@, atts@, ev.att_lo as int, ev.att_hi as int, ev.name_end as int, ev.att_lo as int, ev.att_hi as int);
                }
                let (d, Ghost(cd)) = atts_names_ok(t, atts, ev.att_lo, ev.att_hi, ev.name_end, u, v, s, neg);
                proof {
                    lemma_tag_cost(ev.start as int, ev.name_end as int, bd(atts@, ev.att_lo as int, ev.name_end as int, ev.att_hi as int), ev.end as int, m, cd);
                    lemma_walk_step(okc, oka, t@, i as int, ev, depth as nat, atts@);
                    lemma_rate_add(a, i as int, k as int, ev.end as int, cost, cd + 10);
                }
                if !d {
                    proof {
                        lemma_walk_fail(okc, oka, t@, i as int, ev.end as int, next_n(ev, depth as nat), j as int);
                    }
                    return (false, Ghost(cost + cd + 1));
                }
                if let Kind::STag = ev.kind {
                    depth += 1;
                }
                proof {
                    c1 = cd + 10;
                }
            },
            Kind::ETag => {
                proof {
                    lemma_walk_step(okc, oka, t@, i as int, ev, depth as nat, atts@);
                    c1 = 10;
                    lemma_rate_add(a, i as int, k as int, ev.end as int, cost, 0);
                }
                depth -= 1;
            },
            Kind::Ref => {
                proof {
                    reveal(event_ok);
                    lemma_event_ref(okc, oka, t@, ev);
                    lemma_walk_step(okc, oka, t@, i as int, ev, depth as nat, atts@);
                }
                let good = if att || t[ev.start + 1] == 0x23 {
                    proof {
                        reveal(lkc);
                        lemma_ref_cost(ev.start as int, ev.end as int, m, 0);
                        c1 = 10;
                    }
                    true
                } else {
                    let pre = is_predef(t, ev.start + 1, ev.end - 1);
                    let (found, Ghost(cf)) = find_in(u, v, s, t, ev.start + 1, ev.end - 1);
                    proof {
                        reveal(lk);
                        reveal(lkc);
                        lemma_ref_cost(ev.start as int, ev.end as int, m, cf + 1);
                        c1 = cf + 11;
                    }
                    if neg {
                        !found
                    } else {
                        pre || found
                    }
                };
                proof {
                    lemma_rate_add(a, i as int, k as int, ev.end as int, cost, c1);
                }
                if !good {
                    proof {
                        lemma_walk_fail(okc, oka, t@, i as int, ev.end as int, depth as nat, j as int);
                    }
                    return (false, Ghost(cost + c1));
                }
            },
            _ => {
                proof {
                    lemma_walk_step(okc, oka, t@, i as int, ev, depth as nat, atts@);
                    c1 = 10;
                    lemma_rate_add(a, i as int, k as int, ev.end as int, cost, 0);
                }
            },
        }
        proof {
            cost = cost + c1;
            k = ev.end;
        }
        q += 1;
    }
}

// --- With the names the internal subset declares ------------------------------------------------------------

/// An empty internal subset declares no general entity.
proof fn lemma_empty_declares(n: Seq<u32>)
    ensures
        !ge_declared_in(Seq::<u32>::empty(), n),
{
    let x = Seq::<u32>::empty();
    let is = pruvo_xml_spec::dtd::p_int_subset();
    if ge_declared_in(x, n) {
        let a = lemma_mid(is, cat(ge_decl_named(n), is), x, 0, 0);
        let b = lemma_mid(ge_decl_named(n), is, x, a, 0);
        crate::entnames::lemma_ge_named_markup(n, x.subrange(a, b));
        let r = crate::entnames::lemma_ge_shape(x.subrange(a, b));
    }
}

/// WFC Entity Declared's condition on the document element where it applies: every entity
/// reference, in content and in attribute values, names an entity the internal subset declares in
/// a declaration of its own, or a predefined one (`entities::element_in(declared_names(x))`). The
/// subset's names are gathered from its items, sorted, and looked up during a walk over the
/// element's events.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
#[allow(clippy::len_zero)]
pub fn declared_walk(t: &[u32], s: &Skeleton) -> (r: (bool, Ghost<nat>))
    requires
        skeleton_ok(t@, *s),
    ensures
        r.0 == element_in(declared_names(subset_of(t@)))(t@.subrange(s.body.el_start as int, s.body.el_end as int)),
        r.1@ <= 16 * t@.len() + sort_bound(3 * t@.len(), t@.len() as nat) + mulc(wrate(t@.len() as nat), s.body.el_end - s.body.el_start) + 24,
{
    proof {
        crate::check::lemma_subset_of(t@, *s);
    }
    let ghost x = sub_x(t@, skel_subset(*s));
    let (v, Ghost(c1)) = match &s.doctype {
        Some(d) => match &d.subset {
            Some(sub) => {
                proof {
                    assert(subset_ok(t@, d.subset, d.name_end as int, d.end as int));
                }
                declared_list(t, sub.items.as_slice(), sub.start, sub.end)
            },
            None => (Vec::new(), Ghost(0)),
        },
        None => (Vec::new(), Ghost(0)),
    };
    proof {
        assert(v@.len() <= t@.len());
        assert(wrange(v@, 0, v@.len() as int) <= 3 * t@.len());
        assert forall|n: Seq<u32>| #[trigger] crate::entdecl::in_list(t@, v@, n) == ge_declared_in(x, n) by {
            if v@.len() == 0 {
                lemma_empty_declares(n);
            }
        }
        assert(dn(t@, v@) =~= declared_names(x));
    }
    let (srt, Ghost(c2)) = if v.len() > 0 {
        sort_atts(t, v.as_slice(), 0, v.len())
    } else {
        (Vec::new(), Ghost(0))
    };
    proof {
        if v@.len() > 0 {
            crate::peids::lemma_sort_bound_mono(wrange(v@, 0, v@.len() as int), v@.len() as nat, 3 * t@.len(), t@.len() as nat);
        } else {
            assert(sorted_perm(t@, v@, srt@, 0, 0));
        }
        assert(spans_ok(t@, v@, 0, v@.len() as int));
    }
    let (r, Ghost(c3)) = crate::entwalk::names_walk(t, &s.body, t, v.as_slice(), srt.as_slice(), false, false);
    proof {
        assert(lkc(t@, v@, false, false) =~= declared_names(x));
        assert(lk(t@, v@, false) =~= declared_names(x));
        lemma_ein_element_in(declared_names(x));
        lemma_clog_mono(v@.len() as nat, t@.len() as nat);
        let d = s.body.el_end - s.body.el_start;
        assert(mulc(wrate(v@.len() as nat), d) <= mulc(wrate(t@.len() as nat), d)) by (nonlinear_arith)
            requires
                wrate(v@.len() as nat) <= wrate(t@.len() as nat),
                d >= 0,
                mulc(wrate(v@.len() as nat), d) == wrate(v@.len() as nat) * d,
                mulc(wrate(t@.len() as nat), d) == wrate(t@.len() as nat) * d,
        ;
    }
    (r, Ghost(c1 + c2 + c3 + 2))
}

} // verus!
