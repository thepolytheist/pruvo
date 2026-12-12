//! WFC Unique Att Spec over the skeleton (decision 0018, step 4): a walk over the document
//! element's events with a depth counter, checking at each tag that no two of its attributes have
//! the same name (`sortnames::distinct_names`), proven equal to `element::wfc_unique_att_spec` on
//! the element.
//!
//! The walk's invariant has the shape of `rec_element`'s: from the event at `k`, inside `n` open
//! elements, the element from `i` meets the constraint and ends at `e` exactly when `remu(n)`
//! spans `t[k..e]`, the rest of the innermost content (whose elements meet it), an end tag, and so
//! on out.

#[cfg(verus_only)]
use crate::atts::{
    Att, atts_tile, bd, lemma_att_at, lemma_tag_unique, lemma_unique_forms, names_distinct,
};
#[cfg(verus_only)]
use crate::element::Event;
use crate::element::Kind;
#[cfg(verus_only)]
use crate::element::{
    all_in_class, content_of, event_ok, lemma_content_cd, lemma_content_facts, lemma_content_item,
    lemma_content_x, lemma_element_like, starts_outside, tags_atts, tiles,
};
#[cfg(verus_only)]
use crate::lex::longest_run;
#[cfg(verus_only)]
use crate::seq::{lemma_cat_at, lemma_cat_sub, sub_lang};
use crate::skeleton::Body;
#[cfg(verus_only)]
use crate::skeleton::body_ok;
use crate::sortnames::distinct_names;
#[cfg(verus_only)]
use crate::sortnames::{clog, lemma_clog_mono, sort_bound, spans_ok, w1, wrange};
#[cfg(verus_only)]
use crate::tags::{cl_of, tag_parts};
#[cfg(verus_only)]
use crate::typematch::{
    lemma_ev_at, lemma_event_tag, lemma_first_tag, lemma_tiles_nonempty, tag_at,
};
#[cfg(verus_only)]
use pruvo_spec::chardata::{not_lt_amp, p_char_data};
#[cfg(verus_only)]
use pruvo_spec::common::p_s;
#[cfg(verus_only)]
use pruvo_spec::element::*;
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_spec::interp::content::{item_with, lemma_item_starts};
#[cfg(verus_only)]
use pruvo_spec::interp::element::lemma_unique_att_spec_fixpoint;
#[cfg(verus_only)]
use pruvo_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_spec::interp::grammar::lemma_cat_assoc;
#[cfg(verus_only)]
use pruvo_spec::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use pruvo_spec::names::{name_char, name_start_char, p_name_grammar};
use vstd::prelude::*;

verus! {

// --- The constraint's elements are elements -------------------------------------------------------

/// WFC Unique Att Spec on [39].
pub open spec fn uas() -> Lang {
    wfc_unique_att_spec()
}

/// [43] `content` with its elements in `uas`.
pub open spec fn cu() -> Lang {
    content_with(uas())
}

/// A run of `a` is a run of `b` when every piece of `a` is one of `b`.
proof fn lemma_star_sub(a: Lang, b: Lang, s: Seq<u32>)
    requires
        sub_lang(a, b),
        in_star(a, s),
    ensures
        in_star(b, s),
    decreases s.len(),
{
    if s.len() > 0 {
        let i = choose|i: int| 1 <= i <= s.len() && #[trigger] a(s.subrange(0, i)) && in_star(a, s.subrange(i, s.len() as int));
        lemma_star_sub(a, b, s.subrange(i, s.len() as int));
        assert(b(s.subrange(0, i)));
    }
}

/// Content keeps inclusion of its elements.
proof fn lemma_content_with_sub(e1: Lang, e2: Lang)
    requires
        sub_lang(e1, e2),
    ensures
        sub_lang(content_with(e1), content_with(e2)),
{
    let cd = opt(p_char_data());
    assert(sub_lang(item_with(e1), item_with(e2)));
    assert(sub_lang(cd, cd));
    lemma_cat_sub(item_with(e1), item_with(e2), cd, cd);
    assert forall|w: Seq<u32>| #[trigger] star(cat(item_with(e1), cd))(w) implies star(cat(item_with(e2), cd))(w) by {
        lemma_star_sub(cat(item_with(e1), cd), cat(item_with(e2), cd), w);
    }
    lemma_cat_sub(cd, cd, star(cat(item_with(e1), cd)), star(cat(item_with(e2), cd)));
}

/// A tag with unique attribute names is a tag.
pub proof fn lemma_unique_tags_sub()
    ensures
        sub_lang(stag_unique(), p_stag()),
        sub_lang(empty_elem_tag_unique(), p_empty_elem_tag()),
{
    lemma_unique_forms();
    crate::tags::lemma_tag_forms();
    let au = attributes_unique();
    let at = attributes();
    assert(sub_lang(au, at));
    let cl1 = seq![0x3Eu32];
    let cl2 = seq![0x2Fu32, 0x3Eu32];
    assert(sub_lang(crate::tags::close_of(cl1), crate::tags::close_of(cl1)));
    assert(sub_lang(crate::tags::close_of(cl2), crate::tags::close_of(cl2)));
    assert(sub_lang(p_name_grammar(), p_name_grammar()));
    assert(sub_lang(lit(str("<")), lit(str("<"))));
    lemma_cat_sub(au, at, crate::tags::close_of(cl1), crate::tags::close_of(cl1));
    lemma_cat_sub(p_name_grammar(), p_name_grammar(), cat(au, crate::tags::close_of(cl1)), cat(at, crate::tags::close_of(cl1)));
    lemma_cat_sub(
        lit(str("<")),
        lit(str("<")),
        cat(p_name_grammar(), cat(au, crate::tags::close_of(cl1))),
        cat(p_name_grammar(), cat(at, crate::tags::close_of(cl1))),
    );
    lemma_cat_sub(au, at, crate::tags::close_of(cl2), crate::tags::close_of(cl2));
    lemma_cat_sub(p_name_grammar(), p_name_grammar(), cat(au, crate::tags::close_of(cl2)), cat(at, crate::tags::close_of(cl2)));
    lemma_cat_sub(
        lit(str("<")),
        lit(str("<")),
        cat(p_name_grammar(), cat(au, crate::tags::close_of(cl2))),
        cat(p_name_grammar(), cat(at, crate::tags::close_of(cl2))),
    );
}

/// The constraint's elements nested `d` deep are elements nested `d` deep.
proof fn lemma_uas_at_sub(d: nat)
    ensures
        sub_lang(element_unique_at(d), element_at(d)),
    decreases d,
{
    if d > 0 {
        let e1 = element_unique_at((d - 1) as nat);
        let e2 = element_at((d - 1) as nat);
        lemma_uas_at_sub((d - 1) as nat);
        lemma_content_with_sub(e1, e2);
        lemma_unique_tags_sub();
        assert(sub_lang(p_etag(), p_etag()));
        lemma_cat_sub(content_with(e1), content_with(e2), p_etag(), p_etag());
        lemma_cat_sub(stag_unique(), p_stag(), cat(content_with(e1), p_etag()), cat(content_with(e2), p_etag()));
        assert forall|w: Seq<u32>| #[trigger] element_unique_at(d)(w) implies element_at(d)(w) by {
            assert(element_unique_with(e1)(w));
        }
    }
}

/// The constraint's elements are [39] elements.
pub proof fn lemma_uas_sub()
    ensures
        sub_lang(uas(), p_element()),
{
    assert forall|w: Seq<u32>| #[trigger] uas()(w) implies p_element()(w) by {
        let d = choose|d: nat| #[trigger] element_unique_at(d)(w);
        lemma_uas_at_sub(d);
        assert(element_at(d)(w));
    }
}

// --- What is left inside open elements --------------------------------------------------------------

/// Inside `n` open elements, what is left of the outermost element: the rest of the innermost
/// content (whose elements meet the constraint), its end tag, and so on out. Nothing is left at
/// depth 0.
pub open spec fn remu(n: nat) -> Lang
    decreases n,
{
    if n == 0 {
        |s: Seq<u32>| s.len() == 0
    } else {
        cat(cu(), cat(p_etag(), remu((n - 1) as nat)))
    }
}

/// After the innermost content: its end tag, then what is left further out.
pub open spec fn xu(n: nat) -> Lang {
    cat(p_etag(), remu((n - 1) as nat))
}

/// The facts the steps share, as in `typematch::lemma_m_facts`.
pub proof fn lemma_u_facts(n: nat)
    requires
        n > 0,
    ensures
        cu() == content_of(p_char_data(), item_with(uas())),
        remu(n) == cat(content_of(p_char_data(), item_with(uas())), xu(n)),
        all_in_class(p_char_data(), not_lt_amp()),
        starts_outside(item_with(uas()), not_lt_amp()),
        starts_outside(xu(n), not_lt_amp()),
        forall|w: Seq<u32>| #[trigger] xu(n)(w) ==> w.len() >= 2 && w[0] == 0x3C && w[1] == 0x2F,
        forall|w: Seq<u32>| #[trigger] uas()(w) ==> w.len() >= 2 && w[0] == 0x3C && name_start_char()(w[1]),
{
    lemma_content_facts();
    lemma_element_like();
    lemma_uas_sub();
    assert forall|w: Seq<u32>| #[trigger] xu(n)(w) implies w.len() >= 2 && w[0] == 0x3C && w[1] == 0x2F by {
        let l = w.len() as int;
        assert(w.subrange(0, l) =~= w);
        let q = lemma_mid(p_etag(), remu((n - 1) as nat), w, 0, l);
        crate::element::lemma_etag_starts(w.subrange(0, q));
        assert(w.subrange(0, q)[0] == w[0] && w.subrange(0, q)[1] == w[1]);
    }
    assert forall|w: Seq<u32>| #[trigger] item_with(uas())(w) implies w.len() >= 1 && !not_lt_amp()(w[0]) by {
        lemma_item_starts(w);
        if uas()(w) {
            assert(p_element()(w));
        }
    }
}

/// Nothing is left inside an open element in the empty string.
pub proof fn lemma_remu_empty(n: nat, w: Seq<u32>)
    requires
        w.len() == 0,
    ensures
        remu(n)(w) == (n == 0),
{
    if n > 0 && remu(n)(w) {
        lemma_u_facts(n);
        let q = lemma_mid(cu(), xu(n), w, 0, 0);
        assert(w.subrange(0, 0) =~= w.subrange(q, 0));
    }
}

/// From `k`, inside `n` open elements, what is left is read up to `k2`, inside `n2`, when `c`
/// holds; when it does not, nothing is left from `k`.
pub open spec fn u_step(t: Seq<u32>, k: int, n: nat, c: bool, k2: int, n2: nat) -> bool {
    forall|e: int| k <= e <= t.len() ==> #[trigger] remu(n)(t.subrange(k, e)) == (c && k2 <= e && remu(n2)(t.subrange(k2, e)))
}

/// Character data from `k` to the end `m` of the run of `[^<&]`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_u_cd(t: Seq<u32>, k: int, m: int, n: nat)
    requires
        n > 0,
        0 <= k < m <= t.len(),
        longest_run(not_lt_amp(), t, k, m),
        p_char_data()(t.subrange(k, m)),
    ensures
        u_step(t, k, n, true, m, n),
{
    lemma_u_facts(n);
    let cd = p_char_data();
    let it = item_with(uas());
    let x = xu(n);
    assert forall|e: int| k <= e <= t.len() implies #[trigger] remu(n)(t.subrange(k, e)) == (true && m <= e && remu(n)(t.subrange(m, e))) by {
        let z = t.subrange(k, e);
        if e < m {
            if remu(n)(z) {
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

/// An item from `k` that is the only one there, ending only at `p`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_u_item(t: Seq<u32>, k: int, p: int, n: nat)
    requires
        n > 0,
        0 <= k < p <= t.len(),
        k + 1 < t.len(),
        !not_lt_amp()(t[k]),
        t[k] == 0x3C ==> t[k + 1] != 0x2F,
        forall|x: int| k <= x <= t.len() ==> #[trigger] item_with(uas())(t.subrange(k, x)) == (x == p),
    ensures
        u_step(t, k, n, true, p, n),
{
    lemma_u_facts(n);
    let cd = p_char_data();
    let it = item_with(uas());
    let x = xu(n);
    assert forall|e: int| k <= e <= t.len() implies #[trigger] remu(n)(t.subrange(k, e)) == (true && p <= e && remu(n)(t.subrange(p, e))) by {
        let z = t.subrange(k, e);
        if e == k {
            lemma_remu_empty(n, z);
        } else {
            assert(z[0] == t[k]);
            lemma_content_item(cd, it, x, not_lt_amp(), z);
            if x(z) {
                assert(z[1] == t[k + 1]);
            }
            assert forall|p2: int| 1 <= p2 <= z.len() implies #[trigger] it(z.subrange(0, p2)) == (k + p2 == p) by {
                assert(z.subrange(0, p2) =~= t.subrange(k, k + p2));
            }
            if p <= e && remu(n)(t.subrange(p, e)) {
                let p2 = p - k;
                assert(z.subrange(p2, z.len() as int) =~= t.subrange(p, e));
                assert(it(z.subrange(0, p2)));
            }
            if remu(n)(z) && !x(z) {
                let p2 = choose|p2: int| 1 <= p2 <= z.len() && #[trigger] it(z.subrange(0, p2)) && cat(content_of(cd, it), x)(z.subrange(p2, z.len() as int));
                assert(z.subrange(p2, z.len() as int) =~= t.subrange(k + p2, e));
            }
        }
    }
}

/// An end tag from `k` to `p`: what is left goes on from `p` one element further out.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_u_etag(t: Seq<u32>, k: int, p: int, n: nat)
    requires
        n > 0,
        0 <= k < p <= t.len(),
        p_etag()(t.subrange(k, p)),
        forall|x: int| k <= x <= t.len() && #[trigger] p_etag()(t.subrange(k, x)) ==> x == p,
    ensures
        u_step(t, k, n, true, p, (n - 1) as nat),
{
    lemma_u_facts(n);
    crate::element::lemma_etag_starts(t.subrange(k, p));
    assert(t.subrange(k, p)[0] == t[k] && t.subrange(k, p)[1] == t[k + 1]);
    let cd = p_char_data();
    let it = item_with(uas());
    let x = xu(n);
    let r = remu((n - 1) as nat);
    assert forall|e: int| k <= e <= t.len() implies #[trigger] remu(n)(t.subrange(k, e)) == (true && p <= e && r(t.subrange(p, e))) by {
        let z = t.subrange(k, e);
        if e == k {
            lemma_remu_empty(n, z);
        } else {
            assert(z[0] == t[k]);
            assert forall|p2: int| 1 <= p2 <= z.len() implies !#[trigger] it(z.subrange(0, p2)) by {
                let w = z.subrange(0, p2);
                lemma_item_starts(w);
                if it(w) {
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
/// its attribute names are distinct, and an empty-element tag is the whole element; after a start
/// tag come content and an end tag.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_uas_tag(t: Seq<u32>, k: int, j: int, ne: int, empty: bool, v: Seq<Att>, lo: int, hi: int)
    requires
        tag_at(t, k, j, ne, empty),
        tag_parts(t, k, ne, v, lo, hi, cl_of(empty), j),
    ensures
        forall|e: int| k <= e <= t.len() ==> #[trigger] uas()(t.subrange(k, e)) == (names_distinct(t, v, lo, hi) && if empty {
            e == j
        } else {
            j <= e && cat(cu(), p_etag())(t.subrange(j, e))
        }),
{
    lemma_unique_forms();
    crate::tags::lemma_tag_forms();
    lemma_unique_tags_sub();
    lemma_tag_unique(t, k, ne, v, lo, hi, cl_of(empty), j);
    let nd = names_distinct(t, v, lo, hi);
    let rest = cat(cu(), p_etag());
    if empty {
        assert(empty_elem_tag_unique()(t.subrange(k, j)) == nd);
    } else {
        assert(stag_unique()(t.subrange(k, j)) == nd);
    }
    assert forall|e: int| k <= e <= t.len() implies #[trigger] uas()(t.subrange(k, e)) == (nd && if empty {
        e == j
    } else {
        j <= e && rest(t.subrange(j, e))
    }) by {
        let w = t.subrange(k, e);
        lemma_unique_att_spec_fixpoint(w);
        if empty_elem_tag_unique()(w) {
            assert(p_empty_elem_tag()(w));
        }
        if cat(stag_unique(), rest)(w) {
            let q = lemma_mid(stag_unique(), rest, t, k, e);
            assert(p_stag()(t.subrange(k, q)));
        }
        if nd && !empty && j <= e && rest(t.subrange(j, e)) {
            lemma_cat_at(stag_unique(), rest, t, k, j, e);
        }
    }
}

/// The items from `k`, where a tag was found, are the constraint's elements there.
proof fn lemma_items_at_tag(t: Seq<u32>, k: int, j: int, ne: int, empty: bool, x: int)
    requires
        tag_at(t, k, j, ne, empty),
        k <= x <= t.len(),
    ensures
        item_with(uas())(t.subrange(k, x)) == uas()(t.subrange(k, x)),
        t[k] == 0x3C,
        name_start_char()(t[k + 1]),
{
    let w = t.subrange(k, x);
    lemma_name_grammar(t.subrange(k + 1, ne));
    assert(t.subrange(k + 1, ne)[0] == t[k + 1]);
    reveal_strlit("<");
    assert(str("<") =~= seq![0x3Cu32]);
    if empty {
        crate::seq::lemma_lit_char(str("<"), cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>"))))), t, k, j, 0);
    } else {
        crate::seq::lemma_lit_char(str("<"), cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))), t, k, j, 0);
    }
    lemma_item_starts(w);
    if w.len() >= 2 {
        assert(w[0] == t[k] && w[1] == t[k + 1]);
    } else if w.len() == 1 {
        assert(w[0] == t[k]);
    }
}

/// A tag inside `n` open elements from `k` to `j`, with its attributes `v[lo..hi]`: when their
/// names are distinct, an empty-element tag is an item, and a start tag opens one more element;
/// otherwise nothing is left.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_u_tag(t: Seq<u32>, k: int, j: int, ne: int, empty: bool, n: nat, v: Seq<Att>, lo: int, hi: int)
    requires
        n > 0,
        tag_at(t, k, j, ne, empty),
        tag_parts(t, k, ne, v, lo, hi, cl_of(empty), j),
    ensures
        u_step(t, k, n, names_distinct(t, v, lo, hi), j, if empty { n } else { n + 1 }),
{
    hide(tag_parts);
    hide(names_distinct);
    lemma_u_facts(n);
    lemma_uas_tag(t, k, j, ne, empty, v, lo, hi);
    let nd = names_distinct(t, v, lo, hi);
    let cd = p_char_data();
    let it = item_with(uas());
    let x = xu(n);
    let et = p_etag();
    let n2: nat = if empty { n } else { n + 1 };
    assert(remu(n + 1) == cat(cu(), cat(et, remu(n))));
    assert forall|e: int| k <= e <= t.len() implies #[trigger] remu(n)(t.subrange(k, e)) == (nd && j <= e && remu(n2)(t.subrange(j, e))) by {
        let z = t.subrange(k, e);
        lemma_items_at_tag(t, k, j, ne, empty, e);
        if e == k {
            lemma_remu_empty(n, z);
        } else {
            assert(z[0] == t[k]);
            lemma_content_item(cd, it, x, not_lt_amp(), z);
            if x(z) {
                assert(z[1] == t[k + 1]);
            }
            assert forall|p2: int| 1 <= p2 <= z.len() implies #[trigger] it(z.subrange(0, p2)) == uas()(t.subrange(k, k + p2)) by {
                assert(z.subrange(0, p2) =~= t.subrange(k, k + p2));
                lemma_items_at_tag(t, k, j, ne, empty, k + p2);
            }
            if remu(n)(z) && !x(z) {
                let p2 = choose|p2: int| 1 <= p2 <= z.len() && #[trigger] it(z.subrange(0, p2)) && cat(content_of(cd, it), x)(z.subrange(p2, z.len() as int));
                let q = k + p2;
                assert(z.subrange(p2, z.len() as int) =~= t.subrange(q, e));
                if !empty {
                    lemma_cat_at(cat(cu(), et), remu(n), t, j, q, e);
                    lemma_cat_assoc(cu(), et, remu(n), t.subrange(j, e));
                }
            }
            if nd && j <= e {
                if empty && remu(n)(t.subrange(j, e)) {
                    assert(z.subrange(j - k, z.len() as int) =~= t.subrange(j, e));
                    assert(it(z.subrange(0, j - k)));
                }
                if !empty && remu(n + 1)(t.subrange(j, e)) {
                    lemma_cat_assoc(cu(), et, remu(n), t.subrange(j, e));
                    let q = lemma_mid(cat(cu(), et), remu(n), t, j, e);
                    assert(uas()(t.subrange(k, q)));
                    assert(z.subrange(q - k, z.len() as int) =~= t.subrange(q, e));
                    assert(it(z.subrange(0, q - k)));
                }
            }
        }
    }
}

/// The element from `i`, where its first tag was found with its attributes `v[lo..hi]`: it meets
/// the constraint and ends at `e` exactly when their names are distinct and what is left inside it
/// spans `t[j..e]`.
pub proof fn lemma_u_root(t: Seq<u32>, i: int, j: int, ne: int, empty: bool, v: Seq<Att>, lo: int, hi: int)
    requires
        tag_at(t, i, j, ne, empty),
        tag_parts(t, i, ne, v, lo, hi, cl_of(empty), j),
    ensures
        at_u(t, i, names_distinct(t, v, lo, hi), j, if empty { 0 } else { 1 }),
{
    lemma_uas_tag(t, i, j, ne, empty, v, lo, hi);
    let et = p_etag();
    let r0 = remu(0);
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
    assert(remu(1) == cat(cu(), cat(et, r0)));
    let n0: nat = if empty { 0 } else { 1 };
    assert forall|e: int| i <= e <= t.len() implies #[trigger] uas()(t.subrange(i, e)) == (names_distinct(t, v, lo, hi) && j
        <= e && remu(n0)(t.subrange(j, e))) by {
        if empty && j <= e {
            assert(r0(t.subrange(j, e)) == (e == j));
        }
    }
}

// --- The walk -------------------------------------------------------------------------------------

/// The element from `i`, read up to `k`, inside `n` open elements: it meets the constraint and
/// ends at `e` exactly when `c` holds and what is left spans `t[k..e]`.
pub open spec fn at_u(t: Seq<u32>, i: int, c: bool, k: int, n: nat) -> bool {
    forall|e: int| i <= e <= t.len() ==> #[trigger] uas()(t.subrange(i, e)) == (c && k <= e && remu(n)(t.subrange(k, e)))
}

/// The depth after the event `ev`, inside `n`: a start tag opens an element, an end tag closes one.
pub open spec fn next_n(ev: Event, n: nat) -> nat {
    match ev.kind {
        Kind::STag => n + 1,
        Kind::ETag => (n - 1) as nat,
        _ => n,
    }
}

/// Whether the event is a start tag or an empty-element tag.
pub open spec fn is_tag(ev: Event) -> bool {
    ev.kind == Kind::STag || ev.kind == Kind::EmptyTag
}

/// What the event `ev` asks of the element: distinct attribute names for a tag, nothing otherwise.
pub open spec fn ev_ok(t: Seq<u32>, v: Seq<Att>, ev: Event) -> bool {
    is_tag(ev) ==> names_distinct(t, v, ev.att_lo as int, ev.att_hi as int)
}

/// A reference, CDATA section, PI or comment: the only item there, ending at its end.
proof fn lemma_event_leaf(t: Seq<u32>, ev: Event)
    requires
        event_ok(t, ev),
        ev.kind == Kind::Ref || ev.kind == Kind::CData || ev.kind == Kind::PI || ev.kind == Kind::Comment,
    ensures
        ev.start + 1 < t.len(),
        !not_lt_amp()(t[ev.start as int]),
        t[ev.start as int] == 0x3C ==> t[ev.start + 1] != 0x2F,
        forall|x: int| ev.start <= x <= t.len() ==> #[trigger] item_with(uas())(t.subrange(ev.start as int, x)) == (x
            == ev.end),
{
    let k = ev.start as int;
    let p = ev.end as int;
    lemma_uas_sub();
    lemma_element_like();
    lemma_item_starts(t.subrange(k, p));
    assert(t.subrange(k, p)[0] == t[k]);
    assert(t.subrange(k, p)[1] == t[k + 1]);
    assert forall|x: int| k <= x <= t.len() implies #[trigger] item_with(uas())(t.subrange(k, x)) == (x == p) by {
        let w = t.subrange(k, x);
        lemma_item_starts(w);
        if w.len() >= 1 {
            assert(w[0] == t[k]);
        }
        if w.len() >= 2 {
            assert(w[1] == t[k + 1]);
        }
        if uas()(w) {
            assert(p_element()(w));
        }
    }
}

/// One event of the walk, inside at least one open element: the state goes on from its end, under
/// what the event asks.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_walk_step(t: Seq<u32>, i: int, ev: Event, n: nat, v: Seq<Att>)
    requires
        0 <= i <= ev.start,
        event_ok(t, ev),
        at_u(t, i, true, ev.start as int, n),
        n > 0,
        is_tag(ev) ==> tag_parts(t, ev.start as int, ev.name_end as int, v, ev.att_lo as int, ev.att_hi as int, cl_of(ev.kind == Kind::EmptyTag), ev.end as int),
    ensures
        at_u(t, i, ev_ok(t, v, ev), ev.end as int, next_n(ev, n)),
{
    let k = ev.start as int;
    let p = ev.end as int;
    match ev.kind {
        Kind::CharData => {
            lemma_u_cd(t, k, p, n);
        },
        Kind::STag => {
            lemma_event_tag(t, ev);
            lemma_u_tag(t, k, p, ev.name_end as int, false, n, v, ev.att_lo as int, ev.att_hi as int);
        },
        Kind::EmptyTag => {
            lemma_event_tag(t, ev);
            lemma_u_tag(t, k, p, ev.name_end as int, true, n, v, ev.att_lo as int, ev.att_hi as int);
        },
        Kind::ETag => {
            lemma_u_etag(t, k, p, n);
        },
        _ => {
            lemma_event_leaf(t, ev);
            lemma_u_item(t, k, p, n);
        },
    }
    let c = ev_ok(t, v, ev);
    let n2 = next_n(ev, n);
    assert(u_step(t, k, n, c, p, n2));
    assert forall|e: int| i <= e <= t.len() implies #[trigger] uas()(t.subrange(i, e)) == (c && p <= e && remu(n2)(
        t.subrange(p, e),
    )) by {
        if k <= e {
            assert(remu(n)(t.subrange(k, e)) == (c && p <= e && remu(n2)(t.subrange(p, e))));
        }
    }
}

/// Outside all open elements with text left to read, the element does not meet the constraint.
proof fn lemma_walk_out(t: Seq<u32>, i: int, k: int, j: int)
    requires
        at_u(t, i, true, k, 0),
        0 <= i <= k < j <= t.len(),
    ensures
        !uas()(t.subrange(i, j)),
{
    assert(!remu(0)(t.subrange(k, j)));
}

/// At the end of the events, the element meets the constraint exactly when no element is open.
proof fn lemma_walk_end(t: Seq<u32>, i: int, j: int, n: nat)
    requires
        at_u(t, i, true, j, n),
        0 <= i <= j <= t.len(),
    ensures
        uas()(t.subrange(i, j)) == (n == 0),
{
    lemma_remu_empty(n, t.subrange(j, j));
}

/// A tag whose attribute names repeat: the element does not meet the constraint.
proof fn lemma_walk_fail(t: Seq<u32>, i: int, k: int, n: nat, j: int)
    requires
        at_u(t, i, false, k, n),
        0 <= i <= j <= t.len(),
    ensures
        !uas()(t.subrange(i, j)),
{
}

/// The tag `q` among the events has its parts.
proof fn lemma_ev_parts(t: Seq<u32>, evs: Seq<Event>, v: Seq<Att>, q: int)
    requires
        tags_atts(t, evs, v),
        0 <= q < evs.len(),
        is_tag(evs[q]),
    ensures
        tag_parts(t, evs[q].start as int, evs[q].name_end as int, v, evs[q].att_lo as int, evs[q].att_hi as int, cl_of(evs[q].kind == Kind::EmptyTag), evs[q].end as int),
{
}

// --- Cost -----------------------------------------------------------------------------------------

/// The steps per character of the walk: the merge sort's depth, `clog` of the text's length, sets
/// it.
pub open spec fn ua_rate(len: nat) -> nat {
    60 * clog(len) + 110
}

/// The attributes `v[lo..x]` from `m` weigh at most three times the text they cover, and there are
/// no more of them than characters.
proof fn lemma_att_weight(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x <= hi,
    ensures
        m <= bd(v, lo, m, x),
        wrange(v, lo, x) + (x - lo) <= 3 * (bd(v, lo, m, x) - m),
        x - lo <= bd(v, lo, m, x) - m,
    decreases x - lo,
{
    if x > lo {
        lemma_att_weight(t, v, lo, hi, m, x - 1);
        lemma_att_at(t, v, lo, hi, m, x - 1);
        assert(wrange(v, lo, x) == wrange(v, lo, x - 1) + w1(v, x - 1));
    }
}

/// The attributes of a tag have their names in the text.
proof fn lemma_spans(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int)
    requires
        atts_tile(t, v, lo, hi, m),
    ensures
        spans_ok(t, v, lo, hi),
{
    assert forall|x: int| lo <= x < hi implies (#[trigger] v[x]).start <= v[x].name_end <= t.len() by {
        lemma_att_at(t, v, lo, hi, m, x);
    }
}

/// A tag's check of its names, and a step of the walk, fit the walk's rate per character of the
/// tag.
proof fn lemma_tag_cost(t: Seq<u32>, k: int, ne: int, v: Seq<Att>, lo: int, hi: int, cl: Seq<u32>, j: int, c: nat)
    requires
        tag_parts(t, k, ne, v, lo, hi, cl, j),
        c <= sort_bound(wrange(v, lo, hi), (hi - lo) as nat) + wrange(v, lo, hi) + 2 * (hi - lo) + 2,
    ensures
        c + 10 <= mulc(ua_rate(t.len()), j - k),
{
    lemma_att_weight(t, v, lo, hi, ne, hi);
    let w = wrange(v, lo, hi);
    let mm = (hi - lo) as nat;
    let d = j - k;
    let l = clog(t.len());
    assert(d >= 1);
    assert(mm <= t.len());
    lemma_clog_mono(mm, t.len());
    let cm = clog(mm);
    assert(w + mm <= 3 * d);
    assert((w + mm) * (cm + 1) <= (3 * d) * (l + 1)) by (nonlinear_arith)
        requires
            w + mm <= 3 * d,
            cm <= l,
            d >= 1,
    ;
    assert(mulc(ua_rate(t.len()), d) == 60 * d * l + 110 * d) by (nonlinear_arith)
        requires
            ua_rate(t.len()) == 60 * l + 110,
    ;
    assert(20 * ((w + mm) * (cm + 1)) <= 60 * d * l + 60 * d) by (nonlinear_arith)
        requires
            (w + mm) * (cm + 1) <= (3 * d) * (l + 1),
    ;
    assert(sort_bound(w, mm) == 20 * ((w + mm) * (cm + 1)) + 24 * mm + 1) by (nonlinear_arith)
        requires
            sort_bound(w, mm) == 20 * (w + mm) * (cm + 1) + 24 * mm + 1,
    ;
}

/// `a` steps for each of `d` characters.
pub open spec fn mulc(a: nat, d: int) -> int {
    a * d
}

/// Adding a step's cost to the walk's: when the step costs `c` within `a` per character from `k`
/// to `p`, the walk's cost within `a` per character from `i` to `k` grows to within `a` per
/// character from `i` to `p`.
proof fn lemma_rate_add(a: nat, i: int, k: int, p: int, cost: nat, c: nat)
    requires
        i <= k < p,
        a >= 10,
        cost == 0 || cost <= mulc(a, k - i),
        c == 0 || c <= mulc(a, p - k),
    ensures
        cost + c <= mulc(a, p - i),
        cost + 10 <= mulc(a, p - i),
        mulc(a, k - i) <= mulc(a, p - i),
{
    assert(a * (k - i) + a * (p - k) == a * (p - i)) by (nonlinear_arith);
    assert(a * (k - i) >= 0) by (nonlinear_arith)
        requires
            k >= i,
    ;
    assert(a <= a * (p - k)) by (nonlinear_arith)
        requires
            k < p,
    ;
}

/// WFC Unique Att Spec on the document element of `b`, read off its events: each tag's attribute
/// names are sorted and compared (`distinct_names`), and a depth counter follows the nesting. At
/// most `ua_rate(len)` steps per character of the element, plus 21.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub fn unique_att(t: &[u32], b: &Body) -> (r: (bool, Ghost<nat>))
    requires
        body_ok(t@, *b),
    ensures
        r.0 == uas()(t@.subrange(b.el_start as int, b.el_end as int)),
        r.1@ <= mulc(ua_rate(t@.len()), b.el_end - b.el_start) + 21,
{
    hide(mulc);
    hide(at_u);
    hide(tiles);
    hide(event_ok);
    hide(uas);
    hide(tags_atts);
    hide(tag_parts);
    hide(names_distinct);
    hide(sort_bound);
    hide(wrange);
    let ghost i = b.el_start;
    let ghost j = b.el_end;
    let ghost a = ua_rate(t@.len());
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
    }
    let (d0, Ghost(c0)) = distinct_names(t, atts, e0.att_lo, e0.att_hi);
    proof {
        lemma_tag_cost(t@, e0.start as int, e0.name_end as int, b.atts@, e0.att_lo as int, e0.att_hi as int, cl_of(e0.kind == Kind::EmptyTag), e0.end as int, c0);
        lemma_event_tag(t@, e0);
        lemma_u_root(t@, i as int, e0.end as int, e0.name_end as int, e0.kind == Kind::EmptyTag, b.atts@, e0.att_lo as int, e0.att_hi as int);
    }
    proof {
        if e0.end < j {
            lemma_rate_add(a, i as int, e0.end as int, j as int, (c0 + 10) as nat, 0);
        }
    }
    if !d0 {
        proof {
            lemma_walk_fail(t@, i as int, e0.end as int, if e0.kind == Kind::EmptyTag { 0 } else { 1 }, j as int);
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
            a == ua_rate(t@.len()),
            tiles(t@, evs@, i as int, j as int),
            tags_atts(t@, evs@, atts@),
            1 <= q <= n,
            depth <= q,
            k == evs@[q - 1].end,
            i < k <= j,
            at_u(t@, i as int, true, k as int, depth as nat),
            cost <= mulc(a, k - i),
        decreases n - q,
    {
        proof {
            lemma_ev_at(t@, evs@, i as int, j as int, (q - 1) as int);
        }
        if q == n {
            proof {
                lemma_walk_end(t@, i as int, j as int, depth as nat);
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
                lemma_walk_out(t@, i as int, k as int, j as int);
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
                }
                let (d, Ghost(cd)) = distinct_names(t, atts, ev.att_lo, ev.att_hi);
                proof {
                    lemma_tag_cost(t@, ev.start as int, ev.name_end as int, atts@, ev.att_lo as int, ev.att_hi as int, cl_of(ev.kind == Kind::EmptyTag), ev.end as int, cd);
                    lemma_walk_step(t@, i as int, ev, depth as nat, atts@);
                    lemma_rate_add(a, i as int, k as int, ev.end as int, cost, cd + 10);
                }
                if !d {
                    proof {
                        lemma_walk_fail(t@, i as int, ev.end as int, next_n(ev, depth as nat), j as int);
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
                    lemma_walk_step(t@, i as int, ev, depth as nat, atts@);
                    c1 = 10;
                    lemma_rate_add(a, i as int, k as int, ev.end as int, cost, 0);
                }
                depth -= 1;
            },
            _ => {
                proof {
                    lemma_walk_step(t@, i as int, ev, depth as nat, atts@);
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

} // verus!
