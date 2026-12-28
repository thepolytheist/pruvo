//! Elements for the recognize stage (decision 0018, step 3b): [39] `element` and [43] `content`,
//! recognized with a depth counter in a loop instead of recursion (decision 0018, section 2).
//!
//! The loop's invariant says what is left to read: inside `n` open elements, the rest of an
//! element from `i` is `rem(n)`, the rest of the innermost content, its end tag, and so on out.
//! An element from `i` ends at `e` exactly when `rem(n)` spans the scan's position to `e`.

use crate::atts::Att;
use crate::lex::rec_name;
#[cfg(verus_only)]
use crate::lex::{cost_ok, longest_run, one_end};
use crate::lex::{rec_cd_sect, rec_char_data, rec_comment, rec_pi, rec_reference};
#[cfg(verus_only)]
use crate::tags::{cl_of, lemma_tile_grow, tag_parts};
#[cfg(verus_only)]
use crate::tags::{closer, lemma_tag_at, lemma_tag_forms, tag_found, tag_of, tail_of};
use crate::tags::{rec_etag, rec_tag};
#[cfg(verus_only)]
use pruvo_xml_spec::cdata::p_cd_sect;
#[cfg(verus_only)]
use pruvo_xml_spec::chardata::{not_lt_amp, p_char_data};
#[cfg(verus_only)]
use pruvo_xml_spec::comment::p_comment;
#[cfg(verus_only)]
use pruvo_xml_spec::element::{
    content_with, element_at, element_with, p_content, p_element, p_etag,
};
#[cfg(verus_only)]
use pruvo_xml_spec::element::{p_empty_elem_tag, p_stag};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::chars::is_char;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::{
    elem_like, item_with, lemma_char_data_run, lemma_element_at_det, lemma_item_starts,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::element::lemma_element_fixpoint;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_cat_assoc;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_cat_lit_left;
use pruvo_xml_spec::interp::names::is_name_start_char;
#[cfg(verus_only)]
use pruvo_xml_spec::names::name_start_char;
#[cfg(verus_only)]
use pruvo_xml_spec::names::{name_char, p_name_grammar};
#[cfg(verus_only)]
use pruvo_xml_spec::pi::p_pi;
#[cfg(verus_only)]
use pruvo_xml_spec::references::p_reference;
use vstd::prelude::*;

verus! {

// --- Content, in general ------------------------------------------------------------------------

/// `CharData? (item CharData?)*`, the shape of [43] `content`, over a character-data language `cd`
/// and an item language `it`.
pub open spec fn content_of(cd: Lang, it: Lang) -> Lang {
    cat(opt(cd), star(cat(it, opt(cd))))
}

/// Every string of `l` is non-empty and starts outside the class `c`.
pub open spec fn starts_outside(l: Lang, c: spec_fn(u32) -> bool) -> bool {
    forall|w: Seq<u32>| #[trigger] l(w) ==> w.len() >= 1 && !c(w[0])
}

/// Every string of `l` is a run of characters in `c`.
pub open spec fn all_in_class(l: Lang, c: spec_fn(u32) -> bool) -> bool {
    forall|w: Seq<u32>, q: int| #![trigger l(w), w[q]] l(w) && 0 <= q < w.len() ==> c(w[q])
}

/// `s = s[0..p] + s[p..]`, for the solver.
proof fn lemma_split(s: Seq<u32>, p: int)
    requires
        0 <= p <= s.len(),
    ensures
        s.subrange(0, p) + s.subrange(p, s.len() as int) == s,
{
    assert(s.subrange(0, p) + s.subrange(p, s.len() as int) =~= s);
}

/// Content followed by `x`, from a position that does not start character data: either `x`
/// right away, or an item and then content followed by `x` again.
pub proof fn lemma_content_item(cd: Lang, it: Lang, x: Lang, c: spec_fn(u32) -> bool, z: Seq<u32>)
    requires
        all_in_class(cd, c),
        starts_outside(it, c),
        z.len() >= 1,
        !c(z[0]),
    ensures
        cat(content_of(cd, it), x)(z) == (x(z) || exists|p: int|
            1 <= p <= z.len() && #[trigger] it(z.subrange(0, p)) && cat(content_of(cd, it), x)(
                z.subrange(p, z.len() as int),
            )),
{
    let cc = content_of(cd, it);
    let pc = cat(it, opt(cd));
    assert(z.subrange(0, z.len() as int) =~= z);
    if cat(cc, x)(z) {
        let q = lemma_mid(cc, x, z, 0, z.len() as int);
        let d = lemma_mid(opt(cd), star(pc), z, 0, q);
        if d > 0 {
            assert(cd(z.subrange(0, d)));
            assert(z.subrange(0, d)[0] == z[0]);
        }
        assert(z.subrange(0, q) =~= z.subrange(d, q));
        if q == 0 {
            assert(z.subrange(q, z.len() as int) =~= z);
        } else {
            let u = z.subrange(0, q);
            let p1 = choose|p1: int| 1 <= p1 <= u.len() && #[trigger] pc(u.subrange(0, p1)) && in_star(pc, u.subrange(p1, u.len() as int));
            assert(u.subrange(0, p1) =~= z.subrange(0, p1));
            assert(u.subrange(p1, u.len() as int) =~= z.subrange(p1, q));
            let pw = lemma_mid(it, opt(cd), z, 0, p1);
            assert(starts_outside(it, c));
            assert(z.subrange(0, pw).len() >= 1);
            // The rest after the item: content from `pw`, then `x`.
            let r = z.subrange(pw, z.len() as int);
            assert(r.subrange(0, q - pw) =~= z.subrange(pw, q));
            assert(r.subrange(q - pw, r.len() as int) =~= z.subrange(q, z.len() as int));
            let rc = z.subrange(pw, q);
            assert(rc.subrange(0, p1 - pw) =~= z.subrange(pw, p1));
            assert(rc.subrange(p1 - pw, rc.len() as int) =~= z.subrange(p1, q));
            assert(cc(rc));
            assert(cat(cc, x)(r));
            assert(it(z.subrange(0, pw)) && cat(cc, x)(z.subrange(pw, z.len() as int)));
        }
    }
    if x(z) {
        let e = z.subrange(0, 0);
        assert(opt(cd)(e));
        assert(in_star(pc, e));
        assert(e.subrange(0, 0) =~= e && e.subrange(0, e.len() as int) =~= e);
        assert(cc(e));
        assert(z.subrange(0, 0) =~= e);
        assert(z.subrange(0, z.len() as int) =~= z);
    }
    if exists|p: int| 1 <= p <= z.len() && #[trigger] it(z.subrange(0, p)) && cat(cc, x)(z.subrange(p, z.len() as int)) {
        let p = choose|p: int| 1 <= p <= z.len() && #[trigger] it(z.subrange(0, p)) && cat(cc, x)(z.subrange(p, z.len() as int));
        let r = z.subrange(p, z.len() as int);
        let q2 = lemma_mid(cc, x, z, p, z.len() as int);
        let d2 = lemma_mid(opt(cd), star(pc), z, p, q2);
        // The item and the character data after it make one piece.
        let w = z.subrange(0, d2);
        assert(w.subrange(0, p) =~= z.subrange(0, p));
        assert(w.subrange(p, w.len() as int) =~= z.subrange(p, d2));
        assert(pc(w));
        let s = z.subrange(0, q2);
        assert(s.subrange(0, d2) =~= w);
        assert(s.subrange(d2, s.len() as int) =~= z.subrange(d2, q2));
        assert(in_star(pc, s));
        let e = s.subrange(0, 0);
        assert(opt(cd)(e));
        assert(s.subrange(0, s.len() as int) =~= s);
        assert(cc(s));
        assert(cat(cc, x)(z));
    }
}

/// Content followed by `x`, from a position that starts a run of `c` ending at `m > 0`: the
/// character data is that whole run, and content followed by `x` comes after it.
pub proof fn lemma_content_cd(cd: Lang, it: Lang, x: Lang, c: spec_fn(u32) -> bool, z: Seq<u32>, m: int)
    requires
        all_in_class(cd, c),
        starts_outside(it, c),
        starts_outside(x, c),
        0 < m <= z.len(),
        forall|q: int| 0 <= q < m ==> c(#[trigger] z[q]),
        m < z.len() ==> !c(z[m]),
    ensures
        cat(content_of(cd, it), x)(z) == (cd(z.subrange(0, m)) && cat(content_of(cd, it), x)(
            z.subrange(m, z.len() as int),
        )),
{
    let cc = content_of(cd, it);
    let pc = cat(it, opt(cd));
    assert(z.subrange(0, z.len() as int) =~= z);
    if cat(cc, x)(z) {
        let q = lemma_mid(cc, x, z, 0, z.len() as int);
        let d = lemma_mid(opt(cd), star(pc), z, 0, q);
        // The character data ends at `m`: before it every character is in `c`, and what follows
        // it (an item or `x`) starts outside `c`.
        if d > m {
            assert(cd(z.subrange(0, d)));
            assert(z.subrange(0, d)[m] == z[m]);
        }
        if d < m {
            if d < q {
                let u = z.subrange(d, q);
                let p1 = choose|p1: int| 1 <= p1 <= u.len() && #[trigger] pc(u.subrange(0, p1)) && in_star(pc, u.subrange(p1, u.len() as int));
                let pw = lemma_mid(it, opt(cd), u, 0, p1);
                assert(u.subrange(0, p1).subrange(0, pw) =~= u.subrange(0, pw));
                assert(u.subrange(0, pw)[0] == z[d]);
            } else {
                assert(x(z.subrange(q, z.len() as int)));
                assert(z.subrange(q, z.len() as int)[0] == z[d]);
            }
        }
        assert(d == m);
        assert(cd(z.subrange(0, m)));
        let r = z.subrange(m, z.len() as int);
        let rc = z.subrange(m, q);
        let e = rc.subrange(0, 0);
        assert(opt(cd)(e));
        assert(rc.subrange(0, rc.len() as int) =~= rc);
        assert(cc(rc));
        assert(r.subrange(0, q - m) =~= rc);
        assert(r.subrange(q - m, r.len() as int) =~= z.subrange(q, z.len() as int));
        assert(cat(cc, x)(r));
    }
    if cd(z.subrange(0, m)) && cat(cc, x)(z.subrange(m, z.len() as int)) {
        let q2 = lemma_mid(cc, x, z, m, z.len() as int);
        let d2 = lemma_mid(opt(cd), star(pc), z, m, q2);
        if d2 > m {
            assert(cd(z.subrange(m, d2)));
            assert(z.subrange(m, d2)[0] == z[m]);
        }
        assert(z.subrange(m, q2) =~= z.subrange(d2, q2));
        let s = z.subrange(0, q2);
        assert(s.subrange(0, m) =~= z.subrange(0, m));
        assert(s.subrange(m, s.len() as int) =~= z.subrange(m, q2));
        assert(cc(s));
        assert(cat(cc, x)(z));
    }
}

/// Content followed by `x`, where no item starts and `x` does: just `x`.
pub proof fn lemma_content_x(cd: Lang, it: Lang, x: Lang, c: spec_fn(u32) -> bool, z: Seq<u32>)
    requires
        all_in_class(cd, c),
        starts_outside(it, c),
        z.len() >= 1,
        !c(z[0]),
        forall|p: int| 1 <= p <= z.len() ==> !#[trigger] it(z.subrange(0, p)),
    ensures
        cat(content_of(cd, it), x)(z) == x(z),
{
    lemma_content_item(cd, it, x, c, z);
}

// --- The content of XML elements ----------------------------------------------------------------

/// Inside `n` open elements, what is left of the outermost element: the rest of the innermost
/// content, its end tag, and so on out to the outermost end tag. Nothing is left at depth 0.
pub open spec fn rem(n: nat) -> Lang
    decreases n,
{
    if n == 0 {
        |s: Seq<u32>| s.len() == 0
    } else {
        cat(p_content(), cat(p_etag(), rem((n - 1) as nat)))
    }
}

/// An element starts with `<` and a name start character.
pub proof fn lemma_element_like()
    ensures
        elem_like(p_element()),
{
    assert forall|t: Seq<u32>| #[trigger] p_element()(t) implies t.len() >= 2 && t[0] == 0x3C && name_start_char()(t[1]) by {
        let d = choose|d: nat| #[trigger] element_at(d)(t);
        lemma_element_at_det(d);
    }
}

/// An end tag starts with `</`.
pub proof fn lemma_etag_starts(t: Seq<u32>)
    requires
        p_etag()(t),
    ensures
        t.len() >= 2 && t[0] == 0x3C && t[1] == 0x2F,
{
    reveal_strlit("</");
    assert(str("</") =~= seq![0x3Cu32, 0x2F]);
    lemma_cat_lit_left(str("</"), cat(pruvo_xml_spec::names::p_name_grammar(), cat(opt(pruvo_xml_spec::common::p_s()), lit(str(">")))), t);
    assert(t.subrange(0, 2)[0] == t[0] && t.subrange(0, 2)[1] == t[1]);
}

/// [43] `content` is `content_of` [14] `CharData` and the items, and the facts its lemmas need.
pub proof fn lemma_content_facts()
    ensures
        p_content() == content_of(p_char_data(), item_with(p_element())),
        all_in_class(p_char_data(), not_lt_amp()),
        starts_outside(item_with(p_element()), not_lt_amp()),
        forall|n: nat| #[trigger] starts_outside(cat(p_etag(), rem(n)), not_lt_amp()),
{
    lemma_char_data_run();
    assert forall|w: Seq<u32>, q: int| p_char_data()(w) && 0 <= q < w.len() implies not_lt_amp()(#[trigger] w[q]) by {
        assert(opt(p_char_data())(w));
    }
    lemma_element_like();
    assert forall|w: Seq<u32>| #[trigger] item_with(p_element())(w) implies w.len() >= 1 && !not_lt_amp()(w[0]) by {
        lemma_item_starts(w);
    }
    assert forall|n: nat| #[trigger] starts_outside(cat(p_etag(), rem(n)), not_lt_amp()) by {
        assert forall|w: Seq<u32>| #[trigger] cat(p_etag(), rem(n))(w) implies w.len() >= 1 && !not_lt_amp()(w[0]) by {
            assert(w.subrange(0, w.len() as int) =~= w);
            let j = lemma_mid(p_etag(), rem(n), w, 0, w.len() as int);
            lemma_etag_starts(w.subrange(0, j));
            assert(w.subrange(0, j)[0] == w[0]);
        }
    }
}

// --- Steps of the scan ---------------------------------------------------------------------------

/// From `k` inside `n` open elements, what is left is read up to `k2`, inside `n2`: for every end
/// `e`, `rem(n)` spans `t[k..e]` exactly when `rem(n2)` spans `t[k2..e]`.
pub open spec fn rem_step(t: Seq<u32>, k: int, n: nat, k2: int, n2: nat) -> bool {
    forall|e: int| k <= e <= t.len() ==> #[trigger] rem(n)(t.subrange(k, e)) == (k2 <= e && rem(n2)(t.subrange(k2, e)))
}

/// Nothing that is left inside `n` open elements starts at `k`.
pub open spec fn rem_none(t: Seq<u32>, k: int, n: nat) -> bool {
    forall|e: int| k <= e <= t.len() ==> !#[trigger] rem(n)(t.subrange(k, e))
}

/// What is left after the innermost content, its end tag and the rest, starts with `</`.
pub proof fn lemma_x_starts(n: nat, w: Seq<u32>)
    requires
        cat(p_etag(), rem(n))(w),
    ensures
        w.len() >= 2 && w[0] == 0x3C && w[1] == 0x2F,
{
    assert(w.subrange(0, w.len() as int) =~= w);
    let j = lemma_mid(p_etag(), rem(n), w, 0, w.len() as int);
    lemma_etag_starts(w.subrange(0, j));
    assert(w.subrange(0, j)[0] == w[0]);
    assert(w.subrange(0, j)[1] == w[1]);
}

/// `rem(n)` for `n > 0` is content followed by the end tag and the rest.
pub proof fn lemma_rem_unfold(n: nat)
    requires
        n > 0,
    ensures
        rem(n) == cat(content_of(p_char_data(), item_with(p_element())), cat(p_etag(), rem((n - 1) as nat))),
{
    lemma_content_facts();
}

/// Character data from `k` up to the end `m` of the run of `[^<&]`.
pub proof fn lemma_step_cd(t: Seq<u32>, k: int, m: int, n: nat)
    requires
        n > 0,
        0 <= k < m <= t.len(),
        forall|q: int| k <= q < m ==> not_lt_amp()(#[trigger] t[q]),
        m < t.len() ==> !not_lt_amp()(t[m]),
    ensures
        p_char_data()(t.subrange(k, m)) ==> rem_step(t, k, n, m, n),
        !p_char_data()(t.subrange(k, m)) ==> rem_none(t, k, n),
{
    lemma_content_facts();
    lemma_rem_unfold(n);
    let cd = p_char_data();
    let it = item_with(p_element());
    let x = cat(p_etag(), rem((n - 1) as nat));
    assert forall|e: int| k <= e <= t.len() implies #[trigger] rem(n)(t.subrange(k, e)) == (p_char_data()(t.subrange(k, m)) && m <= e && rem(n)(t.subrange(m, e))) by {
        let z = t.subrange(k, e);
        if e < m {
            // All of `z` is in the run, but what is left must reach a `<`.
            if rem(n)(z) {
                assert(z.subrange(0, z.len() as int) =~= z);
                let q = lemma_mid(content_of(cd, it), x, z, 0, z.len() as int);
                lemma_x_starts((n - 1) as nat, z.subrange(q, z.len() as int));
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

/// Nothing is left of an open element in the empty string.
pub proof fn lemma_rem_nonempty(n: nat, z: Seq<u32>)
    requires
        n > 0,
        rem(n)(z),
    ensures
        z.len() >= 2,
        exists|q: int| 0 <= q && q + 1 < z.len() && z[q] == 0x3C && #[trigger] z[q + 1] == 0x2F,
{
    lemma_rem_unfold(n);
    let x = cat(p_etag(), rem((n - 1) as nat));
    assert(z.subrange(0, z.len() as int) =~= z);
    let q = lemma_mid(content_of(p_char_data(), item_with(p_element())), x, z, 0, z.len() as int);
    let w = z.subrange(q, z.len() as int);
    lemma_x_starts((n - 1) as nat, w);
    assert(w[0] == z[q] && w[1] == z[q + 1]);
}

/// An item that is not an element, at `k`, of the language `l` that is the only kind of item that
/// can start there: what is left goes on from its end.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_step_item(t: Seq<u32>, k: int, n: nat, l: Lang, r: Option<usize>)
    requires
        n > 0,
        0 <= k < t.len(),
        !not_lt_amp()(t[k]),
        !(k + 1 < t.len() && t[k] == 0x3C && t[k + 1] == 0x2F),
        forall|p: int| k < p <= t.len() ==> #[trigger] item_with(p_element())(t.subrange(k, p)) == l(t.subrange(k, p)),
        forall|w: Seq<u32>| #[trigger] l(w) ==> w.len() >= 1,
        one_end(l, t, k, r),
    ensures
        match r {
            Some(p) => rem_step(t, k, n, p as int, n),
            None => rem_none(t, k, n),
        },
{
    lemma_content_facts();
    lemma_rem_unfold(n);
    let cd = p_char_data();
    let it = item_with(p_element());
    let x = cat(p_etag(), rem((n - 1) as nat));
    assert forall|e: int| k <= e <= t.len() implies #[trigger] rem(n)(t.subrange(k, e)) == (match r {
        Some(p) => p <= e && rem(n)(t.subrange(p as int, e)),
        None => false,
    }) by {
        let z = t.subrange(k, e);
        if e == k {
            if rem(n)(z) {
                lemma_rem_nonempty(n, z);
            }
            if let Some(p) = r {
                assert(l(t.subrange(k, p as int)));
                assert(t.subrange(k, p as int).len() >= 1);
            }
        } else {
            assert(z[0] == t[k]);
            lemma_content_item(cd, it, x, not_lt_amp(), z);
            if x(z) {
                lemma_x_starts((n - 1) as nat, z);
                assert(z[1] == t[k + 1]);
            }
            assert forall|p2: int| 1 <= p2 <= z.len() implies #[trigger] it(z.subrange(0, p2)) == (match r {
                Some(p) => k + p2 == p,
                None => false,
            }) by {
                assert(z.subrange(0, p2) =~= t.subrange(k, k + p2));
            }
            if let Some(p) = r {
                if p <= e && rem(n)(t.subrange(p as int, e)) {
                    let p2 = p - k;
                    assert(z.subrange(p2, z.len() as int) =~= t.subrange(p as int, e));
                    assert(it(z.subrange(0, p2)));
                }
                if rem(n)(z) {
                    let p2 = choose|p2: int| 1 <= p2 <= z.len() && #[trigger] it(z.subrange(0, p2)) && rem(n)(z.subrange(p2, z.len() as int));
                    assert(z.subrange(p2, z.len() as int) =~= t.subrange(k + p2, e));
                }
            }
        }
    }
}

/// An end tag at `k`: what is left goes on from its end, one element further out.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_step_etag(t: Seq<u32>, k: int, n: nat, r: Option<usize>)
    requires
        n > 0,
        0 <= k,
        k + 1 < t.len(),
        t[k] == 0x3C && t[k + 1] == 0x2F,
        one_end(p_etag(), t, k, r),
    ensures
        match r {
            Some(j) => rem_step(t, k, n, j as int, (n - 1) as nat),
            None => rem_none(t, k, n),
        },
{
    lemma_content_facts();
    lemma_rem_unfold(n);
    lemma_element_like();
    let cd = p_char_data();
    let it = item_with(p_element());
    let x = cat(p_etag(), rem((n - 1) as nat));
    assert forall|e: int| k <= e <= t.len() implies #[trigger] rem(n)(t.subrange(k, e)) == (match r {
        Some(j) => j <= e && rem((n - 1) as nat)(t.subrange(j as int, e)),
        None => false,
    }) by {
        let z = t.subrange(k, e);
        if e == k {
            if rem(n)(z) {
                lemma_rem_nonempty(n, z);
            }
            if let Some(j) = r {
                lemma_etag_starts(t.subrange(k, j as int));
            }
        } else {
            assert(z[0] == t[k]);
            // No item starts with `</`.
            assert forall|p: int| 1 <= p <= z.len() implies !#[trigger] it(z.subrange(0, p)) by {
                let w = z.subrange(0, p);
                lemma_item_starts(w);
                if it(w) {
                    assert(w[0] == t[k]);
                    if p_element()(w) {
                        assert(w[1] == t[k + 1]);
                    }
                    if w.len() >= 2 {
                        assert(w[1] == t[k + 1]);
                    }
                }
            }
            lemma_content_x(cd, it, x, not_lt_amp(), z);
            if x(z) {
                assert(z.subrange(0, z.len() as int) =~= z);
                let j2 = lemma_mid(p_etag(), rem((n - 1) as nat), z, 0, z.len() as int);
                assert(z.subrange(0, j2) =~= t.subrange(k, k + j2));
                assert(z.subrange(j2, z.len() as int) =~= t.subrange(k + j2, e));
            }
            if let Some(j) = r {
                if j <= e && rem((n - 1) as nat)(t.subrange(j as int, e)) {
                    assert(z.subrange(0, j - k) =~= t.subrange(k, j as int));
                    assert(z.subrange(j - k, z.len() as int) =~= t.subrange(j as int, e));
                }
            }
        }
    }
}

/// An element from `k`, given what the tag recognizer found there: an empty-element tag is the
/// whole element; after a start tag, content and an end tag follow.
pub proof fn lemma_element_from(t: Seq<u32>, k: int, r: Option<(usize, bool)>, p: int)
    requires
        0 <= k <= p <= t.len(),
        tag_found(t, k, r),
    ensures
        p_element()(t.subrange(k, p)) == (match r {
            Some((j, true)) => p == j,
            Some((j, false)) => j <= p && cat(p_content(), p_etag())(t.subrange(j as int, p)),
            None => false,
        }),
{
    let w = t.subrange(k, p);
    let ce = cat(content_with(p_element()), p_etag());
    lemma_element_fixpoint(w);
    assert(p_element()(w) == (p_empty_elem_tag()(w) || cat(p_stag(), ce)(w)));
    if cat(p_stag(), ce)(w) {
        let s2 = lemma_mid(p_stag(), ce, t, k, p);
        if let Some((j, false)) = r {
            assert(s2 == j);
        }
    }
    if let Some((j, false)) = r {
        if j <= p && cat(p_content(), p_etag())(t.subrange(j as int, p)) {
            assert(w.subrange(0, j - k) =~= t.subrange(k, j as int));
            assert(w.subrange(j - k, w.len() as int) =~= t.subrange(j as int, p));
            assert(cat(p_stag(), ce)(w));
        }
    }
}

/// Inside `n` open elements, at `k` where `<` and a name start character are: what is left is an
/// element and then what is left again.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_rem_elements(t: Seq<u32>, k: int, n: nat, e: int)
    requires
        n > 0,
        0 <= k < e <= t.len(),
        k + 1 < t.len(),
        t[k] == 0x3C,
        name_start_char()(t[k + 1]),
    ensures
        rem(n)(t.subrange(k, e)) == exists|q: int| k < q <= e && #[trigger] p_element()(t.subrange(k, q)) && rem(n)(
            t.subrange(q, e),
        ),
{
    lemma_content_facts();
    lemma_rem_unfold(n);
    lemma_element_like();
    let cd = p_char_data();
    let it = item_with(p_element());
    let x = cat(p_etag(), rem((n - 1) as nat));
    let z = t.subrange(k, e);
    assert(z[0] == t[k]);
    lemma_content_item(cd, it, x, not_lt_amp(), z);
    if x(z) {
        lemma_x_starts((n - 1) as nat, z);
        assert(z[1] == t[k + 1]);
    }
    assert forall|p2: int| 1 <= p2 <= z.len() implies (#[trigger] it(z.subrange(0, p2)) && rem(n)(z.subrange(p2, z.len() as int))) == (p_element()(t.subrange(k, k + p2)) && rem(n)(t.subrange(k + p2, e))) by {
        let w = z.subrange(0, p2);
        assert(w =~= t.subrange(k, k + p2));
        assert(z.subrange(p2, z.len() as int) =~= t.subrange(k + p2, e));
        lemma_item_starts(w);
        if w.len() >= 2 {
            assert(w[1] == t[k + 1]);
        }
        assert(w[0] == t[k]);
    }
    if rem(n)(z) {
        let p2 = choose|p2: int| 1 <= p2 <= z.len() && #[trigger] it(z.subrange(0, p2)) && rem(n)(z.subrange(p2, z.len() as int));
        assert(p_element()(t.subrange(k, k + p2)) && rem(n)(t.subrange(k + p2, e)));
    }
    if exists|q: int| k < q <= e && #[trigger] p_element()(t.subrange(k, q)) && rem(n)(t.subrange(q, e)) {
        let q = choose|q: int| k < q <= e && #[trigger] p_element()(t.subrange(k, q)) && rem(n)(t.subrange(q, e));
        let p2 = q - k;
        assert(t.subrange(k, k + p2) =~= t.subrange(k, q));
        assert(it(z.subrange(0, p2)) && rem(n)(z.subrange(p2, z.len() as int)));
    }
}

/// The element step at one end `e`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_step_element_at(t: Seq<u32>, k: int, n: nat, r: Option<(usize, bool)>, e: int)
    requires
        n > 0,
        0 <= k <= e <= t.len(),
        k + 1 < t.len(),
        t[k] == 0x3C,
        name_start_char()(t[k + 1]),
        tag_found(t, k, r),
    ensures
        rem(n)(t.subrange(k, e)) == (match r {
            Some((j, true)) => j <= e && rem(n)(t.subrange(j as int, e)),
            Some((j, false)) => j <= e && rem(n + 1)(t.subrange(j as int, e)),
            None => false,
        }),
{
    lemma_rem_unfold(n + 1);
    lemma_content_facts();
    if let Some((j, b)) = r {
        lemma_element_from(t, k, r, j as int);
        if b {
            lemma_element_like();
            assert(t.subrange(k, j as int).len() >= 2);
        } else {
            lemma_tag_nonempty(t, k, j as int);
        }
    }
    if e == k {
        if rem(n)(t.subrange(k, e)) {
            lemma_rem_nonempty(n, t.subrange(k, e));
        }
        return;
    }
    lemma_rem_elements(t, k, n, e);
    match r {
        Some((j, true)) => {
            if rem(n)(t.subrange(k, e)) {
                let q = choose|q: int| k < q <= e && #[trigger] p_element()(t.subrange(k, q)) && rem(n)(t.subrange(q, e));
                lemma_element_from(t, k, r, q);
            }
            if j <= e && rem(n)(t.subrange(j as int, e)) {
                assert(p_element()(t.subrange(k, j as int)));
            }
        },
        Some((j, false)) => {
            let ce = cat(p_content(), p_etag());
            if j <= e {
                let y = t.subrange(j as int, e);
                lemma_cat_assoc(p_content(), p_etag(), rem(n), y);
                assert(rem(n + 1)(y) == cat(ce, rem(n))(y));
                if cat(ce, rem(n))(y) {
                    let q = lemma_mid(ce, rem(n), t, j as int, e);
                    lemma_element_from(t, k, r, q);
                    assert(p_element()(t.subrange(k, q)) && rem(n)(t.subrange(q, e)));
                }
                if rem(n)(t.subrange(k, e)) {
                    let q = choose|q: int| k < q <= e && #[trigger] p_element()(t.subrange(k, q)) && rem(n)(t.subrange(q, e));
                    lemma_element_from(t, k, r, q);
                    assert(y.subrange(0, q - j) =~= t.subrange(j as int, q));
                    assert(y.subrange(q - j, y.len() as int) =~= t.subrange(q, e));
                    assert(cat(ce, rem(n))(y));
                }
            } else if rem(n)(t.subrange(k, e)) {
                let q = choose|q: int| k < q <= e && #[trigger] p_element()(t.subrange(k, q)) && rem(n)(t.subrange(q, e));
                lemma_element_from(t, k, r, q);
            }
        },
        None => {
            if rem(n)(t.subrange(k, e)) {
                let q = choose|q: int| k < q <= e && #[trigger] p_element()(t.subrange(k, q)) && rem(n)(t.subrange(q, e));
                lemma_element_from(t, k, r, q);
            }
        },
    }
}

/// A tag at `k` inside `n` open elements: an empty-element tag is an item, and a start tag opens
/// one more element.
pub proof fn lemma_step_element(t: Seq<u32>, k: int, n: nat, r: Option<(usize, bool)>)
    requires
        n > 0,
        0 <= k,
        k + 1 < t.len(),
        t[k] == 0x3C,
        name_start_char()(t[k + 1]),
        tag_found(t, k, r),
    ensures
        match r {
            Some((j, true)) => rem_step(t, k, n, j as int, n),
            Some((j, false)) => rem_step(t, k, n, j as int, n + 1),
            None => rem_none(t, k, n),
        },
{
    assert forall|e: int| k <= e <= t.len() implies #[trigger] rem(n)(t.subrange(k, e)) == (match r {
        Some((j, true)) => j <= e && rem(n)(t.subrange(j as int, e)),
        Some((j, false)) => j <= e && rem(n + 1)(t.subrange(j as int, e)),
        None => false,
    }) by {
        lemma_step_element_at(t, k, n, r, e);
    }
}

/// A start tag found from `k` to `j` is not empty: `j > k`.
proof fn lemma_tag_nonempty(t: Seq<u32>, k: int, j: int)
    requires
        0 <= k <= j <= t.len(),
        p_stag()(t.subrange(k, j)),
    ensures
        j > k,
{
    reveal_strlit("<");
    lemma_cat_lit_left(str("<"), cat(pruvo_xml_spec::names::p_name_grammar(), cat(star(cat(pruvo_xml_spec::common::p_s(), pruvo_xml_spec::element::p_attribute())), cat(opt(pruvo_xml_spec::common::p_s()), lit(str(">"))))), t.subrange(k, j));
}

// --- Which item starts where ---------------------------------------------------------------------

/// The item language for a mode: 0 [67] `Reference`, 1 [15] `Comment`, 2 [18] `CDSect`, 3 [16]
/// `PI`.
pub open spec fn item_kind(mode: int) -> Lang {
    if mode == 0 {
        p_reference()
    } else if mode == 1 {
        p_comment()
    } else if mode == 2 {
        p_cd_sect()
    } else {
        p_pi()
    }
}

/// The characters that start an item of each mode: `&`, `<!-`, `<![`, `<?`.
pub open spec fn item_head(t: Seq<u32>, k: int, mode: int) -> bool {
    if mode == 0 {
        k < t.len() && t[k] == 0x26
    } else if mode == 1 {
        k + 2 < t.len() && t[k] == 0x3C && t[k + 1] == 0x21 && t[k + 2] == 0x2D
    } else if mode == 2 {
        k + 2 < t.len() && t[k] == 0x3C && t[k + 1] == 0x21 && t[k + 2] == 0x5B
    } else {
        k + 1 < t.len() && t[k] == 0x3C && t[k + 1] == 0x3F
    }
}

/// Where an item of a mode's head is, only that kind of item can start.
pub proof fn lemma_item_is(t: Seq<u32>, k: int, mode: int)
    requires
        0 <= k,
        0 <= mode <= 3,
        item_head(t, k, mode),
    ensures
        forall|p: int| k < p <= t.len() ==> #[trigger] item_with(p_element())(t.subrange(k, p)) == item_kind(mode)(t.subrange(k, p)),
        forall|w: Seq<u32>| #[trigger] item_kind(mode)(w) ==> w.len() >= 1,
        !not_lt_amp()(t[k]),
        !(k + 1 < t.len() && t[k] == 0x3C && t[k + 1] == 0x2F),
{
    lemma_element_like();
    assert forall|p: int| k < p <= t.len() implies #[trigger] item_with(p_element())(t.subrange(k, p)) == item_kind(mode)(t.subrange(k, p)) by {
        let w = t.subrange(k, p);
        lemma_item_starts(w);
        assert(w[0] == t[k]);
        if w.len() >= 2 {
            assert(w[1] == t[k + 1]);
        }
        if w.len() >= 3 {
            assert(w[2] == t[k + 2]);
        }
    }
    assert forall|w: Seq<u32>| #[trigger] item_kind(mode)(w) implies w.len() >= 1 by {
        lemma_item_starts(w);
    }
}

/// Where no item's head and no end tag's `</` are, nothing is left inside an open element.
pub proof fn lemma_step_stuck(t: Seq<u32>, k: int, n: nat)
    requires
        n > 0,
        0 <= k <= t.len(),
        k < t.len() ==> !not_lt_amp()(t[k]),
        k < t.len() ==> t[k] != 0x26,
        k + 1 < t.len() && t[k] == 0x3C ==> t[k + 1] != 0x2F && t[k + 1] != 0x3F && !name_start_char()(t[k + 1])
            && !(t[k + 1] == 0x21 && k + 2 < t.len() && (t[k + 2] == 0x2D || t[k + 2] == 0x5B)),
    ensures
        rem_none(t, k, n),
{
    if k + 1 >= t.len() {
        // At most one character is left, and what is left needs `</` at least.
        assert forall|e: int| k <= e <= t.len() implies !#[trigger] rem(n)(t.subrange(k, e)) by {
            if rem(n)(t.subrange(k, e)) {
                lemma_rem_nonempty(n, t.subrange(k, e));
            }
        }
    } else {
        lemma_element_like();
        let none = |w: Seq<u32>| false;
        assert forall|p: int| k < p <= t.len() implies #[trigger] item_with(p_element())(t.subrange(k, p)) == none(t.subrange(k, p)) by {
            let w = t.subrange(k, p);
            lemma_item_starts(w);
            assert(w[0] == t[k]);
            if w.len() >= 2 {
                assert(w[1] == t[k + 1]);
            }
            if w.len() >= 3 {
                assert(w[2] == t[k + 2]);
            }
        }
        lemma_step_item(t, k, n, none, None);
    }
}

/// At depth 0 nothing is left: `cat(a, rem(0))` is `a`.
pub proof fn lemma_rem_zero(a: Lang, w: Seq<u32>)
    ensures
        cat(a, rem(0))(w) == a(w),
{
    if cat(a, rem(0))(w) {
        assert(w.subrange(0, w.len() as int) =~= w);
        let q = lemma_mid(a, rem(0), w, 0, w.len() as int);
        assert(w.subrange(0, q) =~= w);
    }
    if a(w) {
        assert(w.subrange(0, w.len() as int) =~= w);
        assert(rem(0)(w.subrange(w.len() as int, w.len() as int)));
    }
}

// --- The scan's state ---------------------------------------------------------------------------

/// The element from `i` is read up to `k`, inside `n` open elements: it ends at `e` exactly when
/// what is left spans `t[k..e]`.
pub open spec fn at_depth(t: Seq<u32>, i: int, k: int, n: nat) -> bool {
    forall|e: int| i <= e <= t.len() ==> #[trigger] p_element()(t.subrange(i, e)) == (k <= e && rem(n)(t.subrange(k, e)))
}

/// A step of the scan keeps its state.
pub proof fn lemma_depth_step(t: Seq<u32>, i: int, k: int, n: nat, k2: int, n2: nat)
    requires
        i <= k <= k2,
        at_depth(t, i, k, n),
        rem_step(t, k, n, k2, n2),
    ensures
        at_depth(t, i, k2, n2),
{
    assert forall|e: int| i <= e <= t.len() implies #[trigger] p_element()(t.subrange(i, e)) == (k2 <= e && rem(n2)(t.subrange(k2, e))) by {
        if k <= e {
            assert(rem(n)(t.subrange(k, e)) == (k2 <= e && rem(n2)(t.subrange(k2, e))));
        }
    }
}

/// The scan's state after the first tag of the element.
pub proof fn lemma_depth_start(t: Seq<u32>, i: int, r: Option<(usize, bool)>)
    requires
        0 <= i <= t.len(),
        tag_found(t, i, r),
    ensures
        match r {
            Some((j, true)) => at_depth(t, i, j as int, 0),
            Some((j, false)) => at_depth(t, i, j as int, 1),
            None => forall|e: int| i <= e <= t.len() ==> !#[trigger] p_element()(t.subrange(i, e)),
        },
{
    lemma_rem_unfold(1);
    lemma_content_facts();
    assert forall|e: int| i <= e <= t.len() implies #[trigger] p_element()(t.subrange(i, e)) == (match r {
        Some((j, true)) => j <= e && rem(0)(t.subrange(j as int, e)),
        Some((j, false)) => j <= e && rem(1)(t.subrange(j as int, e)),
        None => false,
    }) by {
        lemma_element_from(t, i, r, e);
        if let Some((j, b)) = r {
            if j <= e {
                let y = t.subrange(j as int, e);
                lemma_rem_zero(p_etag(), y);
                lemma_cat_assoc(p_content(), p_etag(), rem(0), y);
                assert forall|w: Seq<u32>| #[trigger] cat(p_etag(), rem(0))(w) == p_etag()(w) by {
                    lemma_rem_zero(p_etag(), w);
                }
                assert(cat(p_etag(), rem(0)) =~= p_etag());
            }
        }
    }
}

// --- The recognizer -----------------------------------------------------------------------------

// --- Events -------------------------------------------------------------------------------------

/// What an event of the document element is: a start tag, an empty-element tag, an end tag,
/// character data, a reference, a CDATA section, a comment or a PI.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    STag,
    EmptyTag,
    ETag,
    CharData,
    Ref,
    CData,
    Comment,
    PI,
}

/// One event: its kind and its span `[start, end)`; for a tag, where its name ends, and for a
/// start or empty-element tag, its attributes `[att_lo, att_hi)` in the element's list of them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Event {
    pub kind: Kind,
    pub start: usize,
    pub end: usize,
    pub name_end: usize,
    pub att_lo: usize,
    pub att_hi: usize,
}

/// The production an event of kind `k` matches.
pub open spec fn kind_lang(k: Kind) -> Lang {
    match k {
        Kind::STag => p_stag(),
        Kind::EmptyTag => p_empty_elem_tag(),
        Kind::ETag => p_etag(),
        Kind::CharData => p_char_data(),
        Kind::Ref => p_reference(),
        Kind::CData => p_cd_sect(),
        Kind::Comment => p_comment(),
        Kind::PI => p_pi(),
    }
}

/// An event is non-empty and matches its production, where nothing else of it starts (character
/// data is the whole run of `[^<&]`; a start tag is no empty-element tag and the other way round);
/// a tag's name is the name characters from just after its `<` (or `</`) to `name_end`.
pub open spec fn event_ok(t: Seq<u32>, e: Event) -> bool {
    &&& e.start < e.end <= t.len()
    &&& kind_lang(e.kind)(t.subrange(e.start as int, e.end as int))
    &&& e.kind == Kind::CharData ==> longest_run(not_lt_amp(), t, e.start as int, e.end as int)
    &&& e.kind != Kind::CharData ==> forall|x: int| e.start <= x <= t.len() && #[trigger] kind_lang(e.kind)(
        t.subrange(e.start as int, x),
    ) ==> x == e.end
    &&& e.kind == Kind::STag ==> forall|x: int| e.start <= x <= t.len() ==> !#[trigger] p_empty_elem_tag()(
        t.subrange(e.start as int, x),
    )
    &&& e.kind == Kind::EmptyTag ==> forall|x: int| e.start <= x <= t.len() ==> !#[trigger] p_stag()(
        t.subrange(e.start as int, x),
    )
    &&& (e.kind == Kind::STag || e.kind == Kind::EmptyTag) ==> {
        &&& e.start + 1 < e.name_end <= e.end
        &&& p_name_grammar()(t.subrange(e.start + 1, e.name_end as int))
        &&& longest_run(name_char(), t, e.start + 2, e.name_end as int)
    }
    &&& e.kind == Kind::ETag ==> {
        &&& e.start + 2 < e.name_end <= e.end
        &&& p_name_grammar()(t.subrange(e.start + 2, e.name_end as int))
        &&& longest_run(name_char(), t, e.start + 3, e.name_end as int)
    }
}

/// The events cover `[i, j)` end to end, in order, each one matching its production.
pub open spec fn tiles(t: Seq<u32>, evs: Seq<Event>, i: int, j: int) -> bool {
    &&& evs.len() == 0 ==> i == j
    &&& evs.len() > 0 ==> evs[0].start == i && evs.last().end == j
    &&& forall|q: int| 0 <= q < evs.len() ==> event_ok(t, #[trigger] evs[q])
    &&& forall|q: int| 0 <= q < evs.len() - 1 ==> #[trigger] evs[q].end == evs[q + 1].start
}

/// One more event, from where the others end.
pub proof fn lemma_tiles_push(t: Seq<u32>, evs: Seq<Event>, i: int, k: int, e: Event)
    requires
        tiles(t, evs, i, k),
        event_ok(t, e),
        e.start == k,
    ensures
        tiles(t, evs.push(e), i, e.end as int),
{
    let s2 = evs.push(e);
    assert forall|q: int| 0 <= q < s2.len() implies event_ok(t, #[trigger] s2[q]) by {
        if q < evs.len() {
            assert(s2[q] == evs[q]);
        }
    }
    assert forall|q: int| 0 <= q < s2.len() - 1 implies #[trigger] s2[q].end == s2[q + 1].start by {
        assert(s2[q] == evs[q]);
    }
}

/// A tag has a name just after its `<`.
proof fn lemma_tag_has_name(cl: Seq<u32>, t: Seq<u32>, k: int, j: int) -> (q: int)
    requires
        closer(cl),
        0 <= k <= j <= t.len(),
        tag_of(cl)(t.subrange(k, j)),
    ensures
        k + 1 <= q <= j,
        p_name_grammar()(t.subrange(k + 1, q)),
{
    reveal_strlit("<");
    assert(str("<") =~= seq![0x3Cu32]);
    crate::seq::lemma_cat_lit(str("<"), cat(p_name_grammar(), tail_of(cl)), t, k, j);
    lemma_mid(p_name_grammar(), tail_of(cl), t, k + 1, j)
}

/// The event of a tag from `k` to `j`, with where its name ends, `m`, and its attributes
/// `atts[lo..hi]`, as the tag recognizer found them.
#[allow(clippy::too_many_arguments)]
fn tag_event(_t: &[u32], k: usize, j: usize, empty: bool, m: usize, lo: usize, hi: usize, Ghost(atts): Ghost<Seq<Att>>) -> (r: Event)
    requires
        k <= j <= _t@.len(),
        tag_found(_t@, k as int, Some((j, empty))),
        tag_parts(_t@, k as int, m as int, atts, lo as int, hi as int, cl_of(empty), j as int),
    ensures
        event_ok(_t@, r),
        r.start == k && r.end == j,
        r.kind == (if empty { Kind::EmptyTag } else { Kind::STag }),
        r.name_end == m && r.att_lo == lo && r.att_hi == hi,
{
    let kind = if empty {
        Kind::EmptyTag
    } else {
        Kind::STag
    };
    proof {
        if empty {
            assert(kind_lang(kind) == p_empty_elem_tag());
        } else {
            assert(kind_lang(kind) == p_stag());
        }
    }
    Event { kind, start: k, end: j, name_end: m, att_lo: lo, att_hi: hi }
}

/// The attributes of the tags among `evs` are in `atts`, where each tag's event says.
pub open spec fn tags_atts(t: Seq<u32>, evs: Seq<Event>, atts: Seq<Att>) -> bool {
    forall|q: int|
        0 <= q < evs.len() && (#[trigger] evs[q]).kind is STag || 0 <= q < evs.len() && evs[q].kind is EmptyTag ==> tag_parts(
            t,
            evs[q].start as int,
            evs[q].name_end as int,
            atts,
            evs[q].att_lo as int,
            evs[q].att_hi as int,
            cl_of(evs[q].kind is EmptyTag),
            evs[q].end as int,
        )
}

/// More attributes after the others keep the events' attributes where they were.
proof fn lemma_tags_atts_grow(t: Seq<u32>, evs: Seq<Event>, v: Seq<Att>, w: Seq<Att>)
    requires
        tags_atts(t, evs, v),
        w.len() >= v.len(),
        w.subrange(0, v.len() as int) == v,
    ensures
        tags_atts(t, evs, w),
{
    assert forall|q: int|
        0 <= q < evs.len() && (#[trigger] evs[q]).kind is STag || 0 <= q < evs.len() && evs[q].kind is EmptyTag implies tag_parts(
            t,
            evs[q].start as int,
            evs[q].name_end as int,
            w,
            evs[q].att_lo as int,
            evs[q].att_hi as int,
            cl_of(evs[q].kind is EmptyTag),
            evs[q].end as int,
        ) by {
        lemma_tile_grow(t, v, w, evs[q].att_lo as int, evs[q].att_hi as int, evs[q].name_end as int);
    }
}

/// One more event, whose attributes, if a tag, are in `atts`.
proof fn lemma_tags_atts_push(t: Seq<u32>, evs: Seq<Event>, atts: Seq<Att>, e: Event)
    requires
        tags_atts(t, evs, atts),
        (e.kind is STag || e.kind is EmptyTag) ==> tag_parts(
            t,
            e.start as int,
            e.name_end as int,
            atts,
            e.att_lo as int,
            e.att_hi as int,
            cl_of(e.kind is EmptyTag),
            e.end as int,
        ),
    ensures
        tags_atts(t, evs.push(e), atts),
{
    let s2 = evs.push(e);
    assert forall|q: int|
        0 <= q < s2.len() && (#[trigger] s2[q]).kind is STag || 0 <= q < s2.len() && s2[q].kind is EmptyTag implies tag_parts(
            t,
            s2[q].start as int,
            s2[q].name_end as int,
            atts,
            s2[q].att_lo as int,
            s2[q].att_hi as int,
            cl_of(s2[q].kind is EmptyTag),
            s2[q].end as int,
        ) by {
        if q < evs.len() {
            assert(s2[q] == evs[q]);
        }
    }
}

/// The event of a reference, CDATA section, comment or PI found from `k` to `j`.
proof fn lemma_leaf_event(t: Seq<u32>, k: int, j: usize, kind: Kind)
    requires
        0 <= k,
        kind == Kind::Ref || kind == Kind::CData || kind == Kind::Comment || kind == Kind::PI,
        one_end(kind_lang(kind), t, k, Some(j)),
        k < j,
    ensures
        event_ok(t, Event { kind, start: k as usize, end: j, name_end: j, att_lo: 0, att_hi: 0 }),
{
}

/// The event of an end tag from `k` to `j`, with where its name ends.
fn etag_event(t: &[u32], k: usize, j: usize) -> (r: (Event, Ghost<nat>))
    requires
        k <= j <= t@.len(),
        one_end(p_etag(), t@, k as int, Some(j)),
    ensures
        event_ok(t@, r.0),
        r.0.start == k && r.0.end == j,
        r.0.kind == Kind::ETag,
        r.1@ <= 2 * (j - k) + 2,
{
    let ghost rest = cat(opt(pruvo_xml_spec::common::p_s()), lit(str(">")));
    proof {
        reveal_strlit("</");
        assert(str("</") =~= seq![0x3Cu32, 0x2F]);
        crate::seq::lemma_cat_lit(str("</"), cat(p_name_grammar(), rest), t@, k as int, j as int);
        let q0 = lemma_mid(p_name_grammar(), rest, t@, k + 2, j as int);
        pruvo_xml_spec::interp::names::lemma_name_grammar(t@.subrange(k + 2, q0));
        lemma_etag_name(t@, k as int, j as int, q0);
    }
    let (nm, Ghost(c)) = rec_name(t, k + 2);
    match nm {
        Some(m) => {
            proof {
                let q0 = lemma_mid(p_name_grammar(), rest, t@, k + 2, j as int);
                lemma_etag_name(t@, k as int, j as int, q0);
                assert(kind_lang(Kind::ETag) == p_etag());
            }
            (Event { kind: Kind::ETag, start: k, end: j, name_end: m, att_lo: 0, att_hi: 0 }, Ghost(c))
        },
        None => {
            proof {
                let q0 = lemma_mid(p_name_grammar(), rest, t@, k + 2, j as int);
                assert(false);
            }
            (Event { kind: Kind::ETag, start: k, end: j, name_end: j, att_lo: 0, att_hi: 0 }, Ghost(c))
        },
    }
}

/// The name of an end tag from `k` to `j` ends at `q`, where the run of name characters from
/// `k + 3` does, and before `j`.
proof fn lemma_etag_name(t: Seq<u32>, k: int, j: int, q: int)
    requires
        0 <= k,
        k + 2 <= q <= j <= t.len(),
        p_name_grammar()(t.subrange(k + 2, q)),
        cat(opt(pruvo_xml_spec::common::p_s()), lit(str(">")))(t.subrange(q, j)),
    ensures
        k + 2 < q,
        longest_run(name_char(), t, k + 3, q),
{
    let w = t.subrange(k + 2, q);
    pruvo_xml_spec::interp::names::lemma_name_grammar(w);
    assert forall|p: int| k + 3 <= p < q implies name_char()(#[trigger] t[p]) by {
        assert(w[p - k - 2] == t[p]);
    }
    reveal_strlit(">");
    assert(str(">") =~= seq![0x3Eu32]);
    let z = t.subrange(q, j);
    let g = lemma_mid(opt(pruvo_xml_spec::common::p_s()), lit(str(">")), t, q, j);
    crate::decls::lemma_name_class();
    if g > q {
        pruvo_xml_spec::interp::grammar::lemma_plus_class(pruvo_xml_spec::common::space(), t.subrange(q, g));
        assert(t.subrange(q, g)[0] == t[q]);
    } else {
        assert(t.subrange(g, j)[0] == t[q]);
    }
}

/// Production [39] `element` from `i`, read with a depth counter: the first tag, then items of
/// content, start tags opening and end tags closing elements, until the depth is back to 0. At
/// most thirty steps per character plus twenty.
///
/// `Some(j)` says only that `t[i..j]` matches [39], the one place an element from `i` can end. It
/// is not a well-formedness verdict: names are not compared (WFC Element Type Match is a later
/// check), and nothing is said about the text after `j`. On `<a></b>tail`, it gives `Some(7)`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn rec_element(t: &[u32], i: usize) -> (r: (Option<usize>, Vec<Event>, Vec<Att>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_element(), t@, i as int, r.0),
        match r.0 {
            Some(j) => tiles(t@, r.1@, i as int, j as int) && tags_atts(t@, r.1@, r.2@),
            None => true,
        },
        cost_ok(r.0, r.3@, t@, i as int, 40, 56),
{
    let len = t.len();
    // The events and the attributes grow as a `Vec` does: room for a few on the first push, then
    // doubling. Their allocations add up to at most 16 each plus 4 per element, charged here
    // (16 + 16) and at each push (4; the tag recognizer charges its own).
    let mut evs: Vec<Event> = Vec::new();
    let mut atts: Vec<Att> = Vec::new();
    let (first, m0, Ghost(c0)) = rec_tag(t, i, &mut atts);
    proof {
        lemma_depth_start(t@, i as int, first);
    }
    let (mut k, mut n, Ghost(cfirst)) = match first {
        None => {
            return (None, evs, atts, Ghost(c0 + 32));
        },
        Some((j, empty)) => {
            proof {
                if !empty {
                    lemma_tag_nonempty(t@, i as int, j as int);
                }
            }
            let ev = tag_event(t, i, j, empty, m0, 0, atts.len(), Ghost(atts@));
            let ghost ce: nat = 1;
            evs.push(ev);
            proof {
                assert(evs@ =~= seq![ev]);
                assert(tags_atts(t@, evs@, atts@));
            }
            if empty {
                proof {
                    assert forall|e: int| i <= e <= t@.len() && #[trigger] p_element()(t@.subrange(i as int, e)) implies e == j by {
                        assert(rem(0)(t@.subrange(j as int, e)));
                    }
                    assert(rem(0)(t@.subrange(j as int, j as int)));
                    assert(p_element()(t@.subrange(i as int, j as int)));
                }
                return (Some(j), evs, atts, Ghost(c0 + ce + 37));
            }
            (j, 1usize, Ghost(c0 + ce + 37))
        },
    };
    let ghost mut cost: nat = cfirst;
    loop
        invariant
            len == t@.len(),
            i < k <= len,
            1 <= n <= k - i,
            at_depth(t@, i as int, k as int, n as nat),
            tiles(t@, evs@, i as int, k as int),
            tags_atts(t@, evs@, atts@),
            cost <= 40 * (k - i) + 32,
        decreases len - k,
    {
        let ghost k0 = k;
        let ghost n0 = n as nat;
        // What the iteration reads, and the depth after it.
        let mut next: Option<usize> = None;
        let mut found: Option<Event> = None;
        let mut depth = n;
        let ghost mut c1: nat = 0;
        if k == len {
            proof {
                lemma_step_stuck(t@, k as int, n0);
            }
        } else if t[k] == 0x3C {
            if k + 1 < len {
                let c = t[k + 1];
                if c == 0x2F {
                    let (r, Ghost(c2)) = rec_etag(t, k);
                    proof {
                        lemma_step_etag(t@, k as int, n0, r);
                        c1 = c2;
                    }
                    if let Some(j) = r {
                        let (ev, Ghost(ce)) = etag_event(t, k, j);
                        proof {
                            c1 = c1 + ce;
                        }
                        next = Some(j);
                        found = Some(ev);
                        depth = n - 1;
                    }
                } else if c == 0x21 {
                    if k + 2 < len && t[k + 2] == 0x2D {
                        let (r, Ghost(c2)) = rec_comment(t, k);
                        proof {
                            lemma_item_is(t@, k as int, 1);
                            lemma_step_item(t@, k as int, n0, item_kind(1), r);
                            c1 = c2;
                        }
                        next = r;
                        if let Some(j) = r {
                            proof { lemma_leaf_event(t@, k as int, j, Kind::Comment); }
                            found = Some(Event { kind: Kind::Comment, start: k, end: j, name_end: j, att_lo: 0, att_hi: 0 });
                        }
                    } else if k + 2 < len && t[k + 2] == 0x5B {
                        let (r, Ghost(c2)) = rec_cd_sect(t, k);
                        proof {
                            lemma_item_is(t@, k as int, 2);
                            lemma_step_item(t@, k as int, n0, item_kind(2), r);
                            c1 = c2;
                        }
                        next = r;
                        if let Some(j) = r {
                            proof { lemma_leaf_event(t@, k as int, j, Kind::CData); }
                            found = Some(Event { kind: Kind::CData, start: k, end: j, name_end: j, att_lo: 0, att_hi: 0 });
                        }
                    } else {
                        proof {
                            lemma_step_stuck(t@, k as int, n0);
                        }
                    }
                } else if c == 0x3F {
                    let (r, Ghost(c2)) = rec_pi(t, k);
                    proof {
                        lemma_item_is(t@, k as int, 3);
                        lemma_step_item(t@, k as int, n0, item_kind(3), r);
                        c1 = c2;
                    }
                    next = r;
                    if let Some(j) = r {
                        proof { lemma_leaf_event(t@, k as int, j, Kind::PI); }
                            found = Some(Event { kind: Kind::PI, start: k, end: j, name_end: j, att_lo: 0, att_hi: 0 });
                    }
                } else if is_name_start_char(c) {
                    let lo = atts.len();
                    let ghost a0 = atts@;
                    let (r, mt, Ghost(c2)) = rec_tag(t, k, &mut atts);
                    proof {
                        lemma_tags_atts_grow(t@, evs@, a0, atts@);
                    }
                    proof {
                        lemma_step_element(t@, k as int, n0, r);
                        c1 = c2;
                    }
                    if let Some((j, empty)) = r {
                        proof {
                            if !empty {
                                lemma_tag_nonempty(t@, k as int, j as int);
                            }
                        }
                        let ev = tag_event(t, k, j, empty, mt, lo, atts.len(), Ghost(atts@));
                        proof {
                            c1 = c1 + 1;
                        }
                        next = Some(j);
                        found = Some(ev);
                        if !empty {
                            depth = n + 1;
                        }
                    }
                } else {
                    proof {
                        lemma_step_stuck(t@, k as int, n0);
                    }
                }
            } else {
                proof {
                    lemma_step_stuck(t@, k as int, n0);
                }
            }
        } else if t[k] == 0x26 {
            let (r, Ghost(c2)) = rec_reference(t, k);
            proof {
                lemma_item_is(t@, k as int, 0);
                lemma_step_item(t@, k as int, n0, item_kind(0), r);
                c1 = c2;
            }
            next = r;
            if let Some(j) = r {
                proof { lemma_leaf_event(t@, k as int, j, Kind::Ref); }
                            found = Some(Event { kind: Kind::Ref, start: k, end: j, name_end: j, att_lo: 0, att_hi: 0 });
            }
        } else if is_char(t[k]) {
            let (r, Ghost(c2)) = rec_char_data(t, k);
            proof {
                c1 = c2;
                match r {
                    Some(m) => {
                        lemma_step_cd(t@, k as int, m as int, n0);
                    },
                    None => {
                        let m = choose|m: int| longest_run(not_lt_amp(), t@, k as int, m) && !#[trigger] p_char_data()(t@.subrange(k as int, m));
                        lemma_step_cd(t@, k as int, m, n0);
                    },
                }
            }
            next = r;
            if let Some(j) = r {
                proof {
                    assert(not_lt_amp()(t@[k as int]));
                }
                found = Some(Event { kind: Kind::CharData, start: k, end: j, name_end: j, att_lo: 0, att_hi: 0 });
            }
        } else {
            proof {
                lemma_step_stuck(t@, k as int, n0);
            }
        }
        // The iteration, and the leaf checks on the next characters.
        proof {
            cost = cost + c1 + 3;
        }
        match next {
            None => {
                proof {
                    assert forall|e: int| i <= e <= t@.len() implies !#[trigger] p_element()(t@.subrange(i as int, e)) by {
                        if k <= e {
                            assert(!rem(n0)(t@.subrange(k as int, e)));
                        }
                    }
                }
                return (None, evs, atts, Ghost(cost));
            },
            Some(j) => {
                proof {
                    lemma_depth_step(t@, i as int, k as int, n0, j as int, depth as nat);
                }
                let ev = match found {
                    Some(e) => e,
                    None => Event { kind: Kind::CharData, start: k, end: j, name_end: j, att_lo: 0, att_hi: 0 },
                };
                proof {
                    assert(found is Some);
                    assert(event_ok(t@, ev) && ev.start == k && ev.end == j);
                    lemma_tiles_push(t@, evs@, i as int, k as int, ev);
                    lemma_tags_atts_push(t@, evs@, atts@, ev);
                }
                evs.push(ev);
                proof {
                    cost = cost + 5;
                }
                if depth == 0 {
                    proof {
                        assert forall|e: int| i <= e <= t@.len() && #[trigger] p_element()(t@.subrange(i as int, e)) implies e == j by {
                            assert(rem(0)(t@.subrange(j as int, e)));
                        }
                        assert(rem(0)(t@.subrange(j as int, j as int)));
                        assert(p_element()(t@.subrange(i as int, j as int)));
                    }
                    return (Some(j), evs, atts, Ghost(cost));
                }
                k = j;
                n = depth;
            },
        }
    }
}

} // verus!
