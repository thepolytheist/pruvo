//! Tags for the recognize stage (decision 0018, step 3b): [41] `Attribute`, and then [40]
//! `STag`, [44] `EmptyElemTag` and [42] `ETag`, each recognized from a position with the one-end
//! contract of `lex` and a ghost cost linear in what it read.

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::{att_ok, atts_tile, bd};
#[cfg(verus_only)]
use crate::lex::{cost_ok, longest_run, one_end};
use crate::lex::{has_at, rec_att_value, rec_name, run_end};
#[cfg(verus_only)]
use pruvo_xml_spec::common::p_s;
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_att_value, space};
#[cfg(verus_only)]
use pruvo_xml_spec::element::{p_attribute, p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::lemma_attribute_det;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::lemma_tags_det;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::s_attr;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::ends::lemma_star_append;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::{lemma_cat_lit_left, lemma_cat_lit_right, lemma_plus_class};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::prolog_layout::{first_nonspace, lemma_eq_then, starts_nonspace};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::{anything, det, det2, firsts, lemma_literals_det, quote_c};
#[cfg(verus_only)]
use pruvo_xml_spec::names::*;
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::p_eq;
use vstd::prelude::*;

verus! {

// --- Attribute ([41]) ---------------------------------------------------------------------------

/// `t[from..]` is white space up to `f`, read inside `t[..k]`: the first non-white-space position
/// from `from` before `k`, or `k`.
pub open spec fn nonspace_within(t: Seq<u32>, from: int, f: int, k: int) -> int {
    if f < k {
        f
    } else {
        k
    }
}

/// An `AttValue` starts with a quote, so not with white space.
proof fn lemma_att_value_starts()
    ensures
        starts_nonspace(p_att_value()),
{
    lemma_literals_det(anything());
    assert forall|y: Seq<u32>| #[trigger] p_att_value()(y) implies y.len() > 0 && !space()(y[0]) by {
        assert(firsts(p_att_value(), quote_c()));
    }
}

/// The first position of `s` from `j` that is not white space, or the end.
pub open spec fn ns_from(s: Seq<u32>, j: int) -> int
    decreases s.len() - j,
{
    if j >= s.len() || j < 0 {
        s.len() as int
    } else if !space()(s[j]) {
        j
    } else {
        ns_from(s, j + 1)
    }
}

proof fn lemma_ns_from(s: Seq<u32>, j: int)
    requires
        0 <= j <= s.len(),
    ensures
        j <= ns_from(s, j) <= s.len(),
        first_nonspace(s.subrange(j, s.len() as int), ns_from(s, j) - j),
    decreases s.len() - j,
{
    if j < s.len() && space()(s[j]) {
        lemma_ns_from(s, j + 1);
        let u = s.subrange(j, s.len() as int);
        let v = s.subrange(j + 1, s.len() as int);
        let f = ns_from(s, j) - j;
        assert forall|q: int| 0 <= q < f implies space()(#[trigger] u[q]) by {
            if q > 0 {
                assert(u[q] == v[q - 1]);
            }
        }
        if f < u.len() {
            assert(u[f] == v[f - 1]);
        }
    }
}

/// `Eq AttValue` at the start of `z` needs `=` at its first non-white-space position `g1`.
proof fn lemma_eq_needs(z: Seq<u32>, g1: int)
    requires
        first_nonspace(z, g1),
        !(g1 < z.len() && z[g1] == 0x3D),
    ensures
        !cat(p_eq(), p_att_value())(z),
{
    lemma_att_value_starts();
    if g1 < z.len() {
        let w = z.subrange(g1 + 1, z.len() as int);
        lemma_ns_from(w, 0);
        assert(w.subrange(0, w.len() as int) =~= w);
        lemma_eq_then(p_att_value(), z, g1, ns_from(w, 0));
    } else {
        lemma_eq_then(p_att_value(), z, g1, 0);
    }
}

/// What an attribute from `i` must look like, given where the name run, and the white space
/// after it and after `=`, end: `t[i..k]` is an `Attribute` exactly when `=` is at `a` and an
/// `AttValue` spans `t[b..k]`.
proof fn lemma_attribute_at(t: Seq<u32>, i: int, m: int, a: int, b: int, k: int)
    requires
        0 <= i < m <= a <= t.len(),
        i <= k <= t.len(),
        p_name_grammar()(t.subrange(i, m)),
        longest_run(name_char(), t, i + 1, m),
        forall|q: int| m <= q < a ==> space()(#[trigger] t[q]),
        a < t.len() ==> !space()(t[a]),
        a < t.len() && t[a] == 0x3D ==> a + 1 <= b <= t.len(),
        a < t.len() && t[a] == 0x3D ==> forall|q: int| a + 1 <= q < b ==> space()(#[trigger] t[q]),
        a < t.len() && t[a] == 0x3D && b < t.len() ==> !space()(t[b]),
    ensures
        p_attribute()(t.subrange(i, k)) == (m <= a < k && t[a] == 0x3D && b <= k && p_att_value()(
            t.subrange(b, k),
        )),
{
    lemma_att_value_starts();
    lemma_name_grammar(t.subrange(i, m));
    let y = t.subrange(i, k);
    let rest = cat(p_eq(), p_att_value());
    // The name part of any split ends at `m`.
    if p_attribute()(y) {
        let mm = lemma_mid(p_name_grammar(), rest, t, i, k);
        lemma_name_grammar(t.subrange(i, mm));
        let z = t.subrange(mm, k);
        if mm < m {
            if mm < k {
                // t[mm] is a name character, so not white space or `=`.
                assert(t.subrange(i, m)[mm - i] == t[mm]);
                assert(p_name_char(t[mm]));
                assert(z[0] == t[mm]);
                assert(first_nonspace(z, 0));
                lemma_eq_needs(z, 0);
            } else {
                assert(first_nonspace(z, 0));
                lemma_eq_needs(z, 0);
            }
        } else if mm > m {
            assert(t.subrange(i, mm)[m - i] == t[m]);
        }
        assert(mm == m);
    }
    if k < m {
        if p_attribute()(y) {
            assert(false);
        }
        return;
    }
    // From the name end, `Eq AttValue`.
    let z = t.subrange(m, k);
    let g1 = if a < k { a - m } else { k - m };
    assert(first_nonspace(z, g1)) by {
        assert forall|j: int| 0 <= j < g1 implies space()(#[trigger] z[j]) by {
            assert(z[j] == t[m + j]);
        }
        if g1 < z.len() {
            assert(z[g1] == t[a]);
        }
    }
    if g1 < z.len() {
        assert(z[g1] == t[a]);
        if t[a] == 0x3D {
            let w = z.subrange(g1 + 1, z.len() as int);
            let g2 = if b < k { b - (a + 1) } else { k - (a + 1) };
            assert(w =~= t.subrange(a + 1, k));
            assert(first_nonspace(w, g2)) by {
                assert forall|j: int| 0 <= j < g2 implies space()(#[trigger] w[j]) by {
                    assert(w[j] == t[a + 1 + j]);
                }
                if g2 < w.len() {
                    assert(w[g2] == t[b]);
                }
            }
            lemma_eq_then(p_att_value(), z, g1, g2);
            assert(z.subrange(g1 + 1 + g2, z.len() as int) =~= t.subrange(m + g1 + 1 + g2, k));
        } else {
            lemma_eq_needs(z, g1);
        }
    } else {
        lemma_eq_needs(z, g1);
    }
    if m <= a < k && t[a] == 0x3D && b <= k && p_att_value()(t.subrange(b, k)) {
        assert(rest(z));
        assert(y.subrange(0, m - i) =~= t.subrange(i, m));
        assert(y.subrange(m - i, y.len() as int) =~= z);
        assert(p_attribute()(y));
    }
}

/// Production [41] `Attribute` from `i`: a name, white space, `=`, white space, a value.
pub fn rec_attribute(t: &[u32], i: usize) -> (r: (Option<usize>, usize, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_attribute(), t@, i as int, r.0),
        r.0 matches Some(p) ==> i < r.1 <= p && p_name_grammar()(t@.subrange(i as int, r.1 as int)) && longest_run(
            name_char(),
            t@,
            i + 1,
            r.1 as int,
        ),
        cost_ok(r.0, r.2@, t@, i as int, 9, 10),
{
    proof {
        lemma_attribute_det(anything());
        reveal(det2);
    }
    let (nm, Ghost(c1)) = rec_name(t, i);
    let m = match nm {
        Some(m) => m,
        None => {
            proof {
                assert forall|k: int| i <= k <= t@.len() implies !#[trigger] p_attribute()(t@.subrange(i as int, k)) by {
                    if p_attribute()(t@.subrange(i as int, k)) {
                        let mm = lemma_mid(p_name_grammar(), cat(p_eq(), p_att_value()), t@, i as int, k);
                    }
                }
            }
            return (None, 0, Ghost(c1));
        },
    };
    let (a, Ghost(c2)) = run_end(t, m, &is_space, Ghost(space()));
    if a >= t.len() || t[a] != 0x3D {
        proof {
            assert forall|k: int| i <= k <= t@.len() implies !#[trigger] p_attribute()(t@.subrange(i as int, k)) by {
                lemma_attribute_at(t@, i as int, m as int, a as int, a as int, k);
            }
        }
        return (None, m, Ghost(c1 + c2));
    }
    let (b, Ghost(c3)) = run_end(t, a + 1, &is_space, Ghost(space()));
    let (v, Ghost(c4)) = rec_att_value(t, b);
    proof {
        assert forall|k: int| i <= k <= t@.len() implies (#[trigger] p_attribute()(t@.subrange(i as int, k)) == (
            b <= k && p_att_value()(t@.subrange(b as int, k)))) by {
            lemma_attribute_at(t@, i as int, m as int, a as int, b as int, k);
        }
    }
    proof {
        if let Some(j) = v {
            lemma_attribute_at(t@, i as int, m as int, a as int, b as int, j as int);
        }
    }
    match v {
        Some(j) => (Some(j), m, Ghost(c1 + c2 + c3 + c4)),
        None => (None, m, Ghost(c1 + c2 + c3 + c4)),
    }
}

// --- Start tags and empty-element tags ([40], [44]) ---------------------------------------------

/// `S? cl`: optional white space, then the closing literal `cl` (`>` or `/>`).
pub open spec fn close_of(cl: Seq<u32>) -> Lang {
    cat(opt(p_s()), lit(cl))
}

/// `(S Attribute)* S? cl`: what follows a tag's name.
pub open spec fn tail_of(cl: Seq<u32>) -> Lang {
    cat(star(s_attr()), close_of(cl))
}

/// `'<' Name (S Attribute)* S? cl`.
pub open spec fn tag_of(cl: Seq<u32>) -> Lang {
    cat(lit(str("<")), cat(p_name_grammar(), tail_of(cl)))
}

/// The two closing literals, `>` and `/>`.
pub open spec fn closer(cl: Seq<u32>) -> bool {
    cl == seq![0x3Eu32] || cl == seq![0x2Fu32, 0x3Eu32]
}

/// [40] `STag` and [44] `EmptyElemTag` are `tag_of` their closing literal.
pub proof fn lemma_tag_forms()
    ensures
        p_stag() == tag_of(seq![0x3Eu32]),
        p_empty_elem_tag() == tag_of(seq![0x2Fu32, 0x3Eu32]),
{
    reveal_strlit(">");
    reveal_strlit("/>");
    assert(str(">") =~= seq![0x3Eu32]);
    assert(str("/>") =~= seq![0x2Fu32, 0x3Eu32]);
}

/// `S? cl` from `k`, where `a` is the first non-white-space position from `k`: it ends exactly
/// when `cl` is at `a`.
pub proof fn lemma_close_at(cl: Seq<u32>, t: Seq<u32>, k: int, a: int, e: int)
    requires
        closer(cl),
        0 <= k <= a <= t.len(),
        k <= e <= t.len(),
        forall|q: int| k <= q < a ==> space()(#[trigger] t[q]),
        a < t.len() ==> !space()(t[a]),
    ensures
        close_of(cl)(t.subrange(k, e)) == (e == a + cl.len() && t.subrange(a, e) == cl),
{
    let z = t.subrange(k, e);
    lemma_cat_lit_right(opt(p_s()), cl, z);
    if cl.len() <= z.len() {
        let w = z.subrange(0, z.len() - cl.len());
        lemma_plus_class(space(), w);
        assert(z.subrange(z.len() - cl.len(), z.len() as int) =~= t.subrange(e - cl.len(), e));
        if close_of(cl)(z) {
            // The white space before `cl` ends at `a`: `cl` starts with a non-space.
            assert(t.subrange(e - cl.len(), e)[0] == t[e - cl.len()]);
            assert(cl[0] == 0x3E || cl[0] == 0x2F);
            if e - cl.len() > a {
                assert(w[a - k] == t[a]);
            } else if e - cl.len() < a {
                assert(space()(t[e - cl.len()]));
            }
        }
        if e == a + cl.len() && t.subrange(a, e) == cl {
            assert forall|q: int| 0 <= q < w.len() implies space()(#[trigger] w[q]) by {
                assert(w[q] == t[k + q]);
            }
            assert(opt(p_s())(w));
        }
    }
}

/// The first piece of a non-empty run of `A`.
proof fn lemma_star_first(a: Lang, s: Seq<u32>) -> (p: int)
    requires
        in_star(a, s),
        s.len() > 0,
    ensures
        1 <= p <= s.len(),
        a(s.subrange(0, p)),
        in_star(a, s.subrange(p, s.len() as int)),
{
    choose|p: int| 1 <= p <= s.len() && #[trigger] a(s.subrange(0, p)) && in_star(a, s.subrange(p, s.len() as int))
}

/// One step of a tag's tail from `k`: with `a` the first non-white-space position, a tail either
/// closes at `a`, or starts with `S Attribute` whose attribute begins at `a > k`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_tail_step(cl: Seq<u32>, t: Seq<u32>, k: int, a: int, e: int) -> (p: int)
    requires
        closer(cl),
        0 <= k <= a <= t.len(),
        k <= e <= t.len(),
        forall|q: int| k <= q < a ==> space()(#[trigger] t[q]),
        a < t.len() ==> !space()(t[a]),
        tail_of(cl)(t.subrange(k, e)),
    ensures
        close_of(cl)(t.subrange(k, e)) || (k < a < p <= e && p_attribute()(t.subrange(a, p)) && tail_of(cl)(
            t.subrange(p, e),
        )),
{
    let q = lemma_mid(star(s_attr()), close_of(cl), t, k, e);
    if q == k {
        assert(t.subrange(k, e) =~= t.subrange(q, e));
        e
    } else {
        let u = t.subrange(k, q);
        let p1 = lemma_star_first(s_attr(), u);
        let piece = u.subrange(0, p1);
        assert(piece =~= t.subrange(k, k + p1));
        // `S Attribute`: the white space ends at the first non-space, `a`.
        let sa = lemma_mid(p_s(), p_attribute(), t, k, k + p1);
        lemma_plus_class(space(), t.subrange(k, sa));
        lemma_attribute_det(anything());
        assert(firsts(p_attribute(), name_start_char()));
        assert(p_attribute()(t.subrange(sa, k + p1)));
        assert(t.subrange(sa, k + p1)[0] == t[sa]);
        assert(p_name_start_char(t[sa]));
        if sa < a {
            assert(space()(t[sa]));
        } else if sa > a {
            assert(t.subrange(k, sa)[a - k] == t[a]);
        }
        assert(sa == a);
        // The rest of the run, then the close, is the tail from the attribute's end.
        let rest = u.subrange(p1, u.len() as int);
        assert(rest =~= t.subrange(k + p1, q));
        let w = t.subrange(k + p1, e);
        assert(w.subrange(0, q - k - p1) =~= rest);
        assert(w.subrange(q - k - p1, w.len() as int) =~= t.subrange(q, e));
        assert(tail_of(cl)(w));
        k + p1
    }
}

/// A run of `S Attribute` from `m` to `k`, then a close, is a tail from `m`.
proof fn lemma_tail_build(cl: Seq<u32>, t: Seq<u32>, m: int, k: int, e: int)
    requires
        0 <= m <= k <= e <= t.len(),
        in_star(s_attr(), t.subrange(m, k)),
        close_of(cl)(t.subrange(k, e)),
    ensures
        tail_of(cl)(t.subrange(m, e)),
{
    let y = t.subrange(m, e);
    assert(y.subrange(0, k - m) =~= t.subrange(m, k));
    assert(y.subrange(k - m, y.len() as int) =~= t.subrange(k, e));
}

/// A tag from `i` (`'<' Name tail`), with the name run ending at `m`, is the tail from `m`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_tag_at(cl: Seq<u32>, t: Seq<u32>, i: int, m: int, e: int)
    requires
        closer(cl),
        0 <= i,
        i + 1 < m <= t.len(),
        i <= e <= t.len(),
        t[i] == 0x3C,
        p_name_grammar()(t.subrange(i + 1, m)),
        longest_run(name_char(), t, i + 2, m),
    ensures
        tag_of(cl)(t.subrange(i, e)) == (m <= e && tail_of(cl)(t.subrange(m, e))),
{
    reveal_strlit("<");
    assert(str("<") =~= seq![0x3Cu32]);
    let y = t.subrange(i, e);
    lemma_cat_lit_left(str("<"), cat(p_name_grammar(), tail_of(cl)), y);
    lemma_name_grammar(t.subrange(i + 1, m));
    if e >= i + 1 {
        assert(y.subrange(0, 1) =~= seq![t[i]]);
        assert(y.subrange(1, y.len() as int) =~= t.subrange(i + 1, e));
    }
    if tag_of(cl)(y) {
        let mm = lemma_mid(p_name_grammar(), tail_of(cl), t, i + 1, e);
        lemma_name_grammar(t.subrange(i + 1, mm));
        if mm < m {
            // A tail starts with white space, `>` or `/`; t[mm] is a name character.
            assert(t.subrange(i + 1, m)[mm - i - 1] == t[mm]);
            let a = mm;
            assert(p_name_char(t[mm]));
            let p = lemma_tail_step(cl, t, mm, a, e);
            if close_of(cl)(t.subrange(mm, e)) {
                lemma_close_at(cl, t, mm, a, e);
                assert(t.subrange(a, e)[0] == t[a]);
            }
        } else if mm > m {
            assert(t.subrange(i + 1, mm)[m - i - 1] == t[m]);
        }
        assert(mm == m);
    }
    if m <= e && tail_of(cl)(t.subrange(m, e)) {
        let w = t.subrange(i + 1, e);
        assert(w.subrange(0, m - i - 1) =~= t.subrange(i + 1, m));
        assert(w.subrange(m - i - 1, w.len() as int) =~= t.subrange(m, e));
    }
}

/// The scan's facts at `k`: the `S Attribute` run from `m`, and every tail from `m` passes
/// through `k`.
pub open spec fn tail_inv(t: Seq<u32>, m: int, k: int) -> bool {
    &&& 0 <= m <= k <= t.len()
    &&& in_star(s_attr(), t.subrange(m, k))
    &&& forall|cl: Seq<u32>, e: int| closer(cl) && k <= e <= t.len() && #[trigger] tail_of(cl)(t.subrange(m, e))
        ==> tail_of(cl)(t.subrange(k, e))
    &&& forall|cl: Seq<u32>, e: int| closer(cl) && m <= e < k ==> !#[trigger] tail_of(cl)(t.subrange(m, e))
}

/// The two closers differ in their first character.
proof fn lemma_closers(cl: Seq<u32>)
    requires
        closer(cl),
    ensures
        cl.len() >= 1,
        cl[0] == 0x3E || cl[0] == 0x2F,
        cl[0] == 0x3E <==> cl == seq![0x3Eu32],
{
}

/// An attribute never starts with `>` or `/`.
proof fn lemma_attr_not_at(t: Seq<u32>, a: int, p: int)
    requires
        0 <= a < p <= t.len(),
        p_attribute()(t.subrange(a, p)),
    ensures
        t[a] != 0x3E && t[a] != 0x2F,
{
    lemma_attribute_det(anything());
    assert(firsts(p_attribute(), name_start_char()));
    assert(t.subrange(a, p)[0] == t[a]);
}

/// Every tail from `m` that ends at or after `k` is one of `cl` from `k` that closes at `a`, or
/// goes on with an attribute at `a > k`.
proof fn lemma_tail_from(cl: Seq<u32>, t: Seq<u32>, m: int, k: int, a: int, e: int) -> (p: int)
    requires
        closer(cl),
        tail_inv(t, m, k),
        k <= a <= t.len(),
        forall|q: int| k <= q < a ==> space()(#[trigger] t[q]),
        a < t.len() ==> !space()(t[a]),
        m <= e <= t.len(),
        tail_of(cl)(t.subrange(m, e)),
    ensures
        k <= e,
        (e == a + cl.len() && t.subrange(a, e) == cl) || (k < a < p <= e && p_attribute()(t.subrange(a, p))
            && tail_of(cl)(t.subrange(p, e))),
{
    if e < k {
        assert(!tail_of(cl)(t.subrange(m, e)));
    }
    assert(tail_of(cl)(t.subrange(k, e)));
    let p = lemma_tail_step(cl, t, k, a, e);
    if close_of(cl)(t.subrange(k, e)) {
        lemma_close_at(cl, t, k, a, e);
    }
    p
}

/// The scan closes at `a` with `cl`: the tag of `cl` ends just after it, and no tag of the other
/// closer starts at `i`.
proof fn lemma_tag_close(t: Seq<u32>, i: int, m: int, k: int, a: int, cl: Seq<u32>, other: Seq<u32>)
    requires
        closer(cl),
        closer(other),
        cl != other,
        0 <= i < m,
        tail_inv(t, m, k),
        k <= a,
        a + cl.len() <= t.len(),
        forall|q: int| k <= q < a ==> space()(#[trigger] t[q]),
        !space()(t[a]),
        t.subrange(a, a + cl.len()) == cl,
        forall|c: Seq<u32>, e: int| closer(c) && i <= e <= t.len() ==> #[trigger] tag_of(c)(t.subrange(i, e)) == (m <= e
            && tail_of(c)(t.subrange(m, e))),
    ensures
        tag_of(cl)(t.subrange(i, a + cl.len())),
        forall|e: int| i <= e <= t.len() && #[trigger] tag_of(cl)(t.subrange(i, e)) ==> e == a + cl.len(),
        forall|e: int| i <= e <= t.len() ==> !#[trigger] tag_of(other)(t.subrange(i, e)),
{
    lemma_closers(cl);
    lemma_closers(other);
    let j = a + cl.len();
    assert(t.subrange(a, j)[0] == t[a]);
    lemma_close_at(cl, t, k, a, j);
    lemma_tail_build(cl, t, m, k, j);
    assert(tag_of(cl)(t.subrange(i, j)));
    assert forall|e: int| i <= e <= t.len() && #[trigger] tag_of(cl)(t.subrange(i, e)) implies e == j by {
        let p = lemma_tail_from(cl, t, m, k, a, e);
        if !(e == a + cl.len() && t.subrange(a, e) == cl) {
            lemma_attr_not_at(t, a, p);
        }
    }
    assert forall|e: int| i <= e <= t.len() implies !#[trigger] tag_of(other)(t.subrange(i, e)) by {
        if tag_of(other)(t.subrange(i, e)) {
            let p = lemma_tail_from(other, t, m, k, a, e);
            if e == a + other.len() && t.subrange(a, e) == other {
                assert(t.subrange(a, e)[0] == t[a]);
            } else {
                lemma_attr_not_at(t, a, p);
            }
        }
    }
}

/// The scan is stuck at `a`: neither closer is there, and no attribute starts there (or there was
/// no white space before it). No tag starts at `i`.
proof fn lemma_tag_stuck(t: Seq<u32>, i: int, m: int, k: int, a: int, gt: Seq<u32>, sl: Seq<u32>)
    requires
        gt == seq![0x3Eu32],
        sl == seq![0x2Fu32, 0x3Eu32],
        0 <= i < m,
        tail_inv(t, m, k),
        k <= a <= t.len(),
        forall|q: int| k <= q < a ==> space()(#[trigger] t[q]),
        a < t.len() ==> !space()(t[a]),
        !(a < t.len() && t[a] == 0x3E),
        !(a + 2 <= t.len() && t[a] == 0x2F && t[a + 1] == 0x3E),
        a == k || forall|p: int| a <= p <= t.len() ==> !#[trigger] p_attribute()(t.subrange(a, p)),
        forall|c: Seq<u32>, e: int| closer(c) && i <= e <= t.len() ==> #[trigger] tag_of(c)(t.subrange(i, e)) == (m <= e
            && tail_of(c)(t.subrange(m, e))),
    ensures
        forall|e: int| i <= e <= t.len() ==> !#[trigger] tag_of(gt)(t.subrange(i, e)),
        forall|e: int| i <= e <= t.len() ==> !#[trigger] tag_of(sl)(t.subrange(i, e)),
{
    assert(closer(gt) && closer(sl));
    assert forall|cl: Seq<u32>, e: int| closer(cl) && i <= e <= t.len() implies !#[trigger] tag_of(cl)(
        t.subrange(i, e),
    ) by {
        if tag_of(cl)(t.subrange(i, e)) {
            let p = lemma_tail_from(cl, t, m, k, a, e);
            if e == a + cl.len() && t.subrange(a, e) == cl {
                assert(t.subrange(a, e)[0] == t[a]);
                if cl == sl {
                    assert(t.subrange(a, e)[1] == t[a + 1]);
                }
            }
        }
    }
}

/// The scan reads `S Attribute` from `k` to `p`, the attribute from `a`: the facts move to `p`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_tag_advance(t: Seq<u32>, m: int, k: int, a: int, p: int)
    requires
        tail_inv(t, m, k),
        k < a < p <= t.len(),
        forall|q: int| k <= q < a ==> space()(#[trigger] t[q]),
        !space()(t[a]),
        p_attribute()(t.subrange(a, p)),
        forall|e: int| a <= e <= t.len() && #[trigger] p_attribute()(t.subrange(a, e)) ==> e == p,
    ensures
        tail_inv(t, m, p),
{
    // The run grows by one piece.
    let piece = t.subrange(k, p);
    assert(piece.subrange(0, a - k) =~= t.subrange(k, a));
    assert(piece.subrange(a - k, piece.len() as int) =~= t.subrange(a, p));
    lemma_plus_class(space(), t.subrange(k, a));
    assert forall|q: int| 0 <= q < t.subrange(k, a).len() implies space()(#[trigger] t.subrange(k, a)[q]) by {
        assert(t.subrange(k, a)[q] == t[k + q]);
    }
    assert(p_s()(piece.subrange(0, a - k)));
    assert(p_attribute()(piece.subrange(a - k, piece.len() as int)));
    assert(s_attr()(piece));
    lemma_star_append(s_attr(), t.subrange(m, k), piece);
    assert(t.subrange(m, k) + piece =~= t.subrange(m, p));
    assert forall|cl: Seq<u32>, e: int| closer(cl) && p <= e <= t.len() && #[trigger] tail_of(cl)(t.subrange(m, e))
        implies tail_of(cl)(t.subrange(p, e)) by {
        let p2 = lemma_tail_from(cl, t, m, k, a, e);
        if e == a + cl.len() && t.subrange(a, e) == cl {
            lemma_attr_not_at(t, a, p);
            lemma_closers(cl);
            assert(t.subrange(a, e)[0] == t[a]);
        }
    }
    assert forall|cl: Seq<u32>, e: int| closer(cl) && m <= e < p implies !#[trigger] tail_of(cl)(t.subrange(m, e)) by {
        if tail_of(cl)(t.subrange(m, e)) && e >= k {
            let p2 = lemma_tail_from(cl, t, m, k, a, e);
            if e == a + cl.len() && t.subrange(a, e) == cl {
                lemma_attr_not_at(t, a, p);
                lemma_closers(cl);
                assert(t.subrange(a, e)[0] == t[a]);
            }
        }
    }
}

/// What a tag recognizer found from `i`: a start tag ending at `j` (`Some((j, false))`), an
/// empty-element tag ending at `j` (`Some((j, true))`), or neither.
pub open spec fn tag_found(t: Seq<u32>, i: int, r: Option<(usize, bool)>) -> bool {
    match r {
        Some((j, false)) => one_end(p_stag(), t, i, Some(j)) && one_end(p_empty_elem_tag(), t, i, None),
        Some((j, true)) => one_end(p_empty_elem_tag(), t, i, Some(j)) && one_end(p_stag(), t, i, None),
        None => one_end(p_stag(), t, i, None) && one_end(p_empty_elem_tag(), t, i, None),
    }
}

/// The parts of a tag found from `i` to `j`, closing with `cl`: `<`, the name `t[i + 1..m]`, the
/// attributes `v[lo..hi]` from `m`, and `S? cl` from where they end.
pub open spec fn tag_parts(t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int, cl: Seq<u32>, j: int) -> bool {
    &&& 0 <= i
    &&& i + 1 < m <= j <= t.len()
    &&& t[i] == 0x3C
    &&& p_name_grammar()(t.subrange(i + 1, m))
    &&& longest_run(name_char(), t, i + 2, m)
    &&& atts_tile(t, v, lo, hi, m)
    &&& closer(cl)
    &&& bd(v, lo, m, hi) <= j
    &&& close_of(cl)(t.subrange(bd(v, lo, m, hi), j))
}

/// The closing literal of a tag: `/>` for an empty-element tag, `>` for a start tag.
pub open spec fn cl_of(empty: bool) -> Seq<u32> {
    if empty {
        seq![0x2Fu32, 0x3Eu32]
    } else {
        seq![0x3Eu32]
    }
}

/// A run of attributes stays one when more are pushed after it.
pub proof fn lemma_tile_grow(t: Seq<u32>, v: Seq<Att>, w: Seq<Att>, lo: int, hi: int, m: int)
    requires
        atts_tile(t, v, lo, hi, m),
        w.len() >= v.len(),
        w.subrange(0, v.len() as int) == v,
    ensures
        atts_tile(t, w, lo, hi, m),
{
    assert forall|x: int| lo <= x < hi implies att_ok(t, bd(w, lo, m, x), #[trigger] w[x]) by {
        assert(w[x] == w.subrange(0, v.len() as int)[x]);
        assert(att_ok(t, bd(v, lo, m, x), v[x]));
        if x > lo {
            assert(w[x - 1] == w.subrange(0, v.len() as int)[x - 1]);
        }
    }
}

/// No attributes yet, from `m`.
proof fn lemma_tile_empty(t: Seq<u32>, v: Seq<Att>, m: int)
    requires
        0 <= m <= t.len(),
    ensures
        atts_tile(t, v, v.len() as int, v.len() as int, m),
        bd(v, v.len() as int, m, v.len() as int) == m,
{
}

/// An attribute read after white space from `k`.
proof fn lemma_att_make(t: Seq<u32>, k: int, a: Att)
    requires
        0 <= k < a.start < a.name_end <= a.end <= t.len(),
        forall|q: int| k <= q < a.start ==> space()(#[trigger] t[q]),
        p_name_grammar()(t.subrange(a.start as int, a.name_end as int)),
        longest_run(name_char(), t, a.start + 1, a.name_end as int),
        p_attribute()(t.subrange(a.start as int, a.end as int)),
        forall|e: int| a.start <= e <= t.len() && #[trigger] p_attribute()(t.subrange(a.start as int, e)) ==> e == a.end,
    ensures
        att_ok(t, k, a),
{
}

/// One more attribute, from white space at `k`.
proof fn lemma_tile_push(t: Seq<u32>, v: Seq<Att>, lo: int, m: int, k: int, a: Att)
    requires
        atts_tile(t, v, lo, v.len() as int, m),
        k == bd(v, lo, m, v.len() as int),
        att_ok(t, k, a),
    ensures
        atts_tile(t, v.push(a), lo, (v.len() + 1) as int, m),
        bd(v.push(a), lo, m, (v.len() + 1) as int) == a.end,
{
    let w = v.push(a);
    assert forall|x: int| lo <= x < v.len() + 1 implies att_ok(t, bd(w, lo, m, x), #[trigger] w[x]) by {
        if x < v.len() {
            assert(w[x] == v[x]);
            assert(att_ok(t, bd(v, lo, m, x), v[x]));
            if x > lo {
                assert(w[x - 1] == v[x - 1]);
            }
        } else {
            if x > lo {
                assert(w[x - 1] == v[x - 1]);
            }
        }
    }
}

/// [40] `STag` or [44] `EmptyElemTag` from `i`: `<`, a name, then `S Attribute` pieces until
/// `S? >` or `S? />`. At most fifteen steps per character plus five.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn rec_tag(t: &[u32], i: usize, atts: &mut Vec<Att>) -> (r: (Option<(usize, bool)>, usize, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        tag_found(t@, i as int, r.0),
        final(atts)@.len() >= old(atts)@.len(),
        final(atts)@.subrange(0, old(atts)@.len() as int) == old(atts)@,
        r.0 matches Some((j, empty)) ==> tag_parts(
            t@,
            i as int,
            r.1 as int,
            final(atts)@,
            old(atts)@.len() as int,
            final(atts)@.len() as int,
            cl_of(empty),
            j as int,
        ),
        match r.0 {
            Some((j, _)) => r.2@ <= 15 * (j - i) + 5,
            None => r.2@ <= 15 * (t@.len() - i) + 5,
        },
{
    hide(atts_tile);
    hide(att_ok);
    let ghost lo = atts@.len() as int;
    let ghost v0 = atts@;
    proof {
        assert(atts@.subrange(0, lo) =~= v0);
    }
    let ghost gt = seq![0x3Eu32];
    let ghost sl = seq![0x2Fu32, 0x3Eu32];
    proof {
        lemma_tag_forms();
        lemma_tags_det(anything());
        reveal(det2);
    }
    let n = t.len();
    if i >= n || t[i] != 0x3C {
        proof {
            assert forall|cl: Seq<u32>, k: int| closer(cl) && i <= k <= t@.len() implies !#[trigger] tag_of(cl)(
                t@.subrange(i as int, k),
            ) by {
                reveal_strlit("<");
                assert(str("<") =~= seq![0x3Cu32]);
                let y = t@.subrange(i as int, k);
                lemma_cat_lit_left(str("<"), cat(p_name_grammar(), tail_of(cl)), y);
                if tag_of(cl)(y) {
                    assert(y.subrange(0, 1)[0] == y[0]);
                }
            }
            assert(closer(gt) && closer(sl));
        }
        return (None, 0, Ghost(1));
    }
    let (nm, Ghost(c1)) = rec_name(t, i + 1);
    let m = match nm {
        Some(m) => m,
        None => {
            proof {
                assert forall|cl: Seq<u32>, k: int| closer(cl) && i <= k <= t@.len() implies !#[trigger] tag_of(cl)(
                    t@.subrange(i as int, k),
                ) by {
                    reveal_strlit("<");
                    assert(str("<") =~= seq![0x3Cu32]);
                    let y = t@.subrange(i as int, k);
                    lemma_cat_lit_left(str("<"), cat(p_name_grammar(), tail_of(cl)), y);
                    if tag_of(cl)(y) {
                        assert(y.subrange(1, y.len() as int) =~= t@.subrange(i + 1, k));
                        let mm = lemma_mid(p_name_grammar(), tail_of(cl), t@, i + 1, k);
                    }
                }
                assert(closer(gt) && closer(sl));
            }
            return (None, 0, Ghost(c1 + 1));
        },
    };
    proof {
        assert forall|cl: Seq<u32>, e: int| closer(cl) && i <= e <= t@.len() implies #[trigger] tag_of(cl)(
            t@.subrange(i as int, e),
        ) == (m <= e && tail_of(cl)(t@.subrange(m as int, e))) by {
            lemma_tag_at(cl, t@, i as int, m as int, e);
        }
        assert(t@.subrange(m as int, m as int).len() == 0);
        assert(closer(gt) && closer(sl));
        assert(tail_inv(t@, m as int, m as int));
        lemma_tile_empty(t@, atts@, m as int);
    }
    let mut k = m;
    let ghost mut cost: nat = c1 + 1;
    loop
        invariant
            n == t@.len(),
            i < m <= k <= n,
            gt == seq![0x3Eu32],
            sl == seq![0x2Fu32, 0x3Eu32],
            closer(gt) && closer(sl),
            tail_inv(t@, m as int, k as int),
            forall|cl: Seq<u32>, e: int| closer(cl) && i <= e <= t@.len() ==> #[trigger] tag_of(cl)(
                t@.subrange(i as int, e),
            ) == (m <= e && tail_of(cl)(t@.subrange(m as int, e))),
            cost <= 15 * (k - i) + 3,
            atts@.len() >= lo,
            atts@.subrange(0, lo) == v0,
            v0 == old(atts)@,
            lo == old(atts)@.len(),
            atts_tile(t@, atts@, lo, atts@.len() as int, m as int),
            k == bd(atts@, lo, m as int, atts@.len() as int),
            t@[i as int] == 0x3C,
            p_name_grammar()(t@.subrange(i + 1, m as int)),
            longest_run(name_char(), t@, i + 2, m as int),
        decreases n - k,
    {
        let (a, Ghost(c2)) = run_end(t, k, &is_space, Ghost(space()));
        // The iteration and the white-space scan.
        proof {
            cost = cost + c2 + 1;
        }
        if a < n && t[a] == 0x3E {
            proof {
                lemma_tag_forms();
                assert(t@.subrange(a as int, a + 1) =~= gt);
                lemma_tag_close(t@, i as int, m as int, k as int, a as int, gt, sl);
                lemma_close_at(gt, t@, k as int, a as int, a + 1);
            }
            return (Some((a + 1, false)), m, Ghost(cost));
        }
        if n - a >= 2 && t[a] == 0x2F && t[a + 1] == 0x3E {
            proof {
                lemma_tag_forms();
                assert(t@.subrange(a as int, a + 2) =~= sl);
                lemma_tag_close(t@, i as int, m as int, k as int, a as int, sl, gt);
                lemma_close_at(sl, t@, k as int, a as int, a + 2);
            }
            return (Some((a + 2, true)), m, Ghost(cost));
        }
        if a == k {
            proof {
                lemma_tag_forms();
                lemma_tag_stuck(t@, i as int, m as int, k as int, a as int, gt, sl);
            }
            return (None, m, Ghost(cost));
        }
        let (at, ne, Ghost(c3)) = rec_attribute(t, a);
        match at {
            None => {
                proof {
                    lemma_tag_forms();
                    lemma_tag_stuck(t@, i as int, m as int, k as int, a as int, gt, sl);
                }
                return (None, m, Ghost(cost + c3));
            },
            Some(p) => {
                proof {
                    lemma_tag_advance(t@, m as int, k as int, a as int, p as int);
                    let att = Att { start: a, name_end: ne, end: p };
                    lemma_att_make(t@, k as int, att);
                    lemma_tile_push(t@, atts@, lo, m as int, k as int, att);
                    cost = cost + c3 + 4;
                }
                let ghost before = atts@;
                atts.push(Att { start: a, name_end: ne, end: p });
                proof {
                    assert(atts@.subrange(0, lo) =~= before.subrange(0, lo));
                }
                k = p;
            },
        }
    }
}

// --- End tags ([42]) ----------------------------------------------------------------------------

/// `S? '>'`: white space, then `>` as the last character.
proof fn lemma_close_gt(z: Seq<u32>)
    ensures
        cat(opt(p_s()), lit(seq![0x3Eu32]))(z) == (z.len() >= 1 && z[z.len() - 1] == 0x3E && forall|q: int|
            0 <= q < z.len() - 1 ==> space()(#[trigger] z[q])),
{
    lemma_cat_lit_right(opt(p_s()), seq![0x3Eu32], z);
    if z.len() >= 1 {
        let w = z.subrange(0, z.len() - 1);
        lemma_plus_class(space(), w);
        assert(z.subrange(z.len() - 1, z.len() as int)[0] == z[z.len() - 1]);
        if z[z.len() - 1] == 0x3E {
            assert(z.subrange(z.len() - 1, z.len() as int) =~= seq![0x3Eu32]);
        }
        assert forall|q: int| 0 <= q < w.len() implies w[q] == #[trigger] z[q] by {}
    }
}

/// What an end tag from `i` must look like, given where its name run and the white space after
/// it end: `t[i..k]` is an `ETag` exactly when `>` is at `a` and `k` is just after it.
proof fn lemma_etag_at(t: Seq<u32>, i: int, m: int, a: int, k: int)
    requires
        0 <= i,
        i + 2 < m <= a <= t.len(),
        i <= k <= t.len(),
        t[i] == 0x3C && t[i + 1] == 0x2F,
        p_name_grammar()(t.subrange(i + 2, m)),
        longest_run(name_char(), t, i + 3, m),
        forall|q: int| m <= q < a ==> space()(#[trigger] t[q]),
        a < t.len() ==> !space()(t[a]),
    ensures
        p_etag()(t.subrange(i, k)) == (a < t.len() && t[a] == 0x3E && k == a + 1),
{
    reveal_strlit("</");
    reveal_strlit(">");
    assert(str("</") =~= seq![0x3Cu32, 0x2F]);
    assert(str(">") =~= seq![0x3Eu32]);
    let close = cat(opt(p_s()), lit(str(">")));
    let y = t.subrange(i, k);
    lemma_cat_lit_left(str("</"), cat(p_name_grammar(), close), y);
    lemma_name_grammar(t.subrange(i + 2, m));
    if k >= i + 2 {
        assert(y.subrange(0, 2) =~= t.subrange(i, i + 2));
        assert(t.subrange(i, i + 2) =~= seq![0x3Cu32, 0x2F]);
        assert(y.subrange(2, y.len() as int) =~= t.subrange(i + 2, k));
    }
    if p_etag()(y) {
        let mm = lemma_mid(p_name_grammar(), close, t, i + 2, k);
        lemma_name_grammar(t.subrange(i + 2, mm));
        lemma_close_gt(t.subrange(mm, k));
        if mm < m {
            assert(t.subrange(i + 2, m)[mm - i - 2] == t[mm]);
            assert(t.subrange(mm, k)[0] == t[mm]);
        } else if mm > m {
            assert(t.subrange(i + 2, mm)[m - i - 2] == t[m]);
        }
        assert(mm == m);
        let z = t.subrange(m, k);
        assert(z[z.len() - 1] == t[k - 1]);
        if k - 1 < a {
            assert(z[z.len() - 1] == t[k - 1]);
        } else if k - 1 > a {
            assert(z[a - m] == t[a]);
        }
    }
    if a < t.len() && t[a] == 0x3E && k == a + 1 {
        let z = t.subrange(m, k);
        lemma_close_gt(z);
        assert forall|q: int| 0 <= q < z.len() - 1 implies space()(#[trigger] z[q]) by {
            assert(z[q] == t[m + q]);
        }
        assert(z[z.len() - 1] == t[a]);
        assert(close(z));
        let w = t.subrange(i + 2, k);
        assert(w.subrange(0, m - i - 2) =~= t.subrange(i + 2, m));
        assert(w.subrange(m - i - 2, w.len() as int) =~= z);
        assert(cat(p_name_grammar(), close)(w));
    }
}

/// Production [42] `ETag` from `i`: `</`, a name, white space, `>`.
pub fn rec_etag(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_etag(), t@, i as int, r.0),
        cost_ok(r.0, r.1@, t@, i as int, 2, 6),
{
    proof {
        lemma_tags_det(anything());
        reveal(det2);
        reveal_strlit("</");
        reveal_strlit(">");
        assert(str("</") =~= seq![0x3Cu32, 0x2F]);
        assert(str(">") =~= seq![0x3Eu32]);
    }
    let open: [u32; 2] = [0x3C, 0x2F];
    let (found, Ghost(c0)) = has_at(t, i, open.as_slice());
    if !found {
        proof {
            assert forall|k: int| i <= k <= t@.len() implies !#[trigger] p_etag()(t@.subrange(i as int, k)) by {
                let y = t@.subrange(i as int, k);
                lemma_cat_lit_left(str("</"), cat(p_name_grammar(), cat(opt(p_s()), lit(str(">")))), y);
                if p_etag()(y) {
                    assert(y.subrange(0, 2) =~= t@.subrange(i as int, i + 2));
                    assert(open@ =~= seq![0x3Cu32, 0x2F]);
                }
            }
        }
        return (None, Ghost(c0));
    }
    let n = t.len();
    proof {
        assert(open@.len() == 2);
        assert(i + 2 <= n);
        assert(t@.subrange(i as int, i + 2)[0] == t@[i as int]);
        assert(t@.subrange(i as int, i + 2)[1] == t@[i + 1]);
    }
    let i2 = i + 2;
    let (nm, Ghost(c1)) = rec_name(t, i2);
    let m = match nm {
        Some(m) => m,
        None => {
            proof {
                assert forall|k: int| i <= k <= t@.len() implies !#[trigger] p_etag()(t@.subrange(i as int, k)) by {
                    let y = t@.subrange(i as int, k);
                    let close = cat(opt(p_s()), lit(str(">")));
                    lemma_cat_lit_left(str("</"), cat(p_name_grammar(), close), y);
                    if p_etag()(y) {
                        assert(y.subrange(2, y.len() as int) =~= t@.subrange(i + 2, k));
                        let mm = lemma_mid(p_name_grammar(), close, t@, i + 2, k);
                    }
                }
            }
            return (None, Ghost(c0 + c1));
        },
    };
    let (a, Ghost(c2)) = run_end(t, m, &is_space, Ghost(space()));
    proof {
        assert(n == t@.len());
        assert forall|k: int| i <= k <= t@.len() implies #[trigger] p_etag()(t@.subrange(i as int, k)) == (a < t@.len()
            && t@[a as int] == 0x3E && k == a + 1) by {
            lemma_etag_at(t@, i as int, m as int, a as int, k);
        }
    }
    if a < n && t[a] == 0x3E {
        (Some(a + 1), Ghost(c0 + c1 + c2))
    } else {
        (None, Ghost(c0 + c1 + c2))
    }
}

} // verus!
