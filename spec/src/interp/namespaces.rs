//! Checkers for Namespaces in XML 1.0 (Third Edition) (`crate::namespaces`): its productions,
//! and its four constraints over a raw tree given as events (`build::EventX`).

#[cfg(verus_only)]
use crate::cdata::any_char;
#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::attrs::AttX;
#[cfg(verus_only)]
use crate::interp::attrs::{attx, attxs};
use crate::interp::build::EventX;
#[cfg(verus_only)]
use crate::interp::build::{ev_view, evs};

#[cfg(verus_only)]
use crate::interp::content::{Event, ser_children, ser_node};
#[cfg(verus_only)]
use crate::interp::ends::is_ends;
use crate::interp::ends::{ends_alt, ends_cat, ends_cat_sep, ends_lit, matches};
use crate::interp::entities::{copy_slice, seq_eq};
#[cfg(verus_only)]
use crate::interp::grammar::{contains, free_of, lemma_cat_lit_left, lemma_contains};
#[cfg(verus_only)]
use crate::interp::names::lemma_name_grammar;
use crate::interp::names::{is_name_char, is_name_start_char};
use crate::interp::wends::{Ends, dense_of_fn, w_alt, w_cat, w_cat_sep, w_lit};
use crate::model::{Attribute, Misc, Name, NamespaceBinding};
#[cfg(verus_only)]
use crate::model::{Element, Node};
#[cfg(verus_only)]
use crate::names::*;
#[cfg(verus_only)]
use crate::namespaces::*;
use crate::rules::Rule;
#[cfg(verus_only)]
use crate::tree::{RawAttribute, RawElement, RawNode};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `s` has no colon.
pub open spec fn no_colon(s: Seq<u32>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != 0x3A
}

/// Every character of a `Name` is a `Char`.
proof fn lemma_name_chars(s: Seq<u32>)
    requires
        p_name(s),
    ensures
        forall|i: int| 0 <= i < s.len() ==> any_char()(#[trigger] s[i]),
{
    assert forall|i: int| 0 <= i < s.len() implies any_char()(#[trigger] s[i]) by {
        if i > 0 {
            assert(p_name_char(s[i]));
        }
    }
}

/// [4] `NCName` is a `Name` without a colon.
pub proof fn lemma_nc_name(s: Seq<u32>)
    ensures
        ns_p_nc_name()(s) == (p_name(s) && no_colon(s)),
{
    lemma_name_grammar(s);
    reveal_strlit(":");
    let t = str(":");
    assert(t =~= seq![0x3Au32]);
    lemma_contains(any_char(), t, s);
    if p_name(s) {
        lemma_name_chars(s);
        if contains(s, t) {
            let k = choose|k: int| 0 <= k && k + t.len() <= s.len() && #[trigger] s.subrange(k, k + t.len()) == t;
            assert(s.subrange(k, k + 1)[0] == s[k]);
        }
        if !no_colon(s) {
            let i = choose|i: int| 0 <= i < s.len() && #[trigger] s[i] == 0x3A;
            assert(s.subrange(i, i + 1) =~= t);
        }
    }
}

/// The index of the first colon in `s`, or `s.len()` when there is none.
pub fn first_colon(s: &[u32]) -> (r: usize)
    ensures
        r <= s@.len(),
        no_colon(s@.subrange(0, r as int)),
        r < s@.len() ==> s@[r as int] == 0x3A,
        r == s@.len() ==> no_colon(s@),
{
    let mut i: usize = 0;
    while i < s.len() && s[i] != 0x3A
        invariant
            i <= s@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] s@[j] != 0x3A,
        decreases s@.len() - i,
    {
        i += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < i implies #[trigger] s@.subrange(0, i as int)[j] != 0x3A by {
            assert(s@.subrange(0, i as int)[j] == s@[j]);
        }
    }
    i
}

/// The language `Char* ':' Char*`, which [4] `NCName` excludes.
pub open spec fn has_colon() -> Lang {
    cat(star(class(any_char())), cat(lit(str(":")), star(class(any_char()))))
}

/// Ends of `':'`.
fn ends_colon(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str(":")), r@),
{
    let t: [u32; 1] = [0x3A];
    proof {
        reveal_strlit(":");
        assert(t@ =~= str(":"));
    }
    ends_lit(s, k, t.as_slice())
}

/// `s[a..b]` has a colon.
pub open spec fn colon_in(s: Seq<u32>, a: int, b: int) -> bool {
    exists|t: int| a <= t < b && #[trigger] s[t] == 0x3A
}

/// Ends of [4] `NCName`.
pub fn ends_nc_name(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, ns_p_nc_name(), r@),
{
    dense_of_fn(s, k, &w_nc_name, Ghost(ns_p_nc_name()))
}

/// Windowed ends of [4] `NCName`: a `Name` with no colon (`lemma_nc_name`), so one scan of
/// name characters other than `:`.
pub fn w_nc_name(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, ns_p_nc_name(), r@),
{
    let n = s.len();
    if k < n && s[k] != 0x3A && is_name_start_char(s[k]) {
        let mut j: usize = k + 1;
        while j < n && s[j] != 0x3A && is_name_char(s[j])
            invariant
                k < j <= n,
                n == s@.len(),
                s@[k as int] != 0x3A,
                forall|t: int| k < t < j ==> #[trigger] s@[t] != 0x3A,
                forall|t: int| k < t < j ==> #[trigger] p_name_char(s@[t]),
            decreases n - j,
        {
            j += 1;
        }
        let r = Ends { n, lo: k + 1, bits: vec![true; j - k] };
        proof {
            assert forall|q: int| 0 <= q <= s@.len() implies (#[trigger] r@[q] <==> (k <= q && ns_p_nc_name()(s@.subrange(k as int, q)))) by {
                if k <= q {
                    let x = s@.subrange(k as int, q);
                    lemma_nc_name(x);
                    if k < q <= j {
                        assert forall|i: int| 1 <= i < x.len() implies #[trigger] p_name_char(x[i]) by {
                            assert(x[i] == s@[k + i]);
                        }
                        assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] != 0x3A by {
                            assert(x[i] == s@[k + i]);
                        }
                        assert(r.bits@[q - (k + 1)]);
                    } else if q > j {
                        assert(x[j - k] == s@[j as int]);
                        if j < n {
                            if s@[j as int] == 0x3A {
                                assert(!no_colon(x));
                            } else {
                                assert(!p_name_char(x[j - k]));
                            }
                        }
                    }
                }
            }
        }
        r
    } else {
        let r = Ends::empty(n);
        proof {
            assert forall|q: int| 0 <= q <= s@.len() implies (#[trigger] r@[q] <==> (k <= q && ns_p_nc_name()(s@.subrange(k as int, q)))) by {
                if k <= q {
                    let x = s@.subrange(k as int, q);
                    lemma_nc_name(x);
                    if x.len() > 0 {
                        assert(x[0] == s@[k as int]);
                        if s@[k as int] == 0x3A {
                            assert(!no_colon(x));
                        }
                    }
                }
            }
        }
        r
    }
}

/// Ends of [10] `Prefix`.
pub fn ends_prefix(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, ns_p_prefix(), r@),
{
    ends_nc_name(s, k)
}

/// Windowed ends of `':'`.
fn w_colon(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str(":")), r@),
{
    let t: [u32; 1] = [0x3A];
    proof {
        reveal_strlit(":");
        assert(t@ =~= str(":"));
    }
    w_lit(s, k, t.as_slice())
}

/// Windowed ends of `':' LocalPart`.
fn w_colon_local(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str(":")), ns_p_local_part()), r@),
{
    w_cat(s, k, &w_colon, &w_nc_name, Ghost(lit(str(":"))), Ghost(ns_p_local_part()))
}

/// Windowed ends of [7] `QName`.
pub fn w_qname(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, ns_p_qname(), r@),
{
    proof {
        reveal_strlit(":");
        assert forall|x: Seq<u32>| #[trigger] ns_p_prefix()(x) implies free_of(x, 0x3A) by {
            lemma_nc_name(x);
        }
        assert forall|x: Seq<u32>| #[trigger] cat(lit(str(":")), ns_p_local_part())(x) implies x.len() > 0 && x[0] == 0x3A by {
            let i = choose|i: int| 0 <= i <= x.len() && lit(str(":"))(x.subrange(0, i)) && ns_p_local_part()(x.subrange(i, x.len() as int));
            assert(x.subrange(0, i) == str(":"));
            assert(str(":").len() == 1 && str(":")[0] == 0x3A);
            assert(i == 1);
            assert(x.subrange(0, i)[0] == x[0]);
        }
    }
    let pre = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, ns_p_prefixed_name(), r@),
        {
            w_cat_sep(s, k, &w_nc_name, &w_colon_local, Ghost(ns_p_prefix()), Ghost(cat(lit(str(":")), ns_p_local_part())), 0x3A)
        };
    w_alt(s, k, &pre, &w_nc_name, Ghost(ns_p_prefixed_name()), Ghost(ns_p_unprefixed_name()))
}

/// Ends of [11] `LocalPart`.
pub fn ends_local_part(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, ns_p_local_part(), r@),
{
    ends_nc_name(s, k)
}

/// Ends of [9] `UnprefixedName`.
pub fn ends_unprefixed_name(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, ns_p_unprefixed_name(), r@),
{
    ends_local_part(s, k)
}

/// Ends of `':' LocalPart`.
fn ends_colon_local(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, cat(lit(str(":")), ns_p_local_part()), r@),
{
    ends_cat(s, k, &ends_colon, &ends_local_part, Ghost(lit(str(":"))), Ghost(ns_p_local_part()))
}

/// Ends of [8] `PrefixedName`.
pub fn ends_prefixed_name(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, ns_p_prefixed_name(), r@),
{
    proof {
        reveal_strlit(":");
        assert forall|x: Seq<u32>| #[trigger] ns_p_prefix()(x) implies free_of(x, 0x3A) by {
            lemma_nc_name(x);
        }
        assert forall|x: Seq<u32>| #[trigger] cat(lit(str(":")), ns_p_local_part())(x) implies x.len() > 0 && x[0] == 0x3A by {
            let i = choose|i: int| 0 <= i <= x.len() && lit(str(":"))(x.subrange(0, i)) && ns_p_local_part()(x.subrange(i, x.len() as int));
            assert(x.subrange(0, i) == str(":"));
            assert(str(":").len() == 1 && str(":")[0] == 0x3A);
            assert(i == 1);
            assert(x.subrange(0, i)[0] == x[0]);
        }
    }
    ends_cat_sep(s, k, &ends_prefix, &ends_colon_local, Ghost(ns_p_prefix()), Ghost(cat(lit(str(":")), ns_p_local_part())), 0x3A)
}

/// Ends of [7] `QName`.
pub fn ends_qname(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, ns_p_qname(), r@),
{
    dense_of_fn(s, k, &w_qname, Ghost(ns_p_qname()))
}

/// Executable check for production [4] `NCName`.
pub fn is_nc_name(s: &[u32]) -> (r: bool)
    ensures
        r == ns_p_nc_name()(s@),
{
    matches(s, &ends_nc_name, Ghost(ns_p_nc_name()))
}

/// Executable check for production [10] `Prefix`.
pub fn is_prefix(s: &[u32]) -> (r: bool)
    ensures
        r == ns_p_prefix()(s@),
{
    matches(s, &ends_prefix, Ghost(ns_p_prefix()))
}

/// Executable check for production [11] `LocalPart`.
pub fn is_local_part(s: &[u32]) -> (r: bool)
    ensures
        r == ns_p_local_part()(s@),
{
    matches(s, &ends_local_part, Ghost(ns_p_local_part()))
}

/// Executable check for production [9] `UnprefixedName`.
pub fn is_unprefixed_name(s: &[u32]) -> (r: bool)
    ensures
        r == ns_p_unprefixed_name()(s@),
{
    matches(s, &ends_unprefixed_name, Ghost(ns_p_unprefixed_name()))
}

/// [8] `PrefixedName` is `qname_parts` with a prefix.
proof fn lemma_prefixed_name(q: Seq<u32>)
    ensures
        ns_p_prefixed_name()(q) == exists|p: Seq<u32>, l: Seq<u32>| #[trigger] qname_parts(q, Some(p), l),
{
    reveal_strlit(":");
    let t = str(":");
    let b = cat(lit(t), ns_p_local_part());
    if ns_p_prefixed_name()(q) {
        let i = choose|i: int| 0 <= i <= q.len() && ns_p_prefix()(q.subrange(0, i)) && b(q.subrange(i, q.len() as int));
        let p = q.subrange(0, i);
        let r = q.subrange(i, q.len() as int);
        lemma_cat_lit_left(t, ns_p_local_part(), r);
        let l = r.subrange(1, r.len() as int);
        assert(r.subrange(0, 1) == t);
        assert(q =~= p + t + l);
        assert(qname_parts(q, Some(p), l));
    }
    if exists|p: Seq<u32>, l: Seq<u32>| #[trigger] qname_parts(q, Some(p), l) {
        let (p, l) = choose|p: Seq<u32>, l: Seq<u32>| #[trigger] qname_parts(q, Some(p), l);
        let i = p.len() as int;
        let r = q.subrange(i, q.len() as int);
        assert(q.subrange(0, i) =~= p);
        assert(r.subrange(0, 1) =~= t);
        assert(r.subrange(1, r.len() as int) =~= l);
        lemma_cat_lit_left(t, ns_p_local_part(), r);
    }
}

/// [7] `QName` holds of exactly the names with parts (`qname_parts`).
pub proof fn lemma_qname(q: Seq<u32>)
    ensures
        ns_p_qname()(q) == exists|p: Option<Seq<u32>>, l: Seq<u32>| #[trigger] qname_parts(q, p, l),
{
    lemma_prefixed_name(q);
    if ns_p_qname()(q) {
        if ns_p_prefixed_name()(q) {
            let (p, l) = choose|p: Seq<u32>, l: Seq<u32>| #[trigger] qname_parts(q, Some(p), l);
            assert(qname_parts(q, Some(p), l));
        } else {
            assert(qname_parts(q, None, q));
        }
    }
    if exists|p: Option<Seq<u32>>, l: Seq<u32>| #[trigger] qname_parts(q, p, l) {
        let (p, l) = choose|p: Option<Seq<u32>>, l: Seq<u32>| #[trigger] qname_parts(q, p, l);
        if p is Some {
            assert(qname_parts(q, Some(p->Some_0), l));
        }
    }
}

/// A qualified name has one set of parts: the prefix, if any, is what comes before its colon.
pub proof fn lemma_qname_parts_unique(q: Seq<u32>, p1: Option<Seq<u32>>, l1: Seq<u32>, p2: Option<Seq<u32>>, l2: Seq<u32>)
    requires
        qname_parts(q, p1, l1),
        qname_parts(q, p2, l2),
    ensures
        p1 == p2,
        l1 == l2,
{
    reveal_strlit(":");
    lemma_qname_parts_colon(q, p1, l1);
    lemma_qname_parts_colon(q, p2, l2);
    match (p1, p2) {
        (Some(a), Some(b)) => {
            if a.len() < b.len() {
                assert(b[a.len() as int] == q[a.len() as int]);
                lemma_nc_name(b);
            } else if b.len() < a.len() {
                assert(a[b.len() as int] == q[b.len() as int]);
                lemma_nc_name(a);
            }
            assert(a =~= q.subrange(0, a.len() as int));
            assert(b =~= q.subrange(0, b.len() as int));
            assert(l1 =~= q.subrange(a.len() as int + 1, q.len() as int));
            assert(l2 =~= q.subrange(b.len() as int + 1, q.len() as int));
        },
        (Some(a), None) => {
            lemma_nc_name(q);
            assert(q[a.len() as int] == 0x3A);
        },
        (None, Some(b)) => {
            lemma_nc_name(q);
            assert(q[b.len() as int] == 0x3A);
        },
        (None, None) => {},
    }
}

/// Where the colon of a prefixed name is.
proof fn lemma_qname_parts_colon(q: Seq<u32>, p: Option<Seq<u32>>, l: Seq<u32>)
    requires
        qname_parts(q, p, l),
    ensures
        p is Some ==> p->Some_0.len() < q.len() && q[p->Some_0.len() as int] == 0x3A
            && (forall|i: int| 0 <= i < p->Some_0.len() ==> q[i] == #[trigger] p->Some_0[i])
            && l.len() == q.len() - p->Some_0.len() - 1
            && (forall|i: int| 0 <= i < l.len() ==> q[p->Some_0.len() + 1 + i] == #[trigger] l[i]),
{
    reveal_strlit(":");
    if p is Some {
        let a = p->Some_0;
        assert(q == a + str(":") + l);
        assert(q[a.len() as int] == str(":")[0]);
        assert forall|i: int| 0 <= i < l.len() implies q[a.len() + 1 + i] == #[trigger] l[i] by {
            assert((a + str(":") + l)[a.len() + 1 + i] == l[i]);
        }
    }
}

/// The parts of a qualified name, as `qname_parts` relates them, as owned vectors.
pub open spec fn parts_view(r: XN) -> (Option<Seq<u32>>, Seq<u32>) {
    (
        match r.0 {
            Some(p) => Some(p@),
            None => None,
        },
        r.1@,
    )
}

/// Executable: the parts of the qualified name `q` (`qname_parts`), or `None` when `q` is not a
/// [7] `QName`.
pub fn qname_parts_of(q: &[u32]) -> (r: Option<XN>)
    ensures
        match r {
            Some(t) => qname_parts(q@, parts_view(t).0, parts_view(t).1),
            None => forall|p: Option<Seq<u32>>, l: Seq<u32>| !#[trigger] qname_parts(q@, p, l),
        },
{
    let k = first_colon(q);
    if k == q.len() {
        if is_nc_name(q) {
            return Some((None, copy_slice(q)));
        }
        proof {
            assert forall|p: Option<Seq<u32>>, l: Seq<u32>| !#[trigger] qname_parts(q@, p, l) by {
                if qname_parts(q@, p, l) {
                    lemma_qname_parts_colon(q@, p, l);
                }
            }
        }
        return None;
    }
    let p = slice_subrange(q, 0, k);
    let l = slice_subrange(q, k + 1, q.len());
    if is_prefix(p) && is_local_part(l) {
        proof {
            reveal_strlit(":");
            assert(q@ =~= p@ + str(":") + l@);
        }
        return Some((Some(copy_slice(p)), copy_slice(l)));
    }
    proof {
        assert forall|p2: Option<Seq<u32>>, l2: Seq<u32>| !#[trigger] qname_parts(q@, p2, l2) by {
            if qname_parts(q@, p2, l2) {
                lemma_qname_parts_colon(q@, p2, l2);
                if p2 is None {
                    lemma_nc_name(q@);
                } else {
                    let a = p2->Some_0;
                    if a.len() > k {
                        assert(a[k as int] == q@[k as int]);
                        lemma_nc_name(a);
                    } else if a.len() < k {
                        assert(q@.subrange(0, k as int)[a.len() as int] == q@[a.len() as int]);
                    }
                    assert(a =~= p@);
                    assert(l2 =~= l@);
                }
            }
        }
    }
    None
}

/// Executable check for production [7] `QName`.
pub fn is_qname(q: &[u32]) -> (r: bool)
    ensures
        r == ns_p_qname()(q@),
{
    matches(q, &ends_qname, Ghost(ns_p_qname()))
}

/// Executable check for production [7] `QName`, through its parts (`qname_parts_of`): linear in
/// the length of `q`, where the matcher (`is_qname`) is quadratic.
pub fn is_qname_by_parts(q: &[u32]) -> (r: bool)
    ensures
        r == ns_p_qname()(q@),
{
    proof {
        lemma_qname(q@);
    }
    let parts = qname_parts_of(q);
    proof {
        if parts is Some {
            let t = parts->Some_0;
            assert(qname_parts(q@, parts_view(t).0, parts_view(t).1));
        }
    }
    parts.is_some()
}

/// Executable check for production [8] `PrefixedName`.
pub fn is_prefixed_name(q: &[u32]) -> (r: bool)
    ensures
        r == ns_p_prefixed_name()(q@),
{
    matches(q, &ends_prefixed_name, Ghost(ns_p_prefixed_name()))
}

/// Ends of [3] `DefaultAttName`.
pub fn ends_default_att_name(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, ns_p_default_att_name(), r@),
{
    let t: [u32; 5] = [0x78, 0x6D, 0x6C, 0x6E, 0x73];
    proof {
        reveal_strlit("xmlns");
        assert(t@ =~= str("xmlns"));
    }
    ends_lit(s, k, t.as_slice())
}

/// Ends of `'xmlns:'`.
fn ends_xmlns_colon(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("xmlns:")), r@),
{
    let t: [u32; 6] = [0x78, 0x6D, 0x6C, 0x6E, 0x73, 0x3A];
    proof {
        reveal_strlit("xmlns:");
        assert(t@ =~= str("xmlns:"));
    }
    ends_lit(s, k, t.as_slice())
}

/// Ends of [2] `PrefixedAttName`.
pub fn ends_prefixed_att_name(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, ns_p_prefixed_att_name(), r@),
{
    ends_cat(s, k, &ends_xmlns_colon, &ends_nc_name, Ghost(lit(str("xmlns:"))), Ghost(ns_p_nc_name()))
}

/// Ends of [1] `NSAttName`.
pub fn ends_ns_att_name(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, ns_p_ns_att_name(), r@),
{
    ends_alt(s, k, &ends_prefixed_att_name, &ends_default_att_name, Ghost(ns_p_prefixed_att_name()), Ghost(ns_p_default_att_name()))
}

/// Executable check for production [3] `DefaultAttName`.
pub fn is_default_att_name(s: &[u32]) -> (r: bool)
    ensures
        r == ns_p_default_att_name()(s@),
{
    matches(s, &ends_default_att_name, Ghost(ns_p_default_att_name()))
}

/// Executable check for production [2] `PrefixedAttName`.
pub fn is_prefixed_att_name(s: &[u32]) -> (r: bool)
    ensures
        r == ns_p_prefixed_att_name()(s@),
{
    matches(s, &ends_prefixed_att_name, Ghost(ns_p_prefixed_att_name()))
}

/// Executable check for production [1] `NSAttName`.
pub fn is_ns_att_name(s: &[u32]) -> (r: bool)
    ensures
        r == ns_p_ns_att_name()(s@),
{
    matches(s, &ends_ns_att_name, Ghost(ns_p_ns_att_name()))
}


// --- Scope over events --------------------------------------------------------------------------

/// The events `es` pass `c` at every start tag, read with the bindings `env` in scope and the
/// lengths `marks` that `env` returns to at each open element's end tag.
pub open spec fn ev_ok(c: ElemCheck, env: Seq<Binding>, marks: Seq<nat>, es: Seq<Event>) -> bool
    decreases es.len(),
{
    if es.len() == 0 {
        true
    } else {
        let rest = es.subrange(1, es.len() as int);
        match es[0] {
            Event::Start(n, a) => {
                let env2 = env + decls_of(a);
                c(env2, n, a) && ev_ok(c, env2, marks.push(env.len()), rest)
            },
            Event::End => marks.len() > 0 && ev_ok(c, env.subrange(0, marks.last() as int), marks.drop_last(), rest),
            _ => ev_ok(c, env, marks, rest),
        }
    }
}

/// An element's events, followed by `rest`, pass `c` exactly when the element's tree does and
/// `rest` does.
pub proof fn lemma_ev_elem(c: ElemCheck, env: Seq<Binding>, marks: Seq<nat>, e: RawElement, rest: Seq<Event>)
    ensures
        ev_ok(c, env, marks, ser_node(RawNode::Element(e)) + rest) == (elem_all(c, env, e) && ev_ok(c, env, marks, rest)),
    decreases e, e.children.len() + 1,
{
    hide(ns_name);
    hide(ns_attributes);
    hide(ns_decl_attributes);
    hide(in_scope);
    hide(decls_of);
    let n = RawNode::Element(e);
    let env2 = env + decls_of(e.attributes);
    let m2 = marks.push(env.len());
    let body = ser_children(n, e.children.len());
    let tail = seq![Event::End] + rest;
    lemma_ev_children(c, env2, m2, e, e.children.len(), tail);
    let all = ser_node(n) + rest;
    assert(ser_node(n) == seq![Event::Start(e.name, e.attributes)] + body + seq![Event::End]);
    assert(all.subrange(1, all.len() as int) =~= body + tail);
    assert(all[0] == Event::Start(e.name, e.attributes));
    assert(tail[0] == Event::End);
    assert(env2.subrange(0, env.len() as int) =~= env);
    assert(m2.drop_last() =~= marks);
    assert(tail.subrange(1, tail.len() as int) =~= rest);
}

/// The events of the first `k` children of `e`, followed by `rest`, pass `c` exactly when their
/// trees do and `rest` does.
pub proof fn lemma_ev_children(c: ElemCheck, env: Seq<Binding>, marks: Seq<nat>, e: RawElement, k: nat, rest: Seq<Event>)
    requires
        k <= e.children.len(),
    ensures
        ev_ok(c, env, marks, ser_children(RawNode::Element(e), k) + rest) == (children_all(c, env, e, k) && ev_ok(c, env, marks, rest)),
    decreases e, k,
{
    let n = RawNode::Element(e);
    if k == 0 {
        assert(ser_children(n, 0) + rest =~= rest);
    } else {
        let ch = e.children[k - 1];
        let sn = ser_node(ch);
        lemma_ev_children(c, env, marks, e, (k - 1) as nat, sn + rest);
        assert(ser_children(n, k) + rest =~= ser_children(n, (k - 1) as nat) + (sn + rest));
        let l = sn + rest;
        match ch {
            RawNode::Element(d) => {
                lemma_ev_elem(c, env, marks, d, rest);
            },
            RawNode::Text(t) => {
                assert(l.subrange(1, l.len() as int) =~= rest);
            },
            RawNode::Comment(t) => {
                assert(l.subrange(1, l.len() as int) =~= rest);
            },
            RawNode::Pi(t, d) => {
                assert(l.subrange(1, l.len() as int) =~= rest);
            },
        }
    }
}

// --- elem_all, quantified ----------------------------------------------------------------------

/// The element reached from `e` by the path `p` of child indices, if every step lands on an
/// element.
pub open spec fn elem_at(e: RawElement, p: Seq<nat>) -> Option<RawElement>
    decreases p.len(),
{
    if p.len() == 0 {
        Some(e)
    } else if p[0] < e.children.len() && e.children[p[0] as int] is Element {
        elem_at(e.children[p[0] as int]->Element_0, p.drop_first())
    } else {
        None
    }
}

/// The bindings in scope at the element reached from `e` by `p`, its own declarations included,
/// when `env` is in scope at `e` before its declarations: `env`, then the declarations of each
/// element on the way down.
pub open spec fn env_at(env: Seq<Binding>, e: RawElement, p: Seq<nat>) -> Seq<Binding>
    decreases p.len(),
{
    let env2 = env + decls_of(e.attributes);
    if p.len() != 0 && p[0] < e.children.len() && e.children[p[0] as int] is Element {
        env_at(env2, e.children[p[0] as int]->Element_0, p.drop_first())
    } else {
        env2
    }
}

/// `children_all` holds of the first `k` children exactly when each element among them passes
/// `elem_all`.
pub proof fn lemma_children_all_iff(c: ElemCheck, env: Seq<Binding>, e: RawElement, k: nat)
    requires
        k <= e.children.len(),
    ensures
        children_all(c, env, e, k) <==> forall|j: int|
            0 <= j < k && #[trigger] e.children[j] is Element ==> elem_all(c, env, e.children[j]->Element_0),
    decreases k,
{
    if k > 0 {
        lemma_children_all_iff(c, env, e, (k - 1) as nat);
    }
}

/// `elem_all`, stated without recursion: `c` holds at every element `d` in the tree of `e`, with
/// the bindings in scope at `d` (`env_at`), and `d`'s own name and attributes.
pub proof fn lemma_elem_all_iff(c: ElemCheck, env: Seq<Binding>, e: RawElement)
    ensures
        elem_all(c, env, e) <==> forall|p: Seq<nat>|
            #[trigger] elem_at(e, p) is Some ==> c(env_at(env, e, p), elem_at(e, p)->Some_0.name, elem_at(e, p)->Some_0.attributes),
    decreases e,
{
    let env2 = env + decls_of(e.attributes);
    let n = e.children.len();
    lemma_children_all_iff(c, env2, e, n);
    let e0 = Seq::<nat>::empty();
    assert(elem_at(e, e0) == Some(e));
    assert(env_at(env, e, e0) == env2);
    assert forall|j: int| 0 <= j < n && #[trigger] e.children[j] is Element implies (elem_all(c, env2, e.children[j]->Element_0)
        <==> forall|q: Seq<nat>| #[trigger] elem_at(e.children[j]->Element_0, q) is Some ==> c(
            env_at(env2, e.children[j]->Element_0, q),
            elem_at(e.children[j]->Element_0, q)->Some_0.name,
            elem_at(e.children[j]->Element_0, q)->Some_0.attributes,
        )) by {
        let d = e.children[j]->Element_0;
        assert(e.children[j] == RawNode::Element(d));
        lemma_elem_all_iff(c, env2, d);
    }
    let all_p = forall|p: Seq<nat>|
        #[trigger] elem_at(e, p) is Some ==> c(env_at(env, e, p), elem_at(e, p)->Some_0.name, elem_at(e, p)->Some_0.attributes);
    if elem_all(c, env, e) {
        assert forall|p: Seq<nat>| #[trigger] elem_at(e, p) is Some implies c(
            env_at(env, e, p),
            elem_at(e, p)->Some_0.name,
            elem_at(e, p)->Some_0.attributes,
        ) by {
            if p.len() > 0 {
                let j = p[0] as int;
                let d = e.children[j]->Element_0;
                let q = p.drop_first();
                assert(elem_at(e, p) == elem_at(d, q));
                assert(env_at(env, e, p) == env_at(env2, d, q));
                assert(elem_at(d, q) is Some);
            }
        }
    }
    if all_p {
        assert(c(env2, e.name, e.attributes));
        assert forall|j: int| 0 <= j < n && #[trigger] e.children[j] is Element implies elem_all(c, env2, e.children[j]->Element_0) by {
            let d = e.children[j]->Element_0;
            assert forall|q: Seq<nat>| #[trigger] elem_at(d, q) is Some implies c(
                env_at(env2, d, q),
                elem_at(d, q)->Some_0.name,
                elem_at(d, q)->Some_0.attributes,
            ) by {
                let p = seq![j as nat] + q;
                assert(p.drop_first() =~= q);
                assert(elem_at(e, p) == elem_at(d, q));
                assert(env_at(env, e, p) == env_at(env2, d, q));
            }
        }
    }
}

// --- Executable bindings --------------------------------------------------------------------------

/// An executable binding.
pub type BX = (Option<Vec<u32>>, Vec<u32>);

/// The executable parts of a qualified name: its prefix, if any, and its local part.
pub type XN = (Option<Vec<u32>>, Vec<u32>);

/// An optional string's view.
pub open spec fn ov(o: Option<Vec<u32>>) -> Option<Seq<u32>> {
    match o {
        Some(p) => Some(p@),
        None => None,
    }
}

/// The binding a `BX` stands for.
pub open spec fn bview(b: BX) -> Binding {
    (ov(b.0), b.1@)
}

/// The bindings `BX`s stand for.
pub open spec fn envv(v: Seq<BX>) -> Seq<Binding> {
    v.map_values(|b: BX| bview(b))
}

/// `xml`.
fn xml_x() -> (r: Vec<u32>)
    ensures
        r@ == str("xml"),
{
    let r = vec![0x78, 0x6D, 0x6C];
    proof {
        reveal_strlit("xml");
        assert(r@ =~= str("xml"));
    }
    r
}

/// `xmlns`.
fn xmlns_x() -> (r: Vec<u32>)
    ensures
        r@ == str("xmlns"),
{
    let r = vec![0x78, 0x6D, 0x6C, 0x6E, 0x73];
    proof {
        reveal_strlit("xmlns");
        assert(r@ =~= str("xmlns"));
    }
    r
}

/// The `xml` namespace name.
fn xml_ns_x() -> (r: Vec<u32>)
    ensures
        r@ == xml_ns(),
{
    // http://www.w3.org/XML/1998/namespace
    let r = vec![
        0x68, 0x74, 0x74, 0x70, 0x3A, 0x2F, 0x2F, 0x77, 0x77, 0x77, 0x2E, 0x77, 0x33, 0x2E, 0x6F, 0x72, 0x67, 0x2F, 0x58, 0x4D, 0x4C, 0x2F,
        0x31, 0x39, 0x39, 0x38, 0x2F, 0x6E, 0x61, 0x6D, 0x65, 0x73, 0x70, 0x61, 0x63, 0x65,
    ];
    proof {
        reveal_strlit("http://www.w3.org/XML/1998/namespace");
        assert(r@ =~= xml_ns());
    }
    r
}

/// The `xmlns` namespace name.
fn xmlns_ns_x() -> (r: Vec<u32>)
    ensures
        r@ == xmlns_ns(),
{
    // http://www.w3.org/2000/xmlns/
    let r = vec![
        0x68, 0x74, 0x74, 0x70, 0x3A, 0x2F, 0x2F, 0x77, 0x77, 0x77, 0x2E, 0x77, 0x33, 0x2E, 0x6F, 0x72, 0x67, 0x2F, 0x32, 0x30, 0x30, 0x30,
        0x2F, 0x78, 0x6D, 0x6C, 0x6E, 0x73, 0x2F,
    ];
    proof {
        reveal_strlit("http://www.w3.org/2000/xmlns/");
        assert(r@ =~= xmlns_ns());
    }
    r
}

/// Executable `root_env`.
pub fn root_env_x() -> (r: Vec<BX>)
    ensures
        envv(r@) == root_env(),
{
    let r = vec![(Some(xml_x()), xml_ns_x())];
    proof {
        assert(envv(r@) =~= root_env());
    }
    r
}

/// Executable `ns_decl`.
pub fn ns_decl_x(a: &[u32]) -> (r: Option<Option<Vec<u32>>>)
    ensures
        match r {
            Some(p) => ns_decl(a@) == Some(ov(p)),
            None => ns_decl(a@) is None,
        },
{
    if is_default_att_name(a) {
        return Some(None);
    }
    if is_prefixed_att_name(a) {
        proof {
            reveal_strlit("xmlns:");
            lemma_cat_lit_left(str("xmlns:"), ns_p_nc_name(), a@);
        }
        return Some(Some(copy_slice(slice_subrange(a, 6, a.len()))));
    }
    None
}

/// Executable `decls_of`.
pub fn decls_x(atts: &[AttX]) -> (r: Vec<BX>)
    ensures
        envv(r@) == decls_of(attxs(atts@)),
{
    let ghost av = attxs(atts@);
    let mut r: Vec<BX> = Vec::new();
    let mut i: usize = 0;
    proof {
        assert(av.subrange(0, 0) =~= Seq::<RawAttribute>::empty());
        assert(envv(r@) =~= Seq::<Binding>::empty());
    }
    while i < atts.len()
        invariant
            av == attxs(atts@),
            i <= atts@.len(),
            envv(r@) == decls_of(av.subrange(0, i as int)),
        decreases atts@.len() - i,
    {
        let ghost r0 = r@;
        let d = ns_decl_x(atts[i].0.as_slice());
        proof {
            let s1 = av.subrange(0, i as int + 1);
            assert(s1.drop_last() =~= av.subrange(0, i as int));
            assert(s1.last() == attx(atts@[i as int]));
        }
        if let Some(p) = d {
            r.push((p, copy_slice(atts[i].1.as_slice())));
            proof {
                assert(envv(r@) =~= envv(r0).push(bview(r@.last())));
            }
        }
        i += 1;
    }
    proof {
        assert(av.subrange(0, atts@.len() as int) =~= av);
    }
    r
}

/// Executable `lookup` of a prefix: the index of the binding that wins.
pub fn lookup_x(env: &[BX], p: &[u32]) -> (r: Option<usize>)
    ensures
        match r {
            Some(i) => i < env@.len() && lookup(envv(env@), Some(p@)) == Some(env@[i as int].1@),
            None => lookup(envv(env@), Some(p@)) is None,
        },
{
    let ghost ev = envv(env@);
    let mut j: usize = env.len();
    proof {
        assert(ev.subrange(0, j as int) =~= ev);
    }
    while j > 0
        invariant
            ev == envv(env@),
            j <= env@.len(),
            lookup(ev, Some(p@)) == lookup(ev.subrange(0, j as int), Some(p@)),
        decreases j,
    {
        let ghost s = ev.subrange(0, j as int);
        proof {
            assert(s.drop_last() =~= ev.subrange(0, j as int - 1));
            assert(s.last() == bview(env@[j as int - 1]));
        }
        let hit = match &env[j - 1].0 {
            Some(q) => seq_eq(q.as_slice(), p),
            None => false,
        };
        if hit {
            return Some(j - 1);
        }
        j -= 1;
    }
    None
}

/// Executable `reserved_ok`.
fn reserved_ok_x(b: &BX) -> (r: bool)
    ensures
        r == reserved_ok(bview(*b)),
{
    let xml = xml_x();
    let xmlns = xmlns_x();
    let (is_xml, is_xmlns) = match &b.0 {
        Some(p) => (seq_eq(p.as_slice(), xml.as_slice()), seq_eq(p.as_slice(), xmlns.as_slice())),
        None => (false, false),
    };
    let to_xml = seq_eq(b.1.as_slice(), xml_ns_x().as_slice());
    let to_xmlns = seq_eq(b.1.as_slice(), xmlns_ns_x().as_slice());
    (if is_xml { to_xml } else { !to_xml }) && !is_xmlns && !to_xmlns
}

/// The prefix of `q`, if it is a qualified name with one.
#[allow(unused_variables)]
fn prefix_of(q: &[u32]) -> (r: Option<Vec<u32>>)
    ensures
        match r {
            Some(p) => exists|l: Seq<u32>| #[trigger] qname_parts(q@, Some(p@), l),
            None => forall|p: Seq<u32>, l: Seq<u32>| !#[trigger] qname_parts(q@, Some(p), l),
        },
        r is Some ==> forall|p: Seq<u32>, l: Seq<u32>| #[trigger] qname_parts(q@, Some(p), l) ==> p == r->Some_0@,
{
    match qname_parts_of(q) {
        Some((Some(p), l)) => {
            proof {
                assert(qname_parts(q@, Some(p@), l@));
                assert forall|p2: Seq<u32>, l2: Seq<u32>| #[trigger] qname_parts(q@, Some(p2), l2) implies p2 == p@ by {
                    lemma_qname_parts_unique(q@, Some(p2), l2, Some(p@), l@);
                }
            }
            Some(p)
        },
        Some((None, l)) => {
            proof {
                assert(qname_parts(q@, None, l@));
                assert forall|p2: Seq<u32>, l2: Seq<u32>| !#[trigger] qname_parts(q@, Some(p2), l2) by {
                    if qname_parts(q@, Some(p2), l2) {
                        lemma_qname_parts_unique(q@, Some(p2), l2, None, l@);
                    }
                }
            }
            None
        },
        None => None,
    }
}

/// Executable `prefix_declared`.
fn prefix_declared_x(env: &[BX], q: &[u32]) -> (r: bool)
    ensures
        r == prefix_declared(envv(env@), q@),
{
    match prefix_of(q) {
        Some(p) => {
            let skip = seq_eq(p.as_slice(), xml_x().as_slice()) || seq_eq(p.as_slice(), xmlns_x().as_slice());
            let r = skip || lookup_x(env, p.as_slice()).is_some();
            proof {
                let l = choose|l: Seq<u32>| #[trigger] qname_parts(q@, Some(p@), l);
                assert(qname_parts(q@, Some(p@), l));
            }
            r
        },
        None => true,
    }
}

/// An executable expanded name: the index of the binding whose value is the namespace name, if
/// any, and the local name. The index keeps the namespace name in the bindings, not copied.
pub type XI = (Option<usize>, Vec<u32>);

/// The expanded name an `XI` stands for, with the bindings `env`.
pub open spec fn xv(env: Seq<BX>, x: XI) -> (Option<Seq<u32>>, Seq<u32>) {
    (
        match x.0 {
            Some(i) => Some(env[i as int].1@),
            None => None,
        },
        x.1@,
    )
}

/// Executable `att_expanded`: the expanded name of an attribute named `q`, if it has one.
fn att_expanded_x(env: &[BX], q: &[u32]) -> (r: Option<XI>)
    ensures
        r matches Some(x) ==> (x.0 matches Some(i) ==> i < env@.len()),
        match r {
            Some(x) => forall|y: (Option<Seq<u32>>, Seq<u32>)| #[trigger] att_expanded(envv(env@), q@, y) <==> y == xv(env@, x),
            None => forall|y: (Option<Seq<u32>>, Seq<u32>)| !#[trigger] att_expanded(envv(env@), q@, y),
        },
{
    let ghost ev = envv(env@);
    match qname_parts_of(q) {
        None => {
            proof {
                assert forall|y: (Option<Seq<u32>>, Seq<u32>)| !#[trigger] att_expanded(ev, q@, y) by {
                    if att_expanded(ev, q@, y) {
                        let (p2, l2) = choose|p2: Option<Seq<u32>>, l2: Seq<u32>| #[trigger] qname_parts(q@, p2, l2);
                    }
                }
            }
            None
        },
        Some((None, l)) => {
            let x: XI = (None, l);
            proof {
                assert(qname_parts(q@, None, x.1@));
                assert forall|y: (Option<Seq<u32>>, Seq<u32>)| #[trigger] att_expanded(ev, q@, y) <==> y == xv(env@, x) by {
                    if att_expanded(ev, q@, y) {
                        let (p2, l2) = choose|p2: Option<Seq<u32>>, l2: Seq<u32>|
                            #[trigger] qname_parts(q@, p2, l2) && match p2 {
                                Some(p) => lookup(ev, Some(p)) is Some && y == (lookup(ev, Some(p)), l2),
                                None => y == (None::<Seq<u32>>, l2),
                            };
                        lemma_qname_parts_unique(q@, p2, l2, None, x.1@);
                    }
                    if y == xv(env@, x) {
                        assert(qname_parts(q@, None, x.1@));
                    }
                }
            }
            Some(x)
        },
        Some((Some(p), l)) => {
            proof {
                assert(qname_parts(q@, Some(p@), l@));
            }
            match lookup_x(env, p.as_slice()) {
                None => {
                    proof {
                        assert forall|y: (Option<Seq<u32>>, Seq<u32>)| !#[trigger] att_expanded(ev, q@, y) by {
                            if att_expanded(ev, q@, y) {
                                let (p2, l2) = choose|p2: Option<Seq<u32>>, l2: Seq<u32>|
                                    #[trigger] qname_parts(q@, p2, l2) && match p2 {
                                        Some(p) => lookup(ev, Some(p)) is Some && y == (lookup(ev, Some(p)), l2),
                                        None => y == (None::<Seq<u32>>, l2),
                                    };
                                lemma_qname_parts_unique(q@, p2, l2, Some(p@), l@);
                            }
                        }
                    }
                    None
                },
                Some(i) => {
                    let x: XI = (Some(i), l);
                    proof {
                        assert forall|y: (Option<Seq<u32>>, Seq<u32>)| #[trigger] att_expanded(ev, q@, y) <==> y == xv(env@, x) by {
                            if att_expanded(ev, q@, y) {
                                let (p2, l2) = choose|p2: Option<Seq<u32>>, l2: Seq<u32>|
                                    #[trigger] qname_parts(q@, p2, l2) && match p2 {
                                        Some(p) => lookup(ev, Some(p)) is Some && y == (lookup(ev, Some(p)), l2),
                                        None => y == (None::<Seq<u32>>, l2),
                                    };
                                lemma_qname_parts_unique(q@, p2, l2, Some(p@), l@);
                            }
                            if y == xv(env@, x) {
                                assert(qname_parts(q@, Some(p@), x.1@));
                            }
                        }
                    }
                    Some(x)
                },
            }
        },
    }
}

/// Two expanded names are equal.
fn xeq(env: &[BX], a: &XI, b: &XI) -> (r: bool)
    requires
        a.0 matches Some(i) ==> i < env@.len(),
        b.0 matches Some(i) ==> i < env@.len(),
    ensures
        r == (xv(env@, *a) == xv(env@, *b)),
{
    let ns = match (&a.0, &b.0) {
        (Some(i), Some(j)) => seq_eq(env[*i].1.as_slice(), env[*j].1.as_slice()),
        (None, None) => true,
        _ => false,
    };
    ns && seq_eq(a.1.as_slice(), b.1.as_slice())
}

/// The expanded name of attribute `a` for Attributes Unique: none for a namespace declaration.
pub open spec fn ex_ok(envx: Seq<BX>, a: RawAttribute, o: Option<XI>) -> bool {
    let env = envv(envx);
    match o {
        Some(x) => ns_decl(a.name) is None && (x.0 matches Some(i) ==> i < envx.len())
            && forall|y: (Option<Seq<u32>>, Seq<u32>)| #[trigger] att_expanded(env, a.name, y) <==> y == xv(envx, x),
        None => ns_decl(a.name) is Some || forall|y: (Option<Seq<u32>>, Seq<u32>)| !#[trigger] att_expanded(env, a.name, y),
    }
}

/// Executable `nsc_attributes_unique_at`.
fn attributes_unique_x(env: &[BX], atts: &[AttX]) -> (r: bool)
    ensures
        r == nsc_attributes_unique_at(envv(env@), Seq::empty(), attxs(atts@)),
{
    let ghost ev = envv(env@);
    let ghost av = attxs(atts@);
    let mut ex: Vec<Option<XI>> = Vec::new();
    let mut i: usize = 0;
    while i < atts.len()
        invariant
            ev == envv(env@),
            av == attxs(atts@),
            i <= atts@.len(),
            ex@.len() == i,
            forall|k: int| 0 <= k < i ==> ex_ok(env@, av[k], #[trigger] ex@[k]),
        decreases atts@.len() - i,
    {
        let o = match ns_decl_x(atts[i].0.as_slice()) {
            Some(_) => None,
            None => att_expanded_x(env, atts[i].0.as_slice()),
        };
        proof {
            assert(av[i as int] == attx(atts@[i as int]));
        }
        ex.push(o);
        i += 1;
    }
    let mut j: usize = 0;
    while j < ex.len()
        invariant
            ev == envv(env@),
            av == attxs(atts@),
            ex@.len() == av.len(),
            j <= ex@.len(),
            forall|k: int| 0 <= k < ex@.len() ==> ex_ok(env@, av[k], #[trigger] ex@[k]),
            forall|a: int, b: int, x: (Option<Seq<u32>>, Seq<u32>)|
                0 <= a < b < j && ns_decl(av[a].name) is None && ns_decl(av[b].name) is None && #[trigger] att_expanded(ev, av[a].name, x)
                    ==> !#[trigger] att_expanded(ev, av[b].name, x),
        decreases ex@.len() - j,
    {
        let mut k: usize = 0;
        while k < j
            invariant
                ev == envv(env@),
                av == attxs(atts@),
                ex@.len() == av.len(),
                k <= j < ex@.len(),
                forall|m: int| 0 <= m < ex@.len() ==> ex_ok(env@, av[m], #[trigger] ex@[m]),
                forall|a: int, b: int, x: (Option<Seq<u32>>, Seq<u32>)|
                    0 <= a < b < j && ns_decl(av[a].name) is None && ns_decl(av[b].name) is None && #[trigger] att_expanded(ev, av[a].name, x)
                        ==> !#[trigger] att_expanded(ev, av[b].name, x),
                forall|a: int, x: (Option<Seq<u32>>, Seq<u32>)|
                    0 <= a < k && ns_decl(av[a].name) is None && ns_decl(av[j as int].name) is None && #[trigger] att_expanded(ev, av[a].name, x)
                        ==> !#[trigger] att_expanded(ev, av[j as int].name, x),
            decreases j - k,
        {
            let clash = match (&ex[k], &ex[j]) {
                (Some(a), Some(b)) => xeq(env, a, b),
                _ => false,
            };
            if clash {
                proof {
                    let x = xv(env@, ex@[k as int]->Some_0);
                    assert(ex_ok(env@, av[k as int], ex@[k as int]));
                    assert(ex_ok(env@, av[j as int], ex@[j as int]));
                    assert(att_expanded(ev, av[k as int].name, x));
                    assert(att_expanded(ev, av[j as int].name, x));
                }
                return false;
            }
            proof {
                assert(ex_ok(env@, av[k as int], ex@[k as int]));
                assert(ex_ok(env@, av[j as int], ex@[j as int]));
            }
            k += 1;
        }
        j += 1;
    }
    true
}

/// Executable `nsc_check(w)` at one element, with the bindings `env` in scope (its own
/// declarations `ds` included).
fn nsc_check_x(w: u8, env: &[BX], n: &[u32], atts: &[AttX], ds: &[BX]) -> (r: bool)
    requires
        envv(ds@) == decls_of(attxs(atts@)),
    ensures
        r == nsc_check(w)(envv(env@), n@, attxs(atts@)),
{
    let ghost ev = envv(env@);
    let ghost av = attxs(atts@);
    let ghost dv = envv(ds@);
    if w == 0 {
        let xmlns = xmlns_x();
        let name_ok = match prefix_of(n) {
            Some(p) => !seq_eq(p.as_slice(), xmlns.as_slice()),
            None => true,
        };
        proof {
            if !name_ok {
                let p = choose|p: Seq<u32>, l: Seq<u32>| #[trigger] qname_parts(n@, Some(p), l);
            }
        }
        if !name_ok {
            proof {
                let l = choose|l: Seq<u32>| #[trigger] qname_parts(n@, Some(str("xmlns")), l);
            }
            return false;
        }
        let mut i: usize = 0;
        while i < ds.len()
            invariant
                w == 0,
                dv == envv(ds@),
                dv == decls_of(av),
                av == attxs(atts@),
                i <= ds@.len(),
                forall|k: int| 0 <= k < i ==> reserved_ok(#[trigger] dv[k]),
            decreases ds@.len() - i,
        {
            if !reserved_ok_x(&ds[i]) {
                proof {
                    assert(dv[i as int] == bview(ds@[i as int]));
                    assert(!reserved_ok(decls_of(av)[i as int]));
                }
                return false;
            }
            proof {
                assert(dv[i as int] == bview(ds@[i as int]));
            }
            i += 1;
        }
        true
    } else if w == 1 {
        if !prefix_declared_x(env, n) {
            return false;
        }
        let mut i: usize = 0;
        while i < atts.len()
            invariant
                w == 1,
                ev == envv(env@),
                av == attxs(atts@),
                i <= atts@.len(),
                prefix_declared(ev, n@),
                forall|k: int| 0 <= k < i ==> prefix_declared(ev, #[trigger] av[k].name),
            decreases atts@.len() - i,
        {
            proof {
                assert(av[i as int] == attx(atts@[i as int]));
            }
            if !prefix_declared_x(env, atts[i].0.as_slice()) {
                proof {
                    assert(!prefix_declared(ev, av[i as int].name));
                }
                return false;
            }
            i += 1;
        }
        true
    } else if w == 2 {
        let mut i: usize = 0;
        while i < ds.len()
            invariant
                w == 2,
                dv == envv(ds@),
                dv == decls_of(av),
                av == attxs(atts@),
                i <= ds@.len(),
                forall|k: int| 0 <= k < i && (#[trigger] dv[k]).0 is Some ==> dv[k].1.len() > 0,
            decreases ds@.len() - i,
        {
            proof {
                assert(dv[i as int] == bview(ds@[i as int]));
            }
            if ds[i].0.is_some() && ds[i].1.is_empty() {
                proof {
                    assert(decls_of(av)[i as int].0 is Some && decls_of(av)[i as int].1.len() == 0);
                }
                return false;
            }
            i += 1;
        }
        true
    } else {
        attributes_unique_x(env, atts)
    }
}

/// Executable: the tree whose events are `v` passes the namespace constraint `w`
/// (`nsc_holds`).
#[allow(clippy::manual_map)]
pub fn nsc_events(v: &[EventX], w: u8) -> (r: bool)
    ensures
        forall|e: RawElement| evs(v@) == ser_node(RawNode::Element(e)) ==> r == #[trigger] nsc_holds(w, e),
{
    let ghost c = nsc_check(w);
    let ghost all = evs(v@);
    let mut env = root_env_x();
    let mut marks: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    proof {
        assert(all.subrange(0, all.len() as int) =~= all);
        assert(marks@.map_values(|m: usize| m as nat) =~= Seq::<nat>::empty());
    }
    while i < v.len()
        invariant
            c == nsc_check(w),
            all == evs(v@),
            i <= v@.len(),
            ev_ok(c, root_env(), Seq::empty(), all) == ev_ok(c, envv(env@), marks@.map_values(|m: usize| m as nat), all.subrange(i as int, all.len() as int)),
            forall|k: int| 0 <= k < marks@.len() ==> #[trigger] marks@[k] <= env@.len(),
            forall|a: int, b: int| 0 <= a < b < marks@.len() ==> #[trigger] marks@[a] <= #[trigger] marks@[b],
        decreases v@.len() - i,
    {
        let ghost s = all.subrange(i as int, all.len() as int);
        let ghost mv = marks@.map_values(|m: usize| m as nat);
        proof {
            assert(s[0] == ev_view(v@[i as int]));
            assert(s.subrange(1, s.len() as int) =~= all.subrange(i as int + 1, all.len() as int));
        }
        match &v[i] {
            EventX::Start(n, a) => {
                let ds = decls_x(a.as_slice());
                let old = env.len();
                let ghost e0 = env@;
                let mut k: usize = 0;
                while k < ds.len()
                    invariant
                        k <= ds@.len(),
                        envv(env@) == envv(e0) + envv(ds@).subrange(0, k as int),
                        env@.len() == e0.len() + k,
                        forall|q: int| 0 <= q < e0.len() ==> #[trigger] env@[q] == e0[q],
                    decreases ds@.len() - k,
                {
                    let item: BX = (
                        match &ds[k].0 {
                            Some(p) => Some(copy_slice(p.as_slice())),
                            None => None,
                        },
                        copy_slice(ds[k].1.as_slice()),
                    );
                    proof {
                        assert(bview(item) == bview(ds@[k as int]));
                    }
                    let ghost before = env@;
                    env.push(item);
                    proof {
                        assert(envv(env@) =~= envv(before).push(bview(item)));
                        assert(envv(ds@).subrange(0, k as int + 1) =~= envv(ds@).subrange(0, k as int).push(bview(ds@[k as int])));
                        assert(envv(env@) =~= envv(e0) + envv(ds@).subrange(0, k as int + 1));
                    }
                    k += 1;
                }
                proof {
                    assert(envv(ds@).subrange(0, ds@.len() as int) =~= envv(ds@));
                }
                if !nsc_check_x(w, env.as_slice(), n.as_slice(), a.as_slice(), ds.as_slice()) {
                    proof {
                        lemma_ev_link(w, v@, false);
                    }
                    return false;
                }
                marks.push(old);
                proof {
                    assert(marks@.map_values(|m: usize| m as nat) =~= mv.push(old as nat));
                }
            },
            EventX::End => {
                if marks.is_empty() {
                    proof {
                        lemma_ev_link(w, v@, false);
                    }
                    return false;
                }
                let m = marks.pop().unwrap();
                let ghost e0 = env@;
                while env.len() > m
                    invariant
                        m <= e0.len(),
                        env@.len() >= m,
                        env@.len() <= e0.len(),
                        env@ == e0.subrange(0, env@.len() as int),
                    decreases env@.len(),
                {
                    env.pop();
                    proof {
                        assert(env@ =~= e0.subrange(0, env@.len() as int));
                    }
                }
                proof {
                    assert(env@ =~= e0.subrange(0, m as int));
                    assert(marks@.map_values(|m: usize| m as nat) =~= mv.drop_last());
                    assert(envv(env@) =~= envv(e0).subrange(0, m as int));
                }
            },
            _ => {},
        }
        i += 1;
    }
    proof {
        lemma_ev_link(w, v@, true);
    }
    true
}

/// The verdict of the events of a tree is the tree's.
proof fn lemma_ev_link(w: u8, v: Seq<EventX>, b: bool)
    requires
        ev_ok(nsc_check(w), root_env(), Seq::empty(), evs(v)) == b,
    ensures
        forall|e: RawElement| evs(v) == ser_node(RawNode::Element(e)) ==> b == #[trigger] nsc_holds(w, e),
{
    assert forall|e: RawElement| evs(v) == ser_node(RawNode::Element(e)) implies b == #[trigger] nsc_holds(w, e) by {
        lemma_ev_elem(nsc_check(w), root_env(), Seq::empty(), e, Seq::empty());
        assert(ser_node(RawNode::Element(e)) + Seq::<Event>::empty() =~= ser_node(RawNode::Element(e)));
    }
}

/// Executable `nsc_violation`: the first namespace constraint that the tree whose events are `v`
/// violates.
pub fn nsc_violation_x(v: &[EventX]) -> (r: Option<Rule>)
    ensures
        forall|e: RawElement| evs(v@) == ser_node(RawNode::Element(e)) ==> r == #[trigger] nsc_violation(e),
{
    if !nsc_events(v, 0) {
        return Some(Rule::NscReservedPrefixesAndNamespaceNames);
    }
    if !nsc_events(v, 1) {
        return Some(Rule::NscPrefixDeclared);
    }
    if !nsc_events(v, 2) {
        return Some(Rule::NscNoPrefixUndeclaring);
    }
    if !nsc_events(v, 3) {
        return Some(Rule::NscAttributesUnique);
    }
    None
}

// --- The model element as events (namespace processing) -----------------------------------------

/// A model element written out: a start tag (name, attributes, namespace attributes, in-scope
/// namespaces), an end tag, text, or a comment or processing instruction.
pub enum MEvent {
    Start(Name, Seq<Attribute>, Seq<Attribute>, Seq<NamespaceBinding>),
    End,
    Text(Seq<u32>),
    Misc(Misc),
}

/// The events of a model node.
pub open spec fn ser_mnode(n: Node) -> Seq<MEvent>
    decreases n,
{
    match n {
        Node::Element(e) => seq![MEvent::Start(e.name, e.attributes, e.namespace_attributes, e.in_scope_namespaces)]
            + ser_mnodes(e.children) + seq![MEvent::End],
        Node::Text(t) => seq![MEvent::Text(t)],
        Node::Misc(m) => seq![MEvent::Misc(m)],
    }
}

/// The events of a list of model nodes, one after the other.
pub open spec fn ser_mnodes(cs: Seq<Node>) -> Seq<MEvent>
    decreases cs,
{
    if cs.len() == 0 {
        Seq::empty()
    } else {
        ser_mnode(cs[0]) + ser_mnodes(cs.drop_first())
    }
}

/// The events of a list with one more node.
pub proof fn lemma_ser_mnodes_push(cs: Seq<Node>, x: Node)
    ensures
        ser_mnodes(cs.push(x)) == ser_mnodes(cs) + ser_mnode(x),
    decreases cs.len(),
{
    if cs.len() == 0 {
        assert(cs.push(x).drop_first() =~= Seq::<Node>::empty());
        assert(cs.push(x)[0] == x);
        assert(ser_mnodes(Seq::<Node>::empty()) == Seq::<MEvent>::empty());
        assert(ser_mnodes(cs) == Seq::<MEvent>::empty());
        assert(ser_mnodes(cs.push(x)) =~= ser_mnode(x));
    } else {
        assert(cs.push(x).drop_first() =~= cs.drop_first().push(x));
        lemma_ser_mnodes_push(cs.drop_first(), x);
        assert(ser_mnodes(cs.push(x)) =~= ser_mnodes(cs) + ser_mnode(x));
    }
}

/// Namespace processing over the raw tree's events: each start tag becomes the model's, with
/// the bindings `env` in scope and the lengths `marks` that `env` returns to at end tags; an
/// empty text is dropped.
pub open spec fn ns_out(env: Seq<Binding>, marks: Seq<nat>, es: Seq<Event>) -> Seq<MEvent>
    decreases es.len(),
{
    if es.len() == 0 {
        Seq::empty()
    } else {
        let rest = es.subrange(1, es.len() as int);
        match es[0] {
            Event::Start(n, a) => {
                let env2 = env + decls_of(a);
                seq![MEvent::Start(ns_name(env2, n, true), ns_attributes(env2, a), ns_decl_attributes(env2, a), in_scope(env2))]
                    + ns_out(env2, marks.push(env.len()), rest)
            },
            Event::End => if marks.len() == 0 {
                seq![MEvent::End] + ns_out(env, marks, rest)
            } else {
                seq![MEvent::End] + ns_out(env.subrange(0, marks.last() as int), marks.drop_last(), rest)
            },
            Event::Text(t) => if t.len() == 0 {
                ns_out(env, marks, rest)
            } else {
                seq![MEvent::Text(t)] + ns_out(env, marks, rest)
            },
            Event::Comment(c) => seq![MEvent::Misc(Misc::Comment(c))] + ns_out(env, marks, rest),
            Event::Pi(t, d) => seq![MEvent::Misc(Misc::ProcessingInstruction { target: t, data: d })] + ns_out(env, marks, rest),
        }
    }
}

/// Over an element's events followed by `rest`, `ns_out` gives the events of its model element
/// and then those of `rest`.
#[verifier::spinoff_prover]
pub proof fn lemma_ns_out_elem(env: Seq<Binding>, marks: Seq<nat>, e: RawElement, rest: Seq<Event>)
    ensures
        ns_out(env, marks, ser_node(RawNode::Element(e)) + rest) == ser_mnode(Node::Element(ns_element(env, e))) + ns_out(env, marks, rest),
    decreases e, e.children.len() + 1,
{
    hide(ns_name);
    hide(ns_attributes);
    hide(ns_decl_attributes);
    hide(in_scope);
    hide(decls_of);
    let n = RawNode::Element(e);
    let env2 = env + decls_of(e.attributes);
    let m2 = marks.push(env.len());
    let body = ser_children(n, e.children.len());
    let tail = seq![Event::End] + rest;
    lemma_ns_out_children(env2, m2, e, e.children.len(), tail);
    let all = ser_node(n) + rest;
    assert(ser_node(n) == seq![Event::Start(e.name, e.attributes)] + body + seq![Event::End]);
    assert(all.subrange(1, all.len() as int) =~= body + tail);
    assert(all[0] == Event::Start(e.name, e.attributes));
    assert(tail[0] == Event::End);
    assert(env2.subrange(0, env.len() as int) =~= env);
    assert(m2.drop_last() =~= marks);
    assert(tail.subrange(1, tail.len() as int) =~= rest);
    let me = ns_element(env, e);
    assert(ns_out(env2, m2, tail) == seq![MEvent::End] + ns_out(env, marks, rest));
    assert(ser_mnode(Node::Element(me)) == seq![MEvent::Start(me.name, me.attributes, me.namespace_attributes, me.in_scope_namespaces)]
        + ser_mnodes(me.children) + seq![MEvent::End]);
    assert(ns_out(env, marks, all) =~= ser_mnode(Node::Element(me)) + ns_out(env, marks, rest));
}

/// Over the events of the first `k` children of `e` followed by `rest`, `ns_out` gives the
/// events of their model nodes and then those of `rest`.
pub proof fn lemma_ns_out_children(env: Seq<Binding>, marks: Seq<nat>, e: RawElement, k: nat, rest: Seq<Event>)
    requires
        k <= e.children.len(),
    ensures
        ns_out(env, marks, ser_children(RawNode::Element(e), k) + rest) == ser_mnodes(ns_children(env, e, k)) + ns_out(env, marks, rest),
    decreases e, k,
{
    let n = RawNode::Element(e);
    if k == 0 {
        assert(ser_children(n, 0) + rest =~= rest);
        assert(ns_children(env, e, 0) =~= Seq::<Node>::empty());
        assert(ser_mnodes(Seq::<Node>::empty()) =~= Seq::<MEvent>::empty());
        assert(ser_mnodes(ns_children(env, e, 0)) + ns_out(env, marks, rest) =~= ns_out(env, marks, rest));
    } else {
        let ch = e.children[k - 1];
        let sn = ser_node(ch);
        let r0 = ns_children(env, e, (k - 1) as nat);
        lemma_ns_out_children(env, marks, e, (k - 1) as nat, sn + rest);
        assert(ser_children(n, k) + rest =~= ser_children(n, (k - 1) as nat) + (sn + rest));
        let l = sn + rest;
        match ch {
            RawNode::Element(d) => {
                lemma_ns_out_elem(env, marks, d, rest);
                lemma_ser_mnodes_push(r0, Node::Element(ns_element(env, d)));
            },
            RawNode::Text(t) => {
                assert(l.subrange(1, l.len() as int) =~= rest);
                if t.len() > 0 {
                    lemma_ser_mnodes_push(r0, Node::Text(t));
                }
            },
            RawNode::Comment(c) => {
                assert(l.subrange(1, l.len() as int) =~= rest);
                lemma_ser_mnodes_push(r0, Node::Misc(Misc::Comment(c)));
            },
            RawNode::Pi(t, d) => {
                assert(l.subrange(1, l.len() as int) =~= rest);
                lemma_ser_mnodes_push(r0, Node::Misc(Misc::ProcessingInstruction { target: t, data: d }));
            },
        }
        assert(ser_mnodes(ns_children(env, e, k)) + ns_out(env, marks, rest) =~= ser_mnodes(r0) + ns_out(env, marks, l));
    }
}

// --- Executable namespace processing ------------------------------------------------------------

/// An executable model name.
pub struct NameX {
    pub namespace: Option<Vec<u32>>,
    pub local: Vec<u32>,
    pub prefix: Option<Vec<u32>>,
}

/// The name a `NameX` stands for.
pub open spec fn name_v(n: NameX) -> Name {
    Name { namespace: ov(n.namespace), local: n.local@, prefix: ov(n.prefix) }
}

/// An executable model attribute.
pub struct AttributeX {
    pub name: NameX,
    pub value: Vec<u32>,
    pub specified: bool,
}

/// The attribute an `AttributeX` stands for.
pub open spec fn att_v(a: AttributeX) -> Attribute {
    Attribute { name: name_v(a.name), value: a.value@, specified: a.specified }
}

/// The attributes `AttributeX`s stand for.
pub open spec fn atts_v(v: Seq<AttributeX>) -> Seq<Attribute> {
    v.map_values(|a: AttributeX| att_v(a))
}

/// The in-scope namespaces executable bindings stand for.
pub open spec fn nbs_v(v: Seq<BX>) -> Seq<NamespaceBinding> {
    v.map_values(|b: BX| NamespaceBinding { prefix: ov(b.0), namespace: b.1@ })
}

/// An executable model event.
pub enum MEventX {
    Start(NameX, Vec<AttributeX>, Vec<AttributeX>, Vec<BX>),
    End,
    Text(Vec<u32>),
    Comment(Vec<u32>),
    Pi(Vec<u32>, Vec<u32>),
}

/// The event an `MEventX` stands for.
pub open spec fn mev_v(e: MEventX) -> MEvent {
    match e {
        MEventX::Start(n, a, d, b) => MEvent::Start(name_v(n), atts_v(a@), atts_v(d@), nbs_v(b@)),
        MEventX::End => MEvent::End,
        MEventX::Text(t) => MEvent::Text(t@),
        MEventX::Comment(c) => MEvent::Misc(Misc::Comment(c@)),
        MEventX::Pi(t, d) => MEvent::Misc(Misc::ProcessingInstruction { target: t@, data: d@ }),
    }
}

/// The events `MEventX`s stand for.
pub open spec fn mevs(v: Seq<MEventX>) -> Seq<MEvent> {
    v.map_values(|e: MEventX| mev_v(e))
}

/// A copy of an optional string.
#[allow(clippy::manual_map)]
fn copy_opt(o: &Option<Vec<u32>>) -> (r: Option<Vec<u32>>)
    ensures
        ov(r) == ov(*o),
{
    match o {
        Some(p) => Some(copy_slice(p.as_slice())),
        None => None,
    }
}

/// Two optional strings are equal.
fn opt_eq(a: &Option<Vec<u32>>, b: &Option<Vec<u32>>) -> (r: bool)
    ensures
        r == (ov(*a) == ov(*b)),
{
    match (a, b) {
        (Some(p), Some(q)) => seq_eq(p.as_slice(), q.as_slice()),
        (None, None) => true,
        _ => false,
    }
}

/// Executable `lookup` of the default namespace.
fn lookup_default_x(env: &[BX]) -> (r: Option<usize>)
    ensures
        match r {
            Some(i) => i < env@.len() && lookup(envv(env@), None) == Some(env@[i as int].1@),
            None => lookup(envv(env@), None) is None,
        },
{
    let ghost ev = envv(env@);
    let mut j: usize = env.len();
    proof {
        assert(ev.subrange(0, j as int) =~= ev);
    }
    while j > 0
        invariant
            ev == envv(env@),
            j <= env@.len(),
            lookup(ev, None) == lookup(ev.subrange(0, j as int), None),
        decreases j,
    {
        let ghost s = ev.subrange(0, j as int);
        proof {
            assert(s.drop_last() =~= ev.subrange(0, j as int - 1));
            assert(s.last() == bview(env@[j as int - 1]));
        }
        if env[j - 1].0.is_none() {
            if env[j - 1].1.is_empty() {
                return None;
            }
            return Some(j - 1);
        }
        j -= 1;
    }
    None
}

/// Executable `ns_name`.
#[allow(unused_variables, clippy::manual_map)]
fn ns_name_x(env: &[BX], q: &[u32], elem: bool) -> (r: NameX)
    ensures
        name_v(r) == ns_name(envv(env@), q@, elem),
{
    let ghost ev = envv(env@);
    match qname_parts_of(q) {
        Some((Some(p), l)) => {
            let ns = match lookup_x(env, p.as_slice()) {
                Some(i) => Some(copy_slice(env[i].1.as_slice())),
                None => None,
            };
            proof {
                assert(qname_parts(q@, Some(p@), l@));
                let (p2, l2) = choose|p2: Seq<u32>, l2: Seq<u32>| #[trigger] qname_parts(q@, Some(p2), l2);
                lemma_qname_parts_unique(q@, Some(p2), l2, Some(p@), l@);
            }
            NameX { namespace: ns, local: l, prefix: Some(p) }
        },
        other => {
            proof {
                assert forall|p2: Seq<u32>, l2: Seq<u32>| !#[trigger] qname_parts(q@, Some(p2), l2) by {
                    if qname_parts(q@, Some(p2), l2) {
                        match other {
                            Some((None, l)) => lemma_qname_parts_unique(q@, Some(p2), l2, None, l@),
                            _ => {},
                        }
                    }
                }
            }
            let ns = if elem {
                match lookup_default_x(env) {
                    Some(i) => Some(copy_slice(env[i].1.as_slice())),
                    None => None,
                }
            } else {
                None
            };
            NameX { namespace: ns, local: copy_slice(q), prefix: None }
        },
    }
}

/// Executable `ns_attribute`.
fn ns_attribute_x(env: &[BX], a: &AttX) -> (r: AttributeX)
    ensures
        att_v(r) == ns_attribute(envv(env@), attx(*a)),
{
    let name = match ns_decl_x(a.0.as_slice()) {
        Some(None) => NameX { namespace: Some(xmlns_ns_x()), local: xmlns_x(), prefix: None },
        Some(Some(p)) => NameX { namespace: Some(xmlns_ns_x()), local: p, prefix: Some(xmlns_x()) },
        None => ns_name_x(env, a.0.as_slice(), false),
    };
    AttributeX { name, value: copy_slice(a.1.as_slice()), specified: a.2 }
}

/// Executable `ns_attributes` and `ns_decl_attributes`.
fn ns_atts_x(env: &[BX], atts: &[AttX]) -> (r: (Vec<AttributeX>, Vec<AttributeX>))
    ensures
        atts_v(r.0@) == ns_attributes(envv(env@), attxs(atts@)),
        atts_v(r.1@) == ns_decl_attributes(envv(env@), attxs(atts@)),
{
    let ghost ev = envv(env@);
    let ghost av = attxs(atts@);
    let mut plain: Vec<AttributeX> = Vec::new();
    let mut decl: Vec<AttributeX> = Vec::new();
    let mut i: usize = 0;
    proof {
        assert(av.subrange(0, 0) =~= Seq::<RawAttribute>::empty());
        assert(atts_v(plain@) =~= Seq::<Attribute>::empty());
        assert(atts_v(decl@) =~= Seq::<Attribute>::empty());
    }
    while i < atts.len()
        invariant
            ev == envv(env@),
            av == attxs(atts@),
            i <= atts@.len(),
            atts_v(plain@) == ns_attributes(ev, av.subrange(0, i as int)),
            atts_v(decl@) == ns_decl_attributes(ev, av.subrange(0, i as int)),
        decreases atts@.len() - i,
    {
        let ghost p0 = plain@;
        let ghost d0 = decl@;
        proof {
            let s1 = av.subrange(0, i as int + 1);
            assert(s1.drop_last() =~= av.subrange(0, i as int));
            assert(s1.last() == attx(atts@[i as int]));
        }
        let is_decl = ns_decl_x(atts[i].0.as_slice()).is_some();
        let x = ns_attribute_x(env, &atts[i]);
        if is_decl {
            decl.push(x);
            proof {
                assert(atts_v(decl@) =~= atts_v(d0).push(att_v(x)));
            }
        } else {
            plain.push(x);
            proof {
                assert(atts_v(plain@) =~= atts_v(p0).push(att_v(x)));
            }
        }
        i += 1;
    }
    proof {
        assert(av.subrange(0, atts@.len() as int) =~= av);
    }
    (plain, decl)
}

/// Executable `in_scope`.
fn in_scope_x(env: &[BX]) -> (r: Vec<BX>)
    ensures
        nbs_v(r@) == in_scope(envv(env@)),
{
    let ghost ev = envv(env@);
    let mut r: Vec<BX> = Vec::new();
    let mut i: usize = env.len();
    proof {
        assert(ev.subrange(i as int, ev.len() as int) =~= Seq::<Binding>::empty());
        assert(nbs_v(r@) =~= Seq::<NamespaceBinding>::empty());
    }
    while i > 0
        invariant
            ev == envv(env@),
            i <= env@.len(),
            nbs_v(r@) == in_scope(ev.subrange(i as int, ev.len() as int)),
        decreases i,
    {
        let b = &env[i - 1];
        let mut later = false;
        let mut j: usize = i;
        while j < env.len() && !later
            invariant
                ev == envv(env@),
                0 < i <= j <= env@.len(),
                later == exists|t: int| i <= t < j && #[trigger] ev[t].0 == ev[i - 1].0,
            decreases env@.len() - j,
        {
            proof {
                assert(ev[j as int] == bview(env@[j as int]));
                assert(ev[i - 1] == bview(env@[i - 1]));
            }
            if opt_eq(&env[j].0, &env[i - 1].0) {
                later = true;
                proof {
                    assert(ev[j as int].0 == ev[i - 1].0);
                }
            }
            proof {
                if !later {
                    assert forall|t: int| i <= t < j + 1 implies #[trigger] ev[t].0 != ev[i - 1].0 by {
                        if t < j {
                            if ev[t].0 == ev[i - 1].0 {
                                assert(exists|t: int| i <= t < j && #[trigger] ev[t].0 == ev[i - 1].0);
                            }
                        }
                    }
                }
            }
            j += 1;
        }
        let ghost sub = ev.subrange(i - 1, ev.len() as int);
        proof {
            assert(sub.drop_first() =~= ev.subrange(i as int, ev.len() as int));
            assert(sub[0] == ev[i - 1]);
            assert(later == exists|t: int| 0 <= t < sub.len() - 1 && #[trigger] sub.drop_first()[t].0 == sub[0].0) by {
                if later {
                    let t = choose|t: int| i <= t < j && #[trigger] ev[t].0 == ev[i - 1].0;
                    assert(sub.drop_first()[t - i] == ev[t]);
                }
                if exists|t: int| 0 <= t < sub.len() - 1 && #[trigger] sub.drop_first()[t].0 == sub[0].0 {
                    let t = choose|t: int| 0 <= t < sub.len() - 1 && #[trigger] sub.drop_first()[t].0 == sub[0].0;
                    assert(sub.drop_first()[t] == ev[t + i]);
                    if !later {
                        assert(ev[t + i].0 != ev[i - 1].0);
                    }
                }
            }
        }
        let skip = later || (b.0.is_none() && b.1.is_empty());
        if !skip {
            let ghost r0 = r@;
            r.insert(0, (copy_opt(&b.0), copy_slice(b.1.as_slice())));
            proof {
                assert(nbs_v(r@) =~= seq![NamespaceBinding { prefix: sub[0].0, namespace: sub[0].1 }] + nbs_v(r0));
            }
        }
        i -= 1;
    }
    proof {
        assert(ev.subrange(0, ev.len() as int) =~= ev);
    }
    r
}

/// Executable namespace processing: the model element of the tree whose events are `v`, as
/// events (`ser_mnode(Node::Element(ns_root(e)))`).
#[allow(clippy::manual_map)]
pub fn ns_events(v: &[EventX]) -> (r: Vec<MEventX>)
    ensures
        forall|e: RawElement| evs(v@) == ser_node(RawNode::Element(e)) ==> mevs(r@) == #[trigger] ser_mnode(Node::Element(ns_root(e))),
{
    let ghost all = evs(v@);
    let mut env = root_env_x();
    let mut marks: Vec<usize> = Vec::new();
    let mut out: Vec<MEventX> = Vec::new();
    let mut i: usize = 0;
    proof {
        assert(all.subrange(0, all.len() as int) =~= all);
        assert(marks@.map_values(|m: usize| m as nat) =~= Seq::<nat>::empty());
        assert(mevs(out@) =~= Seq::<MEvent>::empty());
    }
    while i < v.len()
        invariant
            all == evs(v@),
            i <= v@.len(),
            ns_out(root_env(), Seq::empty(), all) == mevs(out@) + ns_out(envv(env@), marks@.map_values(|m: usize| m as nat), all.subrange(i as int, all.len() as int)),
            forall|k: int| 0 <= k < marks@.len() ==> #[trigger] marks@[k] <= env@.len(),
            forall|a: int, b: int| 0 <= a < b < marks@.len() ==> #[trigger] marks@[a] <= #[trigger] marks@[b],
        decreases v@.len() - i,
    {
        let ghost s = all.subrange(i as int, all.len() as int);
        let ghost mv = marks@.map_values(|m: usize| m as nat);
        let ghost o0 = out@;
        let ghost e0 = env@;
        proof {
            assert(s[0] == ev_view(v@[i as int]));
            assert(s.subrange(1, s.len() as int) =~= all.subrange(i as int + 1, all.len() as int));
        }
        match &v[i] {
            EventX::Start(n, a) => {
                let ds = decls_x(a.as_slice());
                let old = env.len();
                let mut k: usize = 0;
                while k < ds.len()
                    invariant
                        k <= ds@.len(),
                        envv(env@) == envv(e0) + envv(ds@).subrange(0, k as int),
                        env@.len() == e0.len() + k,
                        forall|q: int| 0 <= q < e0.len() ==> #[trigger] env@[q] == e0[q],
                    decreases ds@.len() - k,
                {
                    let item: BX = (copy_opt(&ds[k].0), copy_slice(ds[k].1.as_slice()));
                    proof {
                        assert(bview(item) == bview(ds@[k as int]));
                    }
                    let ghost before = env@;
                    env.push(item);
                    proof {
                        assert(envv(env@) =~= envv(before).push(bview(item)));
                        assert(envv(ds@).subrange(0, k as int + 1) =~= envv(ds@).subrange(0, k as int).push(bview(ds@[k as int])));
                        assert(envv(env@) =~= envv(e0) + envv(ds@).subrange(0, k as int + 1));
                    }
                    k += 1;
                }
                proof {
                    assert(envv(ds@).subrange(0, ds@.len() as int) =~= envv(ds@));
                }
                let name = ns_name_x(env.as_slice(), n.as_slice(), true);
                let (pa, da) = ns_atts_x(env.as_slice(), a.as_slice());
                let sc = in_scope_x(env.as_slice());
                out.push(MEventX::Start(name, pa, da, sc));
                marks.push(old);
                proof {
                    assert(marks@.map_values(|m: usize| m as nat) =~= mv.push(old as nat));
                    assert(mevs(out@) =~= mevs(o0).push(mev_v(out@.last())));
                }
            },
            EventX::End => {
                out.push(MEventX::End);
                proof {
                    assert(mevs(out@) =~= mevs(o0).push(MEvent::End));
                }
                if !marks.is_empty() {
                    let m = marks.pop().unwrap();
                    while env.len() > m
                        invariant
                            m <= e0.len(),
                            env@.len() >= m,
                            env@.len() <= e0.len(),
                            env@ == e0.subrange(0, env@.len() as int),
                        decreases env@.len(),
                    {
                        env.pop();
                        proof {
                            assert(env@ =~= e0.subrange(0, env@.len() as int));
                        }
                    }
                    proof {
                        assert(env@ =~= e0.subrange(0, m as int));
                        assert(marks@.map_values(|m: usize| m as nat) =~= mv.drop_last());
                        assert(envv(env@) =~= envv(e0).subrange(0, m as int));
                    }
                }
            },
            EventX::Text(t) => {
                if !t.is_empty() {
                    out.push(MEventX::Text(copy_slice(t.as_slice())));
                    proof {
                        assert(mevs(out@) =~= mevs(o0).push(MEvent::Text(t@)));
                    }
                }
            },
            EventX::Comment(c) => {
                out.push(MEventX::Comment(copy_slice(c.as_slice())));
                proof {
                    assert(mevs(out@) =~= mevs(o0).push(MEvent::Misc(Misc::Comment(c@))));
                }
            },
            EventX::Pi(t, d) => {
                out.push(MEventX::Pi(copy_slice(t.as_slice()), copy_slice(d.as_slice())));
                proof {
                    assert(mevs(out@) =~= mevs(o0).push(MEvent::Misc(Misc::ProcessingInstruction { target: t@, data: d@ })));
                }
            },
        }
        i += 1;
    }
    proof {
        assert forall|e: RawElement| evs(v@) == ser_node(RawNode::Element(e)) implies mevs(out@) == #[trigger] ser_mnode(Node::Element(ns_root(e))) by {
            lemma_ns_out_elem(root_env(), Seq::empty(), e, Seq::empty());
            assert(ser_node(RawNode::Element(e)) + Seq::<Event>::empty() =~= ser_node(RawNode::Element(e)));
            assert(ns_out(root_env(), Seq::<nat>::empty(), Seq::<Event>::empty()) == Seq::<MEvent>::empty());
            assert(mevs(out@) =~= mevs(out@) + Seq::<MEvent>::empty());
        }
    }
    out
}

// --- Names in the tree, over events --------------------------------------------------------------

/// Every event of `es` passes `p`.
pub open spec fn ev_all(p: spec_fn(Event) -> bool, es: Seq<Event>) -> bool {
    forall|i: int| 0 <= i < es.len() ==> p(#[trigger] es[i])
}

/// `qnames_at` on start tags.
pub open spec fn qn_ev() -> spec_fn(Event) -> bool {
    |ev: Event| match ev {
        Event::Start(n, a) => qnames_at(Seq::empty(), n, a),
        _ => true,
    }
}

/// PI targets are [4] `NCName`s.
pub open spec fn pi_ev() -> spec_fn(Event) -> bool {
    |ev: Event| match ev {
        Event::Pi(t, _) => ns_p_nc_name()(t),
        _ => true,
    }
}

/// `ev_all` of a concatenation.
pub(crate) proof fn lemma_ev_all_cat(p: spec_fn(Event) -> bool, a: Seq<Event>, b: Seq<Event>)
    ensures
        ev_all(p, a + b) == (ev_all(p, a) && ev_all(p, b)),
{
    if ev_all(p, a + b) {
        assert forall|i: int| 0 <= i < a.len() implies p(#[trigger] a[i]) by {
            assert((a + b)[i] == a[i]);
        }
        assert forall|i: int| 0 <= i < b.len() implies p(#[trigger] b[i]) by {
            assert((a + b)[i + a.len()] == b[i]);
        }
    }
    if ev_all(p, a) && ev_all(p, b) {
        assert forall|i: int| 0 <= i < (a + b).len() implies p(#[trigger] (a + b)[i]) by {
            if i < a.len() {
                assert((a + b)[i] == a[i]);
            } else {
                assert((a + b)[i] == b[i - a.len()]);
            }
        }
    }
}

/// `tree_qnames` over the events of an element.
pub proof fn lemma_qn_elem(env: Seq<Binding>, e: RawElement)
    ensures
        elem_all(qnames_check(), env, e) == ev_all(qn_ev(), ser_node(RawNode::Element(e))),
    decreases e, e.children.len() + 1,
{
    let n = RawNode::Element(e);
    let env2 = env + decls_of(e.attributes);
    lemma_qn_children(env2, e, e.children.len());
    let st = seq![Event::Start(e.name, e.attributes)];
    let body = ser_children(n, e.children.len());
    assert(ser_node(n) == st + body + seq![Event::End]);
    lemma_ev_all_cat(qn_ev(), st + body, seq![Event::End]);
    lemma_ev_all_cat(qn_ev(), st, body);
    assert(qn_ev()(st[0]) == qnames_at(env2, e.name, e.attributes));
    assert(ev_all(qn_ev(), seq![Event::End]) == qn_ev()(seq![Event::End][0]));
}

/// `children_all` of `qnames_check` over the events of the first `k` children.
proof fn lemma_qn_children(env: Seq<Binding>, e: RawElement, k: nat)
    requires
        k <= e.children.len(),
    ensures
        children_all(qnames_check(), env, e, k) == ev_all(qn_ev(), ser_children(RawNode::Element(e), k)),
    decreases e, k,
{
    let n = RawNode::Element(e);
    if k > 0 {
        let ch = e.children[k - 1];
        lemma_qn_children(env, e, (k - 1) as nat);
        lemma_ev_all_cat(qn_ev(), ser_children(n, (k - 1) as nat), ser_node(ch));
        match ch {
            RawNode::Element(d) => {
                lemma_qn_elem(env, d);
            },
            _ => {
                assert(ev_all(qn_ev(), ser_node(ch)) == qn_ev()(ser_node(ch)[0]));
            },
        }
    }
}

/// `tree_pi_targets` over the events of an element.
pub proof fn lemma_pi_elem(e: RawElement)
    ensures
        tree_pi_targets(e) == ev_all(pi_ev(), ser_node(RawNode::Element(e))),
    decreases e, e.children.len() + 1,
{
    let n = RawNode::Element(e);
    lemma_pi_children(e, e.children.len());
    let st = seq![Event::Start(e.name, e.attributes)];
    let body = ser_children(n, e.children.len());
    assert(ser_node(n) == st + body + seq![Event::End]);
    lemma_ev_all_cat(pi_ev(), st + body, seq![Event::End]);
    lemma_ev_all_cat(pi_ev(), st, body);
    assert(ev_all(pi_ev(), st) == pi_ev()(st[0]));
    assert(ev_all(pi_ev(), seq![Event::End]) == pi_ev()(seq![Event::End][0]));
}

/// `children_pi_targets` over the events of the first `k` children.
proof fn lemma_pi_children(e: RawElement, k: nat)
    requires
        k <= e.children.len(),
    ensures
        children_pi_targets(e, k) == ev_all(pi_ev(), ser_children(RawNode::Element(e), k)),
    decreases e, k,
{
    let n = RawNode::Element(e);
    if k > 0 {
        let ch = e.children[k - 1];
        lemma_pi_children(e, (k - 1) as nat);
        lemma_ev_all_cat(pi_ev(), ser_children(n, (k - 1) as nat), ser_node(ch));
        match ch {
            RawNode::Element(d) => {
                lemma_pi_elem(d);
            },
            _ => {
                assert(ev_all(pi_ev(), ser_node(ch)) == pi_ev()(ser_node(ch)[0]));
            },
        }
    }
}

/// Executable `qn_ev`.
fn qn_event_x(ev: &EventX) -> (r: bool)
    ensures
        r == qn_ev()(ev_view(*ev)),
{
    match ev {
        EventX::Start(n, a) => {
            if !is_qname_by_parts(n.as_slice()) {
                return false;
            }
            let mut i: usize = 0;
            while i < a.len()
                invariant
                    ev_view(*ev) == Event::Start(n@, attxs(a@)),
                    ns_p_qname()(n@),
                    i <= a@.len(),
                    forall|k: int| 0 <= k < i ==> ns_p_qname()(#[trigger] attxs(a@)[k].name),
                decreases a@.len() - i,
            {
                proof {
                    assert(attxs(a@)[i as int] == attx(a@[i as int]));
                }
                if !is_qname_by_parts(a[i].0.as_slice()) {
                    proof {
                        assert(!ns_p_qname()(attxs(a@)[i as int].name));
                    }
                    return false;
                }
                i += 1;
            }
            true
        },
        _ => true,
    }
}

/// Executable `pi_ev`.
fn pi_event_x(ev: &EventX) -> (r: bool)
    ensures
        r == pi_ev()(ev_view(*ev)),
{
    match ev {
        EventX::Pi(t, _) => is_nc_name(t.as_slice()),
        _ => true,
    }
}

/// Executable: every element and attribute name in the tree whose events are `v` is a `QName`
/// (`tree_qnames`).
pub fn tree_qnames_x(v: &[EventX]) -> (r: bool)
    ensures
        forall|e: RawElement| evs(v@) == ser_node(RawNode::Element(e)) ==> r == #[trigger] tree_qnames(e),
{
    let ghost all = evs(v@);
    let mut i: usize = 0;
    while i < v.len()
        invariant
            all == evs(v@),
            i <= v@.len(),
            forall|k: int| 0 <= k < i ==> qn_ev()(#[trigger] all[k]),
        decreases v@.len() - i,
    {
        if !qn_event_x(&v[i]) {
            proof {
                assert(all[i as int] == ev_view(v@[i as int]));
                assert forall|e: RawElement| evs(v@) == ser_node(RawNode::Element(e)) implies !#[trigger] tree_qnames(e) by {
                    lemma_qn_elem(root_env(), e);
                }
            }
            return false;
        }
        proof {
            assert(all[i as int] == ev_view(v@[i as int]));
        }
        i += 1;
    }
    proof {
        assert forall|e: RawElement| evs(v@) == ser_node(RawNode::Element(e)) implies #[trigger] tree_qnames(e) by {
            lemma_qn_elem(root_env(), e);
        }
    }
    true
}

/// Executable: the target of every PI in the content of the tree whose events are `v` is an
/// `NCName` (`tree_pi_targets`).
pub fn tree_pi_targets_x(v: &[EventX]) -> (r: bool)
    ensures
        forall|e: RawElement| evs(v@) == ser_node(RawNode::Element(e)) ==> r == #[trigger] tree_pi_targets(e),
{
    let ghost all = evs(v@);
    let mut i: usize = 0;
    while i < v.len()
        invariant
            all == evs(v@),
            i <= v@.len(),
            forall|k: int| 0 <= k < i ==> pi_ev()(#[trigger] all[k]),
        decreases v@.len() - i,
    {
        if !pi_event_x(&v[i]) {
            proof {
                assert(all[i as int] == ev_view(v@[i as int]));
                assert forall|e: RawElement| evs(v@) == ser_node(RawNode::Element(e)) implies !#[trigger] tree_pi_targets(e) by {
                    lemma_pi_elem(e);
                }
            }
            return false;
        }
        proof {
            assert(all[i as int] == ev_view(v@[i as int]));
        }
        i += 1;
    }
    proof {
        assert forall|e: RawElement| evs(v@) == ser_node(RawNode::Element(e)) implies #[trigger] tree_pi_targets(e) by {
            lemma_pi_elem(e);
        }
    }
    true
}

} // verus!
