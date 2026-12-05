//! Checkers for the productions of Namespaces in XML 1.0 (Third Edition) (`crate::namespaces`).

#[cfg(verus_only)]
use crate::cdata::any_char;
#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::entities::copy_slice;
use crate::interp::grammar::has_prefix;
#[cfg(verus_only)]
use crate::interp::grammar::{contains, lemma_cat_lit_left, lemma_contains};
use crate::interp::names::is_name;
#[cfg(verus_only)]
use crate::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use crate::names::*;
#[cfg(verus_only)]
use crate::namespaces::*;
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

/// Executable check for production [4] `NCName`.
pub fn is_nc_name(s: &[u32]) -> (r: bool)
    ensures
        r == ns_p_nc_name()(s@),
{
    proof {
        lemma_nc_name(s@);
    }
    is_name(s) && first_colon(s) == s.len()
}

/// Executable check for production [10] `Prefix`.
pub fn is_prefix(s: &[u32]) -> (r: bool)
    ensures
        r == ns_p_prefix()(s@),
{
    is_nc_name(s)
}

/// Executable check for production [11] `LocalPart`.
pub fn is_local_part(s: &[u32]) -> (r: bool)
    ensures
        r == ns_p_local_part()(s@),
{
    is_nc_name(s)
}

/// Executable check for production [9] `UnprefixedName`.
pub fn is_unprefixed_name(s: &[u32]) -> (r: bool)
    ensures
        r == ns_p_unprefixed_name()(s@),
{
    is_local_part(s)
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
pub open spec fn parts_view(r: (Option<Vec<u32>>, Vec<u32>)) -> (Option<Seq<u32>>, Seq<u32>) {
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
pub fn qname_parts_of(q: &[u32]) -> (r: Option<(Option<Vec<u32>>, Vec<u32>)>)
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
    proof {
        lemma_qname(q@);
    }
    let r = qname_parts_of(q);
    proof {
        if r is Some {
            let t = r->Some_0;
            assert(qname_parts(q@, parts_view(t).0, parts_view(t).1));
        }
    }
    r.is_some()
}

/// Executable check for production [8] `PrefixedName`.
pub fn is_prefixed_name(q: &[u32]) -> (r: bool)
    ensures
        r == ns_p_prefixed_name()(q@),
{
    proof {
        lemma_prefixed_name(q@);
    }
    let r = qname_parts_of(q);
    proof {
        if r is Some {
            let t = r->Some_0;
            assert(qname_parts(q@, parts_view(t).0, parts_view(t).1));
            if exists|p: Seq<u32>, l: Seq<u32>| #[trigger] qname_parts(q@, Some(p), l) {
                let (p, l) = choose|p: Seq<u32>, l: Seq<u32>| #[trigger] qname_parts(q@, Some(p), l);
                lemma_qname_parts_unique(q@, Some(p), l, parts_view(t).0, parts_view(t).1);
            }
        }
    }
    matches!(r, Some((Some(_), _)))
}

/// Executable check for production [3] `DefaultAttName`.
pub fn is_default_att_name(s: &[u32]) -> (r: bool)
    ensures
        r == ns_p_default_att_name()(s@),
{
    let t: [u32; 5] = [0x78, 0x6D, 0x6C, 0x6E, 0x73];
    proof {
        reveal_strlit("xmlns");
        assert(t@ =~= str("xmlns"));
    }
    let r = s.len() == 5 && has_prefix(s, t.as_slice());
    proof {
        if s@.len() == 5 {
            assert(s@.subrange(0, 5) =~= s@);
        }
    }
    r
}

/// Executable check for production [2] `PrefixedAttName`.
pub fn is_prefixed_att_name(s: &[u32]) -> (r: bool)
    ensures
        r == ns_p_prefixed_att_name()(s@),
{
    let t: [u32; 6] = [0x78, 0x6D, 0x6C, 0x6E, 0x73, 0x3A];
    proof {
        reveal_strlit("xmlns:");
        assert(t@ =~= str("xmlns:"));
        lemma_cat_lit_left(str("xmlns:"), ns_p_nc_name(), s@);
    }
    has_prefix(s, t.as_slice()) && is_nc_name(slice_subrange(s, 6, s.len()))
}

/// Executable check for production [1] `NSAttName`.
pub fn is_ns_att_name(s: &[u32]) -> (r: bool)
    ensures
        r == ns_p_ns_att_name()(s@),
{
    is_prefixed_att_name(s) || is_default_att_name(s)
}

} // verus!
