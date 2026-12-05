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
use crate::interp::entities::{copy_slice, seq_eq};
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

// --- Executable bindings --------------------------------------------------------------------------

/// An executable binding.
pub type BX = (Option<Vec<u32>>, Vec<u32>);

/// An executable expanded name: namespace name, if any, and local name.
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
    let t: [u32; 6] = [0x78, 0x6D, 0x6C, 0x6E, 0x73, 0x3A];
    proof {
        reveal_strlit("xmlns");
        reveal_strlit("xmlns:");
        assert(t@ =~= str("xmlns:"));
        assert(t@.subrange(0, 5) =~= str("xmlns"));
        if a@.len() == 5 {
            assert(a@.subrange(0, 5) =~= a@);
        }
        if a@ == str("xmlns") {
            assert(a@.subrange(0, 5) =~= t@.subrange(0, 5));
        }
    }
    if a.len() == 5 && has_prefix(a, slice_subrange(t.as_slice(), 0, 5)) {
        return Some(None);
    }
    if a.len() >= 6 && has_prefix(a, t.as_slice()) {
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

/// The expanded name an `att_expanded` result stands for.
pub open spec fn xv(x: XN) -> (Option<Seq<u32>>, Seq<u32>) {
    (ov(x.0), x.1@)
}

/// Executable `att_expanded`: the expanded name of an attribute named `q`, if it has one.
fn att_expanded_x(env: &[BX], q: &[u32]) -> (r: Option<XN>)
    ensures
        match r {
            Some(x) => forall|y: (Option<Seq<u32>>, Seq<u32>)| #[trigger] att_expanded(envv(env@), q@, y) <==> y == xv(x),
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
            let x: XN = (None, l);
            proof {
                assert(qname_parts(q@, None, x.1@));
                assert forall|y: (Option<Seq<u32>>, Seq<u32>)| #[trigger] att_expanded(ev, q@, y) <==> y == xv(x) by {
                    if att_expanded(ev, q@, y) {
                        let (p2, l2) = choose|p2: Option<Seq<u32>>, l2: Seq<u32>|
                            #[trigger] qname_parts(q@, p2, l2) && match p2 {
                                Some(p) => lookup(ev, Some(p)) is Some && y == (lookup(ev, Some(p)), l2),
                                None => y == (None::<Seq<u32>>, l2),
                            };
                        lemma_qname_parts_unique(q@, p2, l2, None, x.1@);
                    }
                    if y == xv(x) {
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
                    let x: XN = (Some(copy_slice(env[i].1.as_slice())), l);
                    proof {
                        assert forall|y: (Option<Seq<u32>>, Seq<u32>)| #[trigger] att_expanded(ev, q@, y) <==> y == xv(x) by {
                            if att_expanded(ev, q@, y) {
                                let (p2, l2) = choose|p2: Option<Seq<u32>>, l2: Seq<u32>|
                                    #[trigger] qname_parts(q@, p2, l2) && match p2 {
                                        Some(p) => lookup(ev, Some(p)) is Some && y == (lookup(ev, Some(p)), l2),
                                        None => y == (None::<Seq<u32>>, l2),
                                    };
                                lemma_qname_parts_unique(q@, p2, l2, Some(p@), l@);
                            }
                            if y == xv(x) {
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
fn xeq(a: &XN, b: &XN) -> (r: bool)
    ensures
        r == (xv(*a) == xv(*b)),
{
    let ns = match (&a.0, &b.0) {
        (Some(p), Some(q)) => seq_eq(p.as_slice(), q.as_slice()),
        (None, None) => true,
        _ => false,
    };
    ns && seq_eq(a.1.as_slice(), b.1.as_slice())
}

/// The expanded name of attribute `a` for Attributes Unique: none for a namespace declaration.
pub open spec fn ex_ok(env: Seq<Binding>, a: RawAttribute, o: Option<XN>) -> bool {
    match o {
        Some(x) => ns_decl(a.name) is None && forall|y: (Option<Seq<u32>>, Seq<u32>)| #[trigger] att_expanded(env, a.name, y) <==> y == xv(x),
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
    let mut ex: Vec<Option<XN>> = Vec::new();
    let mut i: usize = 0;
    while i < atts.len()
        invariant
            ev == envv(env@),
            av == attxs(atts@),
            i <= atts@.len(),
            ex@.len() == i,
            forall|k: int| 0 <= k < i ==> ex_ok(ev, av[k], #[trigger] ex@[k]),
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
            forall|k: int| 0 <= k < ex@.len() ==> ex_ok(ev, av[k], #[trigger] ex@[k]),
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
                forall|m: int| 0 <= m < ex@.len() ==> ex_ok(ev, av[m], #[trigger] ex@[m]),
                forall|a: int, b: int, x: (Option<Seq<u32>>, Seq<u32>)|
                    0 <= a < b < j && ns_decl(av[a].name) is None && ns_decl(av[b].name) is None && #[trigger] att_expanded(ev, av[a].name, x)
                        ==> !#[trigger] att_expanded(ev, av[b].name, x),
                forall|a: int, x: (Option<Seq<u32>>, Seq<u32>)|
                    0 <= a < k && ns_decl(av[a].name) is None && ns_decl(av[j as int].name) is None && #[trigger] att_expanded(ev, av[a].name, x)
                        ==> !#[trigger] att_expanded(ev, av[j as int].name, x),
            decreases j - k,
        {
            let clash = match (&ex[k], &ex[j]) {
                (Some(a), Some(b)) => xeq(a, b),
                _ => false,
            };
            if clash {
                proof {
                    let x = xv(ex@[k as int]->Some_0);
                    assert(ex_ok(ev, av[k as int], ex@[k as int]));
                    assert(ex_ok(ev, av[j as int], ex@[j as int]));
                    assert(att_expanded(ev, av[k as int].name, x));
                    assert(att_expanded(ev, av[j as int].name, x));
                }
                return false;
            }
            proof {
                assert(ex_ok(ev, av[k as int], ex@[k as int]));
                assert(ex_ok(ev, av[j as int], ex@[j as int]));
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

} // verus!
