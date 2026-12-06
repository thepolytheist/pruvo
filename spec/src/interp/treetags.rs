//! The tree and the start tags of a document (decision 0012, point 3): a trace of the document
//! element as the raw tree (`tree::tree_element_t`) and a trace of it as start tags
//! (`defaults::tag_element_t`) name the same elements in the same order, with the same specified
//! attributes. So the measures of the defaults applied to the tree (`defaults::tree_measures`)
//! can be read from the tree.
//!
//! Two parts:
//!
//! - **Uniqueness** (`tu2`): two traced grammars of the same shape, read over the same string,
//!   end at the same place and their traces are related, production by production, as
//!   `interp::content::tu` does for one grammar. Here: any trace as nodes and any trace as start
//!   tags, whatever their depths and fuels, give the same names (`lemma_tree_tags_names`).
//! - **Existence** (`interp::simtrace::sim`): a trace as nodes gives a trace as start tags at the
//!   same depth and fuel (`lemma_tree_tags_exist`).

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::{not_lt_amp, p_char_data};
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::defaults::*;
#[cfg(verus_only)]
use crate::element::{
    content_with, element_at, element_with, p_element, p_empty_elem_tag, p_etag, p_stag,
};
#[cfg(verus_only)]
use crate::expansion::{content_t_with, legal_char_ref, nothing, reference_t, rt_of};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::content::*;
#[cfg(verus_only)]
use crate::interp::simtrace::*;
#[cfg(verus_only)]
use crate::interp::tags::lemma_t_mid;
#[cfg(verus_only)]
use crate::interp::unique::*;
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::references::{p_char_ref, p_entity_ref, p_reference};
#[cfg(verus_only)]
use crate::traced::*;
#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;

verus! {

// --- Two grammars that end at one place, with related traces -----------------------------------

/// A relation between a trace in one grammar and a trace in the other.
pub type Rel2<A, B> = spec_fn(Seq<A>, Seq<B>) -> bool;

/// A trace of `a` and a trace of `b` that start at one place, each followed by a string of `f`,
/// end at one place and are related by `r`.
#[verifier::opaque]
pub open spec fn tu2<A, B>(a: Traced<A>, b: Traced<B>, f: Lang, r: Rel2<A, B>) -> bool {
    forall|s: Seq<u32>, i: int, j: int, k: int, o1: Seq<A>, o2: Seq<B>|
        #![trigger a(s.subrange(i, j), o1), b(s.subrange(i, k), o2), starts(f, s, j), starts(f, s, k)]
        0 <= i <= j <= s.len() && i <= k <= s.len() && a(s.subrange(i, j), o1) && b(s.subrange(i, k), o2) && starts(f, s, j)
            && starts(f, s, k) ==> j == k && r(o1, o2)
}

/// `r` relates the empty traces and is closed under concatenation. Opaque: its quantifier would
/// loop; use `lemma_rc_empty` and `lemma_rc_cat`.
#[verifier::opaque]
pub open spec fn rcat<A, B>(r: Rel2<A, B>) -> bool {
    &&& r(Seq::empty(), Seq::empty())
    &&& forall|o1: Seq<A>, p1: Seq<B>, o2: Seq<A>, p2: Seq<B>| #![trigger r(o1 + o2, p1 + p2)] r(o1, p1) && r(o2, p2) ==> r(o1 + o2, p1 + p2)
}

pub proof fn lemma_rc_empty<A, B>(r: Rel2<A, B>)
    requires
        rcat(r),
    ensures
        r(Seq::empty(), Seq::empty()),
{
    reveal(rcat);
}

pub proof fn lemma_rc_cat<A, B>(r: Rel2<A, B>, o1: Seq<A>, p1: Seq<B>, o2: Seq<A>, p2: Seq<B>)
    requires
        rcat(r),
        r(o1, p1),
        r(o2, p2),
    ensures
        r(o1 + o2, p1 + p2),
{
    reveal(rcat);
}

pub proof fn lemma_u2<A, B>(a: Traced<A>, b: Traced<B>, f: Lang, r: Rel2<A, B>, s: Seq<u32>, i: int, j: int, k: int, o1: Seq<A>, o2: Seq<B>)
    requires
        tu2(a, b, f, r),
        0 <= i <= j <= s.len(),
        i <= k <= s.len(),
        a(s.subrange(i, j), o1),
        b(s.subrange(i, k), o2),
        starts(f, s, j),
        starts(f, s, k),
    ensures
        j == k,
        r(o1, o2),
{
    reveal(tu2);
}

/// Leaves: languages that end at one place, and traces of one string that are related.
pub proof fn lemma_u2_leaf<A, B>(a: Traced<A>, b: Traced<B>, la: Lang, lb: Lang, f: Lang, r: Rel2<A, B>)
    requires
        tl(a, la),
        tl(b, lb),
        det2(la, lb, f),
        forall|s: Seq<u32>, o1: Seq<A>, o2: Seq<B>| #[trigger] a(s, o1) && #[trigger] b(s, o2) ==> r(o1, o2),
    ensures
        tu2(a, b, f, r),
{
    reveal(tu2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int, o1: Seq<A>, o2: Seq<B>|
        #![trigger a(s.subrange(i, j), o1), b(s.subrange(i, k), o2), starts(f, s, j), starts(f, s, k)]
        0 <= i <= j <= s.len() && i <= k <= s.len() && a(s.subrange(i, j), o1) && b(s.subrange(i, k), o2) && starts(f, s, j)
            && starts(f, s, k) implies j == k && r(o1, o2) by {
        lemma_det2(la, lb, f, s, i, j, k);
    }
}

/// `t_cat`.
pub proof fn lemma_u2_cat<A, B>(a1: Traced<A>, a2: Traced<A>, b1: Traced<B>, b2: Traced<B>, la: Lang, lb: Lang, f: Lang, r: Rel2<A, B>)
    requires
        tl(a2, lb),
        tl(b2, lb),
        tu2(a1, b1, cat(lb, f), r),
        tu2(a2, b2, f, r),
        rcat(r),
    ensures
        tu2(t_cat(a1, a2), t_cat(b1, b2), f, r),
{
    reveal(tu2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int, o1: Seq<A>, o2: Seq<B>|
        #![trigger t_cat(a1, a2)(s.subrange(i, j), o1), t_cat(b1, b2)(s.subrange(i, k), o2), starts(f, s, j), starts(f, s, k)]
        0 <= i <= j <= s.len() && i <= k <= s.len() && t_cat(a1, a2)(s.subrange(i, j), o1) && t_cat(b1, b2)(s.subrange(i, k), o2)
            && starts(f, s, j) && starts(f, s, k) implies j == k && r(o1, o2) by {
        let (m1, q1) = lemma_t_mid(a1, a2, s, i, j, o1);
        let (m2, q2) = lemma_t_mid(b1, b2, s, i, k, o2);
        lemma_starts_cat(lb, f, s, m1, j);
        lemma_starts_cat(lb, f, s, m2, k);
        lemma_u2(a1, b1, cat(lb, f), r, s, i, m1, m2, o1.subrange(0, q1), o2.subrange(0, q2));
        lemma_u2(a2, b2, f, r, s, m1, j, k, o1.subrange(q1, o1.len() as int), o2.subrange(q2, o2.len() as int));
        assert(o1 =~= o1.subrange(0, q1) + o1.subrange(q1, o1.len() as int));
        assert(o2 =~= o2.subrange(0, q2) + o2.subrange(q2, o2.len() as int));
        lemma_rc_cat(r, o1.subrange(0, q1), o2.subrange(0, q2), o1.subrange(q1, o1.len() as int), o2.subrange(q2, o2.len() as int));
    }
}

/// `t_alt`.
pub proof fn lemma_u2_alt<A, B>(a1: Traced<A>, a2: Traced<A>, b1: Traced<B>, b2: Traced<B>, la: Lang, lb: Lang, f: Lang, r: Rel2<A, B>)
    requires
        tl(a1, la),
        tl(b1, la),
        tl(a2, lb),
        tl(b2, lb),
        tu2(a1, b1, f, r),
        tu2(a2, b2, f, r),
        excl(la, lb),
    ensures
        tu2(t_alt(a1, a2), t_alt(b1, b2), f, r),
{
    reveal(tu2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int, o1: Seq<A>, o2: Seq<B>|
        #![trigger t_alt(a1, a2)(s.subrange(i, j), o1), t_alt(b1, b2)(s.subrange(i, k), o2), starts(f, s, j), starts(f, s, k)]
        0 <= i <= j <= s.len() && i <= k <= s.len() && t_alt(a1, a2)(s.subrange(i, j), o1) && t_alt(b1, b2)(s.subrange(i, k), o2)
            && starts(f, s, j) && starts(f, s, k) implies j == k && r(o1, o2) by {
        if a1(s.subrange(i, j), o1) && b1(s.subrange(i, k), o2) {
        } else if a2(s.subrange(i, j), o1) && b2(s.subrange(i, k), o2) {
        } else if a1(s.subrange(i, j), o1) {
            lemma_excl_use(la, lb, s, i, j, k);
        } else {
            lemma_excl_use(la, lb, s, i, k, j);
        }
    }
}

/// `t_opt`.
pub proof fn lemma_u2_opt<A, B>(a: Traced<A>, b: Traced<B>, la: Lang, f: Lang, r: Rel2<A, B>)
    requires
        tl(a, la),
        tl(b, la),
        tu2(a, b, f, r),
        excl(la, f),
        rcat(r),
    ensures
        tu2(t_opt(a), t_opt(b), f, r),
{
    reveal(tu2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int, o1: Seq<A>, o2: Seq<B>|
        #![trigger t_opt(a)(s.subrange(i, j), o1), t_opt(b)(s.subrange(i, k), o2), starts(f, s, j), starts(f, s, k)]
        0 <= i <= j <= s.len() && i <= k <= s.len() && t_opt(a)(s.subrange(i, j), o1) && t_opt(b)(s.subrange(i, k), o2)
            && starts(f, s, j) && starts(f, s, k) implies j == k && r(o1, o2) by {
        if a(s.subrange(i, j), o1) && b(s.subrange(i, k), o2) {
        } else if b(s.subrange(i, k), o2) {
            let e = choose|e: int| j <= e <= s.len() && #[trigger] f(s.subrange(j, e));
            lemma_excl_use(la, f, s, i, k, e);
        } else if a(s.subrange(i, j), o1) {
            let e = choose|e: int| k <= e <= s.len() && #[trigger] f(s.subrange(k, e));
            lemma_excl_use(la, f, s, i, j, e);
        } else {
            assert(o1 =~= Seq::<A>::empty());
            assert(o2 =~= Seq::<B>::empty());
            lemma_rc_empty(r);
        }
    }
}

/// The induction of `lemma_u2_star`.
proof fn lemma_u2_star_at<A, B>(a: Traced<A>, b: Traced<B>, la: Lang, f: Lang, r: Rel2<A, B>, s: Seq<u32>, i: int, j: int, k: int, o1: Seq<A>, o2: Seq<B>)
    requires
        tl(a, la),
        tl(b, la),
        tu2(a, b, cat(star(la), f), r),
        excl(la, f),
        rcat(r),
        0 <= i <= j <= s.len(),
        i <= k <= s.len(),
        in_t_star(a, s.subrange(i, j), o1),
        in_t_star(b, s.subrange(i, k), o2),
        starts(f, s, j),
        starts(f, s, k),
    ensures
        j == k,
        r(o1, o2),
    decreases j - i + k - i,
{
    if j == i && k == i {
        assert(s.subrange(i, j).len() == 0);
        assert(o1 =~= Seq::<A>::empty());
        assert(o2 =~= Seq::<B>::empty());
        lemma_rc_empty(r);
    } else if j == i {
        let (p, oo) = lemma_star_piece(b, s, i, k, o2);
        let e = choose|e: int| j <= e <= s.len() && #[trigger] f(s.subrange(j, e));
        lemma_excl_use(la, f, s, i, p, e);
    } else if k == i {
        let (p, oo) = lemma_star_piece(a, s, i, j, o1);
        let e = choose|e: int| k <= e <= s.len() && #[trigger] f(s.subrange(k, e));
        lemma_excl_use(la, f, s, i, p, e);
    } else {
        let (p1, a1) = lemma_star_piece(a, s, i, j, o1);
        let (p2, a2) = lemma_star_piece(b, s, i, k, o2);
        let r1 = o1.subrange(a1.len() as int, o1.len() as int);
        let r2 = o2.subrange(a2.len() as int, o2.len() as int);
        lemma_tl_star_at(a, la, s.subrange(p1, j), r1);
        lemma_tl_star_at(b, la, s.subrange(p2, k), r2);
        lemma_starts_cat(star(la), f, s, p1, j);
        lemma_starts_cat(star(la), f, s, p2, k);
        lemma_u2(a, b, cat(star(la), f), r, s, i, p1, p2, a1, a2);
        lemma_u2_star_at(a, b, la, f, r, s, p1, j, k, r1, r2);
        assert(o1 =~= a1 + r1);
        assert(o2 =~= a2 + r2);
        lemma_rc_cat(r, a1, a2, r1, r2);
    }
}

/// `t_star`.
pub proof fn lemma_u2_star<A, B>(a: Traced<A>, b: Traced<B>, la: Lang, f: Lang, r: Rel2<A, B>)
    requires
        tl(a, la),
        tl(b, la),
        tu2(a, b, cat(star(la), f), r),
        excl(la, f),
        rcat(r),
    ensures
        tu2(t_star(a), t_star(b), f, r),
{
    reveal(tu2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int, o1: Seq<A>, o2: Seq<B>|
        #![trigger t_star(a)(s.subrange(i, j), o1), t_star(b)(s.subrange(i, k), o2), starts(f, s, j), starts(f, s, k)]
        0 <= i <= j <= s.len() && i <= k <= s.len() && t_star(a)(s.subrange(i, j), o1) && t_star(b)(s.subrange(i, k), o2)
            && starts(f, s, j) && starts(f, s, k) implies j == k && r(o1, o2) by {
        lemma_u2_star_at(a, b, la, f, r, s, i, j, k, o1, o2);
    }
}

// --- The strings of a traced grammar ---------------------------------------------------------------

pub proof fn lemma_tl_cat<A>(a: Traced<A>, b: Traced<A>, la: Lang, lb: Lang)
    requires
        tl(a, la),
        tl(b, lb),
    ensures
        tl(t_cat(a, b), cat(la, lb)),
{
    assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] t_cat(a, b)(s, o) implies cat(la, lb)(s) by {
        assert(s.subrange(0, s.len() as int) =~= s);
        let (m, q) = lemma_t_mid(a, b, s, 0, s.len() as int, o);
    }
}

pub proof fn lemma_tl_alt<A>(a: Traced<A>, b: Traced<A>, la: Lang, lb: Lang)
    requires
        tl(a, la),
        tl(b, lb),
    ensures
        tl(t_alt(a, b), alt(la, lb)),
{
}

pub proof fn lemma_tl_opt<A>(a: Traced<A>, la: Lang)
    requires
        tl(a, la),
    ensures
        tl(t_opt(a), opt(la)),
{
}

pub proof fn lemma_tl_star<A>(a: Traced<A>, la: Lang)
    requires
        tl(a, la),
    ensures
        tl(t_star(a), star(la)),
{
    assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] t_star(a)(s, o) implies star(la)(s) by {
        lemma_tl_star_at(a, la, s, o);
    }
}

pub proof fn lemma_tl_sub<A>(a: Traced<A>, l1: Lang, l2: Lang)
    requires
        tl(a, l1),
        forall|t: Seq<u32>| #[trigger] l1(t) ==> l2(t),
    ensures
        tl(a, l2),
{
}

// --- Names --------------------------------------------------------------------------------------

/// The names of the attributes among `ats` that a tag specifies, in order.
pub open spec fn spec_names(ats: Seq<RawAttribute>) -> Seq<Seq<u32>>
    decreases ats.len(),
{
    if ats.len() == 0 {
        Seq::empty()
    } else {
        (if ats[0].specified {
            seq![ats[0].name]
        } else {
            Seq::empty()
        }) + spec_names(ats.subrange(1, ats.len() as int))
    }
}

/// The names of the start tags among the events `evs`, in order: for each, its element type, then
/// the names of the attributes it specifies (`defaults::tag_names_t`).
pub open spec fn ev_names(evs: Seq<Event>) -> Seq<Seq<Seq<u32>>>
    decreases evs.len(),
{
    if evs.len() == 0 {
        Seq::empty()
    } else {
        (match evs[0] {
            Event::Start(n, ats) => seq![seq![n] + spec_names(ats)],
            _ => Seq::empty(),
        }) + ev_names(evs.subrange(1, evs.len() as int))
    }
}

/// The events of the nodes `ns`, one after the other.
pub open spec fn ser_seq(ns: Seq<RawNode>) -> Seq<Event>
    decreases ns.len(),
{
    if ns.len() == 0 {
        Seq::empty()
    } else {
        ser_node(ns[0]) + ser_seq(ns.subrange(1, ns.len() as int))
    }
}

/// The names of the elements among the nodes `ns` and their descendants, in document order.
pub open spec fn nn(ns: Seq<RawNode>) -> Seq<Seq<Seq<u32>>> {
    ev_names(ser_seq(ns))
}

/// The names of the start tag `t` (`defaults::tag_names_t`), if it has them.
pub open spec fn tag_nm(t: Seq<u32>) -> Seq<Seq<u32>> {
    choose|ns: Seq<Seq<u32>>| #[trigger] tag_names_t()(t, ns)
}

/// The names of the start tags `ts`.
pub open spec fn tn(ts: Seq<Seq<u32>>) -> Seq<Seq<Seq<u32>>> {
    Seq::new(ts.len(), |i: int| tag_nm(ts[i]))
}

/// Every start tag in `ts` has names.
pub open spec fn named(ts: Seq<Seq<u32>>) -> bool {
    forall|i: int| 0 <= i < ts.len() ==> tag_names_t()(#[trigger] ts[i], tag_nm(ts[i]))
}

/// Nodes and start tags that name the same elements.
pub open spec fn nrel() -> Rel2<RawNode, Seq<u32>> {
    |o: Seq<RawNode>, ts: Seq<Seq<u32>>| nn(o) == tn(ts) && named(ts)
}

pub proof fn lemma_spec_names_app(a: Seq<RawAttribute>, b: Seq<RawAttribute>)
    ensures
        spec_names(a + b) == spec_names(a) + spec_names(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(spec_names(a) + spec_names(b) =~= spec_names(b));
    } else {
        let a1 = a.subrange(1, a.len() as int);
        lemma_spec_names_app(a1, b);
        assert((a + b).subrange(1, (a + b).len() as int) =~= a1 + b);
        assert((a + b)[0] == a[0]);
        let h: Seq<Seq<u32>> = if a[0].specified {
            seq![a[0].name]
        } else {
            Seq::empty()
        };
        assert(h + (spec_names(a1) + spec_names(b)) =~= (h + spec_names(a1)) + spec_names(b));
    }
}

/// When every attribute in `ats` is specified, their names; when none is, none.
pub proof fn lemma_spec_names_all(ats: Seq<RawAttribute>, sp: bool)
    requires
        forall|i: int| 0 <= i < ats.len() ==> (#[trigger] ats[i]).specified == sp,
    ensures
        spec_names(ats) == (if sp {
            Seq::new(ats.len(), |i: int| ats[i].name)
        } else {
            Seq::empty()
        }),
    decreases ats.len(),
{
    if ats.len() > 0 {
        let a1 = ats.subrange(1, ats.len() as int);
        assert forall|i: int| 0 <= i < a1.len() implies (#[trigger] a1[i]).specified == sp by {
            assert(a1[i] == ats[i + 1]);
        }
        lemma_spec_names_all(a1, sp);
        if sp {
            assert(seq![ats[0].name] + Seq::new(a1.len(), |i: int| a1[i].name) =~= Seq::new(ats.len(), |i: int| ats[i].name));
        } else {
            assert(Seq::<Seq<u32>>::empty() + Seq::<Seq<u32>>::empty() =~= Seq::<Seq<u32>>::empty());
        }
    } else {
        assert(Seq::new(ats.len(), |i: int| ats[i].name) =~= Seq::<Seq<u32>>::empty());
    }
}

pub proof fn lemma_ev_names_app(a: Seq<Event>, b: Seq<Event>)
    ensures
        ev_names(a + b) == ev_names(a) + ev_names(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(ev_names(a) + ev_names(b) =~= ev_names(b));
    } else {
        let a1 = a.subrange(1, a.len() as int);
        lemma_ev_names_app(a1, b);
        assert((a + b).subrange(1, (a + b).len() as int) =~= a1 + b);
        assert((a + b)[0] == a[0]);
        let h: Seq<Seq<Seq<u32>>> = match a[0] {
            Event::Start(n, ats) => seq![seq![n] + spec_names(ats)],
            _ => Seq::empty(),
        };
        assert(h + (ev_names(a1) + ev_names(b)) =~= (h + ev_names(a1)) + ev_names(b));
    }
}

pub proof fn lemma_ser_seq_app(a: Seq<RawNode>, b: Seq<RawNode>)
    ensures
        ser_seq(a + b) == ser_seq(a) + ser_seq(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(ser_seq(a) + ser_seq(b) =~= ser_seq(b));
    } else {
        let a1 = a.subrange(1, a.len() as int);
        lemma_ser_seq_app(a1, b);
        assert((a + b).subrange(1, (a + b).len() as int) =~= a1 + b);
        assert((a + b)[0] == a[0]);
        assert(ser_node(a[0]) + (ser_seq(a1) + ser_seq(b)) =~= (ser_node(a[0]) + ser_seq(a1)) + ser_seq(b));
    }
}

/// The names of nodes side by side.
pub proof fn lemma_nn_app(a: Seq<RawNode>, b: Seq<RawNode>)
    ensures
        nn(a + b) == nn(a) + nn(b),
{
    lemma_ser_seq_app(a, b);
    lemma_ev_names_app(ser_seq(a), ser_seq(b));
}

/// The events of one node.
pub proof fn lemma_ser_one(x: RawNode)
    ensures
        ser_seq(seq![x]) == ser_node(x),
{
    reveal_with_fuel(ser_seq, 2);
    assert(seq![x].subrange(1, 1) =~= Seq::<RawNode>::empty());
    assert(ser_node(x) + Seq::<Event>::empty() =~= ser_node(x));
}

/// Text, comments and PIs name no element.
pub proof fn lemma_nn_leaf(x: RawNode)
    requires
        !(x is Element),
    ensures
        nn(seq![x]) == Seq::<Seq<Seq<u32>>>::empty(),
{
    lemma_ser_one(x);
    let ev = ser_node(x);
    assert(ev.len() == 1);
    assert(ev.subrange(1, 1) =~= Seq::<Event>::empty());
    assert(!(ev[0] is Start));
    reveal_with_fuel(ev_names, 2);
    assert(ev_names(ev) =~= Seq::<Seq<Seq<u32>>>::empty());
}

/// The events of an element's first `k` children.
proof fn lemma_ser_children(e: RawElement, k: nat)
    requires
        k <= e.children.len(),
    ensures
        ser_children(RawNode::Element(e), k) == ser_seq(e.children.subrange(0, k as int)),
    decreases k,
{
    let c = e.children;
    if k == 0 {
        assert(c.subrange(0, 0) =~= Seq::<RawNode>::empty());
    } else {
        lemma_ser_children(e, (k - 1) as nat);
        assert(c.subrange(0, k as int) =~= c.subrange(0, k - 1) + seq![c[k - 1]]);
        lemma_ser_seq_app(c.subrange(0, k - 1), seq![c[k - 1]]);
        lemma_ser_one(c[k - 1]);
    }
}

/// An element names itself, then the elements among its children.
pub proof fn lemma_nn_element(e: RawElement)
    ensures
        nn(seq![RawNode::Element(e)]) == seq![seq![e.name] + spec_names(e.attributes)] + nn(e.children),
{
    let x = RawNode::Element(e);
    lemma_ser_one(x);
    lemma_ser_children(e, e.children.len());
    assert(e.children.subrange(0, e.children.len() as int) =~= e.children);
    let st = seq![Event::Start(e.name, e.attributes)];
    let en = seq![Event::End];
    let cs = ser_seq(e.children);
    assert(ser_node(x) == st + cs + en);
    lemma_ev_names_app(st + cs, en);
    lemma_ev_names_app(st, cs);
    assert(st.subrange(1, 1) =~= Seq::<Event>::empty());
    assert(en.subrange(1, 1) =~= Seq::<Event>::empty());
    reveal_with_fuel(ev_names, 2);
    assert(ev_names(st) =~= seq![seq![e.name] + spec_names(e.attributes)]);
    assert(ev_names(en) =~= Seq::<Seq<Seq<u32>>>::empty());
    assert(ev_names(st) + ev_names(cs) + ev_names(en) =~= ev_names(st) + ev_names(cs));
}

/// Merging text names the same elements.
pub proof fn lemma_nn_mt(ns: Seq<RawNode>)
    ensures
        nn(merge_text(ns)) == nn(ns),
    decreases ns.len(),
{
    if ns.len() == 0 {
    } else {
        let tl1 = ns.subrange(1, ns.len() as int);
        let rest = merge_text(tl1);
        lemma_nn_mt(tl1);
        lemma_mt_unfold(ns);
        assert(ns =~= seq![ns[0]] + tl1);
        lemma_nn_app(seq![ns[0]], tl1);
        match ns[0] {
            RawNode::Text(t) => {
                lemma_nn_leaf(ns[0]);
                assert(nn(ns) =~= nn(tl1));
                if t.len() == 0 {
                } else if rest.len() > 0 && rest[0] is Text {
                    let r1 = rest.subrange(1, rest.len() as int);
                    let x = RawNode::Text(t + rest[0]->Text_0);
                    assert(rest =~= seq![rest[0]] + r1);
                    lemma_nn_app(seq![rest[0]], r1);
                    lemma_nn_leaf(rest[0]);
                    lemma_nn_app(seq![x], r1);
                    lemma_nn_leaf(x);
                    assert(nn(rest) =~= nn(r1));
                    assert(nn(seq![x] + r1) =~= nn(r1));
                } else {
                    lemma_nn_app(seq![ns[0]], rest);
                    assert(nn(seq![ns[0]] + rest) =~= nn(rest));
                }
            },
            _ => {
                lemma_nn_app(seq![ns[0]], rest);
            },
        }
    }
}

/// Names side by side.
pub proof fn lemma_rcat_nrel()
    ensures
        rcat(nrel()),
{
    reveal(rcat);
    let r = nrel();
    assert(tn(Seq::empty()) =~= Seq::<Seq<Seq<u32>>>::empty());
    assert(r(Seq::empty(), Seq::empty()));
    assert forall|o1: Seq<RawNode>, p1: Seq<Seq<u32>>, o2: Seq<RawNode>, p2: Seq<Seq<u32>>|
        #![trigger r(o1 + o2, p1 + p2)]
        r(o1, p1) && r(o2, p2) implies r(o1 + o2, p1 + p2) by {
        lemma_nn_app(o1, o2);
        assert(tn(p1 + p2) =~= tn(p1) + tn(p2));
        assert forall|i: int| 0 <= i < (p1 + p2).len() implies tag_names_t()(#[trigger] (p1 + p2)[i], tag_nm((p1 + p2)[i])) by {
            if i < p1.len() {
                assert((p1 + p2)[i] == p1[i]);
            } else {
                assert((p1 + p2)[i] == p2[i - p1.len()]);
            }
        }
    }
}

/// The names of a start tag are those of its parts.
pub proof fn lemma_tag_nm(tag: Seq<u32>, ps: Seq<Seq<u32>>)
    requires
        tag_parts_t()(tag, ps),
    ensures
        tag_names_t()(tag, tag_nm(tag)),
        tag_nm(tag) == crate::interp::treemeasure::names_of(ps),
        ps.len() % 2 == 1,
{
    crate::interp::treemeasure::lemma_tag_names(tag, ps);
    let ns = tag_nm(tag);
    assert(tag_names_t()(tag, ns));
    let ps2 = crate::interp::treemeasure::lemma_tag_parts_of_names(tag, ns);
    crate::interp::tags::lemma_tag_parts_unique(tag, ps, ps2);
}

/// The names of a start tag are its element's type and the names of its specified attributes.
pub proof fn lemma_attrs_names(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>)
    requires
        tag_attributes(ctx, tag, n, ats),
    ensures
        tag_names_t()(tag, tag_nm(tag)),
        tag_nm(tag) == seq![n] + spec_names(ats),
{
    let (ps, ks, pos) = choose|ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>|
        #![trigger tag_parts_t()(tag, ps), ks.len(), pos.len()]
        {
            let m = ((ps.len() - 1) / 2) as int;
            let specified = Seq::new(m as nat, |i: int| ps[1 + 2 * i]);
            &&& tag_parts_t()(tag, ps)
            &&& ps.len() >= 1
            &&& ps[0] == n
            &&& m <= ats.len()
            &&& forall|i: int| 0 <= i < m ==> specified_att(ctx, n, ps[1 + 2 * i], ps[2 + 2 * i], #[trigger] ats[i])
            &&& ks.len() == ats.len() - m && pos.len() == ats.len() - m
            &&& forall|i: int| 0 <= i < ks.len() ==> !specified.contains(#[trigger] ats[m + i].name)
            &&& forall|i: int| 0 <= i < ks.len() ==> #[trigger] defaulted_att(ctx, n, ats[m + i].name, ks[i], ats[m + i]) && default_at(
                ctx,
                n,
                ats[m + i].name,
                ks[i],
                pos[i],
            )
            &&& forall|a: Seq<u32>|
                has_default(ctx.sa, ctx.x0, n, a) && !specified.contains(a) ==> exists|i: int|
                    0 <= i < ks.len() && #[trigger] ats[m + i].name == a
            &&& forall|i: int, j: int|
                0 <= i < j < ks.len() ==> #[trigger] ks[i] < #[trigger] ks[j] || (ks[i] == ks[j] && pos[i] < pos[j])
        };
    let m = ((ps.len() - 1) / 2) as int;
    lemma_tag_nm(tag, ps);
    crate::interp::treemeasure::lemma_names_specified(ps);
    let a1 = ats.subrange(0, m);
    let a2 = ats.subrange(m, ats.len() as int);
    assert(ats =~= a1 + a2);
    lemma_spec_names_app(a1, a2);
    assert forall|i: int| 0 <= i < a1.len() implies (#[trigger] a1[i]).specified == true by {
        assert(specified_att(ctx, n, ps[1 + 2 * i], ps[2 + 2 * i], ats[i]));
    }
    assert forall|i: int| 0 <= i < a2.len() implies (#[trigger] a2[i]).specified == false by {
        assert(a2[i] == ats[m + i]);
        assert(defaulted_att(ctx, n, ats[m + i].name, ks[i], ats[m + i]));
    }
    lemma_spec_names_all(a1, true);
    lemma_spec_names_all(a2, false);
    let nm = crate::interp::treemeasure::names_of(ps);
    assert(Seq::new(a1.len(), |i: int| a1[i].name) =~= crate::interp::attrs::specified_names(ps)) by {
        assert forall|i: int| 0 <= i < a1.len() implies a1[i].name == ps[1 + 2 * i] by {
            assert(specified_att(ctx, n, ps[1 + 2 * i], ps[2 + 2 * i], ats[i]));
        }
    }
    assert(nm =~= seq![nm[0]] + nm.subrange(1, nm.len() as int));
    assert(spec_names(a1) + spec_names(a2) =~= spec_names(a1));
}

// --- The strings of the two grammars ----------------------------------------------------------------

/// The items of [43] as start tags, as in `defaults::tag_element_t_with`: `element | Reference |
/// CDSect | PI | Comment`.
pub open spec fn tag_it(ec: Traced<Seq<u32>>, el: Traced<Seq<u32>>) -> Traced<Seq<u32>> {
    t_alt(
        el,
        t_alt(
            reference_t(nothing(), ec),
            t_alt(t_lang(p_cd_sect(), nothing()), t_alt(t_lang(p_pi(), nothing()), t_lang(p_comment(), nothing()))),
        ),
    )
}

pub proof fn lemma_tl_wrap<A>(a: Traced<A>, w: spec_fn(Seq<u32>, Seq<A>, A) -> bool, l: Lang)
    requires
        tl(a, l),
    ensures
        tl(t_wrap(a, w), l),
{
    assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] t_wrap(a, w)(s, o) implies l(s) by {
        let (inner, x) = choose|inner: Seq<A>, x: A| #[trigger] a(s, inner) && #[trigger] w(s, inner, x) && o == seq![x];
    }
}

/// [43] as nodes: its strings.
pub proof fn lemma_tl_tree_content(ec: Traced<RawNode>, el: Traced<RawNode>, e: Lang)
    requires
        tl(ec, p_entity_ref()),
        tl(el, e),
    ensures
        tl(item_t(ec, el), item_with(e)),
        tl(t_opt(t_lang(p_char_data(), text_leaf())), opt(p_char_data())),
        tl(tree_content_with(ec, el), content_with(e)),
{
    let crt = crate::interp::treel::char_leaf_l();
    let cdt = t_lang(p_cd_sect(), cdata_leaf());
    let cmt = t_lang(p_comment(), comment_leaf());
    let cd = t_opt(t_lang(p_char_data(), text_leaf()));
    lemma_pi_leaf();
    assert(tl(crt, p_char_ref()));
    lemma_tl_alt(ec, crt, p_entity_ref(), p_char_ref());
    lemma_tl_alt(pi_leaf(), cmt, p_pi(), p_comment());
    lemma_tl_alt(cdt, t_alt(pi_leaf(), cmt), p_cd_sect(), alt(p_pi(), p_comment()));
    lemma_tl_alt(t_alt(ec, crt), t_alt(cdt, t_alt(pi_leaf(), cmt)), p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())));
    lemma_tl_alt(el, t_alt(t_alt(ec, crt), t_alt(cdt, t_alt(pi_leaf(), cmt))), e, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment()))));
    lemma_tl_opt(t_lang(p_char_data(), text_leaf()), p_char_data());
    lemma_tl_cat(item_t(ec, el), cd, item_with(e), opt(p_char_data()));
    lemma_tl_star(t_cat(item_t(ec, el), cd), cat(item_with(e), opt(p_char_data())));
    lemma_tl_cat(cd, t_star(t_cat(item_t(ec, el), cd)), opt(p_char_data()), star(cat(item_with(e), opt(p_char_data()))));
}

/// [43] as start tags: its strings.
pub proof fn lemma_tl_tag_content(ec: Traced<Seq<u32>>, el: Traced<Seq<u32>>, e: Lang)
    requires
        tl(ec, p_entity_ref()),
        tl(el, e),
    ensures
        tl(tag_it(ec, el), item_with(e)),
        tl(t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>())), opt(p_char_data())),
        tl(content_t_with(nothing(), nothing(), ec, el), content_with(e)),
{
    let crt = t_lang(p_char_ref(), nothing::<Seq<u32>>());
    let cdt = t_lang(p_cd_sect(), nothing::<Seq<u32>>());
    let pit = t_lang(p_pi(), nothing::<Seq<u32>>());
    let cmt = t_lang(p_comment(), nothing::<Seq<u32>>());
    let cd = t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()));
    lemma_tl_alt(ec, crt, p_entity_ref(), p_char_ref());
    assert(reference_t(nothing(), ec) == t_alt(ec, crt));
    lemma_tl_alt(pit, cmt, p_pi(), p_comment());
    lemma_tl_alt(cdt, t_alt(pit, cmt), p_cd_sect(), alt(p_pi(), p_comment()));
    lemma_tl_alt(t_alt(ec, crt), t_alt(cdt, t_alt(pit, cmt)), p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())));
    lemma_tl_alt(el, t_alt(t_alt(ec, crt), t_alt(cdt, t_alt(pit, cmt))), e, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment()))));
    lemma_tl_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()), p_char_data());
    lemma_tl_cat(tag_it(ec, el), cd, item_with(e), opt(p_char_data()));
    lemma_tl_star(t_cat(tag_it(ec, el), cd), cat(item_with(e), opt(p_char_data())));
    lemma_tl_cat(cd, t_star(t_cat(tag_it(ec, el), cd)), opt(p_char_data()), star(cat(item_with(e), opt(p_char_data()))));
    assert(content_t_with(nothing(), nothing(), ec, el) == t_cat(cd, t_star(t_cat(tag_it(ec, el), cd))));
}

/// [39] as nodes: its strings.
pub proof fn lemma_tl_tree_with(ctx: TreeCtx, ec: Traced<RawNode>, el: Traced<RawNode>, e: Lang)
    requires
        tl(ec, p_entity_ref()),
        tl(el, e),
    ensures
        tl(tree_element_with(ctx, ec, el), element_with(e)),
{
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let et = t_lang(p_etag(), nothing::<RawNode>());
    let ct = tree_content_with(ec, el);
    lemma_tl_tree_content(ec, el, e);
    lemma_tl_cat(ct, et, content_with(e), p_etag());
    lemma_tl_cat(st, t_cat(ct, et), p_stag(), cat(content_with(e), p_etag()));
    lemma_tl_wrap(a1, w1, p_empty_elem_tag());
    lemma_tl_wrap(t_cat(st, t_cat(ct, et)), w2, cat(p_stag(), cat(content_with(e), p_etag())));
    lemma_tl_alt(t_wrap(a1, w1), t_wrap(t_cat(st, t_cat(ct, et)), w2), p_empty_elem_tag(), cat(p_stag(), cat(content_with(e), p_etag())));
}

/// [39] as start tags: its strings.
pub proof fn lemma_tl_tag_with(ec: Traced<Seq<u32>>, el: Traced<Seq<u32>>, e: Lang)
    requires
        tl(ec, p_entity_ref()),
        tl(el, e),
    ensures
        tl(tag_element_t_with(ec, el), element_with(e)),
{
    let st = t_lang(p_stag(), whole());
    let et = t_lang(p_etag(), nothing::<Seq<u32>>());
    let ct = content_t_with(nothing(), nothing(), ec, el);
    lemma_tl_tag_content(ec, el, e);
    lemma_tl_cat(ct, et, content_with(e), p_etag());
    lemma_tl_cat(st, t_cat(ct, et), p_stag(), cat(content_with(e), p_etag()));
    lemma_tl_alt(t_lang(p_empty_elem_tag(), whole()), t_cat(st, t_cat(ct, et)), p_empty_elem_tag(), cat(p_stag(), cat(content_with(e), p_etag())));
}

/// Production [39] matches its nested-depth instances.
pub proof fn lemma_element_like()
    ensures
        elem_like(p_element()),
{
    assert forall|t: Seq<u32>| #[trigger] p_element()(t) implies t.len() >= 2 && t[0] == 0x3C && crate::names::name_start_char()(t[1]) by {
        let d = choose|d: nat| #[trigger] element_at(d)(t);
        lemma_element_at_det(d);
    }
}

/// [39] as nodes, nested at most `d` deep: its strings.
pub proof fn lemma_tl_tree_at(ctx: TreeCtx, ec: Traced<RawNode>, d: nat)
    requires
        tl(ec, p_entity_ref()),
    ensures
        tl(tree_element_at(ctx, ec, d), element_at(d)),
        tl(tree_element_at(ctx, ec, d), p_element()),
    decreases d,
{
    if d > 0 {
        lemma_tl_tree_at(ctx, ec, (d - 1) as nat);
        lemma_tl_tree_with(ctx, ec, tree_element_at(ctx, ec, (d - 1) as nat), element_at((d - 1) as nat));
        assert(tree_element_at(ctx, ec, d) == tree_element_with(ctx, ec, tree_element_at(ctx, ec, (d - 1) as nat)));
        assert(element_at(d) == element_with(element_at((d - 1) as nat)));
    }
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] tree_element_at(ctx, ec, d)(s, o) implies p_element()(s) by {
        assert(element_at(d)(s));
    }
}

/// [39] as start tags, nested at most `d` deep: its strings.
pub proof fn lemma_tl_tag_at(ec: Traced<Seq<u32>>, d: nat)
    requires
        tl(ec, p_entity_ref()),
    ensures
        tl(tag_element_t_at(ec, d), element_at(d)),
        tl(tag_element_t_at(ec, d), p_element()),
    decreases d,
{
    if d > 0 {
        lemma_tl_tag_at(ec, (d - 1) as nat);
        lemma_tl_tag_with(ec, tag_element_t_at(ec, (d - 1) as nat), element_at((d - 1) as nat));
        assert(tag_element_t_at(ec, d) == tag_element_t_with(ec, tag_element_t_at(ec, (d - 1) as nat)));
        assert(element_at(d) == element_with(element_at((d - 1) as nat)));
    }
    assert forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] tag_element_t_at(ec, d)(s, o) implies p_element()(s) by {
        assert(element_at(d)(s));
    }
}

// --- Nodes and start tags name the same elements --------------------------------------------------

/// The nodes and the start tags that `in1` and `in2` give a reference name the same elements.
pub open spec fn nrel_n(in1: spec_fn(Seq<u32>, Seq<RawNode>) -> bool, in2: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool) -> bool {
    forall|n: Seq<u32>, ns: Seq<RawNode>, ts: Seq<Seq<u32>>| #[trigger] in1(n, ns) && #[trigger] in2(n, ts) ==> nrel()(ns, ts)
}

/// Leaves that hold no element, with no start tags.
proof fn lemma_u2_flat(a: Traced<RawNode>, b: Traced<Seq<u32>>, l: Lang, f: Lang)
    requires
        tl(a, l),
        tl(b, l),
        det(l, f),
        forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] a(s, o) ==> o.len() <= 1 && (o.len() == 1 ==> !(o[0] is Element)),
        forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] b(s, o) ==> o.len() == 0,
    ensures
        tu2(a, b, f, nrel()),
{
    assert forall|s: Seq<u32>, o1: Seq<RawNode>, o2: Seq<Seq<u32>>| #[trigger] a(s, o1) && #[trigger] b(s, o2) implies nrel()(o1, o2) by {
        if o1.len() == 1 {
            assert(o1 =~= seq![o1[0]]);
            lemma_nn_leaf(o1[0]);
        } else {
            assert(o1 =~= Seq::<RawNode>::empty());
        }
        assert(o2 =~= Seq::<Seq<u32>>::empty());
        assert(tn(o2) =~= Seq::<Seq<Seq<u32>>>::empty());
    }
    lemma_u2_leaf(a, b, l, l, f, nrel());
}

/// A [68] `EntityRef` in content.
pub proof fn lemma_u2_ref(in1: spec_fn(Seq<u32>, Seq<RawNode>) -> bool, in2: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool, f: Lang)
    requires
        nrel_n(in1, in2),
    ensures
        tu2(ref_nodes(in1), crate::defaults::ref_tags(in2), f, nrel()),
        tl(ref_nodes(in1), p_entity_ref()),
        tl(crate::defaults::ref_tags(in2), p_entity_ref()),
{
    lemma_reference_det(f);
    lemma_det_sub(p_entity_ref(), p_reference(), f);
    lemma_u2_leaf(ref_nodes(in1), crate::defaults::ref_tags(in2), p_entity_ref(), p_entity_ref(), f, nrel());
}

/// Optional [14] `CharData` before a string that starts with `<` or `&`.
proof fn lemma_u2_char_data(f: Lang)
    requires
        firsts(f, lt_amp_c()),
    ensures
        tu2(t_opt(t_lang(p_char_data(), text_leaf())), t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>())), f, nrel()),
{
    let cd = opt(p_char_data());
    lemma_char_data_run();
    assert forall|t: Seq<u32>| #[trigger] f(t) implies t.len() > 0 && !not_lt_amp()(t[0]) by {}
    lemma_det_run(cd, cd, not_lt_amp(), f);
    lemma_tl_opt(t_lang(p_char_data(), text_leaf()), p_char_data());
    lemma_tl_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()), p_char_data());
    lemma_u2_flat(t_opt(t_lang(p_char_data(), text_leaf())), t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>())), cd, f);
}

/// The items of [43].
pub proof fn lemma_u2_item(ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, el1: Traced<RawNode>, el2: Traced<Seq<u32>>, e: Lang, f: Lang)
    requires
        tl(ec1, p_entity_ref()),
        tl(ec2, p_entity_ref()),
        tu2(ec1, ec2, f, nrel()),
        tl(el1, e),
        tl(el2, e),
        tu2(el1, el2, f, nrel()),
        elem_like(e),
    ensures
        tu2(item_t(ec1, el1), tag_it(ec2, el2), f, nrel()),
{
    let crt = crate::interp::treel::char_leaf_l();
    let cdt = t_lang(p_cd_sect(), cdata_leaf());
    let cmt = t_lang(p_comment(), comment_leaf());
    let crt2 = t_lang(p_char_ref(), nothing::<Seq<u32>>());
    let cdt2 = t_lang(p_cd_sect(), nothing::<Seq<u32>>());
    let pit2 = t_lang(p_pi(), nothing::<Seq<u32>>());
    let cmt2 = t_lang(p_comment(), nothing::<Seq<u32>>());
    lemma_reference_det(f);
    lemma_det_sub(p_entity_ref(), p_reference(), f);
    lemma_det_sub(p_char_ref(), p_reference(), f);
    lemma_cd_sect_det(f);
    lemma_pi_det(f);
    lemma_comment_det(f);
    lemma_pi_leaf();
    assert(tl(crt, p_char_ref()));
    lemma_u2_flat(crt, crt2, p_char_ref(), f);
    lemma_u2_flat(cdt, cdt2, p_cd_sect(), f);
    lemma_u2_flat(pi_leaf(), pit2, p_pi(), f);
    lemma_u2_flat(cmt, cmt2, p_comment(), f);
    lemma_refs_excl();
    lemma_items_excl(e);
    lemma_tl_alt(ec1, crt, p_entity_ref(), p_char_ref());
    lemma_tl_alt(ec2, crt2, p_entity_ref(), p_char_ref());
    lemma_tl_alt(pi_leaf(), cmt, p_pi(), p_comment());
    lemma_tl_alt(pit2, cmt2, p_pi(), p_comment());
    lemma_tl_alt(cdt, t_alt(pi_leaf(), cmt), p_cd_sect(), alt(p_pi(), p_comment()));
    lemma_tl_alt(cdt2, t_alt(pit2, cmt2), p_cd_sect(), alt(p_pi(), p_comment()));
    lemma_tl_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pi_leaf(), cmt)), p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())));
    lemma_tl_alt(t_alt(ec2, crt2), t_alt(cdt2, t_alt(pit2, cmt2)), p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())));
    lemma_u2_alt(ec1, crt, ec2, crt2, p_entity_ref(), p_char_ref(), f, nrel());
    lemma_u2_alt(pi_leaf(), cmt, pit2, cmt2, p_pi(), p_comment(), f, nrel());
    lemma_u2_alt(cdt, t_alt(pi_leaf(), cmt), cdt2, t_alt(pit2, cmt2), p_cd_sect(), alt(p_pi(), p_comment()), f, nrel());
    lemma_u2_alt(
        t_alt(ec1, crt),
        t_alt(cdt, t_alt(pi_leaf(), cmt)),
        t_alt(ec2, crt2),
        t_alt(cdt2, t_alt(pit2, cmt2)),
        p_reference(),
        alt(p_cd_sect(), alt(p_pi(), p_comment())),
        f,
        nrel(),
    );
    lemma_u2_alt(
        el1,
        t_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pi_leaf(), cmt))),
        el2,
        t_alt(t_alt(ec2, crt2), t_alt(cdt2, t_alt(pit2, cmt2))),
        e,
        alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment()))),
        f,
        nrel(),
    );
    assert(reference_t(nothing(), ec2) == t_alt(ec2, crt2));
}

/// [43] `content` before a string that starts with `</`.
pub proof fn lemma_u2_content(ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, el1: Traced<RawNode>, el2: Traced<Seq<u32>>, e: Lang, h: Lang)
    requires
        tl(ec1, p_entity_ref()),
        tl(ec2, p_entity_ref()),
        forall|f: Lang| #[trigger] tu2(ec1, ec2, f, nrel()),
        tl(el1, e),
        tl(el2, e),
        forall|f: Lang| #[trigger] tu2(el1, el2, f, nrel()),
        elem_like(e),
        lt_slash(h),
    ensures
        tu2(tree_content_with(ec1, el1), content_t_with(nothing(), nothing(), ec2, el2), h, nrel()),
{
    let cdl = opt(p_char_data());
    let cdt = t_opt(t_lang(p_char_data(), text_leaf()));
    let cdt2 = t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()));
    let it = item_t(ec1, el1);
    let it2 = tag_it(ec2, el2);
    let ict = t_cat(it, cdt);
    let ict2 = t_cat(it2, cdt2);
    let lic = cat(item_with(e), cdl);
    let g = cat(star(lic), h);
    lemma_rcat_nrel();
    lemma_tl_tree_content(ec1, el1, e);
    lemma_tl_tag_content(ec2, el2, e);
    lemma_tl_cat(it, cdt, item_with(e), cdl);
    lemma_tl_cat(it2, cdt2, item_with(e), cdl);
    lemma_tl_star(ict, lic);
    lemma_tl_star(ict2, lic);
    lemma_item_vs_etag(e, h);
    lemma_excl_cat_left(item_with(e), cdl, h);
    lemma_firsts_cat(item_with(e), cdl, lt_amp_c());
    assert(firsts(h, lt_amp_c()));
    lemma_firsts_star_cat(lic, h, lt_amp_c(), lt_amp_c(), lt_amp_c());
    lemma_u2_char_data(g);
    assert(tu2(ec1, ec2, cat(cdl, g), nrel()));
    assert(tu2(el1, el2, cat(cdl, g), nrel()));
    lemma_u2_item(ec1, ec2, el1, el2, e, cat(cdl, g));
    lemma_u2_cat(it, cdt, it2, cdt2, item_with(e), cdl, g, nrel());
    lemma_u2_star(ict, ict2, lic, h, nrel());
    lemma_u2_cat(cdt, t_star(ict), cdt2, t_star(ict2), cdl, star(lic), h, nrel());
    assert(content_t_with(nothing(), nothing(), ec2, el2) == t_cat(cdt2, t_star(ict2)));
}

/// The node of an empty-element tag `s` names what its start tag does.
proof fn lemma_empty_node_rel(ctx: TreeCtx, s: Seq<u32>, o1: Seq<RawNode>)
    requires
        t_wrap(t_lang(p_empty_elem_tag(), nothing::<RawNode>()), |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x))(
            s,
            o1,
        ),
    ensures
        nrel()(o1, seq![s]),
{
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    let (inner, x) = choose|inner: Seq<RawNode>, x: RawNode| #[trigger] a1(s, inner) && #[trigger] w1(s, inner, x) && o1 == seq![x];
    assert(inner =~= Seq::<RawNode>::empty());
    lemma_rcat_nrel();
    lemma_rc_empty(nrel());
    lemma_tag_node_rel(ctx, s, inner, x, Seq::empty());
    assert(seq![s] + Seq::<Seq<u32>>::empty() =~= seq![s]);
}

/// The element node `x` of the start tag `tag` and the content nodes `inn` names that tag, then
/// what `inn` names.
proof fn lemma_tag_node_rel(ctx: TreeCtx, tag: Seq<u32>, inn: Seq<RawNode>, x: RawNode, rest: Seq<Seq<u32>>)
    requires
        element_node(ctx, tag, inn, x),
        nrel()(inn, rest),
    ensures
        nrel()(seq![x], seq![tag] + rest),
{
    hide(tag_attributes);
    hide(tag_names_t);
    hide(merge_text);
    let ee = choose|ee: RawElement|
        #![trigger tag_attributes(ctx, tag, ee.name, ee.attributes)]
        x == RawNode::Element(ee) && tag_attributes(ctx, tag, ee.name, ee.attributes) && ee.children == merge_text(inn);
    lemma_attrs_names(ctx, tag, ee.name, ee.attributes);
    lemma_nn_element(ee);
    lemma_nn_mt(inn);
    let o2 = seq![tag] + rest;
    assert(tn(o2) =~= seq![tag_nm(tag)] + tn(rest));
    assert forall|q: int| 0 <= q < o2.len() implies tag_names_t()(#[trigger] o2[q], tag_nm(o2[q])) by {
        if q > 0 {
            assert(o2[q] == rest[q - 1]);
        }
    }
}

/// The empty-element tag: one node, one start tag.
proof fn lemma_u2_empty_tag(ctx: TreeCtx, f: Lang)
    ensures
        tu2(
            t_wrap(t_lang(p_empty_elem_tag(), nothing::<RawNode>()), |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x)),
            t_lang(p_empty_elem_tag(), whole()),
            f,
            nrel(),
        ),
{
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    let b1 = t_lang(p_empty_elem_tag(), whole());
    lemma_tags_det(f);
    lemma_tl_wrap(a1, w1, p_empty_elem_tag());
    assert forall|s: Seq<u32>, o1: Seq<RawNode>, o2: Seq<Seq<u32>>| #[trigger] t_wrap(a1, w1)(s, o1) && #[trigger] b1(s, o2) implies nrel()(o1, o2) by {
        lemma_empty_node_rel(ctx, s, o1);
    }
    lemma_u2_leaf(t_wrap(a1, w1), b1, p_empty_elem_tag(), p_empty_elem_tag(), f, nrel());
}

/// One instance of `lemma_u2_stag`.
#[verifier::spinoff_prover]
proof fn lemma_u2_stag_at(
    ctx: TreeCtx,
    cn: Traced<RawNode>,
    cg: Traced<Seq<u32>>,
    ce: Lang,
    f: Lang,
    s: Seq<u32>,
    i: int,
    j: int,
    k: int,
    o1: Seq<RawNode>,
    o2: Seq<Seq<u32>>,
)
    requires
        tl(cn, ce),
        tl(cg, ce),
        tu2(cn, cg, f, nrel()),
        0 <= i <= j <= s.len(),
        i <= k <= s.len(),
        t_wrap(
            t_cat(t_lang(p_stag(), nothing::<RawNode>()), cn),
            |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
        )(s.subrange(i, j), o1),
        t_cat(t_lang(p_stag(), whole()), cg)(s.subrange(i, k), o2),
        starts(f, s, j),
        starts(f, s, k),
    ensures
        j == k,
        nrel()(o1, o2),
{
    hide(tag_attributes);
    hide(tag_names_t);
    hide(merge_text);
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let st2 = t_lang(p_stag(), whole());
    let inner2 = t_cat(st, cn);
    let w = s.subrange(i, j);
    let (inn, x) = choose|inn: Seq<RawNode>, x: RawNode| #[trigger] inner2(w, inn) && #[trigger] w2(w, inn, x) && o1 == seq![x];
    let (m1, q1) = lemma_t_mid(st, cn, s, i, j, inn);
    let (m2, q2) = lemma_t_mid(st2, cg, s, i, k, o2);
    let rest1 = inn.subrange(q1, inn.len() as int);
    let rest2 = o2.subrange(q2, o2.len() as int);
    assert(ce(s.subrange(m1, j)));
    assert(ce(s.subrange(m2, k)));
    lemma_starts_cat(ce, f, s, m1, j);
    lemma_starts_cat(ce, f, s, m2, k);
    lemma_tags_det(cat(ce, f));
    lemma_det2(p_stag(), p_stag(), cat(ce, f), s, i, m1, m2);
    lemma_u2(cn, cg, f, nrel(), s, m1, j, k, rest1, rest2);
    let tag = s.subrange(i, m1);
    assert(inn.subrange(0, q1) == nothing::<RawNode>()(s.subrange(i, m1)));
    assert(inn.subrange(0, q1).len() == 0);
    assert(inn =~= rest1);
    assert(o2.subrange(0, q2) == whole()(tag));
    assert(o2 =~= o2.subrange(0, q2) + rest2);
    assert(o2 =~= seq![tag] + rest2);
    let a = choose|a: int| 0 <= a <= w.len() && #[trigger] p_stag()(w.subrange(0, a)) && element_node(ctx, w.subrange(0, a), inn, x);
    assert(w.subrange(0, m1 - i) =~= tag);
    lemma_tags_det(anything());
    lemma_starts(anything(), w, a, a);
    lemma_starts(anything(), w, m1 - i, m1 - i);
    lemma_det2(p_stag(), p_stag(), anything(), w, 0, a, m1 - i);
    lemma_tag_node_rel(ctx, tag, inn, x, rest2);
}

/// A start tag, then `cn` as nodes or `cg` as start tags (content and end tag, strings of `ce`):
/// one node, and the start tag followed by those of `cg`.
#[verifier::spinoff_prover]
proof fn lemma_u2_stag(ctx: TreeCtx, cn: Traced<RawNode>, cg: Traced<Seq<u32>>, ce: Lang, f: Lang)
    requires
        tl(cn, ce),
        tl(cg, ce),
        tu2(cn, cg, f, nrel()),
    ensures
        tu2(
            t_wrap(
                t_cat(t_lang(p_stag(), nothing::<RawNode>()), cn),
                |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                    exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
            ),
            t_cat(t_lang(p_stag(), whole()), cg),
            f,
            nrel(),
        ),
{
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let st2 = t_lang(p_stag(), whole());
    let inner2 = t_cat(st, cn);
    let tg2 = t_cat(st2, cg);
    reveal(tu2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int, o1: Seq<RawNode>, o2: Seq<Seq<u32>>|
        #![trigger t_wrap(inner2, w2)(s.subrange(i, j), o1), tg2(s.subrange(i, k), o2), starts(f, s, j), starts(f, s, k)]
        0 <= i <= j <= s.len() && i <= k <= s.len() && t_wrap(inner2, w2)(s.subrange(i, j), o1) && tg2(s.subrange(i, k), o2)
            && starts(f, s, j) && starts(f, s, k) implies j == k && nrel()(o1, o2) by {
        lemma_u2_stag_at(ctx, cn, cg, ce, f, s, i, j, k, o1, o2);
    }
}

/// [39] as one element node and as its start tags, followed by `f`.
#[verifier::spinoff_prover]
proof fn lemma_u2_element_f(ctx: TreeCtx, ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, el1: Traced<RawNode>, el2: Traced<Seq<u32>>, e: Lang, f: Lang)
    requires
        tl(ec1, p_entity_ref()),
        tl(ec2, p_entity_ref()),
        forall|f: Lang| #[trigger] tu2(ec1, ec2, f, nrel()),
        tl(el1, e),
        tl(el2, e),
        forall|f: Lang| #[trigger] tu2(el1, el2, f, nrel()),
        elem_like(e),
    ensures
        tu2(tree_element_with(ctx, ec1, el1), tag_element_t_with(ec2, el2), f, nrel()),
{
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    let b1 = t_lang(p_empty_elem_tag(), whole());
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let st2 = t_lang(p_stag(), whole());
    let et = t_lang(p_etag(), nothing::<RawNode>());
    let et2 = t_lang(p_etag(), nothing::<Seq<u32>>());
    let ct = tree_content_with(ec1, el1);
    let ct2 = content_t_with(nothing(), nothing(), ec2, el2);
    let ce = cat(content_with(e), p_etag());
    let inner2 = t_cat(st, t_cat(ct, et));
    let tg2 = t_cat(st2, t_cat(ct2, et2));
    let h = cat(p_etag(), f);
    lemma_rcat_nrel();
    lemma_etag_lt_slash();
    lemma_lt_slash_cat(p_etag(), f);
    lemma_u2_content(ec1, ec2, el1, el2, e, h);
    lemma_tl_tree_content(ec1, el1, e);
    lemma_tl_tag_content(ec2, el2, e);
    lemma_tags_det(f);
    lemma_u2_flat(et, et2, p_etag(), f);
    lemma_u2_cat(ct, et, ct2, et2, content_with(e), p_etag(), f, nrel());
    lemma_tl_cat(ct, et, content_with(e), p_etag());
    lemma_tl_cat(ct2, et2, content_with(e), p_etag());
    lemma_tl_cat(st, t_cat(ct, et), p_stag(), ce);
    lemma_tl_cat(st2, t_cat(ct2, et2), p_stag(), ce);
    lemma_tl_wrap(a1, w1, p_empty_elem_tag());
    lemma_tl_wrap(inner2, w2, cat(p_stag(), ce));
    lemma_u2_empty_tag(ctx, f);
    lemma_u2_stag(ctx, t_cat(ct, et), t_cat(ct2, et2), ce, f);
    lemma_empty_vs_stag(ce);
    lemma_u2_alt(t_wrap(a1, w1), t_wrap(inner2, w2), b1, tg2, p_empty_elem_tag(), cat(p_stag(), ce), f, nrel());
}

/// [39] as nodes and as start tags, nested at most `d1` and `d2` deep.
pub proof fn lemma_u2_element_at(ctx: TreeCtx, ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, d1: nat, d2: nat)
    requires
        tl(ec1, p_entity_ref()),
        tl(ec2, p_entity_ref()),
        forall|f: Lang| #[trigger] tu2(ec1, ec2, f, nrel()),
    ensures
        forall|f: Lang| #[trigger] tu2(tree_element_at(ctx, ec1, d1), tag_element_t_at(ec2, d2), f, nrel()),
    decreases d1,
{
    if d1 == 0 || d2 == 0 {
        assert forall|f: Lang| #[trigger] tu2(tree_element_at(ctx, ec1, d1), tag_element_t_at(ec2, d2), f, nrel()) by {
            reveal(tu2);
        }
    } else {
        let el1 = tree_element_at(ctx, ec1, (d1 - 1) as nat);
        let el2 = tag_element_t_at(ec2, (d2 - 1) as nat);
        lemma_u2_element_at(ctx, ec1, ec2, (d1 - 1) as nat, (d2 - 1) as nat);
        lemma_tl_tree_at(ctx, ec1, (d1 - 1) as nat);
        lemma_tl_tag_at(ec2, (d2 - 1) as nat);
        lemma_element_like();
        assert(tree_element_at(ctx, ec1, d1) == tree_element_with(ctx, ec1, el1));
        assert(tag_element_t_at(ec2, d2) == tag_element_t_with(ec2, el2));
        assert forall|f: Lang| #[trigger] tu2(tree_element_at(ctx, ec1, d1), tag_element_t_at(ec2, d2), f, nrel()) by {
            lemma_u2_element_f(ctx, ec1, ec2, el1, el2, p_element(), f);
        }
    }
}

/// The content of a whole string, as nodes and as start tags, names the same elements.
pub proof fn lemma_content_rel(ctx: TreeCtx, ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, d1: nat, d2: nat, r: Seq<u32>, o1: Seq<RawNode>, o2: Seq<Seq<u32>>)
    requires
        tl(ec1, p_entity_ref()),
        tl(ec2, p_entity_ref()),
        forall|f: Lang| #[trigger] tu2(ec1, ec2, f, nrel()),
        tree_content_with(ec1, tree_element_at(ctx, ec1, d1))(r, o1),
        content_t_with(nothing(), nothing(), ec2, tag_element_t_at(ec2, d2))(r, o2),
    ensures
        nrel()(o1, o2),
{
    reveal_strlit("</");
    let h = lit(str("</"));
    let s = r + str("</");
    assert(lt_slash(h));
    let el1 = tree_element_at(ctx, ec1, d1);
    let el2 = tag_element_t_at(ec2, d2);
    lemma_u2_element_at(ctx, ec1, ec2, d1, d2);
    lemma_tl_tree_at(ctx, ec1, d1);
    lemma_tl_tag_at(ec2, d2);
    lemma_element_like();
    lemma_u2_content(ec1, ec2, el1, el2, p_element(), h);
    assert(s.subrange(0, r.len() as int) =~= r);
    assert(s.subrange(r.len() as int, r.len() as int + 2) =~= str("</"));
    lemma_starts(h, s, r.len() as int, r.len() as int + 2);
    lemma_u2(tree_content_with(ec1, el1), content_t_with(nothing(), nothing(), ec2, el2), h, nrel(), s, 0, r.len() as int, r.len() as int, o1, o2);
}

/// The nodes and the start tags a reference reads, through references nested at most `f1` and
/// `f2` deep, name the same elements.
pub proof fn lemma_nrel_refs(ctx: TreeCtx, f1: nat, f2: nat)
    ensures
        nrel_n(nodes_at(ctx, f1), tags_at(ctx.x, f2)),
    decreases f1,
{
    if f1 == 0 || f2 == 0 {
        assert forall|n: Seq<u32>, ns: Seq<RawNode>, ts: Seq<Seq<u32>>|
            #[trigger] nodes_at(ctx, f1)(n, ns) && #[trigger] tags_at(ctx.x, f2)(n, ts) implies nrel()(ns, ts) by {}
    } else {
        let in1 = nodes_at(ctx, (f1 - 1) as nat);
        let in2 = tags_at(ctx.x, (f2 - 1) as nat);
        let ec1 = ref_nodes(in1);
        let ec2 = ref_tags(in2);
        lemma_nrel_refs(ctx, (f1 - 1) as nat, (f2 - 1) as nat);
        assert forall|f: Lang| #[trigger] tu2(ec1, ec2, f, nrel()) by {
            lemma_u2_ref(in1, in2, f);
        }
        lemma_u2_ref(in1, in2, anything());
        assert(nodes_at(ctx, f1) == nodes_with(ctx, in1));
        assert(tags_at(ctx.x, f2) == tags_with(ctx.x, in2));
        assert forall|n: Seq<u32>, ns: Seq<RawNode>, ts: Seq<Seq<u32>>|
            #[trigger] nodes_at(ctx, f1)(n, ns) && #[trigger] tags_at(ctx.x, f2)(n, ts) implies nrel()(ns, ts) by {
            if exists|r: Seq<u32>| rt_of(ctx.x, n, r) {
                let r1 = choose|r: Seq<u32>| rt_of(ctx.x, n, r) && tree_content_t(ctx, ec1)(r, ns);
                let r2 = choose|r: Seq<u32>| rt_of(ctx.x, n, r) && tag_content_t(ec2)(r, ts);
                crate::interp::entities::lemma_rt_of_unique(ctx.x, n, r1, r2);
                let d1 = choose|d: nat| #[trigger] tree_content_with(ec1, tree_element_at(ctx, ec1, d))(r1, ns);
                let d2 = choose|d: nat| #[trigger] content_t_with(nothing(), nothing(), ec2, tag_element_t_at(ec2, d))(r1, ts);
                lemma_content_rel(ctx, ec1, ec2, d1, d2, r1, ns, ts);
            } else {
                lemma_nn_leaf(ns[0]);
                assert(ts =~= Seq::<Seq<u32>>::empty());
                assert(tn(ts) =~= Seq::<Seq<Seq<u32>>>::empty());
            }
        }
    }
}

/// Production [39], as nodes and as start tags, names the same elements, whatever the depths and
/// the fuels.
pub proof fn lemma_element_rel(ctx: TreeCtx, f1: nat, f2: nat, w: Seq<u32>, o1: Seq<RawNode>, o2: Seq<Seq<u32>>)
    requires
        tree_element_t(ctx, ref_nodes(nodes_at(ctx, f1)))(w, o1),
        tag_element_t(ref_tags(tags_at(ctx.x, f2)))(w, o2),
    ensures
        nrel()(o1, o2),
{
    let in1 = nodes_at(ctx, f1);
    let in2 = tags_at(ctx.x, f2);
    let ec1 = ref_nodes(in1);
    let ec2 = ref_tags(in2);
    lemma_nrel_refs(ctx, f1, f2);
    assert forall|f: Lang| #[trigger] tu2(ec1, ec2, f, nrel()) by {
        lemma_u2_ref(in1, in2, f);
    }
    lemma_u2_ref(in1, in2, anything());
    let d1 = choose|d: nat| #[trigger] tree_element_at(ctx, ec1, d)(w, o1);
    let d2 = choose|d: nat| #[trigger] tag_element_t_at(ec2, d)(w, o2);
    lemma_u2_element_at(ctx, ec1, ec2, d1, d2);
    assert(tu2(tree_element_at(ctx, ec1, d1), tag_element_t_at(ec2, d2), anything(), nrel()));
    let len = w.len() as int;
    assert(w.subrange(0, len) =~= w);
    lemma_starts(anything(), w, len, len);
    lemma_u2(tree_element_at(ctx, ec1, d1), tag_element_t_at(ec2, d2), anything(), nrel(), w, 0, len, len, o1, o2);
}

// --- A trace as nodes gives a trace as start tags ---------------------------------------------------

/// `nrel`, as a relation of `simtrace` (which also sees the string).
pub open spec fn srel() -> Rel<RawNode, Seq<u32>> {
    |s: Seq<u32>, o: Seq<RawNode>, o2: Seq<Seq<u32>>| nrel()(o, o2)
}

/// Every trace.
pub open spec fn gall() -> spec_fn(Seq<RawNode>) -> bool {
    |o: Seq<RawNode>| true
}

/// Each node list `in1` gives a name, `in2` gives it start tags naming the same elements.
pub open spec fn nsim(in1: spec_fn(Seq<u32>, Seq<RawNode>) -> bool, in2: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool) -> bool {
    forall|n: Seq<u32>, ns: Seq<RawNode>| #[trigger] in1(n, ns) ==> exists|ts: Seq<Seq<u32>>| #[trigger] in2(n, ts) && nrel()(ns, ts)
}

pub proof fn lemma_srel_ok()
    ensures
        rel_ok(srel(), gall()),
{
    reveal(rel_ok);
    lemma_rcat_nrel();
    lemma_rc_empty(nrel());
    assert forall|s1: Seq<u32>, o1: Seq<RawNode>, p1: Seq<Seq<u32>>, s2: Seq<u32>, o2: Seq<RawNode>, p2: Seq<Seq<u32>>|
        #![trigger srel()(s1 + s2, o1 + o2, p1 + p2)]
        srel()(s1, o1, p1) && srel()(s2, o2, p2) implies srel()(s1 + s2, o1 + o2, p1 + p2) by {
        lemma_rc_cat(nrel(), o1, p1, o2, p2);
    }
}

/// Leaves that hold no element, as start tags: none.
proof fn lemma_sim_flat(a: Traced<RawNode>, l: Lang)
    requires
        forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] a(s, o) ==> l(s) && o.len() <= 1 && (o.len() == 1 ==> !(o[0] is Element)),
    ensures
        sim(a, t_lang(l, nothing::<Seq<u32>>()), srel(), gall()),
{
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] a(s, o) && gall()(o) implies exists|o2: Seq<Seq<u32>>|
        #[trigger] t_lang(l, nothing::<Seq<u32>>())(s, o2) && srel()(s, o, o2) by {
        let e: Seq<Seq<u32>> = Seq::empty();
        if o.len() == 1 {
            assert(o =~= seq![o[0]]);
            lemma_nn_leaf(o[0]);
        } else {
            assert(o =~= Seq::<RawNode>::empty());
        }
        assert(tn(e) =~= Seq::<Seq<Seq<u32>>>::empty());
        assert(t_lang(l, nothing::<Seq<u32>>())(s, e));
    }
}

/// A [68] `EntityRef` in content.
proof fn lemma_sim_ref(in1: spec_fn(Seq<u32>, Seq<RawNode>) -> bool, in2: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool)
    requires
        nsim(in1, in2),
    ensures
        sim(ref_nodes(in1), ref_tags(in2), srel(), gall()),
{
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] ref_nodes(in1)(s, o) && gall()(o) implies exists|o2: Seq<Seq<u32>>|
        #[trigger] ref_tags(in2)(s, o2) && srel()(s, o, o2) by {
        let ts = choose|ts: Seq<Seq<u32>>| #[trigger] in2(crate::expansion::ref_name(s), ts) && nrel()(o, ts);
        assert(ref_tags(in2)(s, ts));
    }
}

/// [43] `content`.
proof fn lemma_sim_content(ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, el1: Traced<RawNode>, el2: Traced<Seq<u32>>)
    requires
        sim(ec1, ec2, srel(), gall()),
        sim(el1, el2, srel(), gall()),
    ensures
        sim(tree_content_with(ec1, el1), content_t_with(nothing(), nothing(), ec2, el2), srel(), gall()),
{
    let (r, g) = (srel(), gall());
    let crt = crate::interp::treel::char_leaf_l();
    let cdt = t_lang(p_cd_sect(), cdata_leaf());
    let cmt = t_lang(p_comment(), comment_leaf());
    let crt2 = t_lang(p_char_ref(), nothing::<Seq<u32>>());
    let cdt2 = t_lang(p_cd_sect(), nothing::<Seq<u32>>());
    let pit2 = t_lang(p_pi(), nothing::<Seq<u32>>());
    let cmt2 = t_lang(p_comment(), nothing::<Seq<u32>>());
    let cd = t_lang(p_char_data(), text_leaf());
    let cd2 = t_lang(p_char_data(), nothing::<Seq<u32>>());
    lemma_srel_ok();
    lemma_sim_flat(crt, p_char_ref());
    lemma_sim_flat(cdt, p_cd_sect());
    lemma_sim_flat(pi_leaf(), p_pi());
    lemma_sim_flat(cmt, p_comment());
    lemma_sim_flat(cd, p_char_data());
    lemma_sim_opt(cd, cd2, r, g);
    lemma_sim_alt(ec1, crt, ec2, crt2, r, g);
    lemma_sim_alt(pi_leaf(), cmt, pit2, cmt2, r, g);
    lemma_sim_alt(cdt, t_alt(pi_leaf(), cmt), cdt2, t_alt(pit2, cmt2), r, g);
    lemma_sim_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pi_leaf(), cmt)), t_alt(ec2, crt2), t_alt(cdt2, t_alt(pit2, cmt2)), r, g);
    lemma_sim_alt(
        el1,
        t_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pi_leaf(), cmt))),
        el2,
        t_alt(t_alt(ec2, crt2), t_alt(cdt2, t_alt(pit2, cmt2))),
        r,
        g,
    );
    assert(reference_t(nothing(), ec2) == t_alt(ec2, crt2));
    lemma_sim_cat(item_t(ec1, el1), t_opt(cd), tag_it(ec2, el2), t_opt(cd2), r, g);
    lemma_sim_star(t_cat(item_t(ec1, el1), t_opt(cd)), t_cat(tag_it(ec2, el2), t_opt(cd2)), r, g);
    lemma_sim_cat(t_opt(cd), t_star(t_cat(item_t(ec1, el1), t_opt(cd))), t_opt(cd2), t_star(t_cat(tag_it(ec2, el2), t_opt(cd2))), r, g);
    assert(content_t_with(nothing(), nothing(), ec2, el2) == t_cat(t_opt(cd2), t_star(t_cat(tag_it(ec2, el2), t_opt(cd2)))));
}

/// One instance of `lemma_sim_stag`.
#[verifier::spinoff_prover]
proof fn lemma_sim_stag_at(ctx: TreeCtx, cn: Traced<RawNode>, cg: Traced<Seq<u32>>, s: Seq<u32>, o: Seq<RawNode>)
    requires
        sim(cn, cg, srel(), gall()),
        t_wrap(
            t_cat(t_lang(p_stag(), nothing::<RawNode>()), cn),
            |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
        )(s, o),
    ensures
        exists|o2: Seq<Seq<u32>>| #[trigger] t_cat(t_lang(p_stag(), whole()), cg)(s, o2) && srel()(s, o, o2),
{
    hide(tag_attributes);
    hide(element_node);
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let st2 = t_lang(p_stag(), whole());
    let inner2 = t_cat(st, cn);
    let tg2 = t_cat(st2, cg);
    let len = s.len() as int;
    let (inn, x) = choose|inn: Seq<RawNode>, x: RawNode| #[trigger] inner2(s, inn) && #[trigger] w2(s, inn, x) && o == seq![x];
    assert(s.subrange(0, len) =~= s);
    let (m, q) = lemma_t_mid(st, cn, s, 0, len, inn);
    assert(inn.subrange(0, q) == nothing::<RawNode>()(s.subrange(0, m)));
    assert(inn.subrange(0, q).len() == 0);
    assert(inn =~= inn.subrange(q, inn.len() as int));
    assert(cn(s.subrange(m, len), inn));
    let rest = choose|o2: Seq<Seq<u32>>| #[trigger] cg(s.subrange(m, len), o2) && srel()(s.subrange(m, len), inn, o2);
    let tag = s.subrange(0, m);
    let a = choose|a: int| 0 <= a <= s.len() && #[trigger] p_stag()(s.subrange(0, a)) && element_node(ctx, s.subrange(0, a), inn, x);
    lemma_tags_det(anything());
    lemma_starts(anything(), s, a, a);
    lemma_starts(anything(), s, m, m);
    lemma_det2(p_stag(), p_stag(), anything(), s, 0, a, m);
    lemma_tag_node_rel(ctx, tag, inn, x, rest);
    let o2 = seq![tag] + rest;
    assert(o2.subrange(0, 1) =~= whole()(tag));
    assert(o2.subrange(1, o2.len() as int) =~= rest);
    assert(st2(s.subrange(0, m), o2.subrange(0, 1)));
    assert(tg2(s, o2));
}

/// The start tag, content and end tag of one element node.
#[verifier::spinoff_prover]
proof fn lemma_sim_stag(ctx: TreeCtx, cn: Traced<RawNode>, cg: Traced<Seq<u32>>)
    requires
        sim(cn, cg, srel(), gall()),
    ensures
        sim(
            t_wrap(
                t_cat(t_lang(p_stag(), nothing::<RawNode>()), cn),
                |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                    exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
            ),
            t_cat(t_lang(p_stag(), whole()), cg),
            srel(),
            gall(),
        ),
{
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let st2 = t_lang(p_stag(), whole());
    let inner2 = t_cat(st, cn);
    let tg2 = t_cat(st2, cg);
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] t_wrap(inner2, w2)(s, o) && gall()(o) implies exists|o2: Seq<Seq<u32>>|
        #[trigger] tg2(s, o2) && srel()(s, o, o2) by {
        lemma_sim_stag_at(ctx, cn, cg, s, o);
    }
}

/// [39] at one level.
proof fn lemma_sim_element_with(ctx: TreeCtx, ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, el1: Traced<RawNode>, el2: Traced<Seq<u32>>)
    requires
        sim(ec1, ec2, srel(), gall()),
        sim(el1, el2, srel(), gall()),
    ensures
        sim(tree_element_with(ctx, ec1, el1), tag_element_t_with(ec2, el2), srel(), gall()),
{
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    let b1 = t_lang(p_empty_elem_tag(), whole());
    let et = t_lang(p_etag(), nothing::<RawNode>());
    let et2 = t_lang(p_etag(), nothing::<Seq<u32>>());
    let ct = tree_content_with(ec1, el1);
    let ct2 = content_t_with(nothing(), nothing(), ec2, el2);
    lemma_srel_ok();
    lemma_sim_content(ec1, ec2, el1, el2);
    lemma_sim_flat(et, p_etag());
    lemma_sim_cat(ct, et, ct2, et2, srel(), gall());
    lemma_sim_stag(ctx, t_cat(ct, et), t_cat(ct2, et2));
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] t_wrap(a1, w1)(s, o) && gall()(o) implies exists|o2: Seq<Seq<u32>>|
        #[trigger] b1(s, o2) && srel()(s, o, o2) by {
        lemma_empty_node_rel(ctx, s, o);
        assert(b1(s, seq![s]));
    }
    lemma_sim_alt(
        t_wrap(a1, w1),
        t_wrap(
            t_cat(t_lang(p_stag(), nothing::<RawNode>()), t_cat(ct, et)),
            |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
        ),
        b1,
        t_cat(t_lang(p_stag(), whole()), t_cat(ct2, et2)),
        srel(),
        gall(),
    );
}

/// [39], nested at most `d` deep.
proof fn lemma_sim_element_at(ctx: TreeCtx, ec1: Traced<RawNode>, ec2: Traced<Seq<u32>>, d: nat)
    requires
        sim(ec1, ec2, srel(), gall()),
    ensures
        sim(tree_element_at(ctx, ec1, d), tag_element_t_at(ec2, d), srel(), gall()),
    decreases d,
{
    if d > 0 {
        lemma_sim_element_at(ctx, ec1, ec2, (d - 1) as nat);
        lemma_sim_element_with(ctx, ec1, ec2, tree_element_at(ctx, ec1, (d - 1) as nat), tag_element_t_at(ec2, (d - 1) as nat));
        assert(tree_element_at(ctx, ec1, d) == tree_element_with(ctx, ec1, tree_element_at(ctx, ec1, (d - 1) as nat)));
        assert(tag_element_t_at(ec2, d) == tag_element_t_with(ec2, tag_element_t_at(ec2, (d - 1) as nat)));
    }
}

/// The nodes a reference reads, through references nested at most `f` deep, have start tags that
/// name the same elements, at the same fuel.
pub proof fn lemma_nsim_refs(ctx: TreeCtx, f: nat)
    ensures
        nsim(nodes_at(ctx, f), tags_at(ctx.x, f)),
    decreases f,
{
    if f > 0 {
        let in1 = nodes_at(ctx, (f - 1) as nat);
        let in2 = tags_at(ctx.x, (f - 1) as nat);
        let ec1 = ref_nodes(in1);
        let ec2 = ref_tags(in2);
        lemma_nsim_refs(ctx, (f - 1) as nat);
        lemma_sim_ref(in1, in2);
        assert(nodes_at(ctx, f) == nodes_with(ctx, in1));
        assert(tags_at(ctx.x, f) == tags_with(ctx.x, in2));
        assert forall|n: Seq<u32>, ns: Seq<RawNode>| #[trigger] nodes_at(ctx, f)(n, ns) implies exists|ts: Seq<Seq<u32>>|
            #[trigger] tags_at(ctx.x, f)(n, ts) && nrel()(ns, ts) by {
            if exists|r: Seq<u32>| rt_of(ctx.x, n, r) {
                let r = choose|r: Seq<u32>| rt_of(ctx.x, n, r) && tree_content_t(ctx, ec1)(r, ns);
                let d = choose|d: nat| #[trigger] tree_content_with(ec1, tree_element_at(ctx, ec1, d))(r, ns);
                lemma_sim_element_at(ctx, ec1, ec2, d);
                lemma_sim_content(ec1, ec2, tree_element_at(ctx, ec1, d), tag_element_t_at(ec2, d));
                let ts = choose|ts: Seq<Seq<u32>>|
                    #[trigger] content_t_with(nothing(), nothing(), ec2, tag_element_t_at(ec2, d))(r, ts) && srel()(r, ns, ts);
                assert(tag_content_t(ec2)(r, ts));
                assert(tags_with(ctx.x, in2)(n, ts));
            } else {
                let e: Seq<Seq<u32>> = Seq::empty();
                lemma_nn_leaf(ns[0]);
                assert(ns =~= seq![ns[0]]);
                assert(tn(e) =~= Seq::<Seq<Seq<u32>>>::empty());
                assert(tags_with(ctx.x, in2)(n, e));
            }
        }
    }
}

// --- The document element ---------------------------------------------------------------------------

/// The tree `e` of the document `s` and the start tags of its document element name the same
/// elements: there are start tags of it, read through references at some fuel, and any start tags
/// of it, at any fuel, name the elements of `e` (`nn`), in document order.
pub proof fn lemma_tree_tags(s: Seq<u32>, e: RawElement)
    requires
        doc_tree(s, e),
    ensures
        ({
            let t = crate::normalize::le_norm(s);
            &&& exists|x0: Seq<u32>, i: int, j: int, f: nat, ts: Seq<Seq<u32>>|
                #![trigger crate::expansion::doc_split_raw(t, x0, i, j), tags_at(crate::params::dtd_text(t, x0), f), ts.len()]
                crate::expansion::doc_split_raw(t, x0, i, j) && tag_element_t(ref_tags(tags_at(crate::params::dtd_text(t, x0), f)))(
                    t.subrange(i, j),
                    ts,
                ) && nrel()(seq![RawNode::Element(e)], ts)
            &&& forall|x0: Seq<u32>, i: int, j: int, f: nat, ts: Seq<Seq<u32>>|
                #![trigger crate::expansion::doc_split_raw(t, x0, i, j), tags_at(crate::params::dtd_text(t, x0), f), ts.len()]
                crate::expansion::doc_split_raw(t, x0, i, j) && tag_element_t(ref_tags(tags_at(crate::params::dtd_text(t, x0), f)))(
                    t.subrange(i, j),
                    ts,
                ) ==> nrel()(seq![RawNode::Element(e)], ts)
        }),
{
    let t = crate::normalize::le_norm(s);
    let (x0, i, j, f) = choose|x0: Seq<u32>, i: int, j: int, f: nat|
        #![trigger crate::expansion::doc_split_raw(t, x0, i, j), nodes_at(tree_ctx(t, x0), f)]
        crate::expansion::doc_split_raw(t, x0, i, j) && tree_element_t(tree_ctx(t, x0), ref_nodes(nodes_at(tree_ctx(t, x0), f)))(
            t.subrange(i, j),
            seq![RawNode::Element(e)],
        );
    let ctx = tree_ctx(t, x0);
    let o1 = seq![RawNode::Element(e)];
    let w = t.subrange(i, j);
    // There are start tags.
    lemma_nsim_refs(ctx, f);
    lemma_sim_ref(nodes_at(ctx, f), tags_at(ctx.x, f));
    let d = choose|d: nat| #[trigger] tree_element_at(ctx, ref_nodes(nodes_at(ctx, f)), d)(w, o1);
    lemma_sim_element_at(ctx, ref_nodes(nodes_at(ctx, f)), ref_tags(tags_at(ctx.x, f)), d);
    let ts = choose|ts: Seq<Seq<u32>>| #[trigger] tag_element_t_at(ref_tags(tags_at(ctx.x, f)), d)(w, ts) && srel()(w, o1, ts);
    assert(tag_element_t(ref_tags(tags_at(ctx.x, f)))(w, ts));
    assert(ts.len() == ts.len());
    // Any start tags name the same elements.
    lemma_nrel_refs(ctx, f, f);
    lemma_u2_ref(nodes_at(ctx, f), tags_at(ctx.x, f), anything());
    lemma_tl_tree_at(ctx, ref_nodes(nodes_at(ctx, f)), d);
    assert forall|x1: Seq<u32>, i1: int, j1: int, f1: nat, ts1: Seq<Seq<u32>>|
        #![trigger crate::expansion::doc_split_raw(t, x1, i1, j1), tags_at(crate::params::dtd_text(t, x1), f1), ts1.len()]
        crate::expansion::doc_split_raw(t, x1, i1, j1) && tag_element_t(ref_tags(tags_at(crate::params::dtd_text(t, x1), f1)))(
            t.subrange(i1, j1),
            ts1,
        ) implies nrel()(o1, ts1) by {
        let ec2 = ref_tags(tags_at(crate::params::dtd_text(t, x1), f1));
        let d1 = choose|d: nat| #[trigger] tag_element_t_at(ec2, d)(t.subrange(i1, j1), ts1);
        lemma_tl_tag_at(ec2, d1);
        crate::interp::split::lemma_doc_split_unique(t, x0, i, j, x1, i1, j1);
        lemma_element_rel(ctx, f, f1, w, o1, ts1);
    }
}

// --- The tree's measures from its names -------------------------------------------------------------

/// `defaults::tag_default_measure` of a start tag whose names (`tag_names_t`) are `names`: the
/// witnesses `as_` and `ms`.
pub open spec fn ndm_body(sa: bool, x0: Seq<u32>, names: Seq<Seq<u32>>, m: (nat, nat, nat), as_: Seq<Seq<u32>>, ms: Seq<(nat, nat, nat)>) -> bool {
    let n = names[0];
    let specified = names.subrange(1, names.len() as int);
    &&& names.len() >= 1
    &&& as_.no_duplicates()
    &&& forall|a: Seq<u32>| #[trigger] as_.contains(a) <==> (has_default(sa, x0, n, a) && !specified.contains(a))
    &&& ms.len() == as_.len()
    &&& forall|i: int| 0 <= i < as_.len() ==> #[trigger] att_default_measure(sa, x0, n, as_[i], ms[i])
    &&& m == crate::expansion::combine_measures(ms)
}

/// `defaults::tag_default_measure` of a start tag whose names are `names`.
pub open spec fn names_dm(sa: bool, x0: Seq<u32>, names: Seq<Seq<u32>>, m: (nat, nat, nat)) -> bool {
    exists|as_: Seq<Seq<u32>>, ms: Seq<(nat, nat, nat)>|
        #![trigger crate::expansion::combine_measures(ms), as_.len()]
        ndm_body(sa, x0, names, m, as_, ms)
}

/// `defaults::tags_measure` of start tags whose names are `nss`.
pub open spec fn names_measure(sa: bool, x0: Seq<u32>, nss: Seq<Seq<Seq<u32>>>, m: (nat, nat, nat)) -> bool {
    exists|ms: Seq<(nat, nat, nat)>|
        #![trigger crate::expansion::combine_measures(ms)]
        ms.len() == nss.len() && (forall|i: int| 0 <= i < nss.len() ==> names_dm(sa, x0, nss[i], #[trigger] ms[i]))
            && m == crate::expansion::combine_measures(ms)
}

/// A start tag has one list of names.
pub proof fn lemma_tag_names_unique(tag: Seq<u32>, n1: Seq<Seq<u32>>, n2: Seq<Seq<u32>>)
    requires
        tag_names_t()(tag, n1),
        tag_names_t()(tag, n2),
    ensures
        n1 == n2,
{
    let ps1 = crate::interp::treemeasure::lemma_tag_parts_of_names(tag, n1);
    let ps2 = crate::interp::treemeasure::lemma_tag_parts_of_names(tag, n2);
    crate::interp::tags::lemma_tag_parts_unique(tag, ps1, ps2);
}

/// The default measure of a start tag is that of its names.
pub proof fn lemma_tdm_names(sa: bool, x0: Seq<u32>, tag: Seq<u32>, ns: Seq<Seq<u32>>, m: (nat, nat, nat))
    requires
        tag_names_t()(tag, ns),
    ensures
        tag_default_measure(sa, x0, tag, m) <==> names_dm(sa, x0, ns, m),
{
    hide(att_default_measure);
    hide(has_default);
    if tag_default_measure(sa, x0, tag, m) {
        let (names, as_, ms) = crate::interp::defaults::lemma_tdm_witness(sa, x0, tag, m);
        lemma_tag_names_unique(tag, names, ns);
        assert(ndm_body(sa, x0, ns, m, as_, ms));
    }
    if names_dm(sa, x0, ns, m) {
        let (as_, ms) = choose|as_: Seq<Seq<u32>>, ms: Seq<(nat, nat, nat)>|
            #![trigger crate::expansion::combine_measures(ms), as_.len()]
            ndm_body(sa, x0, ns, m, as_, ms);
        assert(crate::interp::defaults::tdm_body(sa, x0, tag, m, ns, as_, ms));
        crate::interp::defaults::lemma_tdm_intro(sa, x0, tag, m, ns, as_, ms);
    }
}

/// The default measures of start tags are those of their names.
pub proof fn lemma_tags_names_measure(sa: bool, x0: Seq<u32>, ts: Seq<Seq<u32>>, m: (nat, nat, nat))
    requires
        named(ts),
    ensures
        tags_measure(sa, x0, ts, m) <==> names_measure(sa, x0, tn(ts), m),
{
    hide(tag_default_measure);
    hide(names_dm);
    assert forall|i: int, mi: (nat, nat, nat)| 0 <= i < ts.len() implies tag_default_measure(sa, x0, ts[i], mi) <==> names_dm(
        sa,
        x0,
        tn(ts)[i],
        mi,
    ) by {
        assert(tag_names_t()(ts[i], tag_nm(ts[i])));
        lemma_tdm_names(sa, x0, ts[i], tag_nm(ts[i]), mi);
    }
    if tags_measure(sa, x0, ts, m) {
        let ms = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger crate::expansion::combine_measures(ms)]
            ms.len() == ts.len() && (forall|i: int| 0 <= i < ts.len() ==> tag_default_measure(sa, x0, ts[i], #[trigger] ms[i]))
                && m == crate::expansion::combine_measures(ms);
        assert(forall|i: int| 0 <= i < tn(ts).len() ==> names_dm(sa, x0, tn(ts)[i], #[trigger] ms[i]));
    }
    if names_measure(sa, x0, tn(ts), m) {
        let ms = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger crate::expansion::combine_measures(ms)]
            ms.len() == tn(ts).len() && (forall|i: int| 0 <= i < tn(ts).len() ==> names_dm(sa, x0, tn(ts)[i], #[trigger] ms[i]))
                && m == crate::expansion::combine_measures(ms);
        assert(forall|i: int| 0 <= i < ts.len() ==> tag_default_measure(sa, x0, ts[i], #[trigger] ms[i]));
    }
}

/// The measures of the tree of a document (`defaults::tree_measures`) are its measures as a
/// document combined with those of the defaults applied to the elements its tree `e` names.
pub proof fn lemma_tree_measures_names(s: Seq<u32>, e: RawElement, x0: Seq<u32>, i: int, j: int, m: (nat, nat, nat))
    requires
        doc_tree(s, e),
        crate::expansion::doc_split_raw(crate::normalize::le_norm(s), x0, i, j),
        p_element()(crate::normalize::le_norm(s).subrange(i, j)),
    ensures
        tree_measures(crate::normalize::le_norm(s), m) <==> exists|md: (nat, nat, nat), mt: (nat, nat, nat)|
            #![trigger crate::expansion::doc_measures(crate::normalize::le_norm(s), md), names_measure(crate::params::doc_standalone(crate::normalize::le_norm(s)), x0, nn(seq![RawNode::Element(e)]), mt)]
            crate::expansion::doc_measures(crate::normalize::le_norm(s), md) && names_measure(
                crate::params::doc_standalone(crate::normalize::le_norm(s)),
                x0,
                nn(seq![RawNode::Element(e)]),
                mt,
            ) && m == crate::expansion::combine_doc(md, mt),
{
    let t = crate::normalize::le_norm(s);
    let sa = crate::params::doc_standalone(t);
    let o1 = seq![RawNode::Element(e)];
    lemma_tree_tags(s, e);
    if tree_measures(t, m) {
        let (x1, i1, j1, f, ts, md, mt) = choose|x1: Seq<u32>, i1: int, j1: int, f: nat, ts: Seq<Seq<u32>>, md: (nat, nat, nat), mt: (nat, nat, nat)|
            #![trigger crate::expansion::doc_split_raw(t, x1, i1, j1), tags_at(crate::params::dtd_text(t, x1), f), tags_measure(sa, x1, ts, mt), crate::expansion::doc_measures(t, md)]
            crate::expansion::doc_split_raw(t, x1, i1, j1) && crate::expansion::doc_measures(t, md) && tag_element_t(
                ref_tags(tags_at(crate::params::dtd_text(t, x1), f)),
            )(t.subrange(i1, j1), ts) && tags_measure(sa, x1, ts, mt) && m == crate::expansion::combine_doc(md, mt);
        let ec2 = ref_tags(tags_at(crate::params::dtd_text(t, x1), f));
        let d1 = choose|d: nat| #[trigger] tag_element_t_at(ec2, d)(t.subrange(i1, j1), ts);
        lemma_tl_tag_at(ec2, d1);
        crate::interp::split::lemma_doc_split_unique(t, x0, i, j, x1, i1, j1);
        assert(ts.len() == ts.len());
        assert(nrel()(o1, ts));
        lemma_tags_names_measure(sa, x0, ts, mt);
        assert(names_measure(sa, x0, nn(o1), mt));
    }
    if exists|md: (nat, nat, nat), mt: (nat, nat, nat)|
        #![trigger crate::expansion::doc_measures(t, md), names_measure(sa, x0, nn(o1), mt)]
        crate::expansion::doc_measures(t, md) && names_measure(sa, x0, nn(o1), mt) && m == crate::expansion::combine_doc(md, mt) {
        let (md, mt) = choose|md: (nat, nat, nat), mt: (nat, nat, nat)|
            #![trigger crate::expansion::doc_measures(t, md), names_measure(sa, x0, nn(o1), mt)]
            crate::expansion::doc_measures(t, md) && names_measure(sa, x0, nn(o1), mt) && m == crate::expansion::combine_doc(md, mt);
        let (x1, i1, j1, f, ts) = choose|x1: Seq<u32>, i1: int, j1: int, f: nat, ts: Seq<Seq<u32>>|
            #![trigger crate::expansion::doc_split_raw(t, x1, i1, j1), tags_at(crate::params::dtd_text(t, x1), f), ts.len()]
            crate::expansion::doc_split_raw(t, x1, i1, j1) && tag_element_t(ref_tags(tags_at(crate::params::dtd_text(t, x1), f)))(
                t.subrange(i1, j1),
                ts,
            ) && nrel()(o1, ts);
        let ec2 = ref_tags(tags_at(crate::params::dtd_text(t, x1), f));
        let d1 = choose|d: nat| #[trigger] tag_element_t_at(ec2, d)(t.subrange(i1, j1), ts);
        lemma_tl_tag_at(ec2, d1);
        crate::interp::split::lemma_doc_split_unique(t, x0, i, j, x1, i1, j1);
        lemma_tags_names_measure(sa, x0, ts, mt);
        assert(tags_measure(sa, x0, ts, mt));
        assert(tree_measures(t, m));
    }
}

} // verus!
