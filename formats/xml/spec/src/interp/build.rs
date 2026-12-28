//! The builder of the raw tree (decision 0012, PR 4b.3b): the content of an element and its
//! elements, as events (`content::ser_node`), with references read through their replacement
//! texts.
//!
//! The tree's nodes come out as a flat list of events (`EventX`): an element is its start event,
//! its children's events and an end event. An element keeps `merge_text` of its content's trace
//! (`tree::element_node`), so the builder merges text as it goes: `join_events` appends the
//! events of one merged list to those of another, merging the text where they meet, as `mt_join`
//! does (`content::lemma_mt_append`).

#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::element::{element_at, p_element, p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::expansion::{nothing, ref_name, reference_t, rt_of};
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::attrs::AttX;
#[cfg(verus_only)]
use crate::interp::attrs::attxs;
#[cfg(verus_only)]
use crate::interp::attrs::roots_full;
#[cfg(verus_only)]
use crate::interp::attrs::tag_attributes_l;
use crate::interp::attrs::{dtd_roots_full, tag_attributes_of};
use crate::interp::cdata::w_cd_sect;
use crate::interp::chardata::is_char_data;
use crate::interp::comment::w_comment;
#[cfg(verus_only)]
use crate::interp::content::Event;
#[cfg(verus_only)]
use crate::interp::content::*;
use crate::interp::element::{element_table, w_empty_elem_tag, w_etag, w_stag};
#[cfg(verus_only)]
use crate::interp::ends::is_ends;
use crate::interp::entities::copy_slice;
#[cfg(verus_only)]
use crate::interp::entities::lemma_mid;
#[cfg(verus_only)]
use crate::interp::normalize::ctx_ok;
use crate::interp::normalize::{EntityX, NormCtx, entity_of, norm_ctx_of};
use crate::interp::params::RootX;
use crate::interp::pi::w_pi;
use crate::interp::references::{is_char_ref, is_entity_ref, legal_char_of_ref};
#[cfg(verus_only)]
use crate::interp::tags::lemma_t_mid;
#[cfg(verus_only)]
use crate::interp::traced::{lemma_t_star_append, t_sub};
use crate::interp::tree::pi_parts_of;
#[cfg(verus_only)]
use crate::interp::tree::{lemma_tree_at_mono, lemma_tree_with_mono, rest_item, tree_item};
#[cfg(verus_only)]
use crate::interp::treel::*;
#[cfg(verus_only)]
use crate::interp::unique::{anything, det, lemma_det2, lemma_starts};
use crate::interp::wends::Ends;
#[cfg(verus_only)]
use crate::interp::wends::win_at;
#[cfg(verus_only)]
use crate::references::{char_ref_value, p_char_ref, p_entity_ref};
#[cfg(verus_only)]
use crate::traced::*;
use crate::tree::RawNode;
use crate::tree::TreeCtx;
#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- Events ----------------------------------------------------------------------------------------

/// An executable event.
pub enum EventX {
    Start(Vec<u32>, Vec<AttX>),
    End,
    Text(Vec<u32>),
    Comment(Vec<u32>),
    Pi(Vec<u32>, Vec<u32>),
}

/// The event an `EventX` stands for.
pub open spec fn ev_view(e: EventX) -> Event {
    match e {
        EventX::Start(n, a) => Event::Start(n@, attxs(a@)),
        EventX::End => Event::End,
        EventX::Text(t) => Event::Text(t@),
        EventX::Comment(c) => Event::Comment(c@),
        EventX::Pi(t, c) => Event::Pi(t@, c@),
    }
}

/// The events `EventX`s stand for.
pub open spec fn evs(v: Seq<EventX>) -> Seq<Event> {
    v.map_values(|e: EventX| ev_view(e))
}

/// The events of a list of nodes, one after the other.
pub open spec fn ser_list(ns: Seq<RawNode>) -> Seq<Event>
    decreases ns.len(),
{
    if ns.len() == 0 {
        Seq::empty()
    } else {
        ser_list(ns.subrange(0, ns.len() - 1)) + ser_node(ns[ns.len() - 1])
    }
}

/// The events of a concatenation.
pub proof fn lemma_ser_append(a: Seq<RawNode>, b: Seq<RawNode>)
    ensures
        ser_list(a + b) == ser_list(a) + ser_list(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(ser_list(a) + ser_list(b) =~= ser_list(a));
    } else {
        let b1 = b.subrange(0, b.len() - 1);
        lemma_ser_append(a, b1);
        assert((a + b).subrange(0, (a + b).len() - 1) =~= a + b1);
        assert((a + b)[(a + b).len() - 1] == b[b.len() - 1]);
        assert(ser_list(a) + ser_list(b1) + ser_node(b[b.len() - 1]) =~= ser_list(a) + (ser_list(b1) + ser_node(b[b.len() - 1])));
    }
}

/// The events of one node, then the rest.
pub proof fn lemma_ser_first(ns: Seq<RawNode>)
    requires
        ns.len() > 0,
    ensures
        ser_list(ns) == ser_node(ns[0]) + ser_list(ns.subrange(1, ns.len() as int)),
{
    let one = seq![ns[0]];
    lemma_ser_append(one, ns.subrange(1, ns.len() as int));
    assert(one + ns.subrange(1, ns.len() as int) =~= ns);
    assert(one.subrange(0, 0) =~= Seq::<RawNode>::empty());
    assert(ser_list(one.subrange(0, 0)) == Seq::<Event>::empty());
    assert(ser_list(one) == ser_list(one.subrange(0, 0)) + ser_node(one[0]));
    assert(ser_list(one) =~= ser_node(ns[0]));
}

/// A node has events; its first is a text event only for text, and so is its last.
pub proof fn lemma_ser_node_ends(x: RawNode)
    ensures
        ser_node(x).len() > 0,
        (ser_node(x)[0] is Text) == (x is Text),
        (ser_node(x)[ser_node(x).len() - 1] is Text) == (x is Text),
        x is Text ==> ser_node(x) == seq![Event::Text(x->Text_0)],
{
    match x {
        RawNode::Element(e) => {
            let mid = ser_children(x, e.children.len());
            assert(ser_node(x) == seq![Event::Start(e.name, e.attributes)] + mid + seq![Event::End]);
            assert(ser_node(x)[0] == Event::Start(e.name, e.attributes));
            assert(ser_node(x)[ser_node(x).len() - 1] == Event::End);
        },
        _ => {},
    }
}

/// The last event of a list is a text event exactly when its last node is text, with the same
/// text; and the events without it are those of the list without it.
pub proof fn lemma_ser_last(m: Seq<RawNode>)
    requires
        ser_list(m).len() > 0,
    ensures
        m.len() > 0,
        (ser_list(m)[ser_list(m).len() - 1] is Text) == (m[m.len() - 1] is Text),
        m[m.len() - 1] is Text ==> ser_list(m)[ser_list(m).len() - 1] == Event::Text(m[m.len() - 1]->Text_0)
            && ser_list(m).subrange(0, ser_list(m).len() - 1) == ser_list(m.subrange(0, m.len() - 1)),
{
    let x = m[m.len() - 1];
    lemma_ser_node_ends(x);
    let a = ser_list(m.subrange(0, m.len() - 1));
    assert(ser_list(m) == a + ser_node(x));
    assert(ser_list(m)[ser_list(m).len() - 1] == ser_node(x)[ser_node(x).len() - 1]);
    if x is Text {
        assert(ser_list(m).subrange(0, ser_list(m).len() - 1) =~= a);
    }
}

/// The first event of a list is a text event exactly when its first node is text, with the same
/// text; and the events after it are those of the rest of the list.
pub proof fn lemma_ser_head(m: Seq<RawNode>)
    requires
        ser_list(m).len() > 0,
    ensures
        m.len() > 0,
        (ser_list(m)[0] is Text) == (m[0] is Text),
        m[0] is Text ==> ser_list(m)[0] == Event::Text(m[0]->Text_0) && ser_list(m).subrange(1, ser_list(m).len() as int)
            == ser_list(m.subrange(1, m.len() as int)),
{
    if m.len() == 0 {
        assert(ser_list(m) == Seq::<Event>::empty());
    }
    lemma_ser_first(m);
    lemma_ser_node_ends(m[0]);
    let r = ser_list(m.subrange(1, m.len() as int));
    assert(ser_list(m)[0] == ser_node(m[0])[0]);
    if m[0] is Text {
        assert(ser_list(m).subrange(1, ser_list(m).len() as int) =~= r);
    }
}

/// Executable: is the event a text event, and its text.
fn text_of(e: &EventX) -> (r: Option<&Vec<u32>>)
    ensures
        r.is_some() == (ev_view(*e) is Text),
        r.is_some() ==> ev_view(*e) == Event::Text(r.unwrap()@),
{
    match e {
        EventX::Text(t) => Some(t),
        _ => None,
    }
}

/// Executable: appends to `out`, the events of the merged list `m`, the events `ev2` of the merged
/// list `m2`, merging the text where they meet: the events of `mt_join(m, m2)`.
pub fn join_events(out: &mut Vec<EventX>, ev2: Vec<EventX>, Ghost(m): Ghost<Seq<RawNode>>, Ghost(m2): Ghost<Seq<RawNode>>)
    requires
        evs(old(out)@) == ser_list(m),
        evs(ev2@) == ser_list(m2),
    ensures
        evs(final(out)@) == ser_list(mt_join(m, m2)),
{
    let ghost o0 = out@;
    let mut ev2 = ev2;
    let both = if !out.is_empty() && !ev2.is_empty() {
        text_of(&out[out.len() - 1]).is_some() && text_of(&ev2[0]).is_some()
    } else {
        false
    };
    proof {
        if out@.len() > 0 {
            assert(evs(o0).len() > 0);
            lemma_ser_last(m);
            assert(evs(o0)[o0.len() - 1] == ev_view(o0[o0.len() - 1]));
        }
        if ev2@.len() > 0 {
            assert(evs(ev2@).len() > 0);
            lemma_ser_head(m2);
            assert(evs(ev2@)[0] == ev_view(ev2@[0]));
        }
        if out@.len() == 0 {
            assert(ser_list(m).len() == 0);
            if m.len() > 0 {
                lemma_ser_last(m);
            }
        }
        if ev2@.len() == 0 {
            if m2.len() > 0 {
                lemma_ser_first(m2);
                lemma_ser_node_ends(m2[0]);
            }
        }
    }
    if both {
        let last = out.pop().unwrap();
        let first = ev2.remove(0);
        let ghost e2 = ev2@;
        let merged = match (last, first) {
            (EventX::Text(a), EventX::Text(b)) => {
                let mut a = a;
                let mut b = b;
                a.append(&mut b);
                a
            },
            _ => {
                proof {
                    assert(false);
                }
                Vec::new()
            },
        };
        proof {
            let ta = m[m.len() - 1]->Text_0;
            let tb = m2[0]->Text_0;
            assert(merged@ == ta + tb);
            assert(evs(out@) =~= evs(o0).subrange(0, o0.len() - 1));
            assert(evs(e2) =~= ser_list(m2).subrange(1, ser_list(m2).len() as int));
        }
        out.push(EventX::Text(merged));
        let ghost o1 = out@;
        out.append(&mut ev2);
        proof {
            let ta = m[m.len() - 1]->Text_0;
            let tb = m2[0]->Text_0;
            let mj = m.subrange(0, m.len() - 1) + seq![RawNode::Text(ta + tb)] + m2.subrange(1, m2.len() as int);
            assert(mt_join(m, m2) == mj);
            lemma_ser_append(m.subrange(0, m.len() - 1) + seq![RawNode::Text(ta + tb)], m2.subrange(1, m2.len() as int));
            lemma_ser_append(m.subrange(0, m.len() - 1), seq![RawNode::Text(ta + tb)]);
            let one = seq![RawNode::Text(ta + tb)];
            assert(one.subrange(0, 0) =~= Seq::<RawNode>::empty());
            assert(ser_list(one.subrange(0, 0)) == Seq::<Event>::empty());
            assert(ser_list(one) == ser_list(one.subrange(0, 0)) + ser_node(one[0]));
            assert(ser_node(one[0]) == seq![Event::Text(ta + tb)]);
            assert(ser_list(one) =~= seq![Event::Text(ta + tb)]);
            assert(evs(out@) =~= evs(o1) + evs(e2));
            assert(evs(o1) =~= evs(o0).subrange(0, o0.len() - 1) + seq![Event::Text(ta + tb)]);
        }
    } else {
        let ghost e2 = ev2@;
        out.append(&mut ev2);
        proof {
            assert(mt_join(m, m2) == m + m2);
            lemma_ser_append(m, m2);
            assert(evs(out@) =~= evs(o0) + evs(e2));
        }
    }
}

// --- Facts about merging and events ---------------------------------------------------------------

/// `merge_text` of one node.
pub proof fn lemma_mt_one(x: RawNode)
    ensures
        merge_text(seq![x]) == if x is Text && x->Text_0.len() == 0 {
            Seq::<RawNode>::empty()
        } else {
            seq![x]
        },
{
    let one = seq![x];
    lemma_mt_unfold(one);
    assert(one.subrange(1, 1) =~= Seq::<RawNode>::empty());
    assert(merge_text(Seq::<RawNode>::empty()) == Seq::<RawNode>::empty());
    match x {
        RawNode::Text(t) => {
            if t.len() > 0 {
                assert(seq![RawNode::Text(t)] + Seq::<RawNode>::empty() =~= one);
            }
        },
        _ => {
            assert(seq![x] + Seq::<RawNode>::empty() =~= one);
        },
    }
}

/// The events of one node.
pub proof fn lemma_ser_one(x: RawNode)
    ensures
        ser_list(seq![x]) == ser_node(x),
{
    let one = seq![x];
    assert(one.subrange(0, 0) =~= Seq::<RawNode>::empty());
    assert(ser_list(one.subrange(0, 0)) == Seq::<Event>::empty());
    assert(ser_list(one) =~= ser_node(x));
}

/// The events of the children of an element node are those of its children's list.
pub proof fn lemma_ser_children(e: RawElement, k: nat)
    requires
        k <= e.children.len(),
    ensures
        ser_children(RawNode::Element(e), k) == ser_list(e.children.subrange(0, k as int)),
    decreases k,
{
    let n = RawNode::Element(e);
    if k == 0 {
        assert(e.children.subrange(0, 0) =~= Seq::<RawNode>::empty());
    } else {
        lemma_ser_children(e, (k - 1) as nat);
        let c = e.children.subrange(0, k as int);
        assert(c.subrange(0, c.len() - 1) =~= e.children.subrange(0, k - 1));
        assert(c[c.len() - 1] == e.children[k - 1]);
    }
}

/// The events of an element node.
pub proof fn lemma_ser_element(e: RawElement)
    ensures
        ser_node(RawNode::Element(e)) == seq![Event::Start(e.name, e.attributes)] + ser_list(e.children) + seq![Event::End],
{
    lemma_ser_children(e, e.children.len());
    assert(e.children.subrange(0, e.children.len() as int) =~= e.children);
}

// --- Finding where a part ends --------------------------------------------------------------------

/// Executable: the first end in `(i, hi]` that `e` marks, if any. Only `e`'s window is visited.
pub(crate) fn first_end(e: &Ends, i: usize, hi: usize) -> (r: Option<usize>)
    requires
        e.wf(),
        i <= hi < e@.len(),
    ensures
        r.is_some() ==> i < r.unwrap() <= hi && e@[r.unwrap() as int],
        r.is_none() ==> forall|k: int| i < k <= hi ==> !e@[k],
{
    let h = e.hi();
    let mut k = if e.lo > i {
        e.lo
    } else {
        i + 1
    };
    while k <= hi && k < h
        invariant
            e.wf(),
            h == e.lo + e.bits@.len(),
            i < k,
            hi < e@.len(),
            forall|q: int| i < q < k ==> !e@[q],
        decreases h - k,
    {
        if e.get(k) {
            return Some(k);
        }
        k += 1;
    }
    proof {
        assert forall|q: int| i < q <= hi implies !e@[q] by {
            if q >= k {
                assert(!win_at(e.lo, e.bits@, q));
            }
        }
    }
    None
}

/// Executable: the end of the run of characters other than `<` and `&` from `i`, before `hi`.
pub(crate) fn text_run(s: &[u32], i: usize, hi: usize) -> (j: usize)
    requires
        i <= hi <= s@.len(),
    ensures
        i <= j <= hi,
        forall|q: int| i <= q < j ==> s@[q] != 0x3C && s@[q] != 0x26,
        j == hi || s@[j as int] == 0x3C || s@[j as int] == 0x26,
{
    let mut j = i;
    while j < hi && s[j] != 0x3C && s[j] != 0x26
        invariant
            i <= j <= hi,
            hi <= s@.len(),
            forall|q: int| i <= q < j ==> s@[q] != 0x3C && s@[q] != 0x26,
        decreases hi - j,
    {
        j += 1;
    }
    j
}

// --- What the builder's traces say about the string -----------------------------------------------

/// Deeper elements keep every element.
pub proof fn lemma_element_at_mono(d1: nat, d2: nat)
    requires
        d1 <= d2,
    ensures
        forall|t: Seq<u32>| #[trigger] element_at(d1)(t) ==> element_at(d2)(t),
{
    crate::interp::element::lemma_element_nests();
    crate::interp::element::lemma_element_at_iter(d1);
    crate::interp::element::lemma_element_at_iter(d2);
    crate::interp::depth::lemma_iter_mono_le(0x3C, crate::interp::element::element_fn(), d1, d2);
}

/// The builder's references and elements are the tree's, and the tree's have the languages of
/// their grammar.
pub proof fn lemma_l_langs(ctx: TreeCtx, fa: nat, f: nat, d: nat)
    ensures
        tl(elf(ctx, fa, f, d), element_at(d)),
        tl(item_l(ecf(ctx, fa, f), elf(ctx, fa, f, d)), item_with(element_at(d))),
{
    let ec1 = ecl(ctx, fa, f);
    let ec2 = ref_nodes(nodes_at(ctx, f));
    let el2 = tree_element_at(ctx, ec2, d);
    lemma_nodes_l_sub(ctx, fa, f);
    lemma_element_l_sub(ctx, fa, ec1, ec2, d);
    lemma_nodes_fun(ctx, f);
    lemma_ref_nodes(nodes_at(ctx, f));
    lemma_tu_element_at(ctx, ec2, d);
    lemma_element_at_det(d);
    assert(tu(el2, anything()));
    lemma_tu_item(ec2, el2, element_at(d), anything());
}

/// Two items of [43] that start at one place end at one place.
pub proof fn lemma_item_end(d1: nat, d2: nat, s: Seq<u32>, i: int, k1: int, k2: int)
    requires
        0 <= i <= k1 <= s.len(),
        i <= k2 <= s.len(),
        item_with(element_at(d1))(s.subrange(i, k1)),
        item_with(element_at(d2))(s.subrange(i, k2)),
    ensures
        k1 == k2,
{
    let d: nat = if d1 >= d2 {
        d1
    } else {
        d2
    };
    lemma_element_at_mono(d1, d);
    lemma_element_at_mono(d2, d);
    lemma_element_at_det(d);
    lemma_item_det(element_at(d), anything());
    lemma_starts(anything(), s, k1, k1);
    lemma_starts(anything(), s, k2, k2);
    lemma_det2(item_with(element_at(d)), item_with(element_at(d)), anything(), s, i, k1, k2);
}

/// Two elements that start at one place end at one place.
pub proof fn lemma_element_end(d1: nat, d2: nat, s: Seq<u32>, i: int, k1: int, k2: int)
    requires
        0 <= i <= k1 <= s.len(),
        i <= k2 <= s.len(),
        element_at(d1)(s.subrange(i, k1)),
        element_at(d2)(s.subrange(i, k2)),
    ensures
        k1 == k2,
{
    let d: nat = if d1 >= d2 {
        d1
    } else {
        d2
    };
    lemma_element_at_mono(d1, d);
    lemma_element_at_mono(d2, d);
    lemma_element_at_det(d);
    assert(det(element_at(d), anything()));
    lemma_starts(anything(), s, k1, k1);
    lemma_starts(anything(), s, k2, k2);
    lemma_det2(element_at(d), element_at(d), anything(), s, i, k1, k2);
}

/// Where the text before an item ends: the first `<` or `&`.
pub proof fn lemma_text_end(s: Seq<u32>, a: int, p: int, j: int, hi: int)
    requires
        0 <= a <= p <= hi <= s.len(),
        a <= j <= hi,
        opt(p_char_data())(s.subrange(a, p)),
        p == hi || s[p] == 0x3C || s[p] == 0x26,
        forall|q: int| a <= q < j ==> s[q] != 0x3C && s[q] != 0x26,
        j == hi || s[j] == 0x3C || s[j] == 0x26,
    ensures
        p == j,
{
    lemma_char_data_run();
    if j < p {
        assert(s.subrange(a, p)[j - a] == s[j]);
        assert(crate::chardata::not_lt_amp()(s.subrange(a, p)[j - a]));
    }
}

/// The first end `first_end` finds of a language that ends at one place is its only end.
pub proof fn lemma_first_is_only(l: Lang, s: Seq<u32>, i: int, hi: int, e: Seq<bool>, k: int, k2: int)
    requires
        0 <= i < hi <= s.len(),
        is_ends(s, i, l, e),
        det(l, anything()),
        i < k <= hi,
        e[k],
        i < k2 <= hi,
        l(s.subrange(i, k2)),
    ensures
        k == k2,
{
    lemma_starts(anything(), s, k, k);
    lemma_starts(anything(), s, k2, k2);
    lemma_det2(l, l, anything(), s, i, k, k2);
}

/// Strings of a delimited language are at least as long as the delimiters.
proof fn lemma_delimited_len(o: Seq<u32>, inner: Lang, c: Seq<u32>, t: Seq<u32>)
    requires
        cat(lit(o), cat(inner, lit(c)))(t),
    ensures
        t.len() >= o.len() + c.len(),
{
    crate::interp::grammar::lemma_delimited(o, inner, c, t);
}

// --- Completeness: what a trace of the builder grammar says about the string ----------------------

/// An item starts with `<` or `&` and has at least two characters.
pub proof fn lemma_item_first(ctx: TreeCtx, fa: nat, f: nat, d: nat, t: Seq<u32>, o: Seq<RawNode>)
    requires
        item_l(ecf(ctx, fa, f), elf(ctx, fa, f, d))(t, o),
    ensures
        t.len() >= 2,
        t[0] == 0x3C || t[0] == 0x26,
{
    lemma_l_langs(ctx, fa, f, d);
    lemma_element_at_det(d);
    lemma_item_starts(t);
}

/// The content of an element (`content_l`) at some depth.
pub open spec fn content_has(ctx: TreeCtx, fa: nat, f: nat, s: Seq<u32>, lo: int, hi: int) -> bool {
    exists|d: nat, o: Seq<RawNode>| #[trigger] content_l(ecf(ctx, fa, f), elf(ctx, fa, f, d))(s.subrange(lo, hi), o)
}

/// Items and text, after the text before the first item, at some depth.
pub open spec fn star_has(ctx: TreeCtx, fa: nat, f: nat, s: Seq<u32>, i: int, hi: int) -> bool {
    exists|d: nat, t: Seq<RawNode>| #[trigger] in_t_star(tree_item_l(ecf(ctx, fa, f), elf(ctx, fa, f, d)), s.subrange(i, hi), t)
}

/// After the text before the first item come items and text; the text ends at the first `<` or `&`.
pub proof fn lemma_content_start(ctx: TreeCtx, fa: nat, f: nat, s: Seq<u32>, lo: int, hi: int, j0: int)
    requires
        0 <= lo <= j0 <= hi <= s.len(),
        content_has(ctx, fa, f, s, lo, hi),
        forall|q: int| lo <= q < j0 ==> s[q] != 0x3C && s[q] != 0x26,
        j0 == hi || s[j0] == 0x3C || s[j0] == 0x26,
    ensures
        p_char_data()(s.subrange(lo, j0)),
        star_has(ctx, fa, f, s, j0, hi),
{
    hide(element_at_l);
    hide(nodes_at_l);
    let (d, o) = choose|d: nat, o: Seq<RawNode>| #[trigger] content_l(ecf(ctx, fa, f), elf(ctx, fa, f, d))(s.subrange(lo, hi), o);
    let cd = t_opt(t_lang(p_char_data(), text_leaf()));
    let ti = tree_item_l(ecf(ctx, fa, f), elf(ctx, fa, f, d));
    let (p, q) = lemma_t_mid(cd, t_star(ti), s, lo, hi, o);
    if p < hi {
        lemma_next_first(ctx, fa, f, d, s, p, hi, o.subrange(q, o.len() as int));
    }
    lemma_text_end(s, lo, p, j0, hi);
    if p == lo {
        lemma_char_data_empty();
        assert(s.subrange(lo, lo) =~= Seq::<u32>::empty());
    }
}

/// The empty string is [14] `CharData`.
pub proof fn lemma_char_data_empty()
    ensures
        p_char_data()(Seq::<u32>::empty()),
{
    reveal_strlit("]]>");
    let c = crate::chardata::not_lt_amp();
    let e = Seq::<u32>::empty();
    crate::interp::grammar::lemma_star_class(c, e);
    if cat(star(class(c)), cat(lit(str("]]>")), star(class(c))))(e) {
        let m = lemma_mid(star(class(c)), cat(lit(str("]]>")), star(class(c))), e, 0, 0);
        assert(e.subrange(m, 0) =~= e);
        crate::interp::grammar::lemma_cat_lit_left(str("]]>"), star(class(c)), e);
    }
}

/// Items and text that start before `hi` start with `<` or `&`.
proof fn lemma_next_first(ctx: TreeCtx, fa: nat, f: nat, d: nat, s: Seq<u32>, q: int, hi: int, t: Seq<RawNode>)
    requires
        0 <= q < hi <= s.len(),
        in_t_star(tree_item_l(ecf(ctx, fa, f), elf(ctx, fa, f, d)), s.subrange(q, hi), t),
    ensures
        s[q] == 0x3C || s[q] == 0x26,
{
    hide(element_at_l);
    hide(nodes_at_l);
    let ti = tree_item_l(ecf(ctx, fa, f), elf(ctx, fa, f, d));
    let (p, oo) = lemma_star_piece(ti, s, q, hi, t);
    let (k, j) = lemma_t_mid(item_l(ecf(ctx, fa, f), elf(ctx, fa, f, d)), t_opt(t_lang(p_char_data(), text_leaf())), s, q, p, oo);
    lemma_item_first(ctx, fa, f, d, s.subrange(q, k), oo.subrange(0, j));
    assert(s.subrange(q, k)[0] == s[q]);
}

/// The next item, the text after it, and the rest.
pub proof fn lemma_content_next(ctx: TreeCtx, fa: nat, f: nat, s: Seq<u32>, i: int, hi: int) -> (r: (int, int, nat, Seq<RawNode>))
    requires
        0 <= i < hi <= s.len(),
        star_has(ctx, fa, f, s, i, hi),
    ensures
        ({
            let (k2, q, d, o) = r;
            &&& i < k2 <= q <= hi
            &&& item_l(ecf(ctx, fa, f), elf(ctx, fa, f, d))(s.subrange(i, k2), o)
            &&& item_hyp(ctx, fa, f, s, i, hi, k2, d, o)
            &&& opt(p_char_data())(s.subrange(k2, q))
            &&& star_has(ctx, fa, f, s, q, hi)
            &&& (q == hi || s[q] == 0x3C || s[q] == 0x26)
        }),
{
    hide(element_at_l);
    hide(nodes_at_l);
    let (d, t) = choose|d: nat, t: Seq<RawNode>| #[trigger] in_t_star(tree_item_l(ecf(ctx, fa, f), elf(ctx, fa, f, d)), s.subrange(i, hi), t);
    let ti = tree_item_l(ecf(ctx, fa, f), elf(ctx, fa, f, d));
    let (q, oo) = lemma_star_piece(ti, s, i, hi, t);
    let cd = t_opt(t_lang(p_char_data(), text_leaf()));
    let (k2, j) = lemma_t_mid(item_l(ecf(ctx, fa, f), elf(ctx, fa, f, d)), cd, s, i, q, oo);
    lemma_item_first(ctx, fa, f, d, s.subrange(i, k2), oo.subrange(0, j));
    let rest = t.subrange(oo.len() as int, t.len() as int);
    assert(star_has(ctx, fa, f, s, q, hi));
    if q < hi {
        lemma_next_first(ctx, fa, f, d, s, q, hi, rest);
    }
    (k2, q, d, oo.subrange(0, j))
}

/// The characters of a name are not `<`.
proof fn lemma_name_no_lt(nm: Seq<u32>)
    requires
        crate::names::p_name_grammar()(nm),
    ensures
        forall|q: int| 0 <= q < nm.len() ==> nm[q] != 0x3C,
{
    crate::interp::names::lemma_name_grammar(nm);
    assert(crate::names::p_name(nm));
    assert forall|q: int| 0 <= q < nm.len() implies nm[q] != 0x3C by {
        if q == 0 {
            assert(crate::names::p_name_start_char(nm[0]));
        } else {
            assert(crate::names::p_name_char(nm[q]));
        }
    }
}

/// The characters of an end tag after its `<` are not `<`.
#[verifier::spinoff_prover]
pub proof fn lemma_etag_lt(t: Seq<u32>)
    requires
        p_etag()(t),
    ensures
        t.len() >= 3,
        t[0] == 0x3C,
        forall|q: int| 1 <= q < t.len() ==> t[q] != 0x3C,
{
    reveal_strlit("</");
    reveal_strlit(">");
    let rest = cat(crate::names::p_name_grammar(), cat(opt(crate::common::p_s()), lit(str(">"))));
    crate::interp::grammar::lemma_cat_lit_left(str("</"), rest, t);
    let u = t.subrange(2, t.len() as int);
    assert(u.subrange(0, u.len() as int) =~= u);
    let a = lemma_mid(crate::names::p_name_grammar(), cat(opt(crate::common::p_s()), lit(str(">"))), u, 0, u.len() as int);
    let b = lemma_mid(opt(crate::common::p_s()), lit(str(">")), u, a, u.len() as int);
    crate::interp::unique::lemma_runs();
    lemma_name_no_lt(u.subrange(0, a));
    assert forall|q: int| 0 <= q < u.len() implies u[q] != 0x3C by {
        if q < a {
            assert(u.subrange(0, a)[q] == u[q]);
        } else if q < b {
            assert(u.subrange(a, b)[q - a] == u[q]);
            assert(crate::common::space()(u.subrange(a, b)[q - a]));
        } else {
            assert(u.subrange(b, u.len() as int)[q - b] == u[q]);
        }
    }
    assert forall|q: int| 1 <= q < t.len() implies t[q] != 0x3C by {
        if q == 1 {
            assert(t.subrange(0, 2)[1] == t[1]);
        } else {
            assert(u[q - 2] == t[q]);
        }
    }
    assert(t.subrange(0, 2)[0] == t[0]);
}

/// An element at `s[lo..hi]` with a start tag and an end tag, read by the builder grammar: the
/// start tag with its attributes, the content between, and the end tag. (Its callers handle the
/// other form, an empty-element tag, apart.)
pub open spec fn full_ok(ctx: TreeCtx, fa: nat, f: nat, s: Seq<u32>, lo: int, hi: int) -> bool {
    exists|m: int, e: int|
        #![trigger s.subrange(lo, m), s.subrange(e, hi)]
        lo < m <= e < hi && p_stag()(s.subrange(lo, m)) && p_etag()(s.subrange(e, hi)) && content_has(ctx, fa, f, s, m, e) && exists|
            n: Seq<u32>,
            a: Seq<RawAttribute>,
        | #[trigger] tag_attributes_l(ctx, fa, s.subrange(lo, m), n, a)
}

/// The two forms of an element.
pub proof fn lemma_element_cases(ctx: TreeCtx, fa: nat, f: nat, d: nat, s: Seq<u32>, lo: int, hi: int, x: RawNode)
    requires
        0 <= lo <= hi <= s.len(),
        elf(ctx, fa, f, d)(s.subrange(lo, hi), seq![x]),
    ensures
        (p_empty_elem_tag()(s.subrange(lo, hi)) && exists|n: Seq<u32>, a: Seq<RawAttribute>| #[trigger] tag_attributes_l(ctx, fa, s.subrange(lo, hi), n, a))
            || (!p_empty_elem_tag()(s.subrange(lo, hi)) && full_ok(ctx, fa, f, s, lo, hi)),
{
    hide(nodes_at_l);
    let ec = ecf(ctx, fa, f);
    let w = s.subrange(lo, hi);
    assert(d > 0);
    let el1 = element_at_l(ctx, fa, ec, (d - 1) as nat);
    assert(elf(ctx, fa, f, d) == element_with_l(ctx, fa, ec, el1));
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let et = t_lang(p_etag(), nothing::<RawNode>());
    let ct = content_l(ec, el1);
    let a2 = t_cat(st, t_cat(ct, et));
    if t_wrap(a1, wrap1_l(ctx, fa))(w, seq![x]) {
        let (inner, y) = choose|inner: Seq<RawNode>, y: RawNode| #[trigger] a1(w, inner) && #[trigger] wrap1_l(ctx, fa)(w, inner, y) && seq![x] == seq![y];
        let e = choose|e: RawElement|
            #![trigger tag_attributes_l(ctx, fa, w, e.name, e.attributes)]
            y == RawNode::Element(e) && tag_attributes_l(ctx, fa, w, e.name, e.attributes) && e.children == merge_text(inner);
    } else {
        assert(t_wrap(a2, wrap2_l(ctx, fa))(w, seq![x]));
        let (inner, y) = choose|inner: Seq<RawNode>, y: RawNode| #[trigger] a2(w, inner) && #[trigger] wrap2_l(ctx, fa)(w, inner, y) && seq![x] == seq![y];
        let (m, q1) = lemma_t_mid(st, t_cat(ct, et), s, lo, hi, inner);
        let (e, q2) = lemma_t_mid(ct, et, s, m, hi, inner.subrange(q1, inner.len() as int));
        lemma_etag_lt(s.subrange(e, hi));
        assert(content_has(ctx, fa, f, s, m, e)) by {
            assert(content_l(ecf(ctx, fa, f), elf(ctx, fa, f, (d - 1) as nat))(s.subrange(m, e), inner.subrange(q1, inner.len() as int).subrange(0, q2)));
        }
        let i0 = choose|i0: int| 0 <= i0 <= w.len() && #[trigger] p_stag()(w.subrange(0, i0)) && element_node_l(ctx, fa, w.subrange(0, i0), inner, y);
        // The start tag ends at one place.
        lemma_tags_det(anything());
        assert(w.subrange(0, i0) =~= s.subrange(lo, lo + i0));
        lemma_starts(anything(), s, lo + i0, lo + i0);
        lemma_starts(anything(), s, m, m);
        lemma_det2(p_stag(), p_stag(), anything(), s, lo, lo + i0, m);
        let el = choose|el: RawElement|
            #![trigger tag_attributes_l(ctx, fa, w.subrange(0, i0), el.name, el.attributes)]
            y == RawNode::Element(el) && tag_attributes_l(ctx, fa, w.subrange(0, i0), el.name, el.attributes) && el.children == merge_text(inner);
        assert(tag_attributes_l(ctx, fa, s.subrange(lo, m), el.name, el.attributes));
        assert(full_ok(ctx, fa, f, s, lo, hi));
        // Not also an empty-element tag.
        if p_empty_elem_tag()(w) {
            lemma_empty_vs_stag(anything());
            assert(w.subrange(0, m - lo) =~= s.subrange(lo, m));
            assert(cat(p_stag(), anything())(w));
            assert(w.subrange(0, w.len() as int) =~= w);
            crate::interp::unique::lemma_excl_use(p_empty_elem_tag(), cat(p_stag(), anything()), w, 0, w.len() as int, w.len() as int);
        }
    }
}

/// What an item is, by its first characters.
pub proof fn lemma_item_kind(ctx: TreeCtx, fa: nat, f: nat, d: nat, t: Seq<u32>, o: Seq<RawNode>)
    requires
        item_l(ecf(ctx, fa, f), elf(ctx, fa, f, d))(t, o),
    ensures
        t.len() >= 2,
        t[0] == 0x26 ==> (p_char_ref()(t) && crate::references::wfc_legal_character(t)) || (p_entity_ref()(t) && nodes_at_l(
            ctx,
            fa,
            f,
        )(ref_name(t), o)),
        t[0] == 0x3C && t[1] == 0x21 && t.len() > 2 && t[2] == 0x2D ==> crate::comment::p_comment()(t),
        t[0] == 0x3C && t[1] == 0x21 && !(t.len() > 2 && t[2] == 0x2D) ==> crate::cdata::p_cd_sect()(t),
        t[0] == 0x3C && t[1] == 0x3F ==> pi_leaf()(t, o),
        t[0] == 0x3C && t[1] != 0x21 && t[1] != 0x3F ==> elf(ctx, fa, f, d)(t, o),
{
    hide(element_at_l);
    lemma_item_first(ctx, fa, f, d, t, o);
    lemma_l_langs(ctx, fa, f, d);
    lemma_element_at_det(d);
    lemma_item_starts(t);
    let el = elf(ctx, fa, f, d);
    if el(t, o) {
        assert(element_at(d)(t));
        assert(crate::names::name_start_char()(t[1]));
    }
}

/// An element's trace is one node.
pub proof fn lemma_elf_one(ctx: TreeCtx, fa: nat, f: nat, d: nat, w: Seq<u32>, o: Seq<RawNode>)
    requires
        elf(ctx, fa, f, d)(w, o),
    ensures
        o == seq![o[0]],
        o.len() == 1,
{
    hide(nodes_at_l);
    let ec = ecf(ctx, fa, f);
    assert(d > 0);
    let el1 = element_at_l(ctx, fa, ec, (d - 1) as nat);
    assert(elf(ctx, fa, f, d) == element_with_l(ctx, fa, ec, el1));
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    let a2 = t_cat(t_lang(p_stag(), nothing::<RawNode>()), t_cat(content_l(ec, el1), t_lang(p_etag(), nothing::<RawNode>())));
    if t_wrap(a1, wrap1_l(ctx, fa))(w, o) {
        let (inner, y) = choose|inner: Seq<RawNode>, y: RawNode| #[trigger] a1(w, inner) && #[trigger] wrap1_l(ctx, fa)(w, inner, y) && o == seq![y];
    } else {
        let (inner, y) = choose|inner: Seq<RawNode>, y: RawNode| #[trigger] a2(w, inner) && #[trigger] wrap2_l(ctx, fa)(w, inner, y) && o == seq![y];
    }
}

// --- The builder ----------------------------------------------------------------------------------

/// What the tree is read with, executable: the context, the tables of the DTD as read, and the
/// fuel bound for attribute values (`att_norm_l`).
pub struct TreeX {
    pub sa: bool,
    pub x0: Vec<u32>,
    pub x: Vec<u32>,
    pub c: NormCtx,
    pub fa: usize,
    pub o: Vec<u32>,
    pub roots: Vec<RootX>,
}

/// `b` stands for the context `ctx`.
pub open spec fn treex_ok(b: TreeX, ctx: TreeCtx) -> bool {
    &&& ctx.sa == b.sa
    &&& ctx.x0 == b.x0@
    &&& ctx.x == b.x@
    &&& ctx_ok(b.x@, b.c)
    &&& roots_full(b.sa, b.x0@, b.o@, b.roots@)
}

/// References read through references nested at most `f` deep.
pub open spec fn ecf(ctx: TreeCtx, fa: nat, f: nat) -> Traced<RawNode> {
    ecl(ctx, fa, f)
}

/// Elements nested at most `d` deep, with such references.
pub open spec fn elf(ctx: TreeCtx, fa: nat, f: nat, d: nat) -> Traced<RawNode> {
    ell(ctx, fa, f, d)
}

/// The element table of `s`.
pub open spec fn table_ok(s: Seq<u32>, tab: Seq<Ends>) -> bool {
    &&& tab.len() == s.len() + 1
    &&& forall|k: int| 0 <= k <= s.len() ==> (#[trigger] tab[k]).wf() && is_ends(s, k, p_element(), tab[k]@)
}

/// Executable: the events of `merge_text` of the nodes a reference to `n` reads, through
/// references nested at most `f` deep.
pub fn build_ref(b: &TreeX, Ghost(ctx): Ghost<TreeCtx>, n: &[u32], f: usize) -> (r: Option<Vec<EventX>>)
    requires
        treex_ok(*b, ctx),
    ensures
        r.is_some() ==> exists|ns: Seq<RawNode>| #[trigger] nodes_at_l(ctx, b.fa as nat, f as nat)(n@, ns) && evs(r.unwrap()@) == ser_list(merge_text(ns)),
        forall|ns: Seq<RawNode>| #[trigger] nodes_at_l(ctx, b.fa as nat, f as nat)(n@, ns) ==> r.is_some(),
    decreases f, 0usize, 0usize,
{
    if f == 0 {
        proof {
            assert forall|ns: Seq<RawNode>| !#[trigger] nodes_at_l(ctx, b.fa as nat, f as nat)(n@, ns) by {}
        }
        return None;
    }
    let ghost inner = nodes_at_l(ctx, b.fa as nat, (f - 1) as nat);
    proof {
        assert(nodes_at_l(ctx, b.fa as nat, f as nat) == nodes_with_l(ctx, b.fa as nat, inner));
    }
    match entity_of(&b.c, Ghost(b.x@), n) {
        EntityX::Rt(r) => {
            let tab = element_table(r.as_slice());
            match build_content(b, Ghost(ctx), r.as_slice(), &tab, 0, r.len(), f - 1) {
                Some(ev) => {
                    proof {
                        let o = choose|o: Seq<RawNode>|
                            #[trigger] content_l(ecf(ctx, b.fa as nat, (f - 1) as nat), elf(ctx, b.fa as nat, (f - 1) as nat, r@.len()))(r@.subrange(0, r@.len() as int), o)
                                && evs(ev@) == ser_list(merge_text(o));
                        assert(r@.subrange(0, r@.len() as int) =~= r@);
                        assert(content_t_l(ctx, b.fa as nat, ref_nodes(inner))(r@, o));
                        assert(nodes_at_l(ctx, b.fa as nat, f as nat)(n@, o));
                    }
                    Some(ev)
                },
                None => {
                    proof {
                        assert forall|ns: Seq<RawNode>| !#[trigger] nodes_at_l(ctx, b.fa as nat, f as nat)(n@, ns) by {
                            if nodes_at_l(ctx, b.fa as nat, f as nat)(n@, ns) {
                                let r2 = choose|r2: Seq<u32>| rt_of(ctx.x, n@, r2) && content_t_l(ctx, b.fa as nat, ref_nodes(inner))(r2, ns);
                                crate::interp::entities::lemma_rt_of_unique(ctx.x, n@, r@, r2);
                                let d = choose|d: nat| #[trigger] content_l(ref_nodes(inner), element_at_l(ctx, b.fa as nat, ref_nodes(inner), d))(r@, ns);
                                assert(r@.subrange(0, r@.len() as int) =~= r@);
                                assert(ecf(ctx, b.fa as nat, (f - 1) as nat) == ref_nodes(inner));
                                assert(elf(ctx, b.fa as nat, (f - 1) as nat, d) == element_at_l(ctx, b.fa as nat, ref_nodes(inner), d));
                                assert(content_l(ecf(ctx, b.fa as nat, (f - 1) as nat), elf(ctx, b.fa as nat, (f - 1) as nat, d))(
                                    r@.subrange(0, r@.len() as int),
                                    ns,
                                ));
                                assert(content_has(ctx, b.fa as nat, (f - 1) as nat, r@, 0, r@.len() as int));
                            }
                        }
                    }
                    None
                },
            }
        },
        EntityX::Char(ch) => {
            let ghost ns = seq![RawNode::Text(seq![ch])];
            proof {
                assert(!exists|r2: Seq<u32>| rt_of(ctx.x, n@, r2));
                assert(nodes_at_l(ctx, b.fa as nat, f as nat)(n@, ns));
                lemma_mt_one(ns[0]);
                assert(merge_text(ns) == ns);
                lemma_ser_one(ns[0]);
            }
            let v = vec![ch];
            proof {
                assert(v@ =~= seq![ch]);
            }
            let ev = vec![EventX::Text(v)];
            proof {
                assert(evs(ev@) =~= ser_list(merge_text(ns)));
            }
            Some(ev)
        },
        EntityX::Unread => {
            proof {
                assert forall|ns: Seq<RawNode>| !#[trigger] nodes_at_l(ctx, b.fa as nat, f as nat)(n@, ns) by {}
            }
            None
        },
    }
}

/// One more item, and the text after it, in the content.
proof fn lemma_content_step(
    ctx: TreeCtx,
    fa: nat,
    f: nat,
    s: Seq<u32>,
    dd: nat,
    j0: int,
    i: int,
    k: int,
    j: int,
    ostar: Seq<RawNode>,
    oi: Seq<RawNode>,
    oc: Seq<RawNode>,
)
    requires
        0 <= j0 <= i < k <= j <= s.len(),
        k - i <= dd,
        in_t_star(tree_item_l(ecf(ctx, fa, f), elf(ctx, fa, f, dd)), s.subrange(j0, i), ostar),
        item_l(ecf(ctx, fa, f), elf(ctx, fa, f, (k - i) as nat))(s.subrange(i, k), oi),
        t_opt(t_lang(p_char_data(), text_leaf()))(s.subrange(k, j), oc),
    ensures
        in_t_star(tree_item_l(ecf(ctx, fa, f), elf(ctx, fa, f, dd)), s.subrange(j0, j), ostar + (oi + oc)),
{
    hide(element_at_l);
    hide(nodes_at_l);
    let ec = ecf(ctx, fa, f);
    let el = elf(ctx, fa, f, dd);
    let ict = tree_item_l(ec, el);
    lemma_lift_l(ctx, fa, ec, (k - i) as nat, dd);
    assert(item_l(ec, el)(s.subrange(i, k), oi));
    let piece = s.subrange(i, j);
    assert(piece.subrange(0, k - i) =~= s.subrange(i, k));
    assert(piece.subrange(k - i, piece.len() as int) =~= s.subrange(k, j));
    assert((oi + oc).subrange(0, oi.len() as int) =~= oi);
    assert((oi + oc).subrange(oi.len() as int, (oi + oc).len() as int) =~= oc);
    assert(ict(piece, oi + oc));
    lemma_t_star_append(ict, s.subrange(j0, i), ostar, piece, oi + oc);
    assert(s.subrange(j0, i) + piece =~= s.subrange(j0, j));
}

/// The text before the first item, then the items: the content.
proof fn lemma_content_done(ctx: TreeCtx, fa: nat, f: nat, s: Seq<u32>, lo: int, j0: int, hi: int, o0: Seq<RawNode>, ostar: Seq<RawNode>)
    requires
        0 <= lo <= j0 <= hi <= s.len(),
        t_opt(t_lang(p_char_data(), text_leaf()))(s.subrange(lo, j0), o0),
        in_t_star(tree_item_l(ecf(ctx, fa, f), elf(ctx, fa, f, (hi - lo) as nat)), s.subrange(j0, hi), ostar),
    ensures
        content_l(ecf(ctx, fa, f), elf(ctx, fa, f, (hi - lo) as nat))(s.subrange(lo, hi), o0 + ostar),
{
    hide(element_at_l);
    hide(nodes_at_l);
    let ec = ecf(ctx, fa, f);
    let el = elf(ctx, fa, f, (hi - lo) as nat);
    let w = s.subrange(lo, hi);
    let o = o0 + ostar;
    assert(w.subrange(0, j0 - lo) =~= s.subrange(lo, j0));
    assert(w.subrange(j0 - lo, w.len() as int) =~= s.subrange(j0, hi));
    assert(o.subrange(0, o0.len() as int) =~= o0);
    assert(o.subrange(o0.len() as int, o.len() as int) =~= ostar);
    assert(content_l(ec, el) == t_cat(t_opt(t_lang(p_char_data(), text_leaf())), t_star(tree_item_l(ec, el))));
}

/// Executable: the events of `merge_text` of the content `s[lo..hi]`, elements nested at most
/// `hi - lo` deep, references read through references nested at most `f` deep.
pub fn build_content(
    b: &TreeX,
    Ghost(ctx): Ghost<TreeCtx>,
    s: &[u32],
    tab: &Vec<Ends>,
    lo: usize,
    hi: usize,
    f: usize,
) -> (r: Option<Vec<EventX>>)
    requires
        treex_ok(*b, ctx),
        lo <= hi <= s@.len(),
        table_ok(s@, tab@),
    ensures
        r.is_some() ==> exists|o: Seq<RawNode>|
            #[trigger] content_l(ecf(ctx, b.fa as nat, f as nat), elf(ctx, b.fa as nat, f as nat, (hi - lo) as nat))(s@.subrange(lo as int, hi as int), o)
                && evs(r.unwrap()@) == ser_list(merge_text(o)),
        content_has(ctx, b.fa as nat, f as nat, s@, lo as int, hi as int) ==> r.is_some(),
    decreases f, hi - lo, 2usize,
{
    hide(element_at_l);
    hide(nodes_at_l);
    hide(content_l);
    hide(tree_item_l);
    hide(item_l);
    let ghost ec = ecf(ctx, b.fa as nat, f as nat);
    let ghost dd = (hi - lo) as nat;
    let ghost el = elf(ctx, b.fa as nat, f as nat, dd);
    let ghost cdt = t_opt(t_lang(p_char_data(), text_leaf()));
    let ghost ict = tree_item_l(ec, el);
    // The text before the first item.
    let j0 = text_run(s, lo, hi);
    proof {
        if content_has(ctx, b.fa as nat, f as nat, s@, lo as int, hi as int) {
            lemma_content_start(ctx, b.fa as nat, f as nat, s@, lo as int, hi as int, j0 as int);
        }
    }
    if !is_char_data(slice_subrange(s, lo, j0)) {
        return None;
    }
    let ghost o0: Seq<RawNode> = if j0 == lo {
        Seq::empty()
    } else {
        seq![RawNode::Text(s@.subrange(lo as int, j0 as int))]
    };
    let mut out: Vec<EventX> = Vec::new();
    if j0 > lo {
        out.push(EventX::Text(copy_slice(slice_subrange(s, lo, j0))));
    }
    proof {
        assert(cdt(s@.subrange(lo as int, j0 as int), o0));
        if j0 > lo {
            lemma_mt_one(o0[0]);
            lemma_ser_one(o0[0]);
            assert(evs(out@) =~= ser_list(merge_text(o0)));
        } else {
            assert(merge_text(o0) == Seq::<RawNode>::empty());
            assert(evs(out@) =~= ser_list(merge_text(o0)));
        }
        assert(s@.subrange(j0 as int, j0 as int) =~= Seq::<u32>::empty());
    }
    let ghost mut ostar: Seq<RawNode> = Seq::empty();
    let mut i = j0;
    while i < hi
        invariant
            treex_ok(*b, ctx),
            lo <= j0 <= i <= hi <= s@.len(),
            table_ok(s@, tab@),
            dd == hi - lo,
            ec == ecf(ctx, b.fa as nat, f as nat),
            el == elf(ctx, b.fa as nat, f as nat, dd),
            cdt == t_opt(t_lang(p_char_data(), text_leaf())),
            ict == tree_item_l(ec, el),
            cdt(s@.subrange(lo as int, j0 as int), o0),
            in_t_star(ict, s@.subrange(j0 as int, i as int), ostar),
            evs(out@) == ser_list(merge_text(o0 + ostar)),
            i == hi || s@[i as int] == 0x3C || s@[i as int] == 0x26,
            content_has(ctx, b.fa as nat, f as nat, s@, lo as int, hi as int) ==> star_has(ctx, b.fa as nat, f as nat, s@, i as int, hi as int),
        decreases hi - i,
    {
        let ri = build_item(b, Ghost(ctx), s, tab, i, hi, f);
        if ri.is_none() {
            proof {
                if content_has(ctx, b.fa as nat, f as nat, s@, lo as int, hi as int) {
                    let (k2, q, d, o) = lemma_content_next(ctx, b.fa as nat, f as nat, s@, i as int, hi as int);
                }
            }
            return None;
        }
        let k = match &ri {
            Some(p) => p.0,
            None => 0,
        };
        let j = text_run(s, k, hi);
        proof {
            if content_has(ctx, b.fa as nat, f as nat, s@, lo as int, hi as int) {
                let (k2, q, d, o) = lemma_content_next(ctx, b.fa as nat, f as nat, s@, i as int, hi as int);
                assert(k == k2);
                lemma_text_end(s@, k as int, q, j as int, hi as int);
                if q == k {
                    lemma_char_data_empty();
                    assert(s@.subrange(k as int, k as int) =~= Seq::<u32>::empty());
                }
            }
        }
        if !is_char_data(slice_subrange(s, k, j)) {
            return None;
        }
        let ev_it = match ri {
            Some(p) => p.1,
            None => Vec::new(),
        };
        let ghost oi = choose|oi: Seq<RawNode>|
            #[trigger] item_l(ecf(ctx, b.fa as nat, f as nat), elf(ctx, b.fa as nat, f as nat, (k - i) as nat))(s@.subrange(i as int, k as int), oi) && evs(ev_it@)
                == ser_list(merge_text(oi));
        let ghost oc: Seq<RawNode> = if j == k {
            Seq::empty()
        } else {
            seq![RawNode::Text(s@.subrange(k as int, j as int))]
        };
        let ghost acc = o0 + ostar;
        proof {
            lemma_content_step(ctx, b.fa as nat, f as nat, s@, dd, j0 as int, i as int, k as int, j as int, ostar, oi, oc);
            lemma_mt_append(acc, oi);
            lemma_mt_append(acc + oi, oc);
        }
        join_events(&mut out, ev_it, Ghost(merge_text(acc)), Ghost(merge_text(oi)));
        if j > k {
            let ev_c = vec![EventX::Text(copy_slice(slice_subrange(s, k, j)))];
            proof {
                lemma_mt_one(oc[0]);
                lemma_ser_one(oc[0]);
                assert(evs(ev_c@) =~= ser_list(merge_text(oc)));
            }
            join_events(&mut out, ev_c, Ghost(merge_text(acc + oi)), Ghost(merge_text(oc)));
        } else {
            proof {
                assert(oc == Seq::<RawNode>::empty());
                assert(acc + oi + oc =~= acc + oi);
            }
        }
        proof {
            ostar = ostar + (oi + oc);
            assert(o0 + ostar =~= acc + oi + oc);
        }
        i = j;
    }
    proof {
        lemma_content_done(ctx, b.fa as nat, f as nat, s@, lo as int, j0 as int, hi as int, o0, ostar);
    }
    Some(out)
}

/// An item at `s[i..k]` with nodes `o` whose events are `ev`.
pub open spec fn item_at(ctx: TreeCtx, fa: nat, f: nat, s: Seq<u32>, i: int, k: int, ev: Seq<EventX>) -> bool {
    exists|o: Seq<RawNode>|
        #[trigger] item_l(ecf(ctx, fa, f), elf(ctx, fa, f, (k - i) as nat))(s.subrange(i, k), o) && evs(ev) == ser_list(merge_text(o))
}

/// A leaf item: its nodes are those of one of the leaves of [43], whatever the references and
/// elements are.
proof fn lemma_leaf_item(ctx: TreeCtx, fa: nat, f: nat, s: Seq<u32>, i: int, k: int, x: RawNode, ev: Seq<EventX>)
    requires
        0 <= i <= k <= s.len(),
        t_alt(t_lang(crate::cdata::p_cd_sect(), cdata_leaf()), t_alt(pi_leaf(), t_lang(crate::comment::p_comment(), comment_leaf())))(
            s.subrange(i, k),
            seq![x],
        ),
        evs(ev) == ser_list(merge_text(seq![x])),
    ensures
        item_at(ctx, fa, f, s, i, k, ev),
{
    let o = seq![x];
    assert(item_l(ecf(ctx, fa, f), elf(ctx, fa, f, (k - i) as nat))(s.subrange(i, k), o));
}

/// Executable: a character reference at `s[i..k]`, when it refers to a legal character.
fn char_ref_item(Ghost(ctx): Ghost<TreeCtx>, Ghost(fa): Ghost<nat>, s: &[u32], i: usize, k: usize, Ghost(f): Ghost<nat>) -> (r: Option<Vec<EventX>>)
    requires
        i <= k <= s@.len(),
    ensures
        r.is_some() ==> item_at(ctx, fa, f, s@, i as int, k as int, r.unwrap()@),
        (p_char_ref()(s@.subrange(i as int, k as int)) && crate::references::wfc_legal_character(s@.subrange(i as int, k as int))) ==> r.is_some(),
{
    let t = slice_subrange(s, i, k);
    match legal_char_of_ref(t) {
        Some(ch) => {
            let ghost o = seq![RawNode::Text(seq![ch])];
            let ghost ec = ecf(ctx, fa, f);
            proof {
                assert(char_ref_value(t@) as u32 == ch);
                assert(char_leaf()(t@) == o);
                assert(char_leaf_l()(t@, o));
                assert(t_alt(ec, char_leaf_l())(t@, o));
                assert(item_l(ec, elf(ctx, fa, f, (k - i) as nat))(t@, o));
                lemma_mt_one(o[0]);
                lemma_ser_one(o[0]);
            }
            let v = vec![ch];
            proof {
                assert(v@ =~= seq![ch]);
            }
            let ev = vec![EventX::Text(v)];
            proof {
                assert(evs(ev@) =~= ser_list(merge_text(o)));
            }
            Some(ev)
        },
        None => None,
    }
}

/// Executable: a comment that starts at `i`, before `hi`.
fn comment_item(Ghost(ctx): Ghost<TreeCtx>, Ghost(fa): Ghost<nat>, s: &[u32], i: usize, hi: usize, Ghost(f): Ghost<nat>) -> (r: Option<(usize, Vec<EventX>)>)
    requires
        i < hi <= s@.len() < usize::MAX,
    ensures
        r.is_some() ==> i < r.unwrap().0 <= hi && item_at(ctx, fa, f, s@, i as int, r.unwrap().0 as int, r.unwrap().1@),
        forall|k2: int| i < k2 <= hi && #[trigger] crate::comment::p_comment()(s@.subrange(i as int, k2)) ==> r.is_some() && r.unwrap().0 == k2,
{
    let e = w_comment(s, i);
    proof {
        crate::interp::unique::lemma_comment_det(anything());
    }
    match first_end(&e, i, hi) {
        Some(k) => {
            let t = slice_subrange(s, i, k);
            proof {
                reveal_strlit("<!--");
                reveal_strlit("-->");
                lemma_delimited_len(str("<!--"), star(crate::comment::comment_piece()), str("-->"), t@);
                assert forall|k2: int| i < k2 <= hi && #[trigger] crate::comment::p_comment()(s@.subrange(i as int, k2)) implies k == k2 by {
                    lemma_first_is_only(crate::comment::p_comment(), s@, i as int, hi as int, e@, k as int, k2);
                }
            }
            if t.len() < 7 {
                return None;
            }
            let body = copy_slice(slice_subrange(t, 4, t.len() - 3));
            let ghost x = RawNode::Comment(body@);
            proof {
                assert(crate::comment::p_comment()(t@));
                assert(comment_leaf()(t@) == seq![x]);
                lemma_mt_one(x);
                lemma_ser_one(x);
            }
            let ev = vec![EventX::Comment(body)];
            proof {
                assert(evs(ev@) =~= ser_list(merge_text(seq![x])));
                lemma_leaf_item(ctx, fa, f, s@, i as int, k as int, x, ev@);
            }
            Some((k, ev))
        },
        None => {
            proof {
                assert forall|k2: int| i < k2 <= hi && #[trigger] crate::comment::p_comment()(s@.subrange(i as int, k2)) implies false by {
                    assert(e@[k2]);
                }
            }
            None
        },
    }
}

/// Executable: a CDATA section that starts at `i`, before `hi`.
fn cd_sect_item(Ghost(ctx): Ghost<TreeCtx>, Ghost(fa): Ghost<nat>, s: &[u32], i: usize, hi: usize, Ghost(f): Ghost<nat>) -> (r: Option<(usize, Vec<EventX>)>)
    requires
        i < hi <= s@.len() < usize::MAX,
    ensures
        r.is_some() ==> i < r.unwrap().0 <= hi && item_at(ctx, fa, f, s@, i as int, r.unwrap().0 as int, r.unwrap().1@),
        forall|k2: int| i < k2 <= hi && #[trigger] crate::cdata::p_cd_sect()(s@.subrange(i as int, k2)) ==> r.is_some() && r.unwrap().0 == k2,
{
    let e = w_cd_sect(s, i);
    proof {
        crate::interp::content::lemma_cd_sect_det(anything());
    }
    match first_end(&e, i, hi) {
        Some(k) => {
            let t = slice_subrange(s, i, k);
            proof {
                reveal_strlit("<![CDATA[");
                reveal_strlit("]]>");
                lemma_delimited_len(str("<![CDATA["), crate::cdata::p_cdata(), str("]]>"), t@);
                assert forall|k2: int| i < k2 <= hi && #[trigger] crate::cdata::p_cd_sect()(s@.subrange(i as int, k2)) implies k == k2 by {
                    lemma_first_is_only(crate::cdata::p_cd_sect(), s@, i as int, hi as int, e@, k as int, k2);
                }
            }
            if t.len() < 12 {
                return None;
            }
            let body = copy_slice(slice_subrange(t, 9, t.len() - 3));
            let ghost x = RawNode::Text(body@);
            proof {
                assert(cdata_leaf()(t@) == seq![x]);
                lemma_mt_one(x);
            }
            let ev = if body.is_empty() {
                Vec::new()
            } else {
                vec![EventX::Text(body)]
            };
            proof {
                if x->Text_0.len() > 0 {
                    lemma_ser_one(x);
                }
                assert(evs(ev@) =~= ser_list(merge_text(seq![x])));
                lemma_leaf_item(ctx, fa, f, s@, i as int, k as int, x, ev@);
            }
            Some((k, ev))
        },
        None => {
            proof {
                assert forall|k2: int| i < k2 <= hi && #[trigger] crate::cdata::p_cd_sect()(s@.subrange(i as int, k2)) implies false by {
                    assert(e@[k2]);
                }
            }
            None
        },
    }
}

/// Executable: a processing instruction that starts at `i`, before `hi`.
fn pi_item(Ghost(ctx): Ghost<TreeCtx>, Ghost(fa): Ghost<nat>, s: &[u32], i: usize, hi: usize, Ghost(f): Ghost<nat>) -> (r: Option<(usize, Vec<EventX>)>)
    requires
        i < hi <= s@.len() < usize::MAX,
    ensures
        r.is_some() ==> i < r.unwrap().0 <= hi && item_at(ctx, fa, f, s@, i as int, r.unwrap().0 as int, r.unwrap().1@),
        forall|k2: int, o: Seq<RawNode>| i < k2 <= hi && #[trigger] pi_leaf()(s@.subrange(i as int, k2), o) ==> r.is_some() && r.unwrap().0 == k2,
{
    let e = w_pi(s, i);
    proof {
        crate::interp::unique::lemma_pi_det(anything());
    }
    match first_end(&e, i, hi) {
        Some(k) => {
            let t = slice_subrange(s, i, k);
            proof {
                assert forall|k2: int, o: Seq<RawNode>| i < k2 <= hi && #[trigger] pi_leaf()(s@.subrange(i as int, k2), o) implies k == k2 by {
                    lemma_first_is_only(crate::pi::p_pi(), s@, i as int, hi as int, e@, k as int, k2);
                }
            }
            match pi_parts_of(t) {
                Some((pt, pc)) => {
                    let ghost x = RawNode::Pi(pt@, pc@);
                    proof {
                        assert(pi_parts(t@, pt@, pc@));
                        assert(pi_leaf()(t@, seq![x]));
                        lemma_mt_one(x);
                        lemma_ser_one(x);
                    }
                    let ev = vec![EventX::Pi(pt, pc)];
                    proof {
                        assert(evs(ev@) =~= ser_list(merge_text(seq![x])));
                        lemma_leaf_item(ctx, fa, f, s@, i as int, k as int, x, ev@);
                    }
                    Some((k, ev))
                },
                None => {
                    proof {
                        assert forall|k2: int, o: Seq<RawNode>| i < k2 <= hi && #[trigger] pi_leaf()(s@.subrange(i as int, k2), o) implies false by {
                            assert(k == k2);
                            assert(s@.subrange(i as int, k2) == t@);
                            let (pt, pc) = choose|pt: Seq<u32>, pc: Seq<u32>| #[trigger] pi_parts(t@, pt, pc) && o == seq![RawNode::Pi(pt, pc)];
                        }
                    }
                    None
                },
            }
        },
        None => {
            proof {
                assert forall|k2: int, o: Seq<RawNode>| i < k2 <= hi && #[trigger] pi_leaf()(s@.subrange(i as int, k2), o) implies false by {
                    assert(e@[k2]);
                }
            }
            None
        },
    }
}

/// An item of the builder grammar at `s[i..k2]`, before `hi`.
pub open spec fn item_hyp(ctx: TreeCtx, fa: nat, f: nat, s: Seq<u32>, i: int, hi: int, k2: int, d: nat, o: Seq<RawNode>) -> bool {
    i < k2 <= hi && item_l(ecf(ctx, fa, f), elf(ctx, fa, f, d))(s.subrange(i, k2), o)
}

/// What an item at `s[i..k2]` is, by the characters of `s`.
#[verifier::spinoff_prover]
pub proof fn lemma_item_hyp(ctx: TreeCtx, fa: nat, f: nat, s: Seq<u32>, i: int, hi: int, k2: int, d: nat, o: Seq<RawNode>)
    requires
        0 <= i,
        hi <= s.len(),
        item_hyp(ctx, fa, f, s, i, hi, k2, d, o),
    ensures
        k2 >= i + 2,
        s[i] == 0x26 ==> (p_char_ref()(s.subrange(i, k2)) && crate::references::wfc_legal_character(s.subrange(i, k2))) || (p_entity_ref()(
            s.subrange(i, k2),
        ) && nodes_at_l(ctx, fa, f)(ref_name(s.subrange(i, k2)), o)),
        s[i] == 0x26 ==> s[k2 - 1] == 0x3B && forall|q: int| i <= q < k2 - 1 ==> s[q] != 0x3B,
        s[i] == 0x3C || s[i] == 0x26,
        s[i] == 0x3C && s[i + 1] == 0x21 && k2 > i + 2 && s[i + 2] == 0x2D ==> crate::comment::p_comment()(s.subrange(i, k2)),
        s[i] == 0x3C && s[i + 1] == 0x21 && !(k2 > i + 2 && s[i + 2] == 0x2D) ==> crate::cdata::p_cd_sect()(s.subrange(i, k2)),
        s[i] == 0x3C && s[i + 1] == 0x3F ==> pi_leaf()(s.subrange(i, k2), o),
        s[i] == 0x3C && s[i + 1] != 0x21 && s[i + 1] != 0x3F ==> elf(ctx, fa, f, d)(s.subrange(i, k2), o),
{
    let t = s.subrange(i, k2);
    lemma_item_kind(ctx, fa, f, d, t, o);
    lemma_item_first(ctx, fa, f, d, t, o);
    assert(t[0] == s[i] && t[1] == s[i + 1]);
    if t.len() > 2 {
        assert(t[2] == s[i + 2]);
    }
    if s[i] == 0x26 {
        lemma_ref_semi(s, i, k2);
    }
}

/// A [67] `Reference` at `s[i..k2]` ends at the first `;` after `i`.
pub proof fn lemma_ref_semi(s: Seq<u32>, i: int, k2: int)
    requires
        0 <= i < k2 <= s.len(),
        p_char_ref()(s.subrange(i, k2)) || p_entity_ref()(s.subrange(i, k2)),
    ensures
        s[k2 - 1] == 0x3B,
        forall|q: int| i <= q < k2 - 1 ==> s[q] != 0x3B,
{
    let t = s.subrange(i, k2);
    assert(crate::references::p_reference()(t));
    crate::interp::references::lemma_reference_shape(t);
    assert(t[t.len() - 1] == s[k2 - 1]);
    assert forall|q: int| i <= q < k2 - 1 implies s[q] != 0x3B by {
        assert(t[q - i] == s[q]);
    }
}

/// Executable: the end of the item of [43] that starts at `i`, before `hi`, and the events of
/// `merge_text` of its nodes.
#[allow(clippy::manual_map)]
pub fn build_item(b: &TreeX, Ghost(ctx): Ghost<TreeCtx>, s: &[u32], tab: &Vec<Ends>, i: usize, hi: usize, f: usize) -> (r: Option<
    (usize, Vec<EventX>),
>)
    requires
        treex_ok(*b, ctx),
        i < hi <= s@.len(),
        table_ok(s@, tab@),
    ensures
        r.is_some() ==> i < r.unwrap().0 <= hi && item_at(ctx, b.fa as nat, f as nat, s@, i as int, r.unwrap().0 as int, r.unwrap().1@),
        forall|k2: int, d: nat, o: Seq<RawNode>| #[trigger] item_hyp(ctx, b.fa as nat, f as nat, s@, i as int, hi as int, k2, d, o) ==> r.is_some()
            && r.unwrap().0 == k2,
    decreases f, hi - i, 1usize,
{
    hide(element_at_l);
    hide(nodes_at_l);
    hide(item_at);
    let _tl = tab.len();
    let ghost fa = b.fa as nat;
    let c0 = s[i];
    if c0 == 0x26 {
        // A reference: up to the first `;`.
        let mut k = i + 1;
        while k < hi && s[k] != 0x3B
            invariant
                i < k <= hi,
                hi <= s@.len(),
                forall|q: int| i < q < k ==> s@[q] != 0x3B,
            decreases hi - k,
        {
            k += 1;
        }
        // Any item here is a reference that ends at this `;`.
        proof {
            assert forall|k2: int, d: nat, o: Seq<RawNode>| #[trigger] item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o) implies k
                + 1 == k2 by {
                lemma_item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o);
                if k < k2 - 1 {
                    assert(s@[k as int] != 0x3B);
                }
                if k > k2 - 1 {
                    assert(s@[k2 - 1] != 0x3B);
                }
            }
        }
        if k == hi {
            return None;
        }
        let k = k + 1;
        let t = slice_subrange(s, i, k);
        if is_char_ref(t) {
            let rc = char_ref_item(Ghost(ctx), Ghost(b.fa as nat), s, i, k, Ghost(f as nat));
            proof {
                assert forall|k2: int, d: nat, o: Seq<RawNode>| #[trigger] item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o) implies rc.is_some() by {
                    lemma_item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o);
                    if p_entity_ref()(t@) {
                        crate::interp::content::lemma_refs_excl();
                        assert(t@.subrange(0, t@.len() as int) =~= t@);
                        crate::interp::unique::lemma_excl_use(p_entity_ref(), p_char_ref(), t@, 0, t@.len() as int, t@.len() as int);
                    }
                }
            }
            match rc {
                Some(ev) => Some((k, ev)),
                None => None,
            }
        } else if is_entity_ref(t) {
            let name = slice_subrange(s, i + 1, k - 1);
            proof {
                assert(name@ =~= ref_name(t@));
            }
            match build_ref(b, Ghost(ctx), name, f) {
                Some(ev) => {
                    proof {
                        lemma_ref_item(ctx, b.fa as nat, f as nat, s@, i as int, k as int, ev@);
                    }
                    Some((k, ev))
                },
                None => {
                    proof {
                        assert forall|k2: int, d: nat, o: Seq<RawNode>| !#[trigger] item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o) by {
                            if item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o) {
                                lemma_item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o);
                                assert(nodes_at_l(ctx, fa, f as nat)(name@, o));
                            }
                        }
                    }
                    None
                },
            }
        } else {
            proof {
                assert forall|k2: int, d: nat, o: Seq<RawNode>| !#[trigger] item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o) by {
                    if item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o) {
                        lemma_item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o);
                    }
                }
            }
            None
        }
    } else if c0 == 0x3C && i + 1 < hi {
        let c1 = s[i + 1];
        if c1 == 0x21 && i + 2 < hi && s[i + 2] == 0x2D {
            let rc = comment_item(Ghost(ctx), Ghost(b.fa as nat), s, i, hi, Ghost(f as nat));
            proof {
                assert forall|k2: int, d: nat, o: Seq<RawNode>| #[trigger] item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o) implies rc.is_some()
                    && rc.unwrap().0 == k2 by {
                    lemma_item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o);
                    if k2 == i + 2 {
                        lemma_item_starts(s@.subrange(i as int, k2));
                    }
                }
            }
            rc
        } else if c1 == 0x21 {
            let rc = cd_sect_item(Ghost(ctx), Ghost(b.fa as nat), s, i, hi, Ghost(f as nat));
            proof {
                assert forall|k2: int, d: nat, o: Seq<RawNode>| #[trigger] item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o) implies rc.is_some()
                    && rc.unwrap().0 == k2 by {
                    lemma_item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o);
                }
            }
            rc
        } else if c1 == 0x3F {
            let rc = pi_item(Ghost(ctx), Ghost(b.fa as nat), s, i, hi, Ghost(f as nat));
            proof {
                assert forall|k2: int, d: nat, o: Seq<RawNode>| #[trigger] item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o) implies rc.is_some()
                    && rc.unwrap().0 == k2 by {
                    lemma_item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o);
                }
            }
            rc
        } else {
            match first_end(&tab[i], i, hi) {
                Some(k) => {
                    // Any element here ends at `k`.
                    proof {
                        assert forall|k2: int, d: nat, o: Seq<RawNode>| #[trigger] item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o) implies k
                            == k2 && elf(ctx, fa, f as nat, d)(s@.subrange(i as int, k as int), seq![o[0]]) by {
                            lemma_item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o);
                            lemma_l_langs(ctx, fa, f as nat, d);
                            assert(element_at(d)(s@.subrange(i as int, k2)));
                            assert(tab@[i as int]@[k as int]);
                            let d2 = choose|d2: nat| #[trigger] element_at(d2)(s@.subrange(i as int, k as int));
                            lemma_element_end(d, d2, s@, i as int, k2, k as int);
                            lemma_elf_one(ctx, fa, f as nat, d, s@.subrange(i as int, k2), o);
                        }
                    }
                    match build_element(b, Ghost(ctx), s, tab, i, k, f) {
                        Some(ev) => {
                            proof {
                                lemma_elem_item(ctx, b.fa as nat, f as nat, s@, i as int, k as int, ev@);
                            }
                            Some((k, ev))
                        },
                        None => None,
                    }
                },
                None => {
                    proof {
                        assert forall|k2: int, d: nat, o: Seq<RawNode>| !#[trigger] item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o) by {
                            if item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o) {
                                lemma_item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o);
                                lemma_l_langs(ctx, fa, f as nat, d);
                                assert(element_at(d)(s@.subrange(i as int, k2)));
                                assert(tab@[i as int]@[k2]);
                            }
                        }
                    }
                    None
                },
            }
        }
    } else {
        proof {
            assert forall|k2: int, d: nat, o: Seq<RawNode>| !#[trigger] item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o) by {
                if item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o) {
                    lemma_item_hyp(ctx, fa, f as nat, s@, i as int, hi as int, k2, d, o);
                }
            }
        }
        None
    }
}

/// An entity reference at `s[i..k]` whose nodes have the events `ev`.
proof fn lemma_ref_item(ctx: TreeCtx, fa: nat, f: nat, s: Seq<u32>, i: int, k: int, ev: Seq<EventX>)
    requires
        0 <= i <= k <= s.len(),
        p_entity_ref()(s.subrange(i, k)),
        exists|ns: Seq<RawNode>| #[trigger] nodes_at_l(ctx, fa, f)(ref_name(s.subrange(i, k)), ns) && evs(ev) == ser_list(merge_text(ns)),
    ensures
        item_at(ctx, fa, f, s, i, k, ev),
{
    hide(element_at_l);
    let t = s.subrange(i, k);
    let ec = ecf(ctx, fa, f);
    let ns = choose|ns: Seq<RawNode>| #[trigger] nodes_at_l(ctx, fa, f)(ref_name(t), ns) && evs(ev) == ser_list(merge_text(ns));
    assert(ec(t, ns));
    assert(t_alt(ec, char_leaf_l())(t, ns));
    assert(item_l(ec, elf(ctx, fa, f, (k - i) as nat))(t, ns));
}

/// An element at `s[i..k]` whose node has the events `ev`.
proof fn lemma_elem_item(ctx: TreeCtx, fa: nat, f: nat, s: Seq<u32>, i: int, k: int, ev: Seq<EventX>)
    requires
        0 <= i <= k <= s.len(),
        exists|x: RawNode| #[trigger] elf(ctx, fa, f, (k - i) as nat)(s.subrange(i, k), seq![x]) && evs(ev) == ser_node(x),
    ensures
        item_at(ctx, fa, f, s, i, k, ev),
{
    hide(element_at_l);
    let x = choose|x: RawNode| #[trigger] elf(ctx, fa, f, (k - i) as nat)(s.subrange(i, k), seq![x]) && evs(ev) == ser_node(x);
    lemma_elf_element(ctx, fa, f, (k - i) as nat, s.subrange(i, k), x);
    lemma_mt_one(x);
    lemma_ser_one(x);
    assert(item_l(ecf(ctx, fa, f), elf(ctx, fa, f, (k - i) as nat))(s.subrange(i, k), seq![x]));
}

/// An element's trace is one element node.
proof fn lemma_elf_element(ctx: TreeCtx, fa: nat, f: nat, d: nat, w: Seq<u32>, x: RawNode)
    requires
        elf(ctx, fa, f, d)(w, seq![x]),
    ensures
        x is Element,
{
    let ec = ecf(ctx, fa, f);
    assert(d > 0);
    let inner_el = element_at_l(ctx, fa, ec, (d - 1) as nat);
    assert(elf(ctx, fa, f, d) == element_with_l(ctx, fa, ec, inner_el));
    let w1 = wrap1_l(ctx, fa);
    let w2 = wrap2_l(ctx, fa);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    let a2 = t_cat(t_lang(p_stag(), nothing::<RawNode>()), t_cat(content_l(ec, inner_el), t_lang(p_etag(), nothing::<RawNode>())));
    if t_wrap(a1, w1)(w, seq![x]) {
        let (inner, y) = choose|inner: Seq<RawNode>, y: RawNode| #[trigger] a1(w, inner) && #[trigger] w1(w, inner, y) && seq![x] == seq![y];
        assert(seq![x][0] == seq![y][0]);
    } else {
        assert(t_wrap(a2, w2)(w, seq![x]));
        let (inner, y) = choose|inner: Seq<RawNode>, y: RawNode| #[trigger] a2(w, inner) && #[trigger] w2(w, inner, y) && seq![x] == seq![y];
        assert(seq![x][0] == seq![y][0]);
        let i = choose|i: int| 0 <= i <= w.len() && #[trigger] p_stag()(w.subrange(0, i)) && element_node_l(ctx, fa, w.subrange(0, i), inner, y);
    }
}

/// An empty-element tag with attributes: an element node with no children.
proof fn lemma_empty_element(ctx: TreeCtx, fa: nat, f: nat, d: nat, w: Seq<u32>, e: RawElement)
    requires
        d > 0,
        p_empty_elem_tag()(w),
        tag_attributes_l(ctx, fa, w, e.name, e.attributes),
        e.children == Seq::<RawNode>::empty(),
    ensures
        elf(ctx, fa, f, d)(w, seq![RawNode::Element(e)]),
{
    hide(element_at_l);
    hide(content_l);
    let ec = ecf(ctx, fa, f);
    let x = RawNode::Element(e);
    let w1 = wrap1_l(ctx, fa);
    reveal_with_fuel(element_at_l, 1);
    assert(elf(ctx, fa, f, d) == element_with_l(ctx, fa, ec, element_at_l(ctx, fa, ec, (d - 1) as nat)));
    assert(merge_text(Seq::<RawNode>::empty()) == Seq::<RawNode>::empty());
    assert(element_node_l(ctx, fa, w, Seq::empty(), x));
    assert(t_lang(p_empty_elem_tag(), nothing::<RawNode>())(w, Seq::empty()));
    assert(w1(w, Seq::empty(), x));
    assert(t_wrap(t_lang(p_empty_elem_tag(), nothing::<RawNode>()), w1)(w, seq![x]));
}

/// A start tag with attributes, content and an end tag: an element node whose children are the
/// content's merged nodes.
#[verifier::spinoff_prover]
proof fn lemma_full_element(ctx: TreeCtx, fa: nat, f: nat, s: Seq<u32>, lo: int, m: int, e: int, hi: int, o: Seq<RawNode>, el: RawElement)
    requires
        0 <= lo < m <= e < hi <= s.len(),
        p_stag()(s.subrange(lo, m)),
        p_etag()(s.subrange(e, hi)),
        content_l(ecf(ctx, fa, f), elf(ctx, fa, f, (e - m) as nat))(s.subrange(m, e), o),
        tag_attributes_l(ctx, fa, s.subrange(lo, m), el.name, el.attributes),
        el.children == merge_text(o),
    ensures
        elf(ctx, fa, f, (hi - lo) as nat)(s.subrange(lo, hi), seq![RawNode::Element(el)]),
{
    hide(element_at_l);
    hide(nodes_at_l);
    let ec = ecf(ctx, fa, f);
    let d = (hi - lo) as nat;
    let dm = (d - 1) as nat;
    let x = RawNode::Element(el);
    let w = s.subrange(lo, hi);
    let elm = element_at_l(ctx, fa, ec, dm);
    lemma_lift_l(ctx, fa, ec, (e - m) as nat, dm);
    let ct = content_l(ec, elm);
    assert(ct(s.subrange(m, e), o));
    let st_t = t_lang(p_stag(), nothing::<RawNode>());
    let et_t = t_lang(p_etag(), nothing::<RawNode>());
    assert(et_t(s.subrange(e, hi), Seq::empty()));
    assert(st_t(s.subrange(lo, m), Seq::empty()));
    let r2 = s.subrange(m, hi);
    assert(r2.subrange(0, e - m) =~= s.subrange(m, e));
    assert(r2.subrange(e - m, r2.len() as int) =~= s.subrange(e, hi));
    assert(o.subrange(0, o.len() as int) =~= o);
    assert(o.subrange(o.len() as int, o.len() as int) =~= Seq::<RawNode>::empty());
    assert(t_cat(ct, et_t)(r2, o));
    assert(w.subrange(0, m - lo) =~= s.subrange(lo, m));
    assert(w.subrange(m - lo, w.len() as int) =~= r2);
    assert(o.subrange(0, 0) =~= Seq::<RawNode>::empty());
    assert(t_cat(st_t, t_cat(ct, et_t))(w, o));
    assert(element_node_l(ctx, fa, w.subrange(0, m - lo), o, x));
    let w2 = wrap2_l(ctx, fa);
    assert(w2(w, o, x));
    assert(t_wrap(t_cat(st_t, t_cat(ct, et_t)), w2)(w, seq![x]));
    reveal_with_fuel(element_at_l, 1);
    assert(elf(ctx, fa, f, d) == element_with_l(ctx, fa, ec, elm));
}

/// An element at `s[lo..hi]` that is not an empty-element tag: where its start tag ends and its
/// end tag starts.
proof fn lemma_has_full(ctx: TreeCtx, fa: nat, f: nat, s: Seq<u32>, lo: int, hi: int) -> (me: (int, int))
    requires
        0 <= lo <= hi <= s.len(),
        exists|d: nat, x: RawNode| #[trigger] elf(ctx, fa, f, d)(s.subrange(lo, hi), seq![x]),
        !p_empty_elem_tag()(s.subrange(lo, hi)),
    ensures
        lo < me.0 <= me.1 < hi,
        p_stag()(s.subrange(lo, me.0)),
        p_etag()(s.subrange(me.1, hi)),
        content_has(ctx, fa, f, s, me.0, me.1),
        exists|n: Seq<u32>, a: Seq<RawAttribute>| #[trigger] tag_attributes_l(ctx, fa, s.subrange(lo, me.0), n, a),
{
    let (d, x) = choose|d: nat, x: RawNode| #[trigger] elf(ctx, fa, f, d)(s.subrange(lo, hi), seq![x]);
    lemma_element_cases(ctx, fa, f, d, s, lo, hi, x);
    choose|m: int, e: int|
        #![trigger s.subrange(lo, m), s.subrange(e, hi)]
        lo < m <= e < hi && p_stag()(s.subrange(lo, m)) && p_etag()(s.subrange(e, hi)) && content_has(ctx, fa, f, s, m, e) && exists|
            n: Seq<u32>,
            a: Seq<RawAttribute>,
        | #[trigger] tag_attributes_l(ctx, fa, s.subrange(lo, m), n, a)
}

/// Executable: the events of the element node of `s[lo..hi]`, elements nested at most `hi - lo`
/// deep, references read through references nested at most `f` deep.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub fn build_element(b: &TreeX, Ghost(ctx): Ghost<TreeCtx>, s: &[u32], tab: &Vec<Ends>, lo: usize, hi: usize, f: usize) -> (r: Option<
    Vec<EventX>,
>)
    requires
        treex_ok(*b, ctx),
        lo < hi <= s@.len(),
        table_ok(s@, tab@),
    ensures
        r.is_some() ==> exists|x: RawNode|
            #[trigger] elf(ctx, b.fa as nat, f as nat, (hi - lo) as nat)(s@.subrange(lo as int, hi as int), seq![x]) && evs(r.unwrap()@) == ser_node(x),
        forall|d: nat, x: RawNode| #[trigger] elf(ctx, b.fa as nat, f as nat, d)(s@.subrange(lo as int, hi as int), seq![x]) ==> r.is_some(),
    decreases f, hi - lo, 0usize,
{
    hide(element_at_l);
    hide(roots_full);
    hide(nodes_at_l);
    hide(content_l);
    let ghost fa = b.fa as nat;
    let ghost w = exists|d: nat, x: RawNode| #[trigger] elf(ctx, fa, f as nat, d)(s@.subrange(lo as int, hi as int), seq![x]);
    let _tl = tab.len();
    let ee = w_empty_elem_tag(s, lo);
    if ee.get(hi) {
        let tag = slice_subrange(s, lo, hi);
        match tag_attributes_of(b.sa, b.x0.as_slice(), b.o.as_slice(), b.roots.as_slice(), b.x.as_slice(), &b.c, tag, b.fa, Ghost(ctx)) {
            Some((n, ats)) => {
                let ghost e = RawElement { name: n@, attributes: attxs(ats@), children: Seq::empty() };
                proof {
                    lemma_empty_element(ctx, b.fa as nat, f as nat, (hi - lo) as nat, tag@, e);
                    lemma_ser_element(e);
                    assert(ser_list(e.children) == Seq::<Event>::empty());
                }
                let ev = vec![EventX::Start(n, ats), EventX::End];
                proof {
                    assert(evs(ev@) =~= ser_node(RawNode::Element(e)));
                }
                Some(ev)
            },
            None => {
                proof {
                    if w {
                        let (d, x) = choose|d: nat, x: RawNode| #[trigger] elf(ctx, fa, f as nat, d)(s@.subrange(lo as int, hi as int), seq![x]);
                        lemma_element_cases(ctx, fa, f as nat, d, s@, lo as int, hi as int, x);
                        assert(tag@ == s@.subrange(lo as int, hi as int));
                    }
                }
                None
            },
        }
    } else {
        let st = w_stag(s, lo);
        proof {
            lemma_tags_det(anything());
        }
        let m = match first_end(&st, lo, hi) {
            Some(m) => m,
            None => {
                proof {
                    if w {
                    let me = lemma_has_full(ctx, fa, f as nat, s@, lo as int, hi as int);
                        assert(st@[me.0]);
                    }
                }
                return None;
            },
        };
        // Any element here has its start tag end at `m`.
        proof {
            if w {
                let me = lemma_has_full(ctx, fa, f as nat, s@, lo as int, hi as int);
                lemma_first_is_only(p_stag(), s@, lo as int, hi as int, st@, m as int, me.0);
            }
        }
        if m >= hi {
            proof {
                if w {
                    let me = lemma_has_full(ctx, fa, f as nat, s@, lo as int, hi as int);
                }
            }
            return None;
        }
        // The end tag starts at the last `<`.
        let mut e = hi - 1;
        while e > m && s[e] != 0x3C
            invariant
                m <= e < hi,
                hi <= s@.len(),
                forall|q: int| e < q < hi ==> s@[q] != 0x3C,
            decreases e,
        {
            e -= 1;
        }
        // Any element here has its end tag start at `e`.
        proof {
            if w {
                let me = lemma_has_full(ctx, fa, f as nat, s@, lo as int, hi as int);
                lemma_first_is_only(p_stag(), s@, lo as int, hi as int, st@, m as int, me.0);
                lemma_etag_lt(s@.subrange(me.1, hi as int));
                assert(s@.subrange(me.1, hi as int)[0] == s@[me.1]);
                if e > me.1 {
                    assert(s@.subrange(me.1, hi as int)[e - me.1] == s@[e as int]);
                }
                if e < me.1 {
                    assert(s@[me.1] != 0x3C);
                }
                assert(e == me.1);
            }
        }
        if s[e] != 0x3C {
            return None;
        }
        let et = w_etag(s, e);
        if !et.get(hi) {
            proof {
                if w {
                    let me = lemma_has_full(ctx, fa, f as nat, s@, lo as int, hi as int);
                    assert(et@[hi as int]);
                }
            }
            return None;
        }
        let evc = match build_content(b, Ghost(ctx), s, tab, m, e, f) {
            Some(v) => v,
            None => {
                proof {
                    if w {
                        let me = lemma_has_full(ctx, fa, f as nat, s@, lo as int, hi as int);
                    }
                }
                return None;
            },
        };
        let tag = slice_subrange(s, lo, m);
        match tag_attributes_of(b.sa, b.x0.as_slice(), b.o.as_slice(), b.roots.as_slice(), b.x.as_slice(), &b.c, tag, b.fa, Ghost(ctx)) {
            Some((n, ats)) => {
                let ghost o = choose|o: Seq<RawNode>|
                    #[trigger] content_l(ecf(ctx, b.fa as nat, f as nat), elf(ctx, b.fa as nat, f as nat, (e - m) as nat))(s@.subrange(m as int, e as int), o)
                        && evs(evc@) == ser_list(merge_text(o));
                let ghost el = RawElement { name: n@, attributes: attxs(ats@), children: merge_text(o) };
                proof {
                    lemma_full_element(ctx, b.fa as nat, f as nat, s@, lo as int, m as int, e as int, hi as int, o, el);
                    lemma_ser_element(el);
                }
                let mut ev = vec![EventX::Start(n, ats)];
                let mut evc = evc;
                ev.append(&mut evc);
                ev.push(EventX::End);
                proof {
                    assert(evs(ev@) =~= ser_node(RawNode::Element(el)));
                }
                Some(ev)
            },
            None => {
                proof {
                    if w {
                        let me = lemma_has_full(ctx, fa, f as nat, s@, lo as int, hi as int);
                        assert(tag@ == s@.subrange(lo as int, m as int));
                    }
                }
                None
            },
        }
    }
}

/// Executable: the events of the element node of the [39] `element` `s`, with `standalone`
/// `sa`, the internal subset as written `x0` and the DTD as read `x` (`tree::TreeCtx`);
/// references read through references nested at most `f` deep, attribute values normalized
/// within the fuel bound `fa`.
///
/// Like `tag_attributes_in`, it is for a document whose expansion is within budget
/// (`spec_expansion_result`, decision 0012, point 7): the fuel bounds limit only depth. For the
/// document's tree (`tree::doc_tree`), `s` and `x0` come from the line-end-normalized document,
/// and `x` is the DTD read from that `x0` (`tree::tree_ctx`), as `doctree::doc_tree_events`
/// passes them: line ends are normalized before the DTD is read, not after expansion, so a
/// character reference can still produce a CR.
pub fn element_events(sa: bool, x0: &[u32], x: &[u32], s: &[u32], f: usize, fa: usize) -> (r: Option<Vec<EventX>>)
    ensures
        r.is_some() ==> s@.len() > 0 && exists|xn: RawNode|
            #[trigger] elf(TreeCtx { sa, x0: x0@, x: x@ }, fa as nat, f as nat, s@.len())(s@, seq![xn]) && evs(r.unwrap()@) == ser_node(xn),
        r.is_some() ==> exists|xn: RawNode|
            #[trigger] tree_element_t(TreeCtx { sa, x0: x0@, x: x@ }, ref_nodes(nodes_at(TreeCtx { sa, x0: x0@, x: x@ }, f as nat)))(s@, seq![xn])
                && evs(r.unwrap()@) == ser_node(xn),
        forall|d: nat, xn: RawNode| #[trigger] elf(TreeCtx { sa, x0: x0@, x: x@ }, fa as nat, f as nat, d)(s@, seq![xn]) ==> r.is_some(),
{
    if s.is_empty() {
        proof {
            assert forall|d: nat, xn: RawNode| !#[trigger] elf(TreeCtx { sa, x0: x0@, x: x@ }, fa as nat, f as nat, d)(s@, seq![xn]) by {
                if elf(TreeCtx { sa, x0: x0@, x: x@ }, fa as nat, f as nat, d)(s@, seq![xn]) {
                    lemma_l_langs(TreeCtx { sa, x0: x0@, x: x@ }, fa as nat, f as nat, d);
                    lemma_element_at_det(d);
                    assert(element_at(d)(s@));
                }
            }
        }
        return None;
    }
    let ghost ctx = TreeCtx { sa, x0: x0@, x: x@ };
    let (o, roots) = dtd_roots_full(sa, x0);
    let b = TreeX { sa, x0: copy_slice(x0), x: copy_slice(x), c: norm_ctx_of(x), fa, o, roots };
    let tab = element_table(s);
    let r = build_element(&b, Ghost(ctx), s, &tab, 0, s.len(), f);
    proof {
        assert(s@.subrange(0, s@.len() as int) =~= s@);
        assert forall|d: nat, xn: RawNode| #[trigger] elf(ctx, fa as nat, f as nat, d)(s@, seq![xn]) implies r.is_some() by {
            assert(b.fa == fa);
            assert(elf(ctx, b.fa as nat, f as nat, d)(s@.subrange(0, s.len() as int), seq![xn]));
        }
        if r.is_some() {
            let xn = choose|xn: RawNode| #[trigger] elf(ctx, fa as nat, f as nat, s@.len())(s@, seq![xn]) && evs(r.unwrap()@) == ser_node(xn);
            let ec2 = ref_nodes(nodes_at(ctx, f as nat));
            lemma_nodes_l_sub(ctx, fa as nat, f as nat);
            lemma_element_l_sub(ctx, fa as nat, ecl(ctx, fa as nat, f as nat), ec2, s@.len());
            assert(tree_element_at(ctx, ec2, s@.len())(s@, seq![xn]));
            assert(tree_element_t(ctx, ec2)(s@, seq![xn]));
        }
    }
    r
}

} // verus!
