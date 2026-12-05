//! The builder of the raw tree (decision 0012, PR 4b.3b): the content of an element and its
//! elements, as events (`content::ser_node`), with references read through their replacement
//! texts.
//!
//! The tree's nodes come out as a flat list of events (`EventX`): an element is its start event,
//! its children's events and an end event. An element keeps `merge_text` of its content's trace
//! (`tree::element_node`), so the builder merges text as it goes: `join_events` appends the
//! events of one merged list to those of another, merging the text where they meet, as `mt_join`
//! does (`content::lemma_mt_append`).

use crate::interp::attrs::AttX;
#[cfg(verus_only)]
use crate::interp::attrs::attxs;
#[cfg(verus_only)]
use crate::interp::content::Event;
#[cfg(verus_only)]
use crate::interp::content::*;
use crate::tree::RawNode;
#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;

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

} // verus!
