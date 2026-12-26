//! The raw tree, as events (decision 0018, step 6: the tree; `tree::doc_tree`,
//! `interp::content::ser_node`): the parser's events of the document element and of the
//! replacement texts it reads, walked into one buffer of `interp::build::EventX`, each element its
//! start event (with its attributes, `tagall::tag_atts`), its children's events and its end event,
//! text merged as `tree::merge_text` merges it.
//!
//! This part: the buffer. While an element's content is read, the buffer holds what comes before
//! (`pre`) and then the events of `merge_text` of the content's nodes so far (`run_ok`); each node
//! is appended in place, a text node extending the text event before it.

use pruvo_spec::interp::attrs::AttX;
use pruvo_spec::interp::build::EventX;
#[cfg(verus_only)]
use pruvo_spec::interp::build::{ev_view, evs, ser_list};
use pruvo_spec::interp::content::Event;
#[cfg(verus_only)]
use pruvo_spec::interp::content::{mt_join, ser_node};
use pruvo_spec::tree::RawNode;
#[cfg(verus_only)]
use pruvo_spec::tree::{RawElement, merge_text};
use vstd::prelude::*;

verus! {

/// The buffer holds `pre`, then the events of the merged nodes `acc`.
pub open spec fn run_ok(out: Seq<EventX>, pre: Seq<Event>, acc: Seq<RawNode>) -> bool {
    evs(out) == pre + ser_list(merge_text(acc))
}

/// The weight of the start events' attributes among the events `e` (`nsptab::avsz`), which only an
/// element's start adds to (T4b: what a tag's defaults cost is within it).
pub open spec fn svw(e: Seq<Event>) -> nat
    decreases e.len(),
{
    if e.len() == 0 {
        0
    } else {
        svw(e.drop_last()) + match e.last() {
            Event::Start(_, a) => crate::nsptab::avsz(a, a.len() as int),
            _ => 0nat,
        }
    }
}

/// The output's attribute weight is within the namespace stages' weight of its events.
pub proof fn lemma_svw_vsz(e: Seq<Event>, i: int)
    requires
        0 <= i <= e.len(),
    ensures
        svw(e.subrange(0, i)) <= crate::nsptab::vsz(e, i),
    decreases i,
{
    if i > 0 {
        lemma_svw_vsz(e, i - 1);
        assert(e.subrange(0, i).drop_last() =~= e.subrange(0, i - 1));
        assert(e.subrange(0, i).last() == e[i - 1]);
    }
}

/// One more event adds its attributes' weight, if it is a start.
pub proof fn lemma_svw_push(e: Seq<Event>, x: Event)
    ensures
        svw(e.push(x)) == svw(e) + match x {
            Event::Start(_, a) => crate::nsptab::avsz(a, a.len() as int),
            _ => 0nat,
        },
{
    assert(e.push(x).drop_last() =~= e);
}

/// Merging one more node joins it after the merged nodes before it.
proof fn lemma_mt_push(acc: Seq<RawNode>, x: RawNode)
    ensures
        merge_text(acc.push(x)) == mt_join(merge_text(acc), merge_text(seq![x])),
{
    pruvo_spec::interp::content::lemma_mt_append(acc, seq![x]);
    assert(acc + seq![x] =~= acc.push(x));
}

/// The events of a buffer with one more event.
proof fn lemma_evs_push(out: Seq<EventX>, e: EventX)
    ensures
        evs(out.push(e)) == evs(out).push(ev_view(e)),
{
    assert(evs(out.push(e)) =~= evs(out).push(ev_view(e)));
}

/// **One more text node, `src[a..b]`**: extending the text event before it when the run ends in
/// text, a new text event otherwise, nothing when it is empty. At most `2 * (b - a) + 20` steps: per
/// character, a loop step and the copy's growth, and the 16 spare places a new text event is
/// allocated with, so that the text and references merged into it rarely grow it again.
pub fn emit_text(out: &mut Vec<EventX>, src: &[u32], a: usize, b: usize, pl: usize, Ghost(pre): Ghost<Seq<Event>>, Ghost(acc): Ghost<Seq<RawNode>>) -> (r: Ghost<nat>)
    requires
        a <= b <= src@.len(),
        run_ok(old(out)@, pre, acc),
        pl == pre.len(),
    ensures
        run_ok(final(out)@, pre, acc.push(RawNode::Text(src@.subrange(a as int, b as int)))),
        r@ <= 2 * (b - a) + 20,
        svw(evs(final(out)@)) == svw(evs(old(out)@)),
{
    let ghost s = src@.subrange(a as int, b as int);
    let ghost x = RawNode::Text(s);
    let ghost m = merge_text(acc);
    proof {
        lemma_mt_push(acc, x);
        pruvo_spec::interp::build::lemma_mt_one(x);
    }
    if a == b {
        proof {
            assert(s.len() == 0);
            assert(merge_text(seq![x]) == Seq::<RawNode>::empty());
            assert(mt_join(m, Seq::<RawNode>::empty()) == m);
        }
        return Ghost(1);
    }
    let ghost o0 = out@;
    proof {
        assert(merge_text(seq![x]) == seq![x]);
    }
    let n = out.len();
    let last_text = if n > pl {
        matches!(&out[n - 1], EventX::Text(_))
    } else {
        false
    };
    if last_text {
        proof {
            assert(evs(o0).len() == pre.len() + ser_list(m).len());
            assert(ser_list(m).len() > 0);
            assert(evs(o0)[n - 1] == ev_view(o0[n - 1]));
            assert(evs(o0)[n - 1] == ser_list(m)[ser_list(m).len() - 1]);
            pruvo_spec::interp::build::lemma_ser_last(m);
        }
        let ev = out.pop();
        let mut v = match ev {
            Some(EventX::Text(v)) => v,
            _ => Vec::new(),
        };
        let ghost v0 = v@;
        proof {
            assert(v0 == m[m.len() - 1]->Text_0);
        }
        // Room for the characters added: the pushes below never grow it.
        v.reserve(b - a);
        let mut q = a;
        while q < b
            invariant
                a <= q <= b <= src@.len(),
                v@ == v0 + src@.subrange(a as int, q as int),
            decreases b - q,
        {
            v.push(src[q]);
            proof {
                assert(src@.subrange(a as int, q + 1) == src@.subrange(a as int, q as int).push(src@[q as int]));
            }
            q += 1;
        }
        let ghost o1 = out@;
        out.push(EventX::Text(v));
        proof {
            lemma_evs_push(o1, EventX::Text(v));
            assert(o0 =~= o1.push(o0[n - 1]));
            lemma_evs_push(o1, o0[n - 1]);
            lemma_svw_push(evs(o1), ev_view(o0[n - 1]));
            lemma_svw_push(evs(o1), ev_view(EventX::Text(v)));
            let ml = m.subrange(0, m.len() - 1);
            let y = RawNode::Text(v0 + s);
            assert(mt_join(m, seq![x]) == ml + seq![y]);
            pruvo_spec::interp::build::lemma_ser_append(ml, seq![y]);
            pruvo_spec::interp::build::lemma_ser_one(y);
            assert(evs(o1) =~= evs(o0).subrange(0, n - 1));
            assert(evs(o0).subrange(0, n - 1) =~= pre + ser_list(m).subrange(0, ser_list(m).len() - 1));
            assert(evs(out@) =~= pre + ser_list(ml + seq![y]));
        }
        Ghost((2 * (b - a) + 4) as nat)
    } else {
        // Room for the text and references that may merge into this run (decision 0018,
        // section 5: the 16 spare places are charged).
        let spare = if b - a <= usize::MAX - 16 {
            b - a + 16
        } else {
            b - a
        };
        let mut v: Vec<u32> = Vec::with_capacity(spare);
        let mut q = a;
        while q < b
            invariant
                a <= q <= b <= src@.len(),
                v@ == src@.subrange(a as int, q as int),
            decreases b - q,
        {
            v.push(src[q]);
            proof {
                assert(src@.subrange(a as int, q + 1) == src@.subrange(a as int, q as int).push(src@[q as int]));
            }
            q += 1;
        }
        out.push(EventX::Text(v));
        proof {
            lemma_evs_push(o0, EventX::Text(v));
            lemma_svw_push(evs(o0), ev_view(EventX::Text(v)));
            if ser_list(m).len() > 0 {
                pruvo_spec::interp::build::lemma_ser_last(m);
                assert(evs(o0)[n - 1] == ev_view(o0[n - 1]));
                assert(evs(o0)[n - 1] == ser_list(m)[ser_list(m).len() - 1]);
            } else if m.len() > 0 {
                pruvo_spec::interp::build::lemma_ser_first(m);
                pruvo_spec::interp::build::lemma_ser_node_ends(m[0]);
            }
            assert(mt_join(m, seq![x]) == m + seq![x]);
            pruvo_spec::interp::build::lemma_ser_append(m, seq![x]);
            pruvo_spec::interp::build::lemma_ser_one(x);
            assert(evs(out@) =~= pre + ser_list(m + seq![x]));
        }
        Ghost((2 * (b - a) + 20) as nat)
    }
}

/// **One more node that is no text**, whose one event is `e`.
pub fn emit_leaf(out: &mut Vec<EventX>, e: EventX, Ghost(pre): Ghost<Seq<Event>>, Ghost(acc): Ghost<Seq<RawNode>>, Ghost(x): Ghost<RawNode>)
    requires
        run_ok(old(out)@, pre, acc),
        !(x is Text),
        ser_node(x) == seq![ev_view(e)],
    ensures
        run_ok(final(out)@, pre, acc.push(x)),
        svw(evs(final(out)@)) == svw(evs(old(out)@)),
{
    let ghost o0 = out@;
    let ghost m = merge_text(acc);
    proof {
        lemma_mt_push(acc, x);
        pruvo_spec::interp::build::lemma_mt_one(x);
        assert(mt_join(m, seq![x]) == m + seq![x]);
        pruvo_spec::interp::build::lemma_ser_append(m, seq![x]);
        pruvo_spec::interp::build::lemma_ser_one(x);
    }
    out.push(e);
    proof {
        lemma_evs_push(o0, e);
        lemma_svw_push(evs(o0), ev_view(e));
        if let RawNode::Element(el) = x {
            pruvo_spec::interp::build::lemma_ser_element(el);
            assert(ser_node(x).len() >= 2);
        }
        assert(!(ev_view(e) is Start));
        assert(evs(out@) =~= pre + ser_list(m + seq![x]));
    }
}

/// **An element's start**: its start event, after which its content's run begins.
pub fn open_element(out: &mut Vec<EventX>, name: Vec<u32>, atts: Vec<AttX>, Ghost(pre): Ghost<Seq<Event>>, Ghost(acc): Ghost<Seq<RawNode>>)
    requires
        run_ok(old(out)@, pre, acc),
    ensures
        run_ok(
            final(out)@,
            pre + ser_list(merge_text(acc)) + seq![Event::Start(name@, pruvo_spec::interp::attrs::attxs(atts@))],
            Seq::empty(),
        ),
        svw(evs(final(out)@)) == svw(evs(old(out)@)) + crate::nsptab::avsz(
            pruvo_spec::interp::attrs::attxs(atts@),
            atts@.len() as int,
        ),
{
    let ghost o0 = out@;
    let ghost ev = EventX::Start(name, atts);
    out.push(EventX::Start(name, atts));
    proof {
        lemma_evs_push(o0, ev);
        lemma_svw_push(evs(o0), ev_view(ev));
        assert(merge_text(Seq::<RawNode>::empty()) == Seq::<RawNode>::empty());
        assert(ser_list(Seq::<RawNode>::empty()) == Seq::<Event>::empty());
        assert(evs(out@) =~= pre + ser_list(merge_text(acc)) + seq![Event::Start(name@, pruvo_spec::interp::attrs::attxs(atts@))]
            + ser_list(merge_text(Seq::<RawNode>::empty())));
    }
}

/// **An element's end**: its end event, after which the outer run holds the element node.
pub fn close_element(
    out: &mut Vec<EventX>,
    Ghost(pre): Ghost<Seq<Event>>,
    Ghost(acc): Ghost<Seq<RawNode>>,
    Ghost(name): Ghost<Seq<u32>>,
    Ghost(ats): Ghost<Seq<pruvo_spec::tree::RawAttribute>>,
    Ghost(inner): Ghost<Seq<RawNode>>,
)
    requires
        run_ok(old(out)@, pre + ser_list(merge_text(acc)) + seq![Event::Start(name, ats)], inner),
    ensures
        run_ok(final(out)@, pre, acc.push(RawNode::Element(RawElement { name, attributes: ats, children: merge_text(inner) }))),
        svw(evs(final(out)@)) == svw(evs(old(out)@)),
{
    let ghost o0 = out@;
    let ghost e = RawElement { name, attributes: ats, children: merge_text(inner) };
    let ghost x = RawNode::Element(e);
    let ghost m = merge_text(acc);
    out.push(EventX::End);
    proof {
        lemma_evs_push(o0, EventX::End);
        lemma_svw_push(evs(o0), ev_view(EventX::End));
        lemma_mt_push(acc, x);
        pruvo_spec::interp::build::lemma_mt_one(x);
        assert(mt_join(m, seq![x]) == m + seq![x]);
        pruvo_spec::interp::build::lemma_ser_append(m, seq![x]);
        pruvo_spec::interp::build::lemma_ser_one(x);
        pruvo_spec::interp::build::lemma_ser_element(e);
        assert(evs(out@) =~= pre + ser_list(m + seq![x]));
    }
}

} // verus!
