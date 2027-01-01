//! What the operations of [`crate::builder`] do to the shape and the size of the tree: the nodes stay a
//! tree, and each operation makes it larger by no more than what it writes, or what is in the list of
//! active formatting elements.

#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::foreign_names::adjusted;
#[cfg(verus_only)]
use crate::interp::grown_copies::*;
#[cfg(verus_only)]
use crate::interp::lengths::*;
#[cfg(verus_only)]
use crate::interp::shape::*;
#[cfg(verus_only)]
use crate::interp::sizes::*;
#[cfg(verus_only)]
use crate::interp::tags::*;
#[cfg(verus_only)]
use crate::tokenizer::*;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use crate::tree_errors::Kind;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// The name is none that the proofs need to tell from a formatting element's.
pub open spec fn unlike(name: Seq<u32>) -> bool {
    name != str("body") && name != str("option") && name != str("select")
}

/// An entry of the list of active formatting elements is a marker or an ordinary element.
pub open spec fn entry_fine(n: Nodes, x: Entry) -> bool {
    x matches Entry::Element(id) ==> (n.element(id) matches Some(e) && e.namespace == Namespace::Html
        && class(e.name) is Other && unlike(e.name) && e.content is None)
}

pub open spec fn entries_fine(n: Nodes, s: Seq<Entry>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> entry_fine(n, #[trigger] s[i])
}

pub open spec fn entry_size(n: Nodes, x: Entry) -> nat {
    match x {
        Entry::Marker => 0,
        Entry::Element(id) => size_at(n.at, id),
    }
}

/// The sizes of the elements in the list of active formatting elements together.
pub open spec fn listed(n: Nodes, s: Seq<Entry>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        listed(n, s.drop_last()) + entry_size(n, s.last())
    }
}

/// The depth of what goes into the element `id`: for a template, that of its contents.
pub open spec fn top(n: Nodes, d: Seq<nat>, id: nat) -> nat {
    match n.element(id) {
        Some(Element { content: Some(c), .. }) => d[c as int],
        _ => d[id as int],
    }
}

pub open spec fn opened(n: Nodes, open: Seq<nat>) -> bool {
    forall|i: int| 0 <= i < open.len() ==> n.element(#[trigger] open[i]) is Some
}

/// The stack of open elements goes down: each is deeper than what goes into those before it.
pub open spec fn ordered(n: Nodes, d: Seq<nat>, open: Seq<nat>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < open.len() ==> top(n, d, #[trigger] open[i]) < d[#[trigger] open[j] as int]
}

/// A template that patches the tree puts nodes where it can, above everything in its own contents, which stay
/// empty. So its insertion target is less deep than what is open inside the template.
pub open spec fn patch_fine(n: Nodes, d: Seq<nat>, x: Patch) -> bool {
    &&& holder(n, x.target)
    &&& n.element(x.template) matches Some(e) && e.content matches Some(c) && d[x.target as int] < d[c as int]
}

pub open spec fn patches_fine(n: Nodes, d: Seq<nat>, p: Seq<Patch>) -> bool {
    forall|i: int| 0 <= i < p.len() ==> patch_fine(n, d, #[trigger] p[i])
}

/// What holds of the tree, with the depths `d`.
pub open spec fn tree_with(n: Nodes, open: Seq<nat>, f: Seq<Entry>, p: Seq<Patch>, d: Seq<nat>) -> bool {
    &&& linked(n)
    &&& sized(n)
    &&& depths(n, d)
    &&& opened(n, open)
    &&& ordered(n, d, open)
    &&& entries_fine(n, f)
    &&& patches_fine(n, d, p)
}

/// What holds of the tree, whatever the parser does.
#[verifier::opaque]
pub open spec fn treed(n: Nodes, open: Seq<nat>, f: Seq<Entry>, p: Seq<Patch>) -> bool {
    exists|d: Seq<nat>| #[trigger] tree_with(n, open, f, p, d)
}

/// `c` comes after `b`. Its nodes are still a tree, larger by at most `s` and what was copied, and its list of
/// active formatting elements is larger by at most `l`. A builder that is broken stays broken, and `whole` shows
/// that none ever is.
pub open spec fn widened(b: Builder, c: Builder, s: nat, l: nat) -> bool {
    &&& b.broken ==> c.broken
    &&& !c.broken && treed(b.nodes, b.open, b.formatting, b.patches) ==> {
        &&& treed(c.nodes, c.open, c.formatting, c.patches)
        &&& c.nodes.size + b.selects.copied <= b.nodes.size + c.selects.copied + s
        &&& b.selects.copied <= c.selects.copied
        &&& paid(b.nodes, b.selects.copied) ==> paid(c.nodes, c.selects.copied)
        &&& listed(c.nodes, c.formatting) <= listed(b.nodes, b.formatting) + l
    }
}

/// The same for an operation that the modes are made of, which leaves alone whether the token is to be
/// processed again.
pub open spec fn step(b: Builder, c: Builder, s: nat, l: nat) -> bool {
    &&& widened(b, c, s, l)
    &&& c.again == b.again
}

/// The elements of `n` are in `m`, unchanged.
pub open spec fn has_all(n: Nodes, m: Nodes) -> bool {
    &&& n.at.len() <= m.at.len()
    &&& forall|id: nat| #[trigger] n.element(id) is Some ==> m.element(id) == n.element(id)
}

pub proof fn lemma_size_at(n: Nodes, m: Nodes, id: nat)
    requires
        n.element(id) is Some,
        m.element(id) == n.element(id),
    ensures
        size_at(m.at, id) == size_at(n.at, id),
{
}

pub proof fn lemma_listed_same(n: Nodes, m: Nodes, s: Seq<Entry>)
    requires
        entries_fine(n, s),
        forall|x: nat| entry_fine(n, Entry::Element(x)) ==> #[trigger] m.element(x) == n.element(x),
    ensures
        entries_fine(m, s),
        listed(m, s) == listed(n, s),
    decreases s.len(),
{
    assert forall|i: int| 0 <= i < s.len() implies entry_fine(m, #[trigger] s[i]) by {
        assert(entry_fine(n, s[i]));
    }
    if s.len() > 0 {
        assert(entry_fine(n, s[s.len() - 1]));
        assert forall|i: int| 0 <= i < s.drop_last().len() implies entry_fine(n, #[trigger] s.drop_last()[i]) by {
            assert(entry_fine(n, s[i]));
        }
        lemma_listed_same(n, m, s.drop_last());
        if let Entry::Element(id) = s.last() {
            lemma_size_at(n, m, id);
        }
    }
}

pub proof fn lemma_listed_push(n: Nodes, s: Seq<Entry>, x: Entry)
    ensures
        listed(n, s.push(x)) == listed(n, s) + entry_size(n, x),
{
    assert(s.push(x).drop_last() =~= s);
}

pub proof fn lemma_listed_update(n: Nodes, s: Seq<Entry>, i: int, x: Entry)
    requires
        0 <= i < s.len(),
    ensures
        listed(n, s.update(i, x)) + entry_size(n, s[i]) == listed(n, s) + entry_size(n, x),
        entry_size(n, s[i]) <= listed(n, s),
    decreases s.len(),
{
    let t = s.update(i, x);
    if i == s.len() - 1 {
        assert(t.drop_last() =~= s.drop_last());
    } else {
        assert(t.drop_last() =~= s.drop_last().update(i, x));
        lemma_listed_update(n, s.drop_last(), i, x);
    }
}

pub proof fn lemma_listed_remove(n: Nodes, s: Seq<Entry>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        listed(n, s.remove(i)) + entry_size(n, s[i]) == listed(n, s),
    decreases s.len(),
{
    let t = s.remove(i);
    if i == s.len() - 1 {
        assert(t =~= s.drop_last());
    } else {
        assert(t.drop_last() =~= s.drop_last().remove(i));
        assert(t.last() == s.last());
        lemma_listed_remove(n, s.drop_last(), i);
    }
}

pub proof fn lemma_listed_insert(n: Nodes, s: Seq<Entry>, i: int, x: Entry)
    requires
        0 <= i <= s.len(),
    ensures
        listed(n, s.insert(i, x)) == listed(n, s) + entry_size(n, x),
{
    assert(s.insert(i, x).remove(i) =~= s);
    lemma_listed_remove(n, s.insert(i, x), i);
}

/// The first `k` entries.
pub proof fn lemma_listed_prefix(n: Nodes, s: Seq<Entry>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        listed(n, s.subrange(0, k)) <= listed(n, s),
    decreases s.len(),
{
    if k < s.len() {
        assert(s.drop_last().subrange(0, k) =~= s.subrange(0, k));
        lemma_listed_prefix(n, s.drop_last(), k);
    } else {
        assert(s.subrange(0, k) =~= s);
    }
}

/// A stack with some of the elements.
pub open spec fn part(s: Seq<nat>, t: Seq<nat>, f: spec_fn(int) -> int) -> bool {
    &&& forall|i: int| 0 <= i < t.len() ==> 0 <= #[trigger] f(i) < s.len() && t[i] == s[f(i)]
    &&& forall|i: int, j: int| 0 <= i < j < t.len() ==> #[trigger] f(i) < #[trigger] f(j)
}

pub proof fn lemma_part_with(n: Nodes, s: Seq<nat>, t: Seq<nat>, e: Seq<Entry>, p: Seq<Patch>, f: spec_fn(int) -> int, d: Seq<nat>)
    requires
        part(s, t, f),
        tree_with(n, s, e, p, d),
    ensures
        tree_with(n, t, e, p, d),
{
    assert forall|i: int| 0 <= i < t.len() implies n.element(#[trigger] t[i]) is Some by {
        assert(t[i] == s[f(i)]);
    }
    assert forall|i: int, j: int| 0 <= i < j < t.len() implies top(n, d, #[trigger] t[i]) < d[#[trigger] t[j] as int] by {
        assert(f(i) < f(j));
        assert(t[i] == s[f(i)] && t[j] == s[f(j)]);
    }
}

pub proof fn lemma_part(n: Nodes, s: Seq<nat>, t: Seq<nat>, e: Seq<Entry>, p: Seq<Patch>, f: spec_fn(int) -> int)
    requires
        part(s, t, f),
        treed(n, s, e, p),
    ensures
        treed(n, t, e, p),
{
    reveal(treed);
    let d = choose|d: Seq<nat>| #[trigger] tree_with(n, s, e, p, d);
    lemma_part_with(n, s, t, e, p, f, d);
}

// What only sets flags.

pub broadcast proof fn step_fail(b: Builder)
    ensures
        step(b, #[trigger] b.fail(), 0, 0),
{
}

pub broadcast proof fn step_switch(b: Builder, m: Mode)
    ensures
        step(b, #[trigger] b.switch(m), 0, 0),
{
}

pub broadcast proof fn step_switch_for_now(b: Builder, m: Mode)
    ensures
        step(b, #[trigger] b.switch_for_now(m), 0, 0),
{
}

pub broadcast proof fn step_switch_tokenizer(b: Builder, s: State)
    ensures
        step(b, #[trigger] b.switch_tokenizer(s), 0, 0),
{
}

pub broadcast proof fn step_reprocess(b: Builder, t: Token)
    ensures
        widened(b, #[trigger] b.reprocess(t), 0, 0),
        b.reprocess(t).again == Some(t),
{
}

pub broadcast proof fn step_stop(b: Builder)
    ensures
        step(b, #[trigger] b.stop(), 0, 0),
{
}

pub broadcast proof fn step_frameset_not_ok(b: Builder)
    ensures
        step(b, #[trigger] b.frameset_not_ok(), 0, 0),
{
}

pub broadcast proof fn step_acknowledge(b: Builder)
    ensures
        step(b, #[trigger] b.acknowledge(), 0, 0),
{
}

pub broadcast proof fn step_error(b: Builder, kind: Kind)
    ensures
        step(b, #[trigger] b.error(kind), 0, 0),
{
}

pub broadcast proof fn step_error_if(b: Builder, wrong: bool, kind: Kind)
    ensures
        step(b, #[trigger] b.error_if(wrong, kind), 0, 0),
{
}

pub broadcast proof fn step_unexpected(b: Builder, t: Token)
    ensures
        step(b, #[trigger] b.unexpected(t), 0, 0),
{
}

pub broadcast proof fn step_unexpected_in_foreign(b: Builder, t: Token)
    ensures
        step(b, #[trigger] b.unexpected_in_foreign(t), 0, 0),
{
}

pub broadcast proof fn step_push_template_mode(b: Builder, m: Mode)
    ensures
        step(b, #[trigger] b.push_template_mode(m), 0, 0),
{
}

pub broadcast proof fn step_pop_template_mode(b: Builder)
    ensures
        step(b, #[trigger] b.pop_template_mode(), 0, 0),
{
}

pub broadcast proof fn step_expect_current(b: Builder, set: Seq<Seq<u32>>)
    ensures
        step(b, #[trigger] b.expect_current(set), 0, 0),
{
}

// What only pops.

/// Copying, as a step.
pub proof fn lemma_spread_step(b: Builder, c: Builder)
    requires
        crate::interp::copies::quiet(b, c),
        spread(b, c),
    ensures
        step(b, c, 0, 0),
{
    if is_treed(b) {
        lemma_spreads(b.nodes, c.nodes, b.open, b.formatting, b.patches);
    }
}

pub proof fn lemma_finish_step(b: Builder, id: nat)
    ensures
        step(b, b.finish(id), 0, 0),
        b.finish(id) == (Builder { nodes: b.finish(id).nodes, selects: b.finish(id).selects, ..b }),
{
    crate::interp::copies::lemma_finish(b, id);
    lemma_finish_spread(b, id);
    lemma_spread_step(b, b.finish(id));
}

pub broadcast proof fn step_pop(b: Builder)
    ensures
        step(b, #[trigger] b.pop(), 0, 0),
        b.open.len() > 0 ==> b.pop() == (Builder {
            open: b.open.drop_last(),
            nodes: b.pop().nodes,
            selects: b.pop().selects,
            ..b
        }),
{
    if b.open.len() > 0 {
        if treed(b.nodes, b.open, b.formatting, b.patches) {
            lemma_part(b.nodes, b.open, b.open.drop_last(), b.formatting, b.patches, |i: int| i);
        }
        lemma_finish_step(Builder { open: b.open.drop_last(), ..b }, b.open.last());
    }
}

pub broadcast proof fn step_pop_the(b: Builder, name: &'static str)
    ensures
        step(b, #[trigger] b.pop_the(name), 0, 0),
{
    step_pop(b);
}

pub broadcast proof fn step_close(b: Builder, id: nat)
    ensures
        step(b, #[trigger] b.close(id), 0, 0),
{
    crate::interp::stack::lemma_open_at(b.open, b.open.len(), id);
    if let Some(k) = open_at(b.open, b.open.len(), id) {
        if treed(b.nodes, b.open, b.formatting, b.patches) {
            lemma_part(
                b.nodes,
                b.open,
                b.open.remove(k as int),
                b.formatting,
                b.patches,
                |i: int|
                    if i < k {
                        i
                    } else {
                        i + 1
                    },
            );
        }
        lemma_finish_step(Builder { open: b.open.remove(k as int), ..b }, id);
    }
}

pub broadcast proof fn step_pop_until(b: Builder, set: Seq<Seq<u32>>)
    ensures
        step(b, #[trigger] b.pop_until(set), 0, 0),
    decreases b.open.len(),
{
    if b.open.len() > 0 {
        step_pop(b);
        if !b.current_is(set) {
            step_pop_until(b.pop(), set);
        }
    }
}

pub broadcast proof fn step_pop_to(b: Builder, n: nat)
    ensures
        step(b, #[trigger] b.pop_to(n), 0, 0),
    decreases b.open.len(),
{
    if n < b.open.len() {
        step_pop(b);
        step_pop_to(b.pop(), n);
    }
}

pub broadcast proof fn step_clear_back_to(b: Builder, set: Seq<Seq<u32>>)
    ensures
        step(b, #[trigger] b.clear_back_to(set), 0, 0),
    decreases b.open.len(),
{
    if b.open.len() > 0 && !b.current_is(set) {
        step_pop(b);
        step_clear_back_to(b.pop(), set);
    }
}

pub broadcast proof fn step_pop_while(b: Builder, set: Seq<Seq<u32>>, except: Seq<Seq<u32>>)
    ensures
        step(b, #[trigger] b.pop_while(set, except), 0, 0),
    decreases b.open.len(),
{
    if b.open.len() > 0 && b.current_is(set) && !b.current_is(except) {
        step_pop(b);
        step_pop_while(b.pop(), set, except);
    }
}

pub broadcast proof fn step_implied(b: Builder, except: Seq<Seq<u32>>)
    ensures
        step(b, #[trigger] b.implied_end_tags(except), 0, 0),
{
    step_pop_while(b, implied(), except);
}

pub broadcast proof fn step_close_element(b: Builder, set: Seq<Seq<u32>>, except: Seq<Seq<u32>>)
    ensures
        step(b, #[trigger] b.close_element(set, except), 0, 0),
{
    step_implied(b, except);
    step_pop_until(b.implied_end_tags(except).expect_current(set), set);
}

pub broadcast proof fn step_close_p_in_scope(b: Builder)
    ensures
        step(b, #[trigger] b.close_p_in_scope(), 0, 0),
{
    step_close_element(b, names(seq!["p"]), names(seq!["p"]));
}

pub broadcast proof fn step_close_p(b: Builder)
    ensures
        step(b, #[trigger] b.close_p(), 0, 0),
{
    step_close_element(b, names(seq!["p"]), names(seq!["p"]));
}

proof fn lemma_reset(b: Builder, n: nat)
    ensures
        step(b, b.reset_from(n), 0, 0),
        b.reset_from(n) == (Builder { mode: b.reset_from(n).mode, broken: b.reset_from(n).broken, ..b }),
    decreases n,
{
    if n > 0 && n <= b.open.len() {
        lemma_reset(b, (n - 1) as nat);
    }
}

pub broadcast proof fn step_reset_mode(b: Builder)
    ensures
        step(b, #[trigger] b.reset_mode(), 0, 0),
{
    lemma_reset(b, b.open.len());
}

// The list of active formatting elements.

pub proof fn lemma_list(n: Nodes, open: Seq<nat>, s: Seq<Entry>, t: Seq<Entry>, p: Seq<Patch>)
    requires
        treed(n, open, s, p),
        entries_fine(n, t),
    ensures
        treed(n, open, t, p),
{
    reveal(treed);
    let d = choose|d: Seq<nat>| #[trigger] tree_with(n, open, s, p, d);
    assert(tree_with(n, open, t, p, d));
}

pub proof fn lemma_treed(n: Nodes, open: Seq<nat>, s: Seq<Entry>, p: Seq<Patch>)
    requires
        treed(n, open, s, p),
    ensures
        entries_fine(n, s),
        opened(n, open),
        linked(n),
        sized(n),
        forall|i: int| 0 <= i < p.len() ==> holder(n, (#[trigger] p[i]).target),
{
    reveal(treed);
    let d = choose|d: Seq<nat>| #[trigger] tree_with(n, open, s, p, d);
    assert forall|i: int| 0 <= i < p.len() implies holder(n, (#[trigger] p[i]).target) by {
        assert(patch_fine(n, d, p[i]));
    }
}

pub broadcast proof fn step_insert_marker(b: Builder)
    ensures
        step(b, #[trigger] b.insert_marker(), 0, 0),
{
    if treed(b.nodes, b.open, b.formatting, b.patches) {
        lemma_treed(b.nodes, b.open, b.formatting, b.patches);
        lemma_list(b.nodes, b.open, b.formatting, b.formatting.push(Entry::Marker), b.patches);
        lemma_listed_push(b.nodes, b.formatting, Entry::Marker);
    }
}

pub broadcast proof fn step_clear_formatting(b: Builder)
    ensures
        step(b, #[trigger] b.clear_formatting(), 0, 0),
    decreases b.formatting.len(),
{
    if b.formatting.len() > 0 {
        let c = Builder { formatting: b.formatting.drop_last(), ..b };
        if treed(b.nodes, b.open, b.formatting, b.patches) {
            lemma_treed(b.nodes, b.open, b.formatting, b.patches);
            lemma_list(b.nodes, b.open, b.formatting, c.formatting, b.patches);
        }
        if !(b.formatting.last() is Marker) {
            step_clear_formatting(c);
        }
    }
}

pub broadcast proof fn step_forget(b: Builder, id: nat)
    ensures
        step(b, #[trigger] b.forget(id), 0, 0),
{
    crate::interp::stack::lemma_entry_of(b.formatting, b.formatting.len(), id);
    if let Some(k) = entry_of(b.formatting, b.formatting.len(), id) {
        if treed(b.nodes, b.open, b.formatting, b.patches) {
            lemma_treed(b.nodes, b.open, b.formatting, b.patches);
            lemma_list(b.nodes, b.open, b.formatting, b.formatting.remove(k as int), b.patches);
            lemma_listed_remove(b.nodes, b.formatting, k as int);
        }
    }
}

proof fn lemma_same_entries(b: Builder, n: nat, e: Element)
    requires
        n <= b.formatting.len(),
    ensures
        forall|i: int| 0 <= i < b.same_entries(n, e).len() ==> #[trigger] b.same_entries(n, e)[i] < n,
    decreases n,
{
    if n > 0 {
        lemma_same_entries(b, (n - 1) as nat, e);
        let t = b.same_entries((n - 1) as nat, e);
        assert forall|i: int| 0 <= i < b.same_entries(n, e).len() implies #[trigger] b.same_entries(n, e)[i] < n by {
            if i < t.len() {
                assert(t[i] < n - 1);
            }
        }
    }
}

/// The current node is an ordinary element, of at most the size `s`.
pub open spec fn last_plain(b: Builder, s: nat) -> bool {
    b.open.len() > 0 && entry_fine(b.nodes, Entry::Element(b.open.last())) && size_at(b.nodes.at, b.open.last())
        <= s
}

pub proof fn lemma_push_formatting(b: Builder, s: nat)
    requires
        !b.broken ==> last_plain(b, s),
    ensures
        step(b, b.push_formatting(), 0, s),
{
    if !b.broken && treed(b.nodes, b.open, b.formatting, b.patches) {
        lemma_treed(b.nodes, b.open, b.formatting, b.patches);
        let id = b.open.last();
        let e = b.nodes.element(id)->Some_0;
        let same = b.same_entries(b.formatting.len(), e);
        lemma_same_entries(b, b.formatting.len(), e);
        let f = if same.len() >= 3 {
            assert(same[0] < b.formatting.len());
            lemma_listed_remove(b.nodes, b.formatting, same[0] as int);
            b.formatting.remove(same[0] as int)
        } else {
            b.formatting
        };
        lemma_listed_push(b.nodes, f, Entry::Element(id));
        assert(entries_fine(b.nodes, f.push(Entry::Element(id))));
        lemma_list(b.nodes, b.open, b.formatting, f.push(Entry::Element(id)), b.patches);
    }
}

// New nodes.

/// A larger depth than any in `d`.
pub open spec fn deepest(d: Seq<nat>) -> nat
    decreases d.len(),
{
    if d.len() == 0 {
        0
    } else if d.last() >= deepest(d.drop_last()) {
        d.last() + 1
    } else {
        deepest(d.drop_last())
    }
}

pub proof fn lemma_deepest(d: Seq<nat>)
    ensures
        forall|i: int| 0 <= i < d.len() ==> #[trigger] d[i] < deepest(d),
    decreases d.len(),
{
    if d.len() > 0 {
        lemma_deepest(d.drop_last());
        assert forall|i: int| 0 <= i < d.len() implies #[trigger] d[i] < deepest(d) by {
            if i < d.len() - 1 {
                assert(d.drop_last()[i] == d[i]);
            }
        }
    }
}

/// Nodes with more at the end, the old ones as they were but for the text and the children.
pub open spec fn longer(n: Nodes, m: Nodes) -> bool {
    &&& n.at.len() <= m.at.len()
    &&& has_all(n, m)
    &&& forall|i: int| 0 <= i < n.at.len() ==> #[trigger] m.up(i as nat) == n.up(i as nat)
}

/// Depths for the new nodes, each larger than all before.
pub open spec fn deeper(d: Seq<nat>, n: nat) -> Seq<nat>
    decreases n,
{
    if n == 0 {
        d
    } else {
        deeper(d, (n - 1) as nat).push(deepest(deeper(d, (n - 1) as nat)))
    }
}

pub proof fn lemma_deeper(d: Seq<nat>, n: nat)
    ensures
        deeper(d, n).len() == d.len() + n,
        forall|i: int| 0 <= i < d.len() ==> #[trigger] deeper(d, n)[i] == d[i],
        forall|i: int, j: int| 0 <= i < j && d.len() <= j < d.len() + n ==> #[trigger] deeper(d, n)[i] < #[trigger] deeper(d, n)[j],
    decreases n,
{
    if n > 0 {
        lemma_deeper(d, (n - 1) as nat);
        lemma_deepest(deeper(d, (n - 1) as nat));
    }
}

/// `q` is `p`, perhaps with one more, for the new template `id`.
pub open spec fn one_more(n: Nodes, m: Nodes, p: Seq<Patch>, q: Seq<Patch>, id: nat) -> bool {
    q == p || {
        &&& q.len() == p.len() + 1
        &&& q.drop_last() == p
        &&& q.last().template == id
        &&& holder(m, q.last().target)
        &&& q.last().target < n.at.len() <= id
        &&& m.element(id) matches Some(e) && e.content matches Some(c) && n.at.len() <= c < m.at.len()
    }
}

/// `e` gives the nodes that `d` has the same depths.
pub open spec fn more_depths(d: Seq<nat>, e: Seq<nat>) -> bool {
    &&& d.len() <= e.len()
    &&& forall|i: int| 0 <= i < d.len() ==> #[trigger] e[i] == d[i]
}

/// New nodes, each under an earlier one, or under none: the old ones keep their depths `d`.
pub proof fn lemma_longer_with(n: Nodes, m: Nodes, open: Seq<nat>, f: Seq<Entry>, p: Seq<Patch>, d: Seq<nat>) -> (e: Seq<nat>)
    requires
        tree_with(n, open, f, p, d),
        forall|x: nat| holder(n, x) ==> #[trigger] holder(m, x),
        linked(m),
        sized(m),
        longer(n, m),
        forall|i: int| n.at.len() <= i < m.at.len() ==> (#[trigger] m.up(i as nat) matches Some(p) ==> p < i),
    ensures
        tree_with(m, open, f, p, e),
        more_depths(d, e),
        listed(m, f) == listed(n, f),
{
    let e = deeper(d, (m.at.len() - n.at.len()) as nat);
    lemma_deeper(d, (m.at.len() - n.at.len()) as nat);
    lemma_listed_same(n, m, f);
    assert forall|i: int| 0 <= i < m.at.len() implies #[trigger] under(m, e, i) by {
        if i < n.at.len() {
            assert(under(n, d, i));
            assert(m.up(i as nat) == n.up(i as nat));
        } else if let Some(p) = m.up(i as nat) {
            assert(e[p as int] < e[i]);
        }
    }
    assert forall|i: int| 0 <= i < open.len() implies top(m, e, #[trigger] open[i]) == top(n, d, open[i]) && open[i] < n.at.len() by {
        assert(n.element(open[i]) is Some);
        assert(node_ok(n, open[i] as int));
    }
    assert forall|i: int| 0 <= i < p.len() implies patch_fine(m, e, #[trigger] p[i]) by {
        let x = p[i];
        assert(patch_fine(n, d, x));
        assert(m.element(x.template) == n.element(x.template));
        assert(node_ok(n, x.template as int));
        assert(holder(n, x.target));
    }
    e
}

/// New nodes, each under an earlier one, or under none.
pub proof fn lemma_longer(n: Nodes, m: Nodes, open: Seq<nat>, f: Seq<Entry>, p: Seq<Patch>, q: Seq<Patch>, id: nat)
    requires
        treed(n, open, f, p),
        one_more(n, m, p, q, id),
        forall|x: nat| holder(n, x) ==> #[trigger] holder(m, x),
        linked(m),
        sized(m),
        longer(n, m),
        forall|i: int| n.at.len() <= i < m.at.len() ==> (#[trigger] m.up(i as nat) matches Some(p) ==> p < i),
    ensures
        treed(m, open, f, q),
        listed(m, f) == listed(n, f),
        n.at.len() <= id && m.element(id) is Some ==> treed(m, open.push(id), f, q),
{
    reveal(treed);
    let d = choose|d: Seq<nat>| #[trigger] tree_with(n, open, f, p, d);
    let e = deeper(d, (m.at.len() - n.at.len()) as nat);
    lemma_deeper(d, (m.at.len() - n.at.len()) as nat);
    lemma_listed_same(n, m, f);
    assert forall|i: int| 0 <= i < m.at.len() implies #[trigger] under(m, e, i) by {
        if i < n.at.len() {
            assert(under(n, d, i));
            assert(m.up(i as nat) == n.up(i as nat));
        } else if let Some(p) = m.up(i as nat) {
            assert(e[p as int] < e[i]);
        }
    }
    assert forall|i: int| 0 <= i < open.len() implies top(m, e, #[trigger] open[i]) == top(n, d, open[i]) && open[i] < n.at.len() && top(n, d, open[i]) < deepest(d) by {
        assert(n.element(open[i]) is Some);
        assert(node_ok(n, open[i] as int));
        lemma_deepest(d);
    }
    assert forall|i: int| 0 <= i < q.len() implies patch_fine(m, e, #[trigger] q[i]) by {
        let x = q[i];
        if i < p.len() {
            assert(x == p[i]) by {
                if q != p {
                    assert(q.drop_last()[i] == q[i]);
                }
            }
            assert(patch_fine(n, d, x));
            assert(m.element(x.template) == n.element(x.template));
            assert(node_ok(n, x.template as int));
            assert(holder(n, x.target));
        }
    }
    assert(tree_with(m, open, f, q, e));
    if n.at.len() <= id && m.element(id) is Some {
        let s = open.push(id);
        assert forall|i: int, j: int| 0 <= i < j < s.len() implies top(m, e, #[trigger] s[i]) < e[#[trigger] s[j] as int] by {
            if j == open.len() {
                let x = open[i];
                assert(s[i] == x);
                assert(n.element(x) is Some);
                assert(node_ok(n, x as int));
                assert(m.element(x) == n.element(x));
                match n.element(x) {
                    Some(Element { content: Some(c), .. }) => {
                        assert(e[c as int] < e[id as int]);
                    },
                    _ => {
                        assert(e[x as int] < e[id as int]);
                    },
                }
            } else {
                assert(s[i] == open[i] && s[j] == open[j]);
            }
        }
        assert(tree_with(m, s, f, q, e));
    }
}


pub proof fn lemma_holder(n: Nodes, i: int)
    requires
        linked(n),
        0 <= i < n.at.len(),
    ensures
        n.at[i].parent matches Some(p) ==> holder(n, p),
        n.element(i as nat) matches Some(e) ==> {
            &&& e.content matches Some(c) ==> holder(n, c)
            &&& !n.is_html(i as nat, names(seq!["template"])) ==> holder(n, i as nat)
        },
{
    assert(names(seq!["template"])[0] == str("template"));
    assert(node_ok(n, i));
    if let Some(p) = n.at[i].parent {
        assert(node_ok(n, p as int));
    }
}

/// A template is one of the elements `template` and `table`.
pub proof fn lemma_template_table(n: Nodes, x: nat)
    ensures
        n.is_html(x, names(seq!["template"])) ==> n.is_html(x, names(seq!["template", "table"])),
{
    let (s, t) = (names(seq!["template"]), names(seq!["template", "table"]));
    if let Some(e) = n.element(x) {
        if s.contains(e.name) {
            assert(e.name == s[0]);
            assert(t[0] == s[0]);
        }
    }
}

/// The last of the first `n` patches that is for `id` is one of them.
pub proof fn lemma_patch_of(s: Seq<Patch>, n: nat, id: nat)
    ensures
        patch_of(s, n, id) matches Some(p) ==> p.template == id && exists|i: int| 0 <= i < n && i < s.len() && s[i] == p,
    decreases n,
{
    if n > 0 && n <= s.len() && s[n - 1].template != id {
        lemma_patch_of(s, (n - 1) as nat, id);
    }
}

/// Where patches put nodes, there can be children.
pub open spec fn targets_hold(b: Builder) -> bool {
    forall|i: int| 0 <= i < b.patches.len() ==> holder(b.nodes, (#[trigger] b.patches[i]).target)
}

proof fn lemma_inside_of(b: Builder, target: nat, before: Option<nat>)
    requires
        linked(b.nodes),
        targets_hold(b),
        !b.nodes.is_html(target, names(seq!["template"])) ==> holder(b.nodes, target),
    ensures
        b.inside_of(target, before) matches Some(l) ==> holder(b.nodes, l.parent),
{
    lemma_patch_of(b.patches, b.patches.len(), target);
    if b.nodes.is_html(target, names(seq!["template"])) {
        lemma_holder(b.nodes, target as int);
    }
}

/// The appropriate place is a node that can have children.
pub proof fn lemma_place_for(b: Builder, target: nat)
    requires
        linked(b.nodes),
        opened(b.nodes, b.open),
        b.nodes.element(target) is Some,
        targets_hold(b),
    ensures
        b.place_for(target) matches Some(l) ==> holder(b.nodes, l.parent),
{
    let set = names(seq!["template", "table"]);
    crate::interp::stack::lemma_last_open(b, b.open.len(), set);
    if b.open.len() > 0 {
        assert(b.nodes.element(b.open[0]) is Some);
        lemma_template_table(b.nodes, b.open[0]);
        lemma_holder(b.nodes, b.open[0] as int);
    }
    lemma_holder(b.nodes, target as int);
    lemma_inside_of(b, target, None);
    if let Some(i) = b.last_open(b.open.len(), set) {
        let last = b.open[i as int];
        assert(b.nodes.element(last) is Some);
        lemma_holder(b.nodes, last as int);
        lemma_inside_of(b, last, None);
        if let Some(p) = b.nodes.parent(last) {
            lemma_holder(b.nodes, p as int);
            lemma_inside_of(b, p, Some(last));
        }
        if i > 0 {
            assert(b.nodes.element(b.open[i - 1]) is Some);
            lemma_holder(b.nodes, b.open[i - 1] as int);
            lemma_inside_of(b, b.open[i - 1], None);
        }
    }
}

pub proof fn lemma_place(b: Builder)
    requires
        treed(b.nodes, b.open, b.formatting, b.patches),
    ensures
        b.place() matches Some(l) ==> holder(b.nodes, l.parent),
{
    lemma_treed(b.nodes, b.open, b.formatting, b.patches);
    if b.open.len() > 0 {
        assert(b.nodes.element(b.open[b.open.len() - 1]) is Some);
        lemma_place_for(b, b.open.last());
    }
}

/// The size of an element with the name `name` and the attributes `a`.
pub open spec fn new_size(name: Seq<u32>, a: Seq<NodeAttribute>) -> nat {
    1 + name.len() + attributes_size(a)
}

/// The new element, and the contents of a template: what `create_element` adds.
pub proof fn lemma_create_element(b: Builder, ns: Namespace, name: Seq<u32>, a: Seq<NodeAttribute>)
    requires
        linked(b.nodes),
        sized(b.nodes),
    ensures
        ({
            let id = b.nodes.at.len();
            let c = b.create_element(ns, name, a);
            &&& c == (Builder { nodes: c.nodes, errors: c.errors, selects: c.selects, ..b })
            &&& c.selects.copied == b.selects.copied
            &&& paid(b.nodes, b.selects.copied) ==> paid(c.nodes, c.selects.copied)
            &&& linked(c.nodes)
            &&& sized(c.nodes)
            &&& longer(b.nodes, c.nodes)
            &&& id < c.nodes.at.len()
            &&& forall|i: int| id <= i < c.nodes.at.len() ==> (#[trigger] c.nodes.up(i as nat) matches Some(p) ==> p < i)
            &&& c.nodes.at[id as int].parent is None
            &&& c.nodes.at[id as int].children.len() == 0
            &&& forall|i: int| id <= i < c.nodes.at.len() ==> (#[trigger] c.nodes.at[i]).children.len() == 0
            &&& c.nodes.element(id) == Some(Element { namespace: ns, name, attributes: a,
                content: if ns == Namespace::Html && name == str("template") { Some(id + 1) } else { None } })
            &&& size_at(c.nodes.at, id) == new_size(name, a)
            &&& c.nodes.size <= b.nodes.size + new_size(name, a) + 1
            &&& !(ns == Namespace::Html && name == str("template")) ==> c.nodes.at.len() == id + 1 && c.nodes.size == b.nodes.size + new_size(name, a)
            &&& forall|x: nat| holder(b.nodes, x) ==> #[trigger] holder(c.nodes, x)
        }),
{
    let id = b.nodes.at.len();
    let c = b.create_element(ns, name, a);
    let e = c.nodes.element(id)->Some_0;
    let n1 = b.nodes.create(NodeData::Element(e));
    lemma_create_sized(b.nodes, NodeData::Element(e));
    if ns == Namespace::Html && name == str("template") {
        lemma_create_template(b.nodes, e);
        lemma_create_sized(n1, NodeData::Fragment { host: id });
    } else {
        lemma_create(b.nodes, NodeData::Element(e));
    }
    assert forall|i: int| 0 <= i < b.nodes.at.len() implies #[trigger] c.nodes.up(i as nat) == b.nodes.up(i as nat) by {
        assert(c.nodes.at[i] == b.nodes.at[i]);
    }
    assert(crate::interp::stack::grows(b.nodes, c.nodes)) by {
        assert forall|i: nat| i < id implies #[trigger] crate::interp::stack::kind(c.nodes, i) == crate::interp::stack::kind(b.nodes, i) by {
            assert(c.nodes.at[i as int] == b.nodes.at[i as int]);
        }
    }
    if paid(b.nodes, b.selects.copied) {
        lemma_paid(b.nodes, c.nodes, b.selects.copied);
    }
}

/// The nodes with a new element put at `l`, before anything that this makes the element's parents do.
pub proof fn lemma_new_nodes(b: Builder, ns: Namespace, name: Seq<u32>, a: Seq<NodeAttribute>, l: Location, open: Seq<nat>)
    requires
        treed(b.nodes, open, b.formatting, b.patches),
        holder(b.nodes, l.parent),
    ensures
        ({
            let id = b.nodes.at.len();
            let m = b.create_element(ns, name, a).nodes;
            let n = if m.full_document(l.parent) {
                m
            } else {
                m.insert(id, l)
            };
            &&& treed(n, open, b.formatting, b.patches)
            &&& treed(n, open.push(id), b.formatting, b.patches)
            &&& listed(n, b.formatting) == listed(b.nodes, b.formatting)
            &&& n.size == m.size
            &&& n.element(id) == m.element(id)
            &&& size_at(n.at, id) == new_size(name, a)
            &&& has_all(b.nodes, n)
        }),
{
    reveal(treed);
    let id = b.nodes.at.len();
    let m = b.create_element(ns, name, a);
    lemma_create_element(b, ns, name, a);
    let c = if m.nodes.full_document(l.parent) {
        m
    } else {
        Builder { nodes: m.nodes.insert(id, l), ..m }
    };
    assert(holder(m.nodes, l.parent));
    if !m.nodes.full_document(l.parent) {
        lemma_insert(m.nodes, id, l);
        lemma_insert_sized(m.nodes, id, l);
        assert forall|x: nat| #[trigger] c.nodes.element(x) == m.nodes.element(x) by {
            if x < m.nodes.at.len() {
                assert(c.nodes.at[x as int].data == m.nodes.at[x as int].data);
            }
        }
        assert forall|x: int| 0 <= x < m.nodes.at.len() && x != id implies #[trigger] c.nodes.up(x as nat) == m.nodes.up(x as nat) by {
            assert(c.nodes.at[x].data == m.nodes.at[x].data);
            assert(c.nodes.at[x].parent == m.nodes.at[x].parent);
        }
        assert forall|x: int| 0 <= x < b.nodes.at.len() implies #[trigger] c.nodes.up(x as nat) == b.nodes.up(x as nat) by {
            assert(m.nodes.up(x as nat) == b.nodes.up(x as nat));
        }
        assert forall|x: int| id <= x < c.nodes.at.len() implies (#[trigger] c.nodes.up(x as nat) matches Some(p) ==> p < x) by {
            if x == id {
                assert(c.nodes.at[x].parent == Some(l.parent));
            } else {
                assert(c.nodes.up(x as nat) == m.nodes.up(x as nat));
            }
        }
        assert(has_all(b.nodes, c.nodes)) by {
            assert forall|x: nat| #[trigger] b.nodes.element(x) is Some implies c.nodes.element(x) == b.nodes.element(x) by {
                assert(m.nodes.element(x) == b.nodes.element(x));
            }
        }
        assert(size_at(c.nodes.at, id) == size_at(m.nodes.at, id));
    }
    lemma_longer(b.nodes, c.nodes, open, b.formatting, b.patches, b.patches, id);
}

/// A new element, put at `l` and into the stack `open`, which need not be that of `b`.
pub proof fn lemma_new(b: Builder, ns: Namespace, name: Seq<u32>, a: Seq<NodeAttribute>, l: Option<Location>, open: Seq<nat>)
    requires
        treed(b.nodes, open, b.formatting, b.patches),
        l matches Some(l) ==> holder(b.nodes, l.parent),
    ensures
        ({
            let id = b.nodes.at.len();
            let c = b.create_element(ns, name, a).insert_element(id, l);
            !c.broken ==> {
                &&& treed(c.nodes, open, c.formatting, c.patches)
                &&& treed(c.nodes, open.push(id), c.formatting, c.patches)
                &&& c.nodes.size + b.selects.copied <= b.nodes.size + c.selects.copied + new_size(name, a) + 1
                &&& b.selects.copied <= c.selects.copied
                &&& paid(b.nodes, b.selects.copied) ==> paid(c.nodes, c.selects.copied)
                &&& listed(c.nodes, c.formatting) == listed(b.nodes, b.formatting)
                &&& c.nodes.element(id) matches Some(e) && e.namespace == ns && e.name == name && (e.content is Some ==> name == str("template"))
                &&& size_at(c.nodes.at, id) == new_size(name, a)
                &&& has_all(b.nodes, c.nodes)
                &&& !(ns == Namespace::Html && name == str("template")) ==> c.nodes.size + b.selects.copied
                    == b.nodes.size + c.selects.copied + new_size(name, a)
            }
        }),
{
    reveal(treed);
    let id = b.nodes.at.len();
    let m = b.create_element(ns, name, a);
    lemma_create_element(b, ns, name, a);
    let r = m.insert_element(id, l);
    if let Some(l) = l {
        let c = if m.nodes.full_document(l.parent) {
            m
        } else {
            Builder { nodes: m.nodes.insert(id, l), ..m }
        };
        lemma_new_nodes(b, ns, name, a, l, open);
        if m.nodes.full_document(l.parent) {
            lemma_spread_same(c, r);
        } else {
            crate::interp::copies::lemma_insert_quiet(m, id, l);
            lemma_insert_spread(m, id, l);
            crate::interp::stack::lemma_insert_node(m.nodes, id, l);
            if paid(m.nodes, m.selects.copied) {
                lemma_paid(m.nodes, c.nodes, m.selects.copied);
            }
        }
        lemma_spreads(c.nodes, r.nodes, open, b.formatting, b.patches);
        lemma_spreads(c.nodes, r.nodes, open.push(id), b.formatting, b.patches);
        assert(r.nodes.element(id) == c.nodes.element(id));
        assert(size_at(r.nodes.at, id) == size_at(c.nodes.at, id));
        assert(has_all(b.nodes, r.nodes)) by {
            assert forall|x: nat| #[trigger] b.nodes.element(x) is Some implies r.nodes.element(x) == b.nodes.element(x) by {
                assert(c.nodes.element(x) == b.nodes.element(x));
            }
        }
    }
}

pub broadcast proof fn step_insert(b: Builder, ns: Namespace, name: Seq<u32>, a: Seq<NodeAttribute>)
    ensures
        step(b, #[trigger] b.insert(ns, name, a), new_size(name, a) + 1, 0),
        b.insert(ns, name, a).formatting == b.formatting,
        ({
            let c = b.insert(ns, name, a);
            !c.broken && treed(b.nodes, b.open, b.formatting, b.patches) ==> {
                &&& c.open.len() > 0
                &&& c.nodes.element(c.open.last()) matches Some(e) && e.namespace == ns && e.name == name && (e.content is Some ==> name == str("template"))
                &&& size_at(c.nodes.at, c.open.last()) == new_size(name, a)
                &&& !(ns == Namespace::Html && name == str("template")) ==> c.nodes.size + b.selects.copied
                    == b.nodes.size + c.selects.copied + new_size(name, a)
            }
        }),
{
    lemma_create_element_same(b, ns, name, a);
    lemma_insert_element_same(b.create_element(ns, name, a), b.nodes.at.len(), b.place());
    if treed(b.nodes, b.open, b.formatting, b.patches) {
        lemma_place(b);
        lemma_new(b, ns, name, a, b.place(), b.open);
        lemma_treed(b.nodes, b.open, b.formatting, b.patches);
    }
}

/// Inserting a node leaves the stack and the list alone.
pub proof fn lemma_insert_element_same(b: Builder, id: nat, l: Option<Location>)
    ensures
        ({
            let c = b.insert_element(id, l);
            &&& c == (Builder { nodes: c.nodes, selects: c.selects, broken: c.broken, ..b })
            &&& b.broken ==> c.broken
        }),
{
    if let Some(l) = l {
        crate::interp::copies::lemma_insert_quiet(b, id, l);
    }
}

/// `create_element` and `insert_element` leave the stack alone.
pub proof fn lemma_create_element_same(b: Builder, ns: Namespace, name: Seq<u32>, a: Seq<NodeAttribute>)
    ensures
        ({
            let c = b.create_element(ns, name, a);
            &&& c == (Builder { nodes: c.nodes, errors: c.errors, selects: c.selects, ..b })
            &&& c.selects.copied == b.selects.copied
        }),
{
}


/// The size of a tag.
pub open spec fn tag_size(tag: Tag) -> nat {
    1 + tag.name.len() + tag_attributes_size(tag.attributes)
}

/// The current node is the element just made for `tag`.
pub open spec fn last_is(b: Builder, name: Seq<u32>, size: nat) -> bool {
    &&& b.open.len() > 0
    &&& b.nodes.element(b.open.last()) matches Some(e) && e.namespace == Namespace::Html && e.name
        == name && (e.content is Some ==> name == str("template"))
    &&& size_at(b.nodes.at, b.open.last()) <= size
}

pub open spec fn is_treed(b: Builder) -> bool {
    treed(b.nodes, b.open, b.formatting, b.patches)
}

pub broadcast proof fn step_insert_html(b: Builder, tag: Tag)
    ensures
        step(b, #[trigger] b.insert_html(tag), tag_size(tag) + 1, 0),
        !b.insert_html(tag).broken && is_treed(b) ==> last_is(b.insert_html(tag), tag.name, tag_size(tag)),
{
    lemma_adjusted_size(Namespace::Html, tag.attributes);
    step_insert(b, Namespace::Html, tag.name, adjusted(Namespace::Html, tag.attributes));
}

pub broadcast proof fn step_insert_bare(b: Builder, name: &'static str)
    ensures
        step(b, #[trigger] b.insert_bare(name), str(name).len() + 2, 0),
{
    step_insert_html(b, bare(name));
}

pub broadcast proof fn step_insert_void(b: Builder, tag: Tag)
    ensures
        step(b, #[trigger] b.insert_void(tag), tag_size(tag) + 1, 0),
{
    step_insert_html(b, tag);
    step_pop(b.insert_html(tag));
}

pub broadcast proof fn step_insert_foreign(b: Builder, ns: Namespace, name: Seq<u32>, tag: Tag)
    requires
        name.len() <= tag.name.len(),
    ensures
        step(b, #[trigger] b.insert_foreign(ns, name, tag), tag_size(tag) + 1, 0),
{
    lemma_adjusted_size(ns, tag.attributes);
    step_insert(b, ns, name, adjusted(ns, tag.attributes));
    step_pop(b.insert(ns, name, adjusted(ns, tag.attributes)));
}

pub broadcast proof fn step_insert_text_element(b: Builder, tag: Tag, s: State)
    ensures
        step(b, #[trigger] b.insert_text_element(tag, s), tag_size(tag) + 1, 0),
{
    step_insert_html(b, tag);
}

/// A new node that is not an element, put at `l`.
pub proof fn lemma_leaf(b: Builder, data: NodeData, l: Location)
    requires
        is_treed(b),
        holder(b.nodes, l.parent),
        !(data is Document),
        !(data is Fragment),
        !(data is Element),
    ensures
        ({
            let m = b.nodes.create(data).insert(b.nodes.at.len(), l);
            &&& forall|k: nat| paid(b.nodes, k) ==> #[trigger] paid(m, k)
            &&& treed(m, b.open, b.formatting, b.patches)
            &&& m.size == b.nodes.size + data_size(data)
            &&& listed(m, b.formatting) == listed(b.nodes, b.formatting)
        }),
{
    let id = b.nodes.at.len();
    let n = b.nodes.create(data);
    let m = n.insert(id, l);
    assert(linked(b.nodes) && sized(b.nodes)) by {
        reveal(treed);
    }
    lemma_create(b.nodes, data);
    lemma_create_sized(b.nodes, data);
    assert(holder(n, l.parent));
    crate::interp::stack::lemma_create_node(b.nodes, data);
    crate::interp::stack::lemma_insert_node(n, id, l);
    crate::interp::stack::lemma_moves_trans(b.nodes, n, m);
    lemma_paid_moves(b.nodes, m);
    lemma_insert(n, id, l);
    lemma_insert_sized(n, id, l);
    assert forall|x: int| 0 <= x < b.nodes.at.len() implies #[trigger] m.up(x as nat) == b.nodes.up(x as nat) by {
        assert(n.at[x] == b.nodes.at[x]);
        assert(m.at[x].data == n.at[x].data);
        assert(m.at[x].parent == n.at[x].parent);
    }
    assert forall|x: nat| #[trigger] b.nodes.element(x) is Some implies m.element(x) == b.nodes.element(x) by {
        assert(m.at[x as int].data == n.at[x as int].data);
    }
    assert(m.at[id as int].data == n.at[id as int].data);
    lemma_longer(b.nodes, m, b.open, b.formatting, b.patches, b.patches, id);
}

/// Other text or attributes in one node.
proof fn lemma_data(b: Builder, id: nat, data: NodeData, size: nat)
    requires
        is_treed(b),
        id < b.nodes.at.len(),
        alike(b.nodes.at[id as int].data, data),
        !entry_fine(b.nodes, Entry::Element(id)),
        size == b.nodes.size + data_size(data) - data_size(b.nodes.at[id as int].data),
    ensures
        ({
            let m = Nodes { size, ..b.nodes.set(id, Node { data, ..b.nodes.at[id as int] }) };
            &&& treed(m, b.open, b.formatting, b.patches)
            &&& listed(m, b.formatting) == listed(b.nodes, b.formatting)
        }),
{
    reveal(treed);
    let n = b.nodes;
    let m = Nodes { size, ..n.set(id, Node { data, ..n.at[id as int] }) };
    lemma_set_data(n, id, data, size);
    lemma_total_update(n.at, id as int, Node { data, ..n.at[id as int] });
    let d = choose|d: Seq<nat>| #[trigger] tree_with(n, b.open, b.formatting, b.patches, d);
    assert forall|x: nat| entry_fine(n, Entry::Element(x)) implies #[trigger] m.element(x) == n.element(x) by {
        assert(x != id);
    }
    lemma_listed_same(n, m, b.formatting);
    assert forall|i: int| 0 <= i < m.at.len() implies #[trigger] under(m, d, i) by {
        assert(under(n, d, i));
    }
    assert forall|i: int| 0 <= i < b.open.len() implies m.element(#[trigger] b.open[i]) is Some && top(m, d, b.open[i]) == top(n, d, b.open[i]) by {
        assert(n.element(b.open[i]) is Some);
    }
    assert forall|i: int| 0 <= i < b.patches.len() implies patch_fine(m, d, #[trigger] b.patches[i]) by {
        assert(patch_fine(n, d, b.patches[i]));
    }
    assert(tree_with(m, b.open, b.formatting, b.patches, d));
}

pub broadcast proof fn step_insert_character(b: Builder, c: u32)
    ensures
        step(b, #[trigger] b.insert_character(c), 2, 0),
{
    if is_treed(b) {
        lemma_place(b);
        lemma_treed(b.nodes, b.open, b.formatting, b.patches);
        if let Some(l) = b.place() {
            let n = b.nodes;
            crate::interp::stack::lemma_insert_character_node(n, l, c);
            if paid(n, b.selects.copied) {
                lemma_paid(n, n.insert_character(l, c), b.selects.copied);
            }
            let s = n.children(l.parent);
            let i = place_in(s, l.before);
            if 0 < i <= s.len() && s[i - 1] < n.at.len() && n.at[s[i - 1] as int].data is Text {
                let id = s[i - 1];
                lemma_data(b, id, NodeData::Text(n.at[id as int].data->Text_0.push(c)), n.size + 1);
            } else {
                lemma_leaf(b, NodeData::Text(seq![c]), l);
            }
        }
    }
}

/// How large a token can make the tree.
pub open spec fn token_size(t: Token) -> nat {
    match t {
        Token::StartTag(tag) => tag_size(tag),
        Token::EndTag(tag) => tag_size(tag),
        Token::Comment(s) => 1 + s.len(),
        Token::ProcessingInstruction { target, data } => 1 + target.len() + data.len(),
        Token::Doctype(d) => 1 + crate::head::or_empty(d.name).len() + crate::head::or_empty(d.public).len()
            + crate::head::or_empty(d.system).len(),
        _ => 1,
    }
}

pub proof fn lemma_insert_misc(b: Builder, t: Token, l: Option<Location>)
    requires
        !b.broken && is_treed(b) ==> (l matches Some(l) ==> holder(b.nodes, l.parent)),
    ensures
        step(b, b.insert_misc(t, l), token_size(t), 0),
{
    if !b.broken && is_treed(b) {
        if let Some(l) = l {
            match t {
                Token::Comment(s) => {
                    lemma_leaf(b, NodeData::Comment(s), l);
                },
                Token::ProcessingInstruction { target, data } => {
                    lemma_leaf(b, NodeData::ProcessingInstruction { target, data }, l);
                },
                _ => {},
            }
        }
    }
}

pub broadcast proof fn step_insert_misc_here(b: Builder, t: Token)
    ensures
        step(b, #[trigger] b.insert_misc_here(t), token_size(t), 0),
{
    if is_treed(b) {
        lemma_place(b);
    }
    lemma_insert_misc(b, t, b.place());
}

pub broadcast proof fn step_insert_misc_in_document(b: Builder, t: Token)
    ensures
        step(b, #[trigger] b.insert_misc_in_document(t), token_size(t), 0),
{
    lemma_document(b);
    lemma_insert_misc(b, t, Some(Location { parent: 0, before: None }));
}

/// The first node can have children.
pub proof fn lemma_document(b: Builder)
    ensures
        is_treed(b) ==> holder(b.nodes, 0),
{
    if is_treed(b) {
        lemma_treed(b.nodes, b.open, b.formatting, b.patches);
        lemma_first(b.nodes);
    }
}

/// Adds to the element `id` attributes of a tag. The element is none that is in the list.
pub proof fn lemma_add_attributes(b: Builder, id: nat, a: Seq<NodeAttribute>, k: nat)
    requires
        is_treed(b),
        !entry_fine(b.nodes, Entry::Element(id)),
        b.nodes.element(id) is Some,
        k <= a.len(),
    ensures
        ({
            let m = b.nodes.add_attributes(id, a, k);
            &&& treed(m, b.open, b.formatting, b.patches)
            &&& listed(m, b.formatting) == listed(b.nodes, b.formatting)
            &&& m.size <= b.nodes.size + attributes_size(a.subrange(0, k as int))
            &&& forall|c: nat| paid(b.nodes, c) ==> #[trigger] paid(m, c)
            &&& m.element(id) matches Some(e) && e == (Element { attributes: e.attributes, ..b.nodes.element(id)->Some_0 })
        }),
    decreases k,
{
    crate::interp::stack::lemma_add_attributes(b.nodes, id, a, k);
    lemma_paid_moves(b.nodes, b.nodes.add_attributes(id, a, k));
    if k == 0 {
    } else {
        lemma_add_attributes(b, id, a, (k - 1) as nat);
        assert(a.subrange(0, k as int).drop_last() =~= a.subrange(0, k - 1));
        let t = b.nodes.add_attributes(id, a, (k - 1) as nat);
        let e = t.element(id)->Some_0;
        if value_of(e.attributes, e.attributes.len(), a[k - 1].name) is None {
            let f = Element { attributes: e.attributes.push(a[k - 1]), ..e };
            assert(f.attributes.drop_last() =~= e.attributes);
            let c = Builder { nodes: t, ..b };
            lemma_data(c, id, NodeData::Element(f), t.size + 1 + a[k - 1].name.len() + a[k - 1].value.len());
        }
    }
}

// Opening the list again.

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_reopen(b: Builder, n: nat)
    requires
        n <= b.formatting.len(),
    ensures
        step(b, b.reopen(n), listed(b.nodes, b.formatting.subrange(b.formatting.len() - n, b.formatting.len() as int)), 0),
    decreases n,
{
    if n > 0 {
        let i = b.formatting.len() - n;
        if let Entry::Element(x) = b.formatting[i] {
            if let Some(e) = b.nodes.element(x) {
                let id = b.nodes.at.len();
                let c = b.insert(Namespace::Html, e.name, e.attributes);
                let f = b.formatting.update(i, Entry::Element(id));
                let r = Builder { formatting: f, ..c };
                lemma_reopen(r, (n - 1) as nat);
                step_insert(b, Namespace::Html, e.name, e.attributes);
                if is_treed(b) && !r.broken {
                    lemma_treed(b.nodes, b.open, b.formatting, b.patches);
                    lemma_place(b);
                    lemma_new(b, Namespace::Html, e.name, e.attributes, b.place(), b.open);
                    lemma_create_element_same(b, Namespace::Html, e.name, e.attributes);
                    assert(entry_fine(b.nodes, b.formatting[i]));
                    assert(e.name != str("template")) by {
                        set_template();
                        assert(names(seq!["template"])[0] == str("template"));
                    }
                    assert(c.open.last() == id);
                    assert(entry_fine(c.nodes, Entry::Element(id)));
                    lemma_treed(c.nodes, c.open, c.formatting, c.patches);
                    assert(c.formatting == b.formatting);
                    assert(entries_fine(c.nodes, f)) by {
                        assert forall|q: int| 0 <= q < f.len() implies entry_fine(c.nodes, #[trigger] f[q]) by {
                            if q != i {
                                assert(entry_fine(c.nodes, c.formatting[q]));
                            }
                        }
                    }
                    lemma_list(c.nodes, c.open, c.formatting, f, c.patches);
                    lemma_listed_update(c.nodes, b.formatting, i, Entry::Element(id));
                    lemma_size_at(b.nodes, c.nodes, x);
                    // The rest of the list.
                    let s = b.formatting.subrange(i, b.formatting.len() as int);
                    let t = b.formatting.subrange(i + 1, b.formatting.len() as int);
                    assert(f.subrange(i + 1, f.len() as int) =~= t);
                    assert(s.remove(0) =~= t);
                    lemma_listed_remove(b.nodes, s, 0);
                    assert(entries_fine(b.nodes, t)) by {
                        assert forall|q: int| 0 <= q < t.len() implies entry_fine(b.nodes, #[trigger] t[q]) by {
                            assert(entry_fine(b.nodes, b.formatting[q + i + 1]));
                        }
                    }
                    lemma_listed_same(b.nodes, c.nodes, t);
                }
            }
        }
    }
}

proof fn lemma_settled(b: Builder, n: nat)
    ensures
        b.settled(n) <= n,
    decreases n,
{
    if n > 0 {
        lemma_settled(b, (n - 1) as nat);
    }
}

pub broadcast proof fn step_reconstruct(b: Builder)
    ensures
        step(b, #[trigger] b.reconstruct(), listed(b.nodes, b.formatting), 0),
{
    let f = b.formatting;
    lemma_settled(b, f.len());
    let n = (f.len() - b.settled(f.len())) as nat;
    lemma_reopen(b, n);
    lemma_listed_suffix(b.nodes, f, f.len() - n);
}

proof fn lemma_listed_suffix(n: Nodes, s: Seq<Entry>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        listed(n, s.subrange(k, s.len() as int)) <= listed(n, s),
    decreases k,
{
    if k > 0 {
        let t = s.subrange(k - 1, s.len() as int);
        lemma_listed_suffix(n, s, k - 1);
        assert(t.remove(0) =~= s.subrange(k, s.len() as int));
        lemma_listed_remove(n, t, 0);
    } else {
        assert(s.subrange(0, s.len() as int) =~= s);
    }
}

} // verus!
