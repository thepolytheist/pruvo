//! What the parser keeps for `select` elements: which options are chosen, and which updates of
//! `<selectedcontent>` wait (`pruvo_html_spec::select`). The steps that copy nodes are in [`crate::build`].

use crate::chars::{is_digit, is_whitespace};
#[cfg(verus_only)]
use crate::kin::*;
use crate::nodes::*;
#[cfg(verus_only)]
use crate::tree_result::{attributes_view, id_view};
#[cfg(verus_only)]
use crate::words::SET_C;
use crate::words::word;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_html_spec::chars::digit;
#[cfg(verus_only)]
use pruvo_html_spec::interp::kin::*;
#[cfg(verus_only)]
use pruvo_html_spec::interp::sizes::size_at;
#[cfg(verus_only)]
use pruvo_html_spec::select::{Selects, non_negative, number_from};
#[cfg(verus_only)]
use pruvo_html_spec::tree::{Element, Nodes, attributes_size, html_in, names, value};
use vstd::prelude::*;

verus! {

// Numbers.

/// A number is 0, 1 or larger.
pub open spec fn capped(n: nat) -> nat {
    if n < 2 {
        n
    } else {
        2
    }
}

/// The spec's `number_from`, from the place `i` on.
fn number(s: &[u32], i: usize) -> (r: (u32, Ghost<nat>))
    requires
        i <= s@.len(),
    ensures
        r.0 as nat == capped(number_from(s@.skip(i as int), 0)),
        r.1@ <= s@.len() - i + 1,
{
    let mut k = i;
    let mut n: u32 = 0;
    let ghost mut v: nat = 0;
    let ghost all = number_from(s@.skip(i as int), 0);
    while k < s.len() && is_digit(s[k])
        invariant
            i <= k <= s@.len(),
            n as nat == capped(v),
            all == number_from(s@.skip(k as int), v),
        decreases s@.len() - k,
    {
        proof {
            let t = s@.skip(k as int);
            assert(t[0] == s@[k as int]);
            assert(t.subrange(1, t.len() as int) =~= s@.skip(k + 1));
            v = 10 * v + (s@[k as int] - 0x30) as nat;
        }
        n = if n == 0 {
            if s[k] - 0x30 < 2 {
                s[k] - 0x30
            } else {
                2
            }
        } else {
            2
        };
        k += 1;
    }
    proof {
        let t = s@.skip(k as int);
        if k < s@.len() {
            assert(t[0] == s@[k as int]);
        }
    }
    (n, Ghost((k - i + 1) as nat))
}

/// The spec's `non_negative`.
fn size_of(s: &[u32]) -> (r: (Option<u32>, Ghost<nat>))
    ensures
        match r.0 {
            Some(n) => non_negative(s@) matches Some(m) && n as nat == capped(m),
            None => non_negative(s@) is None,
        },
        r.1@ <= s@.len() + 2,
{
    let mut i: usize = 0;
    assert(s@.skip(0) =~= s@);
    while i < s.len() && is_whitespace(s[i])
        invariant
            i <= s@.len(),
            non_negative(s@) == non_negative(s@.skip(i as int)),
        decreases s@.len() - i,
    {
        proof {
            let t = s@.skip(i as int);
            assert(t[0] == s@[i as int]);
            assert(t.subrange(1, t.len() as int) =~= s@.skip(i + 1));
        }
        i += 1;
    }
    let ghost t = s@.skip(i as int);
    if i >= s.len() {
        return (None, Ghost((i + 1) as nat));
    }
    assert(t[0] == s@[i as int]);
    assert(t.subrange(1, t.len() as int) =~= s@.skip(i + 1));
    if s[i] == 0x2D || s[i] == 0x2B {
        if i + 1 >= s.len() {
            return (None, Ghost((i + 1) as nat));
        }
        assert(s@.skip(i + 1)[0] == s@[i + 1]);
        if !is_digit(s[i + 1]) {
            return (None, Ghost((i + 1) as nat));
        }
        let (n, Ghost(c)) = number(s, i + 1);
        if s[i] == 0x2D && n != 0 {
            return (None, Ghost((c + i + 1) as nat));
        }
        (Some(n), Ghost((c + i + 1) as nat))
    } else if is_digit(s[i]) {
        let (n, Ghost(c)) = number(s, i);
        (Some(n), Ghost((c + i + 1) as nat))
    } else {
        (None, Ghost((i + 1) as nat))
    }
}

impl NodesX {
    /// The display size of the `select` element `id` is 1.
    fn is_one_line(&self, id: usize) -> (r: (bool, Ghost<nat>))
        requires
            id < self.at@.len(),
        ensures
            r.0 == (self.v().display_size(id as nat) == 1),
            r.1@ <= 4 * size_at(self.v().at, id as nat) + 100,
    {
        proof {
            reveal_strlit("size");
        }
        let (m, Ghost(c)) = self.multiple(id);
        match self.element(id) {
            None => (!m, Ghost(c + 1)),
            Some(e) => {
                let (w, Ghost(d)) = word("size");
                let (i, Ghost(f)) = find_value(&e.attributes, &w);
                match i {
                    None => (!m, Ghost(c + d + f)),
                    Some(i) => {
                        proof {
                            lemma_one_value(attributes_view(e.attributes@), i as int);
                            assert(attributes_view(e.attributes@)[i as int] == attribute_view(e.attributes@[i as int]));
                        }
                        let (n, Ghost(g)) = size_of(&e.attributes[i].value);
                        match n {
                            None => (!m, Ghost(c + d + f + g)),
                            Some(n) => (n == 1, Ghost(c + d + f + g)),
                        }
                    },
                }
            },
        }
    }
}

proof fn lemma_one_value(a: Seq<pruvo_html_spec::tree::NodeAttribute>, i: int)
    requires
        0 <= i < a.len(),
    ensures
        a[i].value.len() <= attributes_size(a),
    decreases a.len(),
{
    if i < a.len() - 1 {
        lemma_one_value(a.drop_last(), i);
    }
}

// Sets of nodes.

/// The nodes that are flagged.
pub open spec fn set_of(f: Seq<bool>) -> Set<nat> {
    numbers(f.len()).filter(|i: nat| f[i as int])
}

pub proof fn lemma_set(f: Seq<bool>)
    ensures
        forall|i: nat| #[trigger] set_of(f).contains(i) == (i < f.len() && f[i as int]),
{
    lemma_numbers(f.len());
}

pub proof fn lemma_set_update(f: Seq<bool>, i: int, b: bool)
    requires
        0 <= i < f.len(),
    ensures
        set_of(f.update(i, b)) == if b {
            set_of(f).insert(i as nat)
        } else {
            set_of(f).remove(i as nat)
        },
{
    lemma_set(f);
    lemma_set(f.update(i, b));
    let r = if b {
        set_of(f).insert(i as nat)
    } else {
        set_of(f).remove(i as nat)
    };
    assert(set_of(f.update(i, b)) =~= r);
}

/// A new node is in no set.
pub proof fn lemma_set_push(f: Seq<bool>, b: bool)
    ensures
        set_of(f.push(b)) == if b {
            set_of(f).insert(f.len())
        } else {
            set_of(f)
        },
{
    lemma_set(f);
    lemma_set(f.push(b));
    let r = if b {
        set_of(f).insert(f.len())
    } else {
        set_of(f)
    };
    assert(set_of(f.push(b)) =~= r);
}

/// What the standard keeps for `select` and `option` elements: the spec's `Selects`.
pub struct SelectsX {
    /// Of each node, whether it is an option that is selected.
    pub selected: Vec<bool>,
    /// Whether it is a `select` for which an update is pending.
    pub pending: Vec<bool>,
    /// Whether it is in `queue`.
    pub queued: Vec<bool>,
    pub queue: Vec<usize>,
    pub copied: Ghost<nat>,
    pub turns: Ghost<nat>,
}

impl SelectsX {
    pub open spec fn v(self) -> Selects {
        Selects {
            selected: set_of(self.selected@),
            pending: set_of(self.pending@),
            queue: ids(self.queue@),
            copied: self.copied@,
            turns: self.turns@,
        }
    }

    /// There are flags for `n` nodes.
    pub open spec fn inv(self, n: nat) -> bool {
        &&& self.selected@.len() == n
        &&& self.pending@.len() == n
        &&& self.queued@.len() == n
        &&& self.queue@.no_duplicates()
        &&& forall|k: int| 0 <= k < self.queue@.len() ==> #[trigger] self.queue@[k] < n
        &&& forall|i: usize| i < n ==> #[trigger] self.queued@[i as int] == self.queue@.contains(i)
    }

    #[allow(clippy::new_without_default)]
    pub fn new() -> (r: SelectsX)
        ensures
            r.inv(0),
            r.v() == (Selects { selected: Set::empty(), pending: Set::empty(), queue: Seq::empty(), copied: 0, turns: 0 }),
    {
        let r = SelectsX {
            selected: Vec::new(),
            pending: Vec::new(),
            queued: Vec::new(),
            queue: Vec::new(),
            copied: Ghost(0),
            turns: Ghost(0),
        };
        proof {
            lemma_set(r.selected@);
            assert(set_of(r.selected@) =~= Set::empty());
            assert(set_of(r.pending@) =~= Set::empty());
            assert(ids(r.queue@) =~= Seq::empty());
        }
        r
    }

    /// The flags of a new node.
    pub fn grow(&mut self, selected: bool) -> (c: Ghost<nat>)
        requires
            exists|n: nat| old(self).inv(n),
        ensures
            forall|n: nat| old(self).inv(n) ==> final(self).inv(n + 1),
            final(self).v() == (Selects {
                selected: if selected {
                    old(self).v().selected.insert(old(self).selected@.len())
                } else {
                    old(self).v().selected
                },
                ..old(self).v()
            }),
            final(self).queue == old(self).queue,
            c@ == 3,
    {
        let ghost n = self.selected@.len();
        self.selected.push(selected);
        self.pending.push(false);
        self.queued.push(false);
        let _ = self.queued.len();
        proof {
            lemma_set_push(old(self).selected@, selected);
            lemma_set_push(old(self).pending@, false);
            assert forall|i: usize| i < n + 1 implies #[trigger] self.queued@[i as int] == self.queue@.contains(i) by {
                if i < n {
                    assert(old(self).queued@[i as int] == self.queue@.contains(i));
                } else if self.queue@.contains(i) {
                    assert(self.queue@[self.queue@.index_of(i)] < n);
                }
            }
        }
        Ghost(3)
    }

    /// "The selectedness setting algorithm": the spec's `settled`. The result says whether that changed anything.
    #[allow(clippy::collapsible_if)]
    pub fn settle(&mut self, nodes: &NodesX, select: usize) -> (r: (bool, Ghost<nat>))
        requires
            old(self).inv(nodes.at@.len()),
            nodes.inv(),
            forest(nodes.v()),
            select < nodes.at@.len(),
        ensures
            final(self).inv(nodes.at@.len()),
            final(self).v() == (Selects { selected: nodes.v().settled(select as nat, old(self).v().selected), ..old(self).v() }),
            r.0 == (final(self).v().selected != old(self).v().selected),
            r.1@ <= 17_000 * (nodes.full@ + 1),
    {
        let ghost v = nodes.v();
        let ghost m = select as nat;
        let ghost before = self.selected@;
        proof {
            lemma_sizes(v, m);
            lemma_set(before);
        }
        let (many, Ghost(c0)) = nodes.multiple(select);
        if many {
            return (false, Ghost(c0));
        }
        let (found, Ghost(c1)) = nodes.options(select);
        let s = found.all;
        let ghost t = ids(s@);
        assert(t == v.options(m));
        let mut i = s.len();
        while i > 0 && !self.selected[s[i - 1]]
            invariant
                i <= s@.len(),
                *self == *old(self),
                t == ids(s@),
                before == self.selected@,
                before.len() == nodes.at@.len(),
                forall|k: nat| #[trigger] set_of(before).contains(k) == (k < before.len() && before[k as int]),
                forall|k: int| 0 <= k < s@.len() ==> #[trigger] s@[k] < nodes.at@.len(),
                v.last_selected(t, t.len(), set_of(before)) == v.last_selected(t, i as nat, set_of(before)),
                forall|k: int| i <= k < s@.len() ==> !before[#[trigger] s@[k] as int],
            decreases i,
        {
            assert(t[i - 1] == s@[i - 1] as nat);
            i -= 1;
        }
        let ghost c2 = s@.len() + 1;
        if i == 0 {
            let (one, Ghost(c3)) = nodes.is_one_line(select);
            let mut changed = false;
            if let Some(first) = found.enabled {
                if one {
                    proof {
                        lemma_first_enabled(v, t, 0);
                        let k = t.index_of(first as nat);
                        assert(t[k] == s@[k] as nat);
                        lemma_set_update(before, first as int, true);
                        assert(!set_of(before).contains(first as nat));
                        assert(set_of(before).insert(first as nat).contains(first as nat));
                    }
                    self.selected.set(first, true);
                    changed = true;
                }
            }
            return (changed, Ghost(c0 + c1 + c2 + c3 + 1));
        }
        let last = s[i - 1];
        assert(t[i - 1] == last as nat);
        let mut changed = false;
        let mut j: usize = 0;
        while j < s.len()
            invariant
                j <= s@.len(),
                t == ids(s@),
                s@.no_duplicates(),
                before.len() == nodes.at@.len(),
                self.inv(nodes.at@.len()),
                *self == (SelectsX { selected: self.selected, ..*old(self) }),
                self.selected@.len() == before.len(),
                forall|k: int| 0 <= k < s@.len() ==> #[trigger] s@[k] < nodes.at@.len(),
                set_of(self.selected@) == v.only(t, j as nat, last as nat, set_of(before)),
                changed == (set_of(self.selected@) != set_of(before)),
                forall|k: nat| #[trigger] set_of(self.selected@).contains(k) ==> set_of(before).contains(k),
            decreases s@.len() - j,
        {
            let x = s[j];
            let ghost a = self.selected@;
            assert(t[j as int] == x as nat);
            if x != last {
                proof {
                    lemma_set_update(a, x as int, false);
                    lemma_set(a);
                }
                if self.selected[x] {
                    self.selected.set(x, false);
                    changed = true;
                    proof {
                        assert(x < a.len());
                        assert(set_of(a).contains(x as nat));
                        assert(set_of(before).contains(x as nat));
                        assert(!set_of(self.selected@).contains(x as nat));
                    }
                } else {
                    assert(set_of(a).remove(x as nat) =~= set_of(a));
                }
            }
            j += 1;
        }
        (changed, Ghost(c0 + c1 + c2 + s@.len() + 1))
    }

    /// "Queue an update of a select's descendant selectedcontent elements": the spec's `queue_update`, where `open`
    /// says that the `select` is open.
    pub fn queue_update(&mut self, nodes: &NodesX, select: usize, open: bool) -> (r: Ghost<nat>)
        requires
            old(self).inv(nodes.at@.len()),
            nodes.inv(),
            forest(nodes.v()),
            select < nodes.at@.len(),
        ensures
            final(self).inv(nodes.at@.len()),
            final(self).v() == queued(old(self).v(), nodes.v(), select as nat, open),
            r@ <= 3000 * (nodes.full@ + 1),
    {
        let ghost v = nodes.v();
        let ghost m = select as nat;
        proof {
            lemma_sizes(v, m);
            lemma_set(self.pending@);
            lemma_all_in(v, seq![m]);
        }
        let (many, Ghost(c0)) = nodes.multiple(select);
        if (many && open) || self.pending[select] {
            return Ghost(c0 + 1);
        }
        let (s, Ghost(c1)) = nodes.descendants(select, false);
        let (b, Ghost(c2)) = nodes.one_is_content(&s);
        if !b {
            return Ghost(c0 + c1 + c2);
        }
        proof {
            lemma_set_update(self.pending@, select as int, true);
            lemma_ids_contains(self.queue@, select);
            lemma_ids_push(self.queue@, select);
        }
        self.pending.set(select, true);
        if !self.queued[select] {
            self.queued.set(select, true);
            let ghost q = self.queue@;
            self.queue.push(select);
            proof {
                let w = self.queue@;
                assert forall|i: usize| i < nodes.at@.len() implies #[trigger] self.queued@[i as int] == w.contains(i) by {
                    assert(w[q.len() as int] == select);
                    if q.contains(i) {
                        assert(w[q.index_of(i)] == i);
                    }
                    if w.contains(i) && i != select {
                        assert(q[w.index_of(i)] == i);
                    }
                    if i != select {
                        assert(old(self).queued@[i as int] == q.contains(i));
                    }
                }
            }
        }
        Ghost(c0 + c1 + c2 + 2)
    }

    /// The spec's `option_moved`, for the option `id`, in the tree `nodes`.
    pub fn option_moved(&mut self, nodes: &NodesX, id: usize, select: usize, queue: bool, open: bool) -> (r: Ghost<nat>)
        requires
            old(self).inv(nodes.at@.len()),
            nodes.inv(),
            forest(nodes.v()),
            select < nodes.at@.len(),
            id < nodes.at@.len(),
        ensures
            final(self).inv(nodes.at@.len()),
            final(self).v() == moved(old(self).v(), nodes.v(), id as nat, select as nat, queue, open),
            r@ <= 21_000 * (nodes.full@ + 1),
    {
        let (changed, Ghost(c0)) = self.settle(nodes, select);
        proof {
            lemma_set(self.selected@);
            lemma_sizes(nodes.v(), select as nat);
        }
        let (many, Ghost(c1)) = nodes.multiple(select);
        if queue && (self.selected[id] || changed || many) {
            let Ghost(c2) = self.queue_update(nodes, select, open);
            Ghost(c0 + c1 + c2)
        } else {
            Ghost(c0 + c1)
        }
    }

    /// Nothing waits any more.
    pub fn clear(&mut self) -> (c: Ghost<nat>)
        requires
            exists|n: nat| old(self).inv(n),
        ensures
            final(self).v() == (Selects { queue: Seq::empty(), ..old(self).v() }),
            forall|n: nat| old(self).inv(n) ==> final(self).inv(n),
            final(self).turns == old(self).turns,
            final(self).queue@.len() == 0,
            c@ <= old(self).queue@.len() + 1,
    {
        let ghost q = self.queue@;
        let ghost n = choose|n: nat| old(self).inv(n);
        let mut i: usize = 0;
        while i < self.queue.len()
            invariant
                i <= q.len(),
                self.queue@ == q,
                old(self).queue@ == q,
                old(self).inv(n),
                *self == (SelectsX { queued: self.queued, ..*old(self) }),
                self.queued@.len() == n,
                forall|x: usize| x < n ==> #[trigger] self.queued@[x as int] == (q.contains(x) && !q.take(i as int).contains(x)),
            decreases q.len() - i,
        {
            let x = self.queue[i];
            self.queued.set(x, false);
            i += 1;
            proof {
                assert(q.take(i as int) =~= q.take(i - 1).push(x));
                lemma_push_contains(q.take(i - 1), x);
            }
        }
        assert(q.take(i as int) =~= q);
        self.queue = Vec::new();
        assert(ids(self.queue@) =~= Seq::empty());
        Ghost(q.len())
    }

    /// Counts one of the spec's `turns`.
    pub fn turn(&mut self)
        requires
            exists|n: nat| old(self).inv(n),
        ensures
            final(self).v() == old(self).v().turn(),
            forall|n: nat| old(self).inv(n) ==> final(self).inv(n),
            *final(self) == (SelectsX { turns: final(self).turns, ..*old(self) }),
    {
        proof {
            self.turns@ = self.turns@ + 1;
        }
    }
}

/// What `queue_update` does to the selects.
pub open spec fn queued(s: Selects, nodes: Nodes, select: nat, open: bool) -> Selects {
    let d = nodes.descendants(nodes.children(select), nodes.at.len());
    if (nodes.multiple(select) && open) || s.pending.contains(select) || !nodes.one_is(d, d.len(), names(seq!["selectedcontent"])) {
        s
    } else {
        Selects {
            pending: s.pending.insert(select),
            queue: if s.queue.contains(select) {
                s.queue
            } else {
                s.queue.push(select)
            },
            ..s
        }
    }
}

/// What `option_moved` does to them.
pub open spec fn moved(s: Selects, nodes: Nodes, id: nat, select: nat, queue: bool, open: bool) -> Selects {
    let selected = nodes.settled(select, s.selected);
    let t = Selects { selected, ..s };
    if queue && (selected.contains(id) || selected != s.selected || nodes.multiple(select)) {
        queued(t, nodes, select, open)
    } else {
        t
    }
}

proof fn lemma_sizes(n: Nodes, id: nat)
    requires
        pruvo_html_spec::interp::sizes::sized(n),
    ensures
        size_at(n.at, id) <= n.size,
        n.at.len() <= n.size,
{
    pruvo_html_spec::interp::sizes::lemma_total_len(n.at);
    if id < n.at.len() {
        pruvo_html_spec::interp::sizes::lemma_total_update(n.at, id as int, n.at[id as int]);
    }
}

proof fn lemma_first_enabled(n: Nodes, s: Seq<nat>, i: nat)
    ensures
        n.first_enabled(s, i) matches Some(x) ==> s.contains(x),
    decreases s.len() - i,
{
    if i < s.len() {
        lemma_first_enabled(n, s, i + 1);
        assert(s.contains(s[i as int]));
    }
}

proof fn lemma_push_contains(s: Seq<usize>, x: usize)
    ensures
        forall|y: usize| #[trigger] s.push(x).contains(y) == (s.contains(y) || y == x),
{
    let t = s.push(x);
    assert(t[s.len() as int] == x);
    assert forall|y: usize| #[trigger] t.contains(y) == (s.contains(y) || y == x) by {
        if s.contains(y) {
            assert(t[s.index_of(y)] == y);
        }
    }
}

} // verus!
