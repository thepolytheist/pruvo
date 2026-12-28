//! Reading a flow node, with a stack of the collections that are open in place of recursion.
//!
//! Each step keeps one equation: the goal of the node, run through the grammar, is the goal of what is left to
//! read ([`Flow::goal`]). The tokens written are always those of what was read ([`Flow::inv`]).

#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
use crate::chars::*;
#[cfg(verus_only)]
use crate::entry::*;
#[cfg(verus_only)]
use crate::flow::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::goals::*;
#[cfg(verus_only)]
use crate::lines::as_scalar;
use crate::names::*;
#[cfg(verus_only)]
use crate::node::*;
#[cfg(verus_only)]
use crate::oneline::*;
#[cfg(verus_only)]
use crate::plain::*;
#[cfg(verus_only)]
use crate::props::*;
#[cfg(verus_only)]
use crate::quoted::*;
#[cfg(verus_only)]
use crate::run::*;
use crate::run::{Goal, K};
#[cfg(verus_only)]
use crate::scalars::*;
#[cfg(verus_only)]
use crate::split::*;
use crate::table::*;
use crate::tok::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use pruvo_yaml_spec::tree::{Item, Node};
use vstd::prelude::*;

verus! {

broadcast use sets;

// --- The stack ------------------------------------------------------------------------------------

/// What an open collection waits for.
#[derive(Clone, Copy)]
pub enum Phase {
    /// An entry of a sequence, or the key of a pair in it.
    Item,
    Key,
    /// The value after a key.
    Val,
}

/// What the proof keeps of an open collection.
pub struct Open {
    /// What follows it.
    pub ck: K,
    /// Its properties.
    pub po: Seq<Item>,
    /// Its entries so far.
    pub got: Got,
    /// The key whose value is next.
    pub key: Node,
    /// The tokens before it.
    pub base: Seq<Tok>,
    /// Where its own first token is.
    pub at: int,
}

/// An open collection.
pub struct Frame {
    pub map: bool,
    pub phase: Phase,
    /// Whether the entry is a pair in a sequence.
    pub pair: bool,
    /// Where the entry starts, for `Phase::Item`.
    pub start: usize,
    /// How many tokens there were before the node that is read next.
    pub mark: usize,
    pub g: Ghost<Open>,
}

pub open spec fn opening(map: bool, props: Props) -> Seq<Tok> {
    seq![Tok::Open { map, props }]
}

pub open spec fn pair_toks(pair: bool) -> Seq<Tok> {
    if pair {
        opening(true, no_props())
    } else {
        Seq::empty()
    }
}

impl Frame {
    /// What follows its entries.
    pub open spec fn end_k(self) -> K {
        wrapped(as_collection(self.map), self.g@.ck)
    }

    /// What follows an entry.
    pub open spec fn entry_k(self, n: int, t: Seq<u32>) -> K {
        after_entry(self.map, n, t, pre(self.g@.got.items(), self.end_k()))
    }

    /// What follows a key and its value.
    pub open spec fn inner_k(self, n: int, t: Seq<u32>) -> K {
        if self.pair {
            wrapped(nodes_as_mapping(), self.entry_k(n, t))
        } else {
            self.entry_k(n, t)
        }
    }

    /// What follows the node that is read next.
    pub open spec fn child_k(self, n: int, t: Seq<u32>) -> K {
        match self.phase {
            Phase::Item => item_k(n, t, self.start as int, self.entry_k(n, t)),
            Phase::Key => key_k(n, t, self.inner_k(n, t)),
            Phase::Val => pre(seq![Item::Node(self.g@.key)], self.inner_k(n, t)),
        }
    }

    /// The tokens of the entries so far, and what is before them.
    pub open spec fn opened(self) -> Seq<Tok> {
        self.g@.base + opening(self.map, props_of(self.g@.po)) + self.g@.got.toks()
    }

    /// The tokens before the node that is read next.
    pub open spec fn before(self) -> Seq<Tok> {
        match self.phase {
            Phase::Item => self.opened(),
            Phase::Key => self.opened() + pair_toks(self.pair),
            Phase::Val => self.opened() + pair_toks(self.pair) + toks(self.g@.key),
        }
    }

    pub open spec fn ok(self) -> bool {
        &&& self.map == (self.g@.got is Entries)
        &&& is_props(self.g@.po)
        &&& self.pair == (!self.map && !(self.phase is Item))
        &&& self.map ==> !(self.phase is Item)
    }

    /// The same collection, whatever it waits for.
    pub open spec fn same(self, f: Frame) -> bool {
        &&& self.map == f.map
        &&& self.g@.ck == f.g@.ck
        &&& self.g@.po == f.g@.po
        &&& self.g@.base == f.g@.base
        &&& self.g@.at == f.g@.at
    }
}

/// What to read next.
pub enum Next {
    /// The text is not a node.
    Fail,
    /// Another entry of the last collection, or its end.
    Items(usize),
    /// A node in it.
    Node(usize),
    /// Nothing of the node `x`, which ends here. `js` is whether a `:` can follow it without a space.
    Done { j: usize, js: bool, x: Ghost<Node> },
}

/// A flow node that is being read.
pub struct Flow<'a> {
    pub x: Text<'a>,
    pub n: usize,
    pub out: Vec<Token>,
    pub frames: Vec<Frame>,
    /// What follows the node.
    pub k: Ghost<K>,
    /// The tokens written before it.
    pub old: Ghost<Seq<Token>>,
}

/// Whether a token stands for one of the tokens of a tree.
pub open spec fn is_real(x: Token) -> bool {
    token_view(x).len() == 1
}

/// The end of a node, or a word.
pub open spec fn at_end(t: Seq<u32>, j: int) -> bool {
    0 <= j <= t.len() && (inside(t, j) || solid(t, j))
}

/// What the potential counts for each character left.
pub open spec fn rate() -> int {
    80
}

impl<'a> Flow<'a> {
    pub open spec fn t(&self) -> Seq<u32> {
        self.x.s()
    }

    /// What follows a node read inside the first `i` collections.
    pub open spec fn k_at(&self, i: int) -> K {
        if i <= 0 {
            self.k@
        } else {
            self.frames@[i - 1].child_k(self.n as int, self.t())
        }
    }

    /// The tokens before it.
    pub open spec fn toks_at(&self, i: int) -> Seq<Tok> {
        if i <= 0 {
            view(self.old@)
        } else {
            self.frames@[i - 1].before()
        }
    }

    pub open spec fn len(&self) -> int {
        self.frames@.len() as int
    }

    pub open spec fn top(&self) -> Frame {
        self.frames@.last()
    }

    /// The tokens written are those that the first `m` collections say.
    pub open spec fn marks(&self, m: int) -> bool {
        let lo = self.old@.len();
        &&& lo <= self.out@.len()
        &&& self.out@.take(lo as int) == self.old@
        &&& self.len() > 0 ==> self.out@.len() > lo
        &&& self.out@.len() > lo ==> is_real(self.out@[lo as int])
        &&& forall|i: int|
            0 <= i < self.len() ==> lo <= (#[trigger] self.frames@[i]).g@.at < self.out@.len()
        &&& forall|i: int|
            0 <= i < m ==> {
                let f = #[trigger] self.frames@[i];
                &&& f.g@.at < f.mark <= self.out@.len()
                &&& view(self.out@.take(f.mark as int)) == f.before()
                &&& f.phase is Item ==> f.g@.at + 1 < f.mark && self.out@[f.mark - 1] is Skip
            }
        &&& forall|i: int, j: int|
            0 <= i < j < self.len() ==> (#[trigger] self.frames@[i]).mark <= (
            #[trigger] self.frames@[j]).g@.at
    }

    /// The first `m` collections wait for a node; the last one may be between two entries.
    #[verifier::opaque]
    pub open spec fn inv(&self, m: int) -> bool {
        &&& self.x.wf()
        &&& self.len() - 1 <= m <= self.len()
        &&& self.marks(m)
        &&& forall|i: int|
            0 <= i < self.len() ==> {
                let f = #[trigger] self.frames@[i];
                &&& f.ok()
                &&& f.g@.ck == dress(f.g@.po, self.k_at(i))
                &&& f.g@.base == self.toks_at(i)
            }
    }

    pub open spec fn ready(&self, m: Next) -> bool {
        match m {
            Next::Fail => true,
            Next::Items(p) => {
                &&& self.len() > 0
                &&& self.inv(self.len() - 1)
                &&& p <= self.t().len()
                &&& view(self.out@) == self.top().opened()
            },
            Next::Node(q) => {
                &&& self.len() > 0
                &&& self.inv(self.len())
                &&& q < self.t().len()
                &&& self.top().mark == self.out@.len()
            },
            Next::Done { j, js, x } => {
                &&& self.inv(self.len())
                &&& self.out@.len() > self.old@.len()
                &&& view(self.out@) == self.toks_at(self.len()) + toks(x@)
                &&& inside(self.t(), j as int)
                &&& js == !is_yaml(x@)
            },
        }
    }

    /// The goal of what is left.
    pub open spec fn goal(&self, m: Next) -> Goal {
        let n = self.n as int;
        match m {
            Next::Fail => none(),
            Next::Items(p) => run(
                items_part(self.top().map, n),
                self.t(),
                p as int,
                pre(self.top().g@.got.items(), self.top().end_k()),
            ),
            Next::Node(q) => run(node_part(true, n), self.t(), q as int, self.k_at(self.len())),
            Next::Done { j, js, x } => self.k_at(self.len())(j as int, seq![Item::Node(x@)]),
        }
    }

    /// What a step needs to know of the stack.
    pub proof fn facts(&self, m: int)
        requires
            self.inv(m),
        ensures
            self.x.wf(),
            self.len() - 1 <= m <= self.len(),
            self.inv(self.len() - 1),
            self.old@.len() <= self.out@.len(),
            self.len() > 0 ==> {
                let f = self.top();
                &&& f.ok()
                &&& f.g@.ck == dress(f.g@.po, self.k_at(self.len() - 1))
                &&& f.g@.base == self.toks_at(self.len() - 1)
                &&& self.out@.len() > self.old@.len()
            },
            self.len() > 0 && m == self.len() ==> view(self.out@.take(self.top().mark as int))
                == self.toks_at(m),
    {
        reveal(Flow::inv);
    }

    /// What the steps left can cost.
    pub open spec fn left(&self, m: Next) -> int {
        let n = self.t().len();
        match m {
            Next::Fail => 0,
            Next::Items(p) => rate() * (n - p) + 16,
            Next::Node(q) => rate() * (n - q),
            Next::Done { j, js, x } => rate() * (n - past(self.t(), j as int)),
        }
    }

    /// The same node.
    pub open spec fn same(&self, b: &Flow) -> bool {
        &&& self.x == b.x
        &&& self.n == b.n
        &&& self.k == b.k
        &&& self.old == b.old
    }
}

// --- Its parts ------------------------------------------------------------------------------------

impl<'a> Flow<'a> {
    fn emit(&mut self, y: Token, Ghost(m): Ghost<int>)
        requires
            old(self).inv(m),
            old(self).len() > 0 || is_real(y),
        ensures
            final(self).inv(m),
            final(self).same(old(self)),
            final(self).frames == old(self).frames,
            final(self).out@ == old(self).out@.push(y),
            view(final(self).out@) == view(old(self).out@) + token_view(y),
            size(final(self).out@) == size(old(self).out@) + token_size(y),
    {
        let ghost a = self.out@;
        self.out.push(y);
        proof {
            reveal(Flow::inv);
            let b = self.out@;
            lemma_view_push(a, y);
            lemma_size_push(a, y);
            assert(b.take(self.old@.len() as int) =~= a.take(self.old@.len() as int));
            assert forall|i: int| 0 <= i < m implies b.take((#[trigger] self.frames@[i]).mark as int)
                == a.take(self.frames@[i].mark as int) by {
                assert(b.take(self.frames@[i].mark as int) =~= a.take(self.frames@[i].mark as int));
            }
            assert forall|i: int| 0 <= i < self.len() implies self.k_at(i) == old(self).k_at(i)
                && self.toks_at(i) == old(self).toks_at(i) by {}
        }
    }

    /// The last collection now waits for the next node with `f`.
    fn wait(&mut self, phase: Phase, pair: bool, start: usize, Ghost(g): Ghost<Open>)
        requires
            old(self).between(),
            ({
                let f = old(self).top();
                let h = Frame { map: f.map, phase, pair, start, mark: old(self).out@.len() as usize, g: Ghost(g) };
                &&& h.same(f)
                &&& h.ok()
                &&& view(old(self).out@) == h.before()
                &&& phase is Item ==> f.g@.at + 1 < old(self).out@.len() && old(self).out@.last() is Skip
            }),
        ensures
            final(self).inv(final(self).len()),
            final(self).same(old(self)),
            final(self).out == old(self).out,
            final(self).len() == old(self).len(),
            final(self).top() == (Frame {
                map: old(self).top().map,
                phase,
                pair,
                start,
                mark: final(self).out@.len() as usize,
                g: Ghost(g),
            }),
            final(self).top().mark == final(self).out@.len(),
    {
        proof {
            reveal(Flow::inv);
        }
        let mark = self.out.len();
        let ghost l = self.len();
        if let Some(f) = self.frames.pop() {
            let h = Frame { map: f.map, phase, pair, start, mark, g: Ghost(g) };
            self.frames.push(h);
        }
        proof {
            assert(self.out@.take(mark as int) =~= self.out@);
            assert forall|i: int| 0 <= i < l - 1 implies self.frames@[i] == old(self).frames@[i] by {}
            assert forall|i: int| 0 <= i < l implies self.k_at(i) == old(self).k_at(i) && self.toks_at(i)
                == old(self).toks_at(i) by {}
        }
    }
}

// --- Between nodes --------------------------------------------------------------------------------

pub proof fn lemma_child_over(f: Frame, n: int, t: Seq<u32>)
    requires
        n >= 0,
    ensures
        entry_end(n, t, f.entry_k(n, t)),
        entry_end(n, t, f.inner_k(n, t)),
        over(true, n, t, f.child_k(n, t)),
{
    let u = f.entry_k(n, t);
    let i = f.inner_k(n, t);
    lemma_entry_end(f.map, n, t, pre(f.g@.got.items(), f.end_k()));
    lemma_entry_end_wrapped(n, t, u, nodes_as_mapping());
    lemma_item_k_over(n, t, f.start as int, u);
    lemma_key_k_over(n, t, i);
    lemma_closed_over(n, t, i, seq![Item::Node(f.g@.key)]);
}

pub proof fn lemma_no_props()
    ensures
        props_of(e()) == no_props(),
        is_props(e()),
        bare(empty_scalar()),
{
}

/// The next word after the end of a node is not before `past`.
pub proof fn lemma_past_end(n: int, t: Seq<u32>, j: int)
    requires
        at_end(t, j),
    ensures
        next_solid(n, t, j) is Some ==> past(t, j) <= next_solid(n, t, j)->0,
        j <= past(t, j) <= t.len(),
{
    lemma_past(t, j);
    if inside(t, j) {
        assert(!starts_line(t, j)) by {
            crate::after::lemma_prop_ends(0, t, j);
        }
        lemma_past_solid(n, t, j);
    } else {
        lemma_cend(whites(), t, j);
        assert(wend(t, j) == j);
        assert(rest_of_line(t, j) is None);
    }
}

pub fn scalar(props: RawProps, text: Vec<u32>, plain: bool) -> (r: Token)
    ensures
        token_view(r) == toks(Node::Scalar { props: props@, text: text@, plain }),
        is_real(r),
        token_size(r) == 1 + props_size(props) + text@.len(),
{
    Token::Scalar { props, text, plain }
}

/// A node that is not written.
pub fn missing() -> (r: Token)
    ensures
        token_view(r) == toks(empty_scalar()),
        is_real(r),
        token_size(r) == 1,
{
    let text: Vec<u32> = Vec::new();
    proof {
        assert(text@ =~= Seq::<u32>::empty());
    }
    scalar(RawProps::none(), text, true)
}

pub fn starts_node(x: &Text, inner: bool, q: usize) -> (r: bool)
    requires
        x.wf(),
    ensures
        r == node_start(inner, x.s(), q as int),
{
    if q >= x.len() {
        return false;
    }
    let c = x.at(q);
    c == 0x2A || c == 0x26 || c == 0x21 || c == 0x22 || c == 0x27 || c == 0x5B || c == 0x7B || is_plain_first(
        x,
        inner,
        q,
    )
}

pub fn is_colon(x: &Text, adj: bool, r: usize) -> (b: bool)
    requires
        x.wf(),
    ensures
        b == colon(adj, x.s(), r as int),
{
    x.is(r, 0x3A) && (adj || !(r + 1 < x.len() && safe_char(true, x.at(r + 1))))
}

impl<'a> Flow<'a> {
    /// The state between two entries.
    pub open spec fn between(&self) -> bool {
        &&& self.inv(self.len() - 1)
        &&& self.len() > 0
    }

    /// What a step that starts at `p` promises.
    pub open spec fn step(&self, old: &Flow, r: (Next, Ghost<nat>), g: Goal, room: int) -> bool {
        self.step_own(old, r, g, room, 0)
    }

    /// The same, where `held` is the size of what was read and is not a token yet.
    pub open spec fn step_own(
        &self,
        old: &Flow,
        r: (Next, Ghost<nat>),
        g: Goal,
        room: int,
        held: nat,
    ) -> bool {
        &&& size(self.out@) <= size(old.out@) + held + r.1@
        &&& self.same(old)
        &&& self.ready(r.0)
        &&& self.goal(r.0) == g
        &&& r.1@ + self.left(r.0) <= if r.0 is Fail {
            room + 100
        } else {
            room
        }
    }

    /// After the `:` before `v`, whose key is `key`.
    #[allow(clippy::collapsible_if)]
    fn value(&mut self, adj: bool, pair: bool, v: usize, Ghost(key): Ghost<Node>) -> (r: (Next, Ghost<nat>))
        requires
            old(self).between(),
            pair == !old(self).top().map,
            view(old(self).out@) == old(self).top().opened() + pair_toks(pair) + toks(key),
            inside(old(self).t(), v as int),
        ensures
            final(self).step(
                old(self),
                r,
                value_rest(
                    adj,
                    old(self).n as int,
                    old(self).t(),
                    v as int,
                    pre(
                        seq![Item::Node(key)],
                        (Frame { pair, ..old(self).top() }).inner_k(old(self).n as int, old(self).t()),
                    ),
                ),
                rate() * (old(self).t().len() - v) + 1,
            ),
    {
        let ghost f = self.top();
        proof {
            self.facts(self.len() - 1);
        }
        self.wait(Phase::Val, pair, 0, Ghost(Open { key, ..f.g@ }));
        let ghost t = self.t();
        let n = self.n;
        proof {
            assert(self.top().inner_k(n as int, t) == (Frame { pair, ..f }).inner_k(n as int, t));
            lemma_past_end(n as int, t, v as int);
        }
        let q = if adj {
            self.x.next_solid(n, v)
        } else {
            self.x.separated(n, v)
        };
        if let Some(q) = q {
            if starts_node(&self.x, true, q) {
                return (Next::Node(q), Ghost(0));
            }
        }
        let ghost m = self.len();
        self.emit(missing(), Ghost(m));
        proof {
            self.facts(m);
            lemma_no_props();
        }
        (Next::Done { j: v, js: false, x: Ghost(empty_scalar()) }, Ghost(1))
    }

    /// An entry that starts at `q` with its key, or with a `:`.
    fn implicit(&mut self, pair: bool, q: usize) -> (r: (Next, Ghost<nat>))
        requires
            old(self).between(),
            pair == !old(self).top().map,
            view(old(self).out@) == old(self).top().opened() + pair_toks(pair),
            q < old(self).t().len(),
        ensures
            final(self).step(
                old(self),
                r,
                implicit_rest(
                    old(self).n as int,
                    old(self).t(),
                    q as int,
                    (Frame { pair, ..old(self).top() }).inner_k(old(self).n as int, old(self).t()),
                ),
                rate() * (old(self).t().len() - q) + 2,
            ),
    {
        let ghost f = self.top();
        let ghost t = self.t();
        proof {
            self.facts(self.len() - 1);
        }
        if is_colon(&self.x, false, q) {
            self.emit(missing(), Ghost(self.len() - 1));
            let (r, Ghost(g)) = self.value(false, pair, q + 1, Ghost(empty_scalar()));
            (r, Ghost(g + 1))
        } else {
            self.wait(Phase::Key, pair, 0, Ghost(f.g@));
            proof {
                assert(self.top().inner_k(self.n as int, t) == (Frame { pair, ..f }).inner_k(self.n as int, t));
            }
            (Next::Node(q), Ghost(0))
        }
    }

    /// After an entry, which ends at `j`: `got` is what the collection has with it.
    fn next(&mut self, j: usize, Ghost(got): Ghost<Got>, Ghost(goal): Ghost<Goal>) -> (r: (
        Next,
        Ghost<nat>,
    ))
        requires
            old(self).between(),
            at_end(old(self).t(), j as int),
            old(self).top().map == (got is Entries),
            ({
                let f = old(self).top();
                &&& view(old(self).out@) == (Frame { g: Ghost(Open { got, ..f.g@ }), ..f }).opened()
                &&& goal == after_entry(
                    f.map,
                    old(self).n as int,
                    old(self).t(),
                    pre(got.items(), f.end_k()),
                )(j as int, e())
            }),
        ensures
            final(self).step(
                old(self),
                r,
                goal,
                rate() * (old(self).t().len() - past(old(self).t(), j as int)) - 40,
            ),
    {
        let ghost f = self.top();
        let ghost t = self.t();
        let ghost n = self.n as int;
        let map = match self.frames.last() {
            Some(f) => f.map,
            None => false,
        };
        proof {
            self.facts(self.len() - 1);
            lemma_past_end(n, t, j as int);
            lemma_after_pre(map, n, t, f.end_k(), got.items(), e(), j as int);
            assert(got.items() + e() =~= got.items());
        }
        let q = match self.x.next_solid(self.n, j) {
            Some(q) => q,
            None => {
                return (Next::Fail, Ghost(0));
            },
        };
        let c = self.x.at(q);
        if c == (if map {
            0x7D
        } else {
            0x5D
        }) {
            let ghost x = with_props(got.node(), props_of(f.g@.po));
            self.close(Ghost(got));
            proof {
                lemma_past_end(n, t, q + 1);
                lemma_collect(got, f.g@.ck, q + 1);
                lemma_dress(f.g@.po, self.k_at(self.len()), q + 1, got.node());
            }
            (Next::Done { j: q + 1, js: true, x: Ghost(x) }, Ghost(1))
        } else if c == 0x2C {
            proof {
                pre_pre(got.items(), e(), f.end_k());
            }
            self.keep(Ghost(got));
            (Next::Items(q + 1), Ghost(0))
        } else {
            (Next::Fail, Ghost(0))
        }
    }

    /// The last collection has `got`, and that is all.
    fn close(&mut self, Ghost(got): Ghost<Got>)
        requires
            old(self).between(),
            old(self).top().map == (got is Entries),
            ({
                let f = old(self).top();
                view(old(self).out@) == (Frame { g: Ghost(Open { got, ..f.g@ }), ..f }).opened()
            }),
        ensures
            final(self).inv(final(self).len()),
            final(self).len() == old(self).len() - 1,
            final(self).same(old(self)),
            final(self).out@.len() > final(self).old@.len(),
            size(final(self).out@) == size(old(self).out@) + 1,
            final(self).k_at(final(self).len()) == old(self).k_at(old(self).len() - 1),
            view(final(self).out@) == final(self).toks_at(final(self).len()) + toks(
                with_props(got.node(), props_of(old(self).top().g@.po)),
            ),
    {
        let ghost f = self.top();
        self.emit(Token::Close, Ghost(self.len() - 1));
        proof {
            reveal(Flow::inv);
        }
        self.frames.pop();
        proof {
            let l = self.len();
            lemma_got_toks(got, props_of(f.g@.po));
            assert(self.k_at(l) == old(self).k_at(l) && self.toks_at(l) == old(self).toks_at(l));
            assert(view(self.out@) =~= self.toks_at(l) + toks(with_props(got.node(), props_of(f.g@.po))));
            assert forall|i: int| 0 <= i < l implies self.frames@[i] == old(self).frames@[i] by {}
            assert forall|i: int| 0 <= i < l implies self.k_at(i) == old(self).k_at(i) && self.toks_at(i)
                == old(self).toks_at(i) by {}
        }
    }

    /// The last collection has `got`.
    fn keep(&mut self, Ghost(got): Ghost<Got>)
        requires
            old(self).between(),
            old(self).top().map == (got is Entries),
        ensures
            final(self).inv(final(self).len() - 1),
            final(self).len() == old(self).len(),
            final(self).same(old(self)),
            final(self).out == old(self).out,
            final(self).top() == ({
                let f = old(self).top();
                Frame { phase: Phase::Key, pair: !f.map, g: Ghost(Open { got, ..f.g@ }), ..f }
            }),
    {
        proof {
            reveal(Flow::inv);
        }
        let ghost l = self.len();
        if let Some(f) = self.frames.pop() {
            let ghost o = f.g@;
            let h = Frame { phase: Phase::Key, pair: !f.map, g: Ghost(Open { got, ..o }), ..f };
            self.frames.push(h);
        }
        proof {
            assert forall|i: int| 0 <= i < l - 1 implies self.frames@[i] == old(self).frames@[i] by {}
            assert forall|i: int| 0 <= i < l implies self.k_at(i) == old(self).k_at(i) && self.toks_at(i)
                == old(self).toks_at(i) by {}
        }
    }
}

// --- Entries --------------------------------------------------------------------------------------

impl<'a> Flow<'a> {
    /// What the last collection has when its entry `key` and `value` is over.
    pub open spec fn got_with(&self, pair: bool, key: Node, value: Node) -> Got {
        if pair {
            self.top().g@.got.node_push(pair_node(key, value))
        } else {
            self.top().g@.got.entry_push(key, value)
        }
    }

    /// After a key and its value, which ends at `j`.
    fn finish(&mut self, pair: bool, j: usize, Ghost(key): Ghost<Node>, Ghost(value): Ghost<Node>) -> (r: (
        Next,
        Ghost<nat>,
    ))
        requires
            old(self).between(),
            pair == !old(self).top().map,
            at_end(old(self).t(), j as int),
            view(old(self).out@) == old(self).top().opened() + pair_toks(pair) + toks(key) + toks(value),
        ensures
            final(self).step(
                old(self),
                r,
                (Frame { pair, ..old(self).top() }).inner_k(old(self).n as int, old(self).t())(
                    j as int,
                    seq![Item::Node(key), Item::Node(value)],
                ),
                rate() * (old(self).t().len() - past(old(self).t(), j as int)) - 20,
            ),
    {
        let ghost f = self.top();
        let ghost got = self.got_with(pair, key, value);
        let ghost n = self.n as int;
        let ghost t = self.t();
        let ghost w = pre(f.g@.got.items(), f.end_k());
        let ghost o = seq![Item::Node(key), Item::Node(value)];
        let ghost goal = (Frame { pair, ..f }).inner_k(n, t)(j as int, o);
        proof {
            self.facts(self.len() - 1);
            lemma_past_end(n, t, j as int);
            lemma_after_pre(f.map, n, t, f.end_k(), got.items(), e(), j as int);
            assert(got.items() + e() =~= got.items());
            if pair {
                let y = pair_node(key, value);
                lemma_pair(key, value, f.entry_k(n, t), j as int);
                lemma_got_node(f.g@.got, y);
                lemma_after_pre(f.map, n, t, f.end_k(), f.g@.got.items(), seq![Item::Node(y)], j as int);
                assert(f.opened() + pair_toks(pair) + toks(key) + toks(value) + seq![Tok::Close]
                    =~= f.g@.base + opening(f.map, props_of(f.g@.po)) + got.toks());
            } else {
                lemma_got_entry(f.g@.got, key, value);
                lemma_after_pre(f.map, n, t, f.end_k(), f.g@.got.items(), o, j as int);
                assert(f.opened() + pair_toks(pair) + toks(key) + toks(value) =~= f.g@.base + opening(
                    f.map,
                    props_of(f.g@.po),
                ) + got.toks());
            }
        }
        if pair {
            self.emit(Token::Close, Ghost(self.len() - 1));
        }
        let (r, Ghost(g)) = self.next(j, Ghost(got), Ghost(goal));
        (r, Ghost(g + 1))
    }

    /// An entry at `q`.
    fn entry(&mut self, q: usize) -> (r: (Next, Ghost<nat>))
        requires
            old(self).between(),
            q < old(self).t().len(),
            view(old(self).out@) == old(self).top().opened(),
        ensures
            final(self).step(
                old(self),
                r,
                run(
                    entry_part(old(self).top().map, old(self).n as int),
                    old(self).t(),
                    q as int,
                    old(self).top().entry_k(old(self).n as int, old(self).t()),
                ),
                rate() * (old(self).t().len() - q) + 8,
            ),
    {
        let ghost f = self.top();
        let ghost n = self.n as int;
        let ghost t = self.t();
        let ghost u = f.entry_k(n, t);
        proof {
            self.facts(self.len() - 1);
            lemma_child_over(f, n, t);
            if f.map {
                run_map_entry(n, t, q as int, u);
            } else {
                run_seq_entry(n, t, q as int, u);
            }
        }
        let map = match self.frames.last() {
            Some(f) => f.map,
            None => false,
        };
        let asked = if self.x.is(q, 0x3F) {
            self.x.separated(self.n, q + 1)
        } else {
            None
        };
        if let Some(z) = asked {
            let ghost i = (Frame { pair: !map, ..f }).inner_k(n, t);
            if !map {
                self.emit(Token::Open { map: true, props: RawProps::none() }, Ghost(self.len() - 1));
            } else {
                proof {
                    assert(f.opened() + pair_toks(false) =~= f.opened());
                }
            }
            if is_colon(&self.x, false, z) || starts_node(&self.x, true, z) {
                let (r, Ghost(g)) = self.implicit(!map, z);
                (r, Ghost(g + 1))
            } else if self.x.solid(z) {
                self.emit(missing(), Ghost(self.len() - 1));
                self.emit(missing(), Ghost(self.len() - 1));
                proof {
                    lemma_past_end(n, t, z as int);
                }
                let (r, Ghost(g)) = self.finish(!map, z, Ghost(empty_scalar()), Ghost(empty_scalar()));
                (r, Ghost(g + 3))
            } else {
                (Next::Fail, Ghost(1))
            }
        } else if map || is_colon(&self.x, false, q) {
            if !map {
                self.emit(Token::Open { map: true, props: RawProps::none() }, Ghost(self.len() - 1));
            } else {
                proof {
                    assert(f.opened() + pair_toks(false) =~= f.opened());
                }
            }
            let (r, Ghost(g)) = self.implicit(!map, q);
            (r, Ghost(g + 1))
        } else {
            proof {
                self.lemma_top_at();
            }
            self.emit(Token::Skip, Ghost(self.len() - 1));
            proof {
                self.facts(self.len() - 1);
                assert(f.opened() + Seq::<Tok>::empty() =~= f.opened());
            }
            self.wait(Phase::Item, false, q, Ghost(f.g@));
            (Next::Node(q), Ghost(1))
        }
    }

    proof fn lemma_top_at(&self)
        requires
            self.between(),
        ensures
            self.top().g@.at < self.out@.len(),
    {
        reveal(Flow::inv);
    }

    /// Another entry, or the end.
    fn items(&mut self, p: usize) -> (r: (Next, Ghost<nat>))
        requires
            old(self).ready(Next::Items(p)),
        ensures
            final(self).step(
                old(self),
                r,
                old(self).goal(Next::Items(p)),
                old(self).left(Next::Items(p)) - 2,
            ),
    {
        let ghost f = self.top();
        let ghost n = self.n as int;
        let ghost t = self.t();
        let ghost w = pre(f.g@.got.items(), f.end_k());
        proof {
            self.facts(self.len() - 1);
            run_items(f.map, n, t, p as int, w);
        }
        let map = match self.frames.last() {
            Some(f) => f.map,
            None => false,
        };
        let q = match self.x.next_solid(self.n, p) {
            Some(q) => q,
            None => {
                return (Next::Fail, Ghost(0));
            },
        };
        if self.x.at(q) == (if map {
            0x7D
        } else {
            0x5D
        }) {
            let ghost got = f.g@.got;
            self.close(Ghost(got));
            proof {
                assert(got.items() + e() =~= got.items());
                lemma_past_end(n, t, q + 1);
                lemma_collect(got, f.g@.ck, q + 1);
                lemma_dress(f.g@.po, self.k_at(self.len()), q + 1, got.node());
            }
            (
                Next::Done {
                    j: q + 1,
                    js: true,
                    x: Ghost(with_props(f.g@.got.node(), props_of(f.g@.po))),
                },
                Ghost(1),
            )
        } else {
            self.entry(q)
        }
    }

    /// After a node.
    fn done(&mut self, j: usize, js: bool, Ghost(x): Ghost<Node>) -> (r: (Next, Ghost<nat>))
        requires
            old(self).ready(Next::Done { j, js, x: Ghost(x) }),
            old(self).len() > 0,
        ensures
            final(self).step(
                old(self),
                r,
                old(self).goal(Next::Done { j, js, x: Ghost(x) }),
                old(self).left(Next::Done { j, js, x: Ghost(x) }) - 10,
            ),
    {
        let ghost f = self.top();
        proof {
            self.facts(self.len());
        }
        let (phase, pair, start) = match self.frames.last() {
            Some(f) => (f.phase, f.pair, f.start),
            None => {
                return (Next::Fail, Ghost(0));
            },
        };
        match phase {
            Phase::Item => self.done_item(j, js, start, Ghost(x)),
            Phase::Key => self.done_key(j, js, pair, Ghost(x)),
            Phase::Val => {
                proof {
                    assert(seq![Item::Node(f.g@.key)] + seq![Item::Node(x)] =~= seq![
                        Item::Node(f.g@.key),
                        Item::Node(x),
                    ]);
                }
                self.finish(pair, j, Ghost(f.g@.key), Ghost(x))
            },
        }
    }

    #[allow(clippy::collapsible_if)]
    fn done_key(&mut self, j: usize, js: bool, pair: bool, Ghost(x): Ghost<Node>) -> (r: (Next, Ghost<nat>))
        requires
            old(self).ready(Next::Done { j, js, x: Ghost(x) }),
            old(self).len() > 0,
            old(self).top().phase is Key,
            old(self).top().pair == pair,
        ensures
            final(self).step(
                old(self),
                r,
                old(self).goal(Next::Done { j, js, x: Ghost(x) }),
                old(self).left(Next::Done { j, js, x: Ghost(x) }) - 10,
            ),
    {
        let ghost f = self.top();
        let ghost n = self.n as int;
        let ghost t = self.t();
        let ghost o = seq![Item::Node(x)];
        proof {
            self.facts(self.len());
            lemma_past_end(n, t, j as int);
            assert(one_node(o) && js == is_node(false, false, o));
            assert(self.k_at(self.len()) == key_k(n, t, f.inner_k(n, t)));
            assert((Frame { pair, ..f }) == f);
        }
        if let Some(r) = self.x.next_solid(self.n, j) {
            if is_colon(&self.x, js, r) {
                return self.value(js, pair, r + 1, Ghost(x));
            }
        }
        self.emit(missing(), Ghost(self.len() - 1));
        proof {
            assert(o + seq![empty_item()] =~= seq![Item::Node(x), Item::Node(empty_scalar())]);
        }
        let (r, Ghost(g)) = self.finish(pair, j, Ghost(x), Ghost(empty_scalar()));
        (r, Ghost(g + 1))
    }

    fn done_item(&mut self, j: usize, js: bool, start: usize, Ghost(x): Ghost<Node>) -> (r: (
        Next,
        Ghost<nat>,
    ))
        requires
            old(self).ready(Next::Done { j, js, x: Ghost(x) }),
            old(self).len() > 0,
            old(self).top().phase is Item,
            old(self).top().start == start,
        ensures
            final(self).step(
                old(self),
                r,
                old(self).goal(Next::Done { j, js, x: Ghost(x) }),
                old(self).left(Next::Done { j, js, x: Ghost(x) }) - 10,
            ),
    {
        let ghost f = self.top();
        let ghost n = self.n as int;
        let ghost t = self.t();
        let ghost o = seq![Item::Node(x)];
        let ghost u = f.entry_k(n, t);
        let ghost goal = self.goal(Next::Done { j, js, x: Ghost(x) });
        proof {
            self.facts(self.len());
            lemma_past_end(n, t, j as int);
            assert(one_node(o) && js == is_node(false, false, o));
            assert(self.k_at(self.len()) == item_k(n, t, start as int, u));
        }
        let w = self.x.wend(j);
        let near = (start > w || w - start <= 1024) && (start > j || self.x.one_line(start, j));
        if near && is_colon(&self.x, js, w) {
            proof {
                assert(one_line(t, start as int, j as int));
                assert(is_pair_key(js, t, start as int, j as int));
                assert(goal == value_rest(js, n, t, w + 1, pre(o, wrapped(nodes_as_mapping(), u))));
            }
            self.pair_up(Ghost(x));
            proof {
                lemma_colon_next(n, t, j as int);
                assert(inside(t, w + 1));
                assert((Frame { pair: true, ..f }).inner_k(n, t) == wrapped(nodes_as_mapping(), u));
            }
            self.value(js, true, w + 1, Ghost(x))
        } else {
            let ghost got = f.g@.got.node_push(x);
            proof {
                assert(!is_pair_key(js, t, start as int, j as int));
                assert(goal == u(j as int, o));
                lemma_got_node(f.g@.got, x);
                lemma_after_pre(f.map, n, t, f.end_k(), f.g@.got.items(), o, j as int);
                lemma_after_pre(f.map, n, t, f.end_k(), got.items(), e(), j as int);
                assert(got.items() + e() =~= got.items());
                assert(f.opened() + toks(x) =~= f.g@.base + opening(f.map, props_of(f.g@.po)) + got.toks());
            }
            self.next(j, Ghost(got), Ghost(goal))
        }
    }

    /// The node read is the key of a pair: the pair starts before it.
    #[verifier::spinoff_prover]
    fn pair_up(&mut self, Ghost(x): Ghost<Node>)
        requires
            old(self).inv(old(self).len()),
            old(self).len() > 0,
            old(self).top().phase is Item,
            view(old(self).out@) == old(self).top().opened() + toks(x),
        ensures
            final(self).between(),
            final(self).same(old(self)),
            final(self).frames == old(self).frames,
            final(self).out@.len() == old(self).out@.len(),
            size(final(self).out@) == size(old(self).out@),
            view(final(self).out@) == old(self).top().opened() + pair_toks(true) + toks(x),
    {
        hide(view);
        hide(toks);
        let ghost a = self.out@;
        let ghost f = self.top();
        proof {
            reveal(Flow::inv);
            assert(self.toks_at(self.len()) == f.opened());
            assert(view(a.take(f.mark as int)) == f.opened());
        }
        let i = match self.frames.last() {
            Some(f) => f.mark - 1,
            None => 0,
        };
        let y = Token::Open { map: true, props: RawProps::none() };
        self.out.set(i, y);
        proof {
            let b = self.out@;
            let lo = self.old@.len() as int;
            lemma_slot(a, i as int, f.opened(), toks(x));
            lemma_size_set(a, i as int, y);
            assert(b.take(lo) =~= a.take(lo));
            assert forall|k: int| 0 <= k < self.len() - 1 implies b.take(
                (#[trigger] self.frames@[k]).mark as int,
            ) == a.take(self.frames@[k].mark as int) by {
                assert(self.frames@[k].mark <= self.frames@[self.len() - 1].g@.at);
                assert(b.take(self.frames@[k].mark as int) =~= a.take(self.frames@[k].mark as int));
            }
            assert forall|k: int| 0 <= k < self.len() implies self.k_at(k) == old(self).k_at(k)
                && self.toks_at(k) == old(self).toks_at(k) by {}
        }
    }
}

/// A mapping opens before what comes after `p`.
pub proof fn lemma_slot(a: Seq<Token>, i: int, p: Seq<Tok>, q: Seq<Tok>)
    requires
        0 <= i < a.len(),
        a[i] is Skip,
        view(a.take(i + 1)) == p,
        view(a) == p + q,
    ensures
        forall|y: Token| #[trigger] view(a.update(i, y)) == p + token_view(y) + q,
{
    assert forall|y: Token| #[trigger] view(a.update(i, y)) == p + token_view(y) + q by {
        lemma_view_set(a, i, y);
        assert(a.take(i + 1) =~= a.take(i).push(a[i]));
        lemma_view_push(a.take(i), a[i]);
        assert(view(a.take(i)) =~= p);
        assert(view(a) =~= p + view(a.skip(i + 1)));
        assert(view(a.skip(i + 1)) =~= (p + q).skip(p.len() as int));
        assert(q =~= (p + q).skip(p.len() as int));
    }
}

/// A `:` after white space is the next word.
proof fn lemma_colon_next(n: int, t: Seq<u32>, j: int)
    requires
        0 <= j <= t.len(),
        colon(true, t, wend(t, j)),
    ensures
        next_solid(n, t, j) == Some(wend(t, j)),
{
    lemma_cend(whites(), t, j);
    let w = wend(t, j);
    if solid(t, j) {
        assert(w == j);
    } else {
        assert(w > j);
        assert(rest_of_line(t, j) is None);
    }
}

// --- Nodes ----------------------------------------------------------------------------------------

impl<'a> Flow<'a> {
    /// The state before a node whose tokens come next.
    pub open spec fn fresh(&self) -> bool {
        &&& self.inv(self.len())
        &&& view(self.out@) == self.toks_at(self.len())
    }

    /// A scalar with the properties `own`, which ends at `j`.
    fn give(&mut self, j: usize, js: bool, own: Own, text: Vec<u32>, Ghost(c): Ghost<Seq<u32>>) -> (r: Next)
        requires
            old(self).fresh(),
            own.wf(),
            inside(old(self).t(), j as int),
            text@ == joined(c),
        ensures
            final(self).same(old(self)),
            final(self).ready(r),
            r == (Next::Done {
                j,
                js,
                x: Ghost(with_props(scalar_of(c, !js), props_of(own.items@))),
            }),
            final(self).goal(r) == dress(own.items@, old(self).k_at(old(self).len()))(
                j as int,
                seq![Item::Node(scalar_of(c, !js))],
            ),
            size(final(self).out@) == size(old(self).out@) + 1 + own.size() + text@.len(),
    {
        let ghost x = with_props(scalar_of(c, !js), props_of(own.items@));
        let ghost l = self.len();
        proof {
            self.facts(l);
            lemma_dress(own.items@, self.k_at(l), j as int, scalar_of(c, !js));
        }
        self.emit(scalar(own.props, text, !js), Ghost(l));
        proof {
            self.facts(l);
        }
        Next::Done { j, js, x: Ghost(x) }
    }

    /// The content at `q` of a node with the properties `own`.
    fn content(&mut self, inner: bool, q: usize, own: Own) -> (r: (Next, Ghost<nat>))
        requires
            old(self).fresh(),
            own.wf(),
            q < old(self).t().len(),
            over(inner, old(self).n as int, old(self).t(), old(self).k_at(old(self).len())),
        ensures
            final(self).step_own(
                old(self),
                r,
                content_rest(
                    inner,
                    old(self).n as int,
                    old(self).t(),
                    q as int,
                    dress(own.items@, old(self).k_at(old(self).len())),
                ),
                rate() * (old(self).t().len() - q) - 20,
                own.size(),
            ),
    {
        let ghost n = self.n as int;
        let ghost t = self.t();
        let ghost l = self.len();
        let ghost kk = dress(own.items@, self.k_at(l));
        proof {
            self.facts(l);
            lemma_dress_over(inner, n, t, own.items@, self.k_at(l));
            assert forall|o: Seq<Item>| #[trigger]
                plain_over(inner, n, t, pre(o, wrapped(as_scalar(true), kk))) by {
                lemma_scalar_over(inner, n, t, kk, o);
            }
            lemma_scalar_over(inner, n, t, kk, e());
        }
        let c = self.x.at(q);
        if c == 0x5B || c == 0x7B {
            self.open(c == 0x7B, own);
            proof {
                lemma_got_empty(c == 0x7B);
            }
            (Next::Items(q + 1), Ghost(1))
        } else if c == 0x22 || c == 0x27 {
            let (r, Ghost(g)) = quoted(
                &self.x,
                c == 0x22,
                self.n,
                q + 1,
                Ghost(wrapped(as_scalar(false), kk)),
            );
            match r {
                Some((j, raw)) => {
                    let ghost raw0 = raw@;
                    let (text, Ghost(g1)) = join(raw);
                    proof {
                        lemma_as_scalar(false, kk, j as int, raw0);
                        lemma_past(t, j as int);
                    }
                    let r = self.give(j, true, own, text, Ghost(raw0));
                    (r, Ghost(g + g1 + 1))
                },
                None => (Next::Fail, Ghost(g)),
            }
        } else if is_plain_first(&self.x, inner, q) {
            let (j, raw, Ghost(g)) = plain(
                &self.x,
                inner,
                self.n,
                q,
                Ghost(wrapped(as_scalar(true), kk)),
            );
            let ghost raw0 = raw@;
            let (text, Ghost(g1)) = join(raw);
            proof {
                lemma_as_scalar(true, kk, j as int, raw0);
                lemma_past(t, j as int);
            }
            let r = self.give(j, false, own, text, Ghost(raw0));
            (r, Ghost(g + g1 + 1))
        } else {
            (Next::Fail, Ghost(0))
        }
    }

    /// A collection starts, after its `[` or `{`.
    fn open(&mut self, map: bool, own: Own)
        requires
            old(self).fresh(),
            own.wf(),
        ensures
            final(self).same(old(self)),
            final(self).len() == old(self).len() + 1,
            final(self).inv(final(self).len() - 1),
            view(final(self).out@) == final(self).top().opened(),
            final(self).top().map == map,
            size(final(self).out@) == size(old(self).out@) + 1 + own.size(),
            final(self).top().g@.got == Got::empty(map),
            final(self).top().g@.ck == dress(own.items@, old(self).k_at(old(self).len())),
    {
        let ghost l = self.len();
        let ghost g = Open {
            ck: dress(own.items@, self.k_at(l)),
            po: own.items@,
            got: Got::empty(map),
            key: empty_scalar(),
            base: self.toks_at(l),
            at: self.out@.len() as int,
        };
        self.emit(Token::Open { map, props: own.props }, Ghost(l));
        proof {
            reveal(Flow::inv);
            lemma_got_empty(map);
        }
        let mark = self.out.len();
        self.frames.push(
            Frame { map, phase: Phase::Key, pair: !map, start: 0, mark, g: Ghost(g) },
        );
        proof {
            assert(view(self.out@) =~= self.top().opened());
            assert forall|i: int| 0 <= i < l implies self.frames@[i] == old(self).frames@[i] by {}
            assert forall|i: int| 0 <= i <= l implies self.k_at(i) == old(self).k_at(i) && self.toks_at(i)
                == old(self).toks_at(i) by {}
        }
    }

    /// The node at `q`.
    fn node(&mut self, inner: bool, q: usize) -> (r: (Next, Ghost<nat>))
        requires
            old(self).fresh(),
            q < old(self).t().len(),
            over(inner, old(self).n as int, old(self).t(), old(self).k_at(old(self).len())),
        ensures
            final(self).step(
                old(self),
                r,
                node_rest(
                    inner,
                    old(self).n as int,
                    old(self).t(),
                    q as int,
                    old(self).k_at(old(self).len()),
                ),
                rate() * (old(self).t().len() - q) - 10,
            ),
    {
        let ghost n = self.n as int;
        let ghost t = self.t();
        let ghost l = self.len();
        let ghost kk = self.k_at(l);
        proof {
            self.facts(l);
        }
        let c = self.x.at(q);
        if c == 0x2A {
            let (r, Ghost(g)) = name(&self.x, q);
            match r {
                Some((j, a)) => {
                    let ghost x = Node::Alias(a@);
                    self.emit(Token::Alias(a), Ghost(l));
                    proof {
                        self.facts(l);
                        lemma_past(t, j as int);
                    }
                    (Next::Done { j, js: false, x: Ghost(x) }, Ghost(g + 1))
                },
                None => (Next::Fail, Ghost(g)),
            }
        } else if c == 0x21 || c == 0x26 {
            let (r, Ghost(g)) = prop(&self.x, q);
            match r {
                Some((j, x)) => {
                    let own = Own::new();
                    proof {
                        lemma_props_items(t, q as int, n);
                    }
                    let own = own.push(x);
                    proof {
                        assert(own.items@ =~= seq![(prop_at(t, q as int)->0).1]);
                    }
                    let (r, Ghost(g1)) = self.props(inner, c, j, own, Ghost(q as int));
                    (r, Ghost(g + g1))
                },
                None => (Next::Fail, Ghost(g)),
            }
        } else {
            let own = Own::new();
            self.content(inner, q, own)
        }
    }

    /// After the property at `q`, which started with `c`: another, or the content.
    #[allow(clippy::collapsible_if)]
    fn props(&mut self, inner: bool, c: u32, j: usize, own: Own, Ghost(q): Ghost<int>) -> (r: (
        Next,
        Ghost<nat>,
    ))
        requires
            old(self).fresh(),
            own.wf(),
            0 <= q < j <= old(self).t().len(),
            old(self).t()[q] == c,
            c == 0x21 || c == 0x26,
            prop_at(old(self).t(), q) is Some,
            (prop_at(old(self).t(), q)->0).0 == j,
            own.items@ == seq![(prop_at(old(self).t(), q)->0).1],
            over(inner, old(self).n as int, old(self).t(), old(self).k_at(old(self).len())),
        ensures
            final(self).step_own(
                old(self),
                r,
                node_rest(inner, old(self).n as int, old(self).t(), q, old(self).k_at(old(self).len())),
                rate() * (old(self).t().len() - j) + 1,
                own.size(),
            ),
    {
        let ghost n = self.n as int;
        let ghost t = self.t();
        let ghost l = self.len();
        let ghost kk = self.k_at(l);
        proof {
            self.facts(l);
            lemma_props_items(t, q, n);
            lemma_prop_at(t, q);
        }
        if let Some(z) = self.x.separated(self.n, j) {
            if z < self.x.len() && self.x.at(z) != c && (self.x.at(z) == 0x21 || self.x.at(z) == 0x26) {
                let (r, Ghost(g)) = prop(&self.x, z);
                return match r {
                    Some((j2, x)) => {
                        proof {
                            lemma_two_props(t, q, z as int);
                        }
                        let ghost a = own.items@;
                        let own = own.push(x);
                        proof {
                            assert(own.items@ =~= seq![a[0], x@]);
                        }
                        let (r, Ghost(g1)) = self.after(inner, j2, own);
                        (r, Ghost(g + g1))
                    },
                    None => {
                        // Not a property, and nothing else starts with its mark.
                        (Next::Fail, Ghost(g))
                    },
                };
            }
        }
        self.after(inner, j, own)
    }

    /// `after_props`.
    #[allow(clippy::collapsible_if)]
    fn after(&mut self, inner: bool, j: usize, own: Own) -> (r: (Next, Ghost<nat>))
        requires
            old(self).fresh(),
            own.wf(),
            own.items@.len() > 0,
            inside(old(self).t(), j as int),
            over(inner, old(self).n as int, old(self).t(), old(self).k_at(old(self).len())),
        ensures
            final(self).step_own(
                old(self),
                r,
                after_props(
                    inner,
                    old(self).n as int,
                    old(self).t(),
                    j as int,
                    own.items@,
                    old(self).k_at(old(self).len()),
                ),
                rate() * (old(self).t().len() - j) + 1,
                own.size(),
            ),
    {
        let ghost n = self.n as int;
        let ghost t = self.t();
        let ghost l = self.len();
        let ghost kk = self.k_at(l);
        let ghost po = own.items@;
        proof {
            self.facts(l);
            lemma_past(t, j as int);
        }
        if let Some(z) = self.x.separated(self.n, j) {
            if starts_node(&self.x, inner, z) {
                return self.content(inner, z, own);
            }
        }
        let text: Vec<u32> = Vec::new();
        proof {
            assert(text@ =~= joined(Seq::empty()));
            lemma_dress(po, kk, j as int, empty_scalar());
        }
        let r = self.give(j, false, own, text, Ghost(Seq::empty()));
        (r, Ghost(1))
    }
}

/// Two properties with different marks are of different kinds.
proof fn lemma_two_props(t: Seq<u32>, q: int, z: int)
    requires
        prop_at(t, q) is Some,
        prop_at(t, z) is Some,
        t[q] != t[z],
    ensures
        crate::after::fits(seq![(prop_at(t, q)->0).1], (prop_at(t, z)->0).1),
{
}

// --- The whole node -------------------------------------------------------------------------------

/// `b` is `a` and then the tokens of the node `y`.
pub open spec fn appended(a: Seq<Token>, b: Seq<Token>, y: Node) -> bool {
    &&& a.len() < b.len()
    &&& b.take(a.len() as int) == a
    &&& is_real(b[a.len() as int])
    &&& view(b) == view(a) + toks(y)
}

/// What reading a node that starts at `q` gives: where it ends, the tokens and the node.
pub struct Got1 {
    pub end: Option<usize>,
    pub out: Vec<Token>,
    pub node: Ghost<Node>,
    pub cost: Ghost<nat>,
}

pub open spec fn read_ok(t: Seq<u32>, q: int, a: Seq<Token>, k: K, goal: Goal, r: Got1) -> bool {
    &&& size(r.out@) <= size(a) + r.cost@
    &&& match r.end {
        Some(j) => {
            &&& goal == k(j as int, seq![Item::Node(r.node@)])
            &&& appended(a, r.out@, r.node@)
            &&& inside(t, j as int)
            &&& r.cost@ <= rate() * (past(t, j as int) - q)
        },
        None => goal == none() && r.cost@ <= rate() * (t.len() - q) + 100,
    }
}

impl<'a> Flow<'a> {
    fn start(x: Text<'a>, n: usize, out: Vec<Token>, Ghost(k): Ghost<K>) -> (r: Flow<'a>)
        requires
            x.wf(),
        ensures
            r.x == x,
            r.n == n,
            r.k@ == k,
            r.old@ == out@,
            r.out@ == out@,
            r.len() == 0,
            r.fresh(),
    {
        let ghost a = out@;
        let f = Flow { x, n, out, frames: Vec::new(), k: Ghost(k), old: Ghost(a) };
        proof {
            reveal(Flow::inv);
            assert(a.take(a.len() as int) =~= a);
        }
        f
    }

    proof fn lemma_left(&self, m: Next)
        requires
            self.ready(m),
            !(m is Fail),
        ensures
            self.left(m) >= 0,
            self.x.wf(),
    {
        match m {
            Next::Done { j, .. } => {
                self.facts(self.len());
                lemma_past_end(0, self.t(), j as int);
            },
            Next::Items(_) => {
                self.facts(self.len() - 1);
            },
            Next::Node(_) => {
                self.facts(self.len());
            },
            Next::Fail => {},
        }
    }

    /// Everything from the state `first` on.
    fn finish_all(self, first: Next, Ghost(q): Ghost<int>, Ghost(g): Ghost<nat>) -> (r: Got1)
        requires
            self.ready(first),
            self.x.wf(),
            size(self.out@) <= size(self.old@) + g,
            first is Fail ==> g <= rate() * (self.t().len() - q) + 100,
            !(first is Fail) ==> g + self.left(first) <= rate() * (self.t().len() - q),
        ensures
            read_ok(self.t(), q, self.old@, self.k@, self.goal(first), r),
    {
        let mut f = self;
        let mut m = first;
        let ghost mut cost = g;
        let ghost goal = self.goal(first);
        let ghost t = self.t();
        loop
            invariant
                f.same(&self),
                size(f.out@) <= size(self.old@) + cost,
                t == self.t(),
                f.ready(m),
                f.x.wf(),
                f.goal(m) == goal,
                goal == self.goal(first),
                m is Fail ==> cost <= rate() * (t.len() - q) + 100,
                !(m is Fail) ==> cost + f.left(m) <= rate() * (t.len() - q),
            decreases
                if m is Fail {
                    0
                } else {
                    1 + f.left(m)
                },
        {
            proof {
                if !(m is Fail) {
                    f.lemma_left(m);
                }
            }
            match m {
                Next::Fail => {
                    return Got1 { end: None, out: f.out, node: Ghost(empty_scalar()), cost: Ghost(cost) };
                },
                Next::Items(p) => {
                    let (r, Ghost(g)) = f.items(p);
                    m = r;
                    proof {
                        cost = cost + g + 1;
                    }
                },
                Next::Node(q) => {
                    proof {
                        f.facts(f.len());
                        assert(f.out@.take(f.out@.len() as int) =~= f.out@);
                        lemma_child_over(f.top(), f.n as int, t);
                        run_flow_node(true, f.n as int, t, q as int, f.k_at(f.len()));
                    }
                    let (r, Ghost(g)) = f.node(true, q);
                    m = r;
                    proof {
                        cost = cost + g + 1;
                    }
                },
                Next::Done { j, js, x } => {
                    if f.frames.is_empty() {
                        proof {
                            reveal(Flow::inv);
                        }
                        return Got1 { end: Some(j), out: f.out, node: x, cost: Ghost(cost) };
                    }
                    let (r, Ghost(g)) = f.done(j, js, x);
                    m = r;
                    proof {
                        cost = cost + g + 1;
                    }
                },
            }
            proof {
                if !(m is Fail) {
                    f.lemma_left(m);
                }
            }
        }
    }
}

/// The flow node at `q` of a block, `node_rest`, before `k`.
pub fn flow_node(x: &Text, n: usize, q: usize, out: Vec<Token>, Ghost(k): Ghost<K>) -> (r: Got1)
    requires
        x.wf(),
        q < x.s().len(),
        over(false, n as int, x.s(), k),
    ensures
        read_ok(x.s(), q as int, out@, k, node_rest(false, n as int, x.s(), q as int, k), r),
{
    let mut f = Flow::start(*x, n, out, Ghost(k));
    let (m, Ghost(g)) = f.node(false, q);
    f.finish_all(m, Ghost(q as int), Ghost(g))
}

/// The same for its content only, `content_rest`.
pub fn flow_content(x: &Text, n: usize, q: usize, out: Vec<Token>, Ghost(k): Ghost<K>) -> (r: Got1)
    requires
        x.wf(),
        q < x.s().len(),
        over(false, n as int, x.s(), k),
    ensures
        read_ok(x.s(), q as int, out@, k, content_rest(false, n as int, x.s(), q as int, k), r),
{
    let mut f = Flow::start(*x, n, out, Ghost(k));
    let own = Own::new();
    let (m, Ghost(g)) = f.content(false, q, own);
    f.finish_all(m, Ghost(q as int), Ghost(g))
}

} // verus!
