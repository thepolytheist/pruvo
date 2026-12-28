//! Reading a block node, with a stack of the collections that are open in place of recursion.
//!
//! As in [`crate::mflow`], each step keeps the goal of what is left to read equal to the goal of the node, and
//! the tokens written those of what was read. A flow node in a block is read whole by [`crate::mflow`].

#[cfg(verus_only)]
use crate::after::*;
#[cfg(verus_only)]
use crate::again::*;
use crate::bgoals::Wait;
#[cfg(verus_only)]
use crate::bgoals::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::block::*;
use crate::chars::*;
#[cfg(verus_only)]
use crate::coll::*;
#[cfg(verus_only)]
use crate::flow::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::goals::*;
use crate::lit::block_scalar;
use crate::mflow::*;
use crate::names::*;
#[cfg(verus_only)]
use crate::node::*;
#[cfg(verus_only)]
use crate::oneline::*;
#[cfg(verus_only)]
use crate::props::*;
#[cfg(verus_only)]
use crate::rest::*;
use crate::run::K;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use crate::scalars::*;
use crate::table::*;
use crate::tok::*;
#[cfg(verus_only)]
use crate::word::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::Ctx;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use pruvo_yaml_spec::tree::{Item, Node};
use vstd::prelude::*;

verus! {

broadcast use sets;

// --- Properties of a node that is written ---------------------------------------------------------

/// Gives the node `x`, whose first token is at `at`, the properties `props`.
fn dress_token(out: &mut Vec<Token>, at: usize, props: RawProps, Ghost(x): Ghost<Node>)
    requires
        at < old(out)@.len(),
        view(old(out)@) == view(old(out)@.take(at as int)) + toks(x),
        is_real(old(out)@[at as int]),
        !(x is Alias),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@.take(at as int) == old(out)@.take(at as int),
        view(final(out)@) == view(old(out)@.take(at as int)) + toks(with_props(x, props@)),
        is_real(final(out)@[at as int]),
        size(final(out)@) <= size(old(out)@) + props_size(props),
{
    let ghost a = out@;
    let ghost i = at as int;
    let ghost p = view(a.take(i));
    let ghost rest = view(a.skip(i + 1));
    let mut y = Token::Skip;
    core::mem::swap(&mut out[at], &mut y);
    let ghost y0 = y;
    proof {
        lemma_view_set(a, i, Token::Skip);
        assert(view(a) =~= p + (token_view(y0) + rest));
        assert(toks(x) =~= view(a).skip(p.len() as int));
        assert(toks(x) =~= token_view(y0) + rest);
        assert(token_view(y0)[0] == toks(x)[0]);
        assert(rest =~= toks(x).skip(1));
    }
    let z = match y {
        Token::Scalar { text, plain, .. } => Token::Scalar { props, text, plain },
        Token::Open { map, .. } => Token::Open { map, props },
        y => y,
    };
    let ghost b = out@;
    out.set(at, z);
    proof {
        assert(out@ =~= a.update(i, z));
        lemma_view_set(a, i, z);
        lemma_size_set(a, i, z);
        assert(out@.take(i) =~= a.take(i));
        let v = with_props(x, props@);
        assert(toks(v) =~= token_view(z) + toks(x).skip(1));
        assert(view(out@) =~= p + toks(v));
    }
}

// --- The stack ------------------------------------------------------------------------------------

/// An open block collection.
pub struct Level {
    pub map: bool,
    pub wait: Wait,
    /// Its column.
    pub w: usize,
    pub g: Ghost<Open>,
}

impl Level {
    pub open spec fn end_k(self) -> K {
        wrapped(as_collection(self.map), self.g@.ck)
    }

    pub open spec fn more(self, t: Seq<u32>) -> K {
        more_k(self.map, self.w as int, t, self.g@.ck)
    }

    pub open spec fn child_k(self, t: Seq<u32>) -> K {
        block_k(self.map, self.wait, self.w as int, t, self.g@)
    }

    pub open spec fn opened(self) -> Seq<Tok> {
        self.g@.base + opening(self.map, props_of(self.g@.po)) + self.g@.got.toks()
    }

    pub open spec fn before(self) -> Seq<Tok> {
        if self.wait is Val {
            self.opened() + toks(self.g@.key)
        } else {
            self.opened()
        }
    }

    pub open spec fn ok(self, t: Seq<u32>) -> bool {
        &&& self.map == (self.g@.got is Entries)
        &&& self.map == !(self.wait is Item)
        &&& is_props(self.g@.po)
        &&& below(self.w as int, !self.map, t, self.g@.ck)
    }
}

/// What to read next.
pub enum Go {
    Fail,
    /// The rest of a node with the properties `po`, from `j` on. If `opt`, it can be missing; if `compact`, a
    /// collection can start on this line.
    Node { j: usize, po: Own, opt: bool, compact: bool },
    /// The same, after the properties `own` on the line of the word at `q`, which can be a key's: `col` is the
    /// column of a mapping that can start there.
    Props { j: usize, po: Own, own: Own, col: Option<usize>, q: usize },
    /// The line after the node `x`.
    Line { p: usize, x: Ghost<Node> },
    /// An entry of the last mapping.
    Entry { p: usize },
}

/// The size of the properties in it, which are not tokens yet.
pub open spec fn held(m: Go) -> nat {
    match m {
        Go::Node { po, .. } => po.size(),
        Go::Props { po, own, .. } => po.size() + own.size(),
        _ => 0,
    }
}

pub struct Block<'a> {
    pub x: Text<'a>,
    pub out: Vec<Token>,
    pub levels: Vec<Level>,
    pub k: Ghost<K>,
}

/// What the potential counts for each character left.
pub open spec fn pace() -> int {
    200
}

pub open spec fn col_view(c: Option<usize>) -> Option<int> {
    match c {
        Some(w) => Some(w as int),
        None => None,
    }
}

impl<'a> Block<'a> {
    pub open spec fn t(&self) -> Seq<u32> {
        self.x.s()
    }

    pub open spec fn len(&self) -> int {
        self.levels@.len() as int
    }

    pub open spec fn top(&self) -> Level {
        self.levels@.last()
    }

    pub open spec fn k_at(&self, i: int) -> K {
        if i <= 0 {
            self.k@
        } else {
            self.levels@[i - 1].child_k(self.t())
        }
    }

    pub open spec fn toks_at(&self, i: int) -> Seq<Tok> {
        if i <= 0 {
            Seq::empty()
        } else {
            self.levels@[i - 1].before()
        }
    }

    /// The indentation and the context of the node that is read next.
    pub open spec fn n(&self) -> int {
        if self.len() == 0 {
            -1
        } else {
            self.top().w as int
        }
    }

    pub open spec fn c(&self) -> Ctx {
        if self.len() > 0 && self.top().map {
            Ctx::BlockOut
        } else {
            Ctx::BlockIn
        }
    }

    /// What follows it.
    pub open spec fn kk(&self) -> K {
        self.k_at(self.len())
    }

    /// The tokens before it.
    pub open spec fn bb(&self) -> Seq<Tok> {
        self.toks_at(self.len())
    }

    #[verifier::opaque]
    pub open spec fn inv(&self) -> bool {
        &&& self.x.wf()
        &&& level(-1, false, self.t(), self.k@)
        &&& forall|i: int|
            0 <= i < self.len() ==> {
                let f = #[trigger] self.levels@[i];
                &&& f.ok(self.t())
                &&& f.g@.ck == with_items(f.g@.po, self.k_at(i))
                &&& f.g@.base == self.toks_at(i)
            }
    }

    pub proof fn facts(&self)
        requires
            self.inv(),
        ensures
            self.x.wf(),
            level(self.n(), self.c() is BlockOut, self.t(), self.kk()),
            self.n() >= -1,
            self.c() is BlockOut ==> self.n() >= 0,
            self.len() > 0 ==> {
                let f = self.top();
                &&& f.ok(self.t())
                &&& f.g@.ck == with_items(f.g@.po, self.k_at(self.len() - 1))
                &&& f.g@.base == self.toks_at(self.len() - 1)
                &&& below(f.w as int, !f.map, self.t(), f.end_k())
            },
    {
        reveal(Block::inv);
        if self.len() > 0 {
            let f = self.top();
            lemma_block_level(f.map, f.wait, f.w as int, self.t(), f.g@);
        }
    }

    /// Where a node can be read from.
    pub open spec fn place(&self, j: int, po: Own) -> bool {
        &&& self.inv()
        &&& po.wf()
        &&& self.n() < j
        &&& node_pos(self.n(), self.c(), self.t(), j, po.items@)
        &&& view(self.out@) == self.bb()
    }

    pub open spec fn ready(&self, m: Go) -> bool {
        match m {
            Go::Fail => true,
            Go::Node { j, po, opt, compact } => {
                &&& self.place(j as int, po)
                &&& opt || compact ==> po.items@.len() == 0
                &&& compact ==> !starts_line(self.t(), j as int) && !solid(self.t(), j as int)
            },
            Go::Props { j, po, own, col, q } => {
                &&& self.place(j as int, own)
                &&& po.wf()
                &&& own.items@.len() > 0
                &&& self.n() < q < j
                &&& col is Some ==> self.n() < col->0 <= q
                &&& self.out@.len() > 0
                &&& self.out@.last() is Skip
            },
            Go::Line { p, x } => {
                &&& self.inv()
                &&& line_or_end(self.t(), p as int)
                &&& view(self.out@) == self.bb() + toks(x@)
            },
            Go::Entry { p } => {
                &&& self.inv()
                &&& self.len() > 0
                &&& self.top().map
                &&& self.top().w <= p < self.t().len()
                &&& view(self.out@) == self.top().opened()
            },
        }
    }

    pub open spec fn goal(&self, m: Go) -> Goal {
        let t = self.t();
        let k = self.kk();
        match m {
            Go::Fail => none(),
            Go::Node { j, po, opt, compact } => node_goal(
                self.n(),
                self.c(),
                t,
                j as int,
                po.items@,
                opt,
                compact,
                k,
            ),
            Go::Props { j, po, own, col, q } => props_goal(
                self.n(),
                self.c(),
                t,
                j as int,
                sum(po.items@, own.items@),
                own.items@,
                key_if(col_view(col), t, q as int, with_items(po.items@, k)),
                k,
            ),
            Go::Line { p, x } => k(p as int, seq![Item::Node(x@)]),
            Go::Entry { p } => run(
                map_entry_part(self.top().w as int),
                t,
                p as int,
                pre(self.top().g@.got.items(), self.top().more(t)),
            ),
        }
    }

    pub open spec fn left(&self, m: Go) -> int {
        let n = self.t().len();
        let d = 10 * self.len();
        match m {
            Go::Fail => 0,
            Go::Node { j, .. } => pace() * (n - j) + d + 20,
            Go::Props { j, .. } => pace() * (n - j) + d + 30,
            Go::Line { p, .. } => pace() * (n - p) + d + 10,
            Go::Entry { p } => pace() * (n - p) + d,
        }
    }

    pub open spec fn step(&self, old: &Block, r: (Go, Ghost<nat>), g: Goal, room: int) -> bool {
        self.step_own(old, r, g, room, 0)
    }

    /// The same, where `was` is the size of the properties that were held before.
    pub open spec fn step_own(
        &self,
        old: &Block,
        r: (Go, Ghost<nat>),
        g: Goal,
        room: int,
        was: nat,
    ) -> bool {
        &&& size(self.out@) + held(r.0) <= size(old.out@) + was + r.1@
        &&& self.x == old.x
        &&& self.k == old.k
        &&& self.ready(r.0)
        &&& self.goal(r.0) == g
        &&& r.1@ + self.left(r.0) <= if r.0 is Fail {
            room + 200
        } else {
            room
        }
    }
}

// --- Its parts ------------------------------------------------------------------------------------

impl<'a> Block<'a> {
    fn emit(&mut self, y: Token)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).x == old(self).x,
            final(self).k == old(self).k,
            final(self).levels == old(self).levels,
            final(self).out@ == old(self).out@.push(y),
            view(final(self).out@) == view(old(self).out@) + token_view(y),
            size(final(self).out@) == size(old(self).out@) + token_size(y),
    {
        proof {
            reveal(Block::inv);
            lemma_view_push(self.out@, y);
            lemma_size_push(self.out@, y);
        }
        self.out.push(y);
        proof {
            assert forall|i: int| 0 <= i < self.len() implies self.k_at(i) == old(self).k_at(i)
                && self.toks_at(i) == old(self).toks_at(i) by {}
        }
    }

    /// A collection is open from now on.
    fn enter(&mut self, map: bool, wait: Wait, w: usize, Ghost(po): Ghost<Seq<Item>>, Ghost(key): Ghost<Node>)
        requires
            old(self).inv(),
            is_props(po),
            map == !(wait is Item),
            w >= first_column(!map, old(self).n(), old(self).c()),
        ensures
            final(self).inv(),
            final(self).x == old(self).x,
            final(self).k == old(self).k,
            final(self).out == old(self).out,
            final(self).len() == old(self).len() + 1,
            final(self).top() == (Level {
                map,
                wait,
                w,
                g: Ghost(
                    Open {
                        ck: with_items(po, old(self).kk()),
                        po,
                        got: Got::empty(map),
                        key,
                        base: old(self).bb(),
                        at: 0,
                    },
                ),
            }),
    {
        let ghost l = self.len();
        let ghost g = Open {
            ck: with_items(po, self.kk()),
            po,
            got: Got::empty(map),
            key,
            base: self.bb(),
            at: 0,
        };
        proof {
            self.facts();
            reveal(Block::inv);
            lemma_enter(!map, self.n(), self.c(), w as int, self.t(), self.kk(), po);
        }
        self.levels.push(Level { map, wait, w, g: Ghost(g) });
        proof {
            assert forall|i: int| 0 <= i < l implies self.levels@[i] == old(self).levels@[i] by {}
            assert forall|i: int| 0 <= i <= l implies self.k_at(i) == old(self).k_at(i) && self.toks_at(i)
                == old(self).toks_at(i) by {}
        }
    }

    /// The last collection has `got`, and waits for a node with `wait`.
    fn keep(&mut self, wait: Wait, Ghost(got): Ghost<Got>, Ghost(key): Ghost<Node>)
        requires
            old(self).inv(),
            old(self).len() > 0,
            old(self).top().map == (got is Entries),
            old(self).top().map == !(wait is Item),
        ensures
            final(self).inv(),
            final(self).x == old(self).x,
            final(self).k == old(self).k,
            final(self).out == old(self).out,
            final(self).len() == old(self).len(),
            final(self).top() == ({
                let f = old(self).top();
                Level { wait, g: Ghost(Open { got, key, ..f.g@ }), ..f }
            }),
    {
        proof {
            reveal(Block::inv);
        }
        let ghost l = self.len();
        if let Some(f) = self.levels.pop() {
            let ghost o = f.g@;
            self.levels.push(Level { map: f.map, wait, w: f.w, g: Ghost(Open { got, key, ..o }) });
        }
        proof {
            assert forall|i: int| 0 <= i < l - 1 implies self.levels@[i] == old(self).levels@[i] by {}
            assert forall|i: int| 0 <= i < l implies self.k_at(i) == old(self).k_at(i) && self.toks_at(i)
                == old(self).toks_at(i) by {}
        }
    }

    /// The last collection has `got`, and ends before the line at `p`.
    fn close(&mut self, p: usize, Ghost(got): Ghost<Got>) -> (r: (Go, Ghost<nat>))
        requires
            old(self).inv(),
            old(self).len() > 0,
            old(self).top().map == (got is Entries),
            line_or_end(old(self).t(), p as int),
            ({
                let f = old(self).top();
                view(old(self).out@) == (Level { g: Ghost(Open { got, ..f.g@ }), ..f }).opened()
            }),
        ensures
            final(self).step(
                old(self),
                r,
                old(self).top().end_k()(p as int, got.items()),
                pace() * (old(self).t().len() - p) + 10 * old(self).len() + 2,
            ),
            r.0 is Line,
    {
        let ghost f = self.top();
        let ghost x = with_props(got.node(), props_of(f.g@.po));
        proof {
            self.facts();
            lemma_collect(got, f.g@.ck, p as int);
            lemma_with_items(f.g@.po, self.k_at(self.len() - 1), p as int, got.node());
        }
        self.emit(Token::Close);
        proof {
            reveal(Block::inv);
        }
        self.levels.pop();
        proof {
            let l = self.len();
            lemma_got_toks(got, props_of(f.g@.po));
            assert forall|i: int| 0 <= i < l implies self.levels@[i] == old(self).levels@[i] by {}
            assert forall|i: int| 0 <= i <= l implies self.k_at(i) == old(self).k_at(i) && self.toks_at(i)
                == old(self).toks_at(i) by {}
            assert(view(self.out@) =~= self.bb() + toks(x));
        }
        (Go::Line { p, x: Ghost(x) }, Ghost(1))
    }
}

// --- Lines ----------------------------------------------------------------------------------------

impl<'a> Block<'a> {
    /// The entry of a mapping is over: `got` has it, and the line at `p` comes next.
    fn next_entry(&mut self, p: usize, Ghost(got): Ghost<Got>) -> (r: (Go, Ghost<nat>))
        requires
            old(self).inv(),
            old(self).len() > 0,
            old(self).top().map,
            got is Entries,
            line_or_end(old(self).t(), p as int),
            ({
                let f = old(self).top();
                view(old(self).out@) == (Level { g: Ghost(Open { got, ..f.g@ }), ..f }).opened()
            }),
        ensures
            final(self).step(
                old(self),
                r,
                old(self).top().more(old(self).t())(p as int, got.items()),
                pace() * (old(self).t().len() - p) + 10 * old(self).len() + 2,
            ),
    {
        let ghost f = self.top();
        let ghost t = self.t();
        let w = match self.levels.last() {
            Some(f) => f.w,
            None => 0,
        };
        proof {
            self.facts();
            lemma_map_more(w as int, t, f.end_k(), p as int, got.items());
        }
        if self.x.spaces(p) == w && self.x.solid(p + w) {
            self.keep(Wait::Val, Ghost(got), Ghost(empty_scalar()));
            (Go::Entry { p: p + w }, Ghost(0))
        } else {
            self.close(p, Ghost(got))
        }
    }

    /// The line at `p`, after the node `x`.
    fn line(&mut self, p: usize, Ghost(x): Ghost<Node>) -> (r: (Go, Ghost<nat>))
        requires
            old(self).ready(Go::Line { p, x: Ghost(x) }),
            old(self).len() > 0,
        ensures
            final(self).step(
                old(self),
                r,
                old(self).goal(Go::Line { p, x: Ghost(x) }),
                old(self).left(Go::Line { p, x: Ghost(x) }) - 5,
            ),
    {
        let ghost f = self.top();
        let ghost t = self.t();
        let ghost g = f.g@;
        let ghost o = seq![Item::Node(x)];
        proof {
            self.facts();
        }
        let (w, wait) = match self.levels.last() {
            Some(f) => (f.w, f.wait),
            None => {
                return (Go::Fail, Ghost(0));
            },
        };
        let ghost w0 = w as int;
        match wait {
            Wait::Item => {
                let ghost got = g.got.node_push(x);
                proof {
                    lemma_got_node(g.got, x);
                    lemma_seq_more(w0, t, f.end_k(), p as int, got.items());
                    assert(f.opened() + toks(x) =~= g.base + opening(f.map, props_of(g.po)) + got.toks());
                }
                if self.x.mark_at(0x2D, w, p) {
                    self.keep(Wait::Item, Ghost(got), Ghost(g.key));
                    proof {
                        self.facts();
                        run_indented(w0, Ctx::BlockIn, t, p + w + 1, self.kk());
                        lemma_after_mark(0x2D, t, p + w);
                    }
                    (
                        Go::Node { j: p + w + 1, po: Own::new(), opt: true, compact: true },
                        Ghost(0),
                    )
                } else {
                    self.close(p, Ghost(got))
                }
            },
            Wait::Asked => {
                if self.x.mark_at(0x3A, w, p) {
                    self.keep(Wait::Val, Ghost(g.got), Ghost(x));
                    proof {
                        self.facts();
                        run_indented(w0, Ctx::BlockOut, t, p + w + 1, self.kk());
                        lemma_after_mark(0x3A, t, p + w);
                    }
                    (
                        Go::Node { j: p + w + 1, po: Own::new(), opt: true, compact: true },
                        Ghost(0),
                    )
                } else {
                    let ghost got = g.got.entry_push(x, empty_scalar());
                    self.emit(missing());
                    proof {
                        lemma_got_entry(g.got, x, empty_scalar());
                        assert(o + seq![crate::entry::empty_item()] =~= seq![
                            Item::Node(x),
                            Item::Node(empty_scalar()),
                        ]);
                        assert(f.opened() + toks(x) + toks(empty_scalar()) =~= g.base + opening(
                            f.map,
                            props_of(g.po),
                        ) + got.toks());
                    }
                    let (r, Ghost(c)) = self.next_entry(p, Ghost(got));
                    (r, Ghost(c + 1))
                }
            },
            Wait::Val => {
                let ghost got = g.got.entry_push(g.key, x);
                proof {
                    lemma_got_entry(g.got, g.key, x);
                    assert(seq![Item::Node(g.key)] + o =~= seq![Item::Node(g.key), Item::Node(x)]);
                    assert(f.opened() + toks(g.key) + toks(x) =~= g.base + opening(f.map, props_of(g.po))
                        + got.toks());
                }
                self.next_entry(p, Ghost(got))
            },
        }
    }

    /// The entry of a mapping at `p`.
    #[allow(unused_variables)]
    fn entry(&mut self, p: usize) -> (r: (Go, Ghost<nat>))
        requires
            old(self).ready(Go::Entry { p }),
        ensures
            final(self).step(
                old(self),
                r,
                old(self).goal(Go::Entry { p }),
                old(self).left(Go::Entry { p }) - 5,
            ),
    {
        let ghost f = self.top();
        let ghost t = self.t();
        let ghost g = f.g@;
        let ghost k = pre(g.got.items(), f.more(t));
        let ghost w0 = f.w as int;
        proof {
            self.facts();
            run_map_entry_at(w0, 0, t, p as int, k);
        }
        let ghost goal = self.goal(Go::Entry { p });
        proof {
            assert(goal == map_entry_at(w0, 0, t, p as int, k));
        }
        if self.x.mark(0x3F, p) {
            self.keep(Wait::Asked, Ghost(g.got), Ghost(g.key));
            proof {
                self.facts();
                run_indented(w0, Ctx::BlockOut, t, p + 1, self.kk());
                lemma_after_mark(0x3F, t, p as int);
                assert(self.kk() == explicit_value(w0, t, k));
            }
            (Go::Node { j: p + 1, po: Own::new(), opt: true, compact: true }, Ghost(0))
        } else if self.x.mark(0x3A, p) {
            self.emit(missing());
            self.keep(Wait::Val, Ghost(g.got), Ghost(empty_scalar()));
            proof {
                self.facts();
                lemma_after_mark(0x3A, t, p as int);
                run_value_goal(w0, t, p + 1, self.kk());
                assert(self.kk() == pre(seq![Item::Node(empty_scalar())], k));
            }
            (Go::Node { j: p + 1, po: Own::new(), opt: true, compact: false }, Ghost(1))
        } else {
            let ghost key = block_key(w0, t, p as int, k);
            proof {
                lemma_block_key_over(w0, 0, t, p as int, k);
                run_flow_node(false, 0, t, p as int, key);
            }
            let (r, Ghost(c)) = self.flow(0, p, false, Ghost(key));
            match r {
                Some((j, x)) => {
                    let z = self.x.wend(j);
                    if self.x.is(z, 0x3A) {
                        proof {
                            lemma_past_before(t, j as int);
                        }
                        if z - p <= 1024 && self.x.one_line(p, j) {
                            self.keep(Wait::Val, Ghost(g.got), Ghost(x@));
                            proof {
                                self.facts();
                                assert(inside(t, z + 1));
                                lemma_prop_ends(0, t, z + 1);
                                run_value_goal(w0, t, z + 1, self.kk());
                                assert(self.kk() == pre(seq![Item::Node(x@)], k));
                                assert(goal == value_goal(w0, t, z + 1, self.kk()));
                            }
                            return (
                                Go::Node { j: z + 1, po: Own::new(), opt: true, compact: false },
                                Ghost(c),
                            );
                        }
                    }
                    proof {
                        assert(goal == none());
                    }
                    (Go::Fail, Ghost(c))
                },
                None => (Go::Fail, Ghost(c)),
            }
        }
    }

    /// Reads the flow node, or for `content` only its content, at `q`.
    #[allow(non_shorthand_field_patterns)]
    fn flow(&mut self, m: usize, q: usize, content: bool, Ghost(key): Ghost<K>) -> (r: (
        Option<(usize, Ghost<Node>)>,
        Ghost<nat>,
    ))
        requires
            old(self).inv(),
            q < old(self).t().len(),
            over(false, m as int, old(self).t(), key),
        ensures
            final(self).inv(),
            final(self).x == old(self).x,
            final(self).k == old(self).k,
            final(self).levels == old(self).levels,
            size(final(self).out@) <= size(old(self).out@) + r.1@,
            ({
                let t = old(self).t();
                let goal = if content {
                    content_rest(false, m as int, t, q as int, key)
                } else {
                    node_rest(false, m as int, t, q as int, key)
                };
                match r.0 {
                    Some((j, x)) => {
                        &&& goal == key(j as int, seq![Item::Node(x@)])
                        &&& appended(old(self).out@, final(self).out@, x@)
                        &&& inside(t, j as int)
                        &&& q <= past(t, j as int) <= t.len()
                        &&& r.1@ <= rate() * (past(t, j as int) - q)
                    },
                    None => goal == none() && r.1@ <= rate() * (t.len() - q) + 100,
                }
            }),
    {
        proof {
            self.facts();
        }
        let mut out: Vec<Token> = Vec::new();
        core::mem::swap(&mut out, &mut self.out);
        let r = if content {
            flow_content(&self.x, m, q, out, Ghost(key))
        } else {
            flow_node(&self.x, m, q, out, Ghost(key))
        };
        let Got1 { end, out, node, cost } = r;
        self.out = out;
        proof {
            reveal(Block::inv);
            assert forall|i: int| 0 <= i < self.len() implies self.k_at(i) == old(self).k_at(i)
                && self.toks_at(i) == old(self).toks_at(i) by {}
        }
        match end {
            Some(j) => {
                proof {
                    lemma_past(self.t(), j as int);
                }
                (Some((j, node)), cost)
            },
            None => (None, cost),
        }
    }
}

/// After a mark.
pub proof fn lemma_after_mark(c: u32, t: Seq<u32>, i: int)
    requires
        mark(c, t, i),
        c == 0x2D || c == 0x3F || c == 0x3A,
    ensures
        inside(t, i + 1),
        !starts_line(t, i + 1),
        !solid(t, i + 1),
{
    lemma_prop_ends(0, t, i + 1);
}

/// Where a `:` follows on the line, no line ends before it.
proof fn lemma_past_before(t: Seq<u32>, j: int)
    requires
        inside(t, j),
        wend(t, j) < t.len(),
        solid(t, wend(t, j)),
    ensures
        past(t, j) == j,
        after_comments(t, j) is None,
{
    lemma_prop_ends(0, t, j);
    lemma_line_solid(t, j);
}

// --- Words ----------------------------------------------------------------------------------------

impl<'a> Block<'a> {
    /// The tokens change, and nothing else.
    proof fn lemma_only_out(&self, old: &Block)
        requires
            old.inv(),
            self.x == old.x,
            self.k == old.k,
            self.levels == old.levels,
        ensures
            self.inv(),
            self.kk() == old.kk(),
            self.bb() == old.bb(),
    {
        reveal(Block::inv);
        assert forall|i: int| 0 <= i < self.len() implies self.k_at(i) == old.k_at(i) && self.toks_at(i)
            == old.toks_at(i) by {}
    }

    /// The indentation of a node's own lines, `n + 1`.
    fn indent(&self) -> (m: usize)
        requires
            self.inv(),
            self.n() < usize::MAX,
        ensures
            m == self.n() + 1,
    {
        match self.levels.last() {
            Some(f) => f.w + 1,
            None => 0,
        }
    }

    /// Gives the node `x`, just read, the properties `own` if there are any.
    #[allow(clippy::match_like_matches_macro)]
    fn dress(&mut self, at: usize, own: Own, Ghost(x): Ghost<Node>)
        requires
            old(self).inv(),
            own.wf(),
            at < old(self).out@.len(),
            view(old(self).out@.take(at as int)) == old(self).bb(),
            view(old(self).out@) == old(self).bb() + toks(x),
            is_real(old(self).out@[at as int]),
        ensures
            final(self).inv(),
            final(self).x == old(self).x,
            final(self).k == old(self).k,
            final(self).levels == old(self).levels,
            final(self).out@.len() == old(self).out@.len(),
            final(self).out@.take(at as int) == old(self).out@.take(at as int),
            view(final(self).out@) == old(self).bb() + toks(given(x, own.items@)),
            size(final(self).out@) <= size(old(self).out@) + own.size(),
    {
        let alias = match &self.out[at] {
            Token::Alias(_) => true,
            _ => false,
        };
        proof {
            let a = self.out@;
            let i = at as int;
            lemma_view_set(a, i, a[i]);
            assert(a.update(i, a[i]) =~= a);
            assert(view(a) =~= self.bb() + (token_view(a[i]) + view(a.skip(i + 1))));
            assert(toks(x) =~= view(a).skip(self.bb().len() as int));
            assert(toks(x) =~= token_view(a[i]) + view(a.skip(i + 1)));
            assert(toks(x)[0] == token_view(a[i])[0]);
            assert(alias == (x is Alias));
        }
        if !own.is_empty() && !alias {
            dress_token(&mut self.out, at, own.props, Ghost(x));
        }
        proof {
            self.lemma_only_out(&*old(self));
        }
    }

    /// After the node `x` at the word at `q`, which ended at `j`. `po` are its properties before the line of the
    /// word, and `own` those on it. If not `whole`, it can only be a key.
    #[allow(clippy::too_many_arguments)]
    fn after_word(
        &mut self,
        j: usize,
        at: usize,
        q: usize,
        po: Own,
        own: Own,
        whole: bool,
        col: Option<usize>,
        Ghost(x): Ghost<Node>,
    ) -> (r: (Go, Ghost<nat>))
        requires
            old(self).inv(),
            po.wf(),
            own.wf(),
            inside(old(self).t(), j as int),
            old(self).n() < q <= past(old(self).t(), j as int),
            col is Some ==> old(self).n() < col->0 <= q,
            0 < at < old(self).out@.len(),
            old(self).out@[at - 1] is Skip,
            view(old(self).out@.take(at as int)) == old(self).bb(),
            view(old(self).out@) == old(self).bb() + toks(x),
            is_real(old(self).out@[at as int]),
        ensures
            final(self).step_own(
                old(self),
                r,
                node_or_key(
                    old(self).t(),
                    if whole {
                        sum(po.items@, own.items@)
                    } else {
                        None
                    },
                    own.items@,
                    key_if(
                        col_view(col),
                        old(self).t(),
                        q as int,
                        with_items(po.items@, old(self).kk()),
                    ),
                    old(self).kk(),
                )(j as int, seq![Item::Node(x)]),
                pace() * (old(self).t().len() - past(old(self).t(), j as int)) + 10 * old(self).len() + 10,
                po.size() + own.size(),
            ),
    {
        let ghost t = self.t();
        let ghost k = self.kk();
        let ghost w = with_items(po.items@, k);
        let ghost total = if whole {
            sum(po.items@, own.items@)
        } else {
            None
        };
        proof {
            self.facts();
            lemma_word_end(t, j as int, x, total, own.items@, col_view(col), q as int, w, k);
            lemma_past(t, j as int);
        }
        if let Some(p) = self.x.after_comments(j) {
            if !whole || !po.disjoint(&own) {
                return (Go::Fail, Ghost(0));
            }
            let all = po.join(own);
            self.dress(at, all, Ghost(x));
            return (Go::Line { p, x: Ghost(given(x, all.items@)) }, Ghost(0));
        }
        let w0 = match col {
            Some(w0) => w0,
            None => {
                return (Go::Fail, Ghost(0));
            },
        };
        let z = self.x.wend(j);
        if !(self.x.is(z, 0x3A) && z - q <= 1024 && self.x.one_line(q, j)) {
            return (Go::Fail, Ghost(0));
        }
        let ghost key = given(x, own.items@);
        self.dress(at, own, Ghost(x));
        let ghost mid = *self;
        let ghost a = self.out@;
        proof {
            assert(a.take(at as int)[at - 1] is Skip);
            assert(a.take(at - 1 + 1) == a.take(at as int));
            lemma_slot(a, at - 1, self.bb(), toks(key));
            lemma_size_set(a, at - 1, Token::Open { map: true, props: po.props });
        }
        self.out.set(at - 1, Token::Open { map: true, props: po.props });
        proof {
            self.lemma_only_out(&mid);
        }
        self.enter(true, Wait::Val, w0, Ghost(po.items@), Ghost(key));
        proof {
            self.facts();
            lemma_got_empty(true);
            let f = self.top();
            assert(self.kk() == pre(seq![Item::Node(key)], f.more(t)));
            assert(f.opened() =~= mid.bb() + opening(true, props_of(po.items@)));
            assert(inside(t, z + 1));
            lemma_prop_ends(0, t, z + 1);
            run_value_goal(w0 as int, t, z + 1, self.kk());
        }
        (Go::Node { j: z + 1, po: Own::new(), opt: true, compact: false }, Ghost(1))
    }

    /// A sequence at the column `w` starts at `q`.
    fn start_seq(&mut self, w: usize, q: usize, po: Own) -> (r: (Go, Ghost<nat>))
        requires
            old(self).inv(),
            po.wf(),
            mark(0x2D, old(self).t(), q as int),
            first_column(true, old(self).n(), old(self).c()) <= w <= q,
            view(old(self).out@) == old(self).bb(),
        ensures
            final(self).step_own(
                old(self),
                r,
                seq_at(w as int, old(self).t(), q as int, with_items(po.items@, old(self).kk())),
                pace() * (old(self).t().len() - q) + 10 * old(self).len() - 100,
                po.size(),
            ),
    {
        let ghost t = self.t();
        let ghost b = self.bb();
        let ghost items = po.items@;
        proof {
            self.facts();
        }
        self.emit(Token::Open { map: false, props: po.props });
        self.enter(false, Wait::Item, w, Ghost(items), Ghost(empty_scalar()));
        proof {
            self.facts();
            lemma_got_empty(false);
            let f = self.top();
            assert(self.kk() == f.more(t));
            assert(f.opened() =~= b + opening(false, props_of(items)));
            lemma_after_mark(0x2D, t, q as int);
            run_indented(w as int, Ctx::BlockIn, t, q + 1, self.kk());
        }
        (Go::Node { j: q + 1, po: Own::new(), opt: true, compact: true }, Ghost(2))
    }

    /// A mapping at the column `w` starts at `q`, with a mark.
    fn start_map(&mut self, w: usize, q: usize, po: Own) -> (r: (Go, Ghost<nat>))
        requires
            old(self).inv(),
            po.wf(),
            q < old(self).t().len(),
            old(self).n() < w <= q,
            view(old(self).out@) == old(self).bb(),
        ensures
            final(self).step_own(
                old(self),
                r,
                map_at(w as int, old(self).t(), q as int, with_items(po.items@, old(self).kk())),
                pace() * (old(self).t().len() - q) + 10 * old(self).len() + 12,
                po.size(),
            ),
            r.0 is Entry,
    {
        let ghost t = self.t();
        let ghost b = self.bb();
        let ghost items = po.items@;
        proof {
            self.facts();
        }
        self.emit(Token::Open { map: true, props: po.props });
        self.enter(true, Wait::Val, w, Ghost(items), Ghost(empty_scalar()));
        proof {
            lemma_got_empty(true);
            let f = self.top();
            assert(f.opened() =~= b + opening(true, props_of(items)));
            assert(f.g@.got.items() =~= e());
            assert(pre(e(), f.more(t)) == f.more(t));
        }
        (Go::Entry { p: q }, Ghost(2))
    }

    /// A block scalar with the properties `po` at `q`.
    fn block_text(&mut self, q: usize, po: Own) -> (r: (Go, Ghost<nat>))
        requires
            old(self).inv(),
            po.wf(),
            old(self).n() < q < old(self).t().len(),
            view(old(self).out@) == old(self).bb(),
        ensures
            final(self).step_own(
                old(self),
                r,
                match block_scalar_at(old(self).n(), old(self).t(), q as int) {
                    Some((j, x)) => with_items(po.items@, old(self).kk())(
                        j,
                        seq![Item::Node(scalar_of(x, false))],
                    ),
                    None => none(),
                },
                pace() * (old(self).t().len() - q) + 10 * old(self).len() - 100,
                po.size(),
            ),
    {
        let ghost t = self.t();
        proof {
            self.facts();
        }
        let m = self.indent();
        let (r, Ghost(g)) = block_scalar(&self.x, m, q);
        match r {
            Some((j, raw)) => {
                let ghost raw0 = raw@;
                let ghost x = with_props(scalar_of(raw0, false), props_of(po.items@));
                let (text, Ghost(g1)) = join(raw);
                proof {
                    lemma_with_items(po.items@, self.kk(), j as int, scalar_of(raw0, false));
                }
                self.emit(crate::mflow::scalar(po.props, text, false));
                (Go::Line { p: j, x: Ghost(x) }, Ghost(g + g1 + 1))
            },
            None => (Go::Fail, Ghost(g)),
        }
    }
}

impl<'a> Block<'a> {
    /// The content at `q`, after the properties `po` before the line of the word at `q0`, and `own` on it.
    #[allow(unused_variables)]
    fn word_content(&mut self, q: usize, q0: usize, po: Own, own: Own, col: Option<usize>) -> (r: (
        Go,
        Ghost<nat>,
    ))
        requires
            old(self).inv(),
            po.wf(),
            own.wf(),
            old(self).n() < q0 <= q < old(self).t().len(),
            col is Some ==> old(self).n() < col->0 <= q0,
            old(self).out@.len() > 0,
            old(self).out@.last() is Skip,
            view(old(self).out@) == old(self).bb(),
        ensures
            final(self).step_own(
                old(self),
                r,
                content_rest(
                    false,
                    old(self).n() + 1,
                    old(self).t(),
                    q as int,
                    node_or_key(
                        old(self).t(),
                        sum(po.items@, own.items@),
                        own.items@,
                        key_if(
                            col_view(col),
                            old(self).t(),
                            q0 as int,
                            with_items(po.items@, old(self).kk()),
                        ),
                        old(self).kk(),
                    ),
                ),
                pace() * (old(self).t().len() - q) + 10 * old(self).len() + 10,
                po.size() + own.size(),
            ),
    {
        let ghost t = self.t();
        let ghost k = self.kk();
        let ghost w = with_items(po.items@, k);
        let ghost total = sum(po.items@, own.items@);
        let ghost key = node_or_key(
            t,
            total,
            own.items@,
            key_if(col_view(col), t, q0 as int, w),
            k,
        );
        let ghost a = self.out@;
        let ghost n = self.n();
        let ghost c = self.c();
        let at = self.out.len();
        proof {
            self.facts();
            lemma_word_over(n, c, t, total, own.items@, col_view(col), q0 as int, w, k);
        }
        let m = self.indent();
        let ghost before = *self;
        let (r, Ghost(g)) = self.flow(m, q, true, Ghost(key));
        proof {
            self.lemma_only_out(&before);
        }
        match r {
            Some((j, x)) => {
                proof {
                    assert(self.out@.take(at as int)[at - 1] == self.out@[at - 1]);
                }
                let (r, Ghost(g1)) = self.after_word(j, at, q0, po, own, true, col, Ghost(x@));
                (r, Ghost(g + g1))
            },
            None => (Go::Fail, Ghost(g)),
        }
    }

    /// An alias at `q`.
    fn word_alias(&mut self, q: usize, po: Own, col: Option<usize>) -> (r: (Go, Ghost<nat>))
        requires
            old(self).inv(),
            po.wf(),
            old(self).n() < q < old(self).t().len(),
            col is Some ==> old(self).n() < col->0 <= q,
            old(self).out@.len() > 0,
            old(self).out@.last() is Skip,
            view(old(self).out@) == old(self).bb(),
        ensures
            final(self).step_own(
                old(self),
                r,
                match name_end(old(self).t(), q as int) {
                    Some(j) => node_or_key(
                        old(self).t(),
                        if po.items@.len() == 0 {
                            Some(po.items@)
                        } else {
                            None
                        },
                        e(),
                        key_if(
                            col_view(col),
                            old(self).t(),
                            q as int,
                            with_items(po.items@, old(self).kk()),
                        ),
                        old(self).kk(),
                    )(j, seq![Item::Node(Node::Alias(old(self).t().subrange(q + 1, j)))]),
                    None => none(),
                },
                pace() * (old(self).t().len() - q) + 10 * old(self).len() + 10,
                po.size(),
            ),
    {
        let ghost t = self.t();
        let at = self.out.len();
        proof {
            self.facts();
        }
        let (r, Ghost(g)) = name(&self.x, q);
        match r {
            Some((j, a)) => {
                let ghost x = Node::Alias(a@);
                let ghost out0 = self.out@;
                self.emit(Token::Alias(a));
                proof {
                    lemma_past(t, j as int);
                    assert(self.out@.take(at as int) =~= out0);
                    assert(self.out@[at - 1] == out0[at - 1]);
                    assert(po.items@ + e() =~= po.items@);
                    assert(toks(x) =~= token_view(self.out@[at as int]));
                }
                let whole = po.is_empty();
                let (r, Ghost(g1)) = self.after_word(j, at, q, po, Own::new(), whole, col, Ghost(x));
                (r, Ghost(g + g1 + 1))
            },
            None => (Go::Fail, Ghost(g)),
        }
    }

    /// The word at `q`.
    fn word(&mut self, q: usize, po: Own, col: Option<usize>) -> (r: (Go, Ghost<nat>))
        requires
            old(self).inv(),
            po.wf(),
            old(self).n() < q,
            solid(old(self).t(), q as int),
            col is Some ==> old(self).n() < col->0 <= q,
            view(old(self).out@) == old(self).bb(),
        ensures
            final(self).step_own(
                old(self),
                r,
                word_next(
                    old(self).n(),
                    old(self).c(),
                    old(self).t(),
                    q as int,
                    po.items@,
                    col_view(col),
                    old(self).kk(),
                        ),
                pace() * (old(self).t().len() - q) + 10 * old(self).len() + 12,
                po.size(),
            ),
    {
        let ghost t = self.t();
        let ghost items = po.items@;
        proof {
            self.facts();
            assert(items + e() =~= items);
        }
        let c = self.x.at(q);
        if c == 0x7C || c == 0x3E {
            self.block_text(q, po)
        } else if self.x.mark(0x2D, q) {
            match col {
                Some(w) => self.start_seq(w, q, po),
                None => (Go::Fail, Ghost(0)),
            }
        } else if self.x.mark(0x3F, q) || self.x.mark(0x3A, q) {
            match col {
                Some(w) => self.start_map(w, q, po),
                None => (Go::Fail, Ghost(0)),
            }
        } else if c == 0x26 || c == 0x21 {
            let (r, Ghost(g)) = prop(&self.x, q);
            match r {
                Some((j, y)) => {
                    let ghost y0 = y@;
                    proof {
                        lemma_prop_kind(t, q as int);
                        lemma_prop_ends(0, t, j as int);
                        lemma_sum_one(items, y0);
                        assert(e().push(y0) =~= seq![y0]);
                    }
                    let own = Own::new().push(y);
                    self.emit(Token::Skip);
                    (Go::Props { j, po, own, col, q }, Ghost(g + 1))
                },
                None => (Go::Fail, Ghost(g)),
            }
        } else {
            self.emit(Token::Skip);
            let (r, Ghost(g)) = if c == 0x2A {
                self.word_alias(q, po, col)
            } else {
                self.word_content(q, q, po, Own::new(), col)
            };
            (r, Ghost(g + 1))
        }
    }

    /// The rest of a node.
    fn node(&mut self, j: usize, po: Own, opt: bool, compact: bool) -> (r: (Go, Ghost<nat>))
        requires
            old(self).ready(Go::Node { j, po, opt, compact }),
        ensures
            final(self).step_own(
                old(self),
                r,
                old(self).goal(Go::Node { j, po, opt, compact }),
                old(self).left(Go::Node { j, po, opt, compact }) - 5,
                po.size(),
            ),
    {
        let ghost t = self.t();
        let ghost n = self.n();
        let ghost items = po.items@;
        proof {
            self.facts();
            lemma_node_next(n, self.c(), t, j as int, items, opt, compact, self.kk());
        }
        let m = self.indent();
        match self.x.after_comments(j) {
            None => {
                let q = self.x.wend(j);
                if !(q > j && self.x.solid(q)) {
                    return (Go::Fail, Ghost(0));
                }
                let s = self.x.spaces(j);
                let col = if compact && q == j + s {
                    Some(m + s)
                } else {
                    None
                };
                self.word(q, po, col)
            },
            Some(p) => {
                let s = self.x.spaces(p);
                let q = self.x.wend(p);
                if self.x.solid(q) && s >= m {
                    let col = if q == p + s {
                        Some(s)
                    } else {
                        None
                    };
                    return self.word(q, po, col);
                }
                let dash = match self.levels.last() {
                    Some(f) => if f.map && self.x.mark_at(0x2D, f.w, p) {
                        Some(f.w)
                    } else {
                        None
                    },
                    None => None,
                };
                if let Some(w) = dash {
                    return self.start_seq(w, p + w, po);
                }
                if opt || !po.is_empty() {
                    let ghost x = with_props(empty_scalar(), props_of(items));
                    self.emit(crate::mflow::scalar(po.props, Vec::new(), true));
                    (Go::Line { p, x: Ghost(x) }, Ghost(1))
                } else {
                    (Go::Fail, Ghost(0))
                }
            },
        }
    }

    /// An empty node after the properties `own`, which can only be a key.
    fn empty_key(&mut self, j: usize, po: Own, own: Own, col: Option<usize>, q: usize) -> (r: (
        Go,
        Ghost<nat>,
    ))
        requires
            old(self).ready(Go::Props { j, po, own, col, q }),
            after_comments(old(self).t(), j as int) is None,
        ensures
            final(self).step_own(
                old(self),
                r,
                key_if(
                    col_view(col),
                    old(self).t(),
                    q as int,
                    with_items(po.items@, old(self).kk()),
                )(j as int, seq![Item::Node(with_props(empty_scalar(), props_of(own.items@)))]),
                pace() * (old(self).t().len() - j) + 10 * old(self).len() + 11,
                po.size() + own.size(),
            ),
    {
        let ghost t = self.t();
        let ghost k = self.kk();
        let ghost x = empty_scalar();
        let ghost out0 = self.out@;
        let at = self.out.len();
        proof {
            self.facts();
            lemma_past(t, j as int);
        }
        self.emit(missing());
        proof {
            assert(self.out@.take(at as int) =~= out0);
            assert(self.out@[at - 1] == out0[at - 1]);
            lemma_word_end(
                t,
                j as int,
                empty_scalar(),
                sum(po.items@, own.items@),
                own.items@,
                col_view(col),
                q as int,
                with_items(po.items@, k),
                k,
            );
        }
        let (r, Ghost(g)) = self.after_word(j, at, q, po, own, true, col, Ghost(x));
        (r, Ghost(g + 1))
    }

    /// The rest of a node after the properties on the line of its word.
    fn props(&mut self, j: usize, po: Own, own: Own, col: Option<usize>, q: usize) -> (r: (Go, Ghost<nat>))
        requires
            old(self).ready(Go::Props { j, po, own, col, q }),
        ensures
            final(self).step_own(
                old(self),
                r,
                old(self).goal(Go::Props { j, po, own, col, q }),
                old(self).left(Go::Props { j, po, own, col, q }) - 5,
                po.size() + own.size(),
            ),
    {
        let ghost t = self.t();
        let ghost n = self.n();
        let ghost k = self.kk();
        let ghost items = po.items@;
        let ghost oi = own.items@;
        proof {
            self.facts();
            lemma_sum_ok(items, oi);
            lemma_props_next(
                n,
                self.c(),
                t,
                j as int,
                sum(items, oi),
                oi,
                col_view(col),
                q as int,
                with_items(items, k),
                k,
            );
        }
        if self.x.after_comments(j).is_some() {
            if !po.disjoint(&own) {
                return (Go::Fail, Ghost(0));
            }
            let po = po.join(own);
            return (Go::Node { j, po, opt: false, compact: false }, Ghost(0));
        }
        let z = self.x.wend(j);
        if z == j || z >= self.x.len() {
            return self.empty_key(j, po, own, col, q);
        }
        let c = self.x.at(z);
        if c == 0x7C || c == 0x3E {
            if !po.disjoint(&own) {
                return (Go::Fail, Ghost(0));
            }
            self.block_text(z, po.join(own))
        } else if c == 0x26 || c == 0x21 {
            let (r, Ghost(g)) = prop(&self.x, z);
            match r {
                Some((j2, y)) => {
                    if !own.fits(&y) {
                        return (Go::Fail, Ghost(g));
                    }
                    proof {
                        lemma_prop_kind(t, z as int);
                        lemma_prop_ends(0, t, j2 as int);
                        lemma_sum_more(items, oi, y@);
                    }
                    let own = own.push(y);
                    (Go::Props { j: j2, po, own, col, q }, Ghost(g))
                },
                None => (Go::Fail, Ghost(g)),
            }
        } else if starts_node(&self.x, false, z) {
            self.word_content(z, q, po, own, col)
        } else {
            self.empty_key(j, po, own, col, q)
        }
    }
}

// --- The whole node -------------------------------------------------------------------------------

/// What reading the root of a document gives: the start of the line after it, its tokens and the node.
pub struct Root {
    pub end: Option<usize>,
    pub out: Vec<Token>,
    pub node: Ghost<Node>,
    pub cost: Ghost<nat>,
}

impl<'a> Block<'a> {
    proof fn lemma_left(&self, m: Go)
        requires
            self.ready(m),
        ensures
            self.left(m) >= 0,
    {
    }

    /// Reads all that is left.
    #[allow(clippy::len_zero)]
    fn finish_all(self, first: Go, Ghost(room): Ghost<int>) -> (r: Root)
        requires
            self.ready(first),
            !(first is Fail),
            self.left(first) <= room,
        ensures
            match r.end {
                Some(p) => {
                    &&& self.goal(first) == self.k@(p as int, seq![Item::Node(r.node@)])
                    &&& line_or_end(self.t(), p as int)
                    &&& view(r.out@) == toks(r.node@)
                    &&& size(r.out@) <= size(self.out@) + held(first) + r.cost@
                    &&& r.cost@ <= room - pace() * (self.t().len() - p)
                },
                None => self.goal(first) == none() && r.cost@ <= room + 200,
            },
    {
        let mut b = self;
        let mut m = first;
        let ghost mut cost: nat = 0;
        let ghost goal = self.goal(first);
        loop
            invariant
                b.x == self.x,
                b.k == self.k,
                b.ready(m),
                b.goal(m) == goal,
                goal == self.goal(first),
                m is Fail ==> cost <= room + 200,
                !(m is Fail) ==> cost + b.left(m) <= room,
                size(b.out@) + held(m) <= size(self.out@) + held(first) + cost,
            decreases
                if m is Fail {
                    0
                } else {
                    1 + b.left(m)
                },
        {
            proof {
                b.lemma_left(m);
            }
            let ghost b0 = b;
            let ghost m0 = m;
            let (r, Ghost(g)) = match m {
                Go::Fail => {
                    return Root { end: None, out: b.out, node: Ghost(empty_scalar()), cost: Ghost(cost) };
                },
                Go::Line { p, x } => {
                    if b.levels.len() == 0 {
                        proof {
                            assert(Seq::<Tok>::empty() + toks(x@) =~= toks(x@));
                        }
                        return Root { end: Some(p), out: b.out, node: x, cost: Ghost(cost) };
                    }
                    b.line(p, x)
                },
                Go::Node { j, po, opt, compact } => b.node(j, po, opt, compact),
                Go::Props { j, po, own, col, q } => b.props(j, po, own, col, q),
                Go::Entry { p } => b.entry(p),
            };
            m = r;
            proof {
                assert(b.step_own(&b0, (r, Ghost(g)), goal, b0.left(m0) - 5, held(m0)));
                b.lemma_left(m);
                cost = cost + g + 1;
            }
        }
    }
}

/// Reads the root of a document from `j` on, before `k`. If `opt`, it can be missing.
pub fn read_root(x: &Text, j: usize, opt: bool, Ghost(k): Ghost<K>) -> (r: Root)
    requires
        x.wf(),
        j <= x.s().len(),
        level(-1, false, x.s(), k),
    ensures
        ({
            let t = x.s();
            let goal = node_goal(-1, Ctx::BlockIn, t, j as int, e(), opt, false, k);
            match r.end {
                Some(p) => {
                    &&& goal == k(p as int, seq![Item::Node(r.node@)])
                    &&& line_or_end(t, p as int)
                    &&& view(r.out@) == toks(r.node@)
                    &&& j <= p
                    &&& size(r.out@) <= r.cost@
                    &&& r.cost@ <= pace() * (p - j) + 20
                },
                None => goal == none() && r.cost@ <= pace() * (t.len() - j) + 220,
            }
        }),
{
    let b = Block { x: *x, out: Vec::new(), levels: Vec::new(), k: Ghost(k) };
    let po = Own::new();
    proof {
        reveal(Block::inv);
        assert(view(b.out@) =~= Seq::<Tok>::empty());
        assert(is_props(e()));
    }
    b.finish_all(
        Go::Node { j, po, opt, compact: false },
        Ghost(pace() * (x.s().len() - j) + 20),
    )
}

} // verus!
