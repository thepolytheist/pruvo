//! Looking up and down in the tree, for the `select` elements (`pruvo_html_spec::select`). No look up takes
//! more steps than there are nodes, and no walk down meets a node twice, because the nodes are a forest
//! (`pruvo_html_spec::interp::kin`).

use crate::nodes::*;
#[cfg(verus_only)]
use crate::tree_result::{NodeDataX, NodeX};
#[cfg(verus_only)]
use crate::tree_result::{id_view, node_view};
#[cfg(verus_only)]
use crate::words::{SET_C, short};
use crate::words::{Set, word, words};
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_html_spec::interp::kin::*;
#[cfg(verus_only)]
use pruvo_html_spec::interp::sizes::{lemma_sum_push, lemma_sum_total, size_at, sized, sum, total};
use pruvo_html_spec::tree::Nodes;
#[cfg(verus_only)]
use pruvo_html_spec::tree::{attributes_size, data_size, names, value};
use vstd::prelude::*;

verus! {

// Up.

/// `m` is `n` but for which children nodes have, and for the parent of `top`, which is `up` in `m`.
pub open spec fn rehung(n: Nodes, m: Nodes, top: nat, up: Option<nat>) -> bool {
    &&& m.at.len() == n.at.len()
    &&& forall|x: nat| #[trigger] m.element(x) == n.element(x)
    &&& forall|x: nat| #[trigger] m.parent(x) == if x == top {
        up
    } else {
        n.parent(x)
    }
}

impl NodesX {
    /// The children of `id`, in the spec's words.
    pub proof fn lemma_children(self, id: int)
        requires
            0 <= id < self.at@.len(),
        ensures
            self.v().children(id as nat) == ids(self.at@[id].children@),
            self.v().children(id as nat).len() == self.at@[id].children@.len(),
            self.v().at.len() == self.at@.len(),
            self.v().at[id] == node_view(self.at@[id]),
    {
        assert(self.v().at[id] == node_view(self.at@[id]));
        assert(self.v().children(id as nat) =~= ids(self.at@[id].children@));
    }

    /// The node is an element of HTML with one of a few names.
    pub fn named(&self, id: usize, t: &'static [&'static str]) -> (r: (bool, Ghost<nat>))
        requires
            short(t@),
        ensures
            r.0 == self.v().is_html(id as nat, names(t@)),
            r.1@ <= 2000,
    {
        self.is_html(id, &Set::Words(t))
    }

    /// The element `id` has the attribute `name`, which is a short word.
    pub fn has(&self, id: usize, name: &'static str) -> (r: (bool, Ghost<nat>))
        requires
            name@.len() <= 16,
        ensures
            r.0 == self.v().has(id as nat, name),
            r.1@ <= size_at(self.v().at, id as nat) + 40,
    {
        match self.element(id) {
            Some(e) => {
                let (w, Ghost(c)) = word(name);
                let (i, Ghost(d)) = find_value(&e.attributes, &w);
                (i.is_some(), Ghost(c + d))
            },
            None => (false, Ghost(1)),
        }
    }

    pub fn multiple(&self, id: usize) -> (r: (bool, Ghost<nat>))
        ensures
            r.0 == self.v().multiple(id as nat),
            r.1@ <= size_at(self.v().at, id as nat) + 40,
    {
        proof {
            reveal_strlit("multiple");
        }
        self.has(id, "multiple")
    }

    /// The spec's `above`.
    pub fn above(&self, id: usize, t: &'static [&'static str]) -> (r: (Option<usize>, Ghost<nat>))
        requires
            short(t@),
        ensures
            id_view(r.0) == self.v().above(id as nat, self.v().at.len(), names(t@)),
            r.1@ <= 2001 * self.at@.len() + 1,
    {
        let ghost v = self.v();
        let ghost set = names(t@);
        let mut n = self.at.len();
        let mut x = id;
        let ghost mut cost: nat = 1;
        while n > 0
            invariant
                n <= self.at@.len(),
                v == self.v(),
                short(t@),
                set == names(t@),
                v.above(id as nat, v.at.len(), set) == v.above(x as nat, n as nat, set),
                cost <= 2001 * (self.at@.len() - n) + 1,
            decreases n,
        {
            let p = match self.parent(x) {
                None => {
                    return (None, Ghost(cost));
                },
                Some(p) => p,
            };
            let (b, Ghost(c)) = self.named(p, t);
            proof {
                cost = cost + c + 1;
            }
            if b {
                return (Some(p), Ghost(cost));
            }
            x = p;
            n -= 1;
        }
        (None, Ghost(cost))
    }

    /// The spec's `nearest_select`.
    pub fn nearest_select(&self, id: usize) -> (r: (Option<usize>, Ghost<nat>))
        ensures
            id_view(r.0) == self.v().nearest_select(id as nat),
            r.1@ <= 6001 * self.at@.len() + 1,
    {
        let ghost v = self.v();
        let mut n = self.at.len();
        let mut x = id;
        let mut grouped = false;
        let ghost mut cost: nat = 1;
        while n > 0
            invariant
                n <= self.at@.len(),
                v == self.v(),
                v.nearest_from(id as nat, v.at.len(), false) == v.nearest_from(x as nat, n as nat, grouped),
                cost <= 6001 * (self.at@.len() - n) + 1,
            decreases n,
        {
            let p = match self.parent(x) {
                None => {
                    return (None, Ghost(cost));
                },
                Some(p) => p,
            };
            let (a, Ghost(c)) = self.named(p, words!["datalist", "hr", "option", "selectedcontent"]);
            proof {
                cost = cost + c + 1;
            }
            if a {
                return (None, Ghost(cost));
            }
            let (g, Ghost(c)) = self.named(p, words!["optgroup"]);
            proof {
                cost = cost + c;
            }
            if g {
                if grouped {
                    return (None, Ghost(cost));
                }
                grouped = true;
            } else {
                let (s, Ghost(c)) = self.named(p, words!["select"]);
                proof {
                    cost = cost + c;
                }
                if s {
                    return (Some(p), Ghost(cost));
                }
            }
            x = p;
            n -= 1;
        }
        (None, Ghost(cost))
    }

    /// The same in the tree `m`, which is this one but for the parent of `top`. There it is `up`.
    #[allow(unused_variables)]
    pub fn nearest_via(&self, id: usize, top: usize, up: Option<usize>, m: Ghost<Nodes>) -> (r: (Option<usize>, Ghost<nat>))
        requires
            rehung(self.v(), m@, top as nat, id_view(up)),
        ensures
            id_view(r.0) == m@.nearest_select(id as nat),
            r.1@ <= 6001 * self.at@.len() + 1,
    {
        let ghost v = m@;
        let mut n = self.at.len();
        let mut x = id;
        let mut grouped = false;
        let ghost mut cost: nat = 1;
        while n > 0
            invariant
                n <= self.at@.len(),
                v == m@,
                v.at.len() == self.at@.len(),
                rehung(self.v(), v, top as nat, id_view(up)),
                v.nearest_from(id as nat, v.at.len(), false) == v.nearest_from(x as nat, n as nat, grouped),
                cost <= 6001 * (self.at@.len() - n) + 1,
            decreases n,
        {
            let parent = if x == top {
                up
            } else {
                self.parent(x)
            };
            assert(id_view(parent) == v.parent(x as nat));
            let p = match parent {
                None => {
                    return (None, Ghost(cost));
                },
                Some(p) => p,
            };
            assert(v.element(p as nat) == self.v().element(p as nat));
            let (a, Ghost(c)) = self.named(p, words!["datalist", "hr", "option", "selectedcontent"]);
            proof {
                cost = cost + c + 1;
            }
            if a {
                return (None, Ghost(cost));
            }
            let (g, Ghost(c)) = self.named(p, words!["optgroup"]);
            proof {
                cost = cost + c;
            }
            if g {
                if grouped {
                    return (None, Ghost(cost));
                }
                grouped = true;
            } else {
                let (s, Ghost(c)) = self.named(p, words!["select"]);
                proof {
                    cost = cost + c;
                }
                if s {
                    return (Some(p), Ghost(cost));
                }
            }
            x = p;
            n -= 1;
        }
        (None, Ghost(cost))
    }

    /// The spec's `reflected`.
    pub fn reflected(&self, id: usize) -> (r: ((Option<usize>, bool), Ghost<nat>))
        ensures
            (id_view(r.0.0), r.0.1) == self.v().reflected(id as nat),
            r.1@ <= 4001 * self.at@.len() + 1,
    {
        let ghost v = self.v();
        let mut n = self.at.len();
        let mut x = id;
        let mut near: Option<usize> = None;
        let ghost mut cost: nat = 1;
        while n > 0
            invariant
                n <= self.at@.len(),
                v == self.v(),
                v.reflected_from(id as nat, v.at.len(), None) == v.reflected_from(x as nat, n as nat, id_view(near)),
                cost <= 4001 * (self.at@.len() - n) + 1,
            decreases n,
        {
            let p = match self.parent(x) {
                None => {
                    return ((near, false), Ghost(cost));
                },
                Some(p) => p,
            };
            let (s, Ghost(c)) = self.named(p, words!["select"]);
            proof {
                cost = cost + c + 1;
            }
            if s {
                if near.is_some() {
                    return ((near, true), Ghost(cost));
                }
                near = Some(p);
            } else {
                let (o, Ghost(c)) = self.named(p, words!["option", "selectedcontent"]);
                proof {
                    cost = cost + c;
                }
                if o {
                    return ((near, true), Ghost(cost));
                }
            }
            x = p;
            n -= 1;
        }
        ((near, false), Ghost(cost))
    }

    /// The spec's `topmost`.
    pub fn topmost(&self, id: usize) -> (r: (usize, Ghost<nat>))
        ensures
            r.0 as nat == self.v().topmost(id as nat, self.v().at.len()),
            r.1@ <= self.at@.len() + 1,
    {
        let ghost v = self.v();
        let mut n = self.at.len();
        let mut x = id;
        while n > 0
            invariant
                n <= self.at@.len(),
                v == self.v(),
                v.topmost(id as nat, v.at.len()) == v.topmost(x as nat, n as nat),
            decreases n,
        {
            match self.parent(x) {
                None => {
                    return (x, Ghost((self.at@.len() - n + 1) as nat));
                },
                Some(p) => {
                    x = p;
                },
            }
            n -= 1;
        }
        (x, Ghost((self.at@.len() + 1) as nat))
    }
}

// Down.

/// The children of the node `of` from the place `next` on are still to be looked at. `flag` is what the walk
/// knows of `of`.
struct Frame<T> {
    of: usize,
    next: usize,
    flag: T,
}

/// All nodes that are to be looked at, and then what is in them: those of the last frame first.
spec fn todo<T>(n: Nodes, f: Seq<Frame<T>>) -> Seq<nat>
    decreases f.len(),
{
    if f.len() == 0 {
        Seq::empty()
    } else {
        n.children(f.last().of as nat).skip(f.last().next as int) + todo(n, f.drop_last())
    }
}

spec fn framed<T>(n: Nodes, f: Seq<Frame<T>>, rule: spec_fn(nat, T) -> bool) -> bool {
    forall|k: int|
        0 <= k < f.len() ==> (#[trigger] f[k]).of < n.at.len() && f[k].next <= n.children(f[k].of as nat).len()
            && rule(f[k].of as nat, f[k].flag)
}

/// The last frame has nothing left.
proof fn lemma_done<T>(n: Nodes, f: Seq<Frame<T>>)
    requires
        f.len() > 0,
        f.last().next == n.children(f.last().of as nat).len(),
    ensures
        todo(n, f.drop_last()) == todo(n, f),
{
    let s = n.children(f.last().of as nat);
    assert(s.skip(s.len() as int) =~= Seq::empty());
    assert(todo(n, f) =~= todo(n, f.drop_last()));
}

/// The next node of the last frame is taken.
proof fn lemma_taken<T>(n: Nodes, f: Seq<Frame<T>>, h: Seq<Frame<T>>)
    requires
        f.len() > 0,
        f.last().next < n.children(f.last().of as nat).len(),
        h.len() == f.len(),
        h.drop_last() == f.drop_last(),
        h.last().of == f.last().of,
        h.last().next == f.last().next + 1,
    ensures
        todo(n, f).len() > 0,
        todo(n, f)[0] == n.children(f.last().of as nat)[f.last().next as int],
        todo(n, h) == todo(n, f).subrange(1, todo(n, f).len() as int),
{
    let i = f.last().next as int;
    let s = n.children(f.last().of as nat);
    let t = todo(n, f);
    assert(s.skip(i)[0] == s[i]);
    assert(t =~= seq![s[i]] + (s.skip(i + 1) + todo(n, f.drop_last())));
    assert(todo(n, h) =~= t.subrange(1, t.len() as int));
}

/// A walk down the tree `n`. The caller says of each node whether it goes into it. What the walk knows of a
/// node that it went into is `flag`, for which `rule` holds.
#[verifier::reject_recursive_types(T)]
#[allow(dead_code)]
pub struct Walk<T> {
    frames: Vec<Frame<T>>,
    n: Ghost<Nodes>,
    rule: Ghost<spec_fn(nat, T) -> bool>,
    /// The nodes that it met.
    met: Ghost<Seq<nat>>,
    /// How many it can meet.
    most: Ghost<nat>,
    cost: Ghost<nat>,
}

impl<T: Copy> Walk<T> {
    pub closed spec fn todo(self) -> Seq<nat> {
        todo(self.n@, self.frames@)
    }

    pub closed spec fn n(self) -> Nodes {
        self.n@
    }

    pub closed spec fn rule(self) -> spec_fn(nat, T) -> bool {
        self.rule@
    }

    pub closed spec fn met(self) -> Seq<nat> {
        self.met@
    }

    pub closed spec fn most(self) -> nat {
        self.most@
    }

    pub closed spec fn cost(self) -> nat {
        self.cost@
    }

    /// The steps that are paid already.
    pub closed spec fn spare(self) -> int {
        3 * self.met@.len() + 4 - self.cost@ - self.frames@.len()
    }

    pub closed spec fn inv(self) -> bool {
        &&& forest(self.n@)
        &&& framed(self.n@, self.frames@, self.rule@)
        &&& apart(self.n@, self.todo())
        &&& self.met@.no_duplicates()
        &&& forall|k: int| 0 <= k < self.met@.len() ==> !all_in(self.n@, self.todo()).contains(#[trigger] self.met@[k])
        &&& self.met@.len() + all_in(self.n@, self.todo()).len() <= self.most@
        &&& self.spare() >= 0
    }

    /// The node `x` was taken last, and the walk can go into it.
    pub closed spec fn at(self, x: nat) -> bool {
        &&& self.met@.len() > 0
        &&& self.met@.last() == x
        &&& x < self.n@.at.len()
        &&& self.spare() >= 2
        &&& ({
            let s = seq![x] + self.todo();
            &&& apart(self.n@, s)
            &&& forall|k: int| 0 <= k < self.met@.len() - 1 ==> !all_in(self.n@, s).contains(#[trigger] self.met@[k])
            &&& self.met@.len() - 1 + all_in(self.n@, s).len() <= self.most@
        })
    }

    /// How long the walk took, and how large the nodes are that it met.
    pub proof fn lemma_bounds(self)
        requires
            self.inv(),
            sized(self.n()),
        ensures
            self.cost() <= 3 * self.met().len() + 4,
            self.met().len() <= self.most(),
            sum(self.n().at, self.met()) <= self.n().size,
    {
        lemma_sum_total(self.n@.at, self.met@);
    }

    /// A walk that starts at `x`, as if it was met.
    #[allow(unused_variables)]
    pub fn at_node(n: &NodesX, x: usize, rule: Ghost<spec_fn(nat, T) -> bool>) -> (r: Walk<T>)
        requires
            forest(n.v()),
            x < n.at@.len(),
        ensures
            r.inv(),
            r.at(x as nat),
            r.todo() == Seq::<nat>::empty(),
            r.n() == n.v(),
            r.rule() == rule@,
            r.met() == seq![x as nat],
            r.most() == all_in(n.v(), seq![x as nat]).len(),
            r.most() <= n.at@.len(),
    {
        let ghost s = seq![x as nat];
        let r = Walk {
            frames: Vec::new(),
            n: Ghost(n.v()),
            rule,
            met: Ghost(s),
            most: Ghost(all_in(n.v(), s).len()),
            cost: Ghost(1),
        };
        proof {
            lemma_apart_one(n.v(), x as nat);
            lemma_all_in(n.v(), s);
            lemma_take(n.v(), s);
            let e = Seq::<nat>::empty();
            assert(s.subrange(1, 1) =~= e);
            assert(s + e =~= s);
            assert(todo(n.v(), r.frames@) =~= e);
        }
        r
    }

    /// The next node, with what the walk knows of its parent.
    #[allow(clippy::len_zero)]
    pub fn next(&mut self, n: &NodesX) -> (r: Option<(usize, T)>)
        requires
            old(self).inv(),
            old(self).n() == n.v(),
        ensures
            final(self).inv(),
            final(self).n() == old(self).n(),
            final(self).rule() == old(self).rule(),
            final(self).most() == old(self).most(),
            match r {
                None => old(self).todo().len() == 0 && final(self).met() == old(self).met(),
                Some((x, t)) => {
                    let s = old(self).todo();
                    &&& s.len() > 0
                    &&& s[0] == x
                    &&& x < n.at@.len()
                    &&& final(self).todo() == s.subrange(1, s.len() as int)
                    &&& final(self).met() == old(self).met().push(x as nat)
                    &&& final(self).at(x as nat)
                    &&& n.v().parent(x as nat) matches Some(p) && old(self).rule()(p, t)
                },
            },
    {
        let ghost s = self.todo();
        let ghost v = n.v();
        loop
            invariant
                self.inv(),
                self.n@ == v,
                v == n.v(),
                self.todo() == s,
                s == old(self).todo(),
                self.n() == old(self).n(),
                self.rule() == old(self).rule(),
                self.most() == old(self).most(),
                self.met() == old(self).met(),
            decreases self.frames@.len(),
        {
            let ghost w = *self;
            let ghost g = self.frames@;
            if self.frames.len() == 0 {
                return None;
            }
            let k = self.frames.len() - 1;
            let f = &self.frames[k];
            let (of, next, flag) = (f.of, f.next, f.flag);
            assert(g.last() == g[k as int]);
            assert(of < v.at.len());
            proof {
                n.lemma_children(of as int);
            }
            if next >= n.at[of].children.len() {
                let _ = self.frames.pop();
                proof {
                    lemma_done(v, g);
                    assert(self.frames@ =~= g.drop_last());
                    self.cost@ = self.cost@ + 1;
                    assert forall|j: int| 0 <= j < self.frames@.len() implies #[trigger] self.frames@[j] == g[j] by {}
                }
                continue;
            }
            let x = n.at[of].children[next];
            self.frames.set(k, Frame { of, next: next + 1, flag });
            proof {
                let h = self.frames@;
                assert(h.drop_last() =~= g.drop_last());
                lemma_taken(v, g, h);
                assert(s[0] == x);
                lemma_family(v, of as nat);
                assert(v.children(of as nat)[next as int] == x as nat);
                lemma_take(v, s);
                let r = s.subrange(1, s.len() as int);
                assert(seq![x as nat] + r =~= s);
                self.met@ = self.met@.push(x as nat);
                self.cost@ = self.cost@ + 1;
                assert(all_in(v, s).contains(x as nat));
                assert forall|j: int| 0 <= j < h.len() implies (#[trigger] h[j]).of < v.at.len() && h[j].next <= v.children(h[j].of as nat).len()
                    && self.rule@(h[j].of as nat, h[j].flag) by {
                    assert(g[j].of < v.at.len());
                }
                assert forall|j: int| 0 <= j < self.met@.len() implies !all_in(v, r).contains(#[trigger] self.met@[j]) by {
                    if j < w.met@.len() {
                        assert(self.met@[j] == w.met@[j]);
                    }
                }
                assert forall|j: int| 0 <= j < self.met@.len() - 1 implies !all_in(v, s).contains(#[trigger] self.met@[j]) by {
                    assert(self.met@[j] == w.met@[j]);
                }
            }
            return Some((x, flag));
        }
    }

    /// Goes into the node that was taken last.
    #[allow(unused_variables)]
    pub fn enter(&mut self, n: &NodesX, x: usize, flag: T)
        requires
            old(self).inv(),
            old(self).n() == n.v(),
            old(self).at(x as nat),
            old(self).rule()(x as nat, flag),
        ensures
            final(self).inv(),
            final(self).n() == old(self).n(),
            final(self).rule() == old(self).rule(),
            final(self).most() == old(self).most(),
            final(self).met() == old(self).met(),
            final(self).todo() == n.v().children(x as nat) + old(self).todo(),
    {
        let ghost g = self.frames@;
        let ghost v = n.v();
        self.frames.push(Frame { of: x, next: 0, flag });
        proof {
            let h = self.frames@;
            let s = seq![x as nat] + old(self).todo();
            assert(h.drop_last() =~= g);
            assert(v.children(x as nat).skip(0) =~= v.children(x as nat));
            assert(s.subrange(1, s.len() as int) =~= old(self).todo());
            assert(todo(v, h) == next_todo(v, s));
            lemma_next_todo(v, s);
            lemma_take(v, s);
            self.cost@ = self.cost@ + 1;
            assert forall|j: int| 0 <= j < h.len() implies (#[trigger] h[j]).of < v.at.len() && h[j].next <= v.children(h[j].of as nat).len()
                && self.rule@(h[j].of as nat, h[j].flag) by {
                if j < g.len() {
                    assert(h[j] == g[j]);
                }
            }
            assert forall|j: int| 0 <= j < self.met@.len() implies !all_in(v, self.todo()).contains(#[trigger] self.met@[j]) by {
                if j < self.met@.len() - 1 {
                    assert(!all_in(v, s).contains(self.met@[j]));
                }
            }
        }
    }
}

// What the walks find.

/// For a child of `p`: the spec's `in_group`.
pub open spec fn group_in(n: Nodes, select: nat, p: nat) -> bool {
    if n.is_html(p, names(seq!["select", "optgroup"])) {
        p != select && n.is_html(p, names(seq!["optgroup"]))
    } else {
        n.in_group(p, select)
    }
}

/// For a child of `p`: the spec's `disabled`, but for its own attribute.
pub open spec fn off_in(n: Nodes, p: nat) -> bool {
    if n.is_html(p, names(seq!["select", "hr", "datalist", "option", "optgroup"])) {
        n.is_html(p, names(seq!["optgroup"])) && n.has(p, "disabled")
    } else {
        off_at(n, p)
    }
}

pub open spec fn off_at(n: Nodes, id: nat) -> bool {
    match n.above(id, n.at.len(), names(seq!["select", "hr", "datalist", "option", "optgroup"])) {
        Some(p) => n.is_html(p, names(seq!["optgroup"])) && n.has(p, "disabled"),
        None => false,
    }
}

proof fn lemma_from_parent(n: Nodes, select: nat, x: nat, p: nat)
    requires
        forest(n),
        n.parent(x) == Some(p),
    ensures
        n.in_group(x, select) == group_in(n, select, p),
        off_at(n, x) == off_in(n, p),
{
    lemma_above_step(n, x, p, names(seq!["select", "optgroup"]));
    lemma_above_step(n, x, p, names(seq!["select", "hr", "datalist", "option", "optgroup"]));
}

/// Whether a `selectedcontent` is disabled, where `near` says that there is a nearest `select` already.
pub open spec fn shut_at(n: Nodes, id: nat, near: bool) -> bool {
    n.reflected_from(id, n.at.len(), if near { Some(0) } else { None }).1
}

/// The same for a child of `p`.
pub open spec fn shut_in(n: Nodes, p: nat, near: bool) -> bool {
    if n.is_html(p, names(seq!["select"])) {
        near || shut_at(n, p, true)
    } else if n.is_html(p, names(seq!["option", "selectedcontent"])) {
        true
    } else {
        shut_at(n, p, near)
    }
}

proof fn lemma_near(n: Nodes, id: nat, f: nat, a: nat, b: nat)
    ensures
        n.reflected_from(id, f, Some(a)).1 == n.reflected_from(id, f, Some(b)).1,
    decreases f,
{
    if f > 0 {
        if let Some(p) = n.parent(id) {
            lemma_near(n, p, (f - 1) as nat, a, b);
        }
    }
}

proof fn lemma_shut(n: Nodes, x: nat, p: nat, near: bool)
    requires
        forest(n),
        n.parent(x) == Some(p),
    ensures
        shut_at(n, x, near) == shut_in(n, p, near),
{
    let y = if near { Some(0) } else { None };
    lemma_reflected_step(n, x, p, y);
    lemma_near(n, p, n.at.len(), p, 0);
}

proof fn lemma_enabled_push(n: Nodes, s: Seq<nat>, x: nat)
    ensures
        n.first_enabled(s.push(x), 0) == match n.first_enabled(s, 0) {
            Some(y) => Some(y),
            None => if n.disabled(x) {
                None
            } else {
                Some(x)
            },
        },
{
    lemma_enabled_push_from(n, s, x, 0);
}

proof fn lemma_enabled_push_from(n: Nodes, s: Seq<nat>, x: nat, i: nat)
    requires
        i <= s.len(),
    ensures
        n.first_enabled(s.push(x), i) == match n.first_enabled(s, i) {
            Some(y) => Some(y),
            None => if n.disabled(x) {
                None
            } else {
                Some(x)
            },
        },
    decreases s.len() - i,
{
    let t = s.push(x);
    if i < s.len() {
        assert(t[i as int] == s[i as int]);
        lemma_enabled_push_from(n, s, x, i + 1);
    } else {
        assert(t[i as int] == x);
        assert(n.first_enabled(t, i + 1) is None);
    }
}

proof fn lemma_enabled_last(n: Nodes, s: Seq<nat>, x: nat)
    ensures
        n.enabled(s.push(x), s.len() + 1) == if n.is_html(x, names(seq!["selectedcontent"])) && !n.reflected(x).1 {
            n.enabled(s, s.len()).push(x)
        } else {
            n.enabled(s, s.len())
        },
{
    lemma_enabled_prefix(n, s, x, s.len());
}

proof fn lemma_enabled_prefix(n: Nodes, s: Seq<nat>, x: nat, k: nat)
    requires
        k <= s.len(),
    ensures
        n.enabled(s.push(x), k) == n.enabled(s, k),
    decreases k,
{
    if k > 0 {
        lemma_enabled_prefix(n, s, x, (k - 1) as nat);
        assert(s.push(x)[k - 1] == s[k - 1]);
    }
}

proof fn lemma_enabled_split(n: Nodes, s: Seq<nat>, x: nat, r: Seq<nat>)
    ensures
        n.enabled(s + (seq![x] + r), (s + (seq![x] + r)).len()) == n.enabled(s.push(x) + r, (s.push(x) + r).len()),
{
    assert(s + (seq![x] + r) =~= s.push(x) + r);
}

/// The options that a `select` has, and the first of them that is not disabled.
pub struct OptionsFound {
    pub all: Vec<usize>,
    pub enabled: Option<usize>,
}

/// Each step of these walks takes at most this many steps of the parser, and as many as the node is large.
pub const WALK_C: u64 = 16_200;

impl NodesX {
    /// What is in `x`, in tree order: the spec's `descendants` of its children, or, if `with`, of itself.
    pub fn descendants(&self, x: usize, with: bool) -> (r: (Vec<usize>, Ghost<nat>))
        requires
            forest(self.v()),
            x < self.at@.len(),
        ensures
            ids(r.0@) == self.v().descendants(
                if with {
                    seq![x as nat]
                } else {
                    self.v().children(x as nat)
                },
                self.v().at.len(),
            ),
            forall|i: int| 0 <= i < r.0@.len() ==> #[trigger] r.0@[i] < self.at@.len(),
            r.0@.no_duplicates(),
            r.1@ <= 5 * all_in(self.v(), seq![x as nat]).len() + 9,
            r.1@ <= 5 * r.0@.len() + 9,
            r.0@.len() <= all_in(self.v(), seq![x as nat]).len(),
    {
        let ghost v = self.v();
        let ghost one = seq![x as nat];
        let ghost start = if with {
            one
        } else {
            v.children(x as nat)
        };
        let mut w: Walk<()> = Walk::at_node(self, x, Ghost(|p: nat, t: ()| true));
        let mut out: Vec<usize> = Vec::new();
        let mut n = self.at.len();
        w.enter(self, x, ());
        assert(v.children(x as nat) + Seq::<nat>::empty() =~= v.children(x as nat));
        if with {
            out.push(x);
            proof {
                assert(one.subrange(1, 1) =~= Seq::<nat>::empty());
                assert(ids(out@) =~= one);
                assert(v.descendants(start, n as nat) == one + v.descendants(v.children(x as nat), (n - 1) as nat));
            }
            n -= 1;
        } else {
            assert(ids(out@) =~= Seq::<nat>::empty());
            assert(ids(out@) + v.descendants(start, n as nat) =~= v.descendants(start, n as nat));
        }
        let ghost more: Seq<nat> = if with {
            Seq::empty()
        } else {
            one
        };
        assert(w.met() =~= more + ids(out@));
        while n > 0
            invariant
                v == self.v(),
                w.inv(),
                w.n() == v,
                w.rule() == (|p: nat, t: ()| true),
                w.most() == all_in(v, one).len(),
                more.len() <= 1,
                w.met() == more + ids(out@),
                forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i] < self.at@.len(),
                v.descendants(start, v.at.len()) == ids(out@) + v.descendants(w.todo(), n as nat),
            decreases n,
        {
            let ghost s = w.todo();
            match w.next(self) {
                None => {
                    proof {
                        assert(ids(out@) + v.descendants(s, n as nat) =~= ids(out@));
                        assert(v.descendants(w.todo(), 0) =~= Seq::empty());
                        assert(v.descendants(s, n as nat) =~= Seq::empty());
                    }
                    n = 0;
                    proof {
                        assert(v.descendants(w.todo(), n as nat) =~= Seq::empty());
                    }
                },
                Some((y, _)) => {
                    w.enter(self, y, ());
                    let ghost o = out@;
                    out.push(y);
                    proof {
                        lemma_ids_push(o, y);
                        assert(ids(o) + (seq![y as nat] + v.descendants(w.todo(), (n - 1) as nat)) =~= ids(out@) + v.descendants(w.todo(), (n - 1) as nat));
                        assert((more + ids(o)).push(y as nat) =~= more + ids(out@));
                    }
                    n -= 1;
                },
            }
        }
        proof {
            assert(v.descendants(w.todo(), 0) =~= Seq::empty());
            assert(ids(out@) + Seq::<nat>::empty() =~= ids(out@));
            assert(out@.no_duplicates()) by {
                assert forall|i: int, j: int| 0 <= i < j < out@.len() implies out@[i] != out@[j] by {
                    assert(w.met()[i + more.len()] == out@[i] as nat);
                    assert(w.met()[j + more.len()] == out@[j] as nat);
                }
            }
            w.lemma_lengths();
        }
        // For each node a turn of the loop and its place in the result; and the last turn.
        (out, Ghost((w.cost() + 2 * out@.len() + 2) as nat))
    }

    /// The options of `select`: the spec's `options`.
    pub fn options(&self, select: usize) -> (r: (OptionsFound, Ghost<nat>))
        requires
            self.inv(),
            forest(self.v()),
            select < self.at@.len(),
        ensures
            ids(r.0.all@) == self.v().options(select as nat),
            forall|i: int| 0 <= i < r.0.all@.len() ==> #[trigger] r.0.all@[i] < self.at@.len(),
            r.0.all@.no_duplicates(),
            r.0.all@.len() <= self.full@,
            id_view(r.0.enabled) == self.v().first_enabled(ids(r.0.all@), 0),
            r.1@ <= WALK_C * (self.full@ + 1),
    {
        let ghost v = self.v();
        let ghost m = select as nat;
        let ghost start = v.children(m);
        let ghost rule = |p: nat, t: (bool, bool)| t.0 == group_in(v, m, p) && t.1 == off_in(v, p);
        proof {
            reveal_strlit("disabled");
            lemma_total_sized(v);
        }
        let mut w: Walk<(bool, bool)> = Walk::at_node(self, select, Ghost(rule));
        let mut out: Vec<usize> = Vec::new();
        let mut first: Option<usize> = None;
        let mut n = self.at.len();
        // What is known of the select itself.
        let (t0, Ghost(c0)) = self.flags(select);
        let ghost mut cost: nat = c0;
        w.enter(self, select, t0);
        proof {
            assert(v.children(m) + Seq::<nat>::empty() =~= v.children(m));
            assert(ids(out@) =~= Seq::<nat>::empty());
            assert(ids(out@) + v.options_from(m, start, n as nat) =~= v.options_from(m, start, n as nat));
            assert(w.met() =~= Seq::<nat>::empty().push(m));
            lemma_sum_push(v.at, Seq::empty(), m);
        }
        while n > 0
            invariant
                self.inv(),
                v == self.v(),
                m == select as nat,
                w.inv(),
                w.n() == v,
                rule == (|p: nat, t: (bool, bool)| t.0 == group_in(v, m, p) && t.1 == off_in(v, p)),
                w.rule() == rule,
                w.met().len() >= 1,
                w.met()[0] == m,
                w.most() <= self.at@.len(),
                "disabled"@.len() <= 16,
                out@.len() < w.met().len(),
                forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i] < self.at@.len() && w.met().contains(out@[i] as nat),
                out@.no_duplicates(),
                id_view(first) == v.first_enabled(ids(out@), 0),
                cost <= c0 + 8100 * (w.met().len() - 1) + 2 * sum(v.at, w.met()),
                v.options_from(m, start, v.at.len()) == ids(out@) + v.options_from(m, w.todo(), n as nat),
            decreases n,
        {
            let ghost s = w.todo();
            let ghost met = w.met();
            match w.next(self) {
                None => {
                    n = 0;
                    proof {
                        assert(v.options_from(m, s, n as nat) =~= Seq::<nat>::empty());
                        assert(v.options_from(m, w.todo(), n as nat) =~= Seq::<nat>::empty());
                    }
                },
                Some((y, t)) => {
                    let (a, Ghost(c1)) = self.named(y, words!["option"]);
                    let (b, Ghost(c2)) = self.named(y, words!["optgroup"]);
                    let (c, Ghost(c3)) = self.named(y, words!["select", "hr", "option", "datalist", "selectedcontent"]);
                    let ghost o = out@;
                    proof {
                        let p = v.parent(y as nat)->Some_0;
                        assert(rule(p, t));
                        lemma_from_parent(v, m, y as nat, p);
                        lemma_sum_push(v.at, met, y as nat);
                        cost = cost + c1 + c2 + c3 + 2;
                        assert forall|i: int| 0 <= i < o.len() implies w.met().contains(#[trigger] o[i] as nat) && o[i] != y by {
                            let j = met.index_of(o[i] as nat);
                            assert(w.met()[j] == o[i] as nat);
                            assert(w.met()[met.len() as int] == y as nat);
                            assert(w.met().no_duplicates());
                        }
                        assert(w.met()[met.len() as int] == y as nat);
                    }
                    if a {
                        if first.is_none() && !t.1 {
                            let (d, Ghost(c4)) = self.has(y, "disabled");
                            proof {
                                cost = cost + c4;
                            }
                            if !d {
                                first = Some(y);
                            }
                        }
                        out.push(y);
                        proof {
                            lemma_ids_push(o, y);
                            lemma_enabled_push(v, ids(o), y as nat);
                        }
                    }
                    let ghost rest = w.todo();
                    if !(c || (b && t.0)) {
                        let (d, Ghost(c5)) = self.has(y, "disabled");
                        let u = (b || t.0, if b { d } else { t.1 });
                        proof {
                            cost = cost + c5;
                            lemma_flags(v, m, y as nat);
                            assert(w.met()[0] == m && y != select);
                        }
                        w.enter(self, y, u);
                    }
                    n -= 1;
                    proof {
                        let found = if a {
                            seq![y as nat]
                        } else {
                            Seq::<nat>::empty()
                        };
                        assert(v.options_from(m, s, (n + 1) as nat) == found + v.options_from(m, w.todo(), n as nat));
                        assert(ids(o) + (found + v.options_from(m, w.todo(), n as nat)) =~= ids(out@) + v.options_from(m, w.todo(), n as nat));
                    }
                },
            }
        }
        proof {
            assert(v.options_from(m, w.todo(), 0) =~= Seq::empty());
            assert(ids(out@) + Seq::<nat>::empty() =~= ids(out@));
            w.lemma_lengths();
            w.lemma_bounds();
            lemma_total_sized(v);
        }
        (OptionsFound { all: out, enabled: first }, Ghost((cost + w.cost() + 2) as nat))
    }

    /// What a walk for the options of `id` knows of it at the start.
    fn flags(&self, id: usize) -> (r: ((bool, bool), Ghost<nat>))
        requires
            self.inv(),
            id < self.at@.len(),
        ensures
            r.0.0 == group_in(self.v(), id as nat, id as nat),
            r.0.1 == off_in(self.v(), id as nat),
            r.1@ <= 8005 * (self.at@.len() + 1) + 2 * self.full@,
    {
        let ghost v = self.v();
        proof {
            reveal_strlit("disabled");
            lemma_total_sized(v);
        }
        let (a, Ghost(c1)) = self.named(id, words!["select", "optgroup"]);
        let (g, Ghost(c2)) = if a {
            (false, Ghost(0))
        } else {
            let (p, Ghost(c)) = self.above(id, words!["select", "optgroup"]);
            match p {
                None => (false, Ghost(c)),
                Some(p) => {
                    let (b, Ghost(d)) = self.named(p, words!["optgroup"]);
                    (p != id && b, Ghost(c + d))
                },
            }
        };
        let (b, Ghost(c3)) = self.named(id, words!["select", "hr", "datalist", "option", "optgroup"]);
        let (p, Ghost(c4)) = if b {
            (Some(id), Ghost(0))
        } else {
            self.above(id, words!["select", "hr", "datalist", "option", "optgroup"])
        };
        let (o, Ghost(c5)) = match p {
            None => (false, Ghost(0)),
            Some(p) => {
                let (e, Ghost(c)) = self.named(p, words!["optgroup"]);
                let (d, Ghost(f)) = self.has(p, "disabled");
                proof {
                    lemma_size_at(v, p as nat);
                }
                (e && d, Ghost(c + f))
            },
        };
        ((g, o), Ghost(c1 + c2 + c3 + c4 + c5))
    }

    /// The `selectedcontent` elements in `select` that are not disabled: the spec's `contents_of`.
    pub fn contents_of(&self, select: usize) -> (r: (Vec<usize>, Ghost<nat>))
        requires
            self.inv(),
            forest(self.v()),
            select < self.at@.len(),
        ensures
            ids(r.0@) == self.v().contents_of(select as nat),
            forall|i: int| 0 <= i < r.0@.len() ==> #[trigger] r.0@[i] < self.at@.len(),
            r.0@.len() <= self.full@,
            r.1@ <= WALK_C * (self.full@ + 1),
    {
        let ghost v = self.v();
        let ghost m = select as nat;
        let ghost start = v.children(m);
        let ghost rule = |p: nat, t: (bool, bool)| t.0 == shut_in(v, p, false) && t.1 == shut_in(v, p, true);
        let mut w: Walk<(bool, bool)> = Walk::at_node(self, select, Ghost(rule));
        let mut out: Vec<usize> = Vec::new();
        let mut n = self.at.len();
        let (s0, Ghost(c1)) = self.named(select, words!["select"]);
        let (o0, Ghost(c2)) = self.named(select, words!["option", "selectedcontent"]);
        let (a, Ghost(c3)) = self.shut(select, false);
        let (b, Ghost(c4)) = self.shut(select, true);
        let ghost c0 = c1 + c2 + c3 + c4;
        w.enter(self, select, if s0 { (b, true) } else if o0 { (true, true) } else { (a, b) });
        // The nodes that were met, in the spec's order.
        let ghost mut seen: Seq<nat> = Seq::empty();
        proof {
            lemma_total_sized(v);
            assert(v.children(m) + Seq::<nat>::empty() =~= v.children(m));
            assert(ids(out@) =~= Seq::<nat>::empty());
            assert(seen + v.descendants(start, n as nat) =~= v.descendants(start, n as nat));
        }
        while n > 0
            invariant
                self.inv(),
                v == self.v(),
                w.inv(),
                w.n() == v,
                rule == (|p: nat, t: (bool, bool)| t.0 == shut_in(v, p, false) && t.1 == shut_in(v, p, true)),
                w.rule() == rule,
                w.most() <= self.at@.len(),
                out@.len() < w.met().len(),
                forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i] < self.at@.len(),
                v.descendants(start, v.at.len()) == seen + v.descendants(w.todo(), n as nat),
                ids(out@) == v.enabled(seen, seen.len()),
            decreases n,
        {
            let ghost s = w.todo();
            match w.next(self) {
                None => {
                    n = 0;
                    proof {
                        assert(v.descendants(s, n as nat) =~= Seq::<nat>::empty());
                        assert(v.descendants(w.todo(), n as nat) =~= Seq::<nat>::empty());
                    }
                },
                Some((y, t)) => {
                    let (s1, Ghost(d1)) = self.named(y, words!["select"]);
                    let (o1, Ghost(d2)) = self.named(y, words!["option", "selectedcontent"]);
                    let (e1, Ghost(d3)) = self.named(y, words!["selectedcontent"]);
                    proof {
                        let p = v.parent(y as nat)->Some_0;
                        assert(rule(p, t));
                        lemma_shut(v, y as nat, p, false);
                        lemma_shut(v, y as nat, p, true);
                    }
                    w.enter(self, y, if s1 { (t.1, true) } else if o1 { (true, true) } else { t });
                    let ghost o = out@;
                    let ghost q = seen;
                    if e1 && !t.0 {
                        out.push(y);
                    }
                    n -= 1;
                    proof {
                        seen = q.push(y as nat);
                        lemma_enabled_last(v, q, y as nat);
                        lemma_ids_push(o, y);
                        assert(q + (seq![y as nat] + v.descendants(w.todo(), n as nat)) =~= seen + v.descendants(w.todo(), n as nat));
                    }
                },
            }
        }
        proof {
            assert(v.descendants(w.todo(), 0) =~= Seq::empty());
            assert(seen + Seq::<nat>::empty() =~= seen);
            w.lemma_lengths();
            w.lemma_bounds();
        }
        // For each node three names, a turn of the loop and its place in the result; and the last turn.
        (out, Ghost((c0 + 6004 * w.met().len() + w.cost() + 2) as nat))
    }

    /// The spec's `reflected`, for whether it is disabled, where `near` says that there is a nearest `select`.
    fn shut(&self, id: usize, near: bool) -> (r: (bool, Ghost<nat>))
        ensures
            r.0 == shut_at(self.v(), id as nat, near),
            r.1@ <= 4001 * self.at@.len() + 1,
    {
        let ghost v = self.v();
        let mut n = self.at.len();
        let mut x = id;
        let mut met = near;
        let ghost mut cost: nat = 1;
        while n > 0
            invariant
                n <= self.at@.len(),
                v == self.v(),
                shut_at(v, id as nat, near) == v.reflected_from(x as nat, n as nat, if met { Some(0) } else { None }).1,
                cost <= 4001 * (self.at@.len() - n) + 1,
            decreases n,
        {
            let p = match self.parent(x) {
                None => {
                    return (false, Ghost(cost));
                },
                Some(p) => p,
            };
            let (s, Ghost(c)) = self.named(p, words!["select"]);
            proof {
                cost = cost + c + 1;
                lemma_near(v, p as nat, (n - 1) as nat, p as nat, 0);
            }
            if s {
                if met {
                    return (true, Ghost(cost));
                }
                met = true;
            } else {
                let (o, Ghost(c)) = self.named(p, words!["option", "selectedcontent"]);
                proof {
                    cost = cost + c;
                }
                if o {
                    return (true, Ghost(cost));
                }
            }
            x = p;
            n -= 1;
        }
        (false, Ghost(cost))
    }

    /// One of the nodes of `s` is a `selectedcontent`: the spec's `one_is`.
    #[allow(clippy::ptr_arg)]
    pub fn one_is_content(&self, s: &Vec<usize>) -> (r: (bool, Ghost<nat>))
        ensures
            r.0 == self.v().one_is(ids(s@), s@.len(), names(seq!["selectedcontent"])),
            r.1@ <= 2001 * s@.len() + 1,
    {
        let ghost v = self.v();
        let ghost t = ids(s@);
        let ghost set = names(seq!["selectedcontent"]);
        let mut i = s.len();
        let ghost mut cost: nat = 1;
        while i > 0
            invariant
                i <= s@.len(),
                v == self.v(),
                t == ids(s@),
                set == names(seq!["selectedcontent"]),
                v.one_is(t, s@.len(), set) == v.one_is(t, i as nat, set),
                cost <= 2001 * (s@.len() - i) + 1,
            decreases i,
        {
            let (b, Ghost(c)) = self.named(s[i - 1], words!["selectedcontent"]);
            assert(t[i - 1] == s@[i - 1] as nat);
            proof {
                cost = cost + c + 1;
            }
            if b {
                return (true, Ghost(cost));
            }
            i -= 1;
        }
        (false, Ghost(cost))
    }
}

impl<T: Copy> Walk<T> {
    pub proof fn lemma_lengths(self)
        requires
            self.inv(),
        ensures
            self.cost() <= 3 * self.met().len() + 4,
            self.met().len() <= self.most(),
    {
    }
}

proof fn lemma_words(x: Seq<u32>)
    ensures
        names(seq!["optgroup"]).contains(x) == (x == str("optgroup")),
        names(seq!["select", "optgroup"]).contains(x) == (x == str("select") || x == str("optgroup")),
        names(seq!["select", "hr", "option", "datalist", "selectedcontent"]).contains(x) == (x == str("select") || x == str("hr")
            || x == str("option") || x == str("datalist") || x == str("selectedcontent")),
        names(seq!["select", "hr", "datalist", "option", "optgroup"]).contains(x) == (x == str("select") || x == str("hr")
            || x == str("option") || x == str("datalist") || x == str("optgroup")),
{
    let a = names(seq!["optgroup"]);
    assert(a[0] == str("optgroup"));
    let b = names(seq!["select", "optgroup"]);
    assert(b[0] == str("select") && b[1] == str("optgroup"));
    let c = names(seq!["select", "hr", "option", "datalist", "selectedcontent"]);
    assert(c[0] == str("select") && c[1] == str("hr") && c[2] == str("option") && c[3] == str("datalist") && c[4] == str("selectedcontent"));
    let d = names(seq!["select", "hr", "datalist", "option", "optgroup"]);
    assert(d[0] == str("select") && d[1] == str("hr") && d[2] == str("datalist") && d[3] == str("option") && d[4] == str("optgroup"));
}

/// What a walk for options knows of a node that it goes into.
proof fn lemma_flags(n: Nodes, select: nat, x: nat)
    requires
        !n.closed_to_options(x, select),
    ensures
        group_in(n, select, x) == (n.is_html(x, names(seq!["optgroup"])) && x != select || n.in_group(x, select)),
        off_in(n, x) == if n.is_html(x, names(seq!["optgroup"])) {
            n.has(x, "disabled")
        } else {
            off_at(n, x)
        },
{
    if let Some(e) = n.element(x) {
        lemma_words(e.name);
    }
}

proof fn lemma_total_sized(n: Nodes)
    requires
        sized(n),
    ensures
        n.at.len() <= n.size,
{
    pruvo_html_spec::interp::sizes::lemma_total_len(n.at);
}

proof fn lemma_size_at(n: Nodes, id: nat)
    requires
        sized(n),
    ensures
        size_at(n.at, id) <= n.size,
{
    if id < n.at.len() {
        pruvo_html_spec::interp::sizes::lemma_total_update(n.at, id as int, n.at[id as int]);
    }
}

} // verus!
