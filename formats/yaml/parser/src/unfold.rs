//! From cells (`crate::cells`) to the value that a caller gets, with a stack in place of recursion. What an alias
//! names is copied here, once it is known to be within the limits.

use crate::cells::*;
use crate::checks::dup;
use crate::loaded::*;
use crate::number::Link;
#[cfg(verus_only)]
use crate::number::{link_size, linked, links_size};
use crate::numbers::*;
use crate::result::TagX;
#[cfg(verus_only)]
use crate::same::*;
#[cfg(verus_only)]
use crate::types::*;
use crate::types::{is_infinity, is_nan};
#[cfg(verus_only)]
use crate::walk::{flat, group, lemma_flat, pairs_of};
use pruvo_yaml_spec::value::Value;
#[cfg(verus_only)]
use pruvo_yaml_spec::value::*;
use std::rc::Rc;
use vstd::prelude::*;

verus! {

// --- Views ----------------------------------------------------------------------------------------

pub proof fn lemma_value_views_push(xs: Seq<ValueX>, x: ValueX)
    ensures
        value_views(xs.push(x)) == value_views(xs).push(value_view(x)),
    decreases xs.len(),
{
    let ys = xs.push(x);
    if xs.len() == 0 {
        assert(ys.drop_first() =~= xs);
    } else {
        assert(ys.drop_first() =~= xs.drop_first().push(x));
        lemma_value_views_push(xs.drop_first(), x);
    }
    assert(value_views(ys) =~= value_views(xs).push(value_view(x)));
}

pub open spec fn pair_view(x: PairX) -> Pair {
    Pair { key: value_view(x.key), value: value_view(x.value) }
}

proof fn lemma_pair_views_push(xs: Seq<PairX>, x: PairX)
    ensures
        pair_views(xs.push(x)) == pair_views(xs).push(pair_view(x)),
    decreases xs.len(),
{
    let ys = xs.push(x);
    if xs.len() == 0 {
        assert(ys.drop_first() =~= xs);
    } else {
        assert(ys.drop_first() =~= xs.drop_first().push(x));
        lemma_pair_views_push(xs.drop_first(), x);
    }
    assert(pair_views(ys) =~= pair_views(xs).push(pair_view(x)));
}

// --- Parts ----------------------------------------------------------------------------------------

/// A collection that is being made: a sequence has `items`, and a mapping `entries` and perhaps the key of the next.
struct Part {
    map: bool,
    tag: Option<Rc<TagX>>,
    /// Its cell.
    cell: usize,
    /// How many of its cells are done.
    next: usize,
    items: Vec<ValueX>,
    entries: Vec<PairX>,
    key: Option<ValueX>,
}

impl Part {
    spec fn children(&self) -> Seq<Value> {
        if self.map {
            let a = flat(pair_views(self.entries@));
            match self.key {
                Some(k) => a.push(value_view(k)),
                None => a,
            }
        } else {
            value_views(self.items@)
        }
    }

    fn put(&mut self, v: ValueX)
        requires
            old(self).next < usize::MAX,
        ensures
            final(self).children() == old(self).children().push(value_view(v)),
            final(self).next == old(self).next + 1,
            final(self).map == old(self).map,
            final(self).tag == old(self).tag,
            final(self).cell == old(self).cell,
    {
        self.next += 1;
        if !self.map {
            proof {
                lemma_value_views_push(self.items@, v);
            }
            self.items.push(v);
            return;
        }
        let mut k: Option<ValueX> = None;
        core::mem::swap(&mut self.key, &mut k);
        match k {
            None => {
                self.key = Some(v);
            },
            Some(key) => {
                let e = PairX { key, value: v };
                proof {
                    lemma_pair_views_push(self.entries@, e);
                }
                self.entries.push(e);
                proof {
                    let a = pair_views(old(self).entries@);
                    assert(flat(a.push(pair_view(e))) =~= flat(a).push(value_view(e.key)).push(value_view(v)));
                }
            },
        }
    }

    #[allow(non_shorthand_field_patterns, unused_variables)]
    fn value(self) -> (r: ValueX)
        requires
            self.map ==> self.children().len() % 2 == 0,
        ensures
            value_view(r) == group(self.map, kept_tag_view(self.tag), self.children()),
    {
        proof {
            lemma_flat(pair_views(self.entries@));
        }
        let Part { map, tag, cell, next, items, entries, key } = self;
        if map {
            ValueX::Mapping { tag, entries }
        } else {
            ValueX::Sequence { tag, items }
        }
    }
}

#[allow(clippy::manual_map)]
fn share(tag: &Option<Rc<TagX>>) -> (r: Option<Rc<TagX>>)
    ensures
        kept_tag_view(r) == kept_tag_view(*tag),
{
    match tag {
        Some(t) => Some(t.clone()),
        None => None,
    }
}

/// The part `p`, whose next cell is at `p.next`, or is being made if `busy`.
spec fn part_ok(p: Part, st: &Store) -> bool {
    let ks = shape_kids(st.cells@[p.cell as int].shape);
    let s = st.cells@[p.cell as int].shape;
    &&& p.cell < st.cells@.len()
    &&& s is Group
    &&& s->map == p.map
    &&& kept_tag_view(shape_tag(s)) == kept_tag_view(p.tag)
    &&& p.next <= ks.len()
    &&& p.children() == at(ks, st.vals@).take(p.next as int)
}

/// The size of what is left to make of `p`.
spec fn left(p: Part, st: &Store, busy: bool) -> nat {
    let ks = shape_kids(st.cells@[p.cell as int].shape);
    1 + 2 * items_size(at(ks, st.vals@).skip(p.next as int + if busy {
        1int
    } else {
        0
    }))
}

spec fn all_left(ps: Seq<Part>, st: &Store) -> nat
    decreases ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        all_left(ps.drop_last(), st) + left(ps.last(), st, true)
    }
}

/// `b` is what `a` is waiting for.
spec fn waits(a: Part, b: Part, st: &Store) -> bool {
    let ks = shape_kids(st.cells@[a.cell as int].shape);
    a.next < ks.len() && ks[a.next as int] == b.cell
}

spec fn stack_ok(ps: Seq<Part>, st: &Store) -> bool {
    &&& forall|i: int| 0 <= i < ps.len() ==> #[trigger] part_ok(ps[i], st)
    &&& forall|i: int, j: int| 0 <= i && j == i + 1 && j < ps.len() ==> waits(#[trigger] ps[i], #[trigger] ps[j], st)
}

proof fn lemma_sizes(vs: Seq<Value>, i: int)
    requires
        0 <= i < vs.len(),
    ensures
        items_size(vs.skip(i)) == size(vs[i]) + items_size(vs.skip(i + 1)),
{
    assert(vs.skip(i).drop_first() =~= vs.skip(i + 1));
}

proof fn lemma_group_size(map: bool, tag: Option<Seq<u32>>, vs: Seq<Value>)
    requires
        map ==> vs.len() % 2 == 0,
    ensures
        size(group(map, tag, vs)) == 1 + items_size(vs),
{
    if map {
        lemma_pairs(vs);
    }
}

/// A value that is not a collection.
fn leaf(s: &Shape, Ghost(vals): Ghost<Seq<Value>>) -> (r: (Option<ValueX>, Ghost<nat>))
    ensures
        r.0 is None <==> s is Group,
        r.0 is Some ==> value_view(r.0->0) == shape_value(*s, vals) && r.1@ <= size(shape_value(*s, vals)),
        r.0 is None ==> r.1@ == 0,
{
    match s {
        Shape::Null => (Some(ValueX::Null), Ghost(0)),
        Shape::Bool(b) => (Some(ValueX::Bool(*b)), Ghost(0)),
        Shape::Int(t) => {
            let (t, g) = dup(t);
            (Some(ValueX::Int(t)), g)
        },
        Shape::Float(t) => {
            let (t, g) = dup(t);
            (Some(ValueX::Float(t)), g)
        },
        Shape::Str { tag, text } => {
            let (text, g) = dup(text);
            (Some(ValueX::Str { tag: share(tag), text }), g)
        },
        Shape::Group { .. } => (None, Ghost(0)),
    }
}

/// Nothing of a collection's cell.
#[allow(unused_variables)]
fn begin(st: &Store, k: usize, l: LimitsX) -> (r: Part)
    requires
        st.wf(l),
        k < st.cells@.len(),
        st.cells@[k as int].shape is Group,
    ensures
        part_ok(r, st),
        r.cell == k,
        left(r, st, false) + 1 == 2 * size(st.vals@[k as int]),
{
    proof {
        assert(cell_ok(st.cells@[k as int], st.vals@[k as int], k as int, st.vals@, st.chain@, l));
    }
    let (map, tag) = match &st.cells[k].shape {
        Shape::Group { map, tag, .. } => (*map, share(tag)),
        _ => (false, None),
    };
    let r = Part { map, tag, cell: k, next: 0, items: Vec::new(), entries: Vec::new(), key: None };
    proof {
        let s = st.cells@[k as int].shape;
        let vs = at(shape_kids(s), st.vals@);
        assert(flat(Seq::empty()) =~= Seq::empty());
        assert(r.children() =~= Seq::empty());
        assert(vs.take(0) =~= Seq::empty());
        assert(vs.skip(0) =~= vs);
        lemma_group_size(map, kept_tag_view(shape_tag(s)), vs);
    }
    r
}

/// The value of the cell `root`.
pub fn unfold(st: &Store, root: usize, l: LimitsX) -> (r: (ValueX, Ghost<nat>))
    requires
        st.wf(l),
        root < st.cells@.len(),
    ensures
        value_view(r.0) == st.vals@[root as int],
        r.1@ <= 2 * size(st.vals@[root as int]),
{
    proof {
        assert(cell_ok(st.cells@[root as int], st.vals@[root as int], root as int, st.vals@, st.chain@, l));
    }
    let (v, g) = leaf(&st.cells[root].shape, Ghost(st.vals@));
    if let Some(v) = v {
        return (v, g);
    }
    let mut top = begin(st, root, l);
    let mut stack: Vec<Part> = Vec::new();
    let ghost mut cost: nat = 1;
    let ghost all = 2 * size(st.vals@[root as int]);
    loop
        invariant
            st.wf(l),
            root < st.cells@.len(),
            part_ok(top, st),
            stack_ok(stack@, st),
            if stack@.len() == 0 {
                top.cell == root
            } else {
                stack@[0].cell == root && waits(stack@.last(), top, st)
            },
            cost + left(top, st, false) + all_left(stack@, st) <= all,
            all == 2 * size(st.vals@[root as int]),
        decreases left(top, st, false) + all_left(stack@, st),
    {
        let ghost c0 = top.cell as int;
        let ghost vs = at(shape_kids(st.cells@[c0].shape), st.vals@);
        proof {
            assert(cell_ok(st.cells@[c0], st.vals@[c0], c0, st.vals@, st.chain@, l));
        }
        let kids = match &st.cells[top.cell].shape {
            Shape::Group { kids, .. } => kids,
            _ => {
                assert(false);
                return (ValueX::Null, Ghost(cost));
            },
        };
        assert(kids@ == shape_kids(st.cells@[c0].shape));
        if top.next < kids.len() {
            let k = kids[top.next];
            proof {
                lemma_sizes(vs, top.next as int);
                assert(cell_ok(st.cells@[k as int], st.vals@[k as int], k as int, st.vals@, st.chain@, l));
                assert(vs[top.next as int] == st.vals@[k as int]);
            }
            let (v, Ghost(g)) = leaf(&st.cells[k].shape, Ghost(st.vals@));
            match v {
                Some(v) => {
                    proof {
                        assert(vs.take(top.next + 1) =~= vs.take(top.next as int).push(vs[top.next as int]));
                        cost = cost + g + 1;
                        lemma_size_one(st.vals@[k as int]);
                    }
                    top.put(v);
                },
                None => {
                    let mut p = begin(st, k, l);
                    core::mem::swap(&mut p, &mut top);
                    let ghost before = stack@;
                    let ghost q = p;
                    stack.push(p);
                    proof {
                        assert(stack@.drop_last() =~= before);
                        assert(waits(q, top, st));
                        assert(stack_ok(stack@, st)) by {
                            assert forall|i: int, j: int| 0 <= i && j == i + 1 && j < stack@.len() implies waits(
                                #[trigger] stack@[i],
                                #[trigger] stack@[j],
                                st,
                            ) by {
                                if j < before.len() {
                                    assert(waits(before[i], before[j], st));
                                }
                            }
                            assert forall|i: int| 0 <= i < stack@.len() implies #[trigger] part_ok(stack@[i], st) by {
                                if i < before.len() {
                                    assert(part_ok(before[i], st));
                                }
                            }
                        }
                        cost = cost + 1;
                    }
                },
            }
        } else {
            let ghost before = stack@;
            assert(vs.take(top.next as int) =~= vs);
            match stack.pop() {
                None => {
                    return (top.value(), Ghost(cost));
                },
                Some(p) => {
                    let mut p = p;
                    core::mem::swap(&mut p, &mut top);
                    let v = p.value();
                    let ghost q = top;
                    proof {
                        assert(before.drop_last() =~= stack@);
                        assert(part_ok(before[before.len() - 1], st));
                        let ks = shape_kids(st.cells@[q.cell as int].shape);
                        let ws = at(ks, st.vals@);
                        assert(ws.take(q.next + 1) =~= ws.take(q.next as int).push(ws[q.next as int]));
                        assert(value_view(v) == st.vals@[c0]);
                        assert(stack_ok(stack@, st)) by {
                            assert forall|i: int| 0 <= i < stack@.len() implies #[trigger] part_ok(stack@[i], st) by {
                                assert(part_ok(before[i], st));
                            }
                            assert forall|i: int, j: int| 0 <= i && j == i + 1 && j < stack@.len() implies waits(
                                #[trigger] stack@[i],
                                #[trigger] stack@[j],
                                st,
                            ) by {
                                assert(waits(before[i], before[j], st));
                            }
                        }
                        if stack@.len() > 0 {
                            assert(waits(before[before.len() - 2], before[before.len() - 1], st));
                        }
                        cost = cost + 1;
                    }
                    proof {
                        lemma_kids_len(st.cells@[q.cell as int].shape);
                    }
                    top.put(v);
                },
            }
        }
    }
}

proof fn lemma_kids_len(s: Shape)
    ensures
        shape_kids(s).len() <= usize::MAX,
{
    if let Shape::Group { kids, .. } = s {
        assert(kids.len() == kids@.len());
    }
}

pub proof fn lemma_size_one(v: Value)
    ensures
        size(v) >= 1,
{
}

// --- The graph ------------------------------------------------------------------------------------

/// A copy of `x`.
#[allow(clippy::ptr_arg)]
fn dup_kids(x: &Vec<usize>) -> (r: (Vec<usize>, Ghost<nat>))
    ensures
        r.0@ == x@,
        r.1@ == x@.len(),
{
    let mut out: Vec<usize> = Vec::with_capacity(x.len());
    let mut i: usize = 0;
    while i < x.len()
        invariant
            i <= x@.len(),
            out@ == x@.take(i as int),
        decreases x@.len() - i,
    {
        out.push(x[i]);
        i += 1;
        proof {
            assert(x@.take(i as int) =~= x@.take(i - 1).push(x@[i - 1]));
        }
    }
    proof {
        assert(x@.take(i as int) =~= x@);
    }
    (out, Ghost(i as nat))
}

/// Adds the characters of `t`.
#[allow(clippy::ptr_arg)]
fn add_all(out: &mut Vec<u32>, t: &Vec<u32>) -> (r: Ghost<nat>)
    ensures
        final(out)@ == old(out)@ + t@,
        r@ == t@.len(),
{
    let mut i: usize = 0;
    let ghost a = out@;
    assert(a + t@.take(0) =~= a);
    while i < t.len()
        invariant
            i <= t@.len(),
            out@ == a + t@.take(i as int),
        decreases t@.len() - i,
    {
        out.push(t[i]);
        i += 1;
        proof {
            assert(a + t@.take(i as int) =~= (a + t@.take(i - 1)).push(t@[i - 1]));
        }
    }
    proof {
        assert(t@.take(i as int) =~= t@);
    }
    Ghost(i as nat)
}

fn bit_of(b: bool) -> (r: u32)
    ensures
        r == bit(b),
{
    if b {
        1
    } else {
        0
    }
}

fn float_label(t: &Vec<u32>) -> (r: (Vec<u32>, Ghost<nat>))
    requires
        is_float(t@),
        t@.len() <= usize::MAX / 2,
    ensures
        float_says(t@, r.0@),
        r.0@.len() <= 5 + 4 * t@.len(),
        r.1@ <= 15 * t@.len() + 6,
{
    let s = t.as_slice();
    if is_nan(s) {
        let r: Vec<u32> = vec![5];
        assert(r@ =~= seq![5u32]);
        return (r, Ghost(1));
    }
    if is_infinity(s) {
        let b = !t.is_empty() && t[0] == 0x2D;
        let r: Vec<u32> = vec![6, bit_of(b)];
        assert(r@ =~= seq![6u32, bit(is_negative(t@))]);
        return (r, Ghost(2));
    }
    let (x, Ghost(g)) = scaled(s);
    match x {
        Some(x) => {
            let (h, l) = crate::number::split(x.ds.len());
            let mut r: Vec<u32> = vec![4, bit_of(x.neg), bit_of(x.power.neg), h, l];
            let Ghost(g1) = add_all(&mut r, &x.ds);
            let Ghost(g2) = add_all(&mut r, &x.power.ds);
            assert(r@ =~= scaled_label(x));
            (r, Ghost(g + g1 + g2 + 5))
        },
        None => {
            assert(false);
            (Vec::new(), Ghost(0))
        },
    }
}

fn tag_start(first: u32, some: bool, id: usize) -> (r: Vec<u32>)
    ensures
        r@ == seq![first] + tag_label(some, id),
{
    let (h, l) = crate::number::split(id);
    let r = if some {
        vec![first, 1, h, l]
    } else {
        vec![first, 0, 0, 0]
    };
    assert(r@ =~= seq![first] + tag_label(some, id));
    r
}

/// The label of a cell, if it is good.
#[allow(clippy::ptr_arg, unused_variables)]
fn label(c: &Cell, tags: &Vec<usize>, l: LimitsX) -> (r: (Vec<u32>, Ghost<nat>))
    requires
        typed(c.shape),
        shape_tag(c.shape) is Some ==> c.link < tags@.len(),
        c.good && c.shape is Int && has_prefix((c.shape->Int_0)@) ==> (c.shape->Int_0)@.len() - 2 <= l.max_key_digits,
    ensures
        c.good ==> says(c.shape, tags@[c.link as int], r.0@),
        r.0@.len() <= 5 * shape_size(c.shape),
        r.1@ <= (15 + 3 * l.max_key_digits) * shape_size(c.shape),
{
    let ghost m = l.max_key_digits as nat;
    let ghost n = shape_size(c.shape);
    proof {
        assert((15 + 3 * m) * n == 15 * n + 3 * (m * n)) by (nonlinear_arith);
        assert(0 <= m * n) by (nonlinear_arith);
    }
    match &c.shape {
        Shape::Null => {
            let r: Vec<u32> = vec![0];
            assert(r@ =~= seq![0u32]);
            (r, Ghost(1))
        },
        Shape::Bool(b) => {
            let r: Vec<u32> = vec![if *b {
                2
            } else {
                1
            }];
            assert(r@ =~= seq![if *b { 2u32 } else { 1u32 }]);
            (r, Ghost(1))
        },
        Shape::Int(t) => if c.good {
            let (x, Ghost(g)) = int_num(t.as_slice());
            let mut r: Vec<u32> = vec![3, bit_of(x.neg)];
            let Ghost(g1) = add_all(&mut r, &x.ds);
            proof {
                lemma_num(x);
                assert(r@.skip(2) =~= x.ds@);
                let k = t@.len() as int - 2;
                if has_prefix(t@) {
                    assert(3 * k * k <= 3 * (m * n)) by (nonlinear_arith)
                        requires
                            0 <= k <= m,
                            k <= n,
                    ;
                }
            }
            (r, Ghost(g + g1 + 2))
        } else {
            (Vec::new(), Ghost(0))
        },
        Shape::Float(t) => float_label(t),
        Shape::Str { tag, text } => {
            let id = if tag.is_some() {
                tags[c.link]
            } else {
                0
            };
            let mut r = tag_start(7, tag.is_some(), id);
            let Ghost(g) = add_all(&mut r, text);
            assert(tag_label(tag is Some, id) == tag_label(tag is Some, tags@[c.link as int]));
            (r, Ghost(g + 4))
        },
        Shape::Group { map, tag, .. } => {
            let id = if tag.is_some() {
                tags[c.link]
            } else {
                0
            };
            let first = if *map {
                9
            } else {
                8
            };
            let r = tag_start(first, tag.is_some(), id);
            assert(tag_label(tag is Some, id) == tag_label(tag is Some, tags@[c.link as int]));
            (r, Ghost(4))
        },
    }
}

/// The cells as nodes of a graph to number.
#[allow(clippy::ptr_arg)]
pub fn draw(st: &Store, tags: &Vec<usize>, l: LimitsX) -> (r: (Vec<Link>, Ghost<nat>))
    requires
        st.wf(l),
        tags@.len() == st.chain@.len(),
    ensures
        drawn(st.cells@, tags@, r.0@),
        linked(r.0@),
        links_size(r.0@) <= 7 * cells_size(st.cells@),
        r.1@ <= (17 + 3 * l.max_key_digits) * cells_size(st.cells@),
{
    let mut out: Vec<Link> = Vec::new();
    let mut i: usize = 0;
    let ghost cs = st.cells@;
    let ghost m = 17 + 3 * l.max_key_digits as nat;
    let ghost mut cost: nat = 0;
    assert(cs.take(0) =~= Seq::empty());
    assert(m * 0 == 0);
    while i < st.cells.len()
        invariant
            i <= cs.len(),
            cs == st.cells@,
            st.wf(l),
            tags@.len() == st.chain@.len(),
            m == 17 + 3 * l.max_key_digits as nat,
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] drawn_as(cs[k], tags@, out@[k]),
            links_size(out@) <= 7 * cells_size(cs.take(i as int)),
            cost <= m * cells_size(cs.take(i as int)),
        decreases cs.len() - i,
    {
        let c = &st.cells[i];
        proof {
            assert(cell_ok(cs[i as int], st.vals@[i as int], i as int, st.vals@, st.chain@, l));
            assert(cs.take(i + 1).drop_last() =~= cs.take(i as int));
        }
        let (name, Ghost(g)) = label(c, tags, l);
        let (map, kids, Ghost(h)) = match &c.shape {
            Shape::Group { map, kids, .. } => {
                let (ks, g) = dup_kids(kids);
                (*map, ks, g)
            },
            _ => (false, Vec::new(), Ghost(0nat)),
        };
        let ghost before = out@;
        out.push(Link { label: name, map, kids });
        proof {
            assert(kids@ =~= shape_kids(c.shape));
            assert(out@.drop_last() =~= before);
            let a = cells_size(cs.take(i as int));
            let b = shape_size(c.shape);
            assert(cells_size(cs.take(i + 1)) == a + b);
            assert(m * (a + b) == m * a + m * b) by (nonlinear_arith);
            assert(m * b == (15 + 3 * l.max_key_digits as nat) * b + 2 * b) by (nonlinear_arith)
                requires
                    m == 17 + 3 * l.max_key_digits as nat,
            ;
            cost = cost + g + h + 1;
        }
        i += 1;
    }
    proof {
        assert(cs.take(i as int) =~= cs);
        assert forall|k: int, i: int| 0 <= k < out@.len() && 0 <= i < out@[k].kids@.len() implies (#[trigger] out@[k].kids@[i]) < k by {
            assert(drawn_as(cs[k], tags@, out@[k]));
            assert(cell_ok(cs[k], st.vals@[k], k, st.vals@, st.chain@, l));
            assert(shape_kids(cs[k].shape)[i] < k);
        }
        assert forall|k: int| 0 <= k < out@.len() && (#[trigger] out@[k]).map implies out@[k].kids@.len() % 2 == 0 by {
            assert(drawn_as(cs[k], tags@, out@[k]));
            assert(cell_ok(cs[k], st.vals@[k], k, st.vals@, st.chain@, l));
        }
    }
    (out, Ghost(cost))
}

} // verus!
