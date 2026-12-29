//! When two cells have equal values: when the numbers of their nodes in a graph (`crate::number`) are the same.

#[cfg(verus_only)]
use crate::cells::*;
#[cfg(verus_only)]
use crate::graph::{has_kid, owned, used};
#[cfg(verus_only)]
use crate::loaded::LimitsX;
#[cfg(verus_only)]
use crate::number::*;
#[cfg(verus_only)]
use crate::numbers::*;
#[cfg(verus_only)]
use crate::types::*;
#[cfg(verus_only)]
use crate::walk::{group, pairs_of};
#[cfg(verus_only)]
use pruvo_yaml_spec::value::Value;
#[cfg(verus_only)]
use pruvo_yaml_spec::value::*;
use vstd::prelude::*;

verus! {

// --- Tags -----------------------------------------------------------------------------------------

/// Equal numbers are equal tags.
pub proof fn lemma_chars_same(cs: Seq<Link>, ids: Seq<usize>, a: int, b: int)
    requires
        chained(cs),
        numbered(cs, ids, all()),
        0 <= a < cs.len(),
        0 <= b < cs.len(),
    ensures
        ids[a] == ids[b] <==> chars_at(cs, a) == chars_at(cs, b),
    decreases a,
{
    let x = cs[a];
    let y = cs[b];
    assert(chain_ok(x, a) && chain_ok(y, b));
    assert(all()(a) && all()(b));
    let s = chars_at(cs, a);
    let t = chars_at(cs, b);
    if x.kids@.len() > 0 && y.kids@.len() > 0 {
        let c = x.kids@[0] as int;
        let d = y.kids@[0] as int;
        lemma_chars_same(cs, ids, c, d);
        assert(s.drop_last() =~= chars_at(cs, c) && s.last() == x.label@[0]);
        assert(t.drop_last() =~= chars_at(cs, d) && t.last() == y.label@[0]);
        assert(kid(x, 0, ids) == ids[c] && kid(y, 0, ids) == ids[d]);
        assert(x.label@ == y.label@ <==> x.label@[0] == y.label@[0]) by {
            if x.label@[0] == y.label@[0] {
                assert(x.label@ =~= y.label@);
            }
        }
        if s.drop_last() == t.drop_last() && s.last() == t.last() {
            assert(s =~= t);
        }
    } else if x.kids@.len() == 0 && y.kids@.len() == 0 {
        assert(x.label@ =~= y.label@);
    } else {
        assert(s.len() != t.len());
    }
}

// --- Labels ---------------------------------------------------------------------------------------

pub open spec fn bit(b: bool) -> u32 {
    if b {
        1
    } else {
        0
    }
}

/// The label of a float: its sign, digits and power, as [`Scaled`] has them.
pub open spec fn scaled_label(x: Scaled) -> Seq<u32> {
    seq![4u32, bit(x.neg), bit(x.power.neg), high(x.ds.len()), low(x.ds.len())] + x.ds@ + x.power.ds@
}

/// The label of a tag whose number is `id`.
pub open spec fn tag_label(some: bool, id: usize) -> Seq<u32> {
    if some {
        seq![1u32, high(id), low(id)]
    } else {
        seq![0u32, 0u32, 0u32]
    }
}

pub open spec fn float_says(t: Seq<u32>, label: Seq<u32>) -> bool {
    if core_nan()(t) {
        label == seq![5u32]
    } else if core_infinity()(t) {
        label == seq![6u32, bit(is_negative(t))]
    } else {
        exists|x: Scaled| #[trigger]
            x.stands_for(signed_value(mantissa(t)), power_of_ten(t)) && label == scaled_label(x)
    }
}

pub open spec fn int_says(t: Seq<u32>, label: Seq<u32>) -> bool {
    label.len() >= 2 && label[0] == 3 && label[1] <= 1 && is_num(int_value(t), label[1] == 1, label.skip(2))
}

/// The label says what the shape is, but for what is in it. `id` is the number of its tag.
pub open spec fn says(s: Shape, id: usize, label: Seq<u32>) -> bool {
    match s {
        Shape::Null => label == seq![0u32],
        Shape::Bool(b) => label == seq![if b { 2u32 } else { 1u32 }],
        Shape::Int(t) => int_says(t@, label),
        Shape::Float(t) => float_says(t@, label),
        Shape::Str { tag, text } => label == seq![7u32] + tag_label(tag is Some, id) + text@,
        Shape::Group { map, tag, .. } => label == seq![if map { 9u32 } else { 8u32 }] + tag_label(tag is Some, id),
    }
}

proof fn lemma_scaled_labels(x: Scaled, y: Scaled)
    ensures
        scaled_label(x) == scaled_label(y) <==> x.same(&y),
{
    let a = scaled_label(x);
    let b = scaled_label(y);
    if a == b {
        assert(a[1] == bit(x.neg) && b[1] == bit(y.neg));
        assert(a[2] == bit(x.power.neg) && b[2] == bit(y.power.neg));
        assert(a[3] == high(x.ds.len()) && b[3] == high(y.ds.len()));
        assert(a[4] == low(x.ds.len()) && b[4] == low(y.ds.len()));
        lemma_split(x.ds.len(), y.ds.len());
        let n = x.ds@.len() as int;
        assert(a.subrange(5, 5 + n) =~= x.ds@);
        assert(b.subrange(5, 5 + n) =~= y.ds@);
        assert(a.skip(5 + n) =~= x.power.ds@);
        assert(b.skip(5 + n) =~= y.power.ds@);
    }
}

proof fn lemma_float_first(s: Seq<u32>, a: Seq<u32>)
    requires
        float_says(s, a),
    ensures
        a.len() > 0,
        a[0] == if core_nan()(s) {
            5u32
        } else if core_infinity()(s) {
            6u32
        } else {
            4u32
        },
        !core_nan()(s) && core_infinity()(s) ==> a.len() == 2 && a[1] == bit(is_negative(s)),
{
    if !core_nan()(s) && !core_infinity()(s) {
        let x = choose|x: Scaled| #[trigger]
            x.stands_for(signed_value(mantissa(s)), power_of_ten(s)) && a == scaled_label(x);
        assert(a[0] == 4);
    }
}

proof fn lemma_floats(s: Seq<u32>, a: Seq<u32>, t: Seq<u32>, b: Seq<u32>)
    requires
        float_says(s, a),
        float_says(t, b),
    ensures
        a == b <==> same_float(s, t),
        a.len() > 0,
        4 <= a[0] <= 6,
{
    lemma_float_first(s, a);
    lemma_float_first(t, b);
    if !core_nan()(s) && !core_infinity()(s) && !core_nan()(t) && !core_infinity()(t) {
        let x = choose|x: Scaled| #[trigger]
            x.stands_for(signed_value(mantissa(s)), power_of_ten(s)) && a == scaled_label(x);
        let y = choose|x: Scaled| #[trigger]
            x.stands_for(signed_value(mantissa(t)), power_of_ten(t)) && b == scaled_label(x);
        lemma_scaled(x, signed_value(mantissa(s)), power_of_ten(s), y, signed_value(mantissa(t)), power_of_ten(t));
        lemma_scaled_labels(x, y);
    }
}

proof fn lemma_ints(s: Seq<u32>, a: Seq<u32>, t: Seq<u32>, b: Seq<u32>)
    requires
        int_says(s, a),
        int_says(t, b),
    ensures
        a == b <==> int_value(s) == int_value(t),
{
    lemma_num_same(int_value(s), int_value(t), a[1] == 1, a.skip(2), b[1] == 1, b.skip(2));
    if a[1] == b[1] && a.skip(2) == b.skip(2) {
        assert(a =~= seq![a[0], a[1]] + a.skip(2));
        assert(b =~= seq![b[0], b[1]] + b.skip(2));
    }
}

proof fn lemma_tag_labels(p: bool, i: usize, q: bool, j: usize)
    ensures
        tag_label(p, i).len() == 3,
        tag_label(p, i) == tag_label(q, j) <==> p == q && (p ==> i == j),
{
    lemma_split(i, j);
    let a = tag_label(p, i);
    let b = tag_label(q, j);
    if a == b {
        assert(a[0] == bit(p) && b[0] == bit(q));
        if p {
            assert(a[1] == high(i) && b[1] == high(j));
            assert(a[2] == low(i) && b[2] == low(j));
        }
    }
}

/// The first character of a label says which kind it is.
proof fn lemma_first(s: Shape, i: usize, a: Seq<u32>)
    requires
        says(s, i, a),
    ensures
        a.len() > 0,
        match s {
            Shape::Null => a[0] == 0,
            Shape::Bool(b) => a[0] == 1 + bit(b),
            Shape::Int(_) => a[0] == 3,
            Shape::Float(_) => 4 <= a[0] <= 6,
            Shape::Str { .. } => a[0] == 7,
            Shape::Group { map, .. } => a[0] == 8 + bit(map),
        },
{
    if let Shape::Float(t) = s {
        lemma_floats(t@, a, t@, a);
    }
}

/// Labels tell what is not a collection apart as the spec does.
proof fn lemma_leaves(s: Shape, i: usize, a: Seq<u32>, t: Shape, j: usize, b: Seq<u32>, vals: Seq<Value>)
    requires
        says(s, i, a),
        says(t, j, b),
        shape_tag(s) is Some && shape_tag(t) is Some ==> (i == j <==> crate::loaded::kept_tag_view(shape_tag(s))
            == crate::loaded::kept_tag_view(shape_tag(t))),
        !(s is Group && t is Group),
    ensures
        a == b <==> same_value(shape_value(s, vals), shape_value(t, vals)),
{
    lemma_first(s, i, a);
    lemma_first(t, j, b);
    match (s, t) {
        (Shape::Int(x), Shape::Int(y)) => {
            lemma_ints(x@, a, y@, b);
        },
        (Shape::Float(x), Shape::Float(y)) => {
            lemma_floats(x@, a, y@, b);
        },
        (Shape::Str { tag: g, text: x }, Shape::Str { tag: h, text: y }) => {
            lemma_tag_labels(g is Some, i, h is Some, j);
            let p = tag_label(g is Some, i);
            let q = tag_label(h is Some, j);
            assert(a.subrange(1, 4) =~= p && a.skip(4) =~= x@);
            assert(b.subrange(1, 4) =~= q && b.skip(4) =~= y@);
        },
        _ => {},
    }
}

/// So do they collections, but for what is in them.
proof fn lemma_groups(s: Shape, i: usize, a: Seq<u32>, t: Shape, j: usize, b: Seq<u32>)
    requires
        says(s, i, a),
        says(t, j, b),
        s is Group,
        t is Group,
        shape_tag(s) is Some && shape_tag(t) is Some ==> (i == j <==> crate::loaded::kept_tag_view(shape_tag(s))
            == crate::loaded::kept_tag_view(shape_tag(t))),
    ensures
        a == b <==> s->map == t->map && crate::loaded::kept_tag_view(shape_tag(s)) == crate::loaded::kept_tag_view(shape_tag(t)),
{
    lemma_first(s, i, a);
    lemma_first(t, j, b);
    lemma_tag_labels(shape_tag(s) is Some, i, shape_tag(t) is Some, j);
    assert(a.skip(1) =~= tag_label(shape_tag(s) is Some, i));
    assert(b.skip(1) =~= tag_label(shape_tag(t) is Some, j));
}

// --- Equal lists ----------------------------------------------------------------------------------

proof fn lemma_items_same(a: Seq<Value>, b: Seq<Value>)
    ensures
        same_items(a, b) <==> a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> same_value(#[trigger] a[i], b[i]),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        let x = a.drop_first();
        let y = b.drop_first();
        lemma_items_same(x, y);
        if same_items(a, b) {
            assert forall|i: int| 0 <= i < a.len() implies same_value(#[trigger] a[i], b[i]) by {
                if i > 0 {
                    assert(x[i - 1] == a[i] && y[i - 1] == b[i]);
                }
            }
        }
        if a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> same_value(#[trigger] a[i], b[i]) {
            assert(same_value(a[0], b[0]));
            assert forall|i: int| 0 <= i < x.len() implies same_value(#[trigger] x[i], y[i]) by {
                assert(x[i] == a[i + 1] && y[i] == b[i + 1]);
            }
        }
    }
}

pub open spec fn pair_same(p: Pair, q: Pair) -> bool {
    same_value(p.key, q.key) && same_value(p.value, q.value)
}

proof fn lemma_among(p: Pair, b: Seq<Pair>)
    ensures
        among(p, b) <==> exists|j: int| 0 <= j < b.len() && #[trigger] pair_same(p, b[j]),
    decreases b.len(),
{
    if b.len() > 0 {
        let y = b.drop_first();
        lemma_among(p, y);
        if among(p, b) {
            if pair_same(p, b[0]) {
            } else {
                let j = choose|j: int| 0 <= j < y.len() && #[trigger] pair_same(p, y[j]);
                assert(pair_same(p, b[j + 1]));
            }
        }
        if exists|j: int| 0 <= j < b.len() && #[trigger] pair_same(p, b[j]) {
            let j = choose|j: int| 0 <= j < b.len() && #[trigger] pair_same(p, b[j]);
            if j > 0 {
                assert(pair_same(p, y[j - 1]));
            }
        }
    }
}

proof fn lemma_all_among(a: Seq<Pair>, b: Seq<Pair>)
    ensures
        all_among(a, b) <==> forall|i: int| 0 <= i < a.len() ==> among(#[trigger] a[i], b),
    decreases a.len(),
{
    if a.len() > 0 {
        let x = a.drop_first();
        lemma_all_among(x, b);
        if all_among(a, b) {
            assert forall|i: int| 0 <= i < a.len() implies among(#[trigger] a[i], b) by {
                if i > 0 {
                    assert(x[i - 1] == a[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < a.len() ==> among(#[trigger] a[i], b) {
            assert(among(a[0], b));
            assert forall|i: int| 0 <= i < x.len() implies among(#[trigger] x[i], b) by {
                assert(x[i] == a[i + 1]);
            }
        }
    }
}

// --- Cells ----------------------------------------------------------------------------------------

/// The nodes `ls` of a graph are the cells: each links to the same ones, and is labelled if it is good.
pub open spec fn drawn(cells: Seq<Cell>, tags: Seq<usize>, ls: Seq<Link>) -> bool {
    &&& ls.len() == cells.len()
    &&& forall|k: int| 0 <= k < cells.len() ==> #[trigger] drawn_as(cells[k], tags, ls[k])
}

pub open spec fn drawn_as(c: Cell, tags: Seq<usize>, a: Link) -> bool {
    &&& a.map == (c.shape is Group && c.shape->map)
    &&& a.kids@ == shape_kids(c.shape)
    &&& c.good ==> says(c.shape, tags[c.link as int], a.label@)
}

/// What the proofs below take for granted.
pub open spec fn graph_ok(st: &Store, l: LimitsX, tags: Seq<usize>, ls: Seq<Link>) -> bool {
    &&& st.wf(l)
    &&& numbered(st.chain@, tags, all())
    &&& drawn(st.cells@, tags, ls)
}

proof fn lemma_kid_good(st: &Store, l: LimitsX, k: int, i: int)
    requires
        st.wf(l),
        0 <= k < st.cells@.len(),
        st.cells@[k].good,
        0 <= i < shape_kids(st.cells@[k].shape).len(),
    ensures
        shape_kids(st.cells@[k].shape)[i] < k,
        st.cells@[shape_kids(st.cells@[k].shape)[i] as int].good,
{
    let c = st.cells@[k];
    let ks = shape_kids(c.shape);
    let vs = at(ks, st.vals@);
    let m = l.max_key_digits as nat;
    assert(cell_ok(c, st.vals@[k], k, st.vals@, st.chain@, l));
    if c.shape->map {
        lemma_pairs_digits(vs, true, m);
    } else {
        lemma_items_digits(vs, true, m);
    }
    let j = ks[i] as int;
    assert(key_digits_ok(vs[i], true || i % 2 == 0, m));
    assert(cell_ok(st.cells@[j], st.vals@[j], j, st.vals@, st.chain@, l));
}

/// Two good cells have the same number if and only if their values are equal.
pub proof fn lemma_same(st: &Store, l: LimitsX, tags: Seq<usize>, ls: Seq<Link>, ids: Seq<usize>, done: spec_fn(int) -> bool, a: int, b: int)
    requires
        graph_ok(st, l, tags, ls),
        numbered(ls, ids, done),
        0 <= a < ls.len(),
        0 <= b < ls.len(),
        done(a),
        done(b),
        st.cells@[a].good,
        st.cells@[b].good,
    ensures
        ids[a] == ids[b] <==> same_value(st.vals@[a], st.vals@[b]),
    decreases a,
{
    let vals = st.vals@;
    let c = st.cells@[a];
    let d = st.cells@[b];
    let x = ls[a];
    let y = ls[b];
    assert(cell_ok(c, vals[a], a, vals, st.chain@, l));
    assert(cell_ok(d, vals[b], b, vals, st.chain@, l));
    assert(drawn_as(c, tags, x) && drawn_as(d, tags, y));
    let i = tags[c.link as int];
    let j = tags[d.link as int];
    if shape_tag(c.shape) is Some && shape_tag(d.shape) is Some {
        lemma_chars_same(st.chain@, tags, c.link as int, d.link as int);
    }
    if c.shape is Group && d.shape is Group {
        lemma_groups(c.shape, i, x.label@, d.shape, j, y.label@);
        let ks = x.kids@;
        let hs = y.kids@;
        let vs = at(ks, vals);
        let ws = at(hs, vals);
        assert forall|p: int, q: int| 0 <= p < ks.len() && 0 <= q < hs.len() implies (#[trigger] kid(x, p, ids) == #[trigger] kid(y, q, ids)
            <==> same_value(vs[p], ws[q])) by {
            lemma_kid_good(st, l, a, p);
            lemma_kid_good(st, l, b, q);
            assert(done(ls[a].kids@[p] as int) && done(ls[b].kids@[q] as int));
            lemma_same(st, l, tags, ls, ids, done, ks[p] as int, hs[q] as int);
        }
        if x.map && y.map {
            lemma_maps_same(x, y, ids, vs, ws);
        } else if !x.map && !y.map {
            lemma_items_same(vs, ws);
            if ks.len() == hs.len() {
                if forall|p: int| 0 <= p < ks.len() ==> #[trigger] kid(x, p, ids) == kid(y, p, ids) {
                    assert forall|p: int| 0 <= p < vs.len() implies same_value(#[trigger] vs[p], ws[p]) by {
                        assert(kid(x, p, ids) == kid(y, p, ids));
                    }
                }
                if forall|p: int| 0 <= p < vs.len() ==> same_value(#[trigger] vs[p], ws[p]) {
                    assert forall|p: int| 0 <= p < ks.len() implies #[trigger] kid(x, p, ids) == kid(y, p, ids) by {
                        assert(same_value(vs[p], ws[p]));
                    }
                }
            }
        }
    } else {
        lemma_leaves(c.shape, i, x.label@, d.shape, j, y.label@, vals);
        lemma_first(c.shape, i, x.label@);
        lemma_first(d.shape, j, y.label@);
        if !(c.shape is Group) && !(d.shape is Group) {
            assert(!x.map && !y.map);
        }
    }
}

proof fn lemma_maps_same(x: Link, y: Link, ids: Seq<usize>, vs: Seq<Value>, ws: Seq<Value>)
    requires
        x.map,
        y.map,
        vs.len() == x.kids@.len(),
        ws.len() == y.kids@.len(),
        vs.len() % 2 == 0,
        ws.len() % 2 == 0,
        forall|p: int, q: int| 0 <= p < vs.len() && 0 <= q < ws.len() ==> (#[trigger] kid(x, p, ids) == #[trigger] kid(y, q, ids)
            <==> same_value(vs[p], ws[q])),
    ensures
        ({
            let ps = pairs_of(vs);
            let qs = pairs_of(ws);
            (vs.len() == ws.len() && forall|i: int| 0 <= 2 * i < vs.len() ==> #[trigger] has_pair(y, x, i, ids)) <==> ps.len()
                == qs.len() && all_among(ps, qs)
        }),
{
    let ps = pairs_of(vs);
    let qs = pairs_of(ws);
    lemma_all_among(ps, qs);
    assert forall|i: int| 0 <= i < ps.len() implies (#[trigger] has_pair(y, x, i, ids) <==> among(ps[i], qs)) by {
        lemma_among(ps[i], qs);
        if has_pair(y, x, i, ids) {
            let j = choose|j: int| 0 <= 2 * j < y.kids@.len() && #[trigger] same_pair(x, i, y, j, ids);
            assert(kid(x, 2 * i, ids) == kid(y, 2 * j, ids));
            assert(kid(x, 2 * i + 1, ids) == kid(y, 2 * j + 1, ids));
            assert(pair_same(ps[i], qs[j]));
        }
        if among(ps[i], qs) {
            let j = choose|j: int| 0 <= j < qs.len() && #[trigger] pair_same(ps[i], qs[j]);
            assert(kid(x, 2 * i, ids) == kid(y, 2 * j, ids));
            assert(kid(x, 2 * i + 1, ids) == kid(y, 2 * j + 1, ids));
            assert(same_pair(x, i, y, j, ids));
        }
    }
    if forall|i: int| 0 <= 2 * i < vs.len() ==> #[trigger] has_pair(y, x, i, ids) {
        assert forall|i: int| 0 <= i < ps.len() implies among(#[trigger] ps[i], qs) by {
            assert(has_pair(y, x, i, ids));
        }
    }
    if all_among(ps, qs) {
        assert forall|i: int| 0 <= 2 * i < vs.len() implies #[trigger] has_pair(y, x, i, ids) by {
            assert(among(ps[i], qs));
        }
    }
}

// --- Every value ----------------------------------------------------------------------------------

proof fn lemma_items_unique(vs: Seq<Value>)
    ensures
        items_unique_keys(vs) <==> forall|i: int| 0 <= i < vs.len() ==> unique_keys(#[trigger] vs[i]),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let r = vs.drop_first();
        lemma_items_unique(r);
        if items_unique_keys(vs) {
            assert forall|i: int| 0 <= i < vs.len() implies unique_keys(#[trigger] vs[i]) by {
                if i > 0 {
                    assert(vs[i] == r[i - 1]);
                }
            }
        }
        if forall|i: int| 0 <= i < vs.len() ==> unique_keys(#[trigger] vs[i]) {
            assert forall|i: int| 0 <= i < r.len() implies unique_keys(#[trigger] r[i]) by {
                assert(r[i] == vs[i + 1]);
            }
        }
    }
}

proof fn lemma_pairs_unique(vs: Seq<Value>)
    requires
        vs.len() % 2 == 0,
    ensures
        entries_unique_keys(pairs_of(vs)) <==> forall|i: int| 0 <= i < vs.len() ==> unique_keys(#[trigger] vs[i]),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let r = vs.skip(2);
        lemma_pairs_front(vs);
        lemma_pairs_unique(r);
        if entries_unique_keys(pairs_of(vs)) {
            assert forall|i: int| 0 <= i < vs.len() implies unique_keys(#[trigger] vs[i]) by {
                if i >= 2 {
                    assert(vs[i] == r[i - 2]);
                }
            }
        }
        if forall|i: int| 0 <= i < vs.len() ==> unique_keys(#[trigger] vs[i]) {
            assert(unique_keys(vs[0]) && unique_keys(vs[1]));
            assert forall|i: int| 0 <= i < r.len() implies unique_keys(#[trigger] r[i]) by {
                assert(r[i] == vs[i + 2]);
            }
        }
    }
}

/// What is so of a value under the limit in a key is so outside one.
proof fn lemma_digits_out(v: Value, max: nat)
    requires
        key_digits_ok(v, true, max),
    ensures
        key_digits_ok(v, false, max),
    decreases v,
{
    match v {
        Value::Sequence { tag: _, items } => lemma_items_digits_out(items, max),
        Value::Mapping { tag: _, entries } => lemma_entries_digits_out(entries, max),
        _ => {},
    }
}

proof fn lemma_items_digits_out(vs: Seq<Value>, max: nat)
    requires
        items_key_digits_ok(vs, true, max),
    ensures
        items_key_digits_ok(vs, false, max),
    decreases vs,
{
    if vs.len() > 0 {
        lemma_digits_out(vs[0], max);
        lemma_items_digits_out(vs.drop_first(), max);
    }
}

proof fn lemma_entries_digits_out(es: Seq<Pair>, max: nat)
    requires
        entries_key_digits_ok(es, true, max),
    ensures
        entries_key_digits_ok(es, false, max),
    decreases es,
{
    if es.len() > 0 {
        lemma_digits_out(es[0].value, max);
        lemma_entries_digits_out(es.drop_first(), max);
    }
}

/// The value of a collection's cell, over the values of what it has.
proof fn lemma_group_facts(st: &Store, l: LimitsX, k: int)
    requires
        st.wf(l),
        0 <= k < st.cells@.len(),
    ensures
        ({
            let ks = shape_kids(st.cells@[k].shape);
            let m = l.max_key_digits as nat;
            &&& forall|i: int| 0 <= i < ks.len() ==> #[trigger] ks[i] < k
            &&& unique_keys(st.vals@[k]) ==> forall|i: int| 0 <= i < ks.len() ==> unique_keys(st.vals@[(#[trigger] ks[i]) as int])
            &&& key_digits_ok(st.vals@[k], false, m) ==> forall|i: int|
                0 <= i < ks.len() ==> key_digits_ok(st.vals@[(#[trigger] ks[i]) as int], false, m)
            &&& key_digits_ok(st.vals@[k], false, m) <==> keys_good(st.cells@, k) && forall|i: int|
                0 <= i < ks.len() ==> key_digits_ok(st.vals@[(#[trigger] ks[i]) as int], false, m)
        }),
{
    let c = st.cells@[k];
    let ks = shape_kids(c.shape);
    let m = l.max_key_digits as nat;
    let vs = at(ks, st.vals@);
    assert(cell_ok(c, st.vals@[k], k, st.vals@, st.chain@, l));
    assert forall|i: int| 0 <= i < ks.len() implies vs[i] == st.vals@[(#[trigger] ks[i]) as int] by {}
    if c.shape is Group {
        if c.shape->map {
            lemma_pairs_unique(vs);
            lemma_pairs_digits(vs, false, m);
            assert forall|i: int| 0 <= i < ks.len() && key_digits_ok(vs[i], true, m) implies key_digits_ok(#[trigger] vs[i], false, m) by {
                lemma_digits_out(vs[i], m);
            }
            assert forall|i: int| 0 <= i < ks.len() implies st.cells@[(#[trigger] ks[i]) as int].good == key_digits_ok(vs[i], true, m) by {
                let j = ks[i] as int;
                assert(cell_ok(st.cells@[j], st.vals@[j], j, st.vals@, st.chain@, l));
            }
            if key_digits_ok(st.vals@[k], false, m) {
                assert forall|i: int| 0 <= i && 2 * i < ks.len() implies st.cells@[#[trigger] key_at(c.shape, i)].good by {
                    assert(key_digits_ok(vs[2 * i], false || (2 * i) % 2 == 0, m));
                    assert(st.cells@[ks[2 * i] as int].good);
                }
                assert forall|i: int| 0 <= i < ks.len() implies key_digits_ok(st.vals@[(#[trigger] ks[i]) as int], false, m) by {
                    assert(key_digits_ok(vs[i], false || i % 2 == 0, m));
                }
            }
            if keys_good(st.cells@, k) && forall|i: int|
                0 <= i < ks.len() ==> key_digits_ok(st.vals@[(#[trigger] ks[i]) as int], false, m) {
                assert forall|i: int| 0 <= i < vs.len() implies key_digits_ok(#[trigger] vs[i], false || i % 2 == 0, m) by {
                    assert(key_digits_ok(st.vals@[ks[i] as int], false, m));
                    if i % 2 == 0 {
                        assert(st.cells@[key_at(c.shape, i / 2)].good);
                        assert(key_at(c.shape, i / 2) == ks[i]);
                    }
                }
            }
        } else {
            lemma_items_unique(vs);
            lemma_items_digits(vs, false, m);
            if forall|i: int| 0 <= i < ks.len() ==> key_digits_ok(st.vals@[(#[trigger] ks[i]) as int], false, m) {
                assert forall|i: int| 0 <= i < vs.len() implies key_digits_ok(#[trigger] vs[i], false, m) by {
                    assert(key_digits_ok(st.vals@[ks[i] as int], false, m));
                }
            }
        }
    }
}

/// If every key is good, the values are within the limit.
pub proof fn lemma_digits_hold(st: &Store, l: LimitsX, k: int)
    requires
        st.wf(l),
        st.digits,
        0 <= k < st.cells@.len(),
    ensures
        key_digits_ok(st.vals@[k], false, l.max_key_digits as nat),
    decreases k,
{
    lemma_group_facts(st, l, k);
    assert(keys_good(st.cells@, k));
    let ks = shape_kids(st.cells@[k].shape);
    assert forall|i: int| 0 <= i < ks.len() implies key_digits_ok(
        st.vals@[(#[trigger] ks[i]) as int],
        false,
        l.max_key_digits as nat,
    ) by {
        lemma_digits_hold(st, l, ks[i] as int);
    }
}

/// If the value of a cell breaks a rule, that of a root does.
pub proof fn lemma_up(st: &Store, l: LimitsX, roots: Seq<usize>, k: int, digits: bool) -> (r: int)
    requires
        st.wf(l),
        used(st.cells@, roots),
        st.cells@.len() <= usize::MAX,
        0 <= k < st.cells@.len(),
        if digits {
            !key_digits_ok(st.vals@[k], false, l.max_key_digits as nat)
        } else {
            !unique_keys(st.vals@[k])
        },
    ensures
        0 <= r < roots.len(),
        roots[r] < st.cells@.len(),
        if digits {
            !key_digits_ok(st.vals@[roots[r] as int], false, l.max_key_digits as nat)
        } else {
            !unique_keys(st.vals@[roots[r] as int])
        },
    decreases st.cells@.len() - k,
{
    if owned(st.cells@, k) {
        let p = choose|p: int| k < p < st.cells@.len() && #[trigger] has_kid(st.cells@[p].shape, k);
        let ks = shape_kids(st.cells@[p].shape);
        let i = choose|i: int| 0 <= i < ks.len() && #[trigger] ks[i] == k;
        lemma_group_facts(st, l, p);
        assert(ks[i] as int == k);
        lemma_up(st, l, roots, p, digits)
    } else {
        assert(roots.contains(k as usize));
        choose|r: int| 0 <= r < roots.len() && roots[r] == k as usize
    }
}

/// If some key is not good, the value of a root is over the limit.
pub proof fn lemma_digits_fail(st: &Store, l: LimitsX, roots: Seq<usize>) -> (r: int)
    requires
        st.wf(l),
        !st.digits,
        used(st.cells@, roots),
        st.cells@.len() <= usize::MAX,
    ensures
        0 <= r < roots.len(),
        roots[r] < st.cells@.len(),
        !key_digits_ok(st.vals@[roots[r] as int], false, l.max_key_digits as nat),
{
    let k = choose|k: int| 0 <= k < st.cells@.len() && !#[trigger] keys_good(st.cells@, k);
    lemma_group_facts(st, l, k);
    lemma_up(st, l, roots, k, true)
}

/// If the graph has its numbers, all keys are unique.
pub proof fn lemma_unique(st: &Store, l: LimitsX, tags: Seq<usize>, ls: Seq<Link>, ids: Seq<usize>, k: int)
    requires
        graph_ok(st, l, tags, ls),
        numbered(ls, ids, all()),
        st.digits,
        0 <= k < ls.len(),
    ensures
        unique_keys(st.vals@[k]),
    decreases k,
{
    let c = st.cells@[k];
    let ks = shape_kids(c.shape);
    let vs = at(ks, st.vals@);
    lemma_group_facts(st, l, k);
    assert(cell_ok(c, st.vals@[k], k, st.vals@, st.chain@, l));
    assert(drawn_as(c, tags, ls[k]));
    assert forall|i: int| 0 <= i < vs.len() implies unique_keys(#[trigger] vs[i]) by {
        lemma_unique(st, l, tags, ls, ids, ks[i] as int);
    }
    if c.shape is Group {
        if c.shape->map {
            lemma_pairs_unique(vs);
            let es = pairs_of(vs);
            assert(keys_good(st.cells@, k));
            assert(all()(k));
            assert(distinct(ls[k], ids));
            assert forall|i: int, j: int| 0 <= i < j < es.len() implies !same_value(
                (#[trigger] es[i]).key,
                (#[trigger] es[j]).key,
            ) by {
                let a = key_at(c.shape, i);
                let b = key_at(c.shape, j);
                assert(!same_keys(ls[k], i, j, ids));
                assert(st.cells@[a].good && st.cells@[b].good);
                assert(ks[2 * i] < k && ks[2 * j] < k);
                assert(all()(a) && all()(b));
                lemma_same(st, l, tags, ls, ids, all(), a, b);
            }
        } else {
            lemma_items_unique(vs);
        }
    }
}

/// If two keys have the same number, the value of a root has two equal keys.
pub proof fn lemma_repeated(st: &Store, l: LimitsX, tags: Seq<usize>, ls: Seq<Link>, roots: Seq<usize>) -> (r: int)
    requires
        graph_ok(st, l, tags, ls),
        exists|ids: Seq<usize>, done: spec_fn(int) -> bool, k: int, i: int, j: int|
            #[trigger] repeated(ls, ids, done, k, i, j),
        st.digits,
        used(st.cells@, roots),
        st.cells@.len() <= usize::MAX,
    ensures
        0 <= r < roots.len(),
        roots[r] < st.cells@.len(),
        !unique_keys(st.vals@[roots[r] as int]),
{
    let (ids, done, k, i, j) = choose|ids: Seq<usize>, done: spec_fn(int) -> bool, k: int, i: int, j: int|
        #[trigger] repeated(ls, ids, done, k, i, j);
    let c = st.cells@[k];
    let ks = shape_kids(c.shape);
    let vs = at(ks, st.vals@);
    lemma_group_facts(st, l, k);
    assert(cell_ok(c, st.vals@[k], k, st.vals@, st.chain@, l));
    assert(drawn_as(c, tags, ls[k]));
    let es = pairs_of(vs);
    let a = key_at(c.shape, i);
    let b = key_at(c.shape, j);
    assert(keys_good(st.cells@, k));
    assert(st.cells@[a].good && st.cells@[b].good);
    assert(ks[2 * i] < k && ks[2 * j] < k);
    assert(done(ls[k].kids@[2 * i] as int) && done(ls[k].kids@[2 * j] as int));
    lemma_same(st, l, tags, ls, ids, done, a, b);
    assert(same_value(es[i].key, es[j].key));
    lemma_up(st, l, roots, k, false)
}

} // verus!
