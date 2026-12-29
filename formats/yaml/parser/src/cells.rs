//! The values of a stream as a graph: one cell for each node, and an alias links to the cell of what it names. So
//! nothing is copied, and how much the copies would take is known before any is made.

use crate::loaded::LimitsX;
#[cfg(verus_only)]
use crate::loaded::kept_tag_view;
use crate::number::Link;
use crate::result::TagX;
#[cfg(verus_only)]
use crate::result::tag_view;
#[cfg(verus_only)]
use crate::walk::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::compose::larger;
use pruvo_yaml_spec::value::Value;
#[cfg(verus_only)]
use pruvo_yaml_spec::value::*;
use std::rc::Rc;
use vstd::prelude::*;

verus! {

// --- Measures of a collection ---------------------------------------------------------------------

pub proof fn lemma_items_size_push(vs: Seq<Value>, v: Value)
    ensures
        items_size(vs.push(v)) == items_size(vs) + size(v),
    decreases vs.len(),
{
    let ws = vs.push(v);
    if vs.len() == 0 {
        assert(ws.drop_first() =~= vs);
    } else {
        assert(ws.drop_first() =~= vs.drop_first().push(v));
        lemma_items_size_push(vs.drop_first(), v);
    }
}

proof fn lemma_items_nesting_push(vs: Seq<Value>, v: Value)
    ensures
        items_nesting(vs.push(v)) == larger(items_nesting(vs), nesting(v)),
    decreases vs.len(),
{
    let ws = vs.push(v);
    if vs.len() == 0 {
        assert(ws.drop_first() =~= vs);
    } else {
        assert(ws.drop_first() =~= vs.drop_first().push(v));
        lemma_items_nesting_push(vs.drop_first(), v);
    }
}

pub proof fn lemma_items_digits(vs: Seq<Value>, in_key: bool, max: nat)
    ensures
        items_key_digits_ok(vs, in_key, max) <==> forall|i: int|
            0 <= i < vs.len() ==> key_digits_ok(#[trigger] vs[i], in_key, max),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let r = vs.drop_first();
        lemma_items_digits(r, in_key, max);
        if items_key_digits_ok(vs, in_key, max) {
            assert forall|i: int| 0 <= i < vs.len() implies key_digits_ok(#[trigger] vs[i], in_key, max) by {
                if i > 0 {
                    assert(vs[i] == r[i - 1]);
                }
            }
        }
        if forall|i: int| 0 <= i < vs.len() ==> key_digits_ok(#[trigger] vs[i], in_key, max) {
            assert forall|i: int| 0 <= i < r.len() implies key_digits_ok(#[trigger] r[i], in_key, max) by {
                assert(r[i] == vs[i + 1]);
            }
        }
    }
}

pub proof fn lemma_pairs_front(vs: Seq<Value>)
    requires
        vs.len() >= 2,
    ensures
        pairs_of(vs).len() > 0,
        pairs_of(vs)[0] == (Pair { key: vs[0], value: vs[1] }),
        pairs_of(vs).drop_first() == pairs_of(vs.skip(2)),
        vs.drop_first().drop_first() == vs.skip(2),
{
    let r = vs.skip(2);
    assert(vs.drop_first().drop_first() =~= r);
    assert(pairs_of(vs).drop_first() =~= pairs_of(r)) by {
        assert forall|i: int| 0 <= i < r.len() / 2 implies pairs_of(vs).drop_first()[i] == pairs_of(r)[i] by {
            assert(vs[2 * (i + 1)] == r[2 * i]);
            assert(vs[2 * (i + 1) + 1] == r[2 * i + 1]);
        }
    }
}

/// The size and nesting of entries are those of their keys and values.
pub proof fn lemma_pairs(vs: Seq<Value>)
    requires
        vs.len() % 2 == 0,
    ensures
        entries_size(pairs_of(vs)) == items_size(vs),
        entries_nesting(pairs_of(vs)) == items_nesting(vs),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let r = vs.drop_first();
        lemma_pairs_front(vs);
        lemma_pairs(vs.skip(2));
        assert(r[0] == vs[1]);
        assert(r.len() > 0);
        assert(items_size(r) == size(r[0]) + items_size(r.drop_first()));
        assert(items_size(vs) == size(vs[0]) + items_size(r));
        assert(items_nesting(r) == larger(nesting(r[0]), items_nesting(r.drop_first())));
        assert(items_nesting(vs) == larger(nesting(vs[0]), items_nesting(r)));
        let ps = pairs_of(vs);
        assert(entries_size(ps) == size(ps[0].key) + size(ps[0].value) + entries_size(ps.drop_first()));
        assert(entries_nesting(ps) == larger(
            larger(nesting(ps[0].key), nesting(ps[0].value)),
            entries_nesting(ps.drop_first()),
        ));
    }
}

pub proof fn lemma_pairs_digits(vs: Seq<Value>, in_key: bool, max: nat)
    requires
        vs.len() % 2 == 0,
    ensures
        entries_key_digits_ok(pairs_of(vs), in_key, max) <==> (forall|i: int|
            0 <= i < vs.len() ==> key_digits_ok(#[trigger] vs[i], in_key || i % 2 == 0, max)),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let r = vs.skip(2);
        lemma_pairs_front(vs);
        lemma_pairs_digits(r, in_key, max);
        if entries_key_digits_ok(pairs_of(vs), in_key, max) {
            assert forall|i: int| 0 <= i < vs.len() implies key_digits_ok(#[trigger] vs[i], in_key || i % 2 == 0, max) by {
                if i >= 2 {
                    assert(vs[i] == r[i - 2]);
                    assert((i - 2) % 2 == i % 2);
                }
            }
        }
        if forall|i: int| 0 <= i < vs.len() ==> key_digits_ok(#[trigger] vs[i], in_key || i % 2 == 0, max) {
            assert(key_digits_ok(vs[0], true, max) && key_digits_ok(vs[1], in_key, max));
            assert forall|i: int| 0 <= i < r.len() implies key_digits_ok(#[trigger] r[i], in_key || i % 2 == 0, max) by {
                assert(r[i] == vs[i + 2]);
                assert((i + 2) % 2 == i % 2);
            }
        }
    }
}

// --- Cells ----------------------------------------------------------------------------------------

/// What a value is, but for what is in it.
pub enum Shape {
    Null,
    Bool(bool),
    Int(Vec<u32>),
    Float(Vec<u32>),
    Str { tag: Option<Rc<TagX>>, text: Vec<u32> },
    /// A sequence, or a mapping with its keys and values in turn. `kids` are their cells.
    Group { map: bool, tag: Option<Rc<TagX>>, kids: Vec<usize> },
}

/// A value: its shape, and what is known of it.
pub struct Cell {
    pub shape: Shape,
    /// The node of the graph of tags that is the tag, if it has one.
    pub link: usize,
    /// The size of the value, if it can be counted.
    pub size: Option<usize>,
    /// How deep the value nests, if it is within the limit.
    pub depth: Option<usize>,
    /// Whether it could be in a key, by the limit on digits.
    pub good: bool,
}

pub open spec fn cap(n: nat) -> Option<usize> {
    if n <= usize::MAX {
        Some(n as usize)
    } else {
        None
    }
}

pub open spec fn cap_at(n: nat, max: usize) -> Option<usize> {
    if n <= max {
        Some(n as usize)
    } else {
        None
    }
}

/// The values of the cells `ks`.
pub open spec fn at(ks: Seq<usize>, vals: Seq<Value>) -> Seq<Value> {
    Seq::new(ks.len(), |i: int| vals[ks[i] as int])
}

pub open spec fn shape_value(s: Shape, vals: Seq<Value>) -> Value {
    match s {
        Shape::Null => Value::Null,
        Shape::Bool(b) => Value::Bool(b),
        Shape::Int(t) => Value::Int(t@),
        Shape::Float(t) => Value::Float(t@),
        Shape::Str { tag, text } => Value::Str { tag: kept_tag_view(tag), text: text@ },
        Shape::Group { map, tag, kids } => group(map, kept_tag_view(tag), at(kids@, vals)),
    }
}

pub open spec fn shape_tag(s: Shape) -> Option<Rc<TagX>> {
    match s {
        Shape::Str { tag, .. } => tag,
        Shape::Group { tag, .. } => tag,
        _ => None,
    }
}

pub open spec fn shape_kids(s: Shape) -> Seq<usize> {
    match s {
        Shape::Group { kids, .. } => kids@,
        _ => Seq::empty(),
    }
}

/// One, its characters and its links.
pub open spec fn shape_size(s: Shape) -> nat {
    1 + match s {
        Shape::Int(t) => t@.len(),
        Shape::Float(t) => t@.len(),
        Shape::Str { text, .. } => text@.len(),
        Shape::Group { kids, .. } => kids@.len(),
        _ => 0,
    }
}

pub open spec fn cells_size(cs: Seq<Cell>) -> nat
    decreases cs.len(),
{
    if cs.len() == 0 {
        0
    } else {
        cells_size(cs.drop_last()) + shape_size(cs.last().shape)
    }
}

/// It links to cells before `n`, and a mapping to as many values as keys.
pub open spec fn shape_ok(s: Shape, n: int) -> bool {
    &&& forall|i: int| 0 <= i < shape_kids(s).len() ==> #[trigger] shape_kids(s)[i] < n
    &&& s is Group && s->map ==> shape_kids(s).len() % 2 == 0
}

// --- Tags as a graph ------------------------------------------------------------------------------

/// Each node of the graph of tags is empty, or another node before it and one character more.
pub open spec fn chained(cs: Seq<Link>) -> bool {
    forall|k: int| 0 <= k < cs.len() ==> #[trigger] chain_ok(cs[k], k)
}

pub open spec fn chain_ok(c: Link, k: int) -> bool {
    &&& !c.map
    &&& c.label@.len() == c.kids@.len()
    &&& c.kids@.len() == 0 || (c.kids@.len() == 1 && c.kids@[0] < k)
}

/// The characters of the node `k`.
pub open spec fn chars_at(cs: Seq<Link>, k: int) -> Seq<u32>
    decreases k,
{
    if 0 <= k < cs.len() && cs[k].kids@.len() > 0 && 0 <= cs[k].kids@[0] < k {
        chars_at(cs, cs[k].kids@[0] as int).push(cs[k].label@[0])
    } else {
        Seq::empty()
    }
}

/// The node `link` is the tag `tag`.
pub open spec fn link_ok(tag: Option<Rc<TagX>>, link: usize, cs: Seq<Link>) -> bool {
    match tag {
        None => true,
        Some(t) => *t is Full && link < cs.len() && kept_tag_view(tag) == Some(chars_at(cs, link as int)),
    }
}

pub proof fn lemma_chain_grows(a: Seq<Link>, b: Seq<Link>, k: int)
    requires
        a.len() <= b.len(),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i],
        0 <= k < a.len(),
    ensures
        chars_at(a, k) == chars_at(b, k),
    decreases k,
{
    assert(b[k] == a[k]);
    if a[k].kids@.len() > 0 && 0 <= a[k].kids@[0] < k {
        lemma_chain_grows(a, b, a[k].kids@[0] as int);
    }
}

/// Adds the characters `s` after the node `from`.
#[allow(clippy::ptr_arg)]
pub fn extend(cs: &mut Vec<Link>, from: usize, s: &Vec<u32>) -> (r: (usize, Ghost<nat>))
    requires
        chained(old(cs)@),
        from < old(cs)@.len(),
    ensures
        chained(final(cs)@),
        old(cs)@.len() <= final(cs)@.len(),
        forall|i: int| 0 <= i < old(cs)@.len() ==> #[trigger] final(cs)@[i] == old(cs)@[i],
        final(cs)@.len() == old(cs)@.len() + s@.len(),
        r.0 < final(cs)@.len(),
        chars_at(final(cs)@, r.0 as int) == chars_at(old(cs)@, from as int) + s@,
        crate::number::links_size(final(cs)@) == crate::number::links_size(old(cs)@) + 3 * s@.len(),
        r.1@ == 4 * s@.len(),
{
    let mut at = from;
    let mut i: usize = 0;
    let ghost c0 = cs@;
    proof {
        assert(s@.take(0) =~= Seq::empty());
        assert(chars_at(c0, from as int) + s@.take(0) =~= chars_at(c0, from as int));
    }
    while i < s.len()
        invariant
            c0 == old(cs)@,
            i <= s@.len(),
            chained(cs@),
            c0.len() <= cs@.len(),
            forall|i: int| 0 <= i < c0.len() ==> #[trigger] cs@[i] == c0[i],
            cs@.len() == c0.len() + i,
            at < cs@.len(),
            chars_at(cs@, at as int) == chars_at(c0, from as int) + s@.take(i as int),
            crate::number::links_size(cs@) == crate::number::links_size(c0) + 3 * i,
        decreases s@.len() - i,
    {
        let ghost c1 = cs@;
        let label = vec![s[i]];
        let kids = vec![at];
        let n = cs.len();
        cs.push(Link { label, map: false, kids });
        proof {
            assert(cs@.drop_last() =~= c1);
            lemma_chain_grows(c1, cs@, at as int);
            assert(s@.take(i + 1) =~= s@.take(i as int).push(s@[i as int]));
            assert(chain_ok(cs@[n as int], n as int));
            assert forall|k: int| 0 <= k < cs@.len() implies #[trigger] chain_ok(cs@[k], k) by {
                if k < n {
                    assert(chain_ok(c1[k], k));
                }
            }
            assert(chars_at(cs@, n as int) =~= chars_at(c0, from as int) + s@.take(i + 1));
        }
        at = n;
        i += 1;
    }
    proof {
        assert(s@.take(i as int) =~= s@);
    }
    (at, Ghost(4 * i as nat))
}

// --- The store ------------------------------------------------------------------------------------

/// The cells of the documents so far.
pub struct Store {
    pub cells: Vec<Cell>,
    /// The value of each cell.
    pub vals: Ghost<Seq<Value>>,
    /// The graph of tags.
    pub chain: Vec<Link>,
    /// Whether every key is good.
    pub digits: bool,
}

/// A number is written as one.
pub open spec fn typed(s: Shape) -> bool {
    match s {
        Shape::Int(t) => is_int(t@),
        Shape::Float(t) => is_float(t@) && t@.len() <= usize::MAX / 2,
        _ => true,
    }
}

pub open spec fn cell_ok(c: Cell, v: Value, k: int, vals: Seq<Value>, cs: Seq<Link>, l: LimitsX) -> bool {
    &&& shape_ok(c.shape, k)
    &&& typed(c.shape)
    &&& shape_value(c.shape, vals) == v
    &&& link_ok(shape_tag(c.shape), c.link, cs)
    &&& c.size == cap(size(v))
    &&& c.depth == cap_at(nesting(v), l.max_depth)
    &&& c.good == key_digits_ok(v, true, l.max_key_digits as nat)
}

/// The keys of the cell `k` are good.
pub open spec fn keys_good(cells: Seq<Cell>, k: int) -> bool {
    let s = cells[k].shape;
    s is Group && s->map ==> forall|i: int| 0 <= i && 2 * i < shape_kids(s).len() ==> cells[#[trigger] key_at(s, i)].good
}

pub open spec fn key_at(s: Shape, i: int) -> int {
    shape_kids(s)[2 * i] as int
}

impl Store {
    pub open spec fn wf(&self, l: LimitsX) -> bool {
        &&& self.vals@.len() == self.cells@.len()
        &&& chained(self.chain@)
        &&& forall|k: int|
            0 <= k < self.cells@.len() ==> #[trigger] cell_ok(self.cells@[k], self.vals@[k], k, self.vals@, self.chain@, l)
        &&& self.digits <==> forall|k: int| 0 <= k < self.cells@.len() ==> #[trigger] keys_good(self.cells@, k)
    }

    /// What was in `a` is still there.
    pub open spec fn grown(&self, a: &Store) -> bool {
        &&& a.cells@.len() <= self.cells@.len()
        &&& a.vals@.len() <= self.vals@.len()
        &&& a.chain@.len() <= self.chain@.len()
        &&& forall|k: int| 0 <= k < a.cells@.len() ==> #[trigger] self.cells@[k] == a.cells@[k]
        &&& forall|k: int| 0 <= k < a.vals@.len() ==> #[trigger] self.vals@[k] == a.vals@[k]
        &&& forall|k: int| 0 <= k < a.chain@.len() ==> #[trigger] self.chain@[k] == a.chain@[k]
    }
}

proof fn lemma_at_grows(ks: Seq<usize>, a: Seq<Value>, b: Seq<Value>)
    requires
        a.len() <= b.len(),
        forall|k: int| 0 <= k < a.len() ==> #[trigger] b[k] == a[k],
        forall|i: int| 0 <= i < ks.len() ==> #[trigger] ks[i] < a.len(),
    ensures
        at(ks, a) == at(ks, b),
{
    assert(at(ks, a) =~= at(ks, b));
}

/// What is said of a cell stays so when others come.
pub proof fn lemma_cell_grows(c: Cell, v: Value, k: int, a: Seq<Value>, b: Seq<Value>, x: Seq<Link>, y: Seq<Link>, l: LimitsX)
    requires
        cell_ok(c, v, k, a, x, l),
        k <= a.len() <= b.len(),
        forall|k: int| 0 <= k < a.len() ==> #[trigger] b[k] == a[k],
        x.len() <= y.len(),
        forall|i: int| 0 <= i < x.len() ==> #[trigger] y[i] == x[i],
    ensures
        cell_ok(c, v, k, b, y, l),
{
    lemma_at_grows(shape_kids(c.shape), a, b);
    if shape_tag(c.shape) is Some {
        lemma_chain_grows(x, y, c.link as int);
    }
}

/// The size and so on of a collection.
struct Total {
    size: Option<usize>,
    depth: Option<usize>,
    good: bool,
    keys: bool,
}

pub fn plus(a: Option<usize>, b: Option<usize>) -> (r: Option<usize>)
    ensures
        forall|x: nat, y: nat| a == cap(x) && b == cap(y) ==> r == #[trigger] cap(x + y),
{
    match (a, b) {
        (Some(x), Some(y)) => if x <= usize::MAX - y {
            Some(x + y)
        } else {
            None
        },
        _ => None,
    }
}

fn deeper(a: Option<usize>, b: Option<usize>, Ghost(max): Ghost<usize>) -> (r: Option<usize>)
    ensures
        forall|x: nat, y: nat| a == cap_at(x, max) && b == cap_at(y, max) ==> r == #[trigger] cap_at(larger(x, y), max),
{
    match (a, b) {
        (Some(x), Some(y)) => if x >= y {
            Some(x)
        } else {
            Some(y)
        },
        _ => None,
    }
}

impl Store {
    /// The measures of a collection of the cells `kids`.
    #[allow(clippy::ptr_arg)]
    fn total(&self, map: bool, kids: &Vec<usize>, l: LimitsX) -> (r: (Total, Ghost<nat>))
        requires
            self.wf(l),
            forall|i: int| 0 <= i < kids@.len() ==> #[trigger] kids@[i] < self.cells@.len(),
            map ==> kids@.len() % 2 == 0,
        ensures
            ({
                let v = group(map, None, at(kids@, self.vals@));
                &&& r.0.size == cap(size(v))
                &&& r.0.depth == cap_at(nesting(v), l.max_depth)
                &&& r.0.good == key_digits_ok(v, true, l.max_key_digits as nat)
                &&& r.0.keys == (map ==> forall|i: int|
                    0 <= i && 2 * i < kids@.len() ==> self.cells@[(#[trigger] twice(kids@, i)) as int].good)
            }),
            r.1@ == kids@.len(),
    {
        let ghost vs = at(kids@, self.vals@);
        let ghost m = l.max_key_digits as nat;
        let ghost d = l.max_depth;
        let mut size: Option<usize> = Some(1);
        let mut depth: Option<usize> = Some(0);
        let mut good = true;
        let mut keys = true;
        let mut i: usize = 0;
        while i < kids.len()
            invariant
                i <= kids@.len(),
                self.wf(l),
                forall|i: int| 0 <= i < kids@.len() ==> #[trigger] kids@[i] < self.cells@.len(),
                vs == at(kids@, self.vals@),
                m == l.max_key_digits,
                d == l.max_depth,
                size == cap(1 + items_size(vs.take(i as int))),
                depth == cap_at(items_nesting(vs.take(i as int)), d),
                good == (forall|j: int| 0 <= j < i ==> key_digits_ok(#[trigger] vs[j], true, m)),
                keys == (map ==> forall|j: int| 0 <= j && 2 * j < i ==> self.cells@[(#[trigger] twice(kids@, j)) as int].good),
            decreases kids@.len() - i,
        {
            let c = &self.cells[kids[i]];
            let ghost v = vs[i as int];
            proof {
                let k = kids@[i as int] as int;
                assert(cell_ok(self.cells@[k], self.vals@[k], k, self.vals@, self.chain@, l));
                assert(vs.take(i + 1) =~= vs.take(i as int).push(v));
                lemma_items_size_push(vs.take(i as int), v);
                lemma_items_nesting_push(vs.take(i as int), v);
                assert(1 + items_size(vs.take(i as int)) + pruvo_yaml_spec::value::size(v) == 1 + items_size(vs.take(i + 1)));
            }
            size = plus(size, c.size);
            depth = deeper(depth, c.depth, Ghost(d));
            good = good && c.good;
            keys = keys && (!map || i % 2 == 1 || c.good);
            proof {
                if i % 2 == 0 {
                    assert(twice(kids@, i as int / 2) == kids@[i as int]);
                }
            }
            i += 1;
        }
        proof {
            assert(vs.take(i as int) =~= vs);
            if map {
                lemma_pairs(vs);
                lemma_pairs_digits(vs, true, m);
            } else {
                lemma_items_digits(vs, true, m);
            }
        }
        let depth = match depth {
            Some(x) if x < l.max_depth => Some(x + 1),
            _ => None,
        };
        (Total { size, depth, good, keys }, Ghost(i as nat))
    }

    /// Adds a cell.
    pub fn add(&mut self, shape: Shape, link: usize, l: LimitsX) -> (r: (usize, Ghost<nat>))
        requires
            old(self).wf(l),
            shape_ok(shape, old(self).cells@.len() as int),
            typed(shape),
            link_ok(shape_tag(shape), link, old(self).chain@),
        ensures
            final(self).wf(l),
            final(self).grown(old(self)),
            final(self).chain == old(self).chain,
            r.0 == old(self).cells@.len(),
            final(self).cells@.len() == r.0 + 1,
            final(self).vals@ == old(self).vals@.push(shape_value(shape, old(self).vals@)),
            final(self).cells@[r.0 as int].shape == shape,
            cells_size(final(self).cells@) == cells_size(old(self).cells@) + shape_size(shape),
            r.1@ == shape_kids(shape).len() + 1,
    {
        let ghost v = shape_value(shape, self.vals@);
        let ghost m = l.max_key_digits as nat;
        let (t, Ghost(g)) = match &shape {
            Shape::Null | Shape::Bool(_) => (
                Total { size: Some(1), depth: Some(0), good: true, keys: true },
                Ghost(0nat),
            ),
            Shape::Int(text) => {
                let n = text.len();
                // Digits in base 8 or 16.
                let long = n >= 2 && (text[1] == 0x6F || text[1] == 0x78) && n - 2 > l.max_key_digits;
                (Total { size: plus(Some(1), Some(n)), depth: Some(0), good: !long, keys: true }, Ghost(0nat))
            },
            Shape::Float(text) => (
                Total { size: plus(Some(1), Some(text.len())), depth: Some(0), good: true, keys: true },
                Ghost(0nat),
            ),
            Shape::Str { text, .. } => (
                Total { size: plus(Some(1), Some(text.len())), depth: Some(0), good: true, keys: true },
                Ghost(0nat),
            ),
            Shape::Group { map, kids, .. } => {
                proof {
                    assert(kids@ == shape_kids(shape));
                }
                self.total(*map, kids, l)
            },
        };
        let n = self.cells.len();
        let ghost sh = shape;
        let c = Cell { shape, link, size: t.size, depth: t.depth, good: t.good };
        proof {
            assert(cap(1) == Some(1usize));
            match sh {
                Shape::Int(text) => {
                    assert(cap(text@.len()) == Some(text.len()));
                    assert(t.size == cap(1 + text@.len()));
                },
                Shape::Float(text) => {
                    assert(cap(text@.len()) == Some(text.len()));
                    assert(t.size == cap(1 + text@.len()));
                },
                Shape::Str { tag, text } => {
                    assert(cap(text@.len()) == Some(text.len()));
                    assert(t.size == cap(1 + text@.len()));
                },
                Shape::Group { map, tag, kids } => {
                    lemma_untagged(map, kept_tag_view(tag), at(kids@, self.vals@), m);
                },
                _ => {},
            }
            assert(cell_ok(c, v, n as int, self.vals@, self.chain@, l));
        }
        self.digits = self.digits && t.keys;
        self.cells.push(c);
        proof {
            assert(self.cells@.drop_last() =~= old(self).cells@);
            let vals = old(self).vals@.push(v);
            self.vals = Ghost(vals);
            assert forall|k: int| 0 <= k < self.cells@.len() implies #[trigger] cell_ok(
                self.cells@[k],
                self.vals@[k],
                k,
                self.vals@,
                self.chain@,
                l,
            ) by {
                if k < n {
                    assert(cell_ok(old(self).cells@[k], old(self).vals@[k], k, old(self).vals@, self.chain@, l));
                }
                lemma_cell_grows(self.cells@[k], self.vals@[k], k, old(self).vals@, vals, self.chain@, self.chain@, l);
            }
            assert forall|k: int| 0 <= k < n implies keys_good(self.cells@, k) == #[trigger] keys_good(old(self).cells@, k) by {
                assert(cell_ok(old(self).cells@[k], old(self).vals@[k], k, old(self).vals@, self.chain@, l));
                lemma_keys_grow(old(self).cells@, self.cells@, k, old(self).vals@, self.chain@, l);
            }
            assert(keys_good(self.cells@, n as int) == t.keys) by {
                let s = shape;
                if s is Group && s->map {
                    assert forall|i: int| 0 <= i && 2 * i < shape_kids(s).len() implies {
                        &&& #[trigger] key_at(s, i) == twice(shape_kids(s), i)
                        &&& self.cells@[key_at(s, i)].good == old(self).cells@[key_at(s, i)].good
                    } by {
                        assert(shape_kids(s)[2 * i] < n);
                    }
                    if t.keys {
                        assert(keys_good(self.cells@, n as int));
                    }
                    if keys_good(self.cells@, n as int) {
                        assert forall|i: int| 0 <= i && 2 * i < shape_kids(s).len() implies old(self).cells@[(#[trigger] twice(
                            shape_kids(s),
                            i,
                        )) as int].good by {
                            assert(self.cells@[key_at(s, i)].good);
                        }
                    }
                }
            }
            if self.digits {
                assert forall|k: int| 0 <= k < self.cells@.len() implies #[trigger] keys_good(self.cells@, k) by {
                    if k < n {
                        assert(keys_good(old(self).cells@, k));
                    }
                }
            } else if t.keys {
                let k = choose|k: int| 0 <= k < old(self).cells@.len() && !#[trigger] keys_good(old(self).cells@, k);
                assert(!keys_good(self.cells@, k));
            }
        }
        (n, Ghost(g + 1))
    }
}

pub open spec fn twice(ks: Seq<usize>, i: int) -> usize {
    ks[2 * i]
}

/// Tags do not count.
proof fn lemma_untagged(map: bool, tag: Option<Seq<u32>>, vs: Seq<Value>, max: nat)
    ensures
        size(group(map, tag, vs)) == size(group(map, None, vs)),
        nesting(group(map, tag, vs)) == nesting(group(map, None, vs)),
        key_digits_ok(group(map, tag, vs), true, max) == key_digits_ok(group(map, None, vs), true, max),
{
}

proof fn lemma_keys_grow(a: Seq<Cell>, b: Seq<Cell>, k: int, vals: Seq<Value>, cs: Seq<Link>, l: LimitsX)
    requires
        0 <= k < a.len() <= b.len(),
        forall|k: int| 0 <= k < a.len() ==> #[trigger] b[k] == a[k],
        shape_ok(a[k].shape, k),
    ensures
        keys_good(a, k) == keys_good(b, k),
{
    let s = a[k].shape;
    assert(b[k] == a[k]);
    if s is Group && s->map {
        assert forall|i: int| 0 <= i && 2 * i < shape_kids(s).len() implies a[#[trigger] key_at(s, i)] == b[key_at(s, i)] by {
            assert(shape_kids(s)[2 * i] < k);
        }
    }
}

} // verus!
