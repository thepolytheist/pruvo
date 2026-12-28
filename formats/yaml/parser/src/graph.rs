//! From the tokens of a document to cells ([`crate::cells`]), with a stack in place of recursion.

use crate::cells::*;
use crate::checks::dup;
#[cfg(verus_only)]
use crate::checks::{
    lemma_pass_add, lemma_pass_mono, lemma_rank_cost, lemma_weight_push, pass_room,
};
#[cfg(verus_only)]
use crate::folds::{
    anchor_step, anchors, every, lemma_anchors_add, lemma_anchors_one, lemma_every_add,
    lemma_every_one,
};
use crate::loaded::LimitsX;
#[cfg(verus_only)]
use crate::loaded::kept_tag_view;
use crate::rank::rank;
#[cfg(verus_only)]
use crate::rank::{ranked, weight};
use crate::resolve::*;
use crate::result::TagX;
#[cfg(verus_only)]
use crate::result::{props_view, tag_view};
#[cfg(verus_only)]
use crate::theorems::lg;
use crate::tok::Tok;
#[cfg(verus_only)]
use crate::tok::toks;
use crate::types::*;
use crate::walk::Walk;
#[cfg(verus_only)]
use crate::walk::*;
use pruvo_yaml_spec::load::Anchored;
#[cfg(verus_only)]
use pruvo_yaml_spec::load::Loading;
#[cfg(verus_only)]
use pruvo_yaml_spec::load::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::Document;
use pruvo_yaml_spec::value::Value;
#[cfg(verus_only)]
use pruvo_yaml_spec::value::*;
use std::rc::Rc;
use vstd::prelude::*;

verus! {

// --- Names ----------------------------------------------------------------------------------------

/// The name of a token that is an alias or has an anchor.
pub open spec fn tok_name(x: Tok) -> Option<Seq<u32>> {
    match x {
        Tok::Alias(a) => Some(a),
        Tok::Scalar { props, .. } => props.anchor,
        Tok::Open { props, .. } => props.anchor,
        Tok::Close => None,
    }
}

pub open spec fn tok_names(xs: Seq<Tok>) -> Seq<Seq<u32>>
    decreases xs.len(),
{
    if xs.len() == 0 {
        Seq::empty()
    } else {
        let a = tok_names(xs.drop_last());
        match tok_name(xs.last()) {
            Some(n) => a.push(n),
            None => a,
        }
    }
}

proof fn lemma_names_take(xs: Seq<Tok>, i: int)
    requires
        0 <= i < xs.len(),
    ensures
        tok_names(xs.take(i + 1)) == match tok_name(xs[i]) {
            Some(n) => tok_names(xs.take(i)).push(n),
            None => tok_names(xs.take(i)),
        },
{
    assert(xs.take(i + 1).drop_last() =~= xs.take(i));
}

/// Those of the first `i` tokens come first.
proof fn lemma_names_part(xs: Seq<Tok>, i: int)
    requires
        0 <= i <= xs.len(),
    ensures
        tok_names(xs.take(i)).len() <= tok_names(xs).len(),
        forall|k: int| 0 <= k < tok_names(xs.take(i)).len() ==> #[trigger] tok_names(xs.take(i))[k] == tok_names(xs)[k],
    decreases xs.len() - i,
{
    if i < xs.len() {
        lemma_names_take(xs, i);
        lemma_names_part(xs, i + 1);
        let a = tok_names(xs.take(i));
        let b = tok_names(xs.take(i + 1));
        assert forall|k: int| 0 <= k < a.len() implies #[trigger] a[k] == tok_names(xs)[k] by {
            assert(b[k] == a[k]);
        }
    } else {
        assert(xs.take(i) =~= xs);
    }
}

pub proof fn lemma_sizex_take(xs: Seq<TokX>, i: int)
    requires
        0 <= i < xs.len(),
    ensures
        toksx_size(xs.take(i + 1)) == toksx_size(xs.take(i)) + tokx_size(xs[i]),
{
    assert(xs.take(i + 1).drop_last() =~= xs.take(i));
}

/// The names of the aliases and anchors, in order.
#[allow(clippy::ptr_arg)]
fn names_of(out: &Vec<TokX>) -> (r: (Vec<Vec<u32>>, Ghost<nat>))
    ensures
        r.0@.len() == tok_names(viewx(out@)).len(),
        forall|i: int| 0 <= i < r.0@.len() ==> (#[trigger] r.0@[i])@ == tok_names(viewx(out@))[i],
        weight(r.0@, 0, r.0@.len() as int) <= toksx_size(out@),
        r.1@ <= toksx_size(out@),
{
    let mut names: Vec<Vec<u32>> = Vec::new();
    let ghost mut cost: nat = 0;
    let ghost all = viewx(out@);
    let mut i: usize = 0;
    while i < out.len()
        invariant
            i <= out@.len(),
            all == viewx(out@),
            names@.len() == tok_names(all.take(i as int)).len(),
            forall|k: int| 0 <= k < names@.len() ==> (#[trigger] names@[k])@ == tok_names(all.take(i as int))[k],
            weight(names@, 0, names@.len() as int) <= toksx_size(out@.take(i as int)),
            cost <= toksx_size(out@.take(i as int)),
        decreases out@.len() - i,
    {
        proof {
            lemma_names_take(all, i as int);
            lemma_sizex_take(out@, i as int);
            assert(all[i as int] == out@[i as int]@);
            cost = cost + 1;
        }
        let name = match &out[i] {
            TokX::Alias(a) => Some(a),
            TokX::Scalar { props, .. } => props.anchor.as_ref(),
            TokX::Open { props, .. } => props.anchor.as_ref(),
            TokX::Close => None,
        };
        if let Some(a) = name {
            let (a, Ghost(g)) = dup(a);
            proof {
                lemma_weight_push(names@, a);
                cost = cost + g;
            }
            names.push(a);
        }
        i += 1;
    }
    proof {
        assert(all.take(i as int) =~= all);
        assert(out@.take(i as int) =~= out@);
    }
    (names, Ghost(cost))
}

// --- Anchors --------------------------------------------------------------------------------------

/// `tbl` has for the number of each name one more than the place of the latest node with it, or 0.
spec fn tbl_ok(tbl: Seq<usize>, names: Seq<Vec<u32>>, ranks: Seq<usize>, s: Seq<Anchored>) -> bool {
    &&& tbl.len() == names.len()
    &&& ranked(names, ranks)
    &&& forall|k: int| 0 <= k < names.len() ==> tbl[(#[trigger] ranks[k]) as int] == latest(s, names[k]@) + 1
}

proof fn lemma_latest(s: Seq<Anchored>, x: Seq<u32>)
    ensures
        -1 <= latest(s, x) < s.len(),
    decreases s.len(),
{
    if s.len() > 0 && s.last().name != x {
        lemma_latest(s.drop_last(), x);
    }
}

proof fn lemma_latest_push(s: Seq<Anchored>, a: Anchored, x: Seq<u32>)
    ensures
        latest(s.push(a), x) == if a.name == x {
            s.len() as int
        } else {
            latest(s, x)
        },
{
    assert(s.push(a).drop_last() =~= s);
}

proof fn lemma_tbl_push(tbl: Seq<usize>, names: Seq<Vec<u32>>, ranks: Seq<usize>, s: Seq<Anchored>, a: Anchored, k: int, n: usize)
    requires
        tbl_ok(tbl, names, ranks, s),
        0 <= k < names.len(),
        names[k]@ == a.name,
        n == s.len() + 1,
    ensures
        tbl_ok(tbl.update(ranks[k] as int, n), names, ranks, s.push(a)),
{
    let t = tbl.update(ranks[k] as int, n);
    assert forall|j: int| 0 <= j < names.len() implies t[(#[trigger] ranks[j]) as int] == latest(s.push(a), names[j]@) + 1 by {
        lemma_latest_push(s, a, names[j]@);
        assert(ranks[j] == ranks[k] <==> names[j]@ == names[k]@);
    }
}

/// Only the names matter.
proof fn lemma_latest_same(s: Seq<Anchored>, t: Seq<Anchored>, x: Seq<u32>)
    requires
        s.len() == t.len(),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).name == t[i].name,
    ensures
        latest(s, x) == latest(t, x),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s.last().name == t.last().name);
        lemma_latest_same(s.drop_last(), t.drop_last(), x);
    }
}

/// `done` has the cell of each node with an anchor that has ended.
spec fn done_ok(done: Seq<Option<usize>>, s: Seq<Anchored>, vals: Seq<Value>) -> bool {
    &&& done.len() == s.len()
    &&& forall|j: int|
        0 <= j < done.len() ==> match #[trigger] done[j] {
            Some(c) => c < vals.len() && s[j].value == Some(vals[c as int]),
            None => s[j].value is None,
        }
}

/// The names in `seen` are those of the nodes `s`.
spec fn seen_ok(seen: Set<Seq<u32>>, s: Seq<Anchored>) -> bool {
    forall|x: Seq<u32>| #[trigger] seen.contains(x) <==> latest(s, x) >= 0
}

// --- The stack ------------------------------------------------------------------------------------

/// A collection that is being read.
struct Frame {
    map: bool,
    tag: Option<Rc<TagX>>,
    link: usize,
    /// Its place among the nodes with an anchor, if it has one.
    at: Option<usize>,
    kids: Vec<usize>,
}

spec fn frame_ok(f: Frame, g: Group, st: &Store, s: Seq<Anchored>) -> bool {
    &&& f.map == g.map
    &&& collection_tag(g.props.tag, own_tag(g.map)) == Some(kept_tag_view(f.tag))
    &&& link_ok(f.tag, f.link, st.chain@)
    &&& match (f.at, g.props.anchor) {
        (Some(i), Some(name)) => i == g.at && i < s.len() && s[i as int].name == name,
        (None, None) => true,
        _ => false,
    }
    &&& forall|i: int| 0 <= i < f.kids@.len() ==> #[trigger] f.kids@[i] < st.cells@.len()
    &&& at(f.kids@, st.vals@) == g.vs
}

/// The frames `fs` are the open collections.
spec fn frames_ok(fs: Seq<Frame>, w: Walk, st: &Store) -> bool {
    &&& fs.len() == w.open.len()
    &&& forall|i: int| 0 <= i < fs.len() ==> #[trigger] frame_ok(fs[i], w.open[i], st, w.load.anchored)
}

/// How many values the open collections have.
spec fn pending(fs: Seq<Frame>) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        pending(fs.drop_last()) + fs.last().kids@.len()
    }
}

/// The frame still holds when the store has more, and `t` has the names of `s` and perhaps more.
proof fn lemma_frame_grows(f: Frame, g: Group, a: &Store, b: &Store, s: Seq<Anchored>, t: Seq<Anchored>)
    requires
        frame_ok(f, g, a, s),
        b.grown(a),
        a.vals@.len() == a.cells@.len(),
        s.len() <= t.len(),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).name == t[i].name,
    ensures
        frame_ok(f, g, b, t),
{
    assert(at(f.kids@, a.vals@) =~= at(f.kids@, b.vals@));
    if f.tag is Some {
        lemma_chain_grows(a.chain@, b.chain@, f.link as int);
    }
}

proof fn lemma_frames_grow(fs: Seq<Frame>, w: Walk, a: &Store, b: &Store, l: Loading)
    requires
        frames_ok(fs, w, a),
        b.grown(a),
        a.vals@.len() == a.cells@.len(),
        w.load.anchored.len() <= l.anchored.len(),
        forall|i: int| 0 <= i < w.load.anchored.len() ==> (#[trigger] w.load.anchored[i]).name == l.anchored[i].name,
    ensures
        frames_ok(fs, Walk { open: w.open, load: l }, b),
{
    assert forall|i: int| 0 <= i < fs.len() implies #[trigger] frame_ok(fs[i], w.open[i], b, l.anchored) by {
        lemma_frame_grows(fs[i], w.open[i], a, b, w.load.anchored, l.anchored);
    }
}

/// The last frame takes the cell `c`.
proof fn lemma_frames_put(fs: Seq<Frame>, w: Walk, st: &Store, f: Frame, c: usize)
    requires
        frames_ok(fs, w, st),
        fs.len() > 0,
        c < st.cells@.len(),
        st.vals@.len() == st.cells@.len(),
        f == (Frame { kids: f.kids, ..fs.last() }),
        f.kids@ == fs.last().kids@.push(c),
    ensures
        frames_ok(fs.drop_last().push(f), w.put(st.vals@[c as int], w.load), st),
        pending(fs.drop_last().push(f)) == pending(fs) + 1,
{
    let gs = fs.drop_last().push(f);
    let v = st.vals@[c as int];
    let x = w.put(v, w.load);
    assert(gs.drop_last() =~= fs.drop_last());
    assert(frame_ok(fs[fs.len() - 1], w.open[fs.len() - 1], st, w.load.anchored));
    assert(at(f.kids@, st.vals@) =~= w.open.last().vs.push(v));
    assert forall|i: int| 0 <= i < gs.len() implies #[trigger] frame_ok(gs[i], x.open[i], st, x.load.anchored) by {
        if i < fs.len() - 1 {
            assert(frame_ok(fs[i], w.open[i], st, w.load.anchored));
        }
    }
}

// --- Which cells are used -------------------------------------------------------------------------

/// A collection has the cell `k`.
pub open spec fn owned(cells: Seq<Cell>, k: int) -> bool {
    exists|p: int| k < p < cells.len() && #[trigger] has_kid(cells[p].shape, k)
}

pub open spec fn has_kid(s: Shape, k: int) -> bool {
    exists|i: int| 0 <= i < shape_kids(s).len() && #[trigger] shape_kids(s)[i] == k
}

/// An open collection has the cell `k`.
spec fn loose(fs: Seq<Frame>, k: int) -> bool {
    exists|i: int| 0 <= i < fs.len() && #[trigger] frame_has(fs[i], k)
}

spec fn frame_has(f: Frame, k: int) -> bool {
    exists|j: int| 0 <= j < f.kids@.len() && #[trigger] f.kids@[j] == k
}

/// Every cell is in a collection, or the root of a document.
pub open spec fn used(cells: Seq<Cell>, roots: Seq<usize>) -> bool {
    forall|k: int| 0 <= k < cells.len() ==> #[trigger] owned(cells, k) || roots.contains(k as usize)
}

spec fn used_so_far(cells: Seq<Cell>, roots: Seq<usize>, fs: Seq<Frame>) -> bool {
    forall|k: int| 0 <= k < cells.len() ==> #[trigger] owned(cells, k) || roots.contains(k as usize) || loose(fs, k)
}

proof fn lemma_owned_grows(a: Seq<Cell>, b: Seq<Cell>, k: int)
    requires
        owned(a, k),
        a.len() <= b.len(),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i],
    ensures
        owned(b, k),
{
    let p = choose|p: int| k < p < a.len() && #[trigger] has_kid(a[p].shape, k);
    assert(b[p] == a[p]);
    assert(has_kid(b[p].shape, k));
}

/// After a cell that the last frame takes, which has all that the frames `fs` have and `gs` do not.
proof fn lemma_used_push(a: Seq<Cell>, b: Seq<Cell>, roots: Seq<usize>, fs: Seq<Frame>, gs: Seq<Frame>)
    requires
        used_so_far(a, roots, fs),
        b.len() == a.len() + 1,
        forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i],
        forall|k: int| 0 <= k < a.len() && #[trigger] loose(fs, k) ==> loose(gs, k) || has_kid(b.last().shape, k),
        loose(gs, a.len() as int),
    ensures
        used_so_far(b, roots, gs),
{
    assert forall|k: int| 0 <= k < b.len() implies #[trigger] owned(b, k) || roots.contains(k as usize) || loose(gs, k) by {
        if k < a.len() {
            if owned(a, k) {
                lemma_owned_grows(a, b, k);
            } else if loose(fs, k) && !loose(gs, k) {
                assert(has_kid(b[a.len() as int].shape, k));
            }
        }
    }
}

/// A frame that takes a cell keeps those that it has.
proof fn lemma_loose_put(fs: Seq<Frame>, f: Frame, c: usize)
    requires
        fs.len() > 0,
        f.kids@ == fs.last().kids@.push(c),
    ensures
        loose(fs.drop_last().push(f), c as int),
        forall|k: int| #[trigger] loose(fs, k) ==> loose(fs.drop_last().push(f), k),
{
    let gs = fs.drop_last().push(f);
    let n = fs.len() - 1;
    assert(gs[n] == f);
    assert(f.kids@[f.kids@.len() - 1] == c);
    assert(frame_has(gs[n], c as int));
    assert forall|k: int| #[trigger] loose(fs, k) implies loose(gs, k) by {
        let i = choose|i: int| 0 <= i < fs.len() && #[trigger] frame_has(fs[i], k);
        if i < n {
            assert(gs[i] == fs[i]);
            assert(frame_has(gs[i], k));
        } else {
            let j = choose|j: int| 0 <= j < fs[i].kids@.len() && #[trigger] fs[i].kids@[j] == k;
            assert(f.kids@[j] == k);
            assert(frame_has(gs[n], k));
        }
    }
}

// --- Tags -----------------------------------------------------------------------------------------

/// `heads` has the node of each prefix in the graph of tags.
pub open spec fn heads_ok(heads: Seq<usize>, ps: Seq<Rc<Vec<u32>>>, st: &Store) -> bool {
    &&& heads.len() == ps.len()
    &&& forall|i: int|
        0 <= i < heads.len() ==> (#[trigger] heads[i]) < st.chain@.len() && chars_at(st.chain@, heads[i] as int) == ps[i]@
}

pub proof fn lemma_heads_grow(heads: Seq<usize>, ps: Seq<Rc<Vec<u32>>>, a: &Store, b: &Store)
    requires
        heads_ok(heads, ps, a),
        b.grown(a),
    ensures
        heads_ok(heads, ps, b),
{
    assert forall|i: int| 0 <= i < heads.len() implies (#[trigger] heads[i]) < b.chain@.len() && chars_at(
        b.chain@,
        heads[i] as int,
    ) == ps[i]@ by {
        lemma_chain_grows(a.chain@, b.chain@, heads[i] as int);
    }
}

pub open spec fn suffix_size(tag: Option<TagX>) -> nat {
    match tag {
        Some(TagX::Full { suffix, .. }) => suffix@.len(),
        _ => 0,
    }
}

/// The tag that a value keeps, and its node in the graph of tags.
#[allow(clippy::ptr_arg, unused_variables)]
fn keep_tag(st: &mut Store, tag: Option<TagX>, keep: bool, from: usize, heads: &Vec<usize>, Ghost(ps): Ghost<Seq<Rc<Vec<u32>>>>, l: LimitsX) -> (r: (
    Option<Rc<TagX>>,
    usize,
    Ghost<nat>,
))
    requires
        old(st).wf(l),
        heads_ok(heads@, ps, old(st)),
        from_ok(tag, from, ps),
    ensures
        final(st).wf(l),
        final(st).grown(old(st)),
        final(st).cells == old(st).cells,
        final(st).vals == old(st).vals,
        kept_tag_view(r.0) == kept(tag, keep),
        link_ok(r.0, r.1, final(st).chain@),
        crate::number::links_size(final(st).chain@) <= crate::number::links_size(old(st).chain@) + 3 * suffix_size(tag),
        r.2@ <= 4 * suffix_size(tag),
{
    match tag {
        Some(TagX::Full { prefix, suffix }) if keep => {
            let ghost before = *st;
            let (link, g) = extend(&mut st.chain, heads[from], &suffix);
            proof {
                assert(chars_at(st.chain@, link as int) == prefix@ + suffix@);
                assert forall|k: int| 0 <= k < st.cells@.len() implies #[trigger] cell_ok(
                    st.cells@[k],
                    st.vals@[k],
                    k,
                    st.vals@,
                    st.chain@,
                    l,
                ) by {
                    assert(cell_ok(before.cells@[k], before.vals@[k], k, before.vals@, before.chain@, l));
                    lemma_cell_grows(before.cells@[k], before.vals@[k], k, before.vals@, st.vals@, before.chain@, st.chain@, l);
                }
            }
            (Some(Rc::new(TagX::Full { prefix, suffix })), link, g)
        },
        _ => (None, 0, Ghost(0)),
    }
}

// --- A document -----------------------------------------------------------------------------------

/// What a walk over the tokens of a document has: the open collections, `top` the last of them, and the names.
struct Run {
    stack: Vec<Frame>,
    top: Frame,
    /// The cell of each node with an anchor, once it has ended.
    done: Vec<Option<usize>>,
    /// See [`tbl_ok`].
    tbl: Vec<usize>,
    /// How many of the names were passed.
    next: usize,
    /// What the aliases copy, if it can be counted.
    copied: Option<usize>,
    #[allow(dead_code)]
    walk: Ghost<Walk>,
}

impl Run {
    spec fn frames(&self) -> Seq<Frame> {
        self.stack@.push(self.top)
    }

    spec fn wf(&self, st: &Store, names: Seq<Vec<u32>>, ranks: Seq<usize>, base: nat, roots: Seq<usize>) -> bool {
        let w = self.walk@;
        &&& frames_ok(self.frames(), w, st)
        &&& tbl_ok(self.tbl@, names, ranks, w.load.anchored)
        &&& done_ok(self.done@, w.load.anchored, st.vals@)
        &&& self.done@.len() <= self.next <= names.len()
        &&& self.copied == cap(base + w.load.copied)
        &&& used_so_far(st.cells@, roots, self.frames())
    }

    /// The name of `x`, if it has one, is the next one.
    spec fn before(&self, x: Tok, names: Seq<Vec<u32>>) -> bool {
        tok_name(x) is Some ==> self.next < names.len() && names[self.next as int]@ == tok_name(x)->0
    }

    spec fn amount(&self, st: &Store) -> nat {
        cells_size(st.cells@) + pending(self.frames())
    }

    spec fn passed(&self, a: &Run, x: Tok) -> bool {
        self.next == a.next + if tok_name(x) is Some {
            1int
        } else {
            0
        }
    }

    /// The next name is that of a node, which has the cell `c` if it has ended.
    #[allow(clippy::ptr_arg)]
    fn note(&mut self, c: Option<usize>, ranks: &Vec<usize>, Ghost(a): Ghost<Anchored>, Ghost(names): Ghost<Seq<Vec<u32>>>, Ghost(vals): Ghost<Seq<Value>>) -> (r: usize)
        requires
            tbl_ok(old(self).tbl@, names, ranks@, old(self).walk@.load.anchored),
            done_ok(old(self).done@, old(self).walk@.load.anchored, vals),
            old(self).done@.len() <= old(self).next < names.len(),
            names.len() <= usize::MAX,
            names[old(self).next as int]@ == a.name,
            match c {
                Some(c) => c < vals.len() && a.value == Some(vals[c as int]),
                None => a.value is None,
            },
        ensures
            r == old(self).done@.len(),
            tbl_ok(final(self).tbl@, names, ranks@, old(self).walk@.load.anchored.push(a)),
            done_ok(final(self).done@, old(self).walk@.load.anchored.push(a), vals),
            final(self).next == old(self).next + 1,
            final(self).done@.len() == old(self).done@.len() + 1,
            final(self).stack == old(self).stack,
            final(self).top == old(self).top,
            final(self).copied == old(self).copied,
            final(self).walk == old(self).walk,
    {
        let n = self.done.len();
        let k = ranks[self.next];
        proof {
            lemma_tbl_push(self.tbl@, names, ranks@, self.walk@.load.anchored, a, self.next as int, (n + 1) as usize);
        }
        self.tbl.set(k, n + 1);
        self.done.push(c);
        self.next += 1;
        n
    }

    /// The last open collection has the cell `c` too.
    fn put(&mut self, c: usize)
        ensures
            final(self).stack == old(self).stack,
            final(self).top == (Frame { kids: final(self).top.kids, ..old(self).top }),
            final(self).top.kids@ == old(self).top.kids@.push(c),
            final(self).done == old(self).done,
            final(self).tbl == old(self).tbl,
            final(self).next == old(self).next,
            final(self).copied == old(self).copied,
            final(self).walk == old(self).walk,
    {
        self.top.kids.push(c);
    }

    /// An alias. `None` if it is inside what it names.
    #[allow(clippy::ptr_arg, clippy::too_many_arguments, unused_variables)]
    fn alias(&mut self, st: &Store, ranks: &Vec<usize>, Ghost(x): Ghost<Tok>, Ghost(names): Ghost<Seq<Vec<u32>>>, Ghost(base): Ghost<nat>, Ghost(roots): Ghost<Seq<usize>>, l: LimitsX) -> (r:
        bool)
        requires
            st.wf(l),
            old(self).wf(st, names, ranks@, base, roots),
            old(self).before(x, names),
            names.len() <= usize::MAX,
            x is Alias,
            latest(old(self).walk@.load.anchored, tok_name(x)->0) >= 0,
        ensures
            r == old(self).walk@.step(x) is Some,
            r ==> {
                &&& final(self).wf(st, names, ranks@, base, roots)
                &&& final(self).walk@ == old(self).walk@.step(x)->0
                &&& final(self).passed(old(self), x)
                &&& final(self).amount(st) == old(self).amount(st) + 1
            },
    {
        let ghost w = self.walk@;
        let ghost name = tok_name(x)->0;
        let ghost s = w.load.anchored;
        let ghost j = latest(s, name);
        proof {
            lemma_latest(s, name);
            assert(self.tbl@[ranks@[self.next as int] as int] == j + 1);
        }
        let at = self.tbl[ranks[self.next]] - 1;
        let c = match self.done[at] {
            None => {
                return false;
            },
            Some(c) => c,
        };
        self.copied = plus(self.copied, st.cells[c].size);
        self.next += 1;
        self.put(c);
        proof {
            let v = st.vals@[c as int];
            assert(cell_ok(st.cells@[c as int], v, c as int, st.vals@, st.chain@, l));
            assert(cap(base + w.load.copied + size(v)) == self.copied);
            let load = Loading { anchored: s, copied: w.load.copied + size(v) };
            let ghost fs = old(self).frames();
            assert(fs.drop_last() =~= self.stack@);
            lemma_frames_put(fs, w, st, self.top, c);
            lemma_loose_put(fs, self.top, c);
            self.walk = Ghost(w.put(v, load));
            assert(self.frames() == fs.drop_last().push(self.top));
            let w2 = w.put(v, w.load);
            assert(frames_ok(self.frames(), w2, st));
            assert(w2.open == self.walk@.open);
            assert forall|i: int| 0 <= i < self.frames().len() implies #[trigger] frame_ok(
                self.frames()[i],
                self.walk@.open[i],
                st,
                s,
            ) by {
                assert(frame_ok(self.frames()[i], w2.open[i], st, w2.load.anchored));
            }
        }
        true
    }

    /// A new cell, for the value `v` of a node whose anchor is `named`: what is left once `load` is what is known.
    proof fn lemma_new(fs: Seq<Frame>, w: Walk, top: Frame, a: &Store, b: &Store, c: usize, load: Loading, roots: Seq<usize>, l: LimitsX)
        requires
            fs.len() > 0,
            frames_ok(fs, w, a),
            a.wf(l),
            b.wf(l),
            b.grown(a),
            c == a.cells@.len(),
            b.cells@.len() == c + 1,
            used_so_far(a.cells@, roots, fs) || (exists|f: Frame|
                used_so_far(a.cells@, roots, fs.push(f)) && f.kids@ == shape_kids(b.cells@[c as int].shape)),
            w.load.anchored.len() <= load.anchored.len(),
            forall|i: int| 0 <= i < w.load.anchored.len() ==> (#[trigger] w.load.anchored[i]).name == load.anchored[i].name,
            top == (Frame { kids: top.kids, ..fs.last() }),
            top.kids@ == fs.last().kids@.push(c),
        ensures
            frames_ok(fs.drop_last().push(top), w.put(b.vals@[c as int], load), b),
            pending(fs.drop_last().push(top)) == pending(fs) + 1,
            used_so_far(b.cells@, roots, fs.drop_last().push(top)),
    {
        let gs = fs.drop_last().push(top);
        let w2 = Walk { open: w.open, load };
        lemma_frames_grow(fs, w, a, b, load);
        lemma_frames_put(fs, w2, b, top, c);
        lemma_loose_put(fs, top, c);
        if used_so_far(a.cells@, roots, fs) {
            lemma_used_push(a.cells@, b.cells@, roots, fs, gs);
        } else {
            let f = choose|f: Frame|
                used_so_far(a.cells@, roots, fs.push(f)) && f.kids@ == shape_kids(b.cells@[c as int].shape);
            let hs = fs.push(f);
            assert forall|k: int| 0 <= k < a.cells@.len() && #[trigger] loose(hs, k) implies loose(gs, k) || has_kid(
                b.cells@.last().shape,
                k,
            ) by {
                let i = choose|i: int| 0 <= i < hs.len() && #[trigger] frame_has(hs[i], k);
                if i < fs.len() {
                    assert(hs[i] == fs[i]);
                    assert(frame_has(fs[i], k));
                    assert(loose(fs, k));
                } else {
                    let j = choose|j: int| 0 <= j < f.kids@.len() && #[trigger] f.kids@[j] == k;
                    assert(shape_kids(b.cells@.last().shape)[j] == k);
                }
            }
            lemma_used_push(a.cells@, b.cells@, roots, hs, gs);
        }
    }

    /// A node that is a cell of its own: a scalar.
    #[allow(clippy::too_many_arguments)]
    fn scalar(&mut self, st: &mut Store, shape: Shape, link: usize, named: bool, ranks: &Vec<usize>, Ghost(x): Ghost<Tok>, Ghost(names): Ghost<Seq<Vec<u32>>>, Ghost(base): Ghost<nat>, Ghost(roots): Ghost<Seq<usize>>, l: LimitsX)
        requires
            old(st).wf(l),
            old(self).wf(old(st), names, ranks@, base, roots),
            old(self).before(x, names),
            names.len() <= usize::MAX,
            x is Scalar,
            named == x->Scalar_props.anchor is Some,
            !(shape is Group),
            typed(shape),
            link_ok(shape_tag(shape), link, old(st).chain@),
            scalar_value_of(x->Scalar_props.tag, x->text, x->plain) == Some(shape_value(shape, old(st).vals@)),
        ensures
            final(st).wf(l),
            final(st).grown(old(st)),
            final(st).chain == old(st).chain,
            final(self).wf(final(st), names, ranks@, base, roots),
            old(self).walk@.step(x) == Some(final(self).walk@),
            final(self).passed(old(self), x),
            final(self).amount(final(st)) == old(self).amount(old(st)) + shape_size(shape) + 1,
            pending(final(self).frames()) == pending(old(self).frames()) + 1,
    {
        let ghost w = self.walk@;
        let ghost s = w.load.anchored;
        let ghost props = x->Scalar_props;
        let (c, _) = st.add(shape, link, l);
        let ghost v = st.vals@[c as int];
        let ghost load = finished(started(w.load, props), props, s.len() as int, v);
        if named {
            let ghost a = Anchored { name: props.anchor->0, value: Some(v) };
            proof {
                assert(load.anchored =~= s.push(a));
                lemma_done_grows(self.done@, s, old(st).vals@, st.vals@);
            }
            self.note(Some(c), ranks, Ghost(a), Ghost(names), Ghost(st.vals@));
        } else {
            proof {
                lemma_done_grows(self.done@, s, old(st).vals@, st.vals@);
            }
        }
        self.put(c);
        proof {
            let fs = old(self).frames();
            assert(fs.drop_last() =~= self.stack@);
            Self::lemma_new(fs, w, self.top, old(st), st, c, load, roots, l);
            self.walk = Ghost(w.put(v, load));
        }
    }

    /// The start of a collection.
    #[allow(clippy::too_many_arguments, unused_variables)]
    fn open(&mut self, st: &Store, map: bool, tag: Option<Rc<TagX>>, link: usize, named: bool, ranks: &Vec<usize>, Ghost(x): Ghost<Tok>, Ghost(names): Ghost<Seq<Vec<u32>>>, Ghost(base): Ghost<nat>, Ghost(roots): Ghost<Seq<usize>>, l: LimitsX)
        requires
            st.wf(l),
            old(self).wf(st, names, ranks@, base, roots),
            old(self).before(x, names),
            names.len() <= usize::MAX,
            x is Open,
            x->map == map,
            named == x->Open_props.anchor is Some,
            link_ok(tag, link, st.chain@),
            collection_tag(x->Open_props.tag, own_tag(map)) == Some(kept_tag_view(tag)),
        ensures
            final(self).wf(st, names, ranks@, base, roots),
            old(self).walk@.step(x) == Some(final(self).walk@),
            final(self).passed(old(self), x),
            final(self).amount(st) == old(self).amount(st),
    {
        let ghost w = self.walk@;
        let ghost s = w.load.anchored;
        let ghost props = x->Open_props;
        let ghost load = started(w.load, props);
        let ghost fs = self.frames();
        let at = if named {
            let ghost a = Anchored { name: props.anchor->0, value: None };
            Some(self.note(None, ranks, Ghost(a), Ghost(names), Ghost(st.vals@)))
        } else {
            None
        };
        let mut f = Frame { map, tag, link, at, kids: Vec::new() };
        let ghost new = f;
        core::mem::swap(&mut f, &mut self.top);
        self.stack.push(f);
        proof {
            let g = Group { map, props, at: s.len() as int, vs: Seq::empty() };
            self.walk = Ghost(Walk { open: w.open.push(g), load });
            assert(self.stack@ =~= fs);
            lemma_frames_grow(fs, w, st, st, load);
            let w2 = Walk { open: w.open, load };
            assert(self.frames().drop_last() =~= fs);
            assert(cell_at(new.kids@, st.vals@) =~= Seq::<Value>::empty());
            assert(frame_ok(new, g, st, load.anchored));
            assert forall|i: int| 0 <= i < self.frames().len() implies #[trigger] frame_ok(
                self.frames()[i],
                self.walk@.open[i],
                st,
                load.anchored,
            ) by {
                if i < fs.len() {
                    assert(frame_ok(fs[i], w2.open[i], st, w2.load.anchored));
                }
            }
            lemma_loose_more(fs, new);
        }
    }

    /// The end of a collection. `false` if none is open or a mapping has a key with no value.
    #[allow(clippy::manual_is_multiple_of, clippy::ptr_arg, unused_variables)]
    fn close(&mut self, st: &mut Store, ranks: &Vec<usize>, Ghost(names): Ghost<Seq<Vec<u32>>>, Ghost(base): Ghost<nat>, Ghost(roots): Ghost<Seq<usize>>, l: LimitsX) -> (r: (
        bool,
        Ghost<nat>,
    ))
        requires
            old(st).wf(l),
            old(self).wf(old(st), names, ranks@, base, roots),
        ensures
            final(st).wf(l),
            final(st).grown(old(st)),
            final(st).chain == old(st).chain,
            r.0 == old(self).walk@.step(Tok::Close) is Some,
            r.0 ==> {
                &&& final(self).wf(final(st), names, ranks@, base, roots)
                &&& final(self).walk@ == old(self).walk@.step(Tok::Close)->0
                &&& final(self).passed(old(self), Tok::Close)
                &&& final(self).amount(final(st)) == old(self).amount(old(st)) + 2
                &&& final(st).cells@.len() == old(st).cells@.len() + 1
                &&& r.1@ + pending(final(self).frames()) == pending(old(self).frames()) + 2
            },
            !r.0 ==> r.1@ == 0,
    {
        let ghost w = self.walk@;
        let ghost s = w.load.anchored;
        let ghost all = self.frames();
        proof {
            assert(frame_ok(all[all.len() - 1], w.open[all.len() - 1], st, s));
        }
        if self.top.map && self.top.kids.len() % 2 != 0 {
            return (false, Ghost(0));
        }
        let f = match self.stack.pop() {
            None => {
                return (false, Ghost(0));
            },
            Some(f) => f,
        };
        let mut f = f;
        core::mem::swap(&mut f, &mut self.top);
        let ghost g = w.open.last();
        let ghost e = f;
        let ghost fs = self.frames();
        let ghost u = Walk { open: w.open.drop_last(), load: w.load };
        proof {
            assert(fs =~= all.drop_last());
            assert(all =~= fs.push(f));
            assert forall|i: int| 0 <= i < fs.len() implies #[trigger] frame_ok(fs[i], u.open[i], st, s) by {
                assert(frame_ok(all[i], w.open[i], st, s));
            }
        }
        let shape = Shape::Group { map: f.map, tag: f.tag, kids: f.kids };
        let (c, Ghost(cost)) = st.add(shape, f.link, l);
        let ghost v = st.vals@[c as int];
        let ghost load = finished(w.load, g.props, g.at, v);
        assert(v == g.value());
        proof {
            lemma_done_grows(self.done@, s, old(st).vals@, st.vals@);
        }
        if let Some(at) = f.at {
            self.done.set(at, Some(c));
            proof {
                assert forall|x: Seq<u32>| #[trigger] latest(load.anchored, x) == latest(s, x) by {
                    lemma_latest_same(load.anchored, s, x);
                }
            }
        }
        self.put(c);
        proof {
            Self::lemma_new(fs, u, self.top, old(st), st, c, load, roots, l);
            assert(fs.drop_last() =~= self.stack@);
            self.walk = Ghost(u.put(v, load));
        }
        (true, Ghost(cost))
    }
}

pub open spec fn cell_at(ks: Seq<usize>, vals: Seq<Value>) -> Seq<Value> {
    crate::cells::at(ks, vals)
}

proof fn lemma_done_grows(done: Seq<Option<usize>>, s: Seq<Anchored>, a: Seq<Value>, b: Seq<Value>)
    requires
        done_ok(done, s, a),
        a.len() <= b.len(),
        forall|k: int| 0 <= k < a.len() ==> #[trigger] b[k] == a[k],
    ensures
        done_ok(done, s, b),
{
    assert forall|j: int| 0 <= j < done.len() implies match #[trigger] done[j] {
        Some(c) => c < b.len() && s[j].value == Some(b[c as int]),
        None => s[j].value is None,
    } by {
        if let Some(c) = done[j] {
            assert(b[c as int] == a[c as int]);
        }
    }
}

proof fn lemma_loose_more(fs: Seq<Frame>, f: Frame)
    ensures
        forall|k: int| #[trigger] loose(fs, k) ==> loose(fs.push(f), k),
{
    assert forall|k: int| #[trigger] loose(fs, k) implies loose(fs.push(f), k) by {
        let i = choose|i: int| 0 <= i < fs.len() && #[trigger] frame_has(fs[i], k);
        assert(frame_has(fs.push(f)[i], k));
    }
}

/// The names seen stay those of the nodes.
proof fn lemma_seen(w: Walk, x: Tok, seen: Set<Seq<u32>>, ranks: Seq<usize>)
    requires
        seen_ok(seen, w.load.anchored),
        w.step(x) is Some,
        anchor_step(x, seen) is Some,
        w.open.len() > 0,
        x is Close ==> match w.open.last().props.anchor {
            Some(n) => 0 <= w.open.last().at < w.load.anchored.len() && w.load.anchored[w.open.last().at].name == n,
            None => true,
        },
    ensures
        seen_ok(anchor_step(x, seen)->0, (w.step(x)->0).load.anchored),
{
    let s = w.load.anchored;
    let t = (w.step(x)->0).load.anchored;
    let z = anchor_step(x, seen)->0;
    assert forall|y: Seq<u32>| #[trigger] z.contains(y) <==> latest(t, y) >= 0 by {
        lemma_latest(s, y);
        assert(seen.contains(y) <==> latest(s, y) >= 0);
        match x {
            Tok::Alias(_) => {},
            Tok::Close => {
                lemma_latest_same(s, t, y);
            },
            _ => {
                let props = match x {
                    Tok::Scalar { props, .. } => props,
                    Tok::Open { props, .. } => props,
                    _ => arbitrary(),
                };
                if let Some(n) = props.anchor {
                    lemma_latest_push(s, Anchored { name: n, value: t.last().value }, y);
                    assert(t =~= s.push(Anchored { name: n, value: t.last().value }));
                }
            },
        }
    }
}

/// `n` times 0.
fn zeros(n: usize) -> (r: (Vec<usize>, Ghost<nat>))
    ensures
        r.0@.len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] r.0@[i] == 0,
        r.1@ == n,
{
    let mut out: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] out@[k] == 0,
        decreases n - i,
    {
        out.push(0);
        i += 1;
    }
    (out, Ghost(n as nat))
}

/// The text is short enough for the arithmetic of exponents. Every one of an input is.
pub open spec fn tok_short(x: Tok) -> bool {
    match x {
        Tok::Scalar { text, .. } => text.len() <= usize::MAX / 2,
        _ => true,
    }
}

pub open spec fn short_p() -> spec_fn(Tok) -> bool {
    |x: Tok| tok_short(x)
}

/// The aliases of a document have an anchor before them, and its tags fit.
pub open spec fn doc_ok(d: TagDoc) -> bool {
    &&& d.wf()
    &&& tags_fit(d.root@)
    &&& every(short_p(), toks(d.root@))
    &&& anchors(toks(d.root@), Set::empty()) is Some
}

/// The scalar as a shape, with the node of its tag.
fn scalar_shape(k: Kind, tag: Option<Rc<TagX>>, text: Vec<u32>) -> (r: Shape)
    requires
        tag is Some ==> k is Text,
    ensures
        !(r is Group),
        shape_value(r, Seq::empty()) == kind_value(k, kept_tag_view(tag), text@),
        shape_tag(r) == tag,
        shape_size(r) <= 1 + text@.len(),
{
    match k {
        Kind::Null => Shape::Null,
        Kind::True => Shape::Bool(true),
        Kind::False => Shape::Bool(false),
        Kind::Int => Shape::Int(text),
        Kind::Float => Shape::Float(text),
        Kind::Text => Shape::Str { tag, text },
    }
}

/// One token.
#[allow(clippy::too_many_arguments)]
fn token(run: &mut Run, st: &mut Store, x: TokX, from: usize, heads: &Vec<usize>, ranks: &Vec<usize>, Ghost(ps): Ghost<Seq<Rc<Vec<u32>>>>, Ghost(names): Ghost<Seq<Vec<u32>>>, Ghost(base): Ghost<nat>, Ghost(roots): Ghost<Seq<usize>>, l: LimitsX) -> (r: (
    bool,
    Ghost<nat>,
))
    requires
        old(st).wf(l),
        heads_ok(heads@, ps, old(st)),
        from_ok(tok_tag(x), from, ps),
        old(run).wf(old(st), names, ranks@, base, roots),
        old(run).before(x@, names),
        names.len() <= usize::MAX,
        tok_fits(x@),
        tok_short(x@),
        x is Alias ==> latest(old(run).walk@.load.anchored, tok_name(x@)->0) >= 0,
    ensures
        final(st).wf(l),
        final(st).grown(old(st)),
        crate::number::links_size(final(st).chain@) <= crate::number::links_size(old(st).chain@) + 3 * tokx_size(x),
        r.0 == old(run).walk@.step(x@) is Some,
        r.0 ==> {
            &&& final(run).wf(final(st), names, ranks@, base, roots)
            &&& final(run).walk@ == old(run).walk@.step(x@)->0
            &&& final(run).passed(old(run), x@)
            &&& final(run).amount(final(st)) <= old(run).amount(old(st)) + 2 * tokx_size(x)
            &&& r.1@ + pending(final(run).frames()) <= pending(old(run).frames()) + 7 * tokx_size(x)
        },
        !r.0 ==> r.1@ == 0,
{
    let ghost y = x@;
    match x {
        TokX::Alias(_) => {
            let ok = run.alias(st, ranks, Ghost(y), Ghost(names), Ghost(base), Ghost(roots), l);
            (ok, Ghost(0))
        },
        TokX::Scalar { props, text, plain } => {
            let named = props.anchor.is_some();
            let tag = props.tag;
            let (k, Ghost(g)) = scalar_kind(&tag, text.as_slice(), plain);
            let (k, keep) = match k {
                Some(p) => p,
                None => {
                    assert(false);
                    (Kind::Null, false)
                },
            };
            let ghost before = *st;
            let (tag, link, Ghost(h)) = keep_tag(st, tag, keep, from, heads, Ghost(ps), l);
            proof {
                run_grows(run, &before, st, names, ranks@, base, roots);
            }
            let keep = matches!(k, Kind::Text);
            let tag = if keep {
                tag
            } else {
                None
            };
            let shape = scalar_shape(k, tag, text);
            run.scalar(st, shape, link, named, ranks, Ghost(y), Ghost(names), Ghost(base), Ghost(roots), l);
            (true, Ghost(g + h + 1))
        },
        TokX::Open { map, props } => {
            let named = props.anchor.is_some();
            let tag = props.tag;
            let keep = match collection_kind(&tag, map) {
                Some(keep) => keep,
                None => {
                    assert(false);
                    false
                },
            };
            let ghost before = *st;
            let (tag, link, g) = keep_tag(st, tag, keep, from, heads, Ghost(ps), l);
            proof {
                run_grows(run, &before, st, names, ranks@, base, roots);
            }
            run.open(st, map, tag, link, named, ranks, Ghost(y), Ghost(names), Ghost(base), Ghost(roots), l);
            (true, g)
        },
        TokX::Close => run.close(st, ranks, Ghost(names), Ghost(base), Ghost(roots), l),
    }
}

/// More tags change nothing.
proof fn run_grows(run: &Run, a: &Store, b: &Store, names: Seq<Vec<u32>>, ranks: Seq<usize>, base: nat, roots: Seq<usize>)
    requires
        run.wf(a, names, ranks, base, roots),
        b.grown(a),
        b.cells == a.cells,
        b.vals == a.vals,
        a.vals@.len() == a.cells@.len(),
    ensures
        run.wf(b, names, ranks, base, roots),
{
    lemma_frames_grow(run.frames(), run.walk@, a, b, run.walk@.load);
}

/// What is known of a document that was read into cells.
pub open spec fn read_into(d: TagDoc, a: &Store, b: &Store, root: usize, copied: Option<usize>, base: nat, roots: Seq<usize>) -> bool {
    &&& load_document(d@) is Some
    &&& root < b.vals@.len()
    &&& b.vals@[root as int] == document_value(d@)
    &&& copied == cap(base + (load_document(d@)->0).1.copied)
    &&& used(b.cells@, roots.push(root))
    &&& cells_size(b.cells@) <= cells_size(a.cells@) + 2 * toksx_size(d.out@)
}

/// Reads a document into cells, and gives that of its root, or `None` if an alias is inside what it names.
#[allow(clippy::too_many_arguments)]
pub fn store_document(d: TagDoc, st: &mut Store, heads: &Vec<usize>, copied: Option<usize>, Ghost(ps): Ghost<Seq<Rc<Vec<u32>>>>, Ghost(base): Ghost<nat>, Ghost(roots): Ghost<Seq<usize>>, l: LimitsX) -> (r: (
    Option<(usize, Option<usize>)>,
    Ghost<nat>,
))
    requires
        old(st).wf(l),
        heads_ok(heads@, ps, old(st)),
        d.placed(ps),
        doc_ok(d),
        copied == cap(base),
        used(old(st).cells@, roots),
    ensures
        final(st).wf(l),
        final(st).grown(old(st)),
        crate::number::links_size(final(st).chain@) <= crate::number::links_size(old(st).chain@) + 3 * toksx_size(d.out@),
        match r.0 {
            Some((root, copied)) => read_into(d, old(st), final(st), root, copied, base, roots),
            None => load_document(d@) is None,
        },
        r.1@ <= pass_room(26, toksx_size(d.out@), toksx_size(d.out@)) + 2,
{
    let ghost src = d.out@;
    let ghost all = viewx(src);
    let ghost n = src.len();
    let ghost size = toksx_size(src);
    let (names, Ghost(g0)) = names_of(&d.out);
    let (ranks, Ghost(g1)) = rank(names.as_slice());
    let (mut run, Ghost(g2)) = start(st, names.len(), &ranks, copied, Ghost(names@), Ghost(base), Ghost(roots));
    let ghost mut cost = g0 + g1 + g2;
    let ghost mut seen: Set<Seq<u32>> = Set::empty();
    let ghost first = *st;
    proof {
        lemma_rank_cost(names@, size, size);
        lemma_pass_add(26, 0, size, size);
        lemma_walked(d@);
        assert(names.len() <= usize::MAX);
        assert(all.skip(0) =~= all);
        lemma_tags_fit(d.root@);
        assert(all.take(0) =~= Seq::empty());
        assert(src.take(0) =~= Seq::empty());
    }
    let from = d.from;
    let mut rest = d.out;
    let mut i: usize = 0;
    while i < rest.len()
        invariant
            i <= rest@.len(),
            rest@.len() == n,
            n == src.len(),
            src == d.out@,
            first == *old(st),
            all == viewx(src),
            from@.len() == n,
            names@.len() <= usize::MAX,
            forall|k: int| i <= k < n ==> #[trigger] rest@[k] == src[k],
            forall|k: int| 0 <= k < n ==> #[trigger] from_ok(tok_tag(src[k]), from@[k], ps),
            names@.len() == tok_names(all).len(),
            forall|i: int| 0 <= i < names@.len() ==> (#[trigger] names@[i])@ == tok_names(all)[i],
            every(fits_p(), all),
            every(short_p(), all),
            run.next == tok_names(all.take(i as int)).len(),
            st.wf(l),
            st.grown(&first),
            heads_ok(heads@, ps, st),
            run.wf(st, names@, ranks@, base, roots),
            run.walk@.go(all.skip(i as int)) == at_start().go(all),
            anchors(all.skip(i as int), seen) is Some,
            seen_ok(seen, run.walk@.load.anchored),
            run.amount(st) <= cells_size(first.cells@) + 2 * toksx_size(src.take(i as int)),
            crate::number::links_size(st.chain@) <= crate::number::links_size(first.chain@) + 3 * toksx_size(src.take(i as int)),
            cost + pending(run.frames()) <= g0 + g1 + g2 + 8 * toksx_size(src.take(i as int)),
            load_document(d@) is Some == at_start().go(all) is Some,
            size == toksx_size(src),
            g0 + g1 + g2 + 10 * size <= pass_room(26, size, size) + 1,
        decreases n - i,
    {
        let mut x = TokX::Close;
        core::mem::swap(&mut rest[i], &mut x);
        let ghost w = run.walk@;
        let ghost y = x@;
        let ghost before = *st;
        proof {
            let s = all.skip(i as int);
            assert(x == src[i as int]);
            assert(from_ok(tok_tag(src[i as int]), from@[i as int], ps));
            assert(s[0] == y);
            assert(s.drop_first() =~= all.skip(i + 1));
            assert(s =~= seq![y] + all.skip(i + 1));
            lemma_anchors_add(seq![y], all.skip(i + 1), seen);
            lemma_anchors_one(y, seen);
            lemma_names_take(all, i as int);
            lemma_names_part(all, i + 1);
            lemma_sizex_take(src, i as int);
            lemma_sizex_part(src, i as int);
            lemma_sizex_part(src, i + 1);
            assert(fits_p()(all[i as int]));
            assert(short_p()(all[i as int]));
            if y is Close {
                let fs = run.frames();
                assert(frame_ok(fs[fs.len() - 1], w.open[fs.len() - 1], st, w.load.anchored));
            }
            if let Some(name) = tok_name(y) {
                assert(tok_names(all.take(i + 1))[run.next as int] == name);
            }
        }
        let (ok, Ghost(g)) = token(
            &mut run,
            st,
            x,
            from[i],
            heads,
            &ranks,
            Ghost(ps),
            Ghost(names@),
            Ghost(base),
            Ghost(roots),
            l,
        );
        proof {
            lemma_grown(&first, &before, st);
        }
        if !ok {
            return (None, Ghost(cost));
        }
        proof {
            lemma_seen(w, y, seen, ranks@);
            seen = anchor_step(y, seen)->0;
            lemma_heads_grow(heads@, ps, &before, st);
            cost = cost + g + 1;
        }
        i += 1;
    }
    proof {
        assert(all.skip(i as int) =~= Seq::empty());
        assert(src.take(i as int) =~= src);
        lemma_end(&run, st, d@, names@, ranks@, base, roots);
    }
    (Some((run.top.kids[0], run.copied)), Ghost(cost))
}

/// The start of a document.
#[allow(clippy::ptr_arg, unused_variables)]
fn start(st: &Store, n: usize, ranks: &Vec<usize>, copied: Option<usize>, Ghost(names): Ghost<Seq<Vec<u32>>>, Ghost(base): Ghost<nat>, Ghost(roots): Ghost<Seq<usize>>) -> (r: (Run, Ghost<nat>))
    requires
        copied == cap(base),
        used(st.cells@, roots),
        ranked(names, ranks@),
        n == names.len(),
    ensures
        r.0.wf(st, names, ranks@, base, roots),
        r.0.walk@ == at_start(),
        r.0.next == 0,
        pending(r.0.frames()) == 0,
        r.1@ == n,
{
    let (tbl, g) = zeros(n);
    let run = Run {
        stack: Vec::new(),
        top: Frame { map: false, tag: None, link: 0, at: None, kids: Vec::new() },
        done: Vec::new(),
        tbl,
        next: 0,
        copied,
        walk: Ghost(at_start()),
    };
    proof {
        let fs = run.frames();
        assert(at(run.top.kids@, st.vals@) =~= Seq::<Value>::empty());
        assert(frame_ok(fs[0], at_start().open[0], st, Seq::empty()));
        assert(fs.drop_last() =~= Seq::empty());
        assert(pending(fs.drop_last()) == 0);
        assert(fs.last().kids@.len() == 0);
        assert forall|k: int| 0 <= k < st.cells@.len() implies #[trigger] owned(st.cells@, k) || roots.contains(
            k as usize,
        ) || loose(fs, k) by {}
    }
    (run, g)
}

/// The end of a document.
proof fn lemma_end(run: &Run, st: &Store, d: Document, names: Seq<Vec<u32>>, ranks: Seq<usize>, base: nat, roots: Seq<usize>)
    requires
        run.wf(st, names, ranks, base, roots),
        at_start().go(toks(d.root)) == Some(run.walk@),
        st.cells@.len() == st.vals@.len(),
    ensures
        load_document(d) is Some,
        run.top.kids@.len() == 1,
        run.top.kids@[0] < st.vals@.len(),
        st.vals@[run.top.kids@[0] as int] == document_value(d),
        run.copied == cap(base + (load_document(d)->0).1.copied),
        used(st.cells@, roots.push(run.top.kids@[0])),
{
        lemma_walked(d);
        let w = run.walk@;
        let fs = run.frames();
        assert(frame_ok(fs[0], w.open[0], st, w.load.anchored));
        assert(fs =~= seq![run.top]);
        assert(at(run.top.kids@, st.vals@).len() == 1);
        assert(at(run.top.kids@, st.vals@)[0] == document_value(d));
        assert forall|k: int| 0 <= k < st.cells@.len() implies #[trigger] owned(st.cells@, k) || roots.push(
            run.top.kids@[0],
        ).contains(k as usize) by {
            let z = roots.push(run.top.kids@[0]);
            if loose(fs, k) {
                let i = choose|i: int| 0 <= i < fs.len() && #[trigger] frame_has(fs[i], k);
                assert(z[roots.len() as int] == k as usize);
            } else if !owned(st.cells@, k) {
                let j = choose|j: int| 0 <= j < roots.len() && roots[j] == k as usize;
                assert(z[j] == k as usize);
            }
        }
}

proof fn lemma_grown(a: &Store, b: &Store, c: &Store)
    requires
        b.grown(a),
        c.grown(b),
    ensures
        c.grown(a),
{
    assert forall|k: int| 0 <= k < a.cells@.len() implies #[trigger] c.cells@[k] == a.cells@[k] by {
        assert(b.cells@[k] == a.cells@[k]);
    }
    assert forall|k: int| 0 <= k < a.vals@.len() implies #[trigger] c.vals@[k] == a.vals@[k] by {
        assert(b.vals@[k] == a.vals@[k]);
    }
    assert forall|k: int| 0 <= k < a.chain@.len() implies #[trigger] c.chain@[k] == a.chain@[k] by {
        assert(b.chain@[k] == a.chain@[k]);
    }
}

pub proof fn lemma_sizex_part(xs: Seq<TokX>, i: int)
    requires
        0 <= i <= xs.len(),
    ensures
        toksx_size(xs.take(i)) <= toksx_size(xs),
    decreases xs.len() - i,
{
    if i < xs.len() {
        lemma_sizex_take(xs, i);
        lemma_sizex_part(xs, i + 1);
    } else {
        assert(xs.take(i) =~= xs);
    }
}

} // verus!
