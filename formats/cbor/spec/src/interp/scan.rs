//! Checks that an input is well-formed without recursion, so nesting cannot exhaust the stack: gives the
//! rule broken first, or how deep the item nests.

#[cfg(verus_only)]
use crate::interp::bytes::*;
#[cfg(verus_only)]
use crate::interp::read::*;
use crate::item::*;
#[cfg(verus_only)]
use crate::read::*;
use crate::rules::Rule;
use vstd::prelude::*;

verus! {

/// The rule an initial byte breaks where only an item may come.
pub fn item_rule(b: u8) -> (r: Option<Rule>)
    ensures
        r == initial_rule(b, Place::Item),
{
    let (m, ai) = (b / 32, b % 32);
    if 28 <= ai && ai <= 30 {
        Some(Rule::ReservedInfo)
    } else if b == 0xFF {
        Some(Rule::Break)
    } else if ai == 31 && (m == 0 || m == 1 || m == 6) {
        Some(Rule::IndefiniteLength)
    } else {
        None
    }
}

/// The rule an initial byte breaks where a chunk of major type `m`, or a "break", may come.
fn chunk_rule(b: u8, m: u8) -> (r: Option<Rule>)
    ensures
        r == initial_rule(b, Place::ChunkOrBreak(m as int)),
{
    let (n, ai) = (b / 32, b % 32);
    if 28 <= ai && ai <= 30 {
        Some(Rule::ReservedInfo)
    } else if b == 0xFF {
        None
    } else if ai == 31 && (n == 0 || n == 1 || n == 6) {
        Some(Rule::IndefiniteLength)
    } else if n != m || ai == 31 {
        Some(Rule::StringChunk)
    } else {
        None
    }
}

/// An [`Argument`].
pub struct ArgumentX {
    pub width: Width,
    pub value: u64,
    pub end: usize,
}

/// `read_argument`.
pub fn argument(x: &[u8], i: usize) -> (r: Result<ArgumentX, Rule>)
    requires
        i < x@.len(),
        info(x@[i as int]) < 28,
    ensures
        match r {
            Ok(a) => read_argument(x@, i as int) == Ok::<Argument, Rule>(
                Argument { width: a.width, value: a.value as nat, end: a.end as int },
            ) && i < a.end <= x@.len(),
            Err(e) => read_argument(x@, i as int) == Err::<Argument, Rule>(e),
        },
{
    let ai = x[i] % 32;
    let (width, k) = if ai < 24 {
        (Width::Direct, 0usize)
    } else if ai == 24 {
        (Width::One, 1)
    } else if ai == 25 {
        (Width::Two, 2)
    } else if ai == 26 {
        (Width::Four, 4)
    } else {
        (Width::Eight, 8)
    };
    if x.len() - i - 1 < k {
        return Err(Rule::Truncated);
    }
    if k == 0 {
        return Ok(ArgumentX { width, value: ai as u64, end: i + 1 });
    }
    let end = i + 1 + k;
    let mut j = i + 1;
    let mut value = 0u64;
    while j < end
        invariant
            i + 1 <= j <= end <= x@.len(),
            end <= i + 9,
            value == number(x@.subrange(i + 1, j as int)),
        decreases end - j,
    {
        proof {
            let s = x@.subrange(i + 1, j + 1);
            assert(s.drop_last() =~= x@.subrange(i + 1, j as int));
            lemma_number(s);
            lemma_pow256_up(s.len(), 8);
            lemma_pow256();
        }
        value = value * 256 + x[j] as u64;
        j += 1;
    }
    Ok(ArgumentX { width, value, end })
}

proof fn lemma_pow256_up(a: nat, b: nat)
    requires
        a <= b,
    ensures
        pow256(a) <= pow256(b),
    decreases b,
{
    if a < b {
        lemma_pow256_up(a, (b - 1) as nat);
    }
}

/// Where the definite-length string at `i` ends.
fn skip_chunk(x: &[u8], i: usize) -> (r: Result<usize, Rule>)
    requires
        i < x@.len(),
        info(x@[i as int]) < 28,
    ensures
        match r {
            Ok(j) => read_chunk(x@, i as int) is Ok && read_chunk(x@, i as int)->Ok_0.1 == j && i < j <= x@.len(),
            Err(e) => read_chunk(x@, i as int) == Err::<(Chunk, int), Rule>(e),
        },
{
    match argument(x, i) {
        Err(e) => Err(e),
        Ok(a) => if a.value > (x.len() - a.end) as u64 {
            Err(Rule::Truncated)
        } else {
            Ok(a.end + a.value as usize)
        },
    }
}

/// Where the chunks at `i` and the "break" after them end.
fn skip_chunks(x: &[u8], i: usize, m: u8) -> (r: Result<usize, Rule>)
    requires
        i <= x@.len(),
        m == 2 || m == 3,
    ensures
        match r {
            Ok(j) => read_chunks(x@, i as int, m as int) is Ok && read_chunks(x@, i as int, m as int)->Ok_0.1 == j
                && i < j <= x@.len(),
            Err(e) => read_chunks(x@, i as int, m as int) == Err::<(Seq<Chunk>, int), Rule>(e),
        },
{
    let mut j = i;
    while j < x.len()
        invariant
            i <= j <= x@.len(),
            m == 2 || m == 3,
            match (read_chunks(x@, i as int, m as int), read_chunks(x@, j as int, m as int)) {
                (Ok((_, k)), Ok((_, l))) => k == l,
                (Err(d), Err(e)) => d == e,
                _ => false,
            },
        decreases x@.len() - j,
    {
        let b = x[j];
        proof {
            lemma_initial_back(b);
        }
        if let Some(e) = chunk_rule(b, m) {
            return Err(e);
        }
        if b == 0xFF {
            return Ok(j + 1);
        }
        match skip_chunk(x, j) {
            Err(e) => {
                return Err(e);
            },
            Ok(k) => {
                j = k;
            },
        }
    }
    Err(Rule::Truncated)
}

// --- What is still open -----------------------------------------------------------------------------

/// An array, a map or a tag whose items are being read.
#[derive(Clone, Copy)]
pub enum Kind {
    /// This many items are left.
    Count(u128),
    /// Items are left until a "break"; in a map, one may not come when a value is due.
    UntilBreak { map: bool, due: bool },
}

#[derive(Clone, Copy)]
pub struct Frame {
    pub kind: Kind,
    /// The greatest depth of the items read so far.
    pub deepest: usize,
}

/// What reading gives, without the item itself: its depth and its end.
pub type Extent = Result<(nat, int), Rule>;

pub open spec fn item_extent(x: Seq<u8>, i: int) -> Extent {
    match read_item(x, i) {
        Err(e) => Err(e),
        Ok((t, j)) => Ok((depth(t), j)),
    }
}

spec fn items_extent(r: Result<(Seq<Item>, int), Rule>, deepest: nat) -> Extent {
    match r {
        Err(e) => Err(e),
        Ok((ts, j)) => Ok((1 + larger(deepest, depth_all(ts)), j)),
    }
}

/// Reading the rest of `f` from `i`.
spec fn frame_extent(x: Seq<u8>, i: int, f: Frame) -> Extent {
    match f.kind {
        Kind::Count(n) => items_extent(read_items(x, i, n as nat), f.deepest as nat),
        Kind::UntilBreak { map, due } => items_extent(read_until_break(x, i, map, due), f.deepest as nat),
    }
}

/// Reading everything that is outer: `r` is what the item in the last frame gave.
#[verifier::opaque]
spec fn finish(x: Seq<u8>, r: Extent, outer: Seq<Frame>) -> Extent
    decreases outer.len(),
{
    match r {
        Err(e) => Err(e),
        Ok((d, j)) => if outer.len() == 0 {
            r
        } else {
            let f = outer.last();
            finish(x, frame_extent_after(x, j, f, d), outer.drop_last())
        },
    }
}

/// Reading the rest of `f` from `i`, after an item of depth `d`.
spec fn frame_extent_after(x: Seq<u8>, i: int, f: Frame, d: nat) -> Extent {
    match f.kind {
        Kind::Count(n) => items_extent(read_items(x, i, n as nat), larger(f.deepest as nat, d)),
        Kind::UntilBreak { map, due } => items_extent(
            read_until_break(x, i, map, due),
            larger(f.deepest as nat, d),
        ),
    }
}

proof fn lemma_finish_error(x: Seq<u8>, e: Rule, outer: Seq<Frame>)
    ensures
        finish(x, Err(e), outer) == Err::<(nat, int), Rule>(e),
{
    reveal(finish);
}

proof fn lemma_finish_none(x: Seq<u8>, r: Extent)
    ensures
        finish(x, r, Seq::empty()) == r,
{
    reveal(finish);
}

proof fn lemma_finish_push(x: Seq<u8>, d: nat, j: int, outer: Seq<Frame>, f: Frame)
    ensures
        finish(x, Ok((d, j)), outer.push(f)) == finish(x, frame_extent_after(x, j, f, d), outer),
{
    reveal(finish);
    assert(outer.push(f).drop_last() =~= outer);
}

/// The end of a frame gives its depth.
proof fn lemma_frame_ends(x: Seq<u8>, i: int, f: Frame)
    requires
        match f.kind {
            Kind::Count(n) => n == 0,
            Kind::UntilBreak { map, due } => 0 <= i < x.len() && x[i] == 0xFF && !due,
        },
    ensures
        frame_extent(x, i, f) == Ok::<(nat, int), Rule>(
            (
                (f.deepest + 1) as nat,
                if f.kind is Count {
                    i
                } else {
                    i + 1
                },
            ),
        ),
{
}

/// What reading the head at `i` shows.
enum Step {
    /// The item ends here. It has no items inside.
    Leaf(usize),
    /// Its items start here.
    Open(Kind, usize),
}

fn step(x: &[u8], i: usize) -> (r: Result<Step, Rule>)
    requires
        i <= x@.len(),
    ensures
        match r {
            Err(e) => read_item(x@, i as int) == Err::<(Item, int), Rule>(e),
            Ok(Step::Leaf(j)) => item_extent(x@, i as int) == Ok::<(nat, int), Rule>((0, j as int)) && i < j
                <= x@.len(),
            Ok(Step::Open(kind, j)) => item_extent(x@, i as int) == frame_extent(
                x@,
                j as int,
                Frame { kind, deepest: 0 },
            ) && i < j <= x@.len(),
        },
{
    if i >= x.len() {
        return Err(Rule::Truncated);
    }
    let b = x[i];
    proof {
        lemma_initial_back(b);
    }
    if let Some(e) = item_rule(b) {
        return Err(e);
    }
    let (m, ai) = (b / 32, b % 32);
    if m == 2 || m == 3 {
        let end = if ai == 31 {
            skip_chunks(x, i + 1, m)
        } else {
            skip_chunk(x, i)
        };
        return match end {
            Err(e) => Err(e),
            Ok(j) => Ok(Step::Leaf(j)),
        };
    }
    if ai == 31 {
        return Ok(Step::Open(Kind::UntilBreak { map: m == 5, due: false }, i + 1));
    }
    match argument(x, i) {
        Err(e) => Err(e),
        Ok(a) => if m == 4 {
            Ok(Step::Open(Kind::Count(a.value as u128), a.end))
        } else if m == 5 {
            Ok(Step::Open(Kind::Count(2 * a.value as u128), a.end))
        } else if m == 6 {
            proof {
                lemma_one_item(x@, a.end as int);
            }
            Ok(Step::Open(Kind::Count(1), a.end))
        } else if m == 7 && ai == 24 && a.value < 32 {
            Err(Rule::SimpleValue)
        } else {
            Ok(Step::Leaf(a.end))
        },
    }
}

proof fn lemma_one_item(x: Seq<u8>, i: int)
    requires
        0 <= i,
    ensures
        items_extent(read_items(x, i, 1), 0) == match read_item(x, i) {
            Err(e) => Err(e),
            Ok((t, j)) => Ok((1 + depth(t), j)),
        },
{
    if read_item(x, i) is Ok {
        lemma_read_item_sound(x, i);
        let (t, j) = read_item(x, i)->Ok_0;
        assert(read_items(x, j, 0) == Ok::<(Seq<Item>, int), Rule>((Seq::empty(), j)));
        let ts = seq![t] + Seq::<Item>::empty();
        assert(ts.drop_first() =~= Seq::empty());
        assert(depth_all(ts.drop_first()) == 0);
        assert(depth_all(ts) == depth(t));
    }
}

/// Reading one more item of a frame, when the frame is not at its end.
proof fn lemma_next_item(x: Seq<u8>, i: int, f: Frame, g: Frame)
    requires
        0 <= i <= x.len(),
        g.deepest == f.deepest,
        match f.kind {
            Kind::Count(n) => n > 0 && g.kind == Kind::Count((n - 1) as u128),
            Kind::UntilBreak { map, due } => !(i < x.len() && x[i] == 0xFF && !due) && g.kind
                == (Kind::UntilBreak { map, due: map && !due }),
        },
    ensures
        frame_extent(x, i, f) == match item_extent(x, i) {
            Err(e) => Err(e),
            Ok((d, j)) => frame_extent_after(x, j, g, d),
        },
{
    if read_item(x, i) is Ok {
        lemma_read_item_sound(x, i);
        let (t, j) = read_item(x, i)->Ok_0;
        let rest = match g.kind {
            Kind::Count(n) => read_items(x, j, n as nat),
            Kind::UntilBreak { map, due } => read_until_break(x, j, map, due),
        };
        if rest is Ok {
            let (ts, _) = rest->Ok_0;
            assert((seq![t] + ts).drop_first() =~= ts);
        }
    }
}

/// Every open frame is counted in the depth, so depths stay below the input's length.
#[verifier::opaque]
spec fn bounded(outer: Seq<Frame>, i: int) -> bool {
    forall|k: int| 0 <= k < outer.len() ==> k + (#[trigger] outer[k]).deepest < i
}

proof fn lemma_bounded(outer: Seq<Frame>, i: int, f: Frame, j: int)
    requires
        i <= j,
    ensures
        bounded(Seq::empty(), i),
        bounded(outer, i) ==> bounded(outer, j),
        bounded(outer, i) && outer.len() + f.deepest < j ==> bounded(outer.push(f), j),
        bounded(outer.push(f), i) ==> bounded(outer, i) && outer.len() + f.deepest < i,
{
    reveal(bounded);
    if bounded(outer.push(f), i) {
        assert forall|k: int| 0 <= k < outer.len() implies k + (#[trigger] outer[k]).deepest < i by {
            assert(outer.push(f)[k] == outer[k]);
        }
        assert(outer.push(f)[outer.len() as int] == f);
    }
}

/// The depth of the item that starts the input and the position after it, or the rule broken first.
pub fn scan(x: &[u8]) -> (r: Result<(usize, usize), Rule>)
    ensures
        match r {
            Err(e) => read_item(x@, 0) == Err::<(Item, int), Rule>(e),
            Ok((d, j)) => item_extent(x@, 0) == Ok::<(nat, int), Rule>((d as nat, j as int)) && j <= x@.len(),
        },
{
    let mut outer: Vec<Frame> = Vec::new();
    // The frame being read, and the position in it. The frames around it are in `outer`.
    let (mut top, mut i) = match step(x, 0) {
        Err(e) => {
            return Err(e);
        },
        Ok(Step::Leaf(j)) => {
            return Ok((0, j));
        },
        Ok(Step::Open(kind, j)) => {
            (Frame { kind, deepest: 0 }, j)
        },
    };
    proof {
        lemma_finish_none(x@, frame_extent(x@, i as int, top));
        assert(outer@ =~= Seq::empty());
        lemma_bounded(outer@, i as int, top, i as int);
    }
    let n = x.len();
    loop
        invariant
            finish(x@, frame_extent(x@, i as int, top), outer@) == item_extent(x@, 0),
            i <= n == x@.len(),
            bounded(outer@, i as int),
            outer@.len() + top.deepest < i,
        decreases x@.len() - i, outer@.len(),
    {
        let ghost at = i as int;
        let ghost frames = outer@;
        let ended = match top.kind {
            Kind::Count(n) => n == 0,
            Kind::UntilBreak { due, .. } => i < n && x[i] == 0xFF && !due,
        };
        if ended {
            proof {
                lemma_frame_ends(x@, at, top);
            }
            let d: usize = top.deepest + 1;
            if let Kind::UntilBreak { .. } = top.kind {
                i += 1;
            }
            match outer.pop() {
                None => {
                    proof {
                        assert(frames =~= Seq::empty());
                        lemma_finish_none(x@, frame_extent(x@, at, top));
                    }
                    return Ok((d, i));
                },
                Some(f) => {
                    proof {
                        assert(frames =~= outer@.push(f));
                        lemma_finish_push(x@, d as nat, i as int, outer@, f);
                        lemma_bounded(outer@, at, f, i as int);
                        lemma_bounded(outer@, at, f, at);
                    }
                    let deepest = if f.deepest >= d {
                        f.deepest
                    } else {
                        d
                    };
                    top = Frame { kind: f.kind, deepest };
                },
            }
        } else {
            let kind = match top.kind {
                Kind::Count(n) => Kind::Count(n - 1),
                Kind::UntilBreak { map, due } => Kind::UntilBreak { map, due: map && !due },
            };
            let rest = Frame { kind, deepest: top.deepest };
            proof {
                lemma_next_item(x@, at, top, rest);
            }
            match step(x, i) {
                Err(e) => {
                    proof {
                        lemma_finish_error(x@, e, outer@);
                    }
                    return Err(e);
                },
                Ok(Step::Leaf(j)) => {
                    proof {
                        lemma_bounded(outer@, at, rest, j as int);
                    }
                    top = rest;
                    i = j;
                },
                Ok(Step::Open(kind, j)) => {
                    let ghost inner = item_extent(x@, at);
                    outer.push(rest);
                    proof {
                        lemma_bounded(frames, at, rest, j as int);
                        match inner {
                            Err(e) => {
                                lemma_finish_error(x@, e, frames);
                                lemma_finish_error(x@, e, outer@);
                            },
                            Ok((d, k)) => lemma_finish_push(x@, d, k, frames, rest),
                        }
                    }
                    top = Frame { kind, deepest: 0 };
                    i = j;
                },
            }
        }
    }
}

} // verus!
