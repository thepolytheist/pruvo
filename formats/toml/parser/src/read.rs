//! The reader: a text to the steps that write its document (`ops`), or nothing if it is not TOML.
//!
//! One loop reads a value, with the open arrays and inline tables on a stack of its own, so nesting
//! never uses Rust's call stack. It follows `machine`, a step for a step; the loop over the lines follows
//! `line::doc_at`.

#[cfg(verus_only)]
use crate::key::*;
use crate::key::{KeyX, read_key};
#[cfg(verus_only)]
use crate::line::*;
#[cfg(verus_only)]
use crate::machine::*;
use crate::ops::Op;
#[cfg(verus_only)]
use crate::ops::*;
use crate::scalar::read_scalar;
#[cfg(verus_only)]
use crate::scalar::*;
#[cfg(verus_only)]
use crate::ws::*;
use crate::ws::{newline, skip_comment, skip_wcn, skip_ws};
use pruvo_toml_spec::document::Expression;
#[cfg(verus_only)]
use pruvo_toml_spec::document::{Key, KeyVal, Val};
use vstd::prelude::*;

verus! {

/// An open array with the number of its values, or an open inline table with its keys, the last of
/// which waits for its value.
enum FrameX {
    Arr(usize),
    Obj(Vec<KeyX>),
}

/// `x` stands for `f`.
spec fn frame_ok(x: FrameX, f: Frame, names: Seq<Vec<u32>>) -> bool {
    match (x, f) {
        (FrameX::Arr(n), Frame::Arr(vs)) => n == vs.len(),
        (FrameX::Obj(ks), Frame::Obj(kvs, key)) => {
            &&& ks@.len() == kvs.len() + 1
            &&& forall|i: int| 0 <= i < ks@.len() ==> key_ok(#[trigger] ks@[i], names.len() as int)
            &&& forall|i: int| 0 <= i < kvs.len() ==> key_view(names, #[trigger] ks@[i]) == kvs[i].key
            &&& key_view(names, ks@.last()) == key
        },
        _ => false,
    }
}

/// `xs` stands for `st`.
spec fn frames_ok(xs: Seq<FrameX>, st: Seq<Frame>, names: Seq<Vec<u32>>) -> bool {
    xs.len() == st.len() && forall|i: int| 0 <= i < st.len() ==> frame_ok(#[trigger] xs[i], st[i], names)
}

proof fn lemma_frames_names(xs: Seq<FrameX>, st: Seq<Frame>, a: Seq<Vec<u32>>, b: Seq<Vec<u32>>)
    requires
        frames_ok(xs, st, a),
        grows(a, b),
    ensures
        frames_ok(xs, st, b),
{
    assert forall|i: int| 0 <= i < st.len() implies frame_ok(#[trigger] xs[i], st[i], b) by {
        assert(frame_ok(xs[i], st[i], a));
        lemma_frame_names(xs[i], st[i], a, b);
    }
}

proof fn lemma_frame_names(x: FrameX, f: Frame, a: Seq<Vec<u32>>, b: Seq<Vec<u32>>)
    requires
        frame_ok(x, f, a),
        grows(a, b),
    ensures
        frame_ok(x, f, b),
{
    if let FrameX::Obj(ks) = x {
        assert forall|i: int| 0 <= i < ks@.len() implies key_ok(#[trigger] ks@[i], b.len() as int) && key_view(a, ks@[i]) == key_view(
            b,
            ks@[i],
        ) by {
            lemma_grows(a, b, ks@[i]);
        }
    }
}

// --- A key and `=` --------------------------------------------------------------------------------

/// The key at `k` and where its value starts, if `=` follows it.
spec fn pair_start(s: Seq<u32>, k: int) -> Option<(Key, int)> {
    match key_at(s, k) {
        Some((key, a)) => {
            let c = ws_end(s, a);
            if c < s.len() && s[c] == 0x3D {
                Some((key, ws_end(s, c + 1)))
            } else {
                None
            }
        },
        None => None,
    }
}

proof fn lemma_member_start(s: Seq<u32>, k: int, st: Seq<Frame>, kvs: Seq<KeyVal>)
    ensures
        member(s, k, st, kvs) == match pair_start(s, k) {
            Some((key, e)) => go(s, e, st.push(Frame::Obj(kvs, key))),
            None => None,
        },
{
}

/// Reads a key and the `=` after it. The key's names are added to `names`.
fn read_pair_start(s: &[u32], k: usize, names: &mut Vec<Vec<u32>>) -> (r: (Option<(KeyX, usize)>, Ghost<nat>))
    requires
        k <= s@.len(),
    ensures
        grows(old(names)@, final(names)@),
        match r.0 {
            Some((x, e)) => {
                &&& pair_start(s@, k as int) == Some((key_view(final(names)@, x), e as int))
                &&& key_ok(x, final(names)@.len() as int)
                &&& x.start == old(names)@.len()
                &&& x.end == final(names)@.len()
                &&& k + 2 <= e <= s@.len()
                &&& weight(final(names)@, x.start as int, x.end as int) <= 2 * (e - k)
                &&& r.1@ <= 6 * (e - k)
            },
            None => pair_start(s@, k as int) is None && r.1@ <= 6 * (s@.len() - k) + 1,
        },
{
    let (r, Ghost(n)) = read_key(s, k, names);
    match r {
        Some((x, m)) => if m < s.len() && s[m] == 0x3D {
            let (e, Ghost(n1)) = skip_ws(s, m + 1);
            (Some((x, e)), Ghost(n + n1))
        } else {
            (None, Ghost(n))
        },
        None => (None, Ghost(n)),
    }
}

// --- A value --------------------------------------------------------------------------------------

/// Where the reader is: before a value inside `st`, or after the value `g`.
spec fn rest(s: Seq<u32>, k: int, st: Seq<Frame>, g: Option<Val>) -> Option<(Val, int)> {
    match g {
        None => go(s, k, st),
        Some(v) => after(s, k, st, v),
    }
}

/// How many things are open or waiting to be put in something.
spec fn open(st: Seq<Frame>, g: Option<Val>) -> nat {
    flat(st).len() + st.len() + just(g).len()
}

/// The steps that a comment with no newline after it at `k` has cost, which nothing can follow.
spec fn slack(s: Seq<u32>, k: int) -> int {
    if k < s.len() && s[k] == 0x23 {
        s.len() - k
    } else {
        0
    }
}

/// What may close a frame after a value, or go on with it.
enum Next {
    /// The position after the closing bracket.
    Close(usize),
    /// The position after the comma, and white space, newlines and comments.
    More(usize),
    Bad,
}

/// What follows the value that ends at `k`, in a frame that `c` closes.
fn read_next(s: &[u32], k: usize, c: u32) -> (r: (Next, Ghost<nat>))
    requires
        k <= s@.len(),
        c == 0x5D || c == 0x7D,
    ensures
        ({
            let q = wcn_end(s@, k as int);
            let q2 = wcn_end(s@, q + 1);
            match r.0 {
                Next::Close(e) => {
                    &&& q < s@.len()
                    &&& (s@[q] == c && e == q + 1) || (s@[q] == 0x2C && q2 < s@.len() && s@[q2] == c && e == q2 + 1)
                    &&& k < e <= s@.len()
                    &&& r.1@ <= 2 * (e - k)
                },
                Next::More(e) => {
                    &&& q < s@.len()
                    &&& s@[q] == 0x2C && e == q2 && !(q2 < s@.len() && s@[q2] == c)
                    &&& k < e <= s@.len()
                    &&& r.1@ <= 2 * (e - k) + slack(s@, e as int)
                },
                Next::Bad => (q >= s@.len() || (s@[q] != c && s@[q] != 0x2C)) && r.1@ <= 2 * (s@.len() - k),
            }
        }),
{
    let (q, Ghost(n1)) = skip_wcn(s, k);
    if q >= s.len() {
        return (Next::Bad, Ghost(n1));
    }
    if s[q] == c {
        return (Next::Close(q + 1), Ghost(n1));
    }
    if s[q] != 0x2C {
        return (Next::Bad, Ghost(n1));
    }
    let (q2, Ghost(n2)) = skip_wcn(s, q + 1);
    if q2 < s.len() && s[q2] == c {
        (Next::Close(q2 + 1), Ghost(n1 + n2))
    } else {
        (Next::More(q2), Ghost(n1 + n2))
    }
}

/// The weight of all the names, with those from `n` on added since `a`.
proof fn lemma_names_added(a: Seq<Vec<u32>>, b: Seq<Vec<u32>>)
    requires
        grows(a, b),
    ensures
        weight(b, 0, b.len() as int) == weight(a, 0, a.len() as int) + weight(b, a.len() as int, b.len() as int),
{
    lemma_weight_same(a, b, 0, a.len() as int);
    lemma_weight_split(b, 0, a.len() as int, b.len() as int);
}

/// What the loop of `read_val` keeps.
spec fn reading(
    s: Seq<u32>,
    k0: int,
    k: int,
    st: Seq<Frame>,
    g: Option<Val>,
    lines: Seq<Expression>,
    frames: Seq<FrameX>,
    names: Seq<Vec<u32>>,
    ops: Seq<Op>,
) -> bool {
    &&& go(s, k0, Seq::empty()) == rest(s, k, st, g)
    &&& wrote(ops, names, lines, st, g)
    &&& frames_ok(frames, st, names)
    &&& open(st, g) <= k - k0
}

// --- Each name is in one key ----------------------------------------------------------------------

/// How much there is in the names of the open inline tables' keys.
spec fn pending(xs: Seq<FrameX>, names: Seq<Vec<u32>>) -> nat
    decreases xs.len(),
{
    if xs.len() == 0 {
        0
    } else {
        pending(xs.drop_last(), names) + match xs.last() {
            FrameX::Arr(_) => 0,
            FrameX::Obj(ks) => keys_weight(ks@, names),
        }
    }
}

/// There is no more in the keys, of the steps and of the open tables, than in the names, but for
/// `base`, of keys that are in neither.
spec fn tally(ops: Seq<Op>, names: Seq<Vec<u32>>, xs: Seq<FrameX>, base: int) -> bool {
    used(ops, names, ops.len() as int) + pending(xs, names) + base <= weight(names, 0, names.len() as int)
}

proof fn lemma_tally_op(ops: Seq<Op>, op: Op, names: Seq<Vec<u32>>, xs: Seq<FrameX>, base: int)
    requires
        tally(ops, names, xs, base),
        op_weight(op, names) == 0,
    ensures
        tally(ops.push(op), names, xs, base),
{
    lemma_used_push(ops, op, names, ops.len() as int);
}

proof fn lemma_tally_arr(ops: Seq<Op>, names: Seq<Vec<u32>>, xs: Seq<FrameX>, n: usize, base: int)
    ensures
        tally(ops, names, xs.push(FrameX::Arr(n)), base) == tally(ops, names, xs, base),
{
    assert(xs.push(FrameX::Arr(n)).drop_last() =~= xs);
}

proof fn lemma_pending_names(xs: Seq<FrameX>, st: Seq<Frame>, a: Seq<Vec<u32>>, b: Seq<Vec<u32>>)
    requires
        frames_ok(xs, st, a),
        grows(a, b),
    ensures
        pending(xs, a) == pending(xs, b),
    decreases xs.len(),
{
    if xs.len() > 0 {
        assert(frame_ok(xs[xs.len() - 1], st[xs.len() - 1], a));
        if let FrameX::Obj(ks) = xs.last() {
            lemma_keys_weight_names(ks@, a, b);
        }
        assert(frames_ok(xs.drop_last(), st.drop_last(), a)) by {
            assert forall|i: int| 0 <= i < xs.len() - 1 implies frame_ok(#[trigger] xs.drop_last()[i], st.drop_last()[i], a) by {
                assert(frame_ok(xs[i], st[i], a));
            }
        }
        lemma_pending_names(xs.drop_last(), st.drop_last(), a, b);
    }
}

/// The key just read goes last into the innermost inline table, whose keys were `ks`, or into a new
/// one, with no keys yet.
proof fn lemma_tally_key(
    ops: Seq<Op>,
    a: Seq<Vec<u32>>,
    b: Seq<Vec<u32>>,
    xs: Seq<FrameX>,
    st: Seq<Frame>,
    ks: Seq<KeyX>,
    ks2: Vec<KeyX>,
    x: KeyX,
    base: int,
)
    requires
        grows(a, b),
        ops_ok(ops, a.len() as int),
        frames_ok(xs, st, a),
        used(ops, a, ops.len() as int) + pending(xs, a) + keys_weight(ks, a) + base <= weight(a, 0, a.len() as int),
        forall|i: int| 0 <= i < ks.len() ==> key_ok(#[trigger] ks[i], a.len() as int),
        ks2@ == ks.push(x),
        x.start == a.len(),
        x.end == b.len(),
    ensures
        tally(ops, b, xs.push(FrameX::Obj(ks2)), base),
{
    lemma_used_names(ops, a, b, ops.len() as int);
    lemma_pending_names(xs, st, a, b);
    lemma_keys_weight_names(ks, a, b);
    lemma_keys_weight_push(ks, x, b);
    lemma_names_added(a, b);
    assert(xs.push(FrameX::Obj(ks2)).drop_last() =~= xs);
}

proof fn lemma_tally_inline(ops: Seq<Op>, names: Seq<Vec<u32>>, xs: Seq<FrameX>, ks: Vec<KeyX>, base: int)
    requires
        tally(ops, names, xs.push(FrameX::Obj(ks)), base),
    ensures
        used(ops, names, ops.len() as int) + pending(xs, names) + keys_weight(ks@, names) + base <= weight(names, 0, names.len() as int),
        tally(ops.push(Op::Inline(ks)), names, xs, base),
{
    assert(xs.push(FrameX::Obj(ks)).drop_last() =~= xs);
    lemma_used_push(ops, Op::Inline(ks), names, ops.len() as int);
}

/// The value at `k`. Its steps are added to `ops` and the names in it to `names`.
#[verifier::rlimit(60)]
fn read_val(s: &[u32], k: usize, names: &mut Vec<Vec<u32>>, ops: &mut Vec<Op>, Ghost(lines): Ghost<Seq<Expression>>) -> (r: (
    Option<usize>,
    Ghost<nat>,
))
    requires
        k <= s@.len(),
        wrote(old(ops)@, old(names)@, lines, Seq::empty(), None),
    ensures
        grows(old(names)@, final(names)@),
        match r.0 {
            Some(j) => {
                let v = go(s@, k as int, Seq::empty());
                &&& v is Some
                &&& v->Some_0.1 == j
                &&& wrote(final(ops)@, final(names)@, lines, Seq::empty(), Some(v->Some_0.0))
                &&& k < j <= s@.len()
                &&& size(final(ops)@, 0, final(ops)@.len() as int) <= size(old(ops)@, 0, old(ops)@.len() as int) + 4 * (j - k)
                &&& weight(final(names)@, 0, final(names)@.len() as int) <= weight(old(names)@, 0, old(names)@.len() as int) + 2 * (j - k)
                &&& used(final(ops)@, final(names)@, final(ops)@.len() as int) + weight(old(names)@, 0, old(names)@.len() as int) <= used(
                    old(ops)@,
                    old(names)@,
                    old(ops)@.len() as int,
                ) + weight(final(names)@, 0, final(names)@.len() as int)
                &&& r.1@ <= 12 * (j - k)
            },
            None => go(s@, k as int, Seq::empty()) is None && r.1@ <= 12 * (s@.len() - k) + 8,
        },
{
    let ghost t = s@;
    let ghost k0 = k as int;
    let ghost names0 = names@;
    let ghost size0 = size(ops@, 0, ops@.len() as int);
    let ghost weight0 = weight(names@, 0, names@.len() as int);
    let ghost base = weight0 - used(ops@, names@, ops@.len() as int);
    let len = s.len();
    let mut i = k;
    let mut frames: Vec<FrameX> = Vec::new();
    let mut ready = false;
    let ghost mut st: Seq<Frame> = Seq::empty();
    let ghost mut g: Option<Val> = None;
    let ghost mut cost: nat = 0;
    assert(names@.subrange(0, names@.len() as int) =~= names@);
    loop
        invariant
            t == s@,
            len == t.len(),
            k0 == k <= i <= len,
            names0 == old(names)@,
            grows(names0, names@),
            size0 == size(old(ops)@, 0, old(ops)@.len() as int),
            weight0 == weight(old(names)@, 0, old(names)@.len() as int),
            base == weight0 - used(old(ops)@, old(names)@, old(ops)@.len() as int),
            tally(ops@, names@, frames@, base),
            ready == g is Some,
            reading(t, k0, i as int, st, g, lines, frames@, names@, ops@),
            size(ops@, 0, ops@.len() as int) + open(st, g) <= size0 + 4 * (i - k0),
            weight(names@, 0, names@.len() as int) <= weight0 + 2 * (i - k0),
            cost <= 12 * (i - k0) + if ready {
                0
            } else {
                slack(t, i as int)
            },
        decreases len - i,
    {
        let ghost k1 = i as int;
        let ghost st0 = st;
        let ghost names1 = names@;
        let ghost ops1 = ops@;
        let ghost frames1 = frames@;
        if !ready {
            if i >= len {
                return (None, Ghost(cost + 1));
            }
            let c = s[i];
            if c == 0x5B {
                let (q, Ghost(n)) = skip_wcn(s, i + 1);
                let ghost f = Frame::Arr(Seq::empty());
                proof {
                    lemma_wrote_open(ops@, names@, lines, st0, f);
                    lemma_flat_push(st0, f);
                }
                if q < len && s[q] == 0x5D {
                    ops.push(Op::Array(0));
                    proof {
                        lemma_wrote_array(ops1, 0, names@, lines, st0, Seq::empty());
                        lemma_one(ops1, Op::Array(0), names@);
                        lemma_tally_op(ops1, Op::Array(0), names@, frames1, base);
                        g = Some(Val::Array(Seq::empty()));
                        cost = cost + n + 2;
                    }
                    ready = true;
                    i = q + 1;
                } else {
                    frames.push(FrameX::Arr(0));
                    proof {
                        lemma_tally_arr(ops1, names@, frames1, 0, base);
                        st = st0.push(f);
                        cost = cost + n + 2;
                    }
                    i = q;
                }
            } else if c == 0x7B {
                let (q, Ghost(n)) = skip_wcn(s, i + 1);
                if q < len && s[q] == 0x7D {
                    let ks: Vec<KeyX> = Vec::new();
                    proof {
                        let f = Frame::Obj(Seq::empty(), Seq::empty());
                        lemma_wrote_open(ops@, names@, lines, st0, f);
                        lemma_flat_push(st0, f);
                        lemma_wrote_inline(ops1, ks, names@, lines, st0, Seq::empty(), Seq::empty());
                        lemma_one(ops1, Op::Inline(ks), names@);
                        lemma_tally_op(ops1, Op::Inline(ks), names@, frames1, base);
                        g = Some(Val::InlineTable(Seq::empty()));
                        cost = cost + n + 2;
                    }
                    ops.push(Op::Inline(ks));
                    ready = true;
                    i = q + 1;
                } else {
                    let (r, Ghost(n1)) = read_pair_start(s, q, names);
                    proof {
                        lemma_member_start(t, q as int, st0, Seq::empty());
                        lemma_grows_trans(names0, names1, names@);
                    }
                    let (x, e) = match r {
                        Some(p) => p,
                        None => {
                            return (None, Ghost(cost + n + n1 + 1));
                        },
                    };
                    let ks: Vec<KeyX> = vec![x];
                    proof {
                        let f = Frame::Obj(Seq::empty(), key_view(names@, x));
                        lemma_wrote_names(ops@, names1, names@, lines, st0, None);
                        lemma_wrote_open(ops@, names@, lines, st0, f);
                        lemma_flat_push(st0, f);
                        lemma_frames_names(frames@, st0, names1, names@);
                        lemma_names_added(names1, names@);
                        assert(ks@ =~= Seq::empty().push(x));
                        lemma_tally_key(ops1, names1, names@, frames1, st0, Seq::empty(), ks, x, base);
                        st = st0.push(f);
                        cost = cost + n + n1 + 3;
                    }
                    frames.push(FrameX::Obj(ks));
                    i = e;
                }
            } else {
                let (r, Ghost(n)) = read_scalar(s, i);
                let (x, j) = match r {
                    Some(p) => p,
                    None => {
                        return (None, Ghost(cost + n + 1));
                    },
                };
                proof {
                    lemma_wrote_scalar(ops1, x, names@, lines, st0);
                    lemma_one(ops1, Op::Scalar(x), names@);
                    lemma_tally_op(ops1, Op::Scalar(x), names@, frames1, base);
                    g = Some(Val::Scalar(crate::result::scalar_view(x)));
                    cost = cost + n + 2;
                }
                ops.push(Op::Scalar(x));
                ready = true;
                i = j;
            }
        } else {
            let ghost v = g->Some_0;
            let ghost up = st0.drop_last();
            let f = match frames.pop() {
                None => {
                    proof {
                        assert(st0 =~= Seq::empty());
                    }
                    return (Some(i), Ghost(cost));
                },
                Some(f) => f,
            };
            assert(st0 =~= up.push(st0.last()));
            let ghost frames2 = frames@;
            assert(frames1 =~= frames2.push(f));
            match f {
                FrameX::Arr(n) => {
                    let ghost vs = st0.last()->Arr_0;
                    proof {
                        lemma_tally_arr(ops1, names1, frames2, n, base);
                    }
                    let ghost all = vs.push(v);
                    proof {
                        assert(frame_ok(f, st0.last(), names1));
                        lemma_flat_push(up, st0.last());
                        lemma_wrote_item(ops1, names1, lines, up, Frame::Arr(vs), Frame::Arr(all), v);
                        lemma_flat_push(up, Frame::Arr(all));
                    }
                    let (r, Ghost(n1)) = read_next(s, i, 0x5D);
                    match r {
                        Next::Close(e) => {
                            ops.push(Op::Array(n + 1));
                            proof {
                                lemma_wrote_array(ops1, (n + 1) as usize, names1, lines, up, all);
                                lemma_one(ops1, Op::Array((n + 1) as usize), names1);
                                lemma_tally_op(ops1, Op::Array((n + 1) as usize), names1, frames2, base);
                                g = Some(Val::Array(all));
                                st = up;
                                cost = cost + n1 + 2;
                            }
                            i = e;
                        },
                        Next::More(e) => {
                            frames.push(FrameX::Arr(n + 1));
                            proof {
                                lemma_tally_arr(ops1, names1, frames2, (n + 1) as usize, base);
                                st = up.push(Frame::Arr(all));
                                g = None;
                                cost = cost + n1 + 2;
                            }
                            ready = false;
                            i = e;
                        },
                        Next::Bad => {
                            return (None, Ghost(cost + n1 + 1));
                        },
                    }
                },
                FrameX::Obj(mut ks) => {
                    let ghost ks1 = ks@;
                    proof {
                        lemma_tally_inline(ops1, names1, frames2, ks, base);
                    }
                    let ghost kvs = st0.last()->Obj_0;
                    let ghost key = st0.last()->Obj_1;
                    let ghost all = kvs.push(KeyVal { key, val: v });
                    proof {
                        assert(frame_ok(f, st0.last(), names1));
                        lemma_flat_push(up, st0.last());
                    }
                    let (r, Ghost(n1)) = read_next(s, i, 0x7D);
                    match r {
                        Next::Close(e) => {
                            proof {
                                lemma_wrote_item(ops1, names1, lines, up, Frame::Obj(kvs, key), Frame::Obj(all, key), v);
                                lemma_flat_push(up, Frame::Obj(all, key));
                                lemma_wrote_inline(ops1, ks, names1, lines, up, all, key);
                                lemma_one(ops1, Op::Inline(ks), names1);
                                g = Some(Val::InlineTable(all));
                                st = up;
                                cost = cost + n1 + 2;
                            }
                            ops.push(Op::Inline(ks));
                            i = e;
                        },
                        Next::More(e) => {
                            let (r2, Ghost(n2)) = read_pair_start(s, e, names);
                            proof {
                                lemma_member_start(t, e as int, up, all);
                                lemma_grows_trans(names0, names1, names@);
                            }
                            let (x, e2) = match r2 {
                                Some(p) => p,
                                None => {
                                    return (None, Ghost(cost + n1 + n2 + 1));
                                },
                            };
                            ks.push(x);
                            proof {
                                let f2 = Frame::Obj(all, key_view(names@, x));
                                lemma_wrote_item(ops1, names1, lines, up, Frame::Obj(kvs, key), f2, v);
                                lemma_flat_push(up, f2);
                                lemma_wrote_names(ops@, names1, names@, lines, up.push(f2), None);
                                lemma_frames_names(frames@, up, names1, names@);
                                lemma_frame_pushed(ks1, x, kvs, KeyVal { key, val: v }, names1, names@);
                                lemma_names_added(names1, names@);
                                assert(frames_ok(frames2, up, names1)) by {
                                    assert forall|i: int| 0 <= i < up.len() implies frame_ok(#[trigger] frames2[i], up[i], names1) by {
                                        assert(frame_ok(frames1[i], st0[i], names1));
                                    }
                                }
                                lemma_tally_key(ops1, names1, names@, frames2, up, ks1, ks, x, base);
                                st = up.push(f2);
                                g = None;
                                cost = cost + n1 + n2 + 3;
                            }
                            frames.push(FrameX::Obj(ks));
                            ready = false;
                            i = e2;
                        },
                        Next::Bad => {
                            return (None, Ghost(cost + n1 + 1));
                        },
                    }
                },
            }
        }
    }
}

/// An inline table's frame with one pair more and the next key.
proof fn lemma_frame_pushed(ks: Seq<KeyX>, x: KeyX, kvs: Seq<KeyVal>, kv: KeyVal, a: Seq<Vec<u32>>, b: Seq<Vec<u32>>)
    requires
        ks.len() == kvs.len() + 1,
        forall|i: int| 0 <= i < ks.len() ==> key_ok(#[trigger] ks[i], a.len() as int),
        forall|i: int| 0 <= i < kvs.len() ==> key_view(a, #[trigger] ks[i]) == kvs[i].key,
        key_view(a, ks.last()) == kv.key,
        grows(a, b),
        key_ok(x, b.len() as int),
    ensures
        forall|i: int| 0 <= i < ks.len() + 1 ==> key_ok(#[trigger] ks.push(x)[i], b.len() as int),
        forall|i: int| 0 <= i < kvs.len() + 1 ==> key_view(b, #[trigger] ks.push(x)[i]) == kvs.push(kv)[i].key,
{
    let all = ks.push(x);
    assert forall|i: int| 0 <= i < all.len() implies key_ok(#[trigger] all[i], b.len() as int) by {
        if i < ks.len() {
            assert(all[i] == ks[i]);
            lemma_grows(a, b, ks[i]);
        }
    }
    assert forall|i: int| 0 <= i < kvs.len() + 1 implies key_view(b, #[trigger] all[i]) == kvs.push(kv)[i].key by {
        assert(all[i] == ks[i]);
        lemma_grows(a, b, ks[i]);
    }
}

proof fn lemma_grows_trans(a: Seq<Vec<u32>>, b: Seq<Vec<u32>>, c: Seq<Vec<u32>>)
    requires
        grows(a, b),
        grows(b, c),
    ensures
        grows(a, c),
{
    assert(c.subrange(0, a.len() as int) =~= c.subrange(0, b.len() as int).subrange(0, a.len() as int));
}

// --- Lines ----------------------------------------------------------------------------------------

/// The key of a header with `n` brackets on each side, the first at `p`, and the position after it.
fn read_header(s: &[u32], p: usize, n: usize, names: &mut Vec<Vec<u32>>) -> (r: (Option<(KeyX, usize)>, Ghost<nat>))
    requires
        n == 1 || n == 2,
        p + n <= s@.len(),
    ensures
        grows(old(names)@, final(names)@),
        match r.0 {
            Some((x, j)) => {
                &&& header_at(s@, p as int, n as int) == Some((key_view(final(names)@, x), j as int))
                &&& key_ok(x, final(names)@.len() as int)
                &&& x.start == old(names)@.len()
                &&& x.end == final(names)@.len()
                &&& p + 2 <= j <= s@.len()
                &&& weight(final(names)@, 0, final(names)@.len() as int) <= weight(old(names)@, 0, old(names)@.len() as int) + 2 * (j - p)
                &&& r.1@ <= 6 * (j - p)
            },
            None => header_at(s@, p as int, n as int) is None && r.1@ <= 7 * (s@.len() - p) + 1,
        },
{
    let (k, Ghost(n1)) = skip_ws(s, p + n);
    let ghost names1 = names@;
    let (r, Ghost(n2)) = read_key(s, k, names);
    match r {
        Some((x, c)) => if s.len() - c >= n && s[c] == 0x5D && s[c + n - 1] == 0x5D {
            proof {
                lemma_names_added(names1, names@);
            }
            (Some((x, c + n)), Ghost(n1 + n2))
        } else {
            (None, Ghost(n1 + n2))
        },
        None => (None, Ghost(n1 + n2)),
    }
}

/// A line without a value.
proof fn lemma_wrote_line(ops: Seq<Op>, op: Op, names: Seq<Vec<u32>>, lines: Seq<Expression>, e: Expression)
    requires
        wrote(ops, names, lines, Seq::empty(), None),
        op_ok(op, names.len() as int),
        match (op, e) {
            (Op::Blank, Expression::Blank) => true,
            (Op::Table(k), Expression::Table(key)) => key == key_view(names, k),
            (Op::ArrayTable(k), Expression::ArrayTable(key)) => key == key_view(names, k),
            _ => false,
        },
    ensures
        wrote(ops.push(op), names, lines.push(e), Seq::empty(), None),
        size(ops.push(op), 0, ops.len() as int + 1) == size(ops, 0, ops.len() as int) + 1,
{
    lemma_one(ops, op, names);
    assert(flat(Seq::empty()) + just(None) =~= Seq::empty());
}

/// A line with a value.
proof fn lemma_wrote_keyval(ops: Seq<Op>, x: KeyX, names: Seq<Vec<u32>>, lines: Seq<Expression>, v: Val)
    requires
        wrote(ops, names, lines, Seq::empty(), Some(v)),
        key_ok(x, names.len() as int),
    ensures
        wrote(
            ops.push(Op::KeyVal(x)),
            names,
            lines.push(Expression::KeyVal(KeyVal { key: key_view(names, x), val: v })),
            Seq::empty(),
            None,
        ),
        size(ops.push(Op::KeyVal(x)), 0, ops.len() as int + 1) == size(ops, 0, ops.len() as int) + 1,
{
    lemma_one(ops, Op::KeyVal(x), names);
    assert(flat(Seq::empty()) + just(None) =~= Seq::empty());
    assert(flat(Seq::empty()) + just(Some(v)) =~= seq![v]);
}

/// The expression at `k`, before the white space and comment after it. Its steps are added to `ops`.
fn read_part(s: &[u32], k: usize, names: &mut Vec<Vec<u32>>, ops: &mut Vec<Op>, Ghost(lines): Ghost<Seq<Expression>>) -> (r: (
    Option<usize>,
    Ghost<nat>,
))
    requires
        k <= s@.len(),
        wrote(old(ops)@, old(names)@, lines, Seq::empty(), None),
    ensures
        match r.0 {
            Some(j) => {
                let e = part_at(s@, k as int);
                &&& e is Some
                &&& e->Some_0.1 == j
                &&& wrote(final(ops)@, final(names)@, lines.push(e->Some_0.0), Seq::empty(), None)
                &&& k <= j <= s@.len()
                &&& size(final(ops)@, 0, final(ops)@.len() as int) <= size(old(ops)@, 0, old(ops)@.len() as int) + 4 * (j - k) + 1
                &&& weight(final(names)@, 0, final(names)@.len() as int) <= weight(old(names)@, 0, old(names)@.len() as int) + 2 * (j - k)
                &&& used(old(ops)@, old(names)@, old(ops)@.len() as int) <= weight(old(names)@, 0, old(names)@.len() as int) ==> used(
                    final(ops)@,
                    final(names)@,
                    final(ops)@.len() as int,
                ) <= weight(final(names)@, 0, final(names)@.len() as int)
                &&& r.1@ <= 12 * (j - k) + 1
            },
            None => part_at(s@, k as int) is None && r.1@ <= 19 * (s@.len() - k) + 12,
        },
{
    let ghost t = s@;
    let ghost names1 = names@;
    let ghost ops1 = ops@;
    let (p, Ghost(n)) = skip_ws(s, k);
    if p >= s.len() || s[p] == 0x23 || newline(s, p) > 0 {
        proof {
            lemma_wrote_line(ops1, Op::Blank, names1, lines, Expression::Blank);
            lemma_used_push(ops1, Op::Blank, names1, ops1.len() as int);
        }
        ops.push(Op::Blank);
        return (Some(p), Ghost(n + 1));
    }
    if s[p] == 0x5B {
        let two = s.len() - p >= 2 && s[p + 1] == 0x5B;
        let (r, Ghost(n1)) = read_header(
            s,
            p,
            if two {
                2
            } else {
                1
            },
            names,
        );
        let (x, j) = match r {
            Some(p) => p,
            None => {
                return (None, Ghost(n + n1));
            },
        };
        proof {
            lemma_wrote_names(ops1, names1, names@, lines, Seq::empty(), None);
            lemma_names_added(names1, names@);
            lemma_used_names(ops1, names1, names@, ops1.len() as int);
            lemma_used_push(ops1, Op::ArrayTable(x), names@, ops1.len() as int);
            lemma_used_push(ops1, Op::Table(x), names@, ops1.len() as int);
            if two {
                lemma_wrote_line(ops1, Op::ArrayTable(x), names@, lines, Expression::ArrayTable(key_view(names@, x)));
            } else {
                lemma_wrote_line(ops1, Op::Table(x), names@, lines, Expression::Table(key_view(names@, x)));
            }
        }
        if two {
            ops.push(Op::ArrayTable(x));
        } else {
            ops.push(Op::Table(x));
        }
        return (Some(j), Ghost(n + n1 + 1));
    }
    let (r, Ghost(n1)) = read_pair_start(s, p, names);
    let (x, e) = match r {
        Some(p) => p,
        None => {
            return (None, Ghost(n + n1));
        },
    };
    let ghost names2 = names@;
    proof {
        lemma_wrote_names(ops1, names1, names2, lines, Seq::empty(), None);
        lemma_names_added(names1, names2);
        lemma_used_names(ops1, names1, names2, ops1.len() as int);
    }
    let (r, Ghost(n2)) = read_val(s, e, names, ops, Ghost(lines));
    let j = match r {
        Some(j) => j,
        None => {
            return (None, Ghost(n + n1 + n2));
        },
    };
    proof {
        lemma_grows(names2, names@, x);
        lemma_weight_same(names2, names@, x.start as int, x.end as int);
        lemma_used_push(ops@, Op::KeyVal(x), names@, ops@.len() as int);
        lemma_wrote_keyval(ops@, x, names@, lines, go(t, e as int, Seq::empty())->Some_0.0);
    }
    ops.push(Op::KeyVal(x));
    (Some(j), Ghost(n + n1 + n2 + 1))
}

/// A document as the table stage takes it: its steps, and the names in its keys.
pub struct Doc {
    pub names: Vec<Vec<u32>>,
    pub ops: Vec<Op>,
}

/// `d` writes `lines`.
pub open spec fn doc_ok(d: Doc, lines: Seq<Expression>) -> bool {
    &&& ops_ok(d.ops@, d.names@.len() as int)
    &&& run(d.ops@, d.names@, d.ops@.len() as int) == Some(State { vals: Seq::empty(), lines })
}

/// Reads a whole document.
pub fn read_doc(s: &[u32]) -> (r: (Option<Doc>, Ghost<nat>))
    ensures
        match r.0 {
            Some(d) => {
                &&& doc_at(s@, 0) is Some
                &&& doc_ok(d, doc_at(s@, 0)->Some_0)
                &&& size(d.ops@, 0, d.ops@.len() as int) <= 5 * s@.len() + 1
                &&& weight(d.names@, 0, d.names@.len() as int) <= 2 * s@.len()
                &&& used(d.ops@, d.names@, d.ops@.len() as int) <= weight(d.names@, 0, d.names@.len() as int)
            },
            None => doc_at(s@, 0) is None,
        },
        r.1@ <= 20 * s@.len() + 20,
{
    let ghost t = s@;
    let len = s.len();
    let mut names: Vec<Vec<u32>> = Vec::new();
    let mut ops: Vec<Op> = Vec::new();
    let mut k: usize = 0;
    let ghost mut lines: Seq<Expression> = Seq::empty();
    let ghost mut cost: nat = 0;
    proof {
        if doc_at(t, 0) is Some {
            assert(lines + doc_at(t, 0)->Some_0 =~= doc_at(t, 0)->Some_0);
        }
        assert(flat(Seq::empty()) + just(None) =~= Seq::empty());
    }
    loop
        invariant
            t == s@,
            len == t.len(),
            k <= len,
            doc_at(t, 0) == after_lines(lines, doc_at(t, k as int)),
            wrote(ops@, names@, lines, Seq::empty(), None),
            size(ops@, 0, ops@.len() as int) <= 5 * k,
            weight(names@, 0, names@.len() as int) <= 2 * k,
            used(ops@, names@, ops@.len() as int) <= weight(names@, 0, names@.len() as int),
            cost <= 19 * k,
        decreases len - k,
    {
        let ghost lines1 = lines;
        let (r, Ghost(n)) = read_part(s, k, &mut names, &mut ops, Ghost(lines));
        let j = match r {
            Some(j) => j,
            None => {
                return (None, Ghost(cost + n + 1));
            },
        };
        let (p, Ghost(n1)) = skip_ws(s, j);
        let (m, Ghost(n2)) = skip_comment(s, p);
        let ghost e = part_at(t, k as int)->Some_0.0;
        proof {
            lines = lines1.push(e);
            cost = cost + n + n1 + n2 + 1;
            if doc_at(t, k as int) is Some && m < len {
                let r = doc_at(t, m + nl(t, m as int));
                if r is Some {
                    assert(lines1 + (seq![e] + r->Some_0) =~= lines + r->Some_0);
                }
            }
        }
        if m == len {
            proof {
                assert(lines1 + seq![e] =~= lines);
                assert(flat(Seq::empty()) + just(None) =~= Seq::empty());
            }
            return (Some(Doc { names, ops }), Ghost(cost));
        }
        let l = newline(s, m);
        if l == 0 {
            return (None, Ghost(cost));
        }
        k = m + l;
    }
}

} // verus!
