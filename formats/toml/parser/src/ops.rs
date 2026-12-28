//! What the reader gives the table stage: the document as a list of steps, each value after the ones it
//! holds, so nothing in it nests.
//!
//! [`run`] says what a list of steps writes. The names in keys are kept in one list of their own
//! (`key::KeyX`), so that the table stage can put them all in order at once.

use crate::key::KeyX;
#[cfg(verus_only)]
use crate::key::*;
#[cfg(verus_only)]
use crate::machine::*;
use crate::result::ScalarX;
#[cfg(verus_only)]
use crate::result::scalar_view;
use pruvo_toml_spec::document::{Expression, Val};
#[cfg(verus_only)]
use pruvo_toml_spec::document::{Key, KeyVal};
use vstd::prelude::*;

verus! {

/// One step.
pub enum Op {
    Scalar(ScalarX),
    /// An array of the last so many values.
    Array(usize),
    /// An inline table of the last values, with these keys in order.
    Inline(Vec<KeyX>),
    /// A line with nothing on it.
    Blank,
    /// A line with this key and the last value.
    KeyVal(KeyX),
    /// `[key]`.
    Table(KeyX),
    /// `[[key]]`.
    ArrayTable(KeyX),
}

/// What the steps so far have written: values not yet in anything, and lines.
pub struct State {
    pub vals: Seq<Val>,
    pub lines: Seq<Expression>,
}

/// The keys.
pub open spec fn key_views(names: Seq<Vec<u32>>, ks: Seq<KeyX>) -> Seq<Key> {
    Seq::new(ks.len(), |i: int| key_view(names, ks[i]))
}

/// The pairs of the last values with the keys.
pub open spec fn pairs(keys: Seq<Key>, vals: Seq<Val>) -> Seq<KeyVal> {
    Seq::new(keys.len(), |i: int| KeyVal { key: keys[i], val: vals[i] })
}

/// The state after one more step, or `None` if the values it needs are not there.
pub open spec fn step(st: State, op: Op, names: Seq<Vec<u32>>) -> Option<State> {
    let n = st.vals.len() as int;
    match op {
        Op::Scalar(x) => Some(State { vals: st.vals.push(Val::Scalar(scalar_view(x))), ..st }),
        Op::Array(m) => if m <= n {
            Some(State { vals: st.vals.subrange(0, n - m).push(Val::Array(st.vals.subrange(n - m, n))), ..st })
        } else {
            None
        },
        Op::Inline(ks) => {
            let m = ks@.len() as int;
            if m <= n {
                let kvs = pairs(key_views(names, ks@), st.vals.subrange(n - m, n));
                Some(State { vals: st.vals.subrange(0, n - m).push(Val::InlineTable(kvs)), ..st })
            } else {
                None
            }
        },
        Op::KeyVal(k) => if n == 1 {
            let kv = KeyVal { key: key_view(names, k), val: st.vals[0] };
            Some(State { vals: Seq::empty(), lines: st.lines.push(Expression::KeyVal(kv)) })
        } else {
            None
        },
        Op::Blank => line(st, Expression::Blank),
        Op::Table(k) => line(st, Expression::Table(key_view(names, k))),
        Op::ArrayTable(k) => line(st, Expression::ArrayTable(key_view(names, k))),
    }
}

/// A line without a value.
pub open spec fn line(st: State, e: Expression) -> Option<State> {
    if st.vals.len() == 0 {
        Some(State { lines: st.lines.push(e), ..st })
    } else {
        None
    }
}

/// What the first `n` steps write.
pub open spec fn run(ops: Seq<Op>, names: Seq<Vec<u32>>, n: int) -> Option<State>
    decreases n,
{
    if n <= 0 {
        Some(State { vals: Seq::empty(), lines: Seq::empty() })
    } else {
        match run(ops, names, n - 1) {
            Some(st) => step(st, ops[n - 1], names),
            None => None,
        }
    }
}

/// The keys of the step are among `n` names.
pub open spec fn op_ok(op: Op, n: int) -> bool {
    match op {
        Op::Inline(ks) => forall|i: int| 0 <= i < ks@.len() ==> key_ok(#[trigger] ks@[i], n),
        Op::KeyVal(k) => key_ok(k, n),
        Op::Table(k) => key_ok(k, n),
        Op::ArrayTable(k) => key_ok(k, n),
        _ => true,
    }
}

pub open spec fn ops_ok(ops: Seq<Op>, n: int) -> bool {
    forall|i: int| 0 <= i < ops.len() ==> op_ok(#[trigger] ops[i], n)
}

/// How much there is in a step.
pub open spec fn op_size(op: Op) -> nat {
    match op {
        Op::Scalar(ScalarX::String(c)) => c@.len() + 1,
        Op::Array(n) => n as nat + 1,
        Op::Inline(ks) => ks@.len() + 1,
        _ => 1,
    }
}

/// How much there is in the steps from `i` to `n`.
pub open spec fn size(ops: Seq<Op>, i: int, n: int) -> nat
    decreases n - i,
{
    if n <= i {
        0
    } else {
        size(ops, i, n - 1) + op_size(ops[n - 1])
    }
}

/// How much there is in the names of the keys.
pub open spec fn keys_weight(ks: Seq<KeyX>, names: Seq<Vec<u32>>) -> nat
    decreases ks.len(),
{
    if ks.len() == 0 {
        0
    } else {
        keys_weight(ks.drop_last(), names) + weight(names, ks.last().start as int, ks.last().end as int)
    }
}

/// How much there is in the names of the step's keys.
pub open spec fn op_weight(op: Op, names: Seq<Vec<u32>>) -> nat {
    match op {
        Op::Inline(ks) => keys_weight(ks@, names),
        Op::KeyVal(k) => weight(names, k.start as int, k.end as int),
        Op::Table(k) => weight(names, k.start as int, k.end as int),
        Op::ArrayTable(k) => weight(names, k.start as int, k.end as int),
        _ => 0,
    }
}

/// How much there is in the names of the first `n` steps' keys.
pub open spec fn used(ops: Seq<Op>, names: Seq<Vec<u32>>, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        used(ops, names, n - 1) + op_weight(ops[n - 1], names)
    }
}

pub proof fn lemma_used_push(ops: Seq<Op>, op: Op, names: Seq<Vec<u32>>, n: int)
    requires
        0 <= n <= ops.len(),
    ensures
        used(ops.push(op), names, n) == used(ops, names, n),
        used(ops.push(op), names, ops.len() as int + 1) == used(ops.push(op), names, ops.len() as int) + op_weight(op, names),
    decreases n,
{
    if n > 0 {
        lemma_used_push(ops, op, names, n - 1);
    }
}

pub proof fn lemma_keys_weight_push(ks: Seq<KeyX>, x: KeyX, names: Seq<Vec<u32>>)
    ensures
        keys_weight(ks.push(x), names) == keys_weight(ks, names) + weight(names, x.start as int, x.end as int),
{
    assert(ks.push(x).drop_last() =~= ks);
}

/// The first steps are no more than all of them.
pub proof fn lemma_sizes(ops: Seq<Op>, names: Seq<Vec<u32>>, p: int)
    requires
        0 <= p <= ops.len(),
    ensures
        size(ops, 0, p) <= size(ops, 0, ops.len() as int),
        used(ops, names, p) <= used(ops, names, ops.len() as int),
    decreases ops.len() - p,
{
    if p < ops.len() {
        lemma_sizes(ops, names, p + 1);
    }
}

/// Nor are the first keys.
pub proof fn lemma_keys_weight_part(ks: Seq<KeyX>, i: int, names: Seq<Vec<u32>>)
    requires
        0 <= i <= ks.len(),
    ensures
        keys_weight(ks.subrange(0, i), names) <= keys_weight(ks, names),
    decreases ks.len() - i,
{
    if i < ks.len() {
        assert(ks.subrange(0, i + 1) =~= ks.subrange(0, i).push(ks[i]));
        lemma_keys_weight_push(ks.subrange(0, i), ks[i], names);
        lemma_keys_weight_part(ks, i + 1, names);
    } else {
        assert(ks.subrange(0, i) =~= ks);
    }
}

pub proof fn lemma_keys_weight_names(ks: Seq<KeyX>, a: Seq<Vec<u32>>, b: Seq<Vec<u32>>)
    requires
        grows(a, b),
        forall|i: int| 0 <= i < ks.len() ==> key_ok(#[trigger] ks[i], a.len() as int),
    ensures
        keys_weight(ks, a) == keys_weight(ks, b),
    decreases ks.len(),
{
    if ks.len() > 0 {
        let k = ks.last();
        assert(key_ok(ks[ks.len() - 1], a.len() as int));
        lemma_weight_same(a, b, k.start as int, k.end as int);
        assert forall|i: int| 0 <= i < ks.len() - 1 implies key_ok(#[trigger] ks.drop_last()[i], a.len() as int) by {
            assert(ks.drop_last()[i] == ks[i]);
        }
        lemma_keys_weight_names(ks.drop_last(), a, b);
    }
}

/// More names do not change how much there is in the keys so far.
pub proof fn lemma_used_names(ops: Seq<Op>, a: Seq<Vec<u32>>, b: Seq<Vec<u32>>, n: int)
    requires
        n <= ops.len(),
        grows(a, b),
        ops_ok(ops, a.len() as int),
    ensures
        used(ops, a, n) == used(ops, b, n),
    decreases n,
{
    if n > 0 {
        lemma_used_names(ops, a, b, n - 1);
        assert(op_ok(ops[n - 1], a.len() as int));
        match ops[n - 1] {
            Op::Inline(ks) => lemma_keys_weight_names(ks@, a, b),
            Op::KeyVal(k) => lemma_weight_same(a, b, k.start as int, k.end as int),
            Op::Table(k) => lemma_weight_same(a, b, k.start as int, k.end as int),
            Op::ArrayTable(k) => lemma_weight_same(a, b, k.start as int, k.end as int),
            _ => {},
        }
    }
}

/// One step more does not change what those before it write.
pub proof fn lemma_push(ops: Seq<Op>, op: Op, names: Seq<Vec<u32>>, n: int)
    requires
        n <= ops.len(),
    ensures
        run(ops.push(op), names, n) == run(ops, names, n),
        size(ops.push(op), 0, n) == size(ops, 0, n),
    decreases n,
{
    if n > 0 {
        lemma_push(ops, op, names, n - 1);
    }
}

pub proof fn lemma_key_views(a: Seq<Vec<u32>>, b: Seq<Vec<u32>>, ks: Seq<KeyX>)
    requires
        grows(a, b),
        forall|i: int| 0 <= i < ks.len() ==> key_ok(#[trigger] ks[i], a.len() as int),
    ensures
        key_views(a, ks) == key_views(b, ks),
        forall|i: int| 0 <= i < ks.len() ==> key_ok(#[trigger] ks[i], b.len() as int),
{
    assert forall|i: int| 0 <= i < ks.len() implies key_view(a, #[trigger] ks[i]) == key_view(b, ks[i]) && key_ok(ks[i], b.len() as int) by {
        lemma_grows(a, b, ks[i]);
    }
    assert(key_views(a, ks) =~= key_views(b, ks));
}

/// Nor do more names.
pub proof fn lemma_more_names(ops: Seq<Op>, a: Seq<Vec<u32>>, b: Seq<Vec<u32>>, n: int)
    requires
        n <= ops.len(),
        grows(a, b),
        ops_ok(ops, a.len() as int),
    ensures
        run(ops, a, n) == run(ops, b, n),
        ops_ok(ops, b.len() as int),
    decreases n,
{
    assert forall|i: int| 0 <= i < ops.len() implies op_ok(#[trigger] ops[i], b.len() as int) by {
        lemma_more_names_op(ops[i], a, b);
    }
    if n > 0 {
        lemma_more_names(ops, a, b, n - 1);
        lemma_more_names_op(ops[n - 1], a, b);
    }
}

proof fn lemma_more_names_op(op: Op, a: Seq<Vec<u32>>, b: Seq<Vec<u32>>)
    requires
        grows(a, b),
        op_ok(op, a.len() as int),
    ensures
        op_ok(op, b.len() as int),
        forall|st: State| #[trigger] step(st, op, a) == step(st, op, b),
{
    match op {
        Op::Inline(ks) => lemma_key_views(a, b, ks@),
        Op::KeyVal(k) => lemma_grows(a, b, k),
        Op::Table(k) => lemma_grows(a, b, k),
        Op::ArrayTable(k) => lemma_grows(a, b, k),
        _ => {},
    }
}

// --- While a value is read ------------------------------------------------------------------------

/// The values a frame holds.
pub open spec fn held(f: Frame) -> Seq<Val> {
    match f {
        Frame::Arr(vs) => vs,
        Frame::Obj(kvs, _) => kvs.map_values(|kv: KeyVal| kv.val),
    }
}

/// The values that all the frames hold, the outermost's first.
pub open spec fn flat(st: Seq<Frame>) -> Seq<Val>
    decreases st.len(),
{
    if st.len() == 0 {
        Seq::empty()
    } else {
        flat(st.drop_last()) + held(st.last())
    }
}

/// `g`, if there is one.
pub open spec fn just(g: Option<Val>) -> Seq<Val> {
    match g {
        Some(v) => seq![v],
        None => Seq::empty(),
    }
}

/// The steps have written `lines`, the values in the frames `st`, and `g`.
pub open spec fn wrote(ops: Seq<Op>, names: Seq<Vec<u32>>, lines: Seq<Expression>, st: Seq<Frame>, g: Option<Val>) -> bool {
    &&& ops_ok(ops, names.len() as int)
    &&& run(ops, names, ops.len() as int) == Some(State { vals: flat(st) + just(g), lines })
}

pub proof fn lemma_flat_push(st: Seq<Frame>, f: Frame)
    ensures
        flat(st.push(f)) == flat(st) + held(f),
{
    assert(st.push(f).drop_last() =~= st);
}

pub proof fn lemma_wrote_names(ops: Seq<Op>, a: Seq<Vec<u32>>, b: Seq<Vec<u32>>, lines: Seq<Expression>, st: Seq<Frame>, g: Option<Val>)
    requires
        wrote(ops, a, lines, st, g),
        grows(a, b),
    ensures
        wrote(ops, b, lines, st, g),
{
    lemma_more_names(ops, a, b, ops.len() as int);
}

/// One step more, and its size.
pub proof fn lemma_one(ops: Seq<Op>, op: Op, names: Seq<Vec<u32>>)
    requires
        ops_ok(ops, names.len() as int),
        op_ok(op, names.len() as int),
        run(ops, names, ops.len() as int) is Some,
    ensures
        ops_ok(ops.push(op), names.len() as int),
        run(ops.push(op), names, ops.len() as int + 1) == step(run(ops, names, ops.len() as int)->Some_0, op, names),
        size(ops.push(op), 0, ops.len() as int + 1) == size(ops, 0, ops.len() as int) + op_size(op),
{
    let all = ops.push(op);
    lemma_push(ops, op, names, ops.len() as int);
    assert(all[ops.len() as int] == op);
    assert forall|i: int| 0 <= i < all.len() implies op_ok(#[trigger] all[i], names.len() as int) by {
        if i < ops.len() {
            assert(all[i] == ops[i]);
        }
    }
}

/// A scalar.
pub proof fn lemma_wrote_scalar(ops: Seq<Op>, x: ScalarX, names: Seq<Vec<u32>>, lines: Seq<Expression>, st: Seq<Frame>)
    requires
        wrote(ops, names, lines, st, None),
    ensures
        wrote(ops.push(Op::Scalar(x)), names, lines, st, Some(Val::Scalar(scalar_view(x)))),
{
    lemma_one(ops, Op::Scalar(x), names);
    assert((flat(st) + just(None)).push(Val::Scalar(scalar_view(x))) =~= flat(st) + just(Some(Val::Scalar(scalar_view(x)))));
}

/// A frame opens.
pub proof fn lemma_wrote_open(ops: Seq<Op>, names: Seq<Vec<u32>>, lines: Seq<Expression>, st: Seq<Frame>, f: Frame)
    requires
        wrote(ops, names, lines, st, None),
        held(f).len() == 0,
    ensures
        wrote(ops, names, lines, st.push(f), None),
{
    lemma_flat_push(st, f);
    assert(flat(st.push(f)) =~= flat(st));
}

/// The value just read goes into the innermost frame.
pub proof fn lemma_wrote_item(
    ops: Seq<Op>,
    names: Seq<Vec<u32>>,
    lines: Seq<Expression>,
    up: Seq<Frame>,
    f: Frame,
    f2: Frame,
    v: Val,
)
    requires
        wrote(ops, names, lines, up.push(f), Some(v)),
        held(f2) =~= held(f).push(v),
    ensures
        wrote(ops, names, lines, up.push(f2), None),
        flat(up.push(f2)).len() == flat(up.push(f)).len() + 1,
{
    lemma_flat_push(up, f);
    lemma_flat_push(up, f2);
    assert(flat(up.push(f2)) + just(None) =~= flat(up.push(f)) + just(Some(v)));
}

/// An array closes.
pub proof fn lemma_wrote_array(ops: Seq<Op>, n: usize, names: Seq<Vec<u32>>, lines: Seq<Expression>, up: Seq<Frame>, vs: Seq<Val>)
    requires
        wrote(ops, names, lines, up.push(Frame::Arr(vs)), None),
        n == vs.len(),
    ensures
        wrote(ops.push(Op::Array(n)), names, lines, up, Some(Val::Array(vs))),
{
    lemma_flat_push(up, Frame::Arr(vs));
    lemma_one(ops, Op::Array(n), names);
    let all = flat(up) + vs + just(None);
    assert(all.subrange(0, all.len() - n) =~= flat(up));
    assert(all.subrange(all.len() - n, all.len() as int) =~= vs);
    assert(flat(up).push(Val::Array(vs)) =~= flat(up) + just(Some(Val::Array(vs))));
}

/// An inline table closes. `key` is the frame's, which no value follows any more.
pub proof fn lemma_wrote_inline(
    ops: Seq<Op>,
    ks: Vec<KeyX>,
    names: Seq<Vec<u32>>,
    lines: Seq<Expression>,
    up: Seq<Frame>,
    kvs: Seq<KeyVal>,
    key: Key,
)
    requires
        wrote(ops, names, lines, up.push(Frame::Obj(kvs, key)), None),
        ks@.len() == kvs.len(),
        op_ok(Op::Inline(ks), names.len() as int),
        forall|i: int| 0 <= i < kvs.len() ==> key_view(names, #[trigger] ks@[i]) == kvs[i].key,
    ensures
        wrote(ops.push(Op::Inline(ks)), names, lines, up, Some(Val::InlineTable(kvs))),
{
    let f = Frame::Obj(kvs, key);
    lemma_flat_push(up, f);
    lemma_one(ops, Op::Inline(ks), names);
    let n = ks@.len() as int;
    let all = flat(up) + held(f) + just(None);
    assert(all.subrange(0, all.len() - n) =~= flat(up));
    assert(all.subrange(all.len() - n, all.len() as int) =~= held(f));
    assert(pairs(key_views(names, ks@), held(f)) =~= kvs);
    assert(flat(up).push(Val::InlineTable(kvs)) =~= flat(up) + just(Some(Val::InlineTable(kvs))));
}

} // verus!
