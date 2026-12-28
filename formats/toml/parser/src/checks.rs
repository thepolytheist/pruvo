//! The two rules on scalars, over the steps of a document: every escape is a character, and every date
//! and time exists.

use crate::key::KeyX;
#[cfg(verus_only)]
use crate::key::*;
use crate::ops::Op;
#[cfg(verus_only)]
use crate::ops::*;
use crate::result::{DateTimeX, DateX, OffsetX, ScalarX, TimeX};
#[cfg(verus_only)]
use crate::result::{date_view, offset_view, scalar_view, time_view};
use pruvo_toml_spec::document::Expression;
#[cfg(verus_only)]
use pruvo_toml_spec::document::{
    Key, KeyVal, Val, document_all, expression_all, key_all, keyval_all, keyvals_all, val_all,
    vals_all,
};
#[cfg(verus_only)]
use pruvo_toml_spec::outcome::{date_times_ok, escapes_ok, scalar_value};
#[cfg(verus_only)]
use pruvo_toml_spec::scalar::{Scalar, date_exists, date_time_exists, offset_exists, time_exists};
use vstd::prelude::*;

verus! {

// --- Every scalar, step by step -------------------------------------------------------------------

/// `p` holds of the scalar in the step and of every part of its keys.
spec fn op_all(op: Op, names: Seq<Vec<u32>>, p: spec_fn(Scalar) -> bool) -> bool {
    match op {
        Op::Scalar(x) => p(scalar_view(x)),
        Op::Inline(ks) => forall|i: int| 0 <= i < ks@.len() ==> key_all(key_view(names, #[trigger] ks@[i]), p),
        Op::KeyVal(k) => key_all(key_view(names, k), p),
        Op::Table(k) => key_all(key_view(names, k), p),
        Op::ArrayTable(k) => key_all(key_view(names, k), p),
        _ => true,
    }
}

proof fn lemma_vals_all(vs: Seq<Val>, p: spec_fn(Scalar) -> bool)
    ensures
        vals_all(vs, p) <==> forall|i: int| 0 <= i < vs.len() ==> val_all(#[trigger] vs[i], p),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let rest = vs.drop_first();
        lemma_vals_all(rest, p);
        if vals_all(vs, p) {
            assert forall|i: int| 0 <= i < vs.len() implies val_all(#[trigger] vs[i], p) by {
                if i > 0 {
                    assert(rest[i - 1] == vs[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < vs.len() ==> val_all(#[trigger] vs[i], p) {
            assert forall|i: int| 0 <= i < rest.len() implies val_all(#[trigger] rest[i], p) by {
                assert(rest[i] == vs[i + 1]);
            }
        }
    }
}

proof fn lemma_keyvals_all(ks: Seq<Key>, vs: Seq<Val>, p: spec_fn(Scalar) -> bool)
    requires
        ks.len() == vs.len(),
    ensures
        keyvals_all(pairs(ks, vs), p) <==> (forall|i: int| 0 <= i < ks.len() ==> key_all(#[trigger] ks[i], p)) && (forall|i: int|
            0 <= i < vs.len() ==> val_all(#[trigger] vs[i], p)),
    decreases ks.len(),
{
    let kvs = pairs(ks, vs);
    if ks.len() > 0 {
        let k2 = ks.drop_first();
        let v2 = vs.drop_first();
        assert(kvs.drop_first() =~= pairs(k2, v2));
        lemma_keyvals_all(k2, v2, p);
        assert(kvs[0] == (KeyVal { key: ks[0], val: vs[0] }));
        assert(keyval_all(kvs[0], p) == (key_all(ks[0], p) && val_all(vs[0], p)));
        if keyvals_all(kvs, p) {
            assert(key_all(ks[0], p) && val_all(vs[0], p));
            assert forall|i: int| 0 <= i < ks.len() implies key_all(#[trigger] ks[i], p) by {
                if i > 0 {
                    assert(k2[i - 1] == ks[i]);
                }
            }
            assert forall|i: int| 0 <= i < vs.len() implies val_all(#[trigger] vs[i], p) by {
                if i > 0 {
                    assert(v2[i - 1] == vs[i]);
                }
            }
        }
        if (forall|i: int| 0 <= i < ks.len() ==> key_all(#[trigger] ks[i], p)) && (forall|i: int|
            0 <= i < vs.len() ==> val_all(#[trigger] vs[i], p)) {
            assert forall|i: int| 0 <= i < k2.len() implies key_all(#[trigger] k2[i], p) by {
                assert(k2[i] == ks[i + 1]);
            }
            assert forall|i: int| 0 <= i < v2.len() implies val_all(#[trigger] v2[i], p) by {
                assert(v2[i] == vs[i + 1]);
            }
            assert(key_all(ks[0], p) && val_all(vs[0], p));
        }
    }
}

/// `p` holds of everything written so far.
spec fn state_all(st: State, p: spec_fn(Scalar) -> bool) -> bool {
    &&& forall|i: int| 0 <= i < st.vals.len() ==> val_all(#[trigger] st.vals[i], p)
    &&& document_all(st.lines, p)
}

/// Splitting off the last `m` values, and putting one in their place.
proof fn lemma_vals_tail(vs: Seq<Val>, m: int, v: Val, p: spec_fn(Scalar) -> bool)
    requires
        0 <= m <= vs.len(),
    ensures
        ({
            let k = vs.len() - m;
            let a = forall|i: int| 0 <= i < vs.len() ==> val_all(#[trigger] vs[i], p);
            let tail = vs.subrange(k, vs.len() as int);
            let t = forall|i: int| 0 <= i < tail.len() ==> val_all(#[trigger] tail[i], p);
            let new = vs.subrange(0, k).push(v);
            let b = forall|i: int| 0 <= i < new.len() ==> val_all(#[trigger] new[i], p);
            &&& a ==> t
            &&& a && val_all(v, p) ==> b
            &&& b && t ==> a
            &&& b ==> val_all(v, p)
        }),
{
    let k = vs.len() - m;
    let tail = vs.subrange(k, vs.len() as int);
    let new = vs.subrange(0, k).push(v);
    assert(new[k] == v);
    if forall|i: int| 0 <= i < vs.len() ==> val_all(#[trigger] vs[i], p) {
        assert forall|i: int| 0 <= i < tail.len() implies val_all(#[trigger] tail[i], p) by {
            assert(tail[i] == vs[k + i]);
        }
        if val_all(v, p) {
            assert forall|i: int| 0 <= i < new.len() implies val_all(#[trigger] new[i], p) by {
                if i < k {
                    assert(new[i] == vs[i]);
                }
            }
        }
    }
    if (forall|i: int| 0 <= i < new.len() ==> val_all(#[trigger] new[i], p)) && (forall|i: int|
        0 <= i < tail.len() ==> val_all(#[trigger] tail[i], p)) {
        assert forall|i: int| 0 <= i < vs.len() implies val_all(#[trigger] vs[i], p) by {
            if i < k {
                assert(new[i] == vs[i]);
            } else {
                assert(tail[i - k] == vs[i]);
            }
        }
    }
}

proof fn lemma_lines_all(a: Seq<Expression>, e: Expression, p: spec_fn(Scalar) -> bool)
    ensures
        document_all(a.push(e), p) <==> document_all(a, p) && expression_all(e, p),
{
    let b = a.push(e);
    if document_all(b, p) {
        assert(b[a.len() as int] == e);
        assert forall|i: int| 0 <= i < a.len() implies expression_all(#[trigger] a[i], p) by {
            assert(b[i] == a[i]);
        }
    }
}

proof fn lemma_step_all(st: State, op: Op, names: Seq<Vec<u32>>, p: spec_fn(Scalar) -> bool)
    requires
        step(st, op, names) is Some,
    ensures
        state_all(step(st, op, names)->Some_0, p) <==> state_all(st, p) && op_all(op, names, p),
{
    let st2 = step(st, op, names)->Some_0;
    let n = st.vals.len() as int;
    match op {
        Op::Scalar(x) => {
            let v = Val::Scalar(scalar_view(x));
            lemma_vals_tail(st.vals, 0, v, p);
            assert(st.vals.subrange(0, n) =~= st.vals);
        },
        Op::Array(m) => {
            let vs = st.vals.subrange(n - m, n);
            lemma_vals_all(vs, p);
            lemma_vals_tail(st.vals, m as int, Val::Array(vs), p);
        },
        Op::Inline(ks) => {
            let m = ks@.len() as int;
            let vs = st.vals.subrange(n - m, n);
            let keys = key_views(names, ks@);
            lemma_keyvals_all(keys, vs, p);
            lemma_vals_tail(st.vals, m, Val::InlineTable(pairs(keys, vs)), p);
            if op_all(op, names, p) {
                assert forall|i: int| 0 <= i < keys.len() implies key_all(#[trigger] keys[i], p) by {
                    let _ = ks@[i];
                }
            }
            if forall|i: int| 0 <= i < keys.len() ==> key_all(#[trigger] keys[i], p) {
                assert forall|i: int| 0 <= i < ks@.len() implies key_all(key_view(names, #[trigger] ks@[i]), p) by {
                    assert(keys[i] == key_view(names, ks@[i]));
                }
            }
        },
        Op::KeyVal(k) => {
            let e = Expression::KeyVal(KeyVal { key: key_view(names, k), val: st.vals[0] });
            lemma_lines_all(st.lines, e, p);
        },
        Op::Blank => lemma_lines_all(st.lines, Expression::Blank, p),
        Op::Table(k) => lemma_lines_all(st.lines, Expression::Table(key_view(names, k)), p),
        Op::ArrayTable(k) => lemma_lines_all(st.lines, Expression::ArrayTable(key_view(names, k)), p),
    }
}

proof fn lemma_run_all(ops: Seq<Op>, names: Seq<Vec<u32>>, n: int, p: spec_fn(Scalar) -> bool)
    requires
        0 <= n <= ops.len(),
        run(ops, names, n) is Some,
    ensures
        state_all(run(ops, names, n)->Some_0, p) <==> forall|i: int| 0 <= i < n ==> op_all(#[trigger] ops[i], names, p),
    decreases n,
{
    if n > 0 {
        lemma_run_all(ops, names, n - 1, p);
        lemma_step_all(run(ops, names, n - 1)->Some_0, ops[n - 1], names, p);
    }
}

// --- The two rules --------------------------------------------------------------------------------

/// The string's code points are Unicode scalar values.
spec fn escape(x: Scalar) -> bool {
    match x {
        Scalar::String(c) => forall|i: int| 0 <= i < c.len() ==> scalar_value(#[trigger] c[i]),
        _ => true,
    }
}

spec fn exists_(x: Scalar) -> bool {
    match x {
        Scalar::DateTime(d) => date_time_exists(d),
        _ => true,
    }
}

proof fn lemma_document_same(es: Seq<Expression>)
    ensures
        escapes_ok(es) == document_all(es, |x: Scalar| escape(x)),
        date_times_ok(es) == document_all(es, |x: Scalar| exists_(x)),
{
    let p = |x: Scalar|
        match x {
            Scalar::String(c) => forall|i: int| 0 <= i < c.len() ==> scalar_value(#[trigger] c[i]),
            _ => true,
        };
    let q = |x: Scalar|
        match x {
            Scalar::DateTime(d) => date_time_exists(d),
            _ => true,
        };
    assert(p =~= |x: Scalar| escape(x));
    assert(q =~= |x: Scalar| exists_(x));
    assert(escapes_ok(es) == document_all(es, p));
    assert(date_times_ok(es) == document_all(es, q));
}

/// Whether every code point is a Unicode scalar value.
fn characters(c: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == escape(Scalar::String(c@)),
        r.1@ <= c@.len() + 1,
{
    let mut i: usize = 0;
    while i < c.len()
        invariant
            i <= c@.len(),
            forall|j: int| 0 <= j < i ==> scalar_value(#[trigger] c@[j]),
        decreases c@.len() - i,
    {
        let x = c[i];
        if !(x <= 0xD7FF || (0xE000 <= x && x <= 0x10FFFF)) {
            proof {
                assert(!scalar_value(c@[i as int]));
                let t = Scalar::String(c@);
                assert(escape(t) ==> scalar_value(t->String_0[i as int]));
            }
            return (false, Ghost((i + 1) as nat));
        }
        i += 1;
    }
    (true, Ghost(i as nat))
}

/// Whether every name of the key is characters.
fn key_characters(k: &KeyX, names: &[Vec<u32>]) -> (r: (bool, Ghost<nat>))
    requires
        key_ok(*k, names@.len() as int),
    ensures
        r.0 == key_all(key_view(names@, *k), |x: Scalar| escape(x)),
        r.1@ <= 2 * weight(names@, k.start as int, k.end as int) + 1,
{
    let ghost p = |x: Scalar| escape(x);
    let ghost key = key_view(names@, *k);
    let mut i = k.start;
    let ghost mut cost: nat = 0;
    while i < k.end
        invariant
            key_ok(*k, names@.len() as int),
            key == key_view(names@, *k),
            p == (|x: Scalar| escape(x)),
            k.start <= i <= k.end,
            forall|j: int| 0 <= j < i - k.start ==> p(Scalar::String(#[trigger] key[j])),
            cost <= 2 * weight(names@, k.start as int, i as int),
        decreases k.end - i,
    {
        let (ok, Ghost(c)) = characters(&names[i]);
        assert(key[i - k.start] == names@[i as int]@);
        proof {
            cost = cost + c + 1;
            lemma_weight_split(names@, k.start as int, i + 1, k.end as int);
        }
        if !ok {
            assert(!p(Scalar::String(key[i - k.start])));
            return (false, Ghost(cost));
        }
        i += 1;
    }
    (true, Ghost(cost))
}

/// Whether every name of every key is characters.
fn keys_characters(ks: &[KeyX], names: &[Vec<u32>]) -> (r: (bool, Ghost<nat>))
    requires
        forall|i: int| 0 <= i < ks@.len() ==> key_ok(#[trigger] ks@[i], names@.len() as int),
    ensures
        r.0 <==> forall|i: int| 0 <= i < ks@.len() ==> key_all(key_view(names@, #[trigger] ks@[i]), |x: Scalar| escape(x)),
        r.1@ <= 2 * ks@.len() + 2 * keys_weight(ks@, names@),
{
    let ghost p = |x: Scalar| escape(x);
    let mut j: usize = 0;
    let ghost mut cost: nat = 0;
    proof {
        assert(ks@.subrange(0, 0) =~= Seq::empty());
        assert(ks@.subrange(0, ks@.len() as int) =~= ks@);
    }
    while j < ks.len()
        invariant
            forall|i: int| 0 <= i < ks@.len() ==> key_ok(#[trigger] ks@[i], names@.len() as int),
            p == (|x: Scalar| escape(x)),
            j <= ks@.len(),
            forall|i: int| 0 <= i < j ==> key_all(key_view(names@, #[trigger] ks@[i]), p),
            cost <= 2 * j + 2 * keys_weight(ks@.subrange(0, j as int), names@),
        decreases ks@.len() - j,
    {
        let (ok, Ghost(c)) = key_characters(&ks[j], names);
        proof {
            assert(ks@.subrange(0, j + 1) =~= ks@.subrange(0, j as int).push(ks@[j as int]));
            lemma_keys_weight_push(ks@.subrange(0, j as int), ks@[j as int], names@);
            lemma_keys_weight_part(ks@, j + 1, names@);
            cost = cost + c + 1;
        }
        if !ok {
            assert(!key_all(key_view(names@, ks@[j as int]), p));
            return (false, Ghost(cost));
        }
        j += 1;
    }
    (true, Ghost(cost))
}

/// Whether every code point of every string and key is a Unicode scalar value.
pub fn escapes(ops: &[Op], names: &[Vec<u32>], Ghost(lines): Ghost<Seq<Expression>>) -> (r: (bool, Ghost<nat>))
    requires
        ops_ok(ops@, names@.len() as int),
        run(ops@, names@, ops@.len() as int) == Some(State { vals: Seq::empty(), lines }),
    ensures
        r.0 == escapes_ok(lines),
        r.1@ <= 4 * size(ops@, 0, ops@.len() as int) + 2 * used(ops@, names@, ops@.len() as int) + 1,
{
    let ghost p = |x: Scalar| escape(x);
    proof {
        lemma_run_all(ops@, names@, ops@.len() as int, p);
        lemma_document_same(lines);
    }
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    while i < ops.len()
        invariant
            ops_ok(ops@, names@.len() as int),
            p == (|x: Scalar| escape(x)),
            i <= ops@.len(),
            escapes_ok(lines) <==> forall|j: int| 0 <= j < ops@.len() ==> op_all(#[trigger] ops@[j], names@, p),
            forall|j: int| 0 <= j < i ==> op_all(#[trigger] ops@[j], names@, p),
            cost <= 4 * size(ops@, 0, i as int) + 2 * used(ops@, names@, i as int),
        decreases ops@.len() - i,
    {
        let ghost op = ops@[i as int];
        proof {
            lemma_sizes(ops@, names@, i + 1);
            assert(op_ok(op, names@.len() as int));
        }
        let (ok, Ghost(c)) = match &ops[i] {
            Op::Scalar(ScalarX::String(c)) => characters(c),
            Op::Inline(ks) => keys_characters(ks, names),
            Op::KeyVal(k) => key_characters(k, names),
            Op::Table(k) => key_characters(k, names),
            Op::ArrayTable(k) => key_characters(k, names),
            _ => (true, Ghost(0)),
        };
        assert(ok == op_all(op, names@, p));
        proof {
            cost = cost + c + 1;
        }
        if !ok {
            return (false, Ghost(cost));
        }
        i += 1;
    }
    (true, Ghost(cost))
}

#[allow(clippy::manual_is_multiple_of)]
fn date_ok(d: &DateX) -> (r: bool)
    ensures
        r == date_exists(date_view(*d)),
{
    let y = d.year;
    let days: u8 = if d.month == 2 {
        if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) {
            29
        } else {
            28
        }
    } else if d.month == 4 || d.month == 6 || d.month == 9 || d.month == 11 {
        30
    } else {
        31
    };
    1 <= d.month && d.month <= 12 && 1 <= d.day && d.day <= days
}

fn time_ok(t: &TimeX) -> (r: bool)
    ensures
        r == time_exists(time_view(*t)),
{
    t.hour <= 23 && t.minute <= 59 && t.second <= 60
}

fn offset_ok(o: &OffsetX) -> (r: bool)
    ensures
        r == offset_exists(offset_view(*o)),
{
    match o {
        OffsetX::Z => true,
        OffsetX::Number { hour, minute, .. } => *hour <= 23 && *minute <= 59,
    }
}

fn date_time_ok(d: &DateTimeX) -> (r: bool)
    ensures
        r == exists_(scalar_view(ScalarX::DateTime(*d))),
{
    match d {
        DateTimeX::Offset(d, t, o) => date_ok(d) && time_ok(t) && offset_ok(o),
        DateTimeX::Local(d, t) => date_ok(d) && time_ok(t),
        DateTimeX::Date(d) => date_ok(d),
        DateTimeX::Time(t) => time_ok(t),
    }
}

/// Whether every date, time and offset exists.
pub fn date_times(ops: &[Op], Ghost(names): Ghost<Seq<Vec<u32>>>, Ghost(lines): Ghost<Seq<Expression>>) -> (r: (bool, Ghost<nat>))
    requires
        run(ops@, names, ops@.len() as int) == Some(State { vals: Seq::empty(), lines }),
    ensures
        r.0 == date_times_ok(lines),
        r.1@ <= size(ops@, 0, ops@.len() as int) + 1,
{
    let ghost p = |x: Scalar| exists_(x);
    proof {
        lemma_run_all(ops@, names, ops@.len() as int, p);
        lemma_document_same(lines);
    }
    let mut i: usize = 0;
    while i < ops.len()
        invariant
            p == (|x: Scalar| exists_(x)),
            i <= ops@.len(),
            date_times_ok(lines) <==> forall|j: int| 0 <= j < ops@.len() ==> op_all(#[trigger] ops@[j], names, p),
            forall|j: int| 0 <= j < i ==> op_all(#[trigger] ops@[j], names, p),
            i <= size(ops@, 0, i as int),
        decreases ops@.len() - i,
    {
        let ghost op = ops@[i as int];
        proof {
            lemma_sizes(ops@, names, i as int);
        }
        let ok = match &ops[i] {
            Op::Scalar(ScalarX::DateTime(d)) => date_time_ok(d),
            _ => true,
        };
        assert(ok == op_all(op, names, p));
        if !ok {
            return (false, Ghost((i + 1) as nat));
        }
        i += 1;
    }
    (true, Ghost(i as nat))
}

} // verus!
