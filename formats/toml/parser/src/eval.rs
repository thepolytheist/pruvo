//! The value of a document from the steps that write it, or the rule that its first line to break one
//! breaks.
//!
//! One loop goes over the steps, with the values not yet in anything on a stack. An inline table is
//! read as it closes, in tables of its own, so one that breaks the rule is found before the line it is
//! on ends. That is still the first line to break a rule: every line before it is done.

#[cfg(verus_only)]
use crate::arena::*;
use crate::build::build;
use crate::insert::{add_key, header};
use crate::key::KeyX;
#[cfg(verus_only)]
use crate::key::{key_ok, key_view, lemma_weight_split, weight};
#[cfg(verus_only)]
use crate::names::ranked;
use crate::ops::Op;
#[cfg(verus_only)]
use crate::ops::*;
use crate::result::ValueX;
#[cfg(verus_only)]
use crate::result::scalar_view;
use crate::store::*;
#[cfg(verus_only)]
use crate::theorems::lg;
use crate::values::array_of;
use pruvo_toml_spec::document::{Expression, Val};
#[cfg(verus_only)]
use pruvo_toml_spec::document::{Key, KeyVal};
use pruvo_toml_spec::rules::Rule;
#[cfg(verus_only)]
use pruvo_toml_spec::table;
use pruvo_toml_spec::table::{Origin, Value};
#[cfg(verus_only)]
use pruvo_toml_spec::table::{
    Table, add_key_at, add_keyvals, depth, document_value, empty, table_value, val_value,
    vals_values,
};
use vstd::prelude::*;

verus! {

// --- Values that have none ------------------------------------------------------------------------

/// The values of `vs`, if each has one.
proof fn lemma_vals_values(vs: Seq<Val>, ws: Seq<Value>)
    requires
        vs.len() == ws.len(),
        forall|i: int| 0 <= i < vs.len() ==> val_value(#[trigger] vs[i]) == Some(ws[i]),
    ensures
        vals_values(vs) == Some(ws),
    decreases vs.len(),
{
    if vs.len() > 0 {
        assert(val_value(vs[0]) == Some(ws[0]));
        assert forall|i: int| 0 <= i < vs.len() - 1 implies val_value(#[trigger] vs.drop_first()[i]) == Some(ws.drop_first()[i]) by {
            assert(vs.drop_first()[i] == vs[i + 1]);
        }
        lemma_vals_values(vs.drop_first(), ws.drop_first());
        assert(seq![ws[0]] + ws.drop_first() =~= ws);
    } else {
        assert(ws =~= Seq::empty());
    }
}

proof fn lemma_vals_bad(vs: Seq<Val>, i: int)
    requires
        0 <= i < vs.len(),
        val_value(vs[i]) is None,
    ensures
        vals_values(vs) is None,
    decreases vs.len(),
{
    if i > 0 {
        assert(vs.drop_first()[i - 1] == vs[i]);
        lemma_vals_bad(vs.drop_first(), i - 1);
    }
}

proof fn lemma_keyvals_bad(t: Table, kvs: Seq<KeyVal>, i: int)
    requires
        0 <= i < kvs.len(),
        val_value(kvs[i].val) is None,
    ensures
        add_keyvals(t, kvs) is None,
    decreases kvs.len(),
{
    if i > 0 {
        assert(kvs.drop_first()[i - 1] == kvs[i]);
        if let Some(x) = val_value(kvs[0].val) {
            if let Some(u) = table::add_key(t, kvs[0].key, x) {
                lemma_keyvals_bad(u, kvs.drop_first(), i - 1);
            }
        }
    }
}

/// One of the values has none.
spec fn bad(vs: Seq<Val>) -> bool {
    exists|i: int| 0 <= i < vs.len() && val_value(#[trigger] vs[i]) is None
}

/// A value that has none stays on the stack, in something that has none, until its line ends.
proof fn lemma_bad_step(st: State, op: Op, names: Seq<Vec<u32>>)
    requires
        bad(st.vals),
        step(st, op, names) is Some,
    ensures
        ({
            let st2 = step(st, op, names)->Some_0;
            if op is KeyVal {
                &&& st2.lines.len() == st.lines.len() + 1
                &&& st2.lines.last() is KeyVal
                &&& val_value(st2.lines.last()->KeyVal_0.val) is None
            } else {
                bad(st2.vals) && st2.lines == st.lines
            }
        }),
{
    let n = st.vals.len() as int;
    let i = choose|i: int| 0 <= i < st.vals.len() && val_value(#[trigger] st.vals[i]) is None;
    let st2 = step(st, op, names)->Some_0;
    match op {
        Op::Scalar(_) => {
            assert(st2.vals[i] == st.vals[i]);
        },
        Op::Array(m) => if i < n - m {
            assert(st2.vals[i] == st.vals[i]);
        } else {
            let vs = st.vals.subrange(n - m, n);
            assert(vs[i - (n - m)] == st.vals[i]);
            lemma_vals_bad(vs, i - (n - m));
            assert(val_value(st2.vals[n - m]) is None);
        },
        Op::Inline(ks) => {
            let m = ks@.len() as int;
            if i < n - m {
                assert(st2.vals[i] == st.vals[i]);
            } else {
                let kvs = pairs(key_views(names, ks@), st.vals.subrange(n - m, n));
                assert(kvs[i - (n - m)].val == st.vals[i]);
                lemma_keyvals_bad(empty(Origin::Defined), kvs, i - (n - m));
                assert(val_value(st2.vals[n - m]) is None);
            }
        },
        _ => {},
    }
}

/// The lines written so far are the first of all the lines.
proof fn lemma_lines(ops: Seq<Op>, names: Seq<Vec<u32>>, p: int, n: int)
    requires
        0 <= p <= n,
        run(ops, names, n) is Some,
    ensures
        run(ops, names, p) is Some,
        ({
            let a = run(ops, names, p)->Some_0.lines;
            let b = run(ops, names, n)->Some_0.lines;
            a.len() <= b.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i]
        }),
    decreases n - p,
{
    if p < n {
        lemma_lines(ops, names, p, n - 1);
    }
}

/// The line that a value that has none is on ends, and is the next one.
proof fn lemma_bad(ops: Seq<Op>, names: Seq<Vec<u32>>, p: int, n: int)
    requires
        0 <= p <= n,
        run(ops, names, n) is Some,
        run(ops, names, n)->Some_0.vals.len() == 0,
        run(ops, names, p) is Some,
        bad(run(ops, names, p)->Some_0.vals),
    ensures
        ({
            let l = run(ops, names, p)->Some_0.lines.len() as int;
            let lines = run(ops, names, n)->Some_0.lines;
            &&& l < lines.len()
            &&& lines[l] is KeyVal
            &&& val_value(lines[l]->KeyVal_0.val) is None
        }),
    decreases n - p,
{
    if p < n {
        lemma_lines(ops, names, p + 1, n);
        let st = run(ops, names, p)->Some_0;
        lemma_bad_step(st, ops[p], names);
        if !(ops[p] is KeyVal) {
            lemma_bad(ops, names, p + 1, n);
        }
    }
}

// --- Reading --------------------------------------------------------------------------------------

/// Each cell holds the value of what is on the stack.
spec fn cells_ok(cells: Seq<Cell>, vals: Seq<Val>, ws: Seq<Value>, max: nat) -> bool {
    &&& cells.len() == vals.len()
    &&& ws.len() == vals.len()
    &&& forall|i: int| 0 <= i < vals.len() ==> val_value(#[trigger] vals[i]) == Some(ws[i])
    &&& forall|i: int| 0 <= i < vals.len() ==> cell_ok(#[trigger] cells[i], ws[i], max)
}

proof fn lemma_cells_push(cells: Seq<Cell>, vals: Seq<Val>, ws: Seq<Value>, max: nat, c: Cell, v: Val, w: Value)
    requires
        cells_ok(cells, vals, ws, max),
        val_value(v) == Some(w),
        cell_ok(c, w, max),
    ensures
        cells_ok(cells.push(c), vals.push(v), ws.push(w), max),
{
}

proof fn lemma_cells_split(cells: Seq<Cell>, vals: Seq<Val>, ws: Seq<Value>, max: nat, m: int)
    requires
        cells_ok(cells, vals, ws, max),
        0 <= m <= vals.len(),
    ensures
        cells_ok(cells.subrange(0, m), vals.subrange(0, m), ws.subrange(0, m), max),
        cells_ok(
            cells.subrange(m, cells.len() as int),
            vals.subrange(m, vals.len() as int),
            ws.subrange(m, ws.len() as int),
            max,
        ),
{
}

/// The value of an inline table with the keys `ks` and the values in `cells`, if it keeps the table
/// rule.
fn inline_cell(
    ks: &[KeyX],
    cells: Vec<Cell>,
    names: &[Vec<u32>],
    ranks: &[usize],
    max: usize,
    Ghost(vals): Ghost<Seq<Val>>,
    Ghost(ws): Ghost<Seq<Value>>,
) -> (r: (Option<Cell>, Ghost<nat>))
    requires
        ranked(names@, ranks@),
        ks@.len() == vals.len(),
        cells_ok(cells@, vals, ws, max as nat),
        forall|i: int| 0 <= i < ks@.len() ==> key_ok(#[trigger] ks@[i], names@.len() as int),
    ensures
        ({
            let v = val_value(Val::InlineTable(pairs(key_views(names@, ks@), vals)));
            match r.0 {
                Some(c) => v is Some && cell_ok(c, v->Some_0, max as nat),
                None => v is None,
            }
        }),
        r.1@ <= 2 * ks@.len() + keys_weight(ks@, names@) * (lg(names@.len()) + 60) + 30,
{
    let ghost ns = names@;
    let ghost kvs = pairs(key_views(ns, ks@), vals);
    let ghost g = lg(ns.len()) + 60;
    let ghost new_table = empty(Origin::Defined);
    let mut cells = cells;
    let ghost cells0 = cells@;
    let mut st = new(Origin::Defined, Ghost(ns), Ghost(ranks@), Ghost(max as nat));
    let mut i: usize = 0;
    let ghost mut cost: nat = 1;
    proof {
        assert(kvs.subrange(0, kvs.len() as int) =~= kvs);
        assert(ks@.subrange(0, 0) =~= Seq::empty());
    }
    while i < ks.len()
        invariant
            ns == names@,
            ranked(ns, ranks@),
            ks@.len() == vals.len(),
            kvs == pairs(key_views(ns, ks@), vals),
            forall|i: int| 0 <= i < ks@.len() ==> key_ok(#[trigger] ks@[i], ns.len() as int),
            cells_ok(cells0, vals, ws, max as nat),
            cells@.len() == cells0.len(),
            forall|j: int| i <= j < cells0.len() ==> #[trigger] cells@[j] == cells0[j],
            i <= ks@.len(),
            new_table == empty(Origin::Defined),
            store_ok(st, ns, ranks@, max as nat),
            leads(st, ns, Seq::empty(), 0),
            add_keyvals(new_table, kvs) == add_keyvals(root(st, ns), kvs.subrange(i as int, kvs.len() as int)),
            g == lg(ns.len()) + 60,
            store_size(st, ns) <= 3 + 7 * keys_weight(ks@.subrange(0, i as int), ns),
            cost + 56 * keys_weight(ks@.subrange(0, i as int), ns) <= 2 * i + keys_weight(ks@.subrange(0, i as int), ns) * g + 1,
        decreases ks@.len() - i,
    {
        let ghost rest = kvs.subrange(i as int, kvs.len() as int);
        let ghost k = ks@[i as int];
        let ghost w = weight(ns, k.start as int, k.end as int);
        let ghost before = keys_weight(ks@.subrange(0, i as int), ns);
        proof {
            assert(rest.drop_first() =~= kvs.subrange(i + 1, kvs.len() as int));
            assert(rest[0] == kvs[i as int]);
            assert(val_value(vals[i as int]) == Some(ws[i as int]));
            assert(cell_ok(cells0[i as int], ws[i as int], max as nat));
            assert(ks@.subrange(0, i + 1) =~= ks@.subrange(0, i as int).push(k));
            lemma_keys_weight_push(ks@.subrange(0, i as int), k, ns);
            lemma_weight_split(ns, k.start as int, k.start as int, k.end as int);
            assert((k.end - k.start) * (g - 56) <= w * (g - 56)) by (nonlinear_arith)
                requires
                    k.end - k.start <= w,
                    56 <= g,
            ;
            assert(before * g + w * (g - 56) + 56 * w == (before + w) * g) by (nonlinear_arith);
            lemma_keys_weight_part(ks@, i + 1, ns);
            assert((before + w) * g <= keys_weight(ks@, ns) * g) by (nonlinear_arith)
                requires
                    before + w <= keys_weight(ks@, ns),
            ;
        }
        let mut c = Cell::Deep;
        cells.set_and_swap(i, &mut c);
        let (ok, Ghost(c1)) = add_key(
            &mut st,
            Ghost(ns),
            ranks,
            0,
            ks[i],
            c,
            Ghost(ws[i as int]),
            Ghost(Seq::empty()),
            Ghost(max as nat),
        );
        if !ok {
            return (None, Ghost(cost + c1 + 1));
        }
        proof {
            cost = cost + c1 + 2;
        }
        i += 1;
    }
    proof {
        assert(kvs.subrange(i as int, kvs.len() as int) =~= Seq::empty());
        assert(ks@.subrange(0, i as int) =~= ks@);
    }
    let (r, Ghost(c1)) = build(st, names, max, Ghost(ranks@));
    (Some(r), Ghost(cost + c1))
}

/// What the lines say.
pub enum Read {
    Bad(Rule),
    Value(Cell),
}

/// What is left of the lines, one line later.
proof fn lemma_next_line(ops: Seq<Op>, names: Seq<Vec<u32>>, p: int, lines: Seq<Expression>, e: Expression)
    requires
        0 <= p < ops.len(),
        run(ops, names, ops.len() as int) is Some,
        run(ops, names, ops.len() as int)->Some_0.lines == lines,
        run(ops, names, p) is Some,
        run(ops, names, p + 1) is Some,
        run(ops, names, p + 1)->Some_0.lines == run(ops, names, p)->Some_0.lines.push(e),
    ensures
        ({
            let l = run(ops, names, p)->Some_0.lines.len() as int;
            let rest = lines.subrange(l, lines.len() as int);
            &&& l < lines.len()
            &&& rest.len() > 0
            &&& rest[0] == e
            &&& rest.drop_first() == lines.subrange(l + 1, lines.len() as int)
        }),
{
    lemma_lines(ops, names, p + 1, ops.len() as int);
    let a = run(ops, names, p + 1)->Some_0.lines;
    let l = run(ops, names, p)->Some_0.lines.len() as int;
    assert(a[l] == e);
    assert(lines[l] == a[l]);
    assert(lines.subrange(l, lines.len() as int).drop_first() =~= lines.subrange(l + 1, lines.len() as int));
}

/// The value of the document that the steps write.
#[verifier::rlimit(60)]
pub fn eval(steps: Vec<Op>, names: &[Vec<u32>], ranks: &[usize], max: usize, Ghost(lines): Ghost<Seq<Expression>>) -> (r: (
    Read,
    Ghost<nat>,
))
    requires
        ranked(names@, ranks@),
        ops_ok(steps@, names@.len() as int),
        run(steps@, names@, steps@.len() as int) == Some(State { vals: Seq::empty(), lines }),
    ensures
        match r.0 {
            Read::Bad(rule) => document_value(lines) == Err::<Value, Rule>(rule),
            Read::Value(c) => document_value(lines) is Ok && cell_ok(c, document_value(lines)->Ok_0, max as nat),
        },
        r.1@ <= 40 * size(steps@, 0, steps@.len() as int) + used(steps@, names@, steps@.len() as int) * (lg(names@.len()) + 116) + 30,
{
    let ghost ns = names@;
    let ghost all = steps@;
    let ghost n = all.len() as int;
    let ghost g = lg(ns.len()) + 116;
    let mut ops = steps;
    let mut st = new(Origin::Defined, Ghost(ns), Ghost(ranks@), Ghost(max as nat));
    let mut cur: usize = 0;
    let mut cells: Vec<Cell> = Vec::new();
    let mut p: usize = 0;
    let ghost mut at: Key = Seq::empty();
    let ghost mut ws: Seq<Value> = Seq::empty();
    let ghost mut cost: nat = 1;
    assert(lines.subrange(0, lines.len() as int) =~= lines);
    while p < ops.len()
        invariant
            ns == names@,
            ranked(ns, ranks@),
            all == steps@,
            n == all.len(),
            ops_ok(all, ns.len() as int),
            run(all, ns, n) == Some(State { vals: Seq::empty(), lines }),
            ops@.len() == n,
            forall|j: int| p <= j < n ==> #[trigger] ops@[j] == all[j],
            p <= n,
            store_ok(st, ns, ranks@, max as nat),
            leads(st, ns, at, cur as int),
            run(all, ns, p as int) is Some,
            cells_ok(cells@, run(all, ns, p as int)->Some_0.vals, ws, max as nat),
            document_value(lines) == table::read(
                root(st, ns),
                at,
                lines.subrange(run(all, ns, p as int)->Some_0.lines.len() as int, lines.len() as int),
            ),
            g == lg(ns.len()) + 116,
            store_size(st, ns) <= 3 + 7 * used(all, ns, p as int),
            cost + 56 * used(all, ns, p as int) <= 40 * size(all, 0, p as int) + used(all, ns, p as int) * g + 1,
        decreases n - p,
    {
        let ghost s1 = run(all, ns, p as int)->Some_0;
        let ghost vals = s1.vals;
        let ghost l = s1.lines.len() as int;
        let ghost u0 = used(all, ns, p as int);
        let ghost w = op_weight(all[p as int], ns);
        proof {
            lemma_lines(all, ns, p as int, n);
            lemma_lines(all, ns, p + 1, n);
            lemma_sizes(all, ns, p + 1);
            assert(op_ok(all[p as int], ns.len() as int));
            assert(u0 * g + w * (g - 56) + 56 * w == (u0 + w) * g) by (nonlinear_arith);
            assert(w * (g - 56) + 56 * w == w * g) by (nonlinear_arith);
            assert((u0 + w) * g <= used(all, ns, n) * g) by (nonlinear_arith)
                requires
                    u0 + w <= used(all, ns, n),
            ;
        }
        let ghost s2 = run(all, ns, p + 1)->Some_0;
        assert(step(s1, all[p as int], ns) == Some(s2));
        let mut op = Op::Blank;
        ops.set_and_swap(p, &mut op);
        assert(op == all[p as int]);
        match op {
            Op::Scalar(x) => {
                let c = Cell::Good(ValueX::Scalar(x), 0);
                proof {
                    lemma_cells_push(cells@, vals, ws, max as nat, c, Val::Scalar(scalar_view(x)), Value::Scalar(scalar_view(x)));
                    ws = ws.push(Value::Scalar(scalar_view(x)));
                    cost = cost + 2;
                }
                cells.push(c);
            },
            Op::Array(m) => {
                let k = cells.len() - m;
                proof {
                    lemma_cells_split(cells@, vals, ws, max as nat, k as int);
                    lemma_vals_values(vals.subrange(k as int, vals.len() as int), ws.subrange(k as int, ws.len() as int));
                }
                let tail = cells.split_off(k);
                let ghost vs = ws.subrange(k as int, ws.len() as int);
                let (c, Ghost(c1)) = array_of(tail, max, Ghost(vs));
                proof {
                    let v = Val::Array(vals.subrange(k as int, vals.len() as int));
                    lemma_cells_push(cells@, vals.subrange(0, k as int), ws.subrange(0, k as int), max as nat, c, v, Value::Array(vs));
                    ws = ws.subrange(0, k as int).push(Value::Array(vs));
                    cost = cost + c1 + m as nat + 2;
                }
                cells.push(c);
            },
            Op::Inline(ks) => {
                let m = ks.len();
                let k = cells.len() - m;
                proof {
                    lemma_cells_split(cells@, vals, ws, max as nat, k as int);
                }
                let tail = cells.split_off(k);
                let ghost vt = vals.subrange(k as int, vals.len() as int);
                let (r, Ghost(c1)) = inline_cell(&ks, tail, names, ranks, max, Ghost(vt), Ghost(ws.subrange(k as int, ws.len() as int)));
                let ghost v = Val::InlineTable(pairs(key_views(ns, ks@), vt));
                match r {
                    None => {
                        proof {
                            assert(s2.vals[k as int] == v);
                            assert(bad(s2.vals));
                            lemma_bad(all, ns, p + 1, n);
                        }
                        return (Read::Bad(Rule::Key), Ghost(cost + c1 + m as nat + 1));
                    },
                    Some(c) => {
                        proof {
                            let x = val_value(v)->Some_0;
                            lemma_cells_push(cells@, vals.subrange(0, k as int), ws.subrange(0, k as int), max as nat, c, v, x);
                            ws = ws.subrange(0, k as int).push(x);
                            cost = cost + c1 + m as nat + 2;
                        }
                        cells.push(c);
                    },
                }
            },
            Op::Blank => {
                proof {
                    lemma_next_line(all, ns, p as int, lines, Expression::Blank);
                    cost = cost + 1;
                }
            },
            Op::KeyVal(k) => {
                let ghost v = vals[0];
                let ghost x = ws[0];
                proof {
                    lemma_next_line(all, ns, p as int, lines, Expression::KeyVal(KeyVal { key: key_view(ns, k), val: v }));
                    assert(val_value(vals[0]) == Some(ws[0]));
                    assert(cell_ok(cells@[0], ws[0], max as nat));
                    lemma_parts(ns, k, lg(ns.len()));
                }
                let c = match cells.pop() {
                    Some(c) => c,
                    None => Cell::Deep,
                };
                let (ok, Ghost(c1)) = add_key(&mut st, Ghost(ns), ranks, cur, k, c, Ghost(x), Ghost(at), Ghost(max as nat));
                if !ok {
                    return (Read::Bad(Rule::Key), Ghost(cost + c1 + 1));
                }
                proof {
                    ws = Seq::empty();
                    cost = cost + c1 + 2;
                }
            },
            Op::Table(k) => {
                proof {
                    lemma_next_line(all, ns, p as int, lines, Expression::Table(key_view(ns, k)));
                    lemma_parts(ns, k, lg(ns.len()));
                }
                let (r, Ghost(c1)) = header(&mut st, Ghost(ns), ranks, k, false, Ghost(max as nat));
                match r {
                    None => {
                        return (Read::Bad(Rule::Table), Ghost(cost + c1 + 1));
                    },
                    Some(x) => {
                        cur = x;
                    },
                }
                proof {
                    at = key_view(ns, k);
                    cost = cost + c1 + 1;
                }
            },
            Op::ArrayTable(k) => {
                proof {
                    lemma_next_line(all, ns, p as int, lines, Expression::ArrayTable(key_view(ns, k)));
                    lemma_parts(ns, k, lg(ns.len()));
                }
                let (r, Ghost(c1)) = header(&mut st, Ghost(ns), ranks, k, true, Ghost(max as nat));
                match r {
                    None => {
                        return (Read::Bad(Rule::Table), Ghost(cost + c1 + 1));
                    },
                    Some(x) => {
                        cur = x;
                    },
                }
                proof {
                    at = key_view(ns, k);
                    cost = cost + c1 + 1;
                }
            },
        }
        p += 1;
    }
    assert(lines.subrange(lines.len() as int, lines.len() as int) =~= Seq::empty());
    let (c, Ghost(c1)) = build(st, names, max, Ghost(ranks@));
    (Read::Value(c), Ghost(cost + c1))
}

/// A key has no more names than there is in them, so adding it costs no more than that.
proof fn lemma_parts(ns: Seq<Vec<u32>>, k: KeyX, l: nat)
    requires
        key_ok(k, ns.len() as int),
    ensures
        (k.end - k.start) * (l + 4) <= weight(ns, k.start as int, k.end as int) * (l + 60),
{
    let w = weight(ns, k.start as int, k.end as int);
    lemma_weight_split(ns, k.start as int, k.start as int, k.end as int);
    assert((k.end - k.start) * (l + 4) <= w * (l + 60)) by (nonlinear_arith)
        requires
            0 <= k.end - k.start <= w,
    ;
}

} // verus!
