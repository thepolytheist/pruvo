//! The table rule: [`add_key`] for `key = value` and [`header`] for `[key]` and `[[key]]`, proven equal
//! to the spec's `add_key_at` and `header`.

#[cfg(verus_only)]
use crate::arena::*;
use crate::key::KeyX;
#[cfg(verus_only)]
use crate::key::{key_ok, key_view, lemma_weight_split, names_view, weight};
#[cfg(verus_only)]
use crate::moves::*;
use crate::store::*;
#[cfg(verus_only)]
use crate::theorems::lg;
use crate::tree::Place;
use pruvo_toml_spec::document::Key;
#[cfg(verus_only)]
use pruvo_toml_spec::table;
#[cfg(verus_only)]
use pruvo_toml_spec::table::Table;
use pruvo_toml_spec::table::{Origin, Value};
use vstd::prelude::*;

verus! {

/// The names from `j` on: the first, and the rest.
proof fn lemma_names(names: Seq<Vec<u32>>, j: int, e: int)
    requires
        0 <= j < e <= names.len(),
    ensures
        ({
            let key = names_view(names, j, e);
            &&& key.len() == e - j
            &&& key[0] == names[j]@
            &&& key.drop_first() == names_view(names, j + 1, e)
            &&& weight(names, j, e) == names[j]@.len() + 1 + weight(names, j + 1, e)
        }),
{
    assert(names_view(names, j, e).drop_first() =~= names_view(names, j + 1, e));
    lemma_weight_split(names, j, j + 1, e);
    assert(weight(names, j, j) == 0);
    assert(weight(names, j, j + 1) == names[j]@.len() + 1);
}

/// Adds `key = v` to the table at `cur`, which the header `at` leads to, or finds that it may not be
/// there.
#[allow(clippy::too_many_arguments)]
pub fn add_key(
    st: &mut Store,
    Ghost(names): Ghost<Seq<Vec<u32>>>,
    ranks: &[usize],
    cur: usize,
    k: KeyX,
    c: Cell,
    Ghost(v): Ghost<Value>,
    Ghost(at): Ghost<Key>,
    Ghost(max): Ghost<nat>,
) -> (r: (bool, Ghost<nat>))
    requires
        store_ok(*old(st), names, ranks@, max),
        leads(*old(st), names, at, cur as int),
        key_ok(k, names.len() as int),
        cell_ok(c, v, max),
    ensures
        match r.0 {
            true => {
                &&& store_ok(*final(st), names, ranks@, max)
                &&& leads(*final(st), names, at, cur as int)
                &&& table::add_key_at(root(*old(st), names), at, key_view(names, k), v) == Some(root(*final(st), names))
                &&& store_size(*final(st), names) <= store_size(*old(st), names) + 7 * weight(names, k.start as int, k.end as int)
            },
            false => table::add_key_at(root(*old(st), names), at, key_view(names, k), v) is None,
        },
        r.1@ <= (k.end - k.start) * (lg(names.len()) + 4),
{
    let ghost ns = names;
    let ghost goal = table::add_key_at(root(*st, ns), at, key_view(ns, k), v);
    let ghost g = lg(ns.len()) + 4;
    let mut j = k.start;
    let mut x = cur;
    let ghost mut p = at;
    let ghost mut cost: nat = 0;
    let ghost s0 = store_size(*st, ns);
    proof {
        let a = tables_view(ns, st.tables@);
        lemma_path(a, st.up@, 0, at);
        lemma_add_key_at(root(*st, ns), at, key_view(ns, k), v);
        lemma_weight_split(ns, j as int, j as int, k.end as int);
    }
    while j + 1 < k.end
        invariant
            ns == names,
            k.start <= j < k.end <= ns.len(),
            store_ok(*st, ns, ranks@, max),
            leads(*st, ns, at, cur as int),
            leads(*st, ns, p, x as int),
            cur <= x,
            goal == table::add_key_at(root(*old(st), ns), at, key_view(ns, k), v),
            s0 == store_size(*old(st), ns),
            goal == then(root(*st, ns), p, table::add_key(tview(tables_view(ns, st.tables@), x as int), names_view(ns, j as int, k.end as int), v)),
            store_size(*st, ns) + 7 * weight(ns, j as int, k.end as int) <= s0 + 7 * weight(ns, k.start as int, k.end as int),
            g == lg(ns.len()) + 4,
            cost == (j - k.start) * g,
        decreases k.end - j,
    {
        let ghost a = tables_view(ns, st.tables@);
        let ghost up = st.up@;
        let ghost key = names_view(ns, j as int, k.end as int);
        let ghost rest = names_view(ns, j + 1, k.end as int);
        let ghost name = ns[j as int]@;
        let ghost w = tview(a, x as int);
        assert(table_ok(st.tables@[x as int], ns, ranks@, max));
        assert(node_ok(up, x as int, a[x as int]));
        let (place, Ghost(c2)) = look_up(&st.tables[x], Ghost(ns), ranks, j, Ghost(max));
        proof {
            lemma_names(ns, j as int, k.end as int);
            lemma_add_key_down(w, key, v);
            lemma_get(a, up, x as int, name);
            assert((j - k.start) * g + g == (j + 1 - k.start) * g) by (nonlinear_arith);
            assert((j + 1 - k.start) * g <= (k.end - k.start) * g) by (nonlinear_arith)
                requires
                    j + 1 <= k.end,
                    0 <= g,
            ;
        }
        match place {
            Place::At(i) => {
                match st.tables[x].entries[i].item {
                    ItemX::Tab(y) => {
                        if let Origin::Defined = st.tables[y].origin {
                            return (false, Ghost(cost + c2 + 1));
                        }
                        set_origin(st, y, Origin::Dotted, Ghost(ns), Ghost(ranks@), Ghost(max));
                        proof {
                            let b = tables_view(ns, st.tables@);
                            lemma_set_origin(a, up, y as int, Origin::Dotted);
                            let r2 = table::add_key(tview(b, y as int), rest, v);
                            lemma_then_down(a, up, p, x as int, name, r2);
                            lemma_then_change(a, up, b, p.push(name), y as int, r2);
                            lemma_path_kept(a, up, b, 0, at, cur as int);
                            p = p.push(name);
                        }
                        x = y;
                    },
                    _ => {
                        return (false, Ghost(cost + c2 + 1));
                    },
                }
            },
            _ => {
                let n = put_new(st, x, place, j, Origin::Dotted, false, Ghost(ns), ranks, Ghost(max));
                proof {
                    let b = tables_view(ns, st.tables@);
                    lemma_add_table(a, up, x as int, name, Origin::Dotted, false);
                    let r2 = table::add_key(tview(b, n as int), rest, v);
                    lemma_then_change(a, up, b, p, x as int, table::add_key(w, key, v));
                    lemma_then_down(b, st.up@, p, x as int, name, r2);
                    lemma_path_kept(a, up, b, 0, at, cur as int);
                    p = p.push(name);
                }
                x = n;
            },
        }
        proof {
            cost = cost + g;
        }
        j += 1;
    }
    let ghost a = tables_view(ns, st.tables@);
    let ghost up = st.up@;
    let ghost key = names_view(ns, j as int, k.end as int);
    let ghost name = ns[j as int]@;
    let ghost w = tview(a, x as int);
    assert(table_ok(st.tables@[x as int], ns, ranks@, max));
    assert(node_ok(up, x as int, a[x as int]));
    let (place, Ghost(c2)) = look_up(&st.tables[x], Ghost(ns), ranks, j, Ghost(max));
    proof {
        lemma_names(ns, j as int, k.end as int);
        lemma_get(a, up, x as int, name);
        assert((j - k.start) * g + g == (k.end - k.start) * g) by (nonlinear_arith)
            requires
                j + 1 == k.end,
        ;
    }
    match place {
        Place::At(_) => (false, Ghost(cost + c2 + 1)),
        _ => {
            put_value(st, x, place, j, c, Ghost(v), Ghost(ns), ranks, Ghost(max));
            proof {
                let b = tables_view(ns, st.tables@);
                lemma_add_value(a, up, x as int, name, v);
                lemma_then_change(a, up, b, p, x as int, None);
                lemma_path_kept(a, up, b, 0, at, cur as int);
            }
            (true, Ghost(cost + c2 + 2))
        },
    }
}

/// Reads the header `[k]`, or `[[k]]` if `array`, and gives the table it defines, or finds that it may
/// not be there.
pub fn header(st: &mut Store, Ghost(names): Ghost<Seq<Vec<u32>>>, ranks: &[usize], k: KeyX, array: bool, Ghost(max): Ghost<nat>) -> (r: (
    Option<usize>,
    Ghost<nat>,
))
    requires
        store_ok(*old(st), names, ranks@, max),
        key_ok(k, names.len() as int),
    ensures
        match r.0 {
            Some(x) => {
                &&& store_ok(*final(st), names, ranks@, max)
                &&& leads(*final(st), names, key_view(names, k), x as int)
                &&& table::header(root(*old(st), names), key_view(names, k), array) == Some(root(*final(st), names))
                &&& store_size(*final(st), names) <= store_size(*old(st), names) + 7 * weight(names, k.start as int, k.end as int)
            },
            None => table::header(root(*old(st), names), key_view(names, k), array) is None,
        },
        r.1@ <= (k.end - k.start) * (lg(names.len()) + 4),
{
    let ghost ns = names;
    let ghost goal = table::header(root(*st, ns), key_view(ns, k), array);
    let ghost g = lg(ns.len()) + 4;
    let mut j = k.start;
    let mut x: usize = 0;
    let ghost mut p: Key = names_view(ns, j as int, j as int);
    let ghost mut cost: nat = 0;
    let ghost s0 = store_size(*st, ns);
    proof {
        assert(p.len() == 0);
    }
    while j + 1 < k.end
        invariant
            ns == names,
            k.start <= j < k.end <= ns.len(),
            store_ok(*st, ns, ranks@, max),
            p == names_view(ns, k.start as int, j as int),
            goal == table::header(root(*old(st), ns), key_view(ns, k), array),
            s0 == store_size(*old(st), ns),
            leads(*st, ns, p, x as int),
            goal == then(root(*st, ns), p, table::header(tview(tables_view(ns, st.tables@), x as int), names_view(ns, j as int, k.end as int), array)),
            store_size(*st, ns) + 7 * weight(ns, j as int, k.end as int) <= s0 + 7 * weight(ns, k.start as int, k.end as int),
            g == lg(ns.len()) + 4,
            cost == (j - k.start) * g,
        decreases k.end - j,
    {
        let ghost a = tables_view(ns, st.tables@);
        let ghost up = st.up@;
        let ghost key = names_view(ns, j as int, k.end as int);
        let ghost rest = names_view(ns, j + 1, k.end as int);
        let ghost name = ns[j as int]@;
        let ghost w = tview(a, x as int);
        assert(table_ok(st.tables@[x as int], ns, ranks@, max));
        assert(node_ok(up, x as int, a[x as int]));
        let (place, Ghost(c2)) = look_up(&st.tables[x], Ghost(ns), ranks, j, Ghost(max));
        proof {
            lemma_names(ns, j as int, k.end as int);
            lemma_header_down(w, key, array);
            lemma_get(a, up, x as int, name);
            assert((j - k.start) * g + g == (j + 1 - k.start) * g) by (nonlinear_arith);
            assert((j + 1 - k.start) * g <= (k.end - k.start) * g) by (nonlinear_arith)
                requires
                    j + 1 <= k.end,
                    0 <= g,
            ;
            assert(p.push(name) =~= names_view(ns, k.start as int, j + 1));
        }
        match place {
            Place::At(i) => {
                let y = match &st.tables[x].entries[i].item {
                    ItemX::Value(_, _) => {
                        return (None, Ghost(cost + c2 + 1));
                    },
                    ItemX::Tab(y) => *y,
                    ItemX::Tabs(ys) => ys[ys.len() - 1],
                };
                proof {
                    lemma_then_down(a, up, p, x as int, name, table::header(tview(a, y as int), rest, array));
                    p = p.push(name);
                }
                x = y;
            },
            _ => {
                let n = put_new(st, x, place, j, Origin::Implied, false, Ghost(ns), ranks, Ghost(max));
                proof {
                    let b = tables_view(ns, st.tables@);
                    lemma_add_table(a, up, x as int, name, Origin::Implied, false);
                    let r2 = table::header(tview(b, n as int), rest, array);
                    lemma_then_change(a, up, b, p, x as int, table::header(w, key, array));
                    lemma_then_down(b, st.up@, p, x as int, name, r2);
                    p = p.push(name);
                }
                x = n;
            },
        }
        proof {
            cost = cost + g;
        }
        j += 1;
    }
    let ghost a = tables_view(ns, st.tables@);
    let ghost up = st.up@;
    let ghost name = ns[j as int]@;
    let ghost w = tview(a, x as int);
    let ghost q = p.push(name);
    assert(table_ok(st.tables@[x as int], ns, ranks@, max));
    assert(node_ok(up, x as int, a[x as int]));
    let (place, Ghost(c2)) = look_up(&st.tables[x], Ghost(ns), ranks, j, Ghost(max));
    proof {
        lemma_names(ns, j as int, k.end as int);
        lemma_get(a, up, x as int, name);
        assert((j - k.start) * g + g == (k.end - k.start) * g) by (nonlinear_arith)
            requires
                j + 1 == k.end,
        ;
        assert(q =~= key_view(ns, k));
    }
    match place {
        Place::At(i) => {
            let y = match &st.tables[x].entries[i].item {
                ItemX::Value(_, _) => {
                    return (None, Ghost(cost + c2 + 1));
                },
                ItemX::Tab(y) => {
                    let implied = matches!(st.tables[*y].origin, Origin::Implied);
                    if array || !implied {
                        return (None, Ghost(cost + c2 + 1));
                    }
                    Some(*y)
                },
                ItemX::Tabs(_) => {
                    if !array {
                        return (None, Ghost(cost + c2 + 1));
                    }
                    None
                },
            };
            match y {
                Some(y) => {
                    set_origin(st, y, Origin::Defined, Ghost(ns), Ghost(ranks@), Ghost(max));
                    proof {
                        let b = tables_view(ns, st.tables@);
                        lemma_set_origin(a, up, y as int, Origin::Defined);
                        let u = tview(b, y as int);
                        lemma_replace_one(w, name, u);
                        lemma_then_down(a, up, p, x as int, name, Some(u));
                        lemma_then_change(a, up, b, q, y as int, None);
                    }
                    (Some(y), Ghost(cost + c2 + 1))
                },
                None => {
                    proof {
                        lemma_pos(a[x as int].entries, name);
                    }
                    let n = put_last(st, x, i, Origin::Defined, Ghost(ns), Ghost(ranks@), Ghost(max));
                    proof {
                        let b = tables_view(ns, st.tables@);
                        lemma_add_last(a, up, x as int, name, i as int, a[x as int].entries[i as int].item->Tabs_0, Origin::Defined);
                        lemma_then_change(a, up, b, p, x as int, None);
                        lemma_path_push(b, 0, p, name);
                    }
                    (Some(n), Ghost(cost + c2 + 2))
                },
            }
        },
        _ => {
            let n = put_new(st, x, place, j, Origin::Defined, array, Ghost(ns), ranks, Ghost(max));
            proof {
                let b = tables_view(ns, st.tables@);
                lemma_add_table(a, up, x as int, name, Origin::Defined, array);
                lemma_then_change(a, up, b, p, x as int, None);
                lemma_path_push(b, 0, p, name);
            }
            (Some(n), Ghost(cost + c2 + 2))
        },
    }
}

} // verus!
