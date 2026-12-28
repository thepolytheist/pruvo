//! Flow collections: what can come before and after an entry, and what an entry is ([136] to [155]).

#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::content::run_assoc;
#[cfg(verus_only)]
use crate::entry::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::node::*;
#[cfg(verus_only)]
use crate::plain::*;
#[cfg(verus_only)]
use crate::props::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::flow::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::interp::recursion::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::Ctx;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

// --- Between entries ------------------------------------------------------------------------------

/// `,` or the end of a collection.
pub open spec fn is_stop(c: u32) -> bool {
    c == 0x2C || c == 0x5D || c == 0x7D
}

/// What follows an entry: nothing but separation up to a `,` or the end of a collection.
pub open spec fn closed(n: int, t: Seq<u32>, k: K) -> bool {
    forall|j: int, o: Seq<Item>|
        0 <= j <= t.len() && !(next_solid(n, t, j) is Some && is_stop(t[next_solid(n, t, j)->0]))
            ==> #[trigger] k(j, o) == none()
}

/// What follows an entry of the collection that `k` follows.
pub open spec fn after_entry(map: bool, n: int, t: Seq<u32>, k: K) -> K {
    |j: int, o: Seq<Item>|
        match next_solid(n, t, j) {
            Some(q) => if t[q] == close_char(map) as u32 {
                k(q + 1, o)
            } else if t[q] == 0x2C {
                run(items_part(map, n), t, q + 1, pre(o, k))
            } else {
                none()
            },
            None => none(),
        }
}

/// Where an entry can start.
pub open spec fn entry_start(t: Seq<u32>, q: int) -> bool {
    node_start(true, t, q) || (0 <= q < t.len() && (t[q] == 0x3F || t[q] == 0x3A))
}

/// The rest of [138] and [141] after an entry.
pub open spec fn tail_part(map: bool, n: int) -> P {
    g_cat(
        g_opt(p_s_separate_lines(n)),
        g_opt(cat3(ch(','), g_opt(p_s_separate_lines(n)), g_opt(entries_part(map, n)))),
    )
}

pub proof fn lemma_after_entry(map: bool, n: int, t: Seq<u32>, k: K)
    requires
        n >= 0,
    ensures
        forall|j: int, o: Seq<Item>|
            0 <= j <= t.len() ==> #[trigger] then(tail_part(map, n), t, then(ch(close_char(map)), t, k))(
                j,
                o,
            ) == after_entry(map, n, t, k)(j, o),
{
    let sp = g_opt(p_s_separate_lines(n));
    let en = g_opt(entries_part(map, n));
    let cl = ch(close_char(map));
    let more = cat3(ch(','), sp, en);
    let l = then(cl, t, k);
    let m = then(tail_part(map, n), t, l);
    assert forall|j: int, o: Seq<Item>| 0 <= j <= t.len() implies #[trigger] m(j, o) == after_entry(
        map,
        n,
        t,
        k,
    )(j, o) by {
        let ko = pre(o, k);
        let u = pre(o, l);
        lemma_then_pre(cl, t, o, k);
        assert(u == then(cl, t, ko));
        run_cat(sp, g_opt(more), t, j, u);
        let v = then(g_opt(more), t, u);
        assert forall|q: int, p: Seq<Item>| #[trigger] v(q, p) == (if !(0 <= q < t.len()) {
            none()
        } else if t[q] == close_char(map) as u32 {
            pre(p, ko)(q + 1, e())
        } else if t[q] == 0x2C {
            run(items_part(map, n), t, q + 1, pre(p, ko))
        } else {
            none()
        }) by {
            let w = pre(p, u);
            lemma_then_pre(cl, t, p, ko);
            assert(w == then(cl, t, pre(p, ko)));
            if 0 <= q <= t.len() {
                run_opt(more, t, q, w);
                run_ch(close_char(map), t, q, pre(e(), pre(p, ko)));
                assert(w(q, e()) == run(cl, t, q, pre(e(), pre(p, ko))));
                run_cat(ch(','), g_cat(sp, en), t, q, w);
                run_ch(',', t, q, then(g_cat(sp, en), t, w));
                if q < t.len() {
                    assert(then(g_cat(sp, en), t, w)(q + 1, e()) == run(
                        g_cat(sp, en),
                        t,
                        q + 1,
                        pre(e(), w),
                    ));
                    run_cat(g_cat(sp, en), cl, t, q + 1, pre(p, ko));
                    run_assoc(sp, en, cl, t, q + 1, pre(p, ko));
                }
            } else {
                run_none(g_opt(more), t, q, w);
            }
        }
        assert(refuses(t, v));
        run_opt_separate(n, t, j, v);
        if next_solid(n, t, j) is Some {
            let q = next_solid(n, t, j)->0;
            assert(o + e() =~= o);
            assert(v(q, e()) == v(q, e()));
        }
    }
}

/// [141] or [138], and then the end: before an entry, or the end.
pub proof fn run_items(map: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
    ensures
        run(items_part(map, n), t, i, k) == match next_solid(n, t, i) {
            Some(q) => if t[q] == close_char(map) as u32 {
                k(q + 1, e())
            } else {
                run(entry_part(map, n), t, q, after_entry(map, n, t, k))
            },
            None => none(),
        },
{
    let sp = g_opt(p_s_separate_lines(n));
    let ent = entry_part(map, n);
    let es = entries_part(map, n);
    let cl = ch(close_char(map));
    let l = then(cl, t, k);
    let b = g_cat(g_opt(es), cl);
    let v = then(b, t, k);
    let c = Ctx::FlowIn;
    let once = flow_entries_with(ent, es, n, c);
    run_cat(sp, b, t, i, k);
    assert forall|q: int, p: Seq<Item>| #[trigger] v(q, p) == (if !(0 <= q < t.len()) {
        none()
    } else if t[q] == close_char(map) as u32 {
        k(q + 1, p)
    } else {
        run(ent, t, q, after_entry(map, n, t, pre(p, k)))
    }) by {
        let u = pre(p, k);
        let w = then(cl, t, u);
        if 0 <= q <= t.len() {
            run_cat(g_opt(es), cl, t, q, u);
            run_opt(es, t, q, w);
            run_ch(close_char(map), t, q, pre(e(), u));
            assert(w(q, e()) == run(cl, t, q, pre(e(), u)));
            assert(p + e() =~= p);
            assert forall|j: int, o: Seq<Item>| 0 <= q <= j <= t.len() implies #[trigger] es(t, q, j, o)
                == once(t, q, j, o) by {
                lemma_flow_entries(ent, n, c, t, q, j, o);
            }
            run_same(es, once, t, q, w, w);
            assert(once == g_cat(ent, tail_part(map, n)));
            run_cat(ent, tail_part(map, n), t, q, w);
            lemma_after_entry(map, n, t, u);
            run_same(ent, ent, t, q, then(tail_part(map, n), t, w), after_entry(map, n, t, u));
            if !entry_start(t, q) {
                lemma_entry_end(map, n, t, u);
                lemma_entry_refuses(map, n, t, q, after_entry(map, n, t, u));
            }
        } else {
            run_none(b, t, q, u);
        }
    }
    assert(refuses(t, v)) by {
        assert forall|q: int, p: Seq<Item>| !solid(t, q) implies #[trigger] v(q, p) == none() by {
            if 0 <= q < t.len() {
                lemma_entry_end(map, n, t, pre(p, k));
                lemma_entry_refuses(map, n, t, q, after_entry(map, n, t, pre(p, k)));
            }
        }
    }
    run_opt_separate(n, t, i, v);
}

// --- Values ---------------------------------------------------------------------------------------

/// `:` and a value: [147], or, for `adj`, [149].
pub open spec fn value_part(adj: bool, n: int) -> P {
    if adj {
        c_ns_flow_map_adjacent_value_with(p_c_flow_json_content(), n, Ctx::FlowIn)
    } else {
        c_ns_flow_map_separate_value_with(p_c_flow_json_content(), n, Ctx::FlowIn)
    }
}

/// The `:` at `r` can be one before a value.
pub open spec fn colon(adj: bool, t: Seq<u32>, r: int) -> bool {
    0 <= r < t.len() && t[r] == 0x3A && (adj || !(r + 1 < t.len() && safe(true, t[r + 1])))
}

/// Where the value after a `:` starts, if there is one.
pub open spec fn value_at(adj: bool, n: int, t: Seq<u32>, v: int) -> Option<int> {
    match if adj {
        next_solid(n, t, v)
    } else {
        separated(n, t, v)
    } {
        Some(q) => if node_start(true, t, q) {
            Some(q)
        } else {
            None
        },
        None => None,
    }
}

/// After a `:`.
pub open spec fn value_rest(adj: bool, n: int, t: Seq<u32>, v: int, k: K) -> Goal {
    match value_at(adj, n, t, v) {
        Some(q) => run(node_part(true, n), t, q, k),
        None => k(v, seq![Item::Node(empty_scalar())]),
    }
}

pub proof fn lemma_node_refuses(inner: bool, n: int, t: Seq<u32>, q: int, k: K)
    requires
        n >= 0,
        !node_start(inner, t, q),
    ensures
        run(node_part(inner, n), t, q, k) == none(),
{
    if 0 <= q <= t.len() {
        run_flow_node(inner, n, t, q, k);
    } else {
        run_none(node_part(inner, n), t, q, k);
    }
}

pub proof fn run_value(adj: bool, n: int, t: Seq<u32>, r: int, k: K)
    requires
        0 <= r <= t.len(),
        n >= 0,
        colon(adj, t, r) ==> over(true, n, t, k),
    ensures
        run(value_part(adj, n), t, r, k) == when(colon(adj, t, r), value_rest(adj, n, t, r + 1, k)),
{
    let nd = node_part(true, n);
    let s = p_s_separate_lines(n);
    let en = p_e_node();
    let sf = |x: u32| is_ns_plain_safe(x, Ctx::FlowIn);
    let v = then(nd, t, k);
    assert(refuses(t, v)) by {
        assert forall|q: int, p: Seq<Item>| !solid(t, q) implies #[trigger] v(q, p) == none() by {
            lemma_node_refuses(true, n, t, q, pre(p, k));
        }
    }
    let sp = if adj {
        g_opt(s)
    } else {
        s
    };
    let b = g_alt(g_cat(sp, nd), en);
    if r < t.len() && t[r] == 0x3A {
        let m = r + 1;
        run_alt(g_cat(sp, nd), en, t, m, k);
        run_cat(sp, nd, t, m, k);
        run_e_node(t, m, k);
        run_opt_separate(n, t, m, v);
        run_separate_lines(n, t, m, v);
        assert(inside(t, m));
        if colon(adj, t, r) {
            let to = if adj {
                next_solid(n, t, m)
            } else {
                separated(n, t, m)
            };
            if to is Some {
                let q = to->0;
                assert(v(q, e()) == run(nd, t, q, pre(e(), k)));
                if node_start(true, t, q) {
                    lemma_cend(whites(), t, m);
                    if solid(t, m) {
                        assert(q == m || separated(n, t, m) == Some(q));
                        if q == m && !glued(t, m) {
                            assert(wend(t, m) == m);
                            assert(plain_next(true, n, t, m) is Some);
                        }
                    }
                    assert(glued(t, m) || goes_on(true, n, t, m));
                    assert(is_yaml(empty_scalar()));
                } else {
                    lemma_node_refuses(true, n, t, q, k);
                }
            }
        }
    }
    if adj {
        run_cat(ch(':'), b, t, r, k);
        run_ch(':', t, r, then(b, t, k));
        if r < t.len() {
            assert(then(b, t, k)(r + 1, e()) == run(b, t, r + 1, pre(e(), k)));
        }
    } else {
        let na = g_not_ahead(skip(sf));
        let c = g_cat(na, b);
        run_cat(ch(':'), c, t, r, k);
        run_ch(':', t, r, then(c, t, k));
        if r < t.len() {
            assert(then(c, t, k)(r + 1, e()) == run(c, t, r + 1, pre(e(), k)));
            run_cat(na, b, t, r + 1, k);
            run_not_ahead_class(sf, t, r + 1, then(b, t, k));
            assert(then(b, t, k)(r + 1, e()) == run(b, t, r + 1, pre(e(), k)));
            if r + 1 < t.len() {
                lemma_safe(true, t[r + 1]);
            }
        }
    }
}

/// `closed` leaves no room for a node to go on.
pub proof fn lemma_closed_over(n: int, t: Seq<u32>, k: K, o: Seq<Item>)
    requires
        n >= 0,
        closed(n, t, k),
    ensures
        closed(n, t, pre(o, k)),
        over(true, n, t, pre(o, k)),
{
    assert forall|j: int, x: Node|
        inside(t, j) && (glued(t, j) || (is_yaml(x) && goes_on(true, n, t, j))) implies #[trigger] pre(o, k)(
        j,
        seq![Item::Node(x)],
    ) == none() by {
        lemma_over_at(n, t, j);
    }
}

/// Where a node could go on, there is no `,` or end, and no `:` before a value of a yaml key.
pub proof fn lemma_over_at(n: int, t: Seq<u32>, j: int)
    requires
        n >= 0,
        inside(t, j),
        glued(t, j) || goes_on(true, n, t, j),
    ensures
        next_solid(n, t, j) is Some ==> !is_stop(t[next_solid(n, t, j)->0]) && !colon(
            false,
            t,
            next_solid(n, t, j)->0,
        ),
        glued(t, j) && next_solid(n, t, j) is Some ==> t[next_solid(n, t, j)->0] != 0x3A,
{
    lemma_cend(whites(), t, j);
    if j < t.len() && is_ns_char(t[j]) {
        lemma_no_gap(n, t, j);
    }
    if !glued(t, j) && plain_next(true, n, t, j) is Some {
        lemma_plain_next_separated(true, n, t, j);
    }
}

} // verus!
