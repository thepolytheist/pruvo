//! What an entry of a flow collection is, from its first character ([139], [142] to [155]).

#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::flow::*;
#[cfg(verus_only)]
use crate::folded::lemma_run_or;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::keys::*;
#[cfg(verus_only)]
use crate::node::*;
#[cfg(verus_only)]
use crate::oneline::*;
#[cfg(verus_only)]
use crate::plain::*;
#[cfg(verus_only)]
use crate::props::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use crate::split::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::flow::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::Ctx;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

/// `k` is the same from every place before the same solid character.
pub open spec fn settled(n: int, t: Seq<u32>, k: K) -> bool {
    forall|j: int, o: Seq<Item>|
        0 <= j <= t.len() && next_solid(n, t, j) is Some ==> #[trigger] k(j, o) == k(
            next_solid(n, t, j)->0,
            o,
        )
}

/// What follows an entry: `closed` and `settled`.
pub open spec fn entry_end(n: int, t: Seq<u32>, k: K) -> bool {
    closed(n, t, k) && settled(n, t, k)
}

pub proof fn lemma_entry_end(map: bool, n: int, t: Seq<u32>, k: K)
    ensures
        entry_end(n, t, after_entry(map, n, t, k)),
{
}

pub proof fn lemma_entry_end_pre(n: int, t: Seq<u32>, k: K, o: Seq<Item>)
    requires
        entry_end(n, t, k),
    ensures
        entry_end(n, t, pre(o, k)),
{
}

pub proof fn lemma_entry_end_wrapped(n: int, t: Seq<u32>, k: K, w: spec_fn(Seq<Item>, Item) -> bool)
    requires
        entry_end(n, t, k),
    ensures
        entry_end(n, t, wrapped(w, k)),
{
    let m = wrapped(w, k);
    assert forall|j: int, o: Seq<Item>|
        0 <= j <= t.len() && !(next_solid(n, t, j) is Some && is_stop(
            t[next_solid(n, t, j)->0],
        )) implies #[trigger] m(j, o) == none() by {
        assert(m(j, o) =~= none());
    }
    assert forall|j: int, o: Seq<Item>|
        0 <= j <= t.len() && next_solid(n, t, j) is Some implies #[trigger] m(j, o) == m(
        next_solid(n, t, j)->0,
        o,
    ) by {
        let q = next_solid(n, t, j)->0;
        assert forall|out: Seq<Item>| #[trigger] m(j, o)(out) == m(q, o)(out) by {
            assert forall|x: Item| #[trigger] w(o, x) implies k(j, seq![x]) == k(q, seq![x]) by {}
        }
        assert(m(j, o) =~= m(q, o));
    }
}

// --- Keys in mappings -----------------------------------------------------------------------------

pub open spec fn one_node(o: Seq<Item>) -> bool {
    is_node(true, false, o) || is_node(false, false, o)
}

pub open spec fn empty_item() -> Item {
    Item::Node(empty_scalar())
}

/// What follows the key `o` of an entry of a mapping: `:` and a value, or no value.
pub open spec fn key_k(n: int, t: Seq<u32>, u: K) -> K {
    |j: int, o: Seq<Item>|
        if one_node(o) {
            let js = is_node(false, false, o);
            match next_solid(n, t, j) {
                Some(r) => if colon(js, t, r) {
                    value_rest(js, n, t, r + 1, pre(o, u))
                } else {
                    u(j, o + seq![empty_item()])
                },
                None => u(j, o + seq![empty_item()]),
            }
        } else {
            none()
        }
}

/// `( ( s-separate(n,c)? value ) | e-node )`, after a key.
pub open spec fn after_key_part(js: bool, n: int) -> P {
    g_alt(g_cat(g_opt(p_s_separate_lines(n)), value_part(js, n)), p_e_node())
}

proof fn run_after_key(js: bool, n: int, t: Seq<u32>, j: int, u: K)
    requires
        0 <= j <= t.len(),
        n >= 0,
        entry_end(n, t, u),
    ensures
        run(after_key_part(js, n), t, j, u) == match next_solid(n, t, j) {
            Some(r) => if colon(js, t, r) {
                value_rest(js, n, t, r + 1, u)
            } else {
                u(j, seq![empty_item()])
            },
            None => u(j, seq![empty_item()]),
        },
{
    let sp = g_opt(p_s_separate_lines(n));
    let va = value_part(js, n);
    let v = then(va, t, u);
    run_alt(g_cat(sp, va), p_e_node(), t, j, u);
    run_e_node(t, j, u);
    run_cat(sp, va, t, j, u);
    lemma_closed_over(n, t, u, e());
    assert forall|r: int, p: Seq<Item>| 0 <= r <= t.len() implies #[trigger] v(r, p) == when(
        colon(js, t, r),
        value_rest(js, n, t, r + 1, pre(p, u)),
    ) by {
        lemma_closed_over(n, t, u, p);
        run_value(js, n, t, r, pre(p, u));
    }
    assert(refuses(t, v)) by {
        assert forall|q: int, p: Seq<Item>| !solid(t, q) implies #[trigger] v(q, p) == none() by {
            if !(0 <= q <= t.len()) {
                run_none(va, t, q, pre(p, u));
            }
        }
    }
    run_opt_separate(n, t, j, v);
}

pub open spec fn implicit_part(n: int) -> P {
    ns_flow_map_implicit_entry_with(p_c_flow_json_content(), n, Ctx::FlowIn)
}

/// [144] `ns-flow-map-implicit-entry(n,c)`, from what its first character is.
pub open spec fn implicit_rest(n: int, t: Seq<u32>, q: int, u: K) -> Goal {
    if colon(false, t, q) {
        value_rest(false, n, t, q + 1, pre(seq![empty_item()], u))
    } else {
        run(node_part(true, n), t, q, key_k(n, t, u))
    }
}

/// `e-node c-ns-flow-map-separate-value(n,c)`.
proof fn run_empty_key(n: int, t: Seq<u32>, q: int, u: K)
    requires
        0 <= q <= t.len(),
        n >= 0,
        entry_end(n, t, u),
    ensures
        run(g_cat(p_e_node(), value_part(false, n)), t, q, u) == when(
            colon(false, t, q),
            value_rest(false, n, t, q + 1, pre(seq![empty_item()], u)),
        ),
{
    let o = seq![empty_item()];
    run_cat(p_e_node(), value_part(false, n), t, q, u);
    run_e_node(t, q, then(value_part(false, n), t, u));
    lemma_closed_over(n, t, u, o);
    run_value(false, n, t, q, pre(o, u));
}

pub proof fn run_implicit(n: int, t: Seq<u32>, q: int, u: K)
    requires
        0 <= q <= t.len(),
        n >= 0,
        entry_end(n, t, u),
    ensures
        run(implicit_part(n), t, q, u) == implicit_rest(n, t, q, u),
{
    let c = Ctx::FlowIn;
    let yk = g_cat(yaml_part(n, c), after_key_part(false, n));
    let ek = g_cat(p_e_node(), value_part(false, n));
    let jk = g_cat(json_part(n, c), after_key_part(true, n));
    let nd = node_part(true, n);
    assert(implicit_part(n) == g_alt(yk, g_alt(ek, jk)));
    run_alt(yk, g_alt(ek, jk), t, q, u);
    run_alt(ek, jk, t, q, u);
    run_empty_key(n, t, q, u);
    let y = then(after_key_part(false, n), t, u);
    let k = then(after_key_part(true, n), t, u);
    run_cat(yaml_part(n, c), after_key_part(false, n), t, q, u);
    run_cat(json_part(n, c), after_key_part(true, n), t, q, u);
    run_by_kind(n, c, t, q, y, k);
    let bk = by_kind(y, k);
    let kk = key_k(n, t, u);
    assert forall|j: int, o: Seq<Item>| 0 <= q <= j <= t.len() && #[trigger] nd(t, q, j, o) implies bk(j, o)
        == kk(j, o) by {
        lemma_entry_end_pre(n, t, u, o);
        run_after_key(false, n, t, j, pre(o, u));
        run_after_key(true, n, t, j, pre(o, u));
    }
    run_same(nd, nd, t, q, bk, kk);
    if colon(false, t, q) {
        lemma_node_refuses(true, n, t, q, kk);
        or_is_none(run(yaml_part(n, c), t, q, y), run(json_part(n, c), t, q, k));
    }
}

pub proof fn lemma_key_k_over(n: int, t: Seq<u32>, u: K)
    requires
        n >= 0,
        entry_end(n, t, u),
    ensures
        over(true, n, t, key_k(n, t, u)),
{
    let k = key_k(n, t, u);
    assert forall|j: int, x: Node|
        inside(t, j) && (glued(t, j) || (is_yaml(x) && goes_on(true, n, t, j))) implies #[trigger] k(
        j,
        seq![Item::Node(x)],
    ) == none() by {
        lemma_over_at(n, t, j);
        if next_solid(n, t, j) is Some {
            lemma_no_colon(n, t, j, x);
        }
        assert(u(j, seq![Item::Node(x)] + seq![empty_item()]) == none());
    }
}

proof fn lemma_no_colon(n: int, t: Seq<u32>, j: int, x: Node)
    requires
        n >= 0,
        inside(t, j),
        glued(t, j) || (is_yaml(x) && goes_on(true, n, t, j)),
        next_solid(n, t, j) is Some,
    ensures
        !colon(is_node(false, false, seq![Item::Node(x)]), t, next_solid(n, t, j)->0),
{
    lemma_over_at(n, t, j);
}

// --- Explicit entries -----------------------------------------------------------------------------

pub open spec fn explicit_part(n: int) -> P {
    cat3(
        ch('?'),
        p_s_separate_lines(n),
        ns_flow_map_explicit_entry_with(p_c_flow_json_content(), n, Ctx::FlowIn),
    )
}

/// A `?` at `q` that is a mark, and not the start of a plain scalar.
pub open spec fn question(n: int, t: Seq<u32>, q: int) -> bool {
    0 <= q < t.len() && t[q] == 0x3F && separated(n, t, q + 1) is Some
}

/// After a `?`.
pub open spec fn explicit_rest(n: int, t: Seq<u32>, v: int, u: K) -> Goal {
    match separated(n, t, v) {
        Some(q) => if colon(false, t, q) || node_start(true, t, q) {
            implicit_rest(n, t, q, u)
        } else if solid(t, q) {
            u(q, seq![empty_item(), empty_item()])
        } else {
            none()
        },
        None => none(),
    }
}

proof fn run_explicit(n: int, t: Seq<u32>, q: int, u: K)
    requires
        0 <= q <= t.len(),
        n >= 0,
        entry_end(n, t, u),
    ensures
        run(explicit_part(n), t, q, u) == when(question(n, t, q), explicit_rest(n, t, q + 1, u)),
{
    let s = p_s_separate_lines(n);
    let im = implicit_part(n);
    let two = g_cat(p_e_node(), p_e_node());
    let x = g_alt(im, two);
    let r = g_cat(s, x);
    let l = then(x, t, u);
    let oo = seq![empty_item(), empty_item()];
    run_cat(ch('?'), r, t, q, u);
    run_ch('?', t, q, then(r, t, u));
    assert forall|j: int, o: Seq<Item>| 0 <= j <= t.len() implies #[trigger] l(j, o) == or(
        implicit_rest(n, t, j, pre(o, u)),
        u(j, o + oo),
    ) by {
        let v = pre(o, u);
        lemma_entry_end_pre(n, t, u, o);
        run_alt(im, two, t, j, v);
        run_implicit(n, t, j, v);
        run_cat(p_e_node(), p_e_node(), t, j, v);
        run_e_node(t, j, then(p_e_node(), t, v));
        run_e_node(t, j, pre(seq![empty_item()], v));
        assert(seq![empty_item()] + seq![empty_item()] =~= oo);
    }
    if q < t.len() && t[q] == 0x3F {
        assert(then(r, t, u)(q + 1, e()) == run(r, t, q + 1, pre(e(), u)));
        run_cat(s, x, t, q + 1, u);
        assert(from_solid(n, t, l)) by {
            assert forall|j: int, o: Seq<Item>| 0 <= j <= t.len() implies match next_solid(n, t, j) {
                Some(q) => or(#[trigger] l(j, o), l(q, o)) == l(q, o),
                None => l(j, o) == none(),
            } by {
                lemma_separated(n, t, j);
                if !solid(t, j) {
                    lemma_node_refuses(true, n, t, j, key_k(n, t, pre(o, u)));
                    if next_solid(n, t, j) is Some {
                        let q = next_solid(n, t, j)->0;
                        let a = u(q, o + oo);
                        let b = implicit_rest(n, t, q, pre(o, u));
                        assert(or(a, or(b, a)) =~= or(b, a));
                    }
                }
            }
        }
        run_separate_again(n, t, q + 1, l);
        lemma_separated(n, t, q + 1);
        if separated(n, t, q + 1) is Some {
            let m = separated(n, t, q + 1)->0;
            if solid(t, m) {
                assert(e() + oo =~= oo);
                assert(next_solid(n, t, m) == Some(m));
                if !(colon(false, t, m) || node_start(true, t, m)) {
                    lemma_node_refuses(true, n, t, m, key_k(n, t, u));
                }
            }
        }
    }
}

/// Where `?` is a mark, no node starts.
proof fn lemma_question(n: int, t: Seq<u32>, q: int)
    requires
        question(n, t, q),
    ensures
        !node_start(true, t, q),
        !colon(false, t, q),
{
    if q + 1 < t.len() && is_ns_char(t[q + 1]) {
        lemma_no_gap(n, t, q + 1);
    }
}

// --- Entries of mappings --------------------------------------------------------------------------

/// [142] `ns-flow-map-entry(n,c)`.
pub proof fn run_map_entry(n: int, t: Seq<u32>, q: int, u: K)
    requires
        0 <= q <= t.len(),
        n >= 0,
        entry_end(n, t, u),
    ensures
        run(entry_part(true, n), t, q, u) == (if question(n, t, q) {
            explicit_rest(n, t, q + 1, u)
        } else {
            implicit_rest(n, t, q, u)
        }),
{
    run_alt(explicit_part(n), implicit_part(n), t, q, u);
    run_explicit(n, t, q, u);
    run_implicit(n, t, q, u);
    if question(n, t, q) {
        lemma_question(n, t, q);
        lemma_node_refuses(true, n, t, q, key_k(n, t, u));
    }
}

// --- Keys on one line -----------------------------------------------------------------------------

/// What follows a key that is on one line, which started at `q`: white space, and then `v`.
pub open spec fn key_then(t: Seq<u32>, q: int, v: K) -> K {
    |j: int, o: Seq<Item>| when(one_line(t, q, j) && wend(t, j) - q <= 1024, v(wend(t, j), o))
}

/// What follows only starts with a `:`.
pub open spec fn at_colon(t: Seq<u32>, v: K) -> bool {
    forall|j: int, o: Seq<Item>| !(0 <= j < t.len() && t[j] == 0x3A) ==> #[trigger] v(j, o) == none()
}

pub open spec fn kind_part(js: bool, n: int, c: Ctx) -> P {
    if js {
        json_part(n, c)
    } else {
        yaml_part(n, c)
    }
}

proof fn run_flat(a: P, b: P, t: Seq<u32>, i: int, k: K, l: K)
    requires
        flat(a, b),
        forall|j: int, o: Seq<Item>|
            0 <= i <= j < t.len() ==> #[trigger] l(j, o) == when(one_line(t, i, j), k(j, o)),
        forall|o: Seq<Item>| #[trigger] k(t.len() as int, o) == none(),
        forall|o: Seq<Item>| #[trigger] l(t.len() as int, o) == none(),
    ensures
        run(a, t, i, k) == run(b, t, i, l),
{
    reveal(run);
    reveal(flat);
    assert forall|out: Seq<Item>| #[trigger] run(a, t, i, k)(out) == run(b, t, i, l)(out) by {
        if run(a, t, i, k)(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) && k(j, o)(out);
            assert(j < t.len());
            assert(b(t, i, j, o) && one_line(t, i, j));
            assert(l(j, o)(out));
        }
        if run(b, t, i, l)(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] b(t, i, j, o) && l(j, o)(out);
            assert(j < t.len());
            assert(a(t, i, j, o));
            assert(k(j, o)(out));
        }
    }
    assert(run(a, t, i, k) =~= run(b, t, i, l));
}

/// [154] and [155]: a key on one line, of at most 1024 characters, before a `:`.
pub proof fn run_key(js: bool, inner: bool, n: int, t: Seq<u32>, q: int, v: K)
    requires
        0 <= q <= t.len(),
        n >= 0,
        at_colon(t, v),
    ensures
        run(
            at_most_1024(
                g_cat(kind_part(js, 0, key(node_ctx(inner))), g_opt(p_s_separate_in_line())),
            ),
            t,
            q,
            v,
        ) == run(kind_part(js, n, node_ctx(inner)), t, q, key_then(t, q, v)),
{
    let c = node_ctx(inner);
    let a = kind_part(js, 0, key(c));
    let s = p_s_separate_in_line();
    let p = |t: Seq<u32>, i: int, j: int| j - i <= 1024;
    let w = where_(p, t, q, v);
    let l = then(g_opt(s), t, w);
    run_where(g_cat(a, g_opt(s)), p, t, q, v);
    run_cat(a, g_opt(s), t, q, w);
    let x = |j: int, o: Seq<Item>| when(wend(t, j) - q <= 1024, v(wend(t, j), o));
    assert forall|j: int, o: Seq<Item>| 0 <= j <= t.len() implies #[trigger] l(j, o) == x(j, o) by {
        let u = pre(o, w);
        lemma_cend(whites(), t, j);
        run_opt(s, t, j, u);
        assert forall|m: int| j <= m < wend(t, j) implies #[trigger] u(m, e()) == none() by {
            assert(is_s_white(t[m]));
        }
        run_separate_in_line(t, j, u);
        assert(o + e() =~= o);
        if wend(t, j) > j {
            assert(is_s_white(t[j]));
        }
    }
    run_same(a, a, t, q, l, x);
    lemma_node(n, c);
    let y = key_then(t, q, v);
    assert forall|j: int, o: Seq<Item>| 0 <= q <= j < t.len() implies #[trigger] y(j, o) == when(
        one_line(t, q, j),
        x(j, o),
    ) by {}
    run_flat(a, kind_part(js, n, c), t, q, x, y);
}

// --- Entries of sequences -------------------------------------------------------------------------

/// The node that ended at `j` is the key of a pair: it is on one line, and a `:` follows.
pub open spec fn is_pair_key(js: bool, t: Seq<u32>, q: int, j: int) -> bool {
    one_line(t, q, j) && wend(t, j) - q <= 1024 && colon(js, t, wend(t, j))
}

/// What follows the node `o`, which started at `q`, in a sequence: a `:` and a value, if it is a key, or `u`.
pub open spec fn item_k(n: int, t: Seq<u32>, q: int, u: K) -> K {
    |j: int, o: Seq<Item>|
        {
            let js = is_node(false, false, o);
            if one_node(o) && is_pair_key(js, t, q, j) {
                value_rest(js, n, t, wend(t, j) + 1, pre(o, wrapped(nodes_as_mapping(), u)))
            } else {
                u(j, o)
            }
        }
}

pub open spec fn pair_key_k(n: int, t: Seq<u32>, q: int, u: K) -> K {
    |j: int, o: Seq<Item>|
        {
            let js = is_node(false, false, o);
            when(
                one_node(o) && is_pair_key(js, t, q, j),
                value_rest(js, n, t, wend(t, j) + 1, pre(o, u)),
            )
        }
}

pub open spec fn pair_key_part(js: bool, n: int) -> P {
    g_cat(
        at_most_1024(g_cat(kind_part(js, 0, Ctx::FlowKey), g_opt(p_s_separate_in_line()))),
        value_part(js, n),
    )
}

proof fn run_pair_keys(n: int, t: Seq<u32>, q: int, u: K)
    requires
        0 <= q <= t.len(),
        n >= 0,
        entry_end(n, t, u),
    ensures
        or(run(pair_key_part(false, n), t, q, u), run(pair_key_part(true, n), t, q, u)) == run(
            node_part(true, n),
            t,
            q,
            pair_key_k(n, t, q, u),
        ),
{
    let c = Ctx::FlowIn;
    let vy = then(value_part(false, n), t, u);
    let vj = then(value_part(true, n), t, u);
    lemma_value_colon(false, n, t, u);
    lemma_value_colon(true, n, t, u);
    run_cat(
        at_most_1024(g_cat(kind_part(false, 0, Ctx::FlowKey), g_opt(p_s_separate_in_line()))),
        value_part(false, n),
        t,
        q,
        u,
    );
    run_cat(
        at_most_1024(g_cat(kind_part(true, 0, Ctx::FlowKey), g_opt(p_s_separate_in_line()))),
        value_part(true, n),
        t,
        q,
        u,
    );
    run_key(false, true, n, t, q, vy);
    run_key(true, true, n, t, q, vj);
    let y = key_then(t, q, vy);
    let k = key_then(t, q, vj);
    run_by_kind(n, c, t, q, y, k);
    let nd = node_part(true, n);
    let bk = by_kind(y, k);
    let pk = pair_key_k(n, t, q, u);
    assert forall|j: int, o: Seq<Item>| 0 <= q <= j <= t.len() && #[trigger] nd(t, q, j, o) implies bk(j, o)
        == pk(j, o) by {
        lemma_cend(whites(), t, j);
    }
    run_same(nd, nd, t, q, bk, pk);
}

proof fn lemma_value_colon(js: bool, n: int, t: Seq<u32>, u: K)
    requires
        n >= 0,
        entry_end(n, t, u),
    ensures
        at_colon(t, then(value_part(js, n), t, u)),
        forall|r: int, o: Seq<Item>|
            0 <= r <= t.len() ==> #[trigger] then(value_part(js, n), t, u)(r, o) == when(
                colon(js, t, r),
                value_rest(js, n, t, r + 1, pre(o, u)),
            ),
{
    let va = value_part(js, n);
    let v = then(va, t, u);
    assert forall|r: int, o: Seq<Item>| 0 <= r <= t.len() implies #[trigger] v(r, o) == when(
        colon(js, t, r),
        value_rest(js, n, t, r + 1, pre(o, u)),
    ) by {
        lemma_closed_over(n, t, u, o);
        run_value(js, n, t, r, pre(o, u));
    }
    assert forall|j: int, o: Seq<Item>| !(0 <= j < t.len() && t[j] == 0x3A) implies #[trigger] v(j, o)
        == none() by {
        if !(0 <= j <= t.len()) {
            run_none(va, t, j, pre(o, u));
        }
    }
}

/// [139] `ns-flow-seq-entry(n,c)`.
pub proof fn run_seq_entry(n: int, t: Seq<u32>, q: int, u: K)
    requires
        0 <= q <= t.len(),
        n >= 0,
        entry_end(n, t, u),
    ensures
        run(entry_part(false, n), t, q, u) == ({
            let pu = wrapped(nodes_as_mapping(), u);
            if question(n, t, q) {
                explicit_rest(n, t, q + 1, pu)
            } else if colon(false, t, q) {
                value_rest(false, n, t, q + 1, pre(seq![empty_item()], pu))
            } else {
                run(node_part(true, n), t, q, item_k(n, t, q, u))
            }
        }),
{
    let pu = wrapped(nodes_as_mapping(), u);
    let nd = node_part(true, n);
    let ek = g_cat(p_e_node(), value_part(false, n));
    let yk = pair_key_part(false, n);
    let jk = pair_key_part(true, n);
    let pe = g_alt(yk, g_alt(ek, jk));
    let pair = g_alt(explicit_part(n), pe);
    lemma_entry_end_wrapped(n, t, u, nodes_as_mapping());
    run_alt(mapping(pair), nd, t, q, u);
    run_node(pair, nodes_as_mapping(), t, q, u);
    run_alt(explicit_part(n), pe, t, q, pu);
    run_alt(yk, g_alt(ek, jk), t, q, pu);
    run_alt(ek, jk, t, q, pu);
    run_explicit(n, t, q, pu);
    run_empty_key(n, t, q, pu);
    run_pair_keys(n, t, q, pu);
    let pk = pair_key_k(n, t, q, pu);
    let ik = item_k(n, t, q, u);
    if question(n, t, q) || colon(false, t, q) {
        if question(n, t, q) {
            lemma_question(n, t, q);
        }
        lemma_node_refuses(true, n, t, q, pk);
        lemma_node_refuses(true, n, t, q, u);
        or_is_none(run(yk, t, q, pu), run(jk, t, q, pu));
    } else {
        assert forall|j: int, o: Seq<Item>| 0 <= j <= t.len() implies #[trigger] ik(j, o) == or(
            pk(j, o),
            u(j, o),
        ) by {
            let js = is_node(false, false, o);
            if one_node(o) && is_pair_key(js, t, q, j) {
                lemma_next_colon(n, t, j);
            }
        }
        lemma_run_or(nd, t, q, ik, pk, u);
    }
}

proof fn lemma_next_colon(n: int, t: Seq<u32>, j: int)
    requires
        0 <= j <= t.len(),
        wend(t, j) < t.len(),
        solid(t, wend(t, j)),
    ensures
        next_solid(n, t, j) == Some(wend(t, j)),
{
    lemma_cend(whites(), t, j);
    lemma_line_solid(t, j);
}

pub proof fn lemma_item_k_over(n: int, t: Seq<u32>, q: int, u: K)
    requires
        n >= 0,
        entry_end(n, t, u),
    ensures
        over(true, n, t, item_k(n, t, q, u)),
{
    let k = item_k(n, t, q, u);
    assert forall|j: int, x: Node|
        inside(t, j) && (glued(t, j) || (is_yaml(x) && goes_on(true, n, t, j))) implies #[trigger] k(
        j,
        seq![Item::Node(x)],
    ) == none() by {
        lemma_over_at(n, t, j);
        lemma_cend(whites(), t, j);
        if colon(true, t, wend(t, j)) {
            lemma_next_colon(n, t, j);
            lemma_no_colon(n, t, j, x);
        }
    }
}

/// No entry starts with anything but a node, a `?` or a `:`.
pub proof fn lemma_entry_refuses(map: bool, n: int, t: Seq<u32>, q: int, u: K)
    requires
        0 <= q <= t.len(),
        n >= 0,
        entry_end(n, t, u),
        !entry_start(t, q),
    ensures
        run(entry_part(map, n), t, q, u) == none(),
{
    if map {
        run_map_entry(n, t, q, u);
        lemma_node_refuses(true, n, t, q, key_k(n, t, u));
    } else {
        run_seq_entry(n, t, q, u);
        lemma_node_refuses(true, n, t, q, item_k(n, t, q, u));
    }
}

} // verus!
