//! What a block node can be, from its first characters, with the mapping whose key it may be.

#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::block::*;
#[cfg(verus_only)]
use crate::coll::*;
#[cfg(verus_only)]
use crate::entry::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::lines::*;
#[cfg(verus_only)]
use crate::node::*;
#[cfg(verus_only)]
use crate::oneline::*;
#[cfg(verus_only)]
use crate::plain::*;
#[cfg(verus_only)]
use crate::props::*;
#[cfg(verus_only)]
use crate::rest::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use crate::scalars::*;
#[cfg(verus_only)]
use crate::split::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::flow::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::interp::recursion::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

// --- Properties, one by one -----------------------------------------------------------------------

/// `x` is a property of a kind that `po` has not.
pub open spec fn fits(po: Seq<Item>, x: Item) -> bool {
    po.len() == 0 || (po.len() == 1 && (po[0] is Tag <==> x is Anchor))
}

/// The next property after `po`, which ended at `j`.
pub open spec fn next_prop(n: int, t: Seq<u32>, j: int, po: Seq<Item>) -> Option<(int, Item)> {
    match separated(n, t, j) {
        Some(q) => match prop_at(t, q) {
            Some((j2, x)) => if fits(po, x) {
                Some((j2, x))
            } else {
                None
            },
            None => None,
        },
        None => None,
    }
}

/// The rest of a block node after the properties `po`.
pub open spec fn after(n: int, c: Ctx, t: Seq<u32>, j: int, po: Seq<Item>, k: K) -> Goal
    decreases 2 - po.len(),
{
    or(
        rest_next(n, c, t, j, po, k),
        if po.len() < 2 {
            match next_prop(n + 1, t, j, po) {
                Some((j2, x)) => after(n, c, t, j2, po.push(x), k),
                None => none(),
            }
        } else {
            none()
        },
    )
}

pub proof fn lemma_prop_kind(t: Seq<u32>, q: int)
    ensures
        prop_at(t, q) is Some ==> {
            let x = (prop_at(t, q)->0).1;
            &&& x is Tag || x is Anchor
            &&& x is Tag <==> t[q] == 0x21
            &&& is_props(seq![x])
        },
{
}

pub proof fn lemma_push_props(po: Seq<Item>, x: Item)
    requires
        is_props(po),
        fits(po, x),
        x is Tag || x is Anchor,
    ensures
        is_props(po.push(x)),
        po.push(x) == po + seq![x],
        po.len() < 2,
{
    assert(po.push(x) =~= po + seq![x]);
    if po.len() == 0 {
        assert(po.push(x) =~= seq![x]);
    } else {
        assert(po.push(x) =~= seq![po[0], x]);
    }
}

pub proof fn lemma_props_len(po: Seq<Item>)
    requires
        is_props(po),
    ensures
        po.len() <= 2,
        forall|x: Item| #[trigger] fits(po, x) ==> po.len() < 2,
{
}

/// A block node, with nothing read.
pub proof fn run_node_after(n: int, c: Ctx, t: Seq<u32>, i: int, k: K)
    requires
        node_pos(n, c, t, i, e()),
        level(n, c is BlockOut, t, k),
    ensures
        run(block_part(n, c), t, i, k) == after(n, c, t, i, e(), k),
{
    run_block_node(n, c, t, i, k);
    lemma_rest(n, c, t, i, e(), k);
    lemma_separated(n + 1, t, i);
    if separated(n + 1, t, i) is Some {
        let q = separated(n + 1, t, i)->0;
        lemma_prop_at(t, q);
        lemma_prop_kind(t, q);
        lemma_props_items(t, q, n + 1);
        if prop_at(t, q) is Some {
            let (j, x) = prop_at(t, q)->0;
            assert(e().push(x) =~= seq![x]);
            lemma_prop_ends(n, t, j);
            lemma_rest(n, c, t, j, seq![x], k);
            if separated(n + 1, t, j) is Some {
                let q2 = separated(n + 1, t, j)->0;
                lemma_separated(n + 1, t, j);
                lemma_prop_at(t, q2);
                lemma_prop_kind(t, q2);
                if second_prop(n + 1, t, q, j) is Some {
                    let (j2, x2) = second_prop(n + 1, t, q, j)->0;
                    assert(seq![x].push(x2) =~= seq![x, x2]);
                    lemma_prop_ends(n, t, j2);
                    lemma_rest(n, c, t, j2, seq![x, x2], k);
                    assert(after(n, c, t, j2, seq![x, x2], k) == rest_next(n, c, t, j2, seq![x, x2], k));
                }
                assert(next_prop(n + 1, t, j, seq![x]) == second_prop(n + 1, t, q, j));
            }
            assert(after(n, c, t, j, seq![x], k) == or(
                rest(n, c, t, j, seq![x], k),
                match second_prop(n + 1, t, q, j) {
                    Some((j2, x2)) => rest(n, c, t, j2, seq![x, x2], k),
                    None => none(),
                },
            ));
        }
    }
}

pub proof fn lemma_prop_ends(n: int, t: Seq<u32>, j: int)
    requires
        inside(t, j),
    ensures
        !starts_line(t, j),
{
}

// --- Nodes and collections ------------------------------------------------------------------------

/// The rest of a node: for `opt` it can be missing, and for `compact` a collection can start on its line.
pub open spec fn node_goal(
    n: int,
    c: Ctx,
    t: Seq<u32>,
    j: int,
    po: Seq<Item>,
    opt: bool,
    compact: bool,
    k: K,
) -> Goal {
    let w = n + 1 + spaces(t, j);
    or(
        after(n, c, t, j, po, k),
        or(
            when(opt, comments_k(t, k)(j, seq![empty_item()])),
            when(
                compact,
                or(seq_at(w, t, j + spaces(t, j), k), map_at(w, t, j + spaces(t, j), k)),
            ),
        ),
    )
}

pub proof fn run_value_goal(w: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        w >= 0,
        !starts_line(t, i),
        level(w, true, t, k),
    ensures
        value_goal(w, t, i, k) == node_goal(w, Ctx::BlockOut, t, i, e(), true, false, k),
{
    run_alt(block_part(w, Ctx::BlockOut), e_node_comments(), t, i, k);
    run_node_after(w, Ctx::BlockOut, t, i, k);
    run_e_node_comments(t, i, k);
}

/// [185] `s-l+block-indented(n,c)`.
pub proof fn run_indented(n: int, c: Ctx, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        c is BlockIn || c is BlockOut,
        !starts_line(t, i),
        level(n, c is BlockOut, t, k),
    ensures
        run(indented_part(n, c), t, i, k) == node_goal(n, c, t, i, e(), true, true, k),
{
    let b = p_s_l_block_node();
    let d = p_s_l_block_indented();
    let x = s_l_block_indented_with(b, d, n, c);
    let f = |m: nat|
        g_cat(
            p_s_indent(m as int),
            g_alt(
                ns_l_compact_sequence_with(d, n + 1 + m),
                ns_l_compact_mapping_with(b, d, n + 1 + m),
            ),
        );
    let s = spaces(t, i);
    let w = n + 1 + s;
    let z = i + s;
    let sm = or(seq_at(w, t, z, k), map_at(w, t, z, k));
    lemma_spaces(t, i);
    assert forall|j: int, o: Seq<Item>| 0 <= i <= j <= t.len() implies #[trigger] indented_part(n, c)(
        t,
        i,
        j,
        o,
    ) == x(t, i, j, o) by {
        lemma_block_indented(n, c, t, i, j, o);
    }
    run_same(indented_part(n, c), x, t, i, k, k);
    run_alt(g_some(f), g_alt(block_part(n, c), e_node_comments()), t, i, k);
    run_alt(block_part(n, c), e_node_comments(), t, i, k);
    run_node_after(n, c, t, i, k);
    run_e_node_comments(t, i, k);
    assert forall|m: nat| run(#[trigger] f(m), t, i, k) == when(m == s, sm) by {
        let v = n + 1 + m;
        let a = ns_l_compact_sequence_with(d, v);
        let g = ns_l_compact_mapping_with(b, d, v);
        run_cat(p_s_indent(m as int), g_alt(a, g), t, i, k);
        run_s_indent(m as int, t, i, then(g_alt(a, g), t, k));
        if m <= s {
            assert(then(g_alt(a, g), t, k)(i + m, e()) == run(g_alt(a, g), t, i + m, pre(e(), k)));
            run_alt(a, g, t, i + m, k);
            run_compact_sequence(v, t, i + m, k);
            run_compact_mapping(v, t, i + m, k);
            if m < s {
                lemma_map_at(v, 0, t, i + m, k);
            }
        }
    }
    run_some(f, t, i, k, s);
    let a = after(n, c, t, i, e(), k);
    let u = comments_k(t, k)(i, seq![empty_item()]);
    assert(or(sm, or(a, u)) =~= or(a, or(u, sm)));
}

// --- The node at a word ---------------------------------------------------------------------------

pub open spec fn both(a: K, b: K) -> K {
    |j: int, o: Seq<Item>| or(a(j, o), b(j, o))
}

pub proof fn run_both(p: P, t: Seq<u32>, i: int, a: K, b: K)
    ensures
        run(p, t, i, both(a, b)) == or(run(p, t, i, a), run(p, t, i, b)),
{
    reveal(run);
    let l = run(p, t, i, both(a, b));
    let r = or(run(p, t, i, a), run(p, t, i, b));
    assert forall|out: Seq<Item>| #[trigger] l(out) == r(out) by {
        if run(p, t, i, a)(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] p(t, i, j, o) && a(j, o)(out);
            assert(both(a, b)(j, o)(out));
        }
        if run(p, t, i, b)(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] p(t, i, j, o) && b(j, o)(out);
            assert(both(a, b)(j, o)(out));
        }
        if l(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] p(t, i, j, o) && both(a, b)(j, o)(out);
        }
    }
    assert(l =~= r);
}

pub open spec fn no_k() -> K {
    |j: int, o: Seq<Item>| none()
}

/// After a node at `q`, if it is a key of a mapping at the column `col`.
pub open spec fn key_if(col: Option<int>, t: Seq<u32>, q: int, k: K) -> K {
    match col {
        Some(w) => block_key(w, t, q, map_more(w, t, wrapped(nodes_as_mapping(), k))),
        None => no_k(),
    }
}

pub open spec fn col_ok(col: Option<int>) -> bool {
    col is Some ==> col->0 >= 0
}

pub proof fn lemma_block_key_over(w: int, n: int, t: Seq<u32>, q: int, k: K)
    requires
        n >= 0,
        w >= 0,
    ensures
        over(false, n, t, block_key(w, t, q, k)),
{
    let m = block_key(w, t, q, k);
    assert forall|j: int, x: Node|
        inside(t, j) && (glued(t, j) || (is_yaml(x) && goes_on(false, n, t, j))) implies #[trigger] m(
        j,
        seq![Item::Node(x)],
    ) == none() by {
        let z = wend(t, j);
        lemma_cend(whites(), t, j);
        lemma_line_solid(t, j);
        lemma_before_break(t, j);
        if z < t.len() && t[z] == 0x3A {
            assert(rest_of_line(t, j) is None);
            if plain_next(false, n, t, j) is Some {
                lemma_plain_next_separated(false, n, t, j);
            }
            if z + 1 < t.len() && is_ns_char(t[z + 1]) {
                lemma_value_gap(w, t, z + 1, pre(seq![Item::Node(x)], k));
            }
        }
    }
}

pub proof fn lemma_key_if_over(col: Option<int>, n: int, t: Seq<u32>, q: int, k: K)
    requires
        n >= 0,
        col_ok(col),
    ensures
        over(false, n, t, key_if(col, t, q, k)),
{
    if col is Some {
        lemma_block_key_over(
            col->0,
            n,
            t,
            q,
            map_more(col->0, t, wrapped(nodes_as_mapping(), k)),
        );
    }
}

/// A mapping starts at `q` with a node as its first key.
pub proof fn lemma_map_if(col: Option<int>, n: int, t: Seq<u32>, q: int, k: K)
    requires
        0 <= q <= t.len(),
        n >= 0,
        col_ok(col),
        !mark(0x3F, t, q),
        !mark(0x3A, t, q),
    ensures
        map_if(col, t, q, k) == node_rest(false, n, t, q, key_if(col, t, q, k)),
        map_if(col, t, q, k) == run(node_part(false, n), t, q, key_if(col, t, q, k)),
{
    lemma_key_if_over(col, n, t, q, k);
    run_flow_node(false, n, t, q, key_if(col, t, q, k));
    if col is Some {
        lemma_map_at(col->0, n, t, q, k);
    } else {
        run_none(node_part(false, n), t, q, no_k());
    }
}

} // verus!
