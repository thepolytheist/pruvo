//! One reading at most, for block nodes. It goes on from [`crate::one`], and follows the steps of
//! [`crate::mblock`].

#[cfg(verus_only)]
use crate::after::*;
#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::bgoals::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::block::*;
#[cfg(verus_only)]
use crate::coll::*;
#[cfg(verus_only)]
use crate::content::*;
#[cfg(verus_only)]
use crate::entry::empty_item;
#[cfg(verus_only)]
use crate::fold::*;
#[cfg(verus_only)]
use crate::folded::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::lines::*;
#[cfg(verus_only)]
use crate::lit::{lemma_text_after, lines_of};
#[cfg(verus_only)]
use crate::mblock::lemma_after_mark;
#[cfg(verus_only)]
use crate::node::*;
#[cfg(verus_only)]
use crate::one::*;
#[cfg(verus_only)]
use crate::oneline::*;
#[cfg(verus_only)]
use crate::props::*;
#[cfg(verus_only)]
use crate::rest::*;
#[cfg(verus_only)]
use crate::run::K;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use crate::scalars::*;
#[cfg(verus_only)]
use crate::word::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::Chomp;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::Ctx;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::Item;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

// --- Block scalars --------------------------------------------------------------------------------

/// A block scalar ends where a line starts, or the text ends.
proof fn lemma_scalar_ends(n: int, t: Seq<u32>, i: int)
    requires
        0 <= i < t.len(),
        n >= -1,
    ensures
        block_scalar_at(n, t, i) is Some ==> i < (block_scalar_at(n, t, i)->0).0 && line_or_end(
            t,
            (block_scalar_at(n, t, i)->0).0,
        ),
{
    reveal(lines_of);
    if let Some((c, q, w)) = scalar_start(n, t, i + 1) {
        let lit = t[i] == 0x7C;
        run_block_scalar(|n: int, c: Chomp| p_l_literal_content(n, c), n, t, i + 1, no_k());
        lemma_text_after(w, t, q, lit);
        lemma_after_empties(false, w, t, q);
        lemma_trail_end(w, t, after_empties(false, w, t, q));
        if let Some((j, x)) = lines_of(lit, w, t, q) {
            if lit {
                lemma_next_text(w, t);
                lemma_text_line(w, t, q);
                let (c0, s, v) = text_line(w, t, q)->0;
                lemma_more(p_b_nb_literal_next(w), next_text(w, t), t, v);
            } else {
                lemma_folded_lines(w, t, q);
            }
            if scalar_end(w, c, t, j) is Some {
                let z = j + brk(t, j);
                if brk(t, j) > 0 {
                    lemma_brk_starts(t, j);
                }
                lemma_after_empties(false, w, t, z);
                lemma_trail_end(w, t, after_empties(false, w, t, z));
            }
        }
    }
}

// --- Collections ----------------------------------------------------------------------------------

/// After an entry of a sequence at the column `w`.
proof fn ones_seq_more(w: int, t: Seq<u32>, u: K, p0: int)
    requires
        w >= 0,
        p0 >= 0,
        below(w, true, t, u),
        ones_line(t, u, p0),
    ensures
        ones_line(t, seq_more(w, t, u), p0),
    decreases t.len() - p0, 2int,
{
    let k = seq_more(w, t, u);
    assert forall|p: int, o: Seq<Item>| p0 <= p && line_or_end(t, p) implies one(#[trigger] k(p, o)) by {
        lemma_seq_more(w, t, u, p, o);
        if mark_at(0x2D, w, t, p) {
            let j = p + w + 1;
            ones_seq_more(w, t, u, j);
            ones_pre(t, k, j, o);
            lemma_seq_level(w, t, u);
            lemma_level_pre(w, false, t, k, o);
            lemma_after_mark(0x2D, t, p + w);
            one_indented(w, Ctx::BlockIn, t, j, pre(o, k));
        }
    }
}

/// A sequence at the column `w`, whose first entry is at `x`.
proof fn one_seq(w: int, t: Seq<u32>, x: int, k: K)
    requires
        w >= 0,
        0 <= x < t.len(),
        below(w, true, t, k),
        ones_line(t, k, x + 1),
    ensures
        one(seq_at(w, t, x, k)),
    decreases t.len() - x, 3int,
{
    if mark(0x2D, t, x) {
        let h = nodes_as_sequence();
        let u = wrapped(h, k);
        lemma_collection_one(false);
        ones_wrapped(t, k, x + 1, h);
        lemma_below_wrapped(w, true, t, k, h);
        ones_seq_more(w, t, u, x + 1);
        lemma_seq_level(w, t, u);
        lemma_after_mark(0x2D, t, x);
        one_indented(w, Ctx::BlockIn, t, x + 1, seq_more(w, t, u));
    }
}

/// A node after a mark.
proof fn one_indented(n: int, c: Ctx, t: Seq<u32>, j: int, k: K)
    requires
        n >= 0,
        c is BlockIn || c is BlockOut,
        inside(t, j),
        !solid(t, j),
        level(n, c is BlockOut, t, k),
        ones_line(t, k, j),
    ensures
        one(run(indented_part(n, c), t, j, k)),
    decreases t.len() - j, 9int,
{
    lemma_prop_ends(0, t, j);
    run_indented(n, c, t, j, k);
    one_rest(n, c, t, j, e(), true, true, k);
}

/// A value after a `:`.
proof fn one_block_value(w: int, t: Seq<u32>, j: int, k: K)
    requires
        w >= 0,
        inside(t, j),
        level(w, true, t, k),
        ones_line(t, k, j),
    ensures
        one(value_goal(w, t, j, k)),
    decreases t.len() - j, 9int,
{
    lemma_prop_ends(0, t, j);
    run_value_goal(w, t, j, k);
    one_rest(w, Ctx::BlockOut, t, j, e(), true, false, k);
}

/// The entry of a mapping at `x`, where more entries, and then `u`, follow the items `o`.
proof fn one_map_entry(w: int, t: Seq<u32>, x: int, u: K, o: Seq<Item>)
    requires
        w >= 0,
        0 <= x < t.len(),
        below(w, false, t, u),
        ones_line(t, u, x + 1),
    ensures
        one(run(map_entry_part(w), t, x, pre(o, map_more(w, t, u)))),
    decreases t.len() - x, 1int,
{
    let m = map_more(w, t, u);
    let k = pre(o, m);
    run_map_entry_at(w, 0, t, x, k);
    ones_map_more(w, t, u, x + 1);
    ones_pre(t, m, x + 1, o);
    lemma_map_level(w, t, u);
    lemma_level_pre(w, true, t, m, o);
    if mark(0x3F, t, x) {
        let v = explicit_value(w, t, k);
        lemma_after_mark(0x3F, t, x);
        lemma_explicit_level(w, t, u, o);
        assert forall|p: int, q: Seq<Item>| x + 1 <= p && line_or_end(t, p) implies one(#[trigger] v(p, q)) by {
            if mark_at(0x3A, w, t, p) {
                let j = p + w + 1;
                lemma_after_mark(0x3A, t, p + w);
                ones_pre(t, k, j, q);
                lemma_level_pre(w, true, t, k, q);
                one_indented(w, Ctx::BlockOut, t, j, pre(q, k));
            }
        }
        one_indented(w, Ctx::BlockOut, t, x + 1, v);
    } else if mark(0x3A, t, x) {
        let y = seq![empty_item()];
        lemma_after_mark(0x3A, t, x);
        ones_pre(t, k, x + 1, y);
        lemma_level_pre(w, true, t, k, y);
        one_block_value(w, t, x + 1, pre(y, k));
    } else {
        ones_block_key(w, t, x, u, o, x + 1);
        lemma_block_key_over(w, 0, t, x, k);
        one_flow(false, 0, t, x, block_key(w, t, x, k));
    }
}

/// After a node that started at `q`, if it is a key.
proof fn ones_block_key(w: int, t: Seq<u32>, q: int, u: K, o: Seq<Item>, j0: int)
    requires
        w >= 0,
        0 <= j0,
        below(w, false, t, u),
        ones_line(t, u, j0),
    ensures
        ones(t, block_key(w, t, q, pre(o, map_more(w, t, u))), j0),
    decreases t.len() - j0, 4int,
{
    let m = map_more(w, t, u);
    let k = pre(o, m);
    let b = block_key(w, t, q, k);
    lemma_map_level(w, t, u);
    lemma_level_pre(w, true, t, m, o);
    assert forall|j: int, x: Seq<Item>| j0 <= j <= t.len() implies one(#[trigger] b(j, x)) by {
        let z = wend(t, j);
        lemma_cend(whites(), t, j);
        if z < t.len() && t[z] == 0x3A {
            ones_map_more(w, t, u, z + 1);
            ones_pre(t, m, z + 1, o);
            ones_pre(t, k, z + 1, x);
            lemma_level_pre(w, true, t, k, x);
            assert(inside(t, z + 1));
            one_block_value(w, t, z + 1, pre(x, k));
        }
    }
}

/// After an entry of a mapping at the column `w`.
proof fn ones_map_more(w: int, t: Seq<u32>, u: K, p0: int)
    requires
        w >= 0,
        p0 >= 0,
        below(w, false, t, u),
        ones_line(t, u, p0),
    ensures
        ones_line(t, map_more(w, t, u), p0),
    decreases t.len() - p0, 2int,
{
    let k = map_more(w, t, u);
    assert forall|p: int, o: Seq<Item>| p0 <= p && line_or_end(t, p) implies one(#[trigger] k(p, o)) by {
        lemma_map_more(w, t, u, p, o);
        if spaces(t, p) == w && solid(t, p + w) {
            one_map_entry(w, t, p + w, u, o);
        }
    }
}

/// A mapping at the column `w`, whose first entry is at `x`.
proof fn one_map(w: int, t: Seq<u32>, x: int, k: K)
    requires
        w >= 0,
        0 <= x < t.len(),
        below(w, false, t, k),
        ones_line(t, k, x + 1),
    ensures
        one(map_at(w, t, x, k)),
    decreases t.len() - x, 3int,
{
    let h = nodes_as_mapping();
    lemma_collection_one(true);
    ones_wrapped(t, k, x + 1, h);
    lemma_below_wrapped(w, false, t, k, h);
    one_map_entry(w, t, x, wrapped(h, k), e());
}

// --- Words ----------------------------------------------------------------------------------------

/// Where the word at `q0` of a node, with the properties `po` before its line, can be a key.
spec fn word_ok(n: int, c: Ctx, t: Seq<u32>, po: Seq<Item>, col: Option<int>, k: K) -> bool {
    &&& n >= -1
    &&& c is BlockIn || c is BlockOut
    &&& c is BlockOut ==> n >= 0
    &&& is_props(po)
    &&& level(n, c is BlockOut, t, k)
    &&& col is Some ==> col->0 > n
}

/// What can follow the node at a word at `q0`.
proof fn ones_node_or_key(
    n: int,
    c: Ctx,
    t: Seq<u32>,
    po: Seq<Item>,
    total: Option<Seq<Item>>,
    own: Seq<Item>,
    col: Option<int>,
    q0: int,
    k: K,
    j0: int,
)
    requires
        word_ok(n, c, t, po, col, k),
        0 <= q0 < j0,
        ones_line(t, k, j0),
    ensures
        ones_word(t, key_if(col, t, q0, with_items(po, k)), j0),
        ones_word(t, node_or_key(t, total, own, key_if(col, t, q0, with_items(po, k)), k), j0),
    decreases t.len() - j0, 5int,
{
    let w = with_items(po, k);
    let key = key_if(col, t, q0, w);
    let g = node_or_key(t, total, own, key, k);
    ones_items(t, k, j0, po);
    if let Some(v) = col {
        let h = nodes_as_mapping();
        lemma_enter(false, n, c, v, t, k, po);
        lemma_collection_one(true);
        ones_wrapped(t, w, j0, h);
        lemma_below_wrapped(v, false, t, w, h);
        ones_block_key(v, t, q0, wrapped(h, w), e(), j0);
    }
    let l = if own.len() == 0 {
        key
    } else {
        with_items(own, key)
    };
    ones_items(t, key, j0, own);
    assert forall|j: int, o: Seq<Item>| j0 <= j && inside(t, j) implies one(#[trigger] g(j, o)) by {
        let ck = comments_k(t, k);
        lemma_after_comments(t, j);
        lemma_prop_ends(0, t, j);
        if after_comments(t, j) is Some {
            // A key does not end its line.
            lemma_line_solid(t, j);
            assert forall|x: Seq<Item>| #[trigger] key(j, x) == none() by {
                lemma_key_if(col, t, q0, w, j, x);
            }
            if own.len() > 0 {
                lemma_none_wrapped(props_and_node(), key, j, own + o);
            }
            assert(l(j, o) == none());
            if let Some(tp) = total {
                let p = after_comments(t, j)->0;
                assert forall|x: Seq<Item>| one(#[trigger] ck(j, x)) by {
                    assert(ck(j, x) == k(p, x));
                }
                if tp.len() > 0 {
                    lemma_props_one();
                    one_wrapped(ck, props_and_node(), j, tp + o);
                }
            }
        } else {
            assert forall|x: Seq<Item>| #[trigger] ck(j, x) == none() by {}
            if let Some(tp) = total {
                if tp.len() > 0 {
                    lemma_none_wrapped(props_and_node(), ck, j, tp + o);
                }
            }
        }
    }
}

/// The content at `q` of a node whose word starts at `q0`.
proof fn one_word_content(
    n: int,
    c: Ctx,
    t: Seq<u32>,
    q: int,
    po: Seq<Item>,
    total: Option<Seq<Item>>,
    own: Seq<Item>,
    col: Option<int>,
    q0: int,
    k: K,
)
    requires
        word_ok(n, c, t, po, col, k),
        0 <= q0 <= q < t.len(),
        is_props(own),
        total is Some ==> is_props(total->0),
        ones_line(t, k, q + 1),
    ensures
        one(
            content_rest(
                false,
                n + 1,
                t,
                q,
                node_or_key(t, total, own, key_if(col, t, q0, with_items(po, k)), k),
            ),
        ),
    decreases t.len() - q, 4int,
{
    let w = with_items(po, k);
    ones_node_or_key(n, c, t, po, total, own, col, q0, k, q + 1);
    lemma_word_over(n, c, t, total, own, col, q0, w, k);
    one_content(false, n + 1, t, q, node_or_key(t, total, own, key_if(col, t, q0, w), k));
}

/// The rest of a node at the word at `q`.
proof fn one_word(
    n: int,
    c: Ctx,
    t: Seq<u32>,
    q: int,
    po: Seq<Item>,
    col: Option<int>,
    k: K,
)
    requires
        word_ok(n, c, t, po, col, k),
        solid(t, q),
        ones_line(t, k, q + 1),
    ensures
        one(word_next(n, c, t, q, po, col, k)),
    decreases t.len() - q, 5int,
{
    let w = with_items(po, k);
    ones_items(t, k, q + 1, po);
    if let Some(v) = col {
        lemma_enter(false, n, c, v, t, k, po);
        lemma_enter(true, n, c, v, t, k, po);
    }
    if t[q] == 0x7C || t[q] == 0x3E {
        lemma_scalar_ends(n, t, q);
    } else if mark(0x2D, t, q) {
        if let Some(v) = col {
            one_seq(v, t, q, w);
        }
    } else if mark(0x3F, t, q) || mark(0x3A, t, q) {
        if let Some(v) = col {
            one_map(v, t, q, w);
        }
    } else if t[q] == 0x26 || t[q] == 0x21 {
        if let Some((j, x)) = prop_at(t, q) {
            lemma_prop_at(t, q);
            lemma_prop_kind(t, q);
            lemma_sum_one(po, x);
            one_props(n, c, t, j, po, seq![x], col, q, k);
        }
    } else if t[q] == 0x2A {
        lemma_cend(names(), t, q + 1);
        let total = if po.len() == 0 {
            Some(po)
        } else {
            None
        };
        ones_node_or_key(n, c, t, po, total, e(), col, q, k, q + 1);
    } else {
        one_word_content(n, c, t, q, po, Some(po), e(), col, q, k);
    }
}

/// The rest of a node after the properties `own`, which end at `j`, on the line of its word at `q0`.
proof fn one_props(
    n: int,
    c: Ctx,
    t: Seq<u32>,
    j: int,
    po: Seq<Item>,
    own: Seq<Item>,
    col: Option<int>,
    q0: int,
    k: K,
)
    requires
        word_ok(n, c, t, po, col, k),
        is_props(own),
        own.len() > 0,
        0 <= q0 < j,
        inside(t, j),
        ones_line(t, k, j),
    ensures
        one(props_goal(n, c, t, j, sum(po, own), own, key_if(col, t, q0, with_items(po, k)), k)),
    decreases t.len() - j, 8int,
{
    let w = with_items(po, k);
    let key = key_if(col, t, q0, w);
    let total = sum(po, own);
    let q = wend(t, j);
    lemma_prop_ends(0, t, j);
    lemma_sum_ok(po, own);
    lemma_props_next(n, c, t, j, total, own, col, q0, w, k);
    lemma_cend(whites(), t, j);
    ones_node_or_key(n, c, t, po, total, own, col, q0, k, j);
    if after_comments(t, j) is Some {
        if let Some(tp) = total {
            one_rest(n, c, t, j, tp, false, false, k);
        }
    } else if q == j || q >= t.len() {
    } else if t[q] == 0x7C || t[q] == 0x3E {
        if let Some(tp) = total {
            ones_items(t, k, j, tp);
            lemma_scalar_ends(n, t, q);
        }
    } else if t[q] == 0x26 || t[q] == 0x21 {
        if let Some((j2, x)) = prop_at(t, q) {
            if fits(own, x) {
                lemma_prop_at(t, q);
                lemma_prop_kind(t, q);
                lemma_sum_more(po, own, x);
                one_props(n, c, t, j2, po, own.push(x), col, q0, k);
            }
        }
    } else if node_start(false, t, q) {
        one_word_content(n, c, t, q, po, total, own, col, q0, k);
    }
}

// --- Nodes ----------------------------------------------------------------------------------------

/// The rest of a block node.
pub proof fn one_rest(
    n: int,
    c: Ctx,
    t: Seq<u32>,
    j: int,
    po: Seq<Item>,
    opt: bool,
    compact: bool,
    k: K,
)
    requires
        node_pos(n, c, t, j, po),
        level(n, c is BlockOut, t, k),
        opt || compact ==> po.len() == 0,
        compact ==> !starts_line(t, j) && !solid(t, j),
        ones_line(t, k, j),
    ensures
        one(node_goal(n, c, t, j, po, opt, compact, k)),
    decreases t.len() - j, 6int,
{
    lemma_node_next(n, c, t, j, po, opt, compact, k);
    lemma_after_comments(t, j);
    match after_comments(t, j) {
        None => {
            let q = wend(t, j);
            lemma_cend(whites(), t, j);
            if q > j && solid(t, q) {
                let col = if compact && q == j + spaces(t, j) {
                    Some(n + 1 + spaces(t, j))
                } else {
                    None
                };
                one_word(n, c, t, q, po, col, k);
            }
        },
        Some(p) => {
            let s = spaces(t, p) as int;
            let q = wend(t, p);
            lemma_cend(whites(), t, p);
            if solid(t, q) && s > n {
                let col = if q == p + s {
                    Some(s)
                } else {
                    None
                };
                one_word(n, c, t, q, po, col, k);
            } else if c is BlockOut && mark_at(0x2D, n, t, p) {
                lemma_enter(true, n, c, n, t, k, po);
                ones_items(t, k, p + n + 1, po);
                one_seq(n, t, p + n, with_items(po, k));
            }
        },
    }
}

} // verus!
