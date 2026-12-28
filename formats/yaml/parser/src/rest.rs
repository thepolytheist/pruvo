//! The rest of a block node, from the text that comes next: [196] to [201].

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

/// What follows a flow node with the properties `po` in a block.
pub open spec fn flow_end(t: Seq<u32>, po: Seq<Item>, k: K) -> K {
    if po.len() == 0 {
        comments_k(t, k)
    } else {
        with_items(po, comments_k(t, k))
    }
}

/// A mapping at the column `col`, if one can start.
pub open spec fn map_if(col: Option<int>, t: Seq<u32>, q: int, k: K) -> Goal {
    match col {
        Some(w) => map_at(w, t, q, k),
        None => none(),
    }
}

/// The rest of a block node whose next character is at `q`, after the properties `po`, given that no
/// other property of the node follows. `col` is the column of `q` if a collection can start there.
pub open spec fn rest_at(
    n: int,
    t: Seq<u32>,
    q: int,
    po: Seq<Item>,
    col: Option<int>,
    k: K,
) -> Goal {
    if t[q] == 0x7C || t[q] == 0x3E {
        match block_scalar_at(n, t, q) {
            Some((j, x)) => with_items(po, k)(j, seq![Item::Node(scalar_of(x, false))]),
            None => none(),
        }
    } else if mark(0x2D, t, q) {
        match col {
            Some(w) => seq_at(w, t, q, with_items(po, k)),
            None => none(),
        }
    } else if t[q] == 0x26 || t[q] == 0x21 {
        map_if(col, t, q, with_items(po, k))
    } else if t[q] == 0x2A {
        or(
            map_if(col, t, q, with_items(po, k)),
            when(po.len() == 0, node_rest(false, n + 1, t, q, comments_k(t, k))),
        )
    } else {
        or(
            map_if(col, t, q, with_items(po, k)),
            content_rest(false, n + 1, t, q, flow_end(t, po, k)),
        )
    }
}

/// The same, where the line at `p` is the next one with text, or the end.
pub open spec fn rest_line(n: int, c: Ctx, t: Seq<u32>, p: int, po: Seq<Item>, k: K) -> Goal {
    let s = spaces(t, p) as int;
    let q = wend(t, p);
    if solid(t, q) && s > n {
        rest_at(
            n,
            t,
            q,
            po,
            if q == p + s {
                Some(s)
            } else {
                None
            },
            k,
        )
    } else if c is BlockOut && mark_at(0x2D, n, t, p) {
        seq_at(n, t, p + n, with_items(po, k))
    } else {
        when(po.len() > 0, k(p, seq![Item::Node(with_props(empty_scalar(), props_of(po)))]))
    }
}

/// The same, right after the properties, or after the indicator before the node.
pub open spec fn rest_next(n: int, c: Ctx, t: Seq<u32>, j: int, po: Seq<Item>, k: K) -> Goal {
    match after_comments(t, j) {
        None => when(
            wend(t, j) > j && solid(t, wend(t, j)),
            rest_at(n, t, wend(t, j), po, None, k),
        ),
        Some(p) => rest_line(n, c, t, p, po, k),
    }
}

/// Where a block node can be read from.
pub open spec fn node_pos(n: int, c: Ctx, t: Seq<u32>, j: int, po: Seq<Item>) -> bool {
    &&& 0 <= j <= t.len()
    &&& n >= -1
    &&& c is BlockIn || c is BlockOut
    &&& c is BlockOut ==> n >= 0
    &&& starts_line(t, j) ==> n == -1
    &&& is_props(po)
    &&& po.len() > 0 ==> inside(t, j)
}

pub proof fn lemma_after_comments(t: Seq<u32>, j: int)
    requires
        0 <= j <= t.len(),
    ensures
        after_comments(t, j) is Some ==> line_or_end(t, after_comments(t, j)->0) && j <= after_comments(
            t,
            j,
        )->0 && (rest_of_line(t, after_comments(t, j)->0) is None || after_comments(t, j)->0 == t.len()),
        after_comments(t, j) is None ==> rest_of_line(t, j) is None && !starts_line(t, j),
{
    lemma_before_break(t, j);
    if starts_line(t, j) {
        lemma_skip_lines(t, j);
    } else if rest_of_line(t, j) is Some {
        lemma_skip_lines(t, rest_of_line(t, j)->0);
    }
}

/// Where the next word is.
pub proof fn lemma_next_word(n: int, t: Seq<u32>, j: int)
    requires
        0 <= j <= t.len(),
        n >= -1,
        starts_line(t, j) ==> n == -1,
    ensures
        separated(n + 1, t, j) == match after_comments(t, j) {
            None => if wend(t, j) > j {
                Some(wend(t, j))
            } else {
                None
            },
            Some(p) => if spaces(t, p) > n {
                Some(wend(t, p))
            } else {
                None
            },
        },
{
    lemma_cend(whites(), t, j);
    if starts_line(t, j) && rest_of_line(t, j) is None {
        assert(skip_lines(t, j) == j);
    }
}

pub open spec fn collection_at(n: int, c: Ctx, t: Seq<u32>, p: int, k: K) -> Goal {
    or(
        when(
            spaces(t, p) > n || (c is BlockOut && spaces(t, p) == n),
            seq_at(spaces(t, p) as int, t, p + spaces(t, p), k),
        ),
        when(spaces(t, p) > n, map_at(spaces(t, p) as int, t, p + spaces(t, p), k)),
    )
}

proof fn run_collection_part(n: int, c: Ctx, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        n >= -1,
        c is BlockIn || c is BlockOut,
        c is BlockOut ==> n >= 0,
    ensures
        run(collection_part(n, c), t, p, k) == collection_at(n, c, t, p, k),
        !solid(t, p + spaces(t, p)) ==> collection_at(n, c, t, p, k) == none(),
{
    let a = seq_space_with(p_s_l_block_indented(), n, c);
    let b = l_block_mapping_with(p_s_l_block_node(), p_s_l_block_indented(), n);
    let s = spaces(t, p) as int;
    lemma_spaces(t, p);
    run_alt(a, b, t, p, k);
    run_block_sequence(
        if c is BlockOut {
            n - 1
        } else {
            n
        },
        t,
        p,
        k,
    );
    run_block_mapping(n, t, p, k);
    if !solid(t, p + s) {
        lemma_map_at(s, 0, t, p + s, k);
    }
}

/// Where a mapping can start.
pub proof fn lemma_map_at(w: int, n: int, t: Seq<u32>, x: int, k: K)
    requires
        0 <= x <= t.len(),
        w >= 0,
        n >= 0,
    ensures
        map_at(w, t, x, k) == map_entry_at(
            w,
            n,
            t,
            x,
            map_more(w, t, wrapped(nodes_as_mapping(), k)),
        ),
        !(mark(0x3F, t, x) || mark(0x3A, t, x) || node_start(false, t, x)) ==> map_at(w, t, x, k)
            == none(),
{
    let m = map_more(w, t, wrapped(nodes_as_mapping(), k));
    run_map_entry_at(w, n, t, x, m);
    if !(mark(0x3F, t, x) || mark(0x3A, t, x) || node_start(false, t, x)) {
        crate::flow::lemma_node_refuses(false, n, t, x, block_key(w, t, x, m));
    }
}

proof fn lemma_rest_collection(n: int, c: Ctx, t: Seq<u32>, j: int, po: Seq<Item>, k: K)
    requires
        node_pos(n, c, t, j, po),
    ensures
        rest_collection(n, c, t, j, po, k) == match after_comments(t, j) {
            None => none(),
            Some(p) => collection_at(n, c, t, p, with_items(po, k)),
        },
{
    let w = with_items(po, k);
    let b = collection_part(n, c);
    let v = then(b, t, w);
    run_cat(p_s_l_comments(), b, t, j, w);
    assert(absorbs(t, v)) by {
        assert forall|i: int|
            0 <= i <= t.len() && (starts_line(t, i) || i == t.len()) && #[trigger] rest_of_line(t, i)
                is Some implies or(v(i, e()), v(rest_of_line(t, i)->0, e())) == v(
            rest_of_line(t, i)->0,
            e(),
        ) by {
            run_collection_part(n, c, t, i, pre(e(), w));
            lemma_blank_line(t, i);
            lemma_spaces(t, i);
            if solid(t, i + spaces(t, i)) {
                lemma_wend_from(t, i, i + spaces(t, i));
            }
        }
    }
    run_s_l_comments(t, j, v);
    lemma_after_comments(t, j);
    if after_comments(t, j) is Some {
        run_collection_part(n, c, t, after_comments(t, j)->0, w);
    }
}

proof fn lemma_rest_scalar(n: int, t: Seq<u32>, j: int, po: Seq<Item>, k: K)
    requires
        0 <= j <= t.len(),
        n >= -1,
        absorbs_all(t, k),
    ensures
        rest_scalar(n, t, j, po, k) == match separated(n + 1, t, j) {
            None => none(),
            Some(q) => when(
                q < t.len() && (t[q] == 0x7C || t[q] == 0x3E),
                rest_at(n, t, q, po, None, k),
            ),
        },
{
    let w = with_items(po, k);
    let u = wrapped(props_and_node(), k);
    lemma_absorbs_wrapped(props_and_node(), t, k);
    lemma_absorbs_pre(t, u, po);
    run_cat(p_s_separate_lines(n + 1), scalars_part(n), t, j, w);
    lemma_scalars_refuse(n, t, w);
    run_separate_lines(n + 1, t, j, then(scalars_part(n), t, w));
    lemma_separated(n + 1, t, j);
    if separated(n + 1, t, j) is Some {
        run_block_scalars(n, t, separated(n + 1, t, j)->0, w);
    }
}

proof fn lemma_rest_flow(n: int, out: bool, t: Seq<u32>, j: int, po: Seq<Item>, k: K)
    requires
        0 <= j <= t.len(),
        n >= -1,
        is_props(po),
        po.len() > 0 ==> inside(t, j),
        level(n, out, t, k),
    ensures
        rest_flow(n, t, j, po, k) == if po.len() == 0 {
            match separated(n + 1, t, j) {
                None => none(),
                Some(q) => when(
                    q < t.len() && t[q] != 0x26 && t[q] != 0x21,
                    node_rest(false, n + 1, t, q, comments_k(t, k)),
                ),
            }
        } else {
            after_props(false, n + 1, t, j, po, comments_k(t, k))
        },
{
    let kc = comments_k(t, k);
    if po.len() == 0 {
        run_cat(p_s_separate_lines(n + 1), bare_part(n), t, j, kc);
        lemma_bare_refuses(n, t, kc);
        run_separate_lines(n + 1, t, j, then(bare_part(n), t, kc));
        lemma_separated(n + 1, t, j);
        if separated(n + 1, t, j) is Some {
            run_bare(n, t, separated(n + 1, t, j)->0, kc);
        }
    } else {
        lemma_comments_over(n, out, t, k);
        run_props_rest(false, n + 1, t, j, po, kc);
    }
}

/// The rest of a block node, from the text that comes next.
pub proof fn lemma_rest(n: int, c: Ctx, t: Seq<u32>, j: int, po: Seq<Item>, k: K)
    requires
        node_pos(n, c, t, j, po),
        level(n, c is BlockOut, t, k),
    ensures
        rest(n, c, t, j, po, k) == rest_next(n, c, t, j, po, k),
{
    let kc = comments_k(t, k);
    let w = with_items(po, k);
    lemma_rest_collection(n, c, t, j, po, k);
    lemma_rest_scalar(n, t, j, po, k);
    lemma_rest_flow(n, c is BlockOut, t, j, po, k);
    lemma_after_comments(t, j);
    lemma_next_word(n, t, j);
    lemma_separated(n + 1, t, j);
    lemma_cend(whites(), t, j);
    let x = seq![Item::Node(with_props(empty_scalar(), props_of(po)))];
    match after_comments(t, j) {
        None => {
            assert(kc(j, x) == none());
        },
        Some(p) => {
            let s = spaces(t, p) as int;
            let q = wend(t, p);
            assert(kc(j, x) == k(p, x));
            lemma_spaces(t, p);
            lemma_cend(whites(), t, p);
            lemma_wend_from(t, p, p + s);
            run_collection_part(n, c, t, p, w);
            if solid(t, q) {
                if q == p + s {
                    lemma_map_at(s, n + 1, t, q, w);
                } else {
                    assert(!solid(t, p + s)) by {
                        if solid(t, p + s) {
                            assert(wend(t, p + s) == p + s);
                        }
                    }
                }
            } else if solid(t, p + s) {
                assert(wend(t, p + s) == p + s);
            }
        },
    }
}

} // verus!
