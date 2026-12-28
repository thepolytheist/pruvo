//! What the state machine for block nodes needs to know about the goals of `coll`, `after` and `word`: what can
//! follow an entry of a block collection, and which properties go with which node.

#[cfg(verus_only)]
use crate::after::*;
#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::block::*;
#[cfg(verus_only)]
use crate::coll::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::goals::*;
#[cfg(verus_only)]
use crate::lines::*;
#[cfg(verus_only)]
use crate::mflow::Open;
#[cfg(verus_only)]
use crate::node::*;
#[cfg(verus_only)]
use crate::props::*;
#[cfg(verus_only)]
use crate::rest::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use crate::scalars::*;
#[cfg(verus_only)]
use crate::tok::*;
#[cfg(verus_only)]
use crate::word::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::Ctx;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

pub proof fn lemma_below_wrapped(w: int, seq: bool, t: Seq<u32>, k: K, h: spec_fn(Seq<Item>, Item) -> bool)
    requires
        below(w, seq, t, k),
    ensures
        below(w, seq, t, wrapped(h, k)),
{
    lemma_absorbs_wrapped(h, t, k);
    assert forall|p: int, o: Seq<Item>|
        has_text(t, p) && (spaces(t, p) > w || (spaces(t, p) == w && (!seq || mark(0x2D, t, p + w)))) implies
        #[trigger] wrapped(h, k)(p, o) == none() by {
        lemma_none_wrapped(h, k, p, o);
    }
}

/// A block collection at the column `w` in a node before `k`, with the properties `po`.
pub proof fn lemma_enter(seq: bool, n: int, c: Ctx, w: int, t: Seq<u32>, k: K, po: Seq<Item>)
    requires
        level(n, c is BlockOut, t, k),
        w >= first_column(seq, n, c),
    ensures
        below(w, seq, t, with_items(po, k)),
{
    lemma_below(seq, n, c, w, t, k, props_and_node());
    lemma_below_pre(w, seq, t, wrapped(props_and_node(), k), po);
}

/// What an open block collection waits for.
#[derive(Clone, Copy)]
pub enum Wait {
    /// An entry of a sequence.
    Item,
    /// A key after a `?`.
    Asked,
    /// A value.
    Val,
}

/// What follows an entry of a collection at the column `w`.
pub open spec fn more_k(map: bool, w: int, t: Seq<u32>, ck: K) -> K {
    if map {
        map_more(w, t, wrapped(nodes_as_mapping(), ck))
    } else {
        seq_more(w, t, wrapped(nodes_as_sequence(), ck))
    }
}

/// What follows the node that is read next in it.
pub open spec fn block_k(map: bool, wait: Wait, w: int, t: Seq<u32>, g: Open) -> K {
    let k = pre(g.got.items(), more_k(map, w, t, g.ck));
    match wait {
        Wait::Item => k,
        Wait::Asked => explicit_value(w, t, k),
        Wait::Val => pre(seq![Item::Node(g.key)], k),
    }
}

pub proof fn lemma_block_level(map: bool, wait: Wait, w: int, t: Seq<u32>, g: Open)
    requires
        w >= 0,
        below(w, !map, t, g.ck),
        map == !(wait is Item),
    ensures
        level(w, map, t, block_k(map, wait, w, t, g)),
        below(w, !map, t, wrapped(as_collection(map), g.ck)),
{
    let u = wrapped(as_collection(map), g.ck);
    lemma_below_wrapped(w, !map, t, g.ck, as_collection(map));
    let k = pre(g.got.items(), more_k(map, w, t, g.ck));
    if map {
        lemma_map_level(w, t, u);
        lemma_explicit_level(w, t, u, g.got.items());
    } else {
        lemma_seq_level(w, t, u);
    }
    lemma_level_pre(w, map, t, more_k(map, w, t, g.ck), g.got.items());
    lemma_level_pre(w, map, t, k, seq![Item::Node(g.key)]);
}

/// Nothing after a word could have been part of its flow node.
pub proof fn lemma_word_over(
    n: int,
    c: Ctx,
    t: Seq<u32>,
    total: Option<Seq<Item>>,
    own: Seq<Item>,
    col: Option<int>,
    q0: int,
    w: K,
    k: K,
)
    requires
        n >= -1,
        level(n, c is BlockOut, t, k),
        col_ok(col),
        is_props(own),
        total is Some ==> is_props(total->0),
    ensures
        over(false, n + 1, t, node_or_key(t, total, own, key_if(col, t, q0, w), k)),
{
    let key = key_if(col, t, q0, w);
    let b = dress(own, key);
    let a = match total {
        Some(po) => flow_end(t, po, k),
        None => no_k(),
    };
    lemma_comments_over(n, c is BlockOut, t, k);
    lemma_key_if_over(col, n + 1, t, q0, w);
    lemma_dress_over(false, n + 1, t, own, key);
    if total is Some {
        lemma_dress_over(false, n + 1, t, total->0, comments_k(t, k));
    }
    let m = node_or_key(t, total, own, key, k);
    assert forall|j: int, x: Node|
        inside(t, j) && (glued(t, j) || (is_yaml(x) && goes_on(false, n + 1, t, j))) implies #[trigger] m(
        j,
        seq![Item::Node(x)],
    ) == none() by {
        let o = seq![Item::Node(x)];
        assert(a(j, o) == none());
        assert(b(j, o) == none());
        assert(m(j, o) == or(a(j, o), b(j, o)));
    }
}

/// After the node at a word: it ends its line and is all of the node, or it is a key.
pub proof fn lemma_word_end(
    t: Seq<u32>,
    j: int,
    x: Node,
    total: Option<Seq<Item>>,
    own: Seq<Item>,
    col: Option<int>,
    q0: int,
    w: K,
    k: K,
)
    requires
        inside(t, j),
        is_props(own),
        total is Some ==> is_props(total->0),
    ensures
        node_or_key(t, total, own, key_if(col, t, q0, w), k)(j, seq![Item::Node(x)]) == match after_comments(
            t,
            j,
        ) {
            Some(p) => match total {
                Some(po) => k(p, seq![Item::Node(given(x, po))]),
                None => none(),
            },
            None => key_if(col, t, q0, w)(j, seq![Item::Node(given(x, own))]),
        },
{
    let key = key_if(col, t, q0, w);
    let o = seq![Item::Node(x)];
    lemma_with_items(own, key, j, x);
    if total is Some {
        lemma_with_items(total->0, comments_k(t, k), j, x);
    }
    lemma_cend(whites(), t, j);
    if after_comments(t, j) is Some {
        lemma_prop_ends(0, t, j);
        lemma_line_solid(t, j);
        lemma_key_if(col, t, q0, w, j, seq![Item::Node(given(x, own))]);
        assert(key(j, seq![Item::Node(given(x, own))]) == none());
    }
}

/// `x` with the properties `po`, if there are any.
pub open spec fn given(x: Node, po: Seq<Item>) -> Node {
    if po.len() == 0 {
        x
    } else {
        with_props(x, props_of(po))
    }
}

/// The properties of a node, those before the line of its word and those on it.
pub open spec fn sum(po: Seq<Item>, own: Seq<Item>) -> Option<Seq<Item>> {
    if is_props(po + own) {
        Some(po + own)
    } else {
        None
    }
}

pub proof fn lemma_sum_one(po: Seq<Item>, x: Item)
    requires
        is_props(po),
        x is Tag || x is Anchor,
    ensures
        and_prop(Some(po), x) == sum(po, seq![x]),
        is_props(seq![x]),
{
    assert(po + seq![x] =~= po.push(x));
    if fits(po, x) {
        lemma_push_props(po, x);
    } else {
        lemma_no_fit(po, x);
    }
}

proof fn lemma_no_fit(po: Seq<Item>, x: Item)
    requires
        is_props(po),
        !fits(po, x),
        x is Tag || x is Anchor,
    ensures
        !is_props(po.push(x)),
{
    lemma_props_len(po);
    let s = po.push(x);
    if po.len() == 1 {
        assert(s[0] == po[0] && s[1] == x);
        assert(s.len() == 2);
    } else {
        assert(s.len() > 2);
    }
}

pub proof fn lemma_sum_more(po: Seq<Item>, own: Seq<Item>, x: Item)
    requires
        is_props(po),
        is_props(own),
        fits(own, x),
        x is Tag || x is Anchor,
    ensures
        and_prop(sum(po, own), x) == sum(po, own.push(x)),
        is_props(own.push(x)),
{
    let s = po + own;
    lemma_push_props(own, x);
    assert(po + own.push(x) =~= s.push(x));
    if is_props(s) {
        if fits(s, x) {
            lemma_push_props(s, x);
        } else {
            lemma_no_fit(s, x);
        }
    } else {
        lemma_props_len(po);
        lemma_props_len(own);
        if is_props(s.push(x)) {
            assert(s.push(x).len() <= 2);
            if po.len() == 0 {
                assert(s =~= own);
            } else if own.len() == 0 {
                assert(s =~= po);
            } else {
                assert(false);
            }
        }
    }
}

/// `sum` is what `lemma_props_next` asks for.
pub proof fn lemma_sum_ok(po: Seq<Item>, own: Seq<Item>)
    requires
        is_props(po),
        is_props(own),
        own.len() > 0,
    ensures
        props_ok(sum(po, own), own),
{
    let s = po + own;
    lemma_props_len(po);
    lemma_props_len(own);
    if is_props(s) {
        assert forall|x: Item| #[trigger] fits(s, x) implies fits(own, x) by {
            assert(s.len() == 1);
            assert(s =~= own);
        }
    }
}

} // verus!
