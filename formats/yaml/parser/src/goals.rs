//! What the state machine for flow nodes needs to know about the goals of `flow` and `entry`: how the items
//! read so far go into a collection, and that nothing after a node could have been part of it.

#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::entry::*;
#[cfg(verus_only)]
use crate::flow::*;
#[cfg(verus_only)]
use crate::lines::as_scalar;
#[cfg(verus_only)]
use crate::node::*;
#[cfg(verus_only)]
use crate::plain::*;
#[cfg(verus_only)]
use crate::props::*;
#[cfg(verus_only)]
use crate::quoted::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use crate::tok::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

// --- Collections ----------------------------------------------------------------------------------

pub proof fn lemma_nodes_inj(a: Seq<Node>, b: Seq<Node>)
    requires
        nodes(a) == nodes(b),
    ensures
        a == b,
{
    assert(a.len() == nodes(a).len() && b.len() == nodes(b).len());
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        assert(nodes(a)[i] == Item::Node(a[i]));
        assert(nodes(b)[i] == Item::Node(b[i]));
    }
    assert(a =~= b);
}

pub proof fn lemma_keys_inj(a: Seq<Entry>, b: Seq<Entry>)
    requires
        keys_and_values(a) == keys_and_values(b),
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() == 0 || b.len() == 0 {
        assert(keys_and_values(a).len() == keys_and_values(b).len());
        assert(a.len() > 0 ==> keys_and_values(a).len() >= 2);
        assert(b.len() > 0 ==> keys_and_values(b).len() >= 2);
        assert(a =~= b);
    } else {
        let x = keys_and_values(a);
        let y = keys_and_values(b);
        assert(x[0] == a[0].key && y[0] == b[0].key && x[1] == a[0].value && y[1] == b[0].value);
        assert(x.skip(2) =~= keys_and_values(a.drop_first()));
        assert(y.skip(2) =~= keys_and_values(b.drop_first()));
        lemma_keys_inj(a.drop_first(), b.drop_first());
        assert(a =~= seq![a[0]] + a.drop_first());
        assert(b =~= seq![b[0]] + b.drop_first());
    }
}

/// The items read make one collection.
pub proof fn lemma_collect(g: Got, k: K, j: int)
    ensures
        wrapped(as_collection(g is Entries), k)(j, g.items()) == k(j, seq![Item::Node(g.node())]),
{
    let map = g is Entries;
    let w = as_collection(map);
    let x = Item::Node(g.node());
    assert(w(g.items(), x));
    assert forall|y: Item| #[trigger] w(g.items(), y) implies y == x by {
        match g {
            Got::Nodes(ns) => {
                let ms = choose|ms: Seq<Node>|
                    g.items() == #[trigger] nodes(ms) && y == Item::Node(
                        Node::Sequence { props: no_props(), nodes: ms },
                    );
                lemma_nodes_inj(ns, ms);
            },
            Got::Entries(es) => {
                let ms = choose|ms: Seq<Entry>|
                    g.items() == nodes(#[trigger] keys_and_values(ms)) && y == Item::Node(
                        Node::Mapping { props: no_props(), entries: ms },
                    );
                lemma_nodes_inj(keys_and_values(es), keys_and_values(ms));
                lemma_keys_inj(es, ms);
            },
        }
    }
    wrapped_one(w, k, j, g.items(), x);
}

/// The mapping that a pair in a sequence is.
pub open spec fn pair_node(key: Node, value: Node) -> Node {
    Node::Mapping { props: no_props(), entries: seq![Entry { key, value }] }
}

pub proof fn lemma_pair(key: Node, value: Node, k: K, j: int)
    ensures
        wrapped(nodes_as_mapping(), k)(j, seq![Item::Node(key), Item::Node(value)]) == k(
            j,
            seq![Item::Node(pair_node(key, value))],
        ),
        toks(pair_node(key, value)) == seq![Tok::Open { map: true, props: no_props() }] + toks(key) + toks(
            value,
        ) + seq![Tok::Close],
{
    let es = seq![Entry { key, value }];
    let g = Got::Entries(es);
    lemma_got_empty(true);
    lemma_got_entry(Got::empty(true), key, value);
    assert(Got::empty(true).entry_push(key, value) =~= g) by {
        assert(Seq::<Entry>::empty().push(Entry { key, value }) =~= es);
    }
    assert(g.items() =~= seq![Item::Node(key), Item::Node(value)]);
    lemma_collect(g, k, j);
    lemma_got_toks(g, no_props());
    assert(g.toks() =~= toks(key) + toks(value));
    assert(with_props(g.node(), no_props()) == pair_node(key, value));
    assert(toks(pair_node(key, value)) =~= seq![Tok::Open { map: true, props: no_props() }] + toks(key)
        + toks(value) + seq![Tok::Close]);
}

/// Items before `k` or before `after_entry`.
pub proof fn lemma_after_pre(map: bool, n: int, t: Seq<u32>, k: K, a: Seq<Item>, b: Seq<Item>, j: int)
    ensures
        after_entry(map, n, t, pre(a, k))(j, b) == match next_solid(n, t, j) {
            Some(q) => if t[q] == close_char(map) as u32 {
                k(q + 1, a + b)
            } else if t[q] == 0x2C {
                run(items_part(map, n), t, q + 1, pre(a + b, k))
            } else {
                none()
            },
            None => none(),
        },
{
    pre_pre(a, b, k);
}

// --- After a node ---------------------------------------------------------------------------------

/// `k`, for a node with the properties `po`.
pub open spec fn dress(po: Seq<Item>, k: K) -> K {
    if po.len() == 0 {
        k
    } else {
        with_items(po, k)
    }
}

/// `x` has no properties yet.
pub open spec fn bare(x: Node) -> bool {
    x == with_props(x, no_props())
}

pub proof fn lemma_dress(po: Seq<Item>, k: K, j: int, x: Node)
    requires
        is_props(po),
        bare(x),
    ensures
        dress(po, k)(j, seq![Item::Node(x)]) == k(j, seq![Item::Node(with_props(x, props_of(po)))]),
{
    lemma_with_items(po, k, j, x);
}

pub proof fn lemma_dress_over(inner: bool, n: int, t: Seq<u32>, po: Seq<Item>, k: K)
    requires
        is_props(po),
        over(inner, n, t, k),
    ensures
        over(inner, n, t, dress(po, k)),
{
    assert forall|j: int, x: Node|
        inside(t, j) && (glued(t, j) || (is_yaml(x) && goes_on(inner, n, t, j))) implies #[trigger] dress(po, k)(
        j,
        seq![Item::Node(x)],
    ) == none() by {
        lemma_with_items(po, k, j, x);
        let y = with_props(x, props_of(po));
        assert(is_yaml(y) == is_yaml(x));
        assert(k(j, seq![Item::Node(y)]) == none());
    }
}

/// A scalar cannot go on where what follows a node starts.
pub proof fn lemma_scalar_over(inner: bool, n: int, t: Seq<u32>, k: K, o: Seq<Item>)
    requires
        over(inner, n, t, k),
    ensures
        plain_over(inner, n, t, pre(o, wrapped(as_scalar(true), k))),
        unquoted(false, t, wrapped(as_scalar(false), k)),
{
    let w = as_scalar(true);
    let m = pre(o, wrapped(w, k));
    assert forall|j: int, p: Seq<Item>|
        inside(t, j) && plain_next(inner, n, t, j) is Some implies #[trigger] m(j, p) == none() by {
        assert(m(j, p) =~= none()) by {
            assert forall|out: Seq<Item>| !#[trigger] m(j, p)(out) by {
                if m(j, p)(out) {
                    let x = choose|x: Item| #[trigger] w(o + p, x) && k(j, seq![x])(out);
                    assert(k(j, seq![Item::Node(x->Node_0)]) == none());
                }
            }
        }
    }
    let w2 = as_scalar(false);
    let m2 = wrapped(w2, k);
    assert forall|j: int, p: Seq<Item>|
        0 < j < t.len() && t[j - 1] == 0x27 && t[j] == 0x27 implies #[trigger] m2(j, p) == none() by {
        assert(m2(j, p) =~= none()) by {
            assert forall|out: Seq<Item>| !#[trigger] m2(j, p)(out) by {
                if m2(j, p)(out) {
                    let x = choose|x: Item| #[trigger] w2(p, x) && k(j, seq![x])(out);
                    assert(glued(t, j) && inside(t, j));
                    assert(k(j, seq![Item::Node(x->Node_0)]) == none());
                }
            }
        }
    }
}

} // verus!
