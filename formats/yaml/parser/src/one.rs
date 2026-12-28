//! One reading at most, for scalars and flow nodes.
//!
//! The parser's contract already says that a text it can hold writes one stream. `stream_unique` says it of
//! every text, so it is proven apart from the parser, over the same steps of the grammar. If each goal that
//! can follow a part has at most one reading ([`ones`]), the goal of the part and what follows has too.

#[cfg(verus_only)]
use crate::after::lemma_prop_ends;
#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::chars::quoted_part;
#[cfg(verus_only)]
use crate::entry::*;
#[cfg(verus_only)]
use crate::flow::*;
#[cfg(verus_only)]
use crate::fold::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::goals::*;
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
use crate::run::{Goal, K};
#[cfg(verus_only)]
use crate::split::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::Item;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

/// `g` has at most one reading.
pub open spec fn one(g: Goal) -> bool {
    forall|a: Seq<Item>, b: Seq<Item>| #[trigger] g(a) && #[trigger] g(b) ==> a == b
}

/// So has whatever follows a part that ends at `q` or later.
pub open spec fn ones(t: Seq<u32>, k: K, q: int) -> bool {
    forall|j: int, o: Seq<Item>| q <= j <= t.len() ==> one(#[trigger] k(j, o))
}

/// The same, but only right after a character of a word, where a node that is written ends.
pub open spec fn ones_word(t: Seq<u32>, k: K, q: int) -> bool {
    forall|j: int, o: Seq<Item>| q <= j && inside(t, j) ==> one(#[trigger] k(j, o))
}

/// The same, but only where a line starts or the text ends.
pub open spec fn ones_line(t: Seq<u32>, k: K, q: int) -> bool {
    forall|j: int, o: Seq<Item>| q <= j && line_or_end(t, j) ==> one(#[trigger] k(j, o))
}

/// `w` makes one item at most of a list of items.
pub open spec fn makes_one(w: spec_fn(Seq<Item>, Item) -> bool) -> bool {
    forall|o: Seq<Item>, x: Item, y: Item| #[trigger] w(o, x) && #[trigger] w(o, y) ==> x == y
}

pub proof fn ones_pre(t: Seq<u32>, k: K, q: int, p: Seq<Item>)
    requires
        ones_line(t, k, q) || ones_word(t, k, q) || ones(t, k, q),
    ensures
        ones_line(t, k, q) || ones(t, k, q) ==> ones_line(t, pre(p, k), q),
        ones_word(t, k, q) || ones(t, k, q) ==> ones_word(t, pre(p, k), q),
        ones(t, k, q) ==> ones(t, pre(p, k), q),
{
}

pub proof fn one_wrapped(k: K, w: spec_fn(Seq<Item>, Item) -> bool, j: int, o: Seq<Item>)
    requires
        makes_one(w),
        forall|x: Seq<Item>| one(#[trigger] k(j, x)),
    ensures
        one(wrapped(w, k)(j, o)),
{
    let g = wrapped(w, k)(j, o);
    assert forall|a: Seq<Item>, b: Seq<Item>| #[trigger] g(a) && #[trigger] g(b) implies a == b by {
        let x = choose|x: Item| #[trigger] w(o, x) && k(j, seq![x])(a);
        let y = choose|y: Item| #[trigger] w(o, y) && k(j, seq![y])(b);
        assert(x == y);
        assert(one(k(j, seq![x])));
    }
}

pub proof fn ones_wrapped(t: Seq<u32>, k: K, q: int, w: spec_fn(Seq<Item>, Item) -> bool)
    requires
        ones_line(t, k, q) || ones_word(t, k, q) || ones(t, k, q),
        makes_one(w),
    ensures
        ones_line(t, k, q) || ones(t, k, q) ==> ones_line(t, wrapped(w, k), q),
        ones_word(t, k, q) || ones(t, k, q) ==> ones_word(t, wrapped(w, k), q),
        ones(t, k, q) ==> ones(t, wrapped(w, k), q),
{
    let l = wrapped(w, k);
    assert forall|j: int, o: Seq<Item>|
        q <= j <= t.len() && (ones(t, k, q) || (ones_line(t, k, q) && line_or_end(t, j)) || (ones_word(
            t,
            k,
            q,
        ) && inside(t, j))) implies one(
        #[trigger] l(j, o),
    ) by {
        one_wrapped(k, w, j, o);
    }
}

pub proof fn lemma_scalar_one(plain: bool)
    ensures
        makes_one(as_scalar(plain)),
{
    let w = as_scalar(plain);
    assert forall|o: Seq<Item>, x: Item, y: Item| #[trigger] w(o, x) && #[trigger] w(o, y) implies x
        == y by {
        let c = choose|c: Seq<u32>|
            o == #[trigger] chars(c) && x == Item::Node(
                Node::Scalar { props: no_props(), text: joined(c), plain },
            );
        let d = choose|d: Seq<u32>|
            o == #[trigger] chars(d) && y == Item::Node(
                Node::Scalar { props: no_props(), text: joined(d), plain },
            );
        lemma_chars_inj(c, d);
    }
}

pub proof fn lemma_collection_one(map: bool)
    ensures
        makes_one(as_collection(map)),
        makes_one(nodes_as_mapping()),
{
    let w = nodes_as_mapping();
    assert forall|o: Seq<Item>, x: Item, y: Item| #[trigger] w(o, x) && #[trigger] w(o, y) implies x
        == y by {
        let c = choose|c: Seq<Entry>|
            o == nodes(#[trigger] keys_and_values(c)) && x == Item::Node(
                Node::Mapping { props: no_props(), entries: c },
            );
        let d = choose|d: Seq<Entry>|
            o == nodes(#[trigger] keys_and_values(d)) && y == Item::Node(
                Node::Mapping { props: no_props(), entries: d },
            );
        lemma_nodes_inj(keys_and_values(c), keys_and_values(d));
        lemma_keys_inj(c, d);
    }
    let v = nodes_as_sequence();
    assert forall|o: Seq<Item>, x: Item, y: Item| #[trigger] v(o, x) && #[trigger] v(o, y) implies x
        == y by {
        let c = choose|c: Seq<Node>|
            o == #[trigger] nodes(c) && x == Item::Node(Node::Sequence { props: no_props(), nodes: c });
        let d = choose|d: Seq<Node>|
            o == #[trigger] nodes(d) && y == Item::Node(Node::Sequence { props: no_props(), nodes: d });
        lemma_nodes_inj(c, d);
    }
}

proof fn lemma_gives_one(o: Seq<Item>, p: Props, q: Props)
    requires
        gives_props(o, p),
        gives_props(o, q),
    ensures
        p == q,
{
    if o.len() > 0 {
        let _ = o[0];
    }
    if o.len() > 1 {
        let _ = o[1];
    }
    assert(p.tag == q.tag && p.anchor == q.anchor);
}

pub proof fn lemma_props_one()
    ensures
        makes_one(props_and_node()),
{
    let w = props_and_node();
    assert forall|o: Seq<Item>, x: Item, y: Item| #[trigger] w(o, x) && #[trigger] w(o, y) implies x
        == y by {
        let (p, n) = choose|p: Props, n: Node|
            #[trigger] gives_props(o.drop_last(), p) && o.len() > 0 && o.last() == Item::Node(n) && x
                == Item::Node(#[trigger] with_props(n, p));
        let (q, m) = choose|q: Props, m: Node|
            #[trigger] gives_props(o.drop_last(), q) && o.len() > 0 && o.last() == Item::Node(m) && y
                == Item::Node(#[trigger] with_props(m, q));
        lemma_gives_one(o.drop_last(), p, q);
    }
}

pub proof fn ones_items(t: Seq<u32>, k: K, q: int, po: Seq<Item>)
    requires
        ones_line(t, k, q) || ones_word(t, k, q) || ones(t, k, q),
    ensures
        ones_line(t, k, q) || ones(t, k, q) ==> ones_line(t, with_items(po, k), q),
        ones_word(t, k, q) || ones(t, k, q) ==> ones_word(t, with_items(po, k), q),
        ones(t, k, q) ==> ones(t, with_items(po, k), q),
{
    lemma_props_one();
    ones_wrapped(t, k, q, props_and_node());
    ones_pre(t, wrapped(props_and_node(), k), q, po);
}

// --- Scalars --------------------------------------------------------------------------------------

pub proof fn one_plain(inner: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        inside(t, i),
        n >= 0,
        forall|o: Seq<Item>| #[trigger] plain_over(inner, n, t, pre(o, k)),
        ones_word(t, k, i),
    ensures
        forall|o: Seq<Item>| one(#[trigger] run(plain_rest(inner, n), t, i, pre(o, k))),
    decreases t.len() - i,
{
    assert forall|o: Seq<Item>| one(#[trigger] run(plain_rest(inner, n), t, i, pre(o, k))) by {
        run_plain_step(inner, n, t, i, pre(o, k));
        if let Some((j, x)) = plain_next(inner, n, t, i) {
            let y = chars(x.push(t[j]));
            pre_pre(o, y, k);
            assert(is_ns_char(t[j]));
            one_plain(inner, n, t, j + 1, k);
        }
    }
}

/// The rest of a quoted scalar inside a line, or, for `fresh`, at the start of one.
pub proof fn one_quoted(fresh: bool, dq: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        unquoted(dq, t, k),
        ones_word(t, k, i + 1),
    ensures
        forall|o: Seq<Item>|
            one(
                #[trigger] run(
                    quoted_part(fresh, dq, n),
                    t,
                    i,
                    pre(o, k),
                ),
            ),
    decreases
            t.len() - i,
            if fresh {
                0int
            } else {
                1
            },
{
    assert forall|o: Seq<Item>|
        one(
            #[trigger] run(
                quoted_part(fresh, dq, n),
                t,
                i,
                pre(o, k),
            ),
        ) by {
        let l = pre(o, k);
        assert(quoted_part(false, dq, n) == in_quotes(dq, n) && quoted_part(true, dq, n) == at_line(dq, n));
        lemma_unquoted_pre(dq, t, k, o);
        lemma_cend(whites(), t, i);
        let w = if fresh {
            i
        } else {
            wend(t, i)
        };
        lemma_quoted_at(dq, t, w);
        if fresh {
            run_at_line(dq, n, t, i, l);
        } else {
            run_in_quotes(dq, n, t, i, l);
        }
        if closes(dq, t, w) {
        } else if let Some((m, c)) = quoted_at(dq, t, w) {
            let y = if fresh {
                seq![Item::Char(c)]
            } else {
                cs(t, i, w).push(Item::Char(c))
            };
            pre_pre(o, y, k);
            one_quoted(false, dq, n, t, m, k);
        } else if !fresh {
            lemma_escaped_break(n, t, w);
            lemma_folded(n, t, i);
            if dq && escaped_break(n, t, w) is Some {
                let (j, c) = escaped_break(n, t, w)->0;
                pre_pre(o, cs(t, i, w) + chars(lfs(c)), k);
                one_quoted(true, dq, n, t, j, k);
            } else if let Some((j, x)) = folded(n, t, i) {
                pre_pre(o, chars(x), k);
                one_quoted(true, dq, n, t, j, k);
            }
        }
    }
}

// --- Flow nodes -----------------------------------------------------------------------------------

pub proof fn one_content(inner: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        over(inner, n, t, k),
        ones_word(t, k, i + 1),
    ensures
        one(content_rest(inner, n, t, i, k)),
    decreases t.len() - i, 1int,
{
    if i < t.len() {
        if t[i] == 0x5B || t[i] == 0x7B {
            let map = t[i] == 0x7B;
            let l = wrapped(as_collection(map), k);
            lemma_collection_one(map);
            ones_wrapped(t, k, i + 1, as_collection(map));
            one_items(map, n, t, i + 1, l);
        } else if t[i] == 0x22 || t[i] == 0x27 {
            let l = wrapped(as_scalar(false), k);
            lemma_scalar_one(false);
            ones_wrapped(t, k, i + 1, as_scalar(false));
            lemma_scalar_over(inner, n, t, k, e());
            one_quoted(false, t[i] == 0x22, n, t, i + 1, l);
            assert(quoted_part(false, t[i] == 0x22, n) == in_quotes(t[i] == 0x22, n));
            assert(one(run(in_quotes(t[i] == 0x22, n), t, i + 1, pre(e(), l))));
        } else if plain_first(inner, t, i) {
            let l = wrapped(as_scalar(true), k);
            lemma_scalar_one(true);
            ones_wrapped(t, k, i + 1, as_scalar(true));
            assert forall|o: Seq<Item>| #[trigger] plain_over(inner, n, t, pre(o, l)) by {
                lemma_scalar_over(inner, n, t, k, o);
            }
            one_plain(inner, n, t, i + 1, l);
        }
    }
}

pub proof fn one_after_props(inner: bool, n: int, t: Seq<u32>, j: int, po: Seq<Item>, k: K)
    requires
        inside(t, j),
        n >= 0,
        is_props(po),
        po.len() > 0,
        over(inner, n, t, k),
        ones_word(t, k, j),
    ensures
        one(after_props(inner, n, t, j, po, k)),
    decreases t.len() - j, 2int,
{
    lemma_separated(n, t, j);
    if let Some(q) = separated(n, t, j) {
        lemma_dress_over(inner, n, t, po, k);
        ones_items(t, k, q + 1, po);
        one_content(inner, n, t, q, with_items(po, k));
    }
}

pub proof fn one_flow(inner: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        over(inner, n, t, k),
        ones_word(t, k, i + 1),
    ensures
        one(node_rest(inner, n, t, i, k)),
        one(run(node_part(inner, n), t, i, k)),
    decreases t.len() - i, 3int,
{
    run_flow_node(inner, n, t, i, k);
    if i < t.len() {
        if t[i] == 0x2A {
            lemma_cend(names(), t, i + 1);
        } else if t[i] == 0x21 || t[i] == 0x26 {
            lemma_prop_at(t, i);
            lemma_props_items(t, i, n);
            if let Some((j, x)) = prop_at(t, i) {
                lemma_separated(n, t, j);
                match second_prop(n, t, i, j) {
                    Some((j2, x2)) => {
                        lemma_prop_at(t, separated(n, t, j)->0);
                        one_after_props(inner, n, t, j2, seq![x, x2], k);
                    },
                    None => one_after_props(inner, n, t, j, seq![x], k),
                }
            }
        } else {
            one_content(inner, n, t, i, k);
        }
    }
}

proof fn lemma_solid_from(n: int, t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        next_solid(n, t, i) is Some ==> i <= next_solid(n, t, i)->0 < t.len(),
{
    lemma_separated(n, t, i);
}

/// `k` follows the end of the collection.
pub proof fn one_items(map: bool, n: int, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        n >= 0,
        ones_word(t, k, p + 1),
    ensures
        one(run(items_part(map, n), t, p, k)),
    decreases t.len() - p, 6int,
{
    run_items(map, n, t, p, k);
    lemma_solid_from(n, t, p);
    if let Some(q) = next_solid(n, t, p) {
        if t[q] != close_char(map) as u32 {
            let u = after_entry(map, n, t, k);
            ones_after_entry(map, n, t, q, k);
            lemma_entry_end(map, n, t, k);
            one_entry(map, n, t, q, u);
        }
    }
}

/// What follows an entry that ends at `i` or later.
pub proof fn ones_after_entry(map: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i,
        n >= 0,
        ones_word(t, k, i + 1),
    ensures
        ones(t, after_entry(map, n, t, k), i),
    decreases t.len() - i, 5int,
{
    let u = after_entry(map, n, t, k);
    assert forall|j: int, o: Seq<Item>| i <= j <= t.len() implies one(#[trigger] u(j, o)) by {
        lemma_solid_from(n, t, j);
        if let Some(q) = next_solid(n, t, j) {
            if t[q] != close_char(map) as u32 && t[q] == 0x2C {
                ones_pre(t, k, q + 2, o);
                one_items(map, n, t, q + 1, pre(o, k));
            }
        }
    }
}

/// `u` follows the entry.
pub proof fn one_entry(map: bool, n: int, t: Seq<u32>, q: int, u: K)
    requires
        0 <= q < t.len(),
        n >= 0,
        entry_end(n, t, u),
        ones(t, u, q),
    ensures
        one(run(entry_part(map, n), t, q, u)),
    decreases t.len() - q, 5int,
{
    let pu = wrapped(nodes_as_mapping(), u);
    lemma_collection_one(true);
    ones_wrapped(t, u, q, nodes_as_mapping());
    lemma_entry_end_wrapped(n, t, u, nodes_as_mapping());
    let v = if map {
        u
    } else {
        pu
    };
    if map {
        run_map_entry(n, t, q, u);
    } else {
        run_seq_entry(n, t, q, u);
    }
    if question(n, t, q) {
        lemma_separated(n, t, q + 1);
        let z = separated(n, t, q + 1)->0;
        if colon(false, t, z) || node_start(true, t, z) {
            one_implicit(n, t, z, v);
        }
    } else if map {
        one_implicit(n, t, q, u);
    } else if colon(false, t, q) {
        one_implicit(n, t, q, pu);
    } else {
        let k = item_k(n, t, q, u);
        lemma_item_k_over(n, t, q, u);
        assert forall|j: int, o: Seq<Item>| q + 1 <= j <= t.len() implies one(#[trigger] k(j, o)) by {
            let js = is_node(false, false, o);
            if one_node(o) && is_pair_key(js, t, q, j) {
                lemma_cend(whites(), t, j);
                lemma_entry_end_pre(n, t, pu, o);
                ones_pre(t, pu, wend(t, j) + 1, o);
                one_value(js, n, t, wend(t, j) + 1, pre(o, pu));
            }
        }
        one_flow(true, n, t, q, k);
    }
}

pub proof fn one_implicit(n: int, t: Seq<u32>, q: int, u: K)
    requires
        0 <= q < t.len(),
        n >= 0,
        entry_end(n, t, u),
        ones(t, u, q),
    ensures
        one(implicit_rest(n, t, q, u)),
    decreases t.len() - q, 4int,
{
    let y = seq![empty_item()];
    if colon(false, t, q) {
        lemma_entry_end_pre(n, t, u, y);
        ones_pre(t, u, q + 1, y);
        one_value(false, n, t, q + 1, pre(y, u));
    } else {
        let k = key_k(n, t, u);
        lemma_key_k_over(n, t, u);
        assert forall|j: int, o: Seq<Item>| q + 1 <= j <= t.len() implies one(#[trigger] k(j, o)) by {
            let js = is_node(false, false, o);
            lemma_solid_from(n, t, j);
            if one_node(o) {
                if let Some(r) = next_solid(n, t, j) {
                    if colon(js, t, r) {
                        lemma_entry_end_pre(n, t, u, o);
                        ones_pre(t, u, r + 1, o);
                        one_value(js, n, t, r + 1, pre(o, u));
                    }
                }
            }
        }
        one_flow(true, n, t, q, k);
    }
}

/// After the `:` before `v`.
pub proof fn one_value(adj: bool, n: int, t: Seq<u32>, v: int, k: K)
    requires
        0 <= v <= t.len(),
        n >= 0,
        entry_end(n, t, k),
        ones(t, k, v),
    ensures
        one(value_rest(adj, n, t, v, k)),
    decreases t.len() - v, 4int,
{
    lemma_solid_from(n, t, v);
    lemma_separated(n, t, v);
    if let Some(q) = value_at(adj, n, t, v) {
        lemma_closed_over(n, t, k, e());
        one_flow(true, n, t, q, k);
    }
}

} // verus!
