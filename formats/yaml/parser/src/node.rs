//! Flow nodes: their properties, and what their first character says they are ([96], [156] to [161]).

#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::lines::as_scalar;
#[cfg(verus_only)]
use crate::plain::*;
#[cfg(verus_only)]
use crate::props::*;
#[cfg(verus_only)]
use crate::quoted::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use crate::scalars::*;
#[cfg(verus_only)]
use crate::tags::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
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

// --- What cannot follow a node --------------------------------------------------------------------

/// A node starts at `q`.
pub open spec fn node_start(inner: bool, t: Seq<u32>, q: int) -> bool {
    0 <= q < t.len() && (t[q] == 0x2A || t[q] == 0x26 || t[q] == 0x21 || t[q] == 0x22 || t[q] == 0x27
        || t[q] == 0x5B || t[q] == 0x7B || plain_first(inner, t, q))
}

/// A node that [159] `ns-flow-yaml-node` can give, and not [160] `c-flow-json-node`.
pub open spec fn is_yaml(x: Node) -> bool {
    match x {
        Node::Alias(_) => true,
        Node::Scalar { plain, .. } => plain,
        _ => false,
    }
}

/// A node that ends at `j` could have been read further.
pub open spec fn goes_on(inner: bool, n: int, t: Seq<u32>, j: int) -> bool {
    plain_next(inner, n, t, j) is Some || (separated(n, t, j) is Some && node_start(
        inner,
        t,
        separated(n, t, j)->0,
    ))
}

/// What follows a node cannot start where the node could have been read further.
pub open spec fn over(inner: bool, n: int, t: Seq<u32>, k: K) -> bool {
    forall|j: int, x: Node|
        inside(t, j) && (glued(t, j) || (is_yaml(x) && goes_on(inner, n, t, j))) ==> #[trigger] k(
            j,
            seq![Item::Node(x)],
        ) == none()
}

// --- Properties -----------------------------------------------------------------------------------

/// Where the first property of a node at `i` ends, and the item it gives.
pub open spec fn prop_at(t: Seq<u32>, i: int) -> Option<(int, Item)> {
    if !(0 <= i < t.len()) {
        None
    } else if t[i] == 0x21 {
        match tag_at(t, i) {
            Some((j, x)) => Some((j, Item::Tag(x))),
            None => None,
        }
    } else if t[i] == 0x26 {
        match name_end(t, i) {
            Some(j) => Some((j, Item::Anchor(t.subrange(i + 1, j)))),
            None => None,
        }
    } else {
        None
    }
}

/// The second property, of the other kind, after a first one that started at `i` and ended at `j`.
pub open spec fn second_prop(n: int, t: Seq<u32>, i: int, j: int) -> Option<(int, Item)> {
    match separated(n, t, j) {
        Some(q) => if 0 <= q < t.len() && t[q] != t[i] {
            prop_at(t, q)
        } else {
            None
        },
        None => None,
    }
}

pub proof fn lemma_prop_at(t: Seq<u32>, i: int)
    ensures
        prop_at(t, i) is Some ==> i < (prop_at(t, i)->0).0 && inside(t, (prop_at(t, i)->0).0),
{
    if prop_at(t, i) is Some {
        if t[i] == 0x21 {
            lemma_tag_inside(t, i);
        } else {
            lemma_cend(names(), t, i + 1);
            let j = name_end(t, i)->0;
            assert(names()(t[j - 1]));
        }
    }
}

proof fn lemma_uri_inside(tag: bool, t: Seq<u32>, i: int)
    requires
        inside(t, i),
    ensures
        inside(t, uri_end(tag, t, i)),
    decreases t.len() - i,
{
    if uri_len(tag, t, i) > 0 {
        lemma_uri_inside(tag, t, i + uri_len(tag, t, i));
    }
}

proof fn lemma_tag_inside(t: Seq<u32>, i: int)
    requires
        0 <= i < t.len(),
        t[i] == 0x21,
        tag_at(t, i) is Some,
    ensures
        i < (tag_at(t, i)->0).0,
        inside(t, (tag_at(t, i)->0).0),
{
    if i + 1 < t.len() && t[i + 1] == 0x3C {
        lemma_uri_end(false, t, i + 2);
    } else {
        let h = handle_end(t, i);
        lemma_cend(words(), t, i + 1);
        lemma_uri_end(true, t, h);
        lemma_uri_inside(true, t, h);
    }
}

/// One property of a kind, `!` or `&`.
pub open spec fn prop_part(tag: bool) -> P {
    if tag {
        p_c_ns_tag_property()
    } else {
        p_c_ns_anchor_property()
    }
}

pub open spec fn prop_mark(tag: bool) -> u32 {
    if tag {
        0x21
    } else {
        0x26
    }
}

proof fn run_prop(tag: bool, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        i < t.len() && t[i] == prop_mark(tag) ==> apart(t, k),
    ensures
        run(prop_part(tag), t, i, k) == (if i < t.len() && t[i] == prop_mark(tag) {
            match prop_at(t, i) {
                Some((j, x)) => k(j, seq![x]),
                None => none(),
            }
        } else {
            none()
        }),
{
    if tag {
        run_tag(t, i, k);
    } else {
        run_anchor(t, i, k);
    }
}

/// A property, and then one of the other kind or not.
pub open spec fn props_part(tag: bool, n: int) -> P {
    g_cat(prop_part(tag), g_opt(g_cat(p_s_separate_lines(n), prop_part(!tag))))
}

proof fn run_props_part(tag: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        i < t.len() && t[i] == prop_mark(tag) ==> apart(t, k),
    ensures
        run(props_part(tag, n), t, i, k) == (if i < t.len() && t[i] == prop_mark(tag) {
            match prop_at(t, i) {
                Some((j, x)) => or(
                    k(j, seq![x]),
                    match second_prop(n, t, i, j) {
                        Some((j2, x2)) => k(j2, seq![x, x2]),
                        None => none(),
                    },
                ),
                None => none(),
            }
        } else {
            none()
        }),
{
    let a = prop_part(tag);
    let b = prop_part(!tag);
    let s = p_s_separate_lines(n);
    let m = g_opt(g_cat(s, b));
    let l = then(m, t, k);
    run_cat(a, m, t, i, k);
    if !(i < t.len() && t[i] == prop_mark(tag)) {
        run_prop(tag, t, i, l);
        return;
    }
    assert forall|j: int, o: Seq<Item>| 0 <= j <= t.len() implies #[trigger] l(j, o) == or(
        k(j, o),
        match separated(n, t, j) {
            Some(q) => run(b, t, q, pre(o, k)),
            None => none(),
        },
    ) by {
        let u = pre(o, k);
        run_opt(g_cat(s, b), t, j, u);
        assert(o + e() =~= o);
        run_cat(s, b, t, j, u);
        let v = then(b, t, u);
        assert(refuses(t, v)) by {
            assert forall|q: int, p: Seq<Item>| !solid(t, q) implies #[trigger] v(q, p) == none() by {
                if 0 <= q <= t.len() {
                    lemma_apart_pre(t, u, p);
                    run_prop(!tag, t, q, pre(p, u));
                } else {
                    run_none(b, t, q, pre(p, u));
                }
            }
        }
        run_separate_lines(n, t, j, v);
        if separated(n, t, j) is Some {
            let q = separated(n, t, j)->0;
            assert(v(q, e()) == run(b, t, q, pre(e(), u)));
        }
    }
    assert(apart(t, l)) by {
        assert forall|j: int, o: Seq<Item>| inside(t, j) && glued(t, j) implies #[trigger] l(j, o)
            == none() by {
            lemma_no_gap(n, t, j);
        }
    }
    run_prop(tag, t, i, l);
    lemma_prop_at(t, i);
    if i < t.len() && t[i] == prop_mark(tag) && prop_at(t, i) is Some {
        let (j, x) = prop_at(t, i)->0;
        let o = seq![x];
        if separated(n, t, j) is Some {
            let q = separated(n, t, j)->0;
            lemma_separated(n, t, j);
            run_prop(!tag, t, q, pre(o, k));
            if q < t.len() && t[q] == prop_mark(!tag) && prop_at(t, q) is Some {
                let x2 = (prop_at(t, q)->0).1;
                assert(o + seq![x2] =~= seq![x, x2]);
            }
        }
    }
}

/// Right after a word there is no line start, so nothing separates it from another word there.
pub proof fn lemma_no_gap(n: int, t: Seq<u32>, j: int)
    requires
        inside(t, j),
        j < t.len(),
        is_ns_char(t[j]),
    ensures
        separated(n, t, j) is None,
        !starts_line(t, j),
{
    lemma_cend(whites(), t, j);
}

pub proof fn lemma_separated(n: int, t: Seq<u32>, j: int)
    requires
        0 <= j <= t.len(),
    ensures
        separated(n, t, j) is Some ==> j <= separated(n, t, j)->0 <= t.len(),
{
    lemma_cend(whites(), t, j);
    lemma_before_break(t, j);
    if rest_of_line(t, j) is Some {
        let p = after_comments(t, j)->0;
        if starts_line(t, j) {
            lemma_skip_lines(t, j);
        } else {
            lemma_skip_lines(t, rest_of_line(t, j)->0);
        }
        lemma_cend(whites(), t, p);
    }
}

/// [96] `c-ns-properties(n,c)`, outside of keys.
pub proof fn run_props(c: Ctx, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        c != Ctx::BlockKey && c != Ctx::FlowKey,
        i < t.len() && (t[i] == 0x21 || t[i] == 0x26) ==> apart(t, k),
    ensures
        run(p_c_ns_properties(n, c), t, i, k) == match prop_at(t, i) {
            Some((j, x)) => or(
                k(j, seq![x]),
                match second_prop(n, t, i, j) {
                    Some((j2, x2)) => k(j2, seq![x, x2]),
                    None => none(),
                },
            ),
            None => none(),
        },
{
    assert(p_c_ns_properties(n, c) == g_alt(props_part(true, n), props_part(false, n)));
    run_alt(props_part(true, n), props_part(false, n), t, i, k);
    run_props_part(true, n, t, i, k);
    run_props_part(false, n, t, i, k);
}

/// The properties that one or two items are.
pub open spec fn props_of(o: Seq<Item>) -> Props {
    Props {
        tag: if o.len() > 0 && o[0] is Tag {
            Some(o[0]->Tag_0)
        } else if o.len() > 1 && o[1] is Tag {
            Some(o[1]->Tag_0)
        } else {
            None
        },
        anchor: if o.len() > 0 && o[0] is Anchor {
            Some(o[0]->Anchor_0)
        } else if o.len() > 1 && o[1] is Anchor {
            Some(o[1]->Anchor_0)
        } else {
            None
        },
    }
}

/// `o` is a tag, an anchor, both or neither.
pub open spec fn is_props(o: Seq<Item>) -> bool {
    gives_props(o, props_of(o))
}

/// The node with the properties `po`.
pub open spec fn with_items(po: Seq<Item>, k: K) -> K {
    pre(po, wrapped(props_and_node(), k))
}

pub proof fn lemma_with_items(po: Seq<Item>, k: K, j: int, x: Node)
    requires
        is_props(po),
    ensures
        with_items(po, k)(j, seq![Item::Node(x)]) == k(j, seq![Item::Node(with_props(x, props_of(po)))]),
{
    let o = po + seq![Item::Node(x)];
    let y = Item::Node(with_props(x, props_of(po)));
    let w = props_and_node();
    assert(o.drop_last() =~= po);
    assert(o.last() == Item::Node(x));
    assert(gives_props(o.drop_last(), props_of(po)));
    assert(w(o, y));
    assert forall|z: Item| #[trigger] w(o, z) implies z == y by {
        let (p, m) = choose|p: Props, m: Node|
            #[trigger] gives_props(o.drop_last(), p) && o.len() > 0 && o.last() == Item::Node(m) && z
                == Item::Node(#[trigger] with_props(m, p));
        assert(p == props_of(po)) by {
            if po.len() >= 1 {
                assert(po[0] == o[0]);
            }
        }
    }
    wrapped_one(w, k, j, o, y);
}

pub proof fn lemma_props_items(t: Seq<u32>, i: int, n: int)
    ensures
        prop_at(t, i) is Some ==> is_props(seq![(prop_at(t, i)->0).1]) && match second_prop(
            n,
            t,
            i,
            (prop_at(t, i)->0).0,
        ) {
            Some((j2, x2)) => is_props(seq![(prop_at(t, i)->0).1, x2]),
            None => true,
        },
{
}


// --- Content --------------------------------------------------------------------------------------

pub open spec fn open_mark(map: bool) -> u32 {
    if map {
        0x7B
    } else {
        0x5B
    }
}

pub open spec fn close_char(map: bool) -> char {
    if map {
        '}'
    } else {
        ']'
    }
}

/// An entry of a flow mapping or sequence.
pub open spec fn entry_part(map: bool, n: int) -> P {
    if map {
        ns_flow_map_entry_with(p_c_flow_json_content(), n, Ctx::FlowIn)
    } else {
        ns_flow_seq_entry_with(p_c_flow_json_content(), n, Ctx::FlowIn)
    }
}

/// [138] and [141]: one entry or more.
pub open spec fn entries_part(map: bool, n: int) -> P {
    g_some(|k: nat| flow_entries_at(k, entry_part(map, n), n, Ctx::FlowIn))
}

/// The rest of a flow collection where an entry or the end can come.
pub open spec fn items_part(map: bool, n: int) -> P {
    cat3(g_opt(p_s_separate_lines(n)), g_opt(entries_part(map, n)), ch(close_char(map)))
}

pub open spec fn as_collection(map: bool) -> spec_fn(Seq<Item>, Item) -> bool {
    if map {
        nodes_as_mapping()
    } else {
        nodes_as_sequence()
    }
}

/// The rest of the content whose first character is at `i`.
pub open spec fn content_rest(inner: bool, n: int, t: Seq<u32>, i: int, k: K) -> Goal {
    if !(0 <= i < t.len()) {
        none()
    } else if t[i] == 0x5B || t[i] == 0x7B {
        let map = t[i] == 0x7B;
        run(items_part(map, n), t, i + 1, wrapped(as_collection(map), k))
    } else if t[i] == 0x22 || t[i] == 0x27 {
        run(in_quotes(t[i] == 0x22, n), t, i + 1, wrapped(as_scalar(false), k))
    } else if plain_first(inner, t, i) {
        run(plain_rest(inner, n), t, i + 1, pre(seq![Item::Char(t[i])], wrapped(as_scalar(true), k)))
    } else {
        none()
    }
}

/// [158] `ns-flow-content(n,c)`.
pub open spec fn content_part(inner: bool, n: int) -> P {
    ns_flow_content_with(p_c_flow_json_content(), n, node_ctx(inner))
}

/// [157] `c-flow-json-content(n,c)`.
pub proof fn run_json(inner: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_c_flow_json_content()(n, node_ctx(inner)), t, i, k) == (if i < t.len() && (t[i] == 0x5B
            || t[i] == 0x7B || t[i] == 0x22 || t[i] == 0x27) {
            content_rest(inner, n, t, i, k)
        } else {
            none()
        }),
{
    let c = node_ctx(inner);
    let j = p_c_flow_json_content();
    let a = c_flow_sequence_with(j, n, c);
    let b = c_flow_mapping_with(j, n, c);
    let s = p_c_single_quoted(n, c);
    let d = p_c_double_quoted(n, c);
    assert forall|m: int, o: Seq<Item>| 0 <= i <= m <= t.len() implies #[trigger] j(n, c)(t, i, m, o)
        == c_flow_json_content_with(j, n, c)(t, i, m, o) by {
        lemma_flow_json_content(n, c, t, i, m, o);
    }
    run_same(j(n, c), c_flow_json_content_with(j, n, c), t, i, k, k);
    run_alt(a, g_alt(b, g_alt(s, d)), t, i, k);
    run_alt(b, g_alt(s, d), t, i, k);
    run_alt(s, d, t, i, k);
    let us = wrapped(nodes_as_sequence(), k);
    let um = wrapped(nodes_as_mapping(), k);
    let uq = wrapped(as_scalar(false), k);
    run_node(g_cat(ch('['), items_part(false, n)), nodes_as_sequence(), t, i, k);
    run_node(g_cat(ch('{'), items_part(true, n)), nodes_as_mapping(), t, i, k);
    assert(a == sequence(g_cat(ch('['), items_part(false, n))));
    assert(b == mapping(g_cat(ch('{'), items_part(true, n))));
    run_cat(ch('['), items_part(false, n), t, i, us);
    run_cat(ch('{'), items_part(true, n), t, i, um);
    run_ch('[', t, i, then(items_part(false, n), t, us));
    run_ch('{', t, i, then(items_part(true, n), t, um));
    run_node(cat3(ch('\''), p_nb_single_text(n, c), ch('\'')), as_scalar(false), t, i, k);
    run_node(cat3(ch('"'), p_nb_double_text(n, c), ch('"')), as_scalar(false), t, i, k);
    run_quoted(false, n, inner, t, i, uq);
    run_quoted(true, n, inner, t, i, uq);
    if i < t.len() {
        assert(then(items_part(false, n), t, us)(i + 1, e()) == run(
            items_part(false, n),
            t,
            i + 1,
            pre(e(), us),
        ));
        assert(then(items_part(true, n), t, um)(i + 1, e()) == run(
            items_part(true, n),
            t,
            i + 1,
            pre(e(), um),
        ));
    }
}

pub proof fn run_plain_content(inner: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_ns_plain(n, node_ctx(inner)), t, i, k) == when(
            plain_first(inner, t, i),
            content_rest(inner, n, t, i, k),
        ),
{
    let c = node_ctx(inner);
    run_node(p_ns_plain_multi_line(n, c), as_scalar(true), t, i, k);
    run_plain(inner, n, t, i, wrapped(as_scalar(true), k));
}

pub proof fn run_content_part(inner: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(content_part(inner, n), t, i, k) == content_rest(inner, n, t, i, k),
{
    let c = node_ctx(inner);
    run_alt(p_ns_plain(n, c), p_c_flow_json_content()(n, c), t, i, k);
    run_plain_content(inner, n, t, i, k);
    run_json(inner, n, t, i, k);
}

// --- Nodes ----------------------------------------------------------------------------------------

/// After properties: content, or an empty scalar.
pub open spec fn props_rest(inner: bool, n: int) -> P {
    g_alt(g_cat(p_s_separate_lines(n), content_part(inner, n)), p_e_scalar())
}

/// What the state after the properties `po` that end at `j` is, given that no other property follows.
pub open spec fn after_props(inner: bool, n: int, t: Seq<u32>, j: int, po: Seq<Item>, k: K) -> Goal {
    match separated(n, t, j) {
        Some(q) => if node_start(inner, t, q) {
            content_rest(inner, n, t, q, with_items(po, k))
        } else {
            k(j, seq![Item::Node(with_props(empty_scalar(), props_of(po)))])
        },
        None => k(j, seq![Item::Node(with_props(empty_scalar(), props_of(po)))]),
    }
}

pub proof fn run_e_node(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_e_node(), t, i, k) == k(i, seq![Item::Node(empty_scalar())]),
{
    run_node(g_empty(), as_scalar(true), t, i, k);
    run_empty(t, i, wrapped(as_scalar(true), k));
    lemma_as_scalar(true, k, i, Seq::empty());
    assert(chars(Seq::empty()) =~= e());
}

pub proof fn lemma_content_refuses(inner: bool, n: int, t: Seq<u32>, k: K)
    ensures
        refuses(t, then(content_part(inner, n), t, k)),
{
    let v = then(content_part(inner, n), t, k);
    assert forall|q: int, p: Seq<Item>| !solid(t, q) implies #[trigger] v(q, p) == none() by {
        if 0 <= q <= t.len() {
            run_content_part(inner, n, t, q, pre(p, k));
        } else {
            run_none(content_part(inner, n), t, q, pre(p, k));
        }
    }
}

pub proof fn run_props_rest(inner: bool, n: int, t: Seq<u32>, j: int, po: Seq<Item>, k: K)
    requires
        inside(t, j),
        n >= 0,
        over(inner, n, t, k),
        is_props(po),
    ensures
        run(props_rest(inner, n), t, j, with_items(po, k)) == after_props(inner, n, t, j, po, k),
{
    let u = with_items(po, k);
    let s = p_s_separate_lines(n);
    let c = content_part(inner, n);
    run_alt(g_cat(s, c), p_e_scalar(), t, j, u);
    run_cat(s, c, t, j, u);
    run_e_node(t, j, u);
    lemma_with_items(po, k, j, empty_scalar());
    lemma_content_refuses(inner, n, t, u);
    run_separate_lines(n, t, j, then(c, t, u));
    if separated(n, t, j) is Some {
        let q = separated(n, t, j)->0;
        lemma_separated(n, t, j);
        assert(then(c, t, u)(q, e()) == run(c, t, q, pre(e(), u)));
        run_content_part(inner, n, t, q, u);
        if node_start(inner, t, q) {
            assert(goes_on(inner, n, t, j));
            assert(is_yaml(with_props(empty_scalar(), props_of(po))));
        }
    }
}

/// A node that starts with a property.
pub open spec fn props_start(inner: bool, n: int, t: Seq<u32>, i: int, k: K) -> Goal {
    match prop_at(t, i) {
        Some((j, x)) => match second_prop(n, t, i, j) {
            Some((j2, x2)) => after_props(inner, n, t, j2, seq![x, x2], k),
            None => after_props(inner, n, t, j, seq![x], k),
        },
        None => none(),
    }
}

/// [161] `ns-flow-node(n,c)`, from what its first character is.
pub open spec fn node_rest(inner: bool, n: int, t: Seq<u32>, i: int, k: K) -> Goal {
    if !(0 <= i < t.len()) {
        none()
    } else if t[i] == 0x2A {
        match name_end(t, i) {
            Some(j) => k(j, seq![Item::Node(Node::Alias(t.subrange(i + 1, j)))]),
            None => none(),
        }
    } else if t[i] == 0x21 || t[i] == 0x26 {
        props_start(inner, n, t, i, k)
    } else {
        content_rest(inner, n, t, i, k)
    }
}

pub open spec fn node_part(inner: bool, n: int) -> P {
    p_ns_flow_node(n, node_ctx(inner))
}

pub proof fn run_flow_node(inner: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        node_start(inner, t, i) ==> over(inner, n, t, k),
    ensures
        run(node_part(inner, n), t, i, k) == node_rest(inner, n, t, i, k),
{
    let c = node_ctx(inner);
    let r = props_rest(inner, n);
    let a = p_c_ns_properties(n, c);
    let w = wrapped(props_and_node(), k);
    let m = then(r, t, w);
    assert(node_part(inner, n) == g_alt(
        p_c_ns_alias_node(),
        g_alt(content_part(inner, n), node(g_cat(a, r))),
    ));
    run_alt(
        p_c_ns_alias_node(),
        g_alt(content_part(inner, n), node(g_cat(a, r))),
        t,
        i,
        k,
    );
    run_alt(content_part(inner, n), node(g_cat(a, r)), t, i, k);
    run_alias(t, i, k);
    run_content_part(inner, n, t, i, k);
    run_node(g_cat(a, r), props_and_node(), t, i, k);
    run_cat(a, r, t, i, w);
    if node_start(inner, t, i) {
        lemma_props_apart(inner, n, t, k);
    }
    run_props(c, n, t, i, m);
    if prop_at(t, i) is Some {
        let (j, x) = prop_at(t, i)->0;
        lemma_prop_at(t, i);
        lemma_props_items(t, i, n);
        run_props_rest(inner, n, t, j, seq![x], k);
        assert(m(j, seq![x]) == run(r, t, j, with_items(seq![x], k)));
        if second_prop(n, t, i, j) is Some {
            let (j2, x2) = second_prop(n, t, i, j)->0;
            let q = separated(n, t, j)->0;
            lemma_prop_at(t, q);
            run_props_rest(inner, n, t, j2, seq![x, x2], k);
            assert(m(j2, seq![x, x2]) == run(r, t, j2, with_items(seq![x, x2], k)));
            assert(node_start(inner, t, q));
        }
    }
}

/// What comes after properties does not come right after them.
pub proof fn lemma_props_apart(inner: bool, n: int, t: Seq<u32>, k: K)
    requires
        n >= 0,
        over(inner, n, t, k),
    ensures
        apart(t, then(props_rest(inner, n), t, wrapped(props_and_node(), k))),
{
    let r = props_rest(inner, n);
    let w = props_and_node();
    let u = wrapped(w, k);
    let m = then(r, t, u);
    let s = p_s_separate_lines(n);
    let c = content_part(inner, n);
    assert forall|j: int, o: Seq<Item>| inside(t, j) && glued(t, j) implies #[trigger] m(j, o)
        == none() by {
        let v = pre(o, u);
        run_alt(g_cat(s, c), p_e_scalar(), t, j, v);
        run_cat(s, c, t, j, v);
        lemma_content_refuses(inner, n, t, v);
        run_separate_lines(n, t, j, then(c, t, v));
        lemma_no_gap(n, t, j);
        run_e_node(t, j, v);
        let x = seq![Item::Node(empty_scalar())];
        assert forall|out: Seq<Item>| !#[trigger] v(j, x)(out) by {
            if v(j, x)(out) {
                let y = choose|y: Item| #[trigger] w(o + x, y) && k(j, seq![y])(out);
                let (p, z) = choose|p: Props, z: Node|
                    #[trigger] gives_props((o + x).drop_last(), p) && (o + x).len() > 0 && (o
                        + x).last() == Item::Node(z) && y == Item::Node(#[trigger] with_props(z, p));
                assert(k(j, seq![Item::Node(with_props(z, p))]) == none());
            }
        }
        assert(v(j, x) =~= none());
    }
}

} // verus!
