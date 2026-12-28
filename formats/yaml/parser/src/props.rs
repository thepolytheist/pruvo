//! Tags, anchors and aliases: [92] to [104].

#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::quoted::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::flow::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::Tag;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

/// A character at `j` that cannot come right after a node.
pub open spec fn glued(t: Seq<u32>, j: int) -> bool {
    0 <= j < t.len() && is_ns_char(t[j]) && t[j] != 0x2C && t[j] != 0x5D && t[j] != 0x7D && t[j] != 0x3A
}

/// What follows does not start right after a name or a tag, with one more of its characters or with `!` or `<`.
pub open spec fn apart(t: Seq<u32>, k: K) -> bool {
    forall|j: int, o: Seq<Item>|
        inside(t, j) && glued(t, j) ==> #[trigger] k(j, o) == none()
}

pub proof fn lemma_apart_pre(t: Seq<u32>, k: K, o: Seq<Item>)
    requires
        apart(t, k),
    ensures
        apart(t, pre(o, k)),
{
}

// --- One item of a kind ---------------------------------------------------------------------------

/// The items are the characters of a text `c`, and the item is `f(c)`.
pub open spec fn of_chars(f: spec_fn(Seq<u32>) -> Item) -> spec_fn(Seq<Item>, Item) -> bool {
    |o: Seq<Item>, x: Item| exists|c: Seq<u32>| o == #[trigger] chars(c) && x == f(c)
}

pub proof fn lemma_of_chars(
    w: spec_fn(Seq<Item>, Item) -> bool,
    f: spec_fn(Seq<u32>) -> Item,
    k: K,
    j: int,
    c: Seq<u32>,
)
    requires
        forall|o: Seq<Item>, x: Item| #[trigger] w(o, x) == of_chars(f)(o, x),
    ensures
        wrapped(w, k)(j, chars(c)) == k(j, seq![f(c)]),
{
    assert(of_chars(f)(chars(c), f(c)));
    assert(w(chars(c), f(c)));
    assert forall|y: Item| #[trigger] w(chars(c), y) implies y == f(c) by {
        assert(of_chars(f)(chars(c), y));
        let d = choose|d: Seq<u32>| chars(c) == #[trigger] chars(d) && y == f(d);
        lemma_chars_inj(c, d);
    }
    wrapped_one(w, k, j, chars(c), f(c));
}

// --- Anchors and aliases --------------------------------------------------------------------------

pub open spec fn names() -> spec_fn(u32) -> bool {
    |c: u32| is_ns_anchor_char(c)
}

/// Where the name after the `&` or `*` at `i` ends, if there is one.
pub open spec fn name_end(t: Seq<u32>, i: int) -> Option<int> {
    if cend(names(), t, i + 1) > i + 1 {
        Some(cend(names(), t, i + 1))
    } else {
        None
    }
}

/// [103] `ns-anchor-name`.
proof fn run_name(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_ns_anchor_name(), t, i, k) == when(
            cend(names(), t, i) > i,
            k(cend(names(), t, i), chars(t.subrange(i, cend(names(), t, i)))),
        ),
{
    let na = g_not_ahead(skip(names()));
    let l = then(na, t, k);
    let j = cend(names(), t, i);
    lemma_cend(names(), t, i);
    run_cat(g_plus(emit(names())), na, t, i, k);
    assert forall|v: int, o: Seq<Item>| #[trigger] l(v, o) == when(
        0 <= v <= t.len() && !(v < t.len() && names()(t[v])),
        k(v, o),
    ) by {
        run_not_ahead_class(names(), t, v, pre(o, k));
        assert(o + e() =~= o);
    }
    run_plus_emit(names(), t, i, l);
    assert(cs(t, i, j) =~= chars(t.subrange(i, j)));
}

/// [101] `c-ns-anchor-property`.
pub proof fn run_anchor(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_c_ns_anchor_property(), t, i, k) == (if i < t.len() && t[i] == 0x26 && name_end(t, i) is Some {
            let j = name_end(t, i)->0;
            k(j, seq![Item::Anchor(t.subrange(i + 1, j))])
        } else {
            none()
        }),
{
    let a = g_cat(ch('&'), p_ns_anchor_name());
    let f = |c: Seq<u32>| Item::Anchor(c);
    let w = |o: Seq<Item>, x: Item|
        exists|c: Seq<u32>| o == #[trigger] chars(c) && x == Item::Anchor(c);
    let u = wrapped(w, k);
    run_node(a, w, t, i, k);
    run_cat(ch('&'), p_ns_anchor_name(), t, i, u);
    run_ch('&', t, i, then(p_ns_anchor_name(), t, u));
    if i < t.len() && t[i] == 0x26 {
        assert(then(p_ns_anchor_name(), t, u)(i + 1, e()) == run(p_ns_anchor_name(), t, i + 1, pre(e(), u)));
        run_name(t, i + 1, u);
        lemma_of_chars(w, f, k, cend(names(), t, i + 1), t.subrange(i + 1, cend(names(), t, i + 1)));
    }
}

/// [104] `c-ns-alias-node`.
pub proof fn run_alias(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_c_ns_alias_node(), t, i, k) == (if i < t.len() && t[i] == 0x2A && name_end(t, i) is Some {
            let j = name_end(t, i)->0;
            k(j, seq![Item::Node(Node::Alias(t.subrange(i + 1, j)))])
        } else {
            none()
        }),
{
    let a = g_cat(ch('*'), p_ns_anchor_name());
    let f = |c: Seq<u32>| Item::Node(Node::Alias(c));
    let w = |o: Seq<Item>, x: Item|
        exists|c: Seq<u32>| o == #[trigger] chars(c) && x == Item::Node(Node::Alias(c));
    let u = wrapped(w, k);
    run_node(a, w, t, i, k);
    run_cat(ch('*'), p_ns_anchor_name(), t, i, u);
    run_ch('*', t, i, then(p_ns_anchor_name(), t, u));
    if i < t.len() && t[i] == 0x2A {
        assert(then(p_ns_anchor_name(), t, u)(i + 1, e()) == run(p_ns_anchor_name(), t, i + 1, pre(e(), u)));
        run_name(t, i + 1, u);
        lemma_of_chars(w, f, k, cend(names(), t, i + 1), t.subrange(i + 1, cend(names(), t, i + 1)));
    }
}

// --- The characters of tags -----------------------------------------------------------------------

/// How long the `ns-uri-char` at `i` is, or, for `tag`, the `ns-tag-char`: 0 if there is none.
pub open spec fn uri_len(tag: bool, t: Seq<u32>, i: int) -> int {
    if !(0 <= i < t.len()) {
        0
    } else if t[i] == 0x25 {
        if i + 2 < t.len() && is_ns_hex_digit(t[i + 1]) && is_ns_hex_digit(t[i + 2]) {
            3
        } else {
            0
        }
    } else if is_uri_single(t[i]) && !(tag && (t[i] == 0x21 || is_c_flow_indicator(t[i]))) {
        1
    } else {
        0
    }
}

/// Where a run of them ends.
pub open spec fn uri_end(tag: bool, t: Seq<u32>, i: int) -> int
    decreases t.len() - i,
{
    if 0 <= i && uri_len(tag, t, i) > 0 {
        uri_end(tag, t, i + uri_len(tag, t, i))
    } else {
        i
    }
}

pub open spec fn uri_part(tag: bool) -> P {
    if tag {
        p_ns_tag_char()
    } else {
        p_ns_uri_char()
    }
}

pub proof fn lemma_uri_end(tag: bool, t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        i <= uri_end(tag, t, i) <= t.len(),
        uri_len(tag, t, uri_end(tag, t, i)) == 0,
        uri_end(tag, t, i) > i <==> uri_len(tag, t, i) > 0,
    decreases t.len() - i,
{
    if uri_len(tag, t, i) > 0 {
        lemma_uri_end(tag, t, i + uri_len(tag, t, i));
    }
}

proof fn lemma_uri_char(t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        0 <= i <= j <= t.len(),
    ensures
        p_ns_uri_char()(t, i, j, o) == (uri_len(false, t, i) > 0 && j == i + uri_len(false, t, i) && o
            == cs(t, i, j)),
{
    let h = emit(|c: u32| is_ns_hex_digit(c));
    let s = emit(|c: u32| is_uri_single(c));
    let k = |v: int, q: Seq<Item>| |out: Seq<Item>| v == j && q == o;
    let u = p_uri_escape();
    if 0 <= i <= j <= t.len() {
        run_cat(emit_ch('%'), g_cat(h, h), t, i, k);
        let k1 = then(g_cat(h, h), t, k);
        run_emit_ch('%', t, i, k1);
        if i < t.len() {
            let o1 = seq![Item::Char(0x25u32)];
            run_cat(h, h, t, i + 1, pre(o1, k));
            let k2 = then(h, t, pre(o1, k));
            run_emits(|c: u32| is_ns_hex_digit(c), t, i + 1, k2);
            if i + 1 < t.len() {
                let o2 = seq![Item::Char(t[i + 1])];
                run_emits(|c: u32| is_ns_hex_digit(c), t, i + 2, pre(o2, pre(o1, k)));
                if i + 2 < t.len() && t[i] == 0x25 {
                    let o3 = seq![Item::Char(t[i + 2])];
                    assert(o1 + (o2 + o3) =~= cs(t, i, i + 3));
                }
            }
        }
        // `k` holds of one match only, so `run` says whether that is one.
        reveal(run);
        assert(u(t, i, j, o) == run(u, t, i, k)(e()));
        if i < t.len() {
            lemma_cs_one(t, i);
        }
    }
}

/// One `ns-uri-char` or `ns-tag-char`.
pub proof fn run_uri_char(tag: bool, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(uri_part(tag), t, i, k) == when(
            uri_len(tag, t, i) > 0,
            k(i + uri_len(tag, t, i), cs(t, i, i + uri_len(tag, t, i))),
        ),
{
    let a = uri_part(tag);
    let m = i + uri_len(tag, t, i);
    let fl = skip(|c: u32| is_c_flow_indicator(c));
    assert forall|j: int, o: Seq<Item>| i <= j <= t.len() implies #[trigger] a(t, i, j, o) == (uri_len(
        tag,
        t,
        i,
    ) > 0 && j == m && o == cs(t, i, j)) by {
        lemma_uri_char(t, i, j, o);
        if tag {
            let b = g_minus(p_ns_uri_char(), ch('!'));
            assert(a(t, i, j, o) == (b(t, i, j, o) && !exists|p: Seq<Item>| #[trigger] fl(t, i, j, p)));
            assert(b(t, i, j, o) == (p_ns_uri_char()(t, i, j, o) && !exists|p: Seq<Item>| #[trigger]
                ch('!')(t, i, j, p)));
            if 0 <= i < t.len() && j == i + 1 {
                if t[i] == 0x21 {
                    assert(ch('!')(t, i, j, e()));
                }
                if is_c_flow_indicator(t[i]) {
                    assert(fl(t, i, j, e()));
                }
            }
        }
    }
    if uri_len(tag, t, i) > 0 {
        run_one(a, t, i, k, m, cs(t, i, m));
    } else {
        run_none(a, t, i, k);
    }
}

} // verus!
