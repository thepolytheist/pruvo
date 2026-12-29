//! How large the nodes are that a text writes: no more than twice its length and one for each document, and their
//! texts together no longer than it. It is proven of every production that emits something, from the grammar's
//! combinators up.

#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::flow::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::stream::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

// --- Weights --------------------------------------------------------------------------------------

pub open spec fn one(k: bool) -> nat {
    if k {
        1
    } else {
        0
    }
}

/// The characters of the scalars in `n`, and with `k`, one for each node but an alias.
pub open spec fn own(n: Node, k: bool) -> nat
    decreases n,
{
    match n {
        Node::Alias(_) => 0,
        Node::Scalar { text, .. } => one(k) + text.len(),
        Node::Sequence { nodes, .. } => one(k) + own_all(nodes, k),
        Node::Mapping { entries, .. } => one(k) + own_entries(entries, k),
    }
}

pub open spec fn own_all(ns: Seq<Node>, k: bool) -> nat
    decreases ns,
{
    if ns.len() == 0 {
        0
    } else {
        own(ns[0], k) + own_all(ns.drop_first(), k)
    }
}

pub open spec fn own_entries(es: Seq<Entry>, k: bool) -> nat
    decreases es,
{
    if es.len() == 0 {
        0
    } else {
        own(es[0].key, k) + own(es[0].value, k) + own_entries(es.drop_first(), k)
    }
}

pub open spec fn weight(x: Item, k: bool) -> nat {
    match x {
        Item::Char(_) => 1,
        Item::Text(c) => c.len(),
        Item::Node(n) => own(n, k),
        Item::Document(d) => own(d.root, k),
        _ => 0,
    }
}

pub open spec fn weigh(o: Seq<Item>, k: bool) -> nat
    decreases o.len(),
{
    if o.len() == 0 {
        0
    } else {
        weight(o[0], k) + weigh(o.drop_first(), k)
    }
}

proof fn lemma_weigh_cut(o: Seq<Item>, n: int, k: bool)
    requires
        0 <= n <= o.len(),
    ensures
        weigh(o, k) == weigh(o.take(n), k) + weigh(o.skip(n), k),
    decreases n,
{
    if n > 0 {
        let r = o.drop_first();
        lemma_weigh_cut(r, n - 1, k);
        assert(o.take(n).drop_first() =~= r.take(n - 1));
        assert(o.skip(n) =~= r.skip(n - 1));
    } else {
        assert(o.skip(0) =~= o);
    }
}

pub proof fn lemma_weigh_last_cut(o: Seq<Item>, k: bool)
    requires
        o.len() > 0,
    ensures
        weigh(o, k) == weigh(o.drop_last(), k) + weight(o.last(), k),
{
    lemma_weigh_cut(o, o.len() - 1, k);
    assert(o.skip(o.len() - 1) =~= seq![o.last()]);
    assert(o.take(o.len() - 1) =~= o.drop_last());
    lemma_weigh_one(o.last(), k);
}

proof fn lemma_weigh_one(x: Item, k: bool)
    ensures
        weigh(seq![x], k) == weight(x, k),
{
    reveal_with_fuel(weigh, 2);
    assert(seq![x].drop_first() =~= Seq::empty());
}

proof fn lemma_weigh_chars(c: Seq<u32>, k: bool)
    ensures
        weigh(chars(c), k) == c.len(),
    decreases c.len(),
{
    if c.len() > 0 {
        assert(chars(c).drop_first() =~= chars(c.drop_first()));
        lemma_weigh_chars(c.drop_first(), k);
    }
}

proof fn lemma_weigh_nodes(ns: Seq<Node>, k: bool)
    ensures
        weigh(nodes(ns), k) == own_all(ns, k),
    decreases ns.len(),
{
    if ns.len() > 0 {
        assert(nodes(ns).drop_first() =~= nodes(ns.drop_first()));
        lemma_weigh_nodes(ns.drop_first(), k);
    }
}

proof fn lemma_own_entries(es: Seq<Entry>, k: bool)
    ensures
        own_all(keys_and_values(es), k) == own_entries(es, k),
    decreases es.len(),
{
    if es.len() > 0 {
        let r = keys_and_values(es.drop_first());
        let ns = keys_and_values(es);
        assert(ns.drop_first() =~= seq![es[0].value] + r);
        assert(ns.drop_first().drop_first() =~= r);
        lemma_own_entries(es.drop_first(), k);
        assert(own_all(ns, k) == own(es[0].key, k) + own_all(ns.drop_first(), k));
        assert(own_all(ns.drop_first(), k) == own(es[0].value, k) + own_all(r, k));
    }
}

proof fn lemma_joined(c: Seq<u32>)
    ensures
        joined(c).len() <= c.len(),
    decreases c.len(),
{
    if c.len() > 0 {
        lemma_joined(c.subrange(1, c.len() as int));
        if c.len() >= 2 {
            lemma_joined(c.subrange(2, c.len() as int));
        }
    }
}

// --- What a part may write ------------------------------------------------------------------------

pub open spec fn room(n: int, d: int, k: bool) -> int {
    if k {
        2 * n + d
    } else {
        n
    }
}

/// What `a` writes over a text weighs at most twice its length and `d`, or its length alone without `k`.
pub open spec fn fit(a: P, d: int, k: bool) -> bool {
    forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
        a(t, i, j, o) ==> i <= j && weigh(o, k) <= room(j - i, d, k)
}

proof fn up(a: P, d: int, e: int, k: bool)
    requires
        fit(a, d, k),
        d <= e,
    ensures
        fit(a, e, k),
{
}

proof fn cat(a: P, d: int, b: P, e: int, k: bool)
    requires
        fit(a, d, k),
        fit(b, e, k),
    ensures
        fit(g_cat(a, b), d + e, k),
{
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] g_cat(a, b)(t, i, j, o) implies i <= j && weigh(o, k)
        <= room(j - i, d + e, k) by {
        let (m, n) = choose|m: int, n: int|
            i <= m <= j && 0 <= n <= o.len() && #[trigger] a(t, i, m, o.take(n)) && b(t, m, j, o.skip(n));
        lemma_weigh_cut(o, n, k);
    }
}

broadcast proof fn cat_0(a: P, b: P, k: bool)
    requires
        fit(a, 0, k),
        fit(b, 0, k),
    ensures
        #[trigger] fit(g_cat(a, b), 0, k),
{
    cat(a, 0, b, 0, k);
}

broadcast proof fn alt(a: P, b: P, d: int, k: bool)
    requires
        fit(a, d, k),
        fit(b, d, k),
    ensures
        #[trigger] fit(g_alt(a, b), d, k),
{
}

broadcast proof fn minus(a: P, b: P, d: int, k: bool)
    requires
        fit(a, d, k),
    ensures
        #[trigger] fit(g_minus(a, b), d, k),
{
}

broadcast proof fn emits(c: spec_fn(u32) -> bool, k: bool)
    ensures
        #[trigger] fit(emit(c), 0, k),
{
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] emit(c)(t, i, j, o) implies i <= j && weigh(o, k)
        <= room(j - i, 0, k) by {
        lemma_weigh_one(Item::Char(t[i]), k);
    }
}

/// A character that is not written pays for two.
broadcast proof fn skips(c: spec_fn(u32) -> bool, k: bool)
    ensures
        #[trigger] fit(skip(c), 0, k),
        fit(skip(c), -2, k),
{
}

broadcast proof fn heres(p: spec_fn(Seq<u32>, int) -> bool, k: bool)
    ensures
        #[trigger] fit(g_here(p), 0, k),
{
}

proof fn lit(s: Seq<u32>, k: bool)
    ensures
        fit(g_lit(s), -2 * s.len(), k),
{
}

broadcast proof fn lits(s: Seq<u32>, k: bool)
    ensures
        #[trigger] fit(g_lit(s), 0, k),
{
}

proof fn lemma_star(a: P, k: bool, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        fit(a, 0, k),
        in_g_star(a, t, i, j, o),
    ensures
        i <= j,
        weigh(o, k) <= room(j - i, 0, k),
    decreases j - i,
{
    if i < j {
        let (m, n) = choose|m: int, n: int|
            i < m <= j && 0 <= n <= o.len() && #[trigger] a(t, i, m, o.take(n)) && in_g_star(a, t, m, j, o.skip(n));
        lemma_weigh_cut(o, n, k);
        lemma_star(a, k, t, m, j, o.skip(n));
    }
}

broadcast proof fn star(a: P, k: bool)
    requires
        fit(a, 0, k),
    ensures
        #[trigger] fit(g_star(a), 0, k),
{
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] g_star(a)(t, i, j, o) implies i <= j && weigh(o, k)
        <= room(j - i, 0, k) by {
        lemma_star(a, k, t, i, j, o);
    }
}

proof fn opt(a: P, d: int, k: bool)
    requires
        fit(a, d, k),
        d >= 0,
    ensures
        fit(g_opt(a), d, k),
{
    up(g_empty(), 0, d, k);
}

proof fn some(f: spec_fn(nat) -> P, d: int, k: bool)
    requires
        forall|m: nat| fit(#[trigger] f(m), d, k),
    ensures
        fit(g_some(f), d, k),
{
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] g_some(f)(t, i, j, o) implies i <= j && weigh(o, k)
        <= room(j - i, d, k) by {
        let m = choose|m: nat| (#[trigger] f(m))(t, i, j, o);
        assert(fit(f(m), d, k));
    }
}

proof fn until(stop: spec_fn(Seq<u32>, int) -> bool, a: P, d: int, k: bool)
    requires
        fit(a, d, k),
    ensures
        fit(g_until(stop, a), d, k),
{
}

/// One item from others, that weighs at most `e` more.
proof fn item(a: P, w: spec_fn(Seq<Item>, Item) -> bool, d: int, e: nat, k: bool)
    requires
        fit(a, d, k),
        e == 0 || k,
        forall|o: Seq<Item>, x: Item| #[trigger] w(o, x) ==> weight(x, k) <= weigh(o, k) + e,
    ensures
        fit(g_node(a, w), d + e, k),
{
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] g_node(a, w)(t, i, j, o) implies i <= j && weigh(o, k)
        <= room(j - i, d + e, k) by {
        let (inner, x) = choose|inner: Seq<Item>, x: Item| #[trigger] a(t, i, j, inner) && #[trigger] w(inner, x) && o == seq![x];
        lemma_weigh_one(x, k);
    }
}

broadcast proof fn text_0(a: P, k: bool)
    requires
        fit(a, 0, k),
    ensures
        #[trigger] fit(text(a), 0, k),
{
    let w = |o: Seq<Item>, x: Item| exists|c: Seq<u32>| o == #[trigger] chars(c) && x == Item::Text(c);
    assert forall|o: Seq<Item>, x: Item| #[trigger] w(o, x) implies weight(x, k) <= weigh(o, k) + 0 by {
        let c = choose|c: Seq<u32>| o == #[trigger] chars(c) && x == Item::Text(c);
        lemma_weigh_chars(c, k);
    }
    item(a, w, 0, 0, k);
}

/// Items that weigh nothing, or are nodes made of others with nothing more.
broadcast proof fn quiet(a: P, k: bool)
    requires
        fit(a, 0, k),
    ensures
        #![trigger fit(verbatim_tag(a), 0, k)]
        #![trigger fit(shorthand_tag(a), 0, k)]
        #![trigger fit(non_specific_tag(a), 0, k)]
        #![trigger fit(anchor(a), 0, k)]
        #![trigger fit(alias(a), 0, k)]
        #![trigger fit(yaml_directive(a), 0, k)]
        #![trigger fit(tag_directive(a), 0, k)]
        #![trigger fit(reserved_directive(a), 0, k)]
        fit(verbatim_tag(a), 0, k),
        fit(shorthand_tag(a), 0, k),
        fit(non_specific_tag(a), 0, k),
        fit(anchor(a), 0, k),
        fit(alias(a), 0, k),
        fit(yaml_directive(a), 0, k),
        fit(tag_directive(a), 0, k),
        fit(reserved_directive(a), 0, k),
{
    item(a, |o: Seq<Item>, x: Item| exists|c: Seq<u32>| o == #[trigger] chars(c) && x == Item::Tag(Tag::Full(c)), 0, 0, k);
    item(
        a,
        |o: Seq<Item>, x: Item|
            exists|h: Seq<u32>, s: Seq<u32>|
                o == #[trigger] two_texts(h, s) && x == Item::Tag(Tag::Shorthand { handle: h, suffix: s }),
        0,
        0,
        k,
    );
    item(a, |o: Seq<Item>, x: Item| o.len() == 0 && x == Item::Tag(Tag::NonSpecific), 0, 0, k);
    item(a, |o: Seq<Item>, x: Item| exists|c: Seq<u32>| o == #[trigger] chars(c) && x == Item::Anchor(c), 0, 0, k);
    item(a, |o: Seq<Item>, x: Item| exists|c: Seq<u32>| o == #[trigger] chars(c) && x == Item::Node(Node::Alias(c)), 0, 0, k);
    item(
        a,
        |o: Seq<Item>, x: Item|
            exists|m: Seq<u32>, n: Seq<u32>|
                o == #[trigger] two_texts(m, n) && x == Item::Directive(Directive::Yaml { major: m, minor: n }),
        0,
        0,
        k,
    );
    item(
        a,
        |o: Seq<Item>, x: Item|
            exists|h: Seq<u32>, p: Seq<u32>|
                o == #[trigger] two_texts(h, p) && x == Item::Directive(Directive::Tag { handle: h, prefix: p }),
        0,
        0,
        k,
    );
    item(
        a,
        |o: Seq<Item>, x: Item|
            exists|n: Seq<u32>, ps: Seq<Seq<u32>>|
                o == #[trigger] texts(seq![n] + ps) && x == Item::Directive(Directive::Reserved { name: n, parameters: ps }),
        0,
        0,
        k,
    );
}

/// A break that is one character of the text.
broadcast proof fn breaks(c: u32, k: bool)
    ensures
        #[trigger] fit(standing_for(p_b_break(), c), 0, k),
{
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] standing_for(p_b_break(), c)(t, i, j, o) implies i <= j
        && weigh(o, k) <= room(j - i, 0, k) by {
        lemma_weigh_one(Item::Char(c), k);
        lemma_break_len(t, i, j);
    }
}

proof fn lemma_break_len(t: Seq<u32>, i: int, j: int)
    ensures
        forall|o: Seq<Item>| #[trigger] p_b_break()(t, i, j, o) ==> i < j,
{
}

broadcast group zeros {
    cat_0,
    alt,
    minus,
    emits,
    skips,
    heres,
    lits,
    star,
    text_0,
    quiet,
    breaks,
}

/// The digits of an escape are one character, and what is before them pays for it.
proof fn lemma_hexes(m: P, a: P, k: bool)
    requires
        fit(a, 0, k),
        forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] m(t, i, j, o) ==> i < j && o.len() == 0,
    ensures
        fit(g_cat(m, hex_char(a)), 0, k),
{
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] g_cat(m, hex_char(a))(t, i, j, o) implies i <= j && weigh(
        o,
        k,
    ) <= room(j - i, 0, k) by {
        let (e, n) = choose|e: int, n: int|
            i <= e <= j && 0 <= n <= o.len() && #[trigger] m(t, i, e, o.take(n)) && hex_char(a)(t, e, j, o.skip(n));
        lemma_weigh_cut(o, n, k);
        lemma_weigh_one(o.skip(n)[0], k);
        assert(o.skip(n) =~= seq![o.skip(n)[0]]);
    }
}

/// One character for one.
broadcast proof fn emits_one(c: spec_fn(u32) -> bool, out: spec_fn(u32) -> Seq<Item>, k: bool)
    requires
        forall|x: u32| (#[trigger] out(x)).len() == 1 && out(x)[0] is Char,
    ensures
        #[trigger] fit(g_emit(c, out), 0, k),
{
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] g_emit(c, out)(t, i, j, o) implies i <= j && weigh(
        o,
        k,
    ) <= room(j - i, 0, k) by {
        assert(o =~= seq![o[0]]);
        lemma_weigh_one(o[0], k);
    }
}

proof fn lemma_escape(k: bool)
    ensures
        fit(p_c_ns_esc_char(), 0, k),
{
    broadcast use {zeros, emits_one};

    lemma_hexes(ch('x'), hex2(), k);
    assert(fit(hex4(), 0, k));
    lemma_hexes(ch('u'), hex4(), k);
    lemma_hexes(ch('U'), hex8(), k);
}

// --- Spaces, comments and properties --------------------------------------------------------------

broadcast proof fn indent(n: int, k: bool)
    ensures
        #[trigger] fit(p_s_indent(n), 0, k),
    decreases n,
{
    broadcast use zeros;

    if n > 0 {
        indent(n - 1, k);
    }
}

broadcast proof fn indent_less(n: int, k: bool)
    ensures
        #[trigger] fit(p_s_indent_less_than(n), 0, k),
    decreases n,
{
    broadcast use zeros;

    if n > 1 {
        indent_less(n - 1, k);
    }
}

broadcast proof fn indent_most(n: int, k: bool)
    ensures
        #[trigger] fit(p_s_indent_less_or_equal(n), 0, k),
    decreases n,
{
    broadcast use zeros;

    if n > 0 {
        indent_most(n - 1, k);
    }
}

broadcast proof fn in_line(k: bool)
    ensures
        #[trigger] fit(p_s_separate_in_line(), 0, k),
{
    broadcast use zeros;

}

broadcast proof fn line_prefix(n: int, c: Ctx, k: bool)
    ensures
        #[trigger] fit(p_s_line_prefix(n, c), 0, k),
{
    broadcast use {zeros, indent, in_line};

}

broadcast proof fn flow_prefix(n: int, k: bool)
    ensures
        #[trigger] fit(p_s_flow_line_prefix(n), 0, k),
{
    broadcast use {zeros, indent, in_line};

}

broadcast proof fn empty_line(n: int, c: Ctx, k: bool)
    ensures
        #[trigger] fit(p_l_empty(n, c), 0, k),
{
    broadcast use {zeros, line_prefix, indent_less};

}

broadcast proof fn folded(n: int, c: Ctx, k: bool)
    ensures
        #[trigger] fit(p_b_l_folded(n, c), 0, k),
{
    broadcast use {zeros, empty_line};

    assert(fit(p_b_l_trimmed(n, c), 0, k));
}

broadcast proof fn flow_folded(n: int, k: bool)
    ensures
        #[trigger] fit(p_s_flow_folded(n), 0, k),
{
    broadcast use {zeros, folded, in_line, flow_prefix};

}

broadcast proof fn comment(k: bool)
    ensures
        #[trigger] fit(p_l_comment(), 0, k),
{
    broadcast use {zeros, in_line};

    assert(fit(p_c_nb_comment_text(), 0, k));
}

broadcast proof fn comments(k: bool)
    ensures
        #[trigger] fit(p_s_l_comments(), 0, k),
{
    broadcast use {zeros, in_line, comment};

    assert(fit(p_c_nb_comment_text(), 0, k));
    assert(fit(p_s_b_comment(), 0, k));
}

broadcast proof fn separate(n: int, c: Ctx, k: bool)
    ensures
        #[trigger] fit(p_s_separate(n, c), 0, k),
{
    broadcast use {zeros, in_line, comments, flow_prefix};

    assert(fit(p_s_separate_lines(n), 0, k));
}

broadcast proof fn anchor_name(k: bool)
    ensures
        #[trigger] fit(p_ns_anchor_name(), 0, k),
{
    broadcast use zeros;

}

broadcast proof fn properties(n: int, c: Ctx, k: bool)
    ensures
        #[trigger] fit(p_c_ns_properties(n, c), 0, k),
{
    broadcast use {zeros, separate, anchor_name};

    assert(fit(p_ns_uri_char(), 0, k));
    assert(fit(p_ns_tag_char(), 0, k));
    assert(fit(p_c_named_tag_handle(), 0, k));
    assert(fit(p_c_tag_handle(), 0, k));
    assert(fit(p_c_verbatim_tag(), 0, k));
    assert(fit(p_c_ns_shorthand_tag(), 0, k));
    assert(fit(p_c_non_specific_tag(), 0, k));
    assert(fit(p_c_ns_tag_property(), 0, k));
    assert(fit(p_c_ns_anchor_property(), 0, k));
}

broadcast proof fn alias_node(k: bool)
    ensures
        #[trigger] fit(p_c_ns_alias_node(), 0, k),
{
    broadcast use {zeros, anchor_name};

}

// --- Nodes ----------------------------------------------------------------------------------------

broadcast proof fn scalars(a: P, plain: bool, k: bool)
    requires
        fit(a, 0, k),
    ensures
        #[trigger] fit(scalar(a, plain), 1, k),
{
    let w = |o: Seq<Item>, x: Item|
        exists|c: Seq<u32>|
            o == #[trigger] chars(c) && x == Item::Node(Node::Scalar { props: no_props(), text: joined(c), plain });
    assert forall|o: Seq<Item>, x: Item| #[trigger] w(o, x) implies weight(x, k) <= weigh(o, k) + one(k) by {
        let c = choose|c: Seq<u32>|
            o == #[trigger] chars(c) && x == Item::Node(Node::Scalar { props: no_props(), text: joined(c), plain });
        lemma_weigh_chars(c, k);
        lemma_joined(c);
    }
    item(a, w, 0, one(k), k);
}

proof fn sequences(a: P, d: int, k: bool)
    requires
        fit(a, d, k),
    ensures
        fit(sequence(a), d + 1, k),
{
    let w = nodes_as_sequence();
    assert forall|o: Seq<Item>, x: Item| #[trigger] w(o, x) implies weight(x, k) <= weigh(o, k) + one(k) by {
        let ns = choose|ns: Seq<Node>|
            o == #[trigger] nodes(ns) && x == Item::Node(Node::Sequence { props: no_props(), nodes: ns });
        lemma_weigh_nodes(ns, k);
    }
    item(a, w, d, one(k), k);
}

proof fn mappings(a: P, d: int, k: bool)
    requires
        fit(a, d, k),
    ensures
        fit(mapping(a), d + 1, k),
{
    let w = nodes_as_mapping();
    assert forall|o: Seq<Item>, x: Item| #[trigger] w(o, x) implies weight(x, k) <= weigh(o, k) + one(k) by {
        let es = choose|es: Seq<Entry>|
            o == nodes(#[trigger] keys_and_values(es)) && x == Item::Node(Node::Mapping { props: no_props(), entries: es });
        lemma_weigh_nodes(keys_and_values(es), k);
        lemma_own_entries(es, k);
    }
    item(a, w, d, one(k), k);
}

proof fn lemma_weigh_last(o: Seq<Item>, k: bool)
    requires
        o.len() > 0,
    ensures
        weight(o.last(), k) <= weigh(o, k),
{
    lemma_weigh_cut(o, o.len() - 1, k);
    assert(o.skip(o.len() - 1) =~= seq![o.last()]);
    lemma_weigh_one(o.last(), k);
}

broadcast proof fn node_1(a: P, k: bool)
    requires
        fit(a, 1, k),
    ensures
        #[trigger] fit(node(a), 1, k),
{
    let w = props_and_node();
    assert forall|o: Seq<Item>, x: Item| #[trigger] w(o, x) implies weight(x, k) <= weigh(o, k) + 0 by {
        lemma_weigh_last(o, k);
    }
    item(a, w, 1, 0, k);
}

proof fn documents_fit(a: P, d: int, k: bool)
    requires
        fit(a, d, k),
    ensures
        fit(document(a), d, k),
{
    let w = directives_and_node();
    assert forall|o: Seq<Item>, x: Item| #[trigger] w(o, x) implies weight(x, k) <= weigh(o, k) + 0 by {
        lemma_weigh_last(o, k);
    }
    item(a, w, d, 0, k);
}

/// A part that writes nodes, after one that writes nothing.
broadcast proof fn cat_01(a: P, b: P, k: bool)
    requires
        fit(a, 0, k),
        fit(b, 1, k),
    ensures
        #[trigger] fit(g_cat(a, b), 1, k),
{
    cat(a, 0, b, 1, k);
}

broadcast proof fn cat_10(a: P, b: P, k: bool)
    requires
        fit(a, 1, k),
        fit(b, 0, k),
    ensures
        #[trigger] fit(g_cat(a, b), 1, k),
{
    cat(a, 1, b, 0, k);
}

broadcast proof fn alt_01(a: P, b: P, k: bool)
    requires
        fit(a, 0, k),
        fit(b, 1, k),
    ensures
        #[trigger] fit(g_alt(a, b), 1, k),
{
}

broadcast group ones {
    zeros,
    scalars,
    node_1,
    cat_01,
    cat_10,
    alt_01,
    separate,
    comments,
    properties,
    alias_node,
    indent,
}

broadcast proof fn empty_node(k: bool)
    ensures
        #[trigger] fit(p_e_node(), 1, k),
{
    broadcast use ones;

}

// --- Flow scalars ---------------------------------------------------------------------------------

broadcast proof fn double_quoted(n: int, c: Ctx, k: bool)
    ensures
        #[trigger] fit(p_c_double_quoted(n, c), 1, k),
{
    broadcast use {zeros, scalars, flow_folded, flow_prefix, empty_line};

    lemma_escape(k);
    assert(fit(p_nb_double_char(), 0, k));
    assert(fit(p_ns_double_char(), 0, k));
    assert(fit(p_nb_ns_double_in_line(), 0, k));
    assert(fit(p_s_double_escaped(n), 0, k));
    assert(fit(p_s_double_break(n), 0, k));
    let f = |h: nat| s_double_next_line_at(h, n);
    assert forall|h: nat| fit(#[trigger] f(h), 0, k) by {
        double_lines(h, n, k);
    }
    some(f, 0, k);
    assert(fit(p_nb_double_multi_line(n), 0, k));
    assert(fit(p_nb_double_text(n, c), 0, k));
}

proof fn double_lines(h: nat, n: int, k: bool)
    requires
        fit(p_ns_double_char(), 0, k),
        fit(p_nb_ns_double_in_line(), 0, k),
        fit(p_s_double_break(n), 0, k),
    ensures
        fit(s_double_next_line_at(h, n), 0, k),
    decreases h,
{
    broadcast use zeros;

    if h > 0 {
        double_lines((h - 1) as nat, n, k);
    }
}

broadcast proof fn single_quoted(n: int, c: Ctx, k: bool)
    ensures
        #[trigger] fit(p_c_single_quoted(n, c), 1, k),
{
    broadcast use {zeros, scalars, flow_folded};

    assert(fit(p_nb_single_char(), 0, k));
    assert(fit(p_ns_single_char(), 0, k));
    assert(fit(p_nb_ns_single_in_line(), 0, k));
    let f = |h: nat| s_single_next_line_at(h, n);
    assert forall|h: nat| fit(#[trigger] f(h), 0, k) by {
        single_lines(h, n, k);
    }
    some(f, 0, k);
    assert(fit(p_nb_single_multi_line(n), 0, k));
    assert(fit(p_nb_single_text(n, c), 0, k));
}

proof fn single_lines(h: nat, n: int, k: bool)
    requires
        fit(p_ns_single_char(), 0, k),
        fit(p_nb_ns_single_in_line(), 0, k),
    ensures
        fit(s_single_next_line_at(h, n), 0, k),
    decreases h,
{
    broadcast use {zeros, flow_folded};

    if h > 0 {
        single_lines((h - 1) as nat, n, k);
    }
}

broadcast proof fn plain(n: int, c: Ctx, k: bool)
    ensures
        #[trigger] fit(p_ns_plain(n, c), 1, k),
{
    broadcast use {zeros, scalars, flow_folded};

    assert(fit(p_ns_plain_first(c), 0, k));
    assert(fit(p_ns_plain_char(c), 0, k));
    assert(fit(p_nb_ns_plain_in_line(c), 0, k));
    assert(fit(p_ns_plain_one_line(c), 0, k));
    assert(fit(p_s_ns_plain_next_line(n, c), 0, k));
    assert(fit(p_ns_plain_multi_line(n, c), 0, k));
}

// --- Flow collections -----------------------------------------------------------------------------

/// Every node of `f` fits.
pub open spec fn nested(f: Nested, k: bool) -> bool {
    forall|n: int, c: Ctx| fit(#[trigger] f(n, c), 1, k)
}

broadcast proof fn yaml_node(n: int, c: Ctx, k: bool)
    ensures
        #[trigger] fit(p_ns_flow_yaml_node(n, c), 1, k),
{
    broadcast use {ones, plain};

}

proof fn flow_node(f: Nested, n: int, c: Ctx, k: bool)
    requires
        nested(f, k),
    ensures
        fit(ns_flow_node_with(f, n, c), 1, k),
        fit(c_flow_json_node_with(f, n, c), 1, k),
{
    broadcast use {ones, plain};

    assert(fit(f(n, c), 1, k));
    assert(fit(ns_flow_content_with(f, n, c), 1, k));
}

/// `:` and what comes after it.
proof fn flow_value(f: Nested, n: int, c: Ctx, k: bool)
    requires
        nested(f, k),
    ensures
        fit(c_ns_flow_map_separate_value_with(f, n, c), -1, k),
        fit(c_ns_flow_map_adjacent_value_with(f, n, c), -1, k),
{
    broadcast use {ones, empty_node};

    flow_node(f, n, c, k);
    let m = |x: u32| x == ':' as u32;
    skips(m, k);
    let a = g_cat(
        g_not_ahead(skip(|x: u32| is_ns_plain_safe(x, c))),
        g_alt(g_cat(p_s_separate(n, c), ns_flow_node_with(f, n, c)), p_e_node()),
    );
    assert(fit(a, 1, k));
    cat(ch(':'), -2, a, 1, k);
    let b = g_alt(g_cat(g_opt(p_s_separate(n, c)), ns_flow_node_with(f, n, c)), p_e_node());
    assert(fit(b, 1, k));
    cat(ch(':'), -2, b, 1, k);
}

proof fn flow_map_entry(f: Nested, n: int, c: Ctx, k: bool)
    requires
        nested(f, k),
    ensures
        fit(ns_flow_map_explicit_entry_with(f, n, c), 2, k),
        fit(ns_flow_map_entry_with(f, n, c), 2, k),
        fit(c_ns_flow_map_empty_key_entry_with(f, n, c), 0, k),
{
    broadcast use {ones, empty_node, yaml_node};

    flow_node(f, n, c, k);
    flow_value(f, n, c, k);
    let s = g_opt(p_s_separate(n, c));
    let v = c_ns_flow_map_separate_value_with(f, n, c);
    let w = c_ns_flow_map_adjacent_value_with(f, n, c);
    cat(s, 0, v, -1, k);
    cat(s, 0, w, -1, k);
    up(g_cat(s, v), -1, 1, k);
    up(g_cat(s, w), -1, 1, k);
    cat(p_ns_flow_yaml_node(n, c), 1, g_alt(g_cat(s, v), p_e_node()), 1, k);
    cat(c_flow_json_node_with(f, n, c), 1, g_alt(g_cat(s, w), p_e_node()), 1, k);
    cat(p_e_node(), 1, v, -1, k);
    let e = c_ns_flow_map_empty_key_entry_with(f, n, c);
    up(e, 0, 2, k);
    assert(fit(ns_flow_map_yaml_key_entry_with(f, n, c), 2, k));
    assert(fit(c_ns_flow_map_json_key_entry_with(f, n, c), 2, k));
    assert(fit(ns_flow_map_implicit_entry_with(f, n, c), 2, k));
    cat(p_e_node(), 1, p_e_node(), 1, k);
    let x = ns_flow_map_explicit_entry_with(f, n, c);
    assert(fit(x, 2, k));
    explicit(x, n, c, k);
    up(cat3(ch('?'), p_s_separate(n, c), x), 0, 2, k);
}

/// `?` and an entry.
proof fn explicit(x: P, n: int, c: Ctx, k: bool)
    requires
        fit(x, 2, k),
    ensures
        fit(cat3(ch('?'), p_s_separate(n, c), x), 0, k),
{
    broadcast use ones;

    skips(|x: u32| x == '?' as u32, k);
    cat(p_s_separate(n, c), 0, x, 2, k);
    cat(ch('?'), -2, g_cat(p_s_separate(n, c), x), 2, k);
}

proof fn flow_pair(f: Nested, n: int, c: Ctx, k: bool)
    requires
        nested(f, k),
    ensures
        fit(ns_flow_pair_with(f, n, c), 1, k),
{
    broadcast use {ones, empty_node, yaml_node, in_line};

    flow_map_entry(f, n, c, k);
    flow_value(f, n, c, k);
    explicit(ns_flow_map_explicit_entry_with(f, n, c), n, c, k);
    implicit_keys(f, Ctx::FlowKey, k);
    cat(p_ns_s_implicit_yaml_key(Ctx::FlowKey), 1, c_ns_flow_map_separate_value_with(f, n, c), -1, k);
    cat(c_s_implicit_json_key_with(f, Ctx::FlowKey), 1, c_ns_flow_map_adjacent_value_with(f, n, c), -1, k);
    assert(fit(ns_flow_pair_yaml_key_entry_with(f, n, c), 0, k));
    assert(fit(c_ns_flow_pair_json_key_entry_with(f, n, c), 0, k));
    let e = ns_flow_pair_entry_with(f, n, c);
    assert(fit(e, 0, k));
    mappings(g_alt(cat3(ch('?'), p_s_separate(n, c), ns_flow_map_explicit_entry_with(f, n, c)), e), 0, k);
}

proof fn implicit_keys(f: Nested, c: Ctx, k: bool)
    requires
        nested(f, k),
    ensures
        fit(p_ns_s_implicit_yaml_key(c), 1, k),
        fit(c_s_implicit_json_key_with(f, c), 1, k),
{
    broadcast use {ones, yaml_node, in_line};

    flow_node(f, 0, c, k);
    assert(fit(g_cat(p_ns_flow_yaml_node(0, c), g_opt(p_s_separate_in_line())), 1, k));
    assert(fit(g_cat(c_flow_json_node_with(f, 0, c), g_opt(p_s_separate_in_line())), 1, k));
}

/// Entries with a `,` after each but the last, that write at most two nodes more than they have room for.
proof fn flow_entries(h: nat, e: P, n: int, c: Ctx, d: int, k: bool)
    requires
        fit(e, d, k),
        0 <= d <= 2,
    ensures
        fit(flow_entries_at(h, e, n, c), d, k),
    decreases h,
{
    broadcast use {zeros, separate};

    if h > 0 {
        let m = flow_entries_at((h - 1) as nat, e, n, c);
        let s = g_opt(p_s_separate(n, c));
        flow_entries((h - 1) as nat, e, n, c, d, k);
        opt(m, d, k);
        cat(s, 0, g_opt(m), d, k);
        skips(|x: u32| x == ',' as u32, k);
        cat(ch(','), -2, g_cat(s, g_opt(m)), d, k);
        let r = cat3(ch(','), s, g_opt(m));
        up(r, d - 2, 0, k);
        opt(r, 0, k);
        assert(fit(g_cat(s, g_opt(r)), 0, k));
        cat(e, d, g_cat(s, g_opt(r)), 0, k);
    }
}

proof fn json_content(f: Nested, n: int, c: Ctx, k: bool)
    requires
        nested(f, k),
    ensures
        fit(c_flow_json_content_with(f, n, c), 1, k),
{
    broadcast use {zeros, separate, single_quoted, double_quoted};

    let z = in_flow(c);
    let s = g_opt(p_s_separate(n, c));
    flow_node(f, n, z, k);
    flow_pair(f, n, z, k);
    flow_map_entry(f, n, z, k);
    let e = ns_flow_seq_entry_with(f, n, z);
    assert(fit(e, 1, k));
    let g = |h: nat| flow_entries_at(h, e, n, z);
    assert forall|h: nat| fit(#[trigger] g(h), 1, k) by {
        flow_entries(h, e, n, z, 1, k);
    }
    some(g, 1, k);
    bracketed('[', ']', s, in_flow_with(f, n, c), 1, k);
    sequences(cat4(ch('['), s, g_opt(in_flow_with(f, n, c)), ch(']')), -3, k);
    up(c_flow_sequence_with(f, n, c), -2, 1, k);
    let e = ns_flow_map_entry_with(f, n, z);
    let g = |h: nat| flow_entries_at(h, e, n, z);
    assert forall|h: nat| fit(#[trigger] g(h), 2, k) by {
        flow_entries(h, e, n, z, 2, k);
    }
    some(g, 2, k);
    let m = ns_s_flow_map_entries_with(f, n, z);
    bracketed('{', '}', s, m, 2, k);
    mappings(cat4(ch('{'), s, g_opt(m), ch('}')), -2, k);
    up(c_flow_mapping_with(f, n, c), -1, 1, k);
}

proof fn bracketed(a: char, b: char, s: P, m: P, d: int, k: bool)
    requires
        fit(s, 0, k),
        fit(m, d, k),
        d >= 0,
    ensures
        fit(cat4(ch(a), s, g_opt(m), ch(b)), d - 4, k),
{
    broadcast use zeros;

    opt(m, d, k);
    skips(|x: u32| x == a as u32, k);
    skips(|x: u32| x == b as u32, k);
    cat(g_opt(m), d, ch(b), -2, k);
    cat(s, 0, g_cat(g_opt(m), ch(b)), d - 2, k);
    cat(ch(a), -2, cat3(s, g_opt(m), ch(b)), d - 2, k);
}

proof fn json_depth(h: nat, k: bool)
    ensures
        nested(json_content_at(h), k),
    decreases h,
{
    if h > 0 {
        let f = json_content_at((h - 1) as nat);
        json_depth((h - 1) as nat, k);
        assert forall|n: int, c: Ctx| fit(#[trigger] json_content_at(h)(n, c), 1, k) by {
            json_content(f, n, c, k);
        }
    }
}

proof fn json(k: bool)
    ensures
        nested(p_c_flow_json_content(), k),
{
    assert forall|n: int, c: Ctx| fit(#[trigger] p_c_flow_json_content()(n, c), 1, k) by {
        let g = |h: nat| json_content_at(h)(n, c);
        assert forall|h: nat| fit(#[trigger] g(h), 1, k) by {
            json_depth(h, k);
        }
        some(g, 1, k);
    }
}

// --- Block scalars --------------------------------------------------------------------------------

broadcast proof fn chomped(n: int, t: Chomp, k: bool)
    ensures
        #[trigger] fit(p_l_chomped_empty(n, t), 0, k),
        fit(p_b_chomped_last(t), 0, k),
{
    broadcast use {zeros, indent_most, indent_less, comment, empty_line};

    assert(fit(p_c_nb_comment_text(), 0, k));
    assert(fit(p_l_trail_comments(n), 0, k));
    assert(fit(p_l_strip_empty(n), 0, k));
    assert(fit(p_l_keep_empty(n), 0, k));
}

proof fn literal(n: int, t: Chomp, k: bool)
    ensures
        fit(p_l_literal_content(n, t), 0, k),
{
    broadcast use {zeros, indent, empty_line, chomped};

    assert(fit(p_l_chomped_empty(n, t), 0, k));
    assert(fit(p_l_nb_literal_text(n), 0, k));
    assert(fit(p_b_nb_literal_next(n), 0, k));
}

proof fn folds(n: int, t: Chomp, k: bool)
    ensures
        fit(p_l_folded_content(n, t), 0, k),
{
    broadcast use {zeros, indent, empty_line, chomped, folded};

    assert(fit(p_l_chomped_empty(n, t), 0, k));
    assert(fit(p_s_nb_folded_text(n), 0, k));
    assert(fit(next_folded_line(n), 0, k));
    assert(fit(p_s_nb_spaced_text(n), 0, k));
    assert(fit(next_spaced_line(n), 0, k));
    assert(fit(p_l_nb_folded_lines(n), 0, k));
    assert(fit(p_l_nb_spaced_lines(n), 0, k));
    assert(fit(p_l_nb_same_lines(n), 0, k));
    assert(fit(next_same_lines(n), 0, k));
    assert(fit(p_l_nb_diff_lines(n), 0, k));
}

proof fn block_scalar_fits(content: spec_fn(int, Chomp) -> P, n: int, k: bool)
    requires
        forall|w: int, t: Chomp| fit(#[trigger] content(w, t), 0, k),
    ensures
        fit(block_scalar(content, n), 1, k),
{
    broadcast use {zeros, scalars, in_line};

    assert(fit(p_c_nb_comment_text(), 0, k));
    assert(fit(p_s_b_comment(), 0, k));
    assert forall|t: Chomp| fit(#[trigger] block_scalar_rest(content, n, t), 0, k) by {
        let f = |h: nat|
            g_cat(p_c_b_block_header(h, t), g_some(|m: nat| g_cat(content_indent(h, n, m), content(n + m, t))));
        assert forall|h: nat| fit(#[trigger] f(h), 0, k) by {
            let g = |m: nat| g_cat(content_indent(h, n, m), content(n + m, t));
            assert forall|m: nat| fit(#[trigger] g(m), 0, k) by {
                assert(fit(content(n + m, t), 0, k));
            }
            some(g, 0, k);
            assert(fit(p_c_indentation_indicator(h), 0, k));
            assert(fit(p_c_chomping_indicator(t), 0, k));
            assert(fit(p_c_b_block_header(h, t), 0, k));
        }
        some(f, 0, k);
    }
    assert(fit(block_scalar_rest(content, n, Chomp::Strip), 0, k));
    assert(fit(block_scalar_rest(content, n, Chomp::Clip), 0, k));
    assert(fit(block_scalar_rest(content, n, Chomp::Keep), 0, k));
}

broadcast proof fn block_scalars(n: int, c: Ctx, k: bool)
    ensures
        #[trigger] fit(p_s_l_block_scalar(n, c), 1, k),
{
    broadcast use ones;

    let li = |w: int, t: Chomp| p_l_literal_content(w, t);
    let fo = |w: int, t: Chomp| p_l_folded_content(w, t);
    assert forall|w: int, t: Chomp| fit(#[trigger] li(w, t), 0, k) by {
        literal(w, t, k);
    }
    assert forall|w: int, t: Chomp| fit(#[trigger] fo(w, t), 0, k) by {
        folds(w, t, k);
    }
    block_scalar_fits(li, n, k);
    block_scalar_fits(fo, n, k);
    assert(fit(p_c_l_literal(n), 1, k));
    assert(fit(p_c_l_folded(n), 1, k));
}

// --- Block collections ----------------------------------------------------------------------------

broadcast proof fn node_comments(k: bool)
    ensures
        #[trigger] fit(e_node_comments(), 1, k),
{
    broadcast use {ones, empty_node};

}

/// A mark and a node after it.
proof fn marked(c: char, a: P, b: P, k: bool)
    requires
        fit(a, 0, k),
        fit(b, 1, k),
    ensures
        fit(cat3(ch(c), a, b), -1, k),
{
    skips(|x: u32| x == c as u32, k);
    cat(a, 0, b, 1, k);
    cat(ch(c), -2, g_cat(a, b), 1, k);
}

proof fn block_sequences(g: Nested, n: int, k: bool)
    requires
        nested(g, k),
    ensures
        fit(l_block_sequence_with(g, n), 1, k),
        fit(ns_l_compact_sequence_with(g, n), 1, k),
{
    broadcast use {zeros, indent};

    assert forall|n: int| fit(#[trigger] c_l_block_seq_entry_with(g, n), 0, k) by {
        assert(fit(g(n, Ctx::BlockIn), 1, k));
        marked('-', g_not_ahead(skip(|c: u32| is_ns_char(c))), g(n, Ctx::BlockIn), k);
        up(c_l_block_seq_entry_with(g, n), -1, 0, k);
    }
    let f = |m: nat| g_plus(g_cat(p_s_indent(n + 1 + m), c_l_block_seq_entry_with(g, n + 1 + m)));
    assert forall|m: nat| fit(#[trigger] f(m), 0, k) by {
        assert(fit(c_l_block_seq_entry_with(g, n + 1 + m), 0, k));
    }
    some(f, 0, k);
    sequences(g_some(f), 0, k);
    let z = c_l_block_seq_entry_with(g, n);
    assert(fit(z, 0, k));
    sequences(g_cat(z, g_star(g_cat(p_s_indent(n), z))), 0, k);
}

proof fn block_map_entry(f: Nested, g: Nested, n: int, k: bool)
    requires
        nested(f, k),
        nested(g, k),
    ensures
        fit(ns_l_block_map_entry_with(f, g, n), 0, k),
{
    broadcast use {ones, empty_node, node_comments};

    let no = g_not_ahead(skip(|c: u32| is_ns_char(c)));
    let x = g(n, Ctx::BlockOut);
    assert(fit(x, 1, k));
    marked('?', no, x, k);
    // The value.
    let mark = explicit_value_mark(n);
    assert(fit(mark, 0, k));
    assert(fit(l_block_map_explicit_value_with(g, n), 1, k));
    assert(fit(g_cat(g_not_ahead(mark), p_e_node()), 1, k));
    let v = g_alt(l_block_map_explicit_value_with(g, n), g_cat(g_not_ahead(mark), p_e_node()));
    assert(fit(v, 1, k));
    cat(c_l_block_map_explicit_key_with(g, n), -1, v, 1, k);
    // Without a mark on the key.
    json(k);
    implicit_keys(p_c_flow_json_content(), Ctx::BlockKey, k);
    let key = g_alt(p_ns_s_block_map_implicit_key(), p_e_node());
    assert(fit(key, 1, k));
    let y = f(n, Ctx::BlockOut);
    assert(fit(y, 1, k));
    assert(fit(g_alt(y, e_node_comments()), 1, k));
    skips(|x: u32| x == ':' as u32, k);
    cat(ch(':'), -2, g_alt(y, e_node_comments()), 1, k);
    cat(key, 1, c_l_block_map_implicit_value_with(f, n), -1, k);
}

proof fn block_mappings(f: Nested, g: Nested, n: int, k: bool)
    requires
        nested(f, k),
        nested(g, k),
    ensures
        fit(l_block_mapping_with(f, g, n), 1, k),
        fit(ns_l_compact_mapping_with(f, g, n), 1, k),
{
    broadcast use {zeros, indent};

    let h = |m: nat| g_plus(g_cat(p_s_indent(n + 1 + m), ns_l_block_map_entry_with(f, g, n + 1 + m)));
    assert forall|m: nat| fit(#[trigger] h(m), 0, k) by {
        block_map_entry(f, g, n + 1 + m, k);
    }
    some(h, 0, k);
    mappings(g_some(h), 0, k);
    block_map_entry(f, g, n, k);
    let z = ns_l_block_map_entry_with(f, g, n);
    mappings(g_cat(z, g_star(g_cat(p_s_indent(n), z))), 0, k);
}

proof fn block_node(f: Nested, g: Nested, n: int, c: Ctx, k: bool)
    requires
        nested(f, k),
        nested(g, k),
    ensures
        fit(s_l_block_node_with(f, g, n, c), 1, k),
        fit(s_l_block_indented_with(f, g, n, c), 1, k),
{
    broadcast use {ones, block_scalars, node_comments};

    json(k);
    flow_node(p_c_flow_json_content(), n + 1, Ctx::FlowOut, k);
    assert(fit(p_s_l_flow_in_block(n), 1, k));
    block_sequences(g, n, k);
    block_sequences(g, n - 1, k);
    block_mappings(f, g, n, k);
    assert(fit(seq_space_with(g, n, c), 1, k));
    assert(fit(s_l_block_collection_with(f, g, n, c), 1, k));
    let h = |m: nat|
        g_cat(
            p_s_indent(m as int),
            g_alt(ns_l_compact_sequence_with(g, n + 1 + m), ns_l_compact_mapping_with(f, g, n + 1 + m)),
        );
    assert forall|m: nat| fit(#[trigger] h(m), 1, k) by {
        block_sequences(g, n + 1 + m, k);
        block_mappings(f, g, n + 1 + m, k);
    }
    some(h, 1, k);
    assert(fit(f(n, c), 1, k));
}

proof fn block_depth(h: nat, k: bool)
    ensures
        nested(block_node_at(h), k),
        nested(block_indented_at(h), k),
    decreases h,
{
    if h > 0 {
        let f = block_node_at((h - 1) as nat);
        let g = block_indented_at((h - 1) as nat);
        block_depth((h - 1) as nat, k);
        assert forall|n: int, c: Ctx| fit(#[trigger] block_node_at(h)(n, c), 1, k) by {
            block_node(f, g, n, c, k);
        }
        assert forall|n: int, c: Ctx| fit(#[trigger] block_indented_at(h)(n, c), 1, k) by {
            block_node(f, g, n, c, k);
        }
    }
}

// --- The stream -----------------------------------------------------------------------------------

proof fn stream(k: bool)
    ensures
        fit(p_l_yaml_stream(), 1, k),
{
    broadcast use {ones, comment, node_comments, in_line};

    let b = p_s_l_block_node()(-1, Ctx::BlockIn);
    let f = |d: nat| block_node_at(d)(-1, Ctx::BlockIn);
    assert forall|d: nat| fit(#[trigger] f(d), 1, k) by {
        block_depth(d, k);
    }
    some(f, 1, k);
    until(|t: Seq<u32>, i: int| matches_from(p_c_forbidden(), t, i), b, 1, k);
    let bare = p_l_bare_document();
    assert(fit(bare, 1, k));
    reveal_strlit("---");
    reveal_strlit("...");
    lit(str("---"), k);
    lit(str("..."), k);
    let body = g_alt(bare, e_node_comments());
    assert(fit(body, 1, k));
    cat(p_c_directives_end(), -6, body, 1, k);
    let explicit = p_l_explicit_document();
    up(explicit, -5, 0, k);
    up(explicit, -5, 1, k);
    assert(fit(p_ns_directive_name(), 0, k));
    assert(fit(p_ns_directive_parameter(), 0, k));
    assert(fit(p_ns_yaml_version(), 0, k));
    assert(fit(p_ns_yaml_directive(), 0, k));
    assert(fit(p_ns_uri_char(), 0, k));
    assert(fit(p_ns_tag_char(), 0, k));
    assert(fit(p_c_named_tag_handle(), 0, k));
    assert(fit(p_c_tag_handle(), 0, k));
    assert(fit(p_ns_tag_prefix(), 0, k));
    assert(fit(p_ns_tag_directive(), 0, k));
    assert(fit(p_ns_reserved_directive(), 0, k));
    assert(fit(p_l_directive(), 0, k));
    assert(fit(p_l_directive_document(), 1, k));
    documents_fit(alt3(p_l_directive_document(), explicit, bare), 1, k);
    let any = p_l_any_document();
    assert(fit(any, 1, k));
    opt(any, 1, k);
    assert(fit(p_l_document_prefix(), 0, k));
    let suffix = p_l_document_suffix();
    cat(p_c_document_end(), -6, p_s_l_comments(), 0, k);
    up(suffix, -6, 0, k);
    cat(suffix, -6, g_star(suffix), 0, k);
    let rest = g_cat(g_star(p_l_document_prefix()), g_opt(any));
    assert(fit(rest, 1, k));
    cat(g_plus(suffix), -6, rest, 1, k);
    up(g_cat(g_plus(suffix), rest), -5, 0, k);
    documents_fit(explicit, 0, k);
}

/// The nodes that `t` writes have together at most twice as many characters and nodes as `t` has characters, and
/// one more. Without `k`, only characters count and there are at most as many.
pub proof fn lemma_written(t: Seq<u32>, ds: Seq<Document>, k: bool)
    requires
        writes(t, ds),
    ensures
        weigh(documents(ds), k) <= room(t.len() as int, 1, k),
{
    stream(k);
}

} // verus!
