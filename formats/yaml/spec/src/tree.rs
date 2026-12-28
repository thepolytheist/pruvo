//! What a YAML stream says: documents, each with its directives and one node (YAML 1.2.2 §3.2.2, the
//! serialization tree), and how a tree is put together from what the productions emit.
//!
//! The productions emit [`Item`]s in the order of the text. `text`, `scalar`, `sequence` and the other
//! functions at the end of this module each make one item from the items of a part. Each is a
//! relation that holds only for the items it expects, so none has to say what a wrong list would mean.

use pruvo_core::context::Part;
#[cfg(verus_only)]
use pruvo_core::context::g_node;
use vstd::prelude::*;

verus! {

/// A node's tag, §3.2.1.2 and §6.9.1. A node may also have none.
#[verifier::ext_equal]
pub enum Tag {
    /// `!`, the non-specific tag of a node that must not be resolved by its content.
    NonSpecific,
    /// The whole tag: a verbatim one as it is written, or a shorthand after `resolve`.
    Full(Seq<u32>),
    /// A tag shorthand as it is written: its handle, and what follows it. An accepted document has none.
    Shorthand { handle: Seq<u32>, suffix: Seq<u32> },
}

/// A node's properties, §6.9.
#[verifier::ext_equal]
pub struct Props {
    pub tag: Option<Tag>,
    pub anchor: Option<Seq<u32>>,
}

/// A node of the serialization tree, §3.2.2.
#[verifier::ext_equal]
pub enum Node {
    /// `*name`: the node with the latest anchor of that name before it.
    Alias(Seq<u32>),
    /// `plain` is whether it was written as a plain scalar, or not written at all. A scalar without a
    /// tag is resolved by its content only if it is (§3.3.2).
    Scalar { props: Props, text: Seq<u32>, plain: bool },
    Sequence { props: Props, nodes: Seq<Node> },
    /// The entries in order, those with equal keys included.
    Mapping { props: Props, entries: Seq<Entry> },
}

/// A key and its value.
#[verifier::ext_equal]
pub struct Entry {
    pub key: Node,
    pub value: Node,
}

/// A directive, §6.8.
#[verifier::ext_equal]
pub enum Directive {
    /// `%YAML major.minor`, the digits as written.
    Yaml { major: Seq<u32>, minor: Seq<u32> },
    /// `%TAG handle prefix`.
    Tag { handle: Seq<u32>, prefix: Seq<u32> },
    /// Any other, which a processor should ignore with a warning.
    Reserved { name: Seq<u32>, parameters: Seq<Seq<u32>> },
}

/// A document, §9.1.
#[verifier::ext_equal]
pub struct Document {
    pub directives: Seq<Directive>,
    pub root: Node,
}

/// What a production emits.
#[verifier::ext_equal]
pub enum Item {
    /// A character of a text. An escape can emit one that is not a Unicode scalar value.
    Char(u32),
    Text(Seq<u32>),
    Tag(Tag),
    Anchor(Seq<u32>),
    Node(Node),
    Directive(Directive),
    Document(Document),
}

/// A production, or a part of one.
pub type P = Part<Item>;

// --- Lists of items -------------------------------------------------------------------------------

/// The characters `c` as items.
pub open spec fn chars(c: Seq<u32>) -> Seq<Item> {
    c.map_values(|x: u32| Item::Char(x))
}

/// The texts `ts` as items.
pub open spec fn texts(ts: Seq<Seq<u32>>) -> Seq<Item> {
    ts.map_values(|x: Seq<u32>| Item::Text(x))
}

/// The texts `a` and `b` as items.
pub open spec fn two_texts(a: Seq<u32>, b: Seq<u32>) -> Seq<Item> {
    seq![Item::Text(a), Item::Text(b)]
}

/// The nodes `ns` as items.
pub open spec fn nodes(ns: Seq<Node>) -> Seq<Item> {
    ns.map_values(|x: Node| Item::Node(x))
}

/// The directives `ds` as items.
pub open spec fn directives(ds: Seq<Directive>) -> Seq<Item> {
    ds.map_values(|x: Directive| Item::Directive(x))
}

/// The documents `ds` as items.
pub open spec fn documents(ds: Seq<Document>) -> Seq<Item> {
    ds.map_values(|x: Document| Item::Document(x))
}

/// The keys and values of `es` in order: a key, its value, the next key.
pub open spec fn keys_and_values(es: Seq<Entry>) -> Seq<Node>
    decreases es.len(),
{
    if es.len() == 0 {
        Seq::empty()
    } else {
        seq![es[0].key, es[0].value] + keys_and_values(es.drop_first())
    }
}

/// `p` is the properties that the items `o` give: a tag, an anchor, both in either order, or neither.
pub open spec fn gives_props(o: Seq<Item>, p: Props) -> bool {
    match (p.tag, p.anchor) {
        (None, None) => o == Seq::<Item>::empty(),
        (Some(t), None) => o == seq![Item::Tag(t)],
        (None, Some(a)) => o == seq![Item::Anchor(a)],
        (Some(t), Some(a)) => o == seq![Item::Tag(t), Item::Anchor(a)] || o == seq![
            Item::Anchor(a),
            Item::Tag(t),
        ],
    }
}

/// No properties.
pub open spec fn no_props() -> Props {
    Props { tag: None, anchor: None }
}

/// `n` with the properties `p`. An alias has none (§7.1).
pub open spec fn with_props(n: Node, p: Props) -> Node {
    match n {
        Node::Alias(a) => Node::Alias(a),
        Node::Scalar { props: _, text, plain } => Node::Scalar { props: p, text, plain },
        Node::Sequence { props: _, nodes } => Node::Sequence { props: p, nodes },
        Node::Mapping { props: _, entries } => Node::Mapping { props: p, entries },
    }
}

/// The scalar that a node left out stands for, §7.2: plain and empty.
pub open spec fn empty_scalar() -> Node {
    Node::Scalar { props: no_props(), text: Seq::empty(), plain: true }
}

/// `c` with each high surrogate and the low surrogate after it as the one character that they stand for
/// in UTF-16. Only escapes can give surrogates.
pub open spec fn joined(c: Seq<u32>) -> Seq<u32>
    decreases c.len(),
{
    if c.len() == 0 {
        Seq::empty()
    } else if c.len() >= 2 && 0xD800 <= c[0] <= 0xDBFF && 0xDC00 <= c[1] <= 0xDFFF {
        seq![(0x10000 + (c[0] - 0xD800) * 0x400 + (c[1] - 0xDC00)) as u32] + joined(
            c.subrange(2, c.len() as int),
        )
    } else {
        seq![c[0]] + joined(c.subrange(1, c.len() as int))
    }
}

/// The value of a hexadecimal digit, in either case.
pub open spec fn hex_digit(c: u32) -> int {
    if c <= 0x39 {
        c - 0x30
    } else if c <= 0x46 {
        c - 0x41 + 10
    } else {
        c - 0x61 + 10
    }
}

/// The number that hexadecimal digits stand for.
pub open spec fn hex_value(c: Seq<u32>) -> int
    decreases c.len(),
{
    if c.len() == 0 {
        0
    } else {
        hex_value(c.drop_last()) * 16 + hex_digit(c.last())
    }
}

// --- One item from the items of a part ------------------------------------------------------------

/// The characters of `a` as one text.
pub open spec fn text(a: P) -> P {
    g_node(a, |o: Seq<Item>, x: Item| exists|c: Seq<u32>| o == #[trigger] chars(c) && x == Item::Text(c))
}

/// The hexadecimal digits of `a` as the character with that code.
pub open spec fn hex_char(a: P) -> P {
    g_node(
        a,
        |o: Seq<Item>, x: Item|
            exists|c: Seq<u32>| o == #[trigger] chars(c) && x == Item::Char(hex_value(c) as u32),
    )
}

/// The characters of `a` as a verbatim tag.
pub open spec fn verbatim_tag(a: P) -> P {
    g_node(
        a,
        |o: Seq<Item>, x: Item|
            exists|c: Seq<u32>| o == #[trigger] chars(c) && x == Item::Tag(Tag::Full(c)),
    )
}

/// The handle and the suffix that `a` emits as a tag shorthand.
pub open spec fn shorthand_tag(a: P) -> P {
    g_node(
        a,
        |o: Seq<Item>, x: Item|
            exists|h: Seq<u32>, s: Seq<u32>|
                o == #[trigger] two_texts(h, s) && x == Item::Tag(
                    Tag::Shorthand { handle: h, suffix: s },
                ),
    )
}

/// `a`, which emits nothing, as the non-specific tag.
pub open spec fn non_specific_tag(a: P) -> P {
    g_node(a, |o: Seq<Item>, x: Item| o.len() == 0 && x == Item::Tag(Tag::NonSpecific))
}

/// The characters of `a` as an anchor.
pub open spec fn anchor(a: P) -> P {
    g_node(a, |o: Seq<Item>, x: Item| exists|c: Seq<u32>| o == #[trigger] chars(c) && x == Item::Anchor(c))
}

/// The characters of `a` as an alias.
pub open spec fn alias(a: P) -> P {
    g_node(
        a,
        |o: Seq<Item>, x: Item|
            exists|c: Seq<u32>| o == #[trigger] chars(c) && x == Item::Node(Node::Alias(c)),
    )
}

/// The characters of `a` as a scalar.
pub open spec fn scalar(a: P, plain: bool) -> P {
    g_node(
        a,
        |o: Seq<Item>, x: Item|
            exists|c: Seq<u32>|
                o == #[trigger] chars(c) && x == Item::Node(
                    Node::Scalar { props: no_props(), text: joined(c), plain },
                ),
    )
}

/// The items are nodes, and the item is the sequence of them.
pub open spec fn nodes_as_sequence() -> spec_fn(Seq<Item>, Item) -> bool {
    |o: Seq<Item>, x: Item|
        exists|ns: Seq<Node>|
            o == #[trigger] nodes(ns) && x == Item::Node(
                Node::Sequence { props: no_props(), nodes: ns },
            )
}

/// The nodes of `a` as a sequence.
pub open spec fn sequence(a: P) -> P {
    g_node(a, nodes_as_sequence())
}

/// The items are nodes, keys and values in turn, and the item is the mapping of them.
pub open spec fn nodes_as_mapping() -> spec_fn(Seq<Item>, Item) -> bool {
    |o: Seq<Item>, x: Item|
        exists|es: Seq<Entry>|
            o == nodes(#[trigger] keys_and_values(es)) && x == Item::Node(
                Node::Mapping { props: no_props(), entries: es },
            )
}

/// The nodes of `a`, keys and values in turn, as a mapping.
pub open spec fn mapping(a: P) -> P {
    g_node(a, nodes_as_mapping())
}

/// The items are properties, if any, and a node, and the item is the node with them.
pub open spec fn props_and_node() -> spec_fn(Seq<Item>, Item) -> bool {
    |o: Seq<Item>, x: Item|
        exists|p: Props, n: Node|
            #[trigger] gives_props(o.drop_last(), p) && o.len() > 0 && o.last() == Item::Node(n) && x
                == Item::Node(#[trigger] with_props(n, p))
}

/// The properties, if any, and the node that `a` emits, as one node.
pub open spec fn node(a: P) -> P {
    g_node(a, props_and_node())
}

/// The two texts of `a` as a `%YAML` directive.
pub open spec fn yaml_directive(a: P) -> P {
    g_node(
        a,
        |o: Seq<Item>, x: Item|
            exists|m: Seq<u32>, n: Seq<u32>|
                o == #[trigger] two_texts(m, n) && x == Item::Directive(
                    Directive::Yaml { major: m, minor: n },
                ),
    )
}

/// The two texts of `a` as a `%TAG` directive.
pub open spec fn tag_directive(a: P) -> P {
    g_node(
        a,
        |o: Seq<Item>, x: Item|
            exists|h: Seq<u32>, p: Seq<u32>|
                o == #[trigger] two_texts(h, p) && x == Item::Directive(
                    Directive::Tag { handle: h, prefix: p },
                ),
    )
}

/// The texts of `a`, a name and parameters, as a reserved directive.
pub open spec fn reserved_directive(a: P) -> P {
    g_node(
        a,
        |o: Seq<Item>, x: Item|
            exists|n: Seq<u32>, ps: Seq<Seq<u32>>|
                o == #[trigger] texts(seq![n] + ps) && x == Item::Directive(
                    Directive::Reserved { name: n, parameters: ps },
                ),
    )
}

/// The items are directives, if any, and a node, and the item is the document of them.
pub open spec fn directives_and_node() -> spec_fn(Seq<Item>, Item) -> bool {
    |o: Seq<Item>, x: Item|
        exists|ds: Seq<Directive>, n: Node|
            o == #[trigger] directives(ds).push(Item::Node(n)) && x == Item::Document(
                Document { directives: ds, root: n },
            )
}

/// The directives, if any, and the node that `a` emits, as a document.
pub open spec fn document(a: P) -> P {
    g_node(a, directives_and_node())
}

} // verus!
