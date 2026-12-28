//! The values of a stream: what each document means, with every alias replaced by a copy of what it names, and
//! what a loader must return for any bytes and limits (`formats/yaml/docs/0004-values-scope.md`, sections 4
//! and 5).

#[cfg(verus_only)]
use crate::outcome::{Outcome, spec_result};
use crate::rules::{Limit, Rule};
#[cfg(verus_only)]
use crate::tree::{Document, Entry, Node, Props};
use crate::value::Value;
#[cfg(verus_only)]
use crate::value::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

// --- Tags -----------------------------------------------------------------------------------------

/// Every tag of the Core schema in `n` is on a node of its kind, and on a text that it allows.
pub open spec fn tags_fit(n: Node) -> bool
    decreases n,
{
    match n {
        Node::Alias(_) => true,
        Node::Scalar { props, text, plain } => scalar_value_of(props.tag, text, plain) is Some,
        Node::Sequence { props, nodes } => collection_tag(props.tag, core_tag(str("seq"))) is Some
            && all_tags_fit(nodes),
        Node::Mapping { props, entries } => collection_tag(props.tag, core_tag(str("map"))) is Some
            && entries_tags_fit(entries),
    }
}

/// `tags_fit` of each node.
pub open spec fn all_tags_fit(ns: Seq<Node>) -> bool
    decreases ns,
{
    ns.len() > 0 ==> tags_fit(ns[0]) && all_tags_fit(ns.drop_first())
}

/// `tags_fit` of each key and value.
pub open spec fn entries_tags_fit(es: Seq<Entry>) -> bool
    decreases es,
{
    es.len() > 0 ==> tags_fit(es[0].key) && tags_fit(es[0].value) && entries_tags_fit(es.drop_first())
}

// --- Aliases (§3.2.2.2, §7.1) ---------------------------------------------------------------------

/// A node with an anchor: its name, and its value once the whole node is read.
#[verifier::ext_equal]
pub struct Anchored {
    pub name: Seq<u32>,
    pub value: Option<Value>,
}

/// What is known after a part of a document.
#[verifier::ext_equal]
pub struct Loading {
    /// The nodes with an anchor so far, in the order in which they start.
    pub anchored: Seq<Anchored>,
    /// The sizes of what the aliases so far copied.
    pub copied: nat,
}

/// The place in `s` of the latest node with the anchor `name`, or -1 if there is none.
pub open spec fn latest(s: Seq<Anchored>, name: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        -1
    } else if s.last().name == name {
        s.len() - 1
    } else {
        latest(s.drop_last(), name)
    }
}

/// `s` after the start of a node with the properties `p`.
pub open spec fn started(s: Loading, p: Props) -> Loading {
    match p.anchor {
        Some(name) => Loading {
            anchored: s.anchored.push(Anchored { name, value: None }),
            copied: s.copied,
        },
        None => s,
    }
}

/// `s` after the end of a node with the properties `p` and the value `v`, if `at` nodes with an anchor started
/// before it.
pub open spec fn finished(s: Loading, p: Props, at: int, v: Value) -> Loading {
    match p.anchor {
        Some(name) => Loading {
            anchored: s.anchored.update(at, Anchored { name, value: Some(v) }),
            copied: s.copied,
        },
        None => s,
    }
}

/// The value of `n` after `s`, and what is known after it, or `None` if an alias in `n` is inside the node that it
/// names. That is the latest node that starts before the alias and has its anchor: "an alias event refers to the
/// most recent event in the serialization having the specified anchor" (§3.2.2.2). So in `[&a [&a x], *a]` the
/// alias is `x`.
///
/// It is meant for a node whose tags fit and whose aliases each have an anchor before them.
pub open spec fn load_node(n: Node, s: Loading) -> Option<(Value, Loading)>
    decreases n,
{
    match n {
        Node::Alias(name) => match s.anchored[latest(s.anchored, name)].value {
            Some(v) => Some((v, Loading { anchored: s.anchored, copied: s.copied + size(v) })),
            None => None,
        },
        Node::Scalar { props, text, plain } => {
            let v = scalar_value_of(props.tag, text, plain).unwrap();
            Some((v, finished(started(s, props), props, s.anchored.len() as int, v)))
        },
        Node::Sequence { props, nodes } => match load_all(nodes, started(s, props)) {
            Some((items, r)) => {
                let tag = collection_tag(props.tag, core_tag(str("seq"))).unwrap();
                let v = Value::Sequence { tag, items };
                Some((v, finished(r, props, s.anchored.len() as int, v)))
            },
            None => None,
        },
        Node::Mapping { props, entries } => match load_entries(entries, started(s, props)) {
            Some((pairs, r)) => {
                let tag = collection_tag(props.tag, core_tag(str("map"))).unwrap();
                let v = Value::Mapping { tag, entries: pairs };
                Some((v, finished(r, props, s.anchored.len() as int, v)))
            },
            None => None,
        },
    }
}

/// `load_node` of each node in turn.
pub open spec fn load_all(ns: Seq<Node>, s: Loading) -> Option<(Seq<Value>, Loading)>
    decreases ns,
{
    if ns.len() == 0 {
        Some((Seq::empty(), s))
    } else {
        match load_node(ns[0], s) {
            Some((v, r)) => match load_all(ns.drop_first(), r) {
                Some((vs, q)) => Some((seq![v] + vs, q)),
                None => None,
            },
            None => None,
        }
    }
}

/// `load_node` of each key and then its value.
pub open spec fn load_entries(es: Seq<Entry>, s: Loading) -> Option<(Seq<Pair>, Loading)>
    decreases es,
{
    if es.len() == 0 {
        Some((Seq::empty(), s))
    } else {
        match load_node(es[0].key, s) {
            Some((key, r)) => match load_node(es[0].value, r) {
                Some((value, q)) => match load_entries(es.drop_first(), q) {
                    Some((ps, z)) => Some((seq![Pair { key, value }] + ps, z)),
                    None => None,
                },
                None => None,
            },
            None => None,
        }
    }
}

/// The value of a document and what is known after it. Anchors do not outlast their document.
pub open spec fn load_document(d: Document) -> Option<(Value, Loading)> {
    load_node(d.root, Loading { anchored: Seq::empty(), copied: 0 })
}

/// The value of a document that has one.
pub open spec fn document_value(d: Document) -> Value {
    load_document(d).unwrap().0
}

/// The sizes of what the aliases of all the documents copy, together.
pub open spec fn copied_in(ds: Seq<Document>) -> nat
    decreases ds.len(),
{
    if ds.len() == 0 {
        0
    } else {
        copied_in(ds.drop_last()) + load_document(ds.last()).unwrap().1.copied
    }
}

// --- The outcome ----------------------------------------------------------------------------------

/// The limits that the caller sets.
pub struct Limits {
    /// How deep sequences and mappings may nest, in the text and in a value.
    pub max_depth: nat,
    /// How much the aliases of a stream may copy, measured by `value::size`.
    pub max_copied: nat,
    /// How many digits an integer in a key may have, if it is written in base 8 or 16.
    pub max_key_digits: nat,
}

/// The outcome of loading an input.
pub enum Loaded {
    /// The value of each document, in order.
    Accepted(Seq<Value>),
    Rejected(Rule),
    ResourceLimit(Limit),
}

/// The outcome of the documents `ds`, which `spec_result` accepted. Each rule covers the whole stream before the
/// next is checked, in this order:
///
/// 1. `YAML-TAG-CONTENT`: a tag of the Core schema is on a node that it does not allow;
/// 2. `YAML-CYCLE`: an alias is inside the node that it names;
/// 3. the limit on nesting, now of the values;
/// 4. the limit on what aliases copy;
/// 5. the limit on the digits of an integer in a key;
/// 6. `YAML-DUPLICATE-KEY`: a mapping has two equal keys;
/// 7. the values.
pub open spec fn load_documents(ds: Seq<Document>, limits: Limits) -> Loaded {
    if !forall|i: int| 0 <= i < ds.len() ==> tags_fit((#[trigger] ds[i]).root) {
        Loaded::Rejected(Rule::TagContent)
    } else if !forall|i: int| 0 <= i < ds.len() ==> load_document(#[trigger] ds[i]) is Some {
        Loaded::Rejected(Rule::Cycle)
    } else if !forall|i: int|
        0 <= i < ds.len() ==> nesting(document_value(#[trigger] ds[i])) <= limits.max_depth {
        Loaded::ResourceLimit(Limit::NestingDepth)
    } else if copied_in(ds) > limits.max_copied {
        Loaded::ResourceLimit(Limit::Expansion)
    } else if !forall|i: int|
        0 <= i < ds.len() ==> key_digits_ok(
            document_value(#[trigger] ds[i]),
            false,
            limits.max_key_digits,
        ) {
        Loaded::ResourceLimit(Limit::IntegerDigits)
    } else if !forall|i: int| 0 <= i < ds.len() ==> unique_keys(document_value(#[trigger] ds[i])) {
        Loaded::Rejected(Rule::DuplicateKey)
    } else {
        Loaded::Accepted(ds.map_values(|d: Document| document_value(d)))
    }
}

/// The outcome of loading the bytes `x`: that of reading them, if they are not accepted, and that of their
/// documents if they are.
pub open spec fn load_result(x: Seq<u8>, limits: Limits) -> Loaded {
    match spec_result(x, limits.max_depth) {
        Outcome::NotYaml(r) => Loaded::Rejected(r),
        Outcome::ResourceLimit(l) => Loaded::ResourceLimit(l),
        Outcome::Accepted(ds) => load_documents(ds, limits),
    }
}

} // verus!
