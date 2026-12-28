//! What the parser returns, and the spec value each result stands for.
//!
//! `node_view`, `outcome_view` and the views they use are trusted with the theorem statements: they say what
//! "the same documents" means.

#[cfg(verus_only)]
use pruvo_yaml_spec::outcome::Outcome;
use pruvo_yaml_spec::rules::{Limit, Rule};
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::{Directive, Document, Entry, Node, Props, Tag};
use std::rc::Rc;
use vstd::prelude::*;

verus! {

/// A node's tag.
pub enum TagX {
    /// `!`.
    NonSpecific,
    /// The tag is `prefix` and then `suffix`. Every tag with the same handle in a document shares one
    /// `prefix`, so that a long one costs its length once. A verbatim tag is all `suffix`.
    Full { prefix: Rc<Vec<u32>>, suffix: Vec<u32> },
}

/// A node's properties.
pub struct PropsX {
    pub tag: Option<TagX>,
    pub anchor: Option<Vec<u32>>,
}

/// A parsed node. Dropping one recurses as deep as it nests, which is at most the depth limit it was parsed
/// with.
pub enum NodeX {
    /// The node with the latest anchor of this name before it. **What it copies is not looked up, so that no
    /// input expands here.**
    Alias(Vec<u32>),
    /// `plain` is whether it was written as a plain scalar, or not written at all.
    Scalar { props: PropsX, text: Vec<u32>, plain: bool },
    Sequence { props: PropsX, nodes: Vec<NodeX> },
    /// The entries in order. **Equal keys are all kept.**
    Mapping { props: PropsX, entries: Vec<EntryX> },
}

/// A key and its value.
pub struct EntryX {
    pub key: NodeX,
    pub value: NodeX,
}

/// A directive.
pub enum DirectiveX {
    Yaml { major: Vec<u32>, minor: Vec<u32> },
    Tag { handle: Vec<u32>, prefix: Vec<u32> },
    Reserved { name: Vec<u32>, parameters: Vec<Vec<u32>> },
}

/// A parsed document.
pub struct DocumentX {
    pub directives: Vec<DirectiveX>,
    pub root: NodeX,
}

/// What the parser returns.
pub enum OutcomeX {
    /// The documents of the stream, in order.
    Accepted(Vec<DocumentX>),
    NotYaml(Rule),
    ResourceLimit(Limit),
}

/// The spec tag `x` stands for.
pub open spec fn tag_view(x: TagX) -> Tag {
    match x {
        TagX::NonSpecific => Tag::NonSpecific,
        TagX::Full { prefix, suffix } => Tag::Full(prefix@ + suffix@),
    }
}

/// The spec properties `x` stands for.
pub open spec fn props_view(x: PropsX) -> Props {
    Props {
        tag: match x.tag {
            Some(t) => Some(tag_view(t)),
            None => None,
        },
        anchor: match x.anchor {
            Some(a) => Some(a@),
            None => None,
        },
    }
}

/// The spec node `x` stands for.
pub open spec fn node_view(x: NodeX) -> Node
    decreases x,
{
    match x {
        NodeX::Alias(a) => Node::Alias(a@),
        NodeX::Scalar { props, text, plain } => Node::Scalar { props: props_view(props), text: text@, plain },
        NodeX::Sequence { props, nodes } => Node::Sequence {
            props: props_view(props),
            nodes: node_views(nodes@),
        },
        NodeX::Mapping { props, entries } => Node::Mapping {
            props: props_view(props),
            entries: entry_views(entries@),
        },
    }
}

/// The spec nodes of `xs`, in order.
pub open spec fn node_views(xs: Seq<NodeX>) -> Seq<Node>
    decreases xs,
{
    if xs.len() == 0 {
        Seq::empty()
    } else {
        seq![node_view(xs[0])] + node_views(xs.drop_first())
    }
}

/// The spec entries of `xs`, in order.
pub open spec fn entry_views(xs: Seq<EntryX>) -> Seq<Entry>
    decreases xs,
{
    if xs.len() == 0 {
        Seq::empty()
    } else {
        seq![Entry { key: node_view(xs[0].key), value: node_view(xs[0].value) }] + entry_views(
            xs.drop_first(),
        )
    }
}

/// The spec directive `x` stands for.
pub open spec fn directive_view(x: DirectiveX) -> Directive {
    match x {
        DirectiveX::Yaml { major, minor } => Directive::Yaml { major: major@, minor: minor@ },
        DirectiveX::Tag { handle, prefix } => Directive::Tag { handle: handle@, prefix: prefix@ },
        DirectiveX::Reserved { name, parameters } => Directive::Reserved {
            name: name@,
            parameters: parameters@.map_values(|p: Vec<u32>| p@),
        },
    }
}

/// The spec document `x` stands for.
pub open spec fn document_view(x: DocumentX) -> Document {
    Document {
        directives: x.directives@.map_values(|d: DirectiveX| directive_view(d)),
        root: node_view(x.root),
    }
}

/// The spec outcome `r` stands for.
pub open spec fn outcome_view(r: OutcomeX) -> Outcome {
    match r {
        OutcomeX::Accepted(ds) => Outcome::Accepted(ds@.map_values(|d: DocumentX| document_view(d))),
        OutcomeX::NotYaml(rule) => Outcome::NotYaml(rule),
        OutcomeX::ResourceLimit(l) => Outcome::ResourceLimit(l),
    }
}

} // verus!
