//! What the parser is given and returns, and the spec value each stands for.
//!
//! The views are trusted with the theorem statements: they say what "the same tree" means.

use pruvo_html_spec::document::Limit;
#[cfg(verus_only)]
use pruvo_html_spec::document::{Context, Limits, Options, Outcome, Tree};
use pruvo_html_spec::errors::Error;
use pruvo_html_spec::outcome::Unsupported;
use pruvo_html_spec::quirks::Quirks;
use pruvo_html_spec::tree::{AttributeNamespace, Namespace};
#[cfg(verus_only)]
use pruvo_html_spec::tree::{Element, Node, NodeAttribute, NodeData};
use pruvo_html_spec::tree_errors::TreeError;
use vstd::prelude::*;

verus! {

/// An attribute of an element.
pub struct NodeAttributeX {
    pub namespace: AttributeNamespace,
    /// The local name.
    pub name: Vec<u32>,
    pub value: Vec<u32>,
}

/// An element, without its children.
pub struct ElementX {
    pub namespace: Namespace,
    /// The local name.
    pub name: Vec<u32>,
    pub attributes: Vec<NodeAttributeX>,
    /// For a `template` element of HTML, the node with its template contents.
    pub content: Option<usize>,
}

/// What a node is.
pub enum NodeDataX {
    Document,
    /// The template contents of the `template` element `host`.
    Fragment { host: usize },
    Doctype { name: Vec<u32>, public: Vec<u32>, system: Vec<u32> },
    Element(ElementX),
    Text(Vec<u32>),
    Comment(Vec<u32>),
    ProcessingInstruction { target: Vec<u32>, data: Vec<u32> },
}

/// A node, with its place in the tree. A node is named by its place in [`TreeX::nodes`].
pub struct NodeX {
    pub parent: Option<usize>,
    pub children: Vec<usize>,
    pub data: NodeDataX,
}

/// A parsed document or fragment.
pub struct TreeX {
    /// The nodes, in the order in which they were created. A few may be outside the tree, so read it from
    /// `root`, and not from here.
    pub nodes: Vec<NodeX>,
    /// The node whose children are the result: the document, or for a fragment an `html` element that
    /// stands for the place where the fragment goes.
    pub root: usize,
    pub quirks: Quirks,
    /// The errors of the tokenizer, in order.
    pub errors: Vec<Error>,
    /// The errors of the tree builder, in order.
    pub tree_errors: Vec<TreeError>,
    /// The size of all nodes: one for each node, attribute, and character of a name, a value or a text.
    pub size: usize,
    /// How much of this was made by copying, for `<selectedcontent>`, and how often the steps for `select`
    /// elements were taken. Only the theorems speak of them, so the compiled parser does not have them.
    pub copied: Ghost<nat>,
    pub turns: Ghost<nat>,
}

/// What the parser returns.
pub enum ParsedX {
    Tree(TreeX),
    /// The input passes a limit.
    Limit(Limit),
    /// The input uses something that this parser leaves out, and whose effect on the tree it cannot give.
    Unsupported(Unsupported),
}

/// Where a fragment goes.
pub struct ContextX {
    pub namespace: Namespace,
    /// The local name of the element that the fragment goes into, and its attributes.
    pub name: Vec<u32>,
    pub attributes: Vec<NodeAttributeX>,
    /// This element is in a `form` element, at any depth.
    pub in_form: bool,
    /// The mode of its document.
    pub quirks: Quirks,
}

/// The limits. The standard allows them (§13.2.6).
pub struct LimitsX {
    /// How many elements may be open at once.
    pub max_nesting: usize,
    /// How large [`TreeX::size`] may be.
    pub max_size: usize,
}

/// What the parser needs to know besides the input.
pub struct OptionsX {
    /// Scripting is on for the document, which changes how `noscript` is read. No script runs.
    pub scripting: bool,
    /// For a fragment, where it goes.
    pub fragment: Option<ContextX>,
    pub limits: LimitsX,
}

/// The spec's node name `x` stands for, if there is one.
pub open spec fn id_view(x: Option<usize>) -> Option<nat> {
    match x {
        Some(i) => Some(i as nat),
        None => None,
    }
}

/// The spec attributes `x` stands for.
pub open spec fn attributes_view(x: Seq<NodeAttributeX>) -> Seq<NodeAttribute> {
    x.map_values(
        |a: NodeAttributeX|
            NodeAttribute { namespace: a.namespace, name: a.name@, value: a.value@ },
    )
}

/// What the spec says of a node, for `x`.
pub open spec fn data_view(x: NodeDataX) -> NodeData {
    match x {
        NodeDataX::Document => NodeData::Document,
        NodeDataX::Fragment { host } => NodeData::Fragment { host: host as nat },
        NodeDataX::Doctype { name, public, system } => NodeData::Doctype {
            name: name@,
            public: public@,
            system: system@,
        },
        NodeDataX::Element(e) => NodeData::Element(
            Element {
                namespace: e.namespace,
                name: e.name@,
                attributes: attributes_view(e.attributes@),
                content: id_view(e.content),
            },
        ),
        NodeDataX::Text(s) => NodeData::Text(s@),
        NodeDataX::Comment(s) => NodeData::Comment(s@),
        NodeDataX::ProcessingInstruction { target, data } => NodeData::ProcessingInstruction {
            target: target@,
            data: data@,
        },
    }
}

/// The spec node `x` stands for.
pub open spec fn node_view(x: NodeX) -> Node {
    Node {
        parent: id_view(x.parent),
        children: x.children@.map_values(|i: usize| i as nat),
        data: data_view(x.data),
    }
}

/// The spec tree `x` stands for.
pub open spec fn tree_view(x: TreeX) -> Tree {
    Tree {
        nodes: x.nodes@.map_values(|n: NodeX| node_view(n)),
        root: x.root as nat,
        quirks: x.quirks,
        errors: x.errors@,
        tree_errors: x.tree_errors@,
        size: x.size as nat,
        copied: x.copied@,
        turns: x.turns@,
    }
}

/// The spec outcome `r` stands for.
pub open spec fn parsed_view(r: ParsedX) -> Outcome {
    match r {
        ParsedX::Tree(t) => Outcome::Tree(tree_view(t)),
        ParsedX::Limit(l) => Outcome::Limit(l),
        ParsedX::Unsupported(u) => Outcome::Unsupported(u),
    }
}

/// The spec's options that `x` stands for.
pub open spec fn options_view(x: OptionsX) -> Options {
    Options {
        scripting: x.scripting,
        fragment: match x.fragment {
            Some(c) => Some(
                Context {
                    element: Element {
                        namespace: c.namespace,
                        name: c.name@,
                        attributes: attributes_view(c.attributes@),
                        content: None,
                    },
                    in_form: c.in_form,
                    quirks: c.quirks,
                },
            ),
            None => None,
        },
        limits: Limits { nesting: x.limits.max_nesting as nat, size: x.limits.max_size as nat },
    }
}

} // verus!
