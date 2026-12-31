//! The tree that the tree builder makes, and the three ways in which it changes (§13.2.6.1, and the DOM
//! Standard for "insert", "append" and "remove").
//!
//! The nodes are in one sequence, in the order in which they were created. A node is named by its place
//! there, so a node that has been taken out of the tree keeps its name, and the parser may still put
//! children into it, as the standard has it.

#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// The namespace of an element (Infra Standard, §8).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Namespace {
    Html,
    MathMl,
    Svg,
}

/// The namespace of an attribute. Only "adjust foreign attributes" gives one. The prefix that the
/// standard gives with it follows from the namespace and the name: `xlink`, `xml`, and `xmlns` or, for
/// the name `xmlns`, none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AttributeNamespace {
    None,
    XLink,
    Xml,
    Xmlns,
}

/// An attribute of an element.
pub struct NodeAttribute {
    pub namespace: AttributeNamespace,
    /// The local name.
    pub name: Seq<u32>,
    pub value: Seq<u32>,
}

/// An element, without its children.
pub struct Element {
    pub namespace: Namespace,
    /// The local name.
    pub name: Seq<u32>,
    pub attributes: Seq<NodeAttribute>,
    /// For a `template` element of HTML, its template contents, which is a node of its own.
    pub content: Option<nat>,
}

/// What a node is.
pub enum NodeData {
    /// The `Document`. It is the first node.
    Document,
    /// The template contents of the `template` element `host`.
    Fragment { host: nat },
    Doctype { name: Seq<u32>, public: Seq<u32>, system: Seq<u32> },
    Element(Element),
    Text(Seq<u32>),
    Comment(Seq<u32>),
    ProcessingInstruction { target: Seq<u32>, data: Seq<u32> },
}

/// A node, with its place in the tree.
pub struct Node {
    pub parent: Option<nat>,
    pub children: Seq<nat>,
    pub data: NodeData,
}

/// "An insertion location is a tuple consisting of a target parent (a Node) and a reference child (a Node
/// or null)": the new child goes before `before`, or to the end.
pub struct Location {
    pub parent: nat,
    pub before: Option<nat>,
}

/// `e` is an HTML element with one of the names `set`.
pub open spec fn html_in(e: Element, set: Seq<Seq<u32>>) -> bool {
    e.namespace == Namespace::Html && set.contains(e.name)
}

/// The strings `t`, as names.
pub open spec fn names(t: Seq<&'static str>) -> Seq<Seq<u32>> {
    t.map_values(|s: &'static str| str(s))
}

/// The value of the first of the first `n` attributes that is in no namespace and has the name `name`.
pub open spec fn value_of(a: Seq<NodeAttribute>, n: nat, name: Seq<u32>) -> Option<Seq<u32>>
    decreases n,
{
    if n == 0 || n > a.len() {
        None
    } else {
        match value_of(a, (n - 1) as nat, name) {
            Some(v) => Some(v),
            None => if a[n - 1].namespace == AttributeNamespace::None && a[n - 1].name == name {
                Some(a[n - 1].value)
            } else {
                None
            },
        }
    }
}

/// The value of the attribute `name`, which is in no namespace, or `None`.
pub open spec fn value(a: Seq<NodeAttribute>, name: &'static str) -> Option<Seq<u32>> {
    value_of(a, a.len(), str(name))
}

/// Where `id` is among the first `n` of `s`, looking from the end. If it is not there, 0.
pub open spec fn position(s: Seq<nat>, n: nat, id: nat) -> nat
    decreases n,
{
    if n == 0 || n > s.len() {
        0
    } else if s[n - 1] == id {
        (n - 1) as nat
    } else {
        position(s, (n - 1) as nat, id)
    }
}

/// Where the child `id` is in `s`, or the end for `None`.
pub open spec fn place_in(s: Seq<nat>, id: Option<nat>) -> nat {
    match id {
        Some(c) => position(s, s.len(), c),
        None => s.len(),
    }
}

/// The attributes `a` count one each, with their characters.
pub open spec fn attributes_size(a: Seq<NodeAttribute>) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        attributes_size(a.drop_last()) + 1 + a.last().name.len() + a.last().value.len()
    }
}

/// The size of a node: 1, and its characters, and its attributes.
pub open spec fn data_size(d: NodeData) -> nat {
    match d {
        NodeData::Document => 1,
        NodeData::Fragment { .. } => 1,
        NodeData::Doctype { name, public, system } => 1 + name.len() + public.len() + system.len(),
        NodeData::Element(e) => 1 + e.name.len() + attributes_size(e.attributes),
        NodeData::Text(s) => 1 + s.len(),
        NodeData::Comment(s) => 1 + s.len(),
        NodeData::ProcessingInstruction { target, data } => 1 + target.len() + data.len(),
    }
}

/// The nodes of a tree under construction.
pub struct Nodes {
    pub at: Seq<Node>,
    /// The sizes of all nodes together, of those outside the tree too.
    pub size: nat,
}

impl Nodes {
    // Reading.

    /// The element `id`, if that is an element.
    pub open spec fn element(self, id: nat) -> Option<Element> {
        if id < self.at.len() {
            match self.at[id as int].data {
                NodeData::Element(e) => Some(e),
                _ => None,
            }
        } else {
            None
        }
    }

    /// `id` is an HTML element with one of the names `set`.
    pub open spec fn is_html(self, id: nat, set: Seq<Seq<u32>>) -> bool {
        match self.element(id) {
            Some(e) => html_in(e, set),
            None => false,
        }
    }

    pub open spec fn parent(self, id: nat) -> Option<nat> {
        if id < self.at.len() {
            self.at[id as int].parent
        } else {
            None
        }
    }

    pub open spec fn children(self, id: nat) -> Seq<nat> {
        if id < self.at.len() {
            self.at[id as int].children
        } else {
            Seq::empty()
        }
    }

    /// One of the first `n` of the nodes `s` is an element, or, if `doctype`, a DOCTYPE.
    pub open spec fn has_element(self, s: Seq<nat>, n: nat, doctype: bool) -> bool
        decreases n,
    {
        if n == 0 || n > s.len() {
            false
        } else {
            self.element(s[n - 1]) is Some || (doctype && s[n - 1] < self.at.len()
                && self.at[s[n - 1] as int].data is Doctype) || self.has_element(
                s,
                (n - 1) as nat,
                doctype,
            )
        }
    }

    /// `id` is "a Document node that already has an element child".
    pub open spec fn full_document(self, id: nat) -> bool {
        id < self.at.len() && self.at[id as int].data is Document && self.has_element(
            self.children(id),
            self.children(id).len(),
            false,
        )
    }

    /// The parent of `id`, or, for the contents of a template, the template: one step up in "host-including
    /// inclusive ancestor" (DOM Standard, §4.7).
    pub open spec fn up(self, id: nat) -> Option<nat> {
        if id < self.at.len() {
            match self.at[id as int].data {
                NodeData::Fragment { host } => Some(host),
                _ => self.at[id as int].parent,
            }
        } else {
            None
        }
    }

    /// "`a` is a host-including inclusive ancestor of" `id`, at most `n` steps up. With `n` the number of
    /// nodes, that is any number of steps.
    pub open spec fn has_ancestor(self, id: nat, n: nat, a: nat) -> bool
        decreases n,
    {
        id == a || (n > 0 && match self.up(id) {
            Some(p) => self.has_ancestor(p, (n - 1) as nat, a),
            None => false,
        })
    }

    /// `id`, or an ancestor of it at most `n` steps up, is an HTML element with one of the names `set`.
    pub open spec fn inside(self, id: nat, n: nat, set: Seq<Seq<u32>>) -> bool
        decreases n,
    {
        self.is_html(id, set) || (n > 0 && match self.parent(id) {
            Some(p) => self.inside(p, (n - 1) as nat, set),
            None => false,
        })
    }

    /// One of the first `n` nodes is a processing instruction `<?marker …>` or `<?start …>`.
    pub open spec fn has_marker(self, n: nat) -> bool
        decreases n,
    {
        n != 0 && n <= self.at.len() && (match self.at[n - 1].data {
            NodeData::ProcessingInstruction { target, .. } => target == str("marker") || target == str(
                "start",
            ),
            _ => false,
        } || self.has_marker((n - 1) as nat))
    }

    // Changing.

    /// The node `id` becomes `n`.
    pub open spec fn set(self, id: nat, n: Node) -> Nodes {
        if id < self.at.len() {
            Nodes { at: self.at.update(id as int, n), ..self }
        } else {
            self
        }
    }

    /// A new node, which has no parent yet. Its name is `at.len()`, from before.
    pub open spec fn create(self, data: NodeData) -> Nodes {
        Nodes {
            at: self.at.push(Node { parent: None, children: Seq::empty(), data }),
            size: self.size + data_size(data),
        }
    }

    pub open spec fn set_parent(self, id: nat, p: Option<nat>) -> Nodes {
        if id < self.at.len() {
            self.set(id, Node { parent: p, ..self.at[id as int] })
        } else {
            self
        }
    }

    pub open spec fn set_children(self, id: nat, s: Seq<nat>) -> Nodes {
        if id < self.at.len() {
            self.set(id, Node { children: s, ..self.at[id as int] })
        } else {
            self
        }
    }

    /// "Insert" `id`, which has no parent, "into" `l.parent` "before" `l.before`.
    pub open spec fn insert(self, id: nat, l: Location) -> Nodes {
        let s = self.children(l.parent);
        self.set_children(l.parent, s.insert(place_in(s, l.before) as int, id)).set_parent(
            id,
            Some(l.parent),
        )
    }

    /// "Remove" `id` from its parent, if it has one.
    pub open spec fn remove(self, id: nat) -> Nodes {
        match self.parent(id) {
            Some(p) => {
                let s = self.children(p);
                if s.len() > 0 {
                    self.set_children(p, s.remove(position(s, s.len(), id) as int)).set_parent(id, None)
                } else {
                    self
                }
            },
            None => self,
        }
    }

    /// Each of the first `n` nodes of `s` has the parent `p`.
    pub open spec fn set_parents(self, s: Seq<nat>, n: nat, p: nat) -> Nodes
        decreases n,
    {
        if n == 0 || n > s.len() {
            self
        } else {
            self.set_parents(s, (n - 1) as nat, p).set_parent(s[n - 1], Some(p))
        }
    }

    /// "Take all of the child nodes of" `from` "and append them to" `to`, which has no children.
    pub open spec fn take_children(self, from: nat, to: nat) -> Nodes {
        let s = self.children(from);
        self.set_parents(s, s.len(), to).set_children(from, Seq::empty()).set_children(to, s)
    }

    /// The character `c` is put at `l`: into the `Text` node before it, if there is one, and else into a
    /// new `Text` node. The standard collects characters as "pending text" and does this once for all of
    /// them, which gives the same tree.
    pub open spec fn insert_character(self, l: Location, c: u32) -> Nodes {
        let s = self.children(l.parent);
        let i = place_in(s, l.before);
        if 0 < i <= s.len() && s[i - 1] < self.at.len() && self.at[s[i - 1] as int].data is Text {
            let id = s[i - 1];
            let n = self.at[id as int];
            Nodes {
                size: self.size + 1,
                ..self.set(id, Node { data: NodeData::Text(n.data->Text_0.push(c)), ..n })
            }
        } else {
            self.create(NodeData::Text(seq![c])).insert(self.at.len(), l)
        }
    }

    /// Adds to the element `id` each of the first `n` attributes of `a` whose name it does not have.
    pub open spec fn add_attributes(self, id: nat, a: Seq<NodeAttribute>, n: nat) -> Nodes
        decreases n,
    {
        if n == 0 || n > a.len() {
            self
        } else {
            let t = self.add_attributes(id, a, (n - 1) as nat);
            match t.element(id) {
                Some(e) => if value_of(e.attributes, e.attributes.len(), a[n - 1].name) is None {
                    let e = Element { attributes: e.attributes.push(a[n - 1]), ..e };
                    Nodes {
                        size: t.size + 1 + a[n - 1].name.len() + a[n - 1].value.len(),
                        ..t.set(id, Node { data: NodeData::Element(e), ..t.at[id as int] })
                    }
                } else {
                    t
                },
                None => t,
            }
        }
    }
}

} // verus!
