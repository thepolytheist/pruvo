//! The nodes of the tree, and the ways in which it changes: `pruvo_html_spec::tree::Nodes`, method by
//! method. [`NodesX::v`] says which of the spec's a [`NodesX`] stands for.
//!
//! Each method returns the steps that it took.

use crate::result::AttributeX;
use crate::tree_result::{ElementX, NodeAttributeX, NodeDataX, NodeX};
#[cfg(verus_only)]
use crate::tree_result::{attributes_view, data_view, id_view, node_view};
#[cfg(verus_only)]
use crate::words::words;
#[cfg(verus_only)]
use crate::words::{SET_C, short};
use crate::words::{Set, copy, is};
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_html_spec::interp::sizes::*;
use pruvo_html_spec::tree::{AttributeNamespace, Namespace};
#[cfg(verus_only)]
use pruvo_html_spec::tree::{
    Element, Location, Node, NodeAttribute, NodeData, Nodes, attributes_size, data_size, place_in,
    position, value_of,
};
use vstd::prelude::*;

verus! {

pub struct NodesX {
    pub at: Vec<NodeX>,
    /// Their size, unless `over`.
    pub size: usize,
    /// The size is larger than a `usize`.
    pub over: bool,
    pub full: Ghost<nat>,
}

/// Where to put a node.
#[derive(Clone, Copy)]
pub struct LocationX {
    pub parent: usize,
    pub before: Option<usize>,
}

/// The spec's node names that `s` stands for.
pub open spec fn ids(s: Seq<usize>) -> Seq<nat> {
    s.map_values(|i: usize| i as nat)
}

pub open spec fn location_view(l: LocationX) -> Location {
    Location { parent: l.parent as nat, before: id_view(l.before) }
}

pub open spec fn nodes_view(s: Seq<NodeX>) -> Seq<Node> {
    s.map_values(|n: NodeX| node_view(n))
}

pub open spec fn element_view(e: ElementX) -> Element {
    Element {
        namespace: e.namespace,
        name: e.name@,
        attributes: attributes_view(e.attributes@),
        content: id_view(e.content),
    }
}

pub open spec fn attribute_view(a: NodeAttributeX) -> NodeAttribute {
    NodeAttribute { namespace: a.namespace, name: a.name@, value: a.value@ }
}

pub open spec fn has_id(s: Seq<usize>, x: usize) -> bool {
    s.contains(x)
}

pub proof fn lemma_ids_push(s: Seq<usize>, x: usize)
    ensures
        ids(s.push(x)) == ids(s).push(x as nat),
{
    assert(ids(s.push(x)) =~= ids(s).push(x as nat));
}

pub proof fn lemma_ids_contains(s: Seq<usize>, x: usize)
    ensures
        ids(s).contains(x as nat) == s.contains(x),
{
    if s.contains(x) {
        assert(ids(s)[s.index_of(x)] == x as nat);
    }
    if ids(s).contains(x as nat) {
        assert(s[ids(s).index_of(x as nat)] == x);
    }
}

/// `position`, for a node that is not at the places from `i` on.
proof fn lemma_position(s: Seq<nat>, n: nat, i: nat, id: nat)
    requires
        i <= n <= s.len(),
        forall|k: int| i <= k < n ==> s[k] != id,
    ensures
        position(s, n, id) == position(s, i, id),
    decreases n,
{
    if n > i {
        lemma_position(s, (n - 1) as nat, i, id);
    }
}

/// Where `id` is in `s`.
#[allow(clippy::ptr_arg)]
fn find(s: &Vec<usize>, id: usize) -> (r: (usize, Ghost<nat>))
    ensures
        r.0 as nat == position(ids(s@), s@.len(), id as nat),
        s@.len() > 0 ==> r.0 < s@.len(),
        r.1@ <= s@.len() + 1,
{
    let mut i = s.len();
    while i > 0
        invariant
            i <= s@.len(),
            position(ids(s@), s@.len(), id as nat) == position(ids(s@), i as nat, id as nat),
        decreases i,
    {
        if s[i - 1] == id {
            return (i - 1, Ghost((s@.len() - i + 1) as nat));
        }
        i -= 1;
    }
    (0, Ghost((s@.len() + 1) as nat))
}

/// Where the attribute `name` is, if there is one: `value_of`.
#[allow(clippy::ptr_arg)]
pub fn find_value(a: &Vec<NodeAttributeX>, name: &[u32]) -> (r: (Option<usize>, Ghost<nat>))
    ensures
        match r.0 {
            Some(i) => i < a@.len() && value_of(attributes_view(a@), a@.len(), name@) == Some(a@[i as int].value@),
            None => value_of(attributes_view(a@), a@.len(), name@) is None,
        },
        r.1@ <= attributes_size(attributes_view(a@)) + 1,
{
    let ghost v = attributes_view(a@);
    let mut i: usize = 0;
    let ghost mut cost: nat = 1;
    while i < a.len()
        invariant
            i <= a@.len(),
            v == attributes_view(a@),
            value_of(v, i as nat, name@) is None,
            cost <= attributes_size(v.take(i as int)) + 1,
            attributes_size(v.take(i as int)) <= attributes_size(v),
        decreases a@.len() - i,
    {
        proof {
            assert(v.take(i + 1).drop_last() =~= v.take(i as int));
            lemma_attributes_take(v, i + 1);
        }
        proof {
            cost = cost + 1;
        }
        if let AttributeNamespace::None = a[i].namespace {
            let (b, Ghost(c)) = crate::chars::same(&a[i].name, name);
            proof {
                cost = (cost + c - 1) as nat;
            }
            if b {
                proof {
                    lemma_value_first(v, i as nat, v.len(), name@);
                }
                return (Some(i), Ghost(cost));
            }
        }
        i += 1;
    }
    (None, Ghost(cost))
}

pub proof fn lemma_attributes_take(v: Seq<NodeAttribute>, n: int)
    requires
        0 <= n <= v.len(),
    ensures
        attributes_size(v.take(n)) <= attributes_size(v),
    decreases v.len(),
{
    if n < v.len() {
        assert(v.drop_last().take(n) =~= v.take(n));
        lemma_attributes_take(v.drop_last(), n);
    } else {
        assert(v.take(n) =~= v);
    }
}

pub proof fn lemma_value_first(v: Seq<NodeAttribute>, i: nat, n: nat, name: Seq<u32>)
    requires
        i < n <= v.len(),
        value_of(v, i, name) is None,
        v[i as int].namespace == AttributeNamespace::None,
        v[i as int].name == name,
    ensures
        value_of(v, n, name) == Some(v[i as int].value),
    decreases n,
{
    if n > i + 1 {
        lemma_value_first(v, i, (n - 1) as nat, name);
    }
}

/// The attribute `a` again.
pub fn copy_attribute(a: &NodeAttributeX) -> (r: (NodeAttributeX, Ghost<nat>))
    ensures
        attribute_view(r.0) == attribute_view(*a),
        r.1@ == 2 * (a.name@.len() + a.value@.len()),
{
    let (name, Ghost(c)) = copy(&a.name);
    let (value, Ghost(d)) = copy(&a.value);
    (NodeAttributeX { namespace: a.namespace, name, value }, Ghost(c + d))
}

/// The attributes `a` again.
#[allow(clippy::ptr_arg)]
pub fn copy_attributes(a: &Vec<NodeAttributeX>) -> (r: (Vec<NodeAttributeX>, Ghost<nat>))
    ensures
        attributes_view(r.0@) == attributes_view(a@),
        r.1@ <= 2 * attributes_size(attributes_view(a@)) + 1,
{
    let ghost v = attributes_view(a@);
    let mut r: Vec<NodeAttributeX> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = 1;
    while i < a.len()
        invariant
            i <= a@.len(),
            v == attributes_view(a@),
            attributes_view(r@) =~= v.take(i as int),
            cost <= 2 * attributes_size(v.take(i as int)) + 1,
        decreases a@.len() - i,
    {
        let (x, Ghost(c)) = copy_attribute(&a[i]);
        proof {
            assert(v.take(i + 1).drop_last() =~= v.take(i as int));
            assert(attribute_view(x) == v[i as int]);
            cost = cost + c + 2;
        }
        let ghost old = r@;
        r.push(x);
        assert(attributes_view(r@) =~= attributes_view(old).push(attribute_view(x)));
        i += 1;
    }
    assert(v.take(i as int) =~= v);
    (r, Ghost(cost))
}

impl NodesX {
    pub open spec fn v(self) -> Nodes {
        Nodes { at: nodes_view(self.at@), size: self.full@ }
    }

    pub open spec fn inv(self) -> bool {
        &&& sized(self.v())
        &&& self.over == (self.full@ > usize::MAX)
        &&& !self.over ==> self.size as nat == self.full@
    }

    // Reading.

    pub fn element(&self, id: usize) -> (r: Option<&ElementX>)
        ensures
            match r {
                Some(e) => self.v().element(id as nat) == Some(element_view(*e)) && id < self.at@.len()
                    && self.at@[id as int].data == NodeDataX::Element(*e),
                None => self.v().element(id as nat) is None,
            },
    {
        if id < self.at.len() {
            assert(self.v().at[id as int] == node_view(self.at@[id as int]));
            match &self.at[id].data {
                NodeDataX::Element(e) => Some(e),
                _ => None,
            }
        } else {
            None
        }
    }

    pub fn is_html(&self, id: usize, set: &Set) -> (r: (bool, Ghost<nat>))
        requires
            set.ok(),
        ensures
            r.0 == self.v().is_html(id as nat, set.v()),
            r.1@ <= SET_C * set.weight(),
    {
        match self.element(id) {
            Some(e) => if let Namespace::Html = e.namespace {
                set.has(&e.name)
            } else {
                (false, Ghost(0))
            },
            None => (false, Ghost(0)),
        }
    }

    pub fn parent(&self, id: usize) -> (r: Option<usize>)
        ensures
            id_view(r) == self.v().parent(id as nat),
    {
        if id < self.at.len() {
            assert(self.v().at[id as int] == node_view(self.at@[id as int]));
            self.at[id].parent
        } else {
            None
        }
    }

    pub fn up(&self, id: usize) -> (r: Option<usize>)
        ensures
            id_view(r) == self.v().up(id as nat),
    {
        if id < self.at.len() {
            assert(self.v().at[id as int] == node_view(self.at@[id as int]));
            match &self.at[id].data {
                NodeDataX::Fragment { host } => Some(*host),
                _ => self.at[id].parent,
            }
        } else {
            None
        }
    }

    /// One of the children of the node `id` is an element, or if `doctype` a DOCTYPE.
    pub fn has_element(&self, id: usize, doctype: bool) -> (r: (bool, Ghost<nat>))
        ensures
            r.0 == self.v().has_element(self.v().children(id as nat), self.v().children(id as nat).len(), doctype),
            r.1@ <= self.v().children(id as nat).len() + 1,
    {
        if id >= self.at.len() {
            return (false, Ghost(1));
        }
        let ghost v = self.v();
        assert(v.at[id as int] == node_view(self.at@[id as int]));
        let s = &self.at[id].children;
        let ghost t = v.children(id as nat);
        assert(t =~= ids(s@));
        let mut i = s.len();
        while i > 0
            invariant
                i <= s@.len(),
                v == self.v(),
                t == ids(s@),
                t == v.children(id as nat),
                v.has_element(t, t.len(), doctype) == v.has_element(t, i as nat, doctype),
            decreases i,
        {
            let c = s[i - 1];
            assert(t[i - 1] == c as nat);
            if c < self.at.len() {
                assert(v.at[c as int] == node_view(self.at@[c as int]));
                let b = match &self.at[c].data {
                    NodeDataX::Element(_) => true,
                    NodeDataX::Doctype { .. } => doctype,
                    _ => false,
                };
                if b {
                    return (true, Ghost((s@.len() - i + 1) as nat));
                }
            }
            i -= 1;
        }
        (false, Ghost((s@.len() + 1) as nat))
    }

    pub fn full_document(&self, id: usize) -> (r: (bool, Ghost<nat>))
        ensures
            r.0 == self.v().full_document(id as nat),
            r.1@ <= self.v().children(id as nat).len() + 1,
            self.v().element(id as nat) is Some ==> r.1@ <= 1,
    {
        if id < self.at.len() {
            assert(self.v().at[id as int] == node_view(self.at@[id as int]));
            if let NodeDataX::Document = &self.at[id].data {
                return self.has_element(id, false);
            }
        }
        (false, Ghost(1))
    }

    /// `a` is `id`, or is above it: the spec's `has_ancestor` with as many steps as there are nodes.
    pub fn has_ancestor(&self, id: usize, a: usize) -> (r: (bool, Ghost<nat>))
        ensures
            r.0 == self.v().has_ancestor(id as nat, self.v().at.len(), a as nat),
            r.1@ <= self.v().at.len() + 1,
    {
        let ghost v = self.v();
        let mut n = self.at.len();
        let mut x = id;
        loop
            invariant
                n <= self.at@.len(),
                v == self.v(),
                v.has_ancestor(id as nat, v.at.len(), a as nat) == v.has_ancestor(x as nat, n as nat, a as nat),
            decreases n,
        {
            if x == a {
                return (true, Ghost((self.at@.len() - n + 1) as nat));
            }
            if n == 0 {
                return (false, Ghost((self.at@.len() + 1) as nat));
            }
            match self.up(x) {
                Some(p) => {
                    x = p;
                    n -= 1;
                },
                None => {
                    return (false, Ghost((self.at@.len() - n + 1) as nat));
                },
            }
        }
    }

    /// The node `id`, or one above it, is one of the elements `set`.
    pub fn inside(&self, id: usize, set: &Set) -> (r: (bool, Ghost<nat>))
        requires
            set.ok(),
            set.weight() == 1,
        ensures
            r.0 == self.v().inside(id as nat, self.v().at.len(), set.v()),
            r.1@ <= 2001 * (self.v().at.len() + 1),
    {
        let ghost v = self.v();
        let mut n = self.at.len();
        let mut x = id;
        let ghost mut cost: nat = 0;
        loop
            invariant
                n <= self.at@.len(),
                v == self.v(),
                set.ok(),
                set.weight() == 1,
                v.inside(id as nat, v.at.len(), set.v()) == v.inside(x as nat, n as nat, set.v()),
                cost <= 2001 * (self.at@.len() - n),
            decreases n,
        {
            let (b, Ghost(c)) = self.is_html(x, set);
            proof {
                assert(SET_C * set.weight() == 2000) by (nonlinear_arith)
                    requires
                        set.weight() == 1,
                ;
                cost = cost + c + 1;
            }
            if b {
                return (true, Ghost(cost));
            }
            if n == 0 {
                return (false, Ghost(cost));
            }
            match self.parent(x) {
                Some(p) => {
                    x = p;
                    n -= 1;
                },
                None => {
                    return (false, Ghost(cost));
                },
            }
        }
    }

    /// A node is a processing instruction `marker` or `start`.
    pub fn has_marker(&self) -> (r: (bool, Ghost<nat>))
        ensures
            r.0 == self.v().has_marker(self.v().at.len()),
            r.1@ <= 20 * (self.v().at.len() + 1),
    {
        let ghost v = self.v();
        let mut n = self.at.len();
        let ghost mut cost: nat = 1;
        while n > 0
            invariant
                n <= self.at@.len(),
                v == self.v(),
                v.has_marker(v.at.len()) == v.has_marker(n as nat),
                cost <= 20 * (self.at@.len() - n) + 1,
            decreases n,
        {
            assert(v.at[n - 1] == node_view(self.at@[n - 1]));
            if let NodeDataX::ProcessingInstruction { target, .. } = &self.at[n - 1].data {
                let (a, Ghost(c)) = is(target, "marker");
                let (b, Ghost(d)) = is(target, "start");
                proof {
                    reveal_strlit("marker");
                    reveal_strlit("start");
                    cost = cost + c + d;
                }
                if a || b {
                    return (true, Ghost(cost));
                }
            }
            proof {
                cost = cost + 1;
            }
            n -= 1;
        }
        (false, Ghost(cost))
    }

    // Changing.

    /// The size grows by `k`.
    fn grow(&mut self, k: usize)
        requires
            old(self).over == (old(self).full@ > usize::MAX),
            !old(self).over ==> old(self).size as nat == old(self).full@,
        ensures
            final(self).at == old(self).at,
            final(self).full@ == old(self).full@ + k,
            final(self).over == (final(self).full@ > usize::MAX),
            !final(self).over ==> final(self).size as nat == final(self).full@,
    {
        if !self.over {
            if self.size > usize::MAX - k {
                self.over = true;
            } else {
                self.size += k;
            }
        }
        proof {
            self.full@ = (self.full@ + k) as nat;
        }
    }

    /// Counts the size of a new node.
    fn measure(&mut self, d: &NodeDataX) -> (c: Ghost<nat>)
        requires
            old(self).over == (old(self).full@ > usize::MAX),
            !old(self).over ==> old(self).size as nat == old(self).full@,
        ensures
            final(self).at == old(self).at,
            final(self).full@ == old(self).full@ + data_size(data_view(*d)),
            final(self).over == (final(self).full@ > usize::MAX),
            !final(self).over ==> final(self).size as nat == final(self).full@,
            c@ <= data_size(data_view(*d)),
    {
        self.grow(1);
        match d {
            NodeDataX::Document | NodeDataX::Fragment { .. } => {},
            NodeDataX::Doctype { name, public, system } => {
                self.grow(name.len());
                self.grow(public.len());
                self.grow(system.len());
            },
            NodeDataX::Element(e) => {
                self.grow(e.name.len());
                let a = &e.attributes;
                let ghost v = attributes_view(a@);
                let ghost start = self.full@;
                let mut i: usize = 0;
                while i < a.len()
                    invariant
                        i <= a@.len(),
                        v == attributes_view(a@),
                        self.at == old(self).at,
                        self.full@ == start + attributes_size(v.take(i as int)),
                        self.over == (self.full@ > usize::MAX),
                        !self.over ==> self.size as nat == self.full@,
                        i <= attributes_size(v.take(i as int)),
                    decreases a@.len() - i,
                {
                    proof {
                        assert(v.take(i + 1).drop_last() =~= v.take(i as int));
                        assert(v[i as int] == attribute_view(a@[i as int]));
                    }
                    self.grow(1);
                    self.grow(a[i].name.len());
                    self.grow(a[i].value.len());
                    i += 1;
                }
                assert(v.take(i as int) =~= v);
                return Ghost((i + 1) as nat);
            },
            NodeDataX::Text(s) => self.grow(s.len()),
            NodeDataX::Comment(s) => self.grow(s.len()),
            NodeDataX::ProcessingInstruction { target, data } => {
                self.grow(target.len());
                self.grow(data.len());
            },
        }
        Ghost(1)
    }

    /// A new node without a parent. It is the last.
    pub fn create(&mut self, data: NodeDataX) -> (c: Ghost<nat>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).v() == old(self).v().create(data_view(data)),
            c@ <= data_size(data_view(data)) + 1,
    {
        let Ghost(c) = self.measure(&data);
        let ghost d = data_view(data);
        self.at.push(NodeX { parent: None, children: Vec::new(), data });
        proof {
            assert(self.at@.last().children@ =~= Seq::<usize>::empty());
            assert(node_view(self.at@.last()).children =~= Seq::<nat>::empty());
            assert(self.v().at =~= old(self).v().create(d).at);
            lemma_create_sized(old(self).v(), d);
        }
        Ghost(c + 1)
    }

    /// A new `template` element without its contents, and then those: `e.content` is not looked at.
    pub fn create_template(&mut self, e: ElementX) -> (c: Ghost<nat>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).v() == ({
                let id = old(self).v().at.len();
                old(self).v().create(
                    NodeData::Element(Element { content: Some(id + 1), ..element_view(e) }),
                ).create(NodeData::Fragment { host: id })
            }),
            c@ <= data_size(NodeData::Element(element_view(e))) + 3,
    {
        let id = self.at.len();
        let ghost n = Node { parent: None, children: Seq::empty(), data: NodeData::Element(element_view(e)) };
        let Ghost(c) = self.create(NodeDataX::Element(e));
        let Ghost(d) = self.create(NodeDataX::Fragment { host: id });
        let ghost w = *self;
        let last = self.at.len() - 1;
        if let NodeDataX::Element(e) = &mut self.at[id].data {
            e.content = Some(last);
        }
        proof {
            let n2 = Node { data: NodeData::Element(Element { content: Some(id as nat + 1), ..element_view(e) }), ..n };
            assert(w.v().at[id as int] == n);
            assert(node_view(w.at@[id as int]) == n);
            assert(node_view(self.at@[id as int]).children =~= n.children);
            assert(node_view(self.at@[id as int]) == n2);
            NodesX::lemma_changed(w, *self, id as int, n2);
            lemma_total_update(w.v().at, id as int, n2);
            let v = old(self).v();
            assert(self.v().at =~= v.create(n2.data).create(NodeData::Fragment { host: id as nat }).at);
        }
        Ghost(c + d)
    }

    /// The node `id` changed in place.
    proof fn lemma_changed(a: NodesX, b: NodesX, id: int, n: Node)
        requires
            0 <= id < a.at@.len(),
            b.at@.len() == a.at@.len(),
            forall|i: int| 0 <= i < a.at@.len() && i != id ==> b.at@[i] == a.at@[i],
            node_view(b.at@[id]) == n,
        ensures
            b.v().at == a.v().at.update(id, n),
    {
        assert(b.v().at =~= a.v().at.update(id, n));
    }

    pub fn set_parent(&mut self, id: usize, p: Option<usize>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).v() == old(self).v().set_parent(id as nat, id_view(p)),
            final(self).at@.len() == old(self).at@.len(),
            forall|i: int| 0 <= i < old(self).at@.len() ==> (#[trigger] final(self).at@[i]).children == old(self).at@[i].children,
    {
        proof {
            lemma_set_parent_sized(self.v(), id as nat, id_view(p));
        }
        if id < self.at.len() {
            self.at[id].parent = p;
            proof {
                let n = node_view(old(self).at@[id as int]);
                assert(old(self).v().at[id as int] == n);
                NodesX::lemma_changed(*old(self), *self, id as int, Node { parent: id_view(p), ..n });
            }
        }
    }

    /// Puts the node `id` at `l`: the spec's `insert`.
    pub fn insert(&mut self, id: usize, l: LocationX) -> (c: Ghost<nat>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).v() == old(self).v().insert(id as nat, location_view(l)),
            c@ <= if l.before is None {
                2
            } else {
                2 * old(self).v().children(l.parent as nat).len() + 3
            },
    {
        let ghost v = self.v();
        let ghost s = v.children(l.parent as nat);
        let ghost t = s.insert(place_in(s, id_view(l.before)) as int, id as nat);
        let ghost mut cost: nat = 1;
        proof {
            lemma_set_children_sized(v, l.parent as nat, t);
        }
        if l.parent < self.at.len() {
            let ghost n = node_view(self.at@[l.parent as int]);
            let ghost s0 = self.at@[l.parent as int].children@;
            assert(v.at[l.parent as int] == n);
            assert(s =~= ids(s0));
            match l.before {
                None => {
                    self.at[l.parent].children.push(id);
                    assert(t =~= s.push(id as nat));
                },
                Some(c) => {
                    let (i, Ghost(d)) = find(&self.at[l.parent].children, c);
                    self.at[l.parent].children.insert(i, id);
                    proof {
                        cost = d + s.len() + 1;
                    }
                },
            }
            proof {
                assert(ids(self.at@[l.parent as int].children@) =~= t);
                assert(node_view(self.at@[l.parent as int]).children =~= t);
                NodesX::lemma_changed(*old(self), *self, l.parent as int, Node { children: t, ..n });
            }
        }
        assert(self.v() == v.set_children(l.parent as nat, t));
        self.set_parent(id, Some(l.parent));
        Ghost(cost)
    }

    /// Takes the node `id` from its parent.
    #[allow(clippy::len_zero)]
    pub fn remove(&mut self, id: usize) -> (c: Ghost<nat>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).v() == old(self).v().remove(id as nat),
            c@ <= match old(self).v().parent(id as nat) {
                Some(p) => 2 * old(self).v().children(p).len() + 2,
                None => 2,
            },
    {
        let ghost v = self.v();
        match self.parent(id) {
            None => Ghost(1),
            Some(p) => {
                if p >= self.at.len() {
                    return Ghost(1);
                }
                let ghost n = node_view(self.at@[p as int]);
                let ghost s = v.children(p as nat);
                assert(v.at[p as int] == n);
                assert(s =~= ids(self.at@[p as int].children@));
                if self.at[p].children.len() == 0 {
                    return Ghost(1);
                }
                let (i, Ghost(c)) = find(&self.at[p].children, id);
                let _ = self.at[p].children.remove(i);
                proof {
                    let t = s.remove(position(s, s.len(), id as nat) as int);
                    assert(node_view(self.at@[p as int]).children =~= t);
                    NodesX::lemma_changed(*old(self), *self, p as int, Node { children: t, ..n });
                    lemma_set_children_sized(v, p as nat, t);
                }
                self.set_parent(id, None);
                Ghost(c + s.len() + 1)
            },
        }
    }

    /// Gives all children of the node `from` to the node `to`, which has none.
    pub fn take_children(&mut self, from: usize, to: usize) -> (c: Ghost<nat>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).v() == old(self).v().take_children(from as nat, to as nat),
            c@ <= old(self).v().children(from as nat).len() + 2,
    {
        let ghost v = self.v();
        let ghost s = v.children(from as nat);
        let mut list: Vec<usize> = Vec::new();
        if from < self.at.len() {
            assert(v.at[from as int] == node_view(self.at@[from as int]));
            assert(s =~= ids(self.at@[from as int].children@));
            let mut i: usize = 0;
            while i < self.at[from].children.len()
                invariant
                    self.inv(),
                    from < self.at@.len(),
                    s == ids(self.at@[from as int].children@),
                    i <= s.len(),
                    self.v() == v.set_parents(s, i as nat, to as nat),
                decreases s.len() - i,
            {
                let c = self.at[from].children[i];
                assert(s[i as int] == c as nat);
                self.set_parent(c, Some(to));
                i += 1;
            }
            let ghost w = *self;
            assert(w.v().at[from as int] == node_view(w.at@[from as int]));
            core::mem::swap(&mut self.at[from].children, &mut list);
            proof {
                assert(node_view(self.at@[from as int]).children =~= Seq::<nat>::empty());
                NodesX::lemma_changed(
                    w,
                    *self,
                    from as int,
                    Node { children: Seq::empty(), ..node_view(w.at@[from as int]) },
                );
                lemma_set_children_sized(w.v(), from as nat, Seq::empty());
            }
        } else {
            assert(v.set_parents(s, s.len(), to as nat) == v);
        }
        let ghost w = *self;
        assert(ids(list@) =~= s);
        if to < self.at.len() {
            assert(w.v().at[to as int] == node_view(w.at@[to as int]));
            self.at[to].children = list;
            proof {
                assert(node_view(self.at@[to as int]).children =~= s);
                NodesX::lemma_changed(w, *self, to as int, Node { children: s, ..node_view(w.at@[to as int]) });
            }
        }
        proof {
            lemma_set_children_sized(w.v(), to as nat, s);
        }
        Ghost(s.len() + 1)
    }

    #[allow(clippy::vec_init_then_push)]
    pub fn insert_character(&mut self, l: LocationX, c: u32) -> (r: Ghost<nat>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).v() == old(self).v().insert_character(location_view(l), c),
            r@ <= if l.before is None {
                6
            } else {
                3 * old(self).v().children(l.parent as nat).len() + 7
            },
    {
        let ghost v = self.v();
        let ghost s = v.children(l.parent as nat);
        proof {
            lemma_insert_character_sized(v, location_view(l), c);
        }
        let ghost mut cost: nat = 1;
        if l.parent < self.at.len() {
            assert(v.at[l.parent as int] == node_view(self.at@[l.parent as int]));
            assert(s =~= ids(self.at@[l.parent as int].children@));
            let i = match l.before {
                None => self.at[l.parent].children.len(),
                Some(b) => {
                    let (i, Ghost(d)) = find(&self.at[l.parent].children, b);
                    proof {
                        cost = cost + d;
                    }
                    i
                },
            };
            if i > 0 {
                let id = self.at[l.parent].children[i - 1];
                assert(s[i - 1] == id as nat);
                if id < self.at.len() {
                    let ghost n = node_view(self.at@[id as int]);
                    assert(v.at[id as int] == n);
                    let text = if let NodeDataX::Text(t) = &mut self.at[id].data {
                        t.push(c);
                        true
                    } else {
                        false
                    };
                    if text {
                        proof {
                            assert(node_view(self.at@[id as int]).children =~= n.children);
                            NodesX::lemma_changed(
                                *old(self),
                                *self,
                                id as int,
                                Node { data: NodeData::Text(n.data->Text_0.push(c)), ..n },
                            );
                        }
                        self.grow(1);
                        return Ghost(cost);
                    }
                    assert(self.at@ =~= old(self).at@);
                }
            }
        }
        let mut t: Vec<u32> = Vec::new();
        t.push(c);
        assert(t@ =~= seq![c]);
        let id = self.at.len();
        let Ghost(d) = self.create(NodeDataX::Text(t));
        proof {
            assert(self.v().children(l.parent as nat).len() <= s.len());
        }
        let Ghost(e) = self.insert(id, l);
        Ghost((cost + d + e - 1) as nat)
    }

    /// Adds those of the first attributes `a` that the element `id` does not have.
    #[allow(clippy::ptr_arg)]
    pub fn add_attributes(&mut self, id: usize, a: &Vec<AttributeX>) -> (c: Ghost<nat>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).v() == old(self).v().add_attributes(id as nat, plain(a@), a@.len()),
            c@ <= (a@.len() + 1) * (final(self).v().size + 2) + 2 * attributes_size(plain(a@)),
    {
        let ghost v = self.v();
        let ghost p = plain(a@);
        let ghost mut cost: nat = 1;
        let mut i: usize = 0;
        while i < a.len()
            invariant
                i <= a@.len(),
                self.inv(),
                sized(v),
                p == plain(a@),
                self.v() == v.add_attributes(id as nat, p, i as nat),
                cost <= i * (self.v().size + 2) + 1 + 2 * attributes_size(p.take(i as int)),
            decreases a@.len() - i,
        {
            let ghost t = *self;
            let ghost tv = t.v();
            proof {
                lemma_add_attributes_sized(v, id as nat, p, (i + 1) as nat);
                assert(p[i as int] == NodeAttribute { namespace: AttributeNamespace::None, name: a@[i as int].name@, value: a@[i as int].value@ });
                assert(p.take(i + 1).drop_last() =~= p.take(i as int));
            }
            let there = match self.element(id) {
                Some(e) => {
                    let (r, Ghost(c)) = find_value(&e.attributes, &a[i].name);
                    proof {
                        lemma_total_update(tv.at, id as int, tv.at[id as int]);
                        cost = cost + c;
                    }
                    r.is_some()
                },
                None => true,
            };
            if !there {
                let (name, Ghost(c)) = copy(&a[i].name);
                let (value, Ghost(d)) = copy(&a[i].value);
                let (k, m) = (name.len(), value.len());
                let x = NodeAttributeX { namespace: AttributeNamespace::None, name, value };
                assert(attribute_view(x) == p[i as int]);
                if let NodeDataX::Element(e) = &mut self.at[id].data {
                    e.attributes.push(x);
                }
                proof {
                    cost = cost + c + d;
                    let n = node_view(t.at@[id as int]);
                    assert(tv.at[id as int] == n);
                    let e = n.data->Element_0;
                    let e2 = Element { attributes: e.attributes.push(p[i as int]), ..e };
                    let m2 = node_view(self.at@[id as int]);
                    assert(m2.children =~= n.children);
                    assert(m2.data->Element_0.attributes =~= e2.attributes);
                    NodesX::lemma_changed(t, *self, id as int, Node { data: NodeData::Element(e2), ..n });
                }
                self.grow(1);
                self.grow(k);
                self.grow(m);
            }
            proof {
                cost = cost + 1;
                let (z, y) = (tv.size + 2, self.v().size + 2);
                assert(i * z + z <= (i + 1) * y) by (nonlinear_arith)
                    requires
                        z <= y,
                ;
            }
            i += 1;
        }
        proof {
            assert(p.take(i as int) =~= p);
            let y = self.v().size + 2;
            assert((i + 1) * y == i * y + y) by (nonlinear_arith);
        }
        Ghost(cost)
    }
}

/// The attributes of a token as an element in HTML has them.
pub open spec fn plain(a: Seq<AttributeX>) -> Seq<NodeAttribute> {
    a.map_values(|x: AttributeX| NodeAttribute { namespace: AttributeNamespace::None, name: x.name@, value: x.value@ })
}

} // verus!
