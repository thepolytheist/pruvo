//! Creating and inserting nodes, and the list of active formatting elements where it needs that.

use super::*;
#[cfg(verus_only)]
use crate::patch::{lemma_marked_new, lemma_marked_same, name_at, name_in, patch_view};
#[cfg(verus_only)]
use pruvo_html_spec::interp::kin::*;
#[cfg(verus_only)]
use pruvo_html_spec::select::Selects;
#[cfg(verus_only)]
use pruvo_html_spec::tree::{place_in, position, value};

verus! {

/// The node that `insert` puts in the tree, as the spec makes it.
pub open spec fn new_element(b: Builder, ns: Namespace, name: Seq<u32>, a: Seq<NodeAttribute>) -> Element {
    Element {
        namespace: ns,
        name,
        attributes: a,
        content: if ns == Namespace::Html && name == str("template") {
            Some(b.nodes.at.len() + 1)
        } else {
            None
        },
    }
}

/// How large it is.
pub open spec fn element_size(name: Seq<u32>, a: Seq<NodeAttribute>) -> nat {
    1 + name.len() + attributes_size(a)
}

/// Putting an element where the current node is needs a look at the current node only.
pub(super) open spec fn near(b: Bld, name: Seq<u32>) -> bool {
    &&& b.open@.len() > 0
    &&& simple_at(b.nodes.v(), b.open@.last() as nat)
    &&& simple(name)
}

/// Every node has room for one more child.
pub(super) open spec fn roomy(b: Bld) -> bool {
    forall|i: int|
        0 <= i < b.nodes.at@.len() ==> (#[trigger] b.nodes.at@[i]).children@.len() < b.nodes.full@ + b.ops@
}

/// One of the attributes is an `xmlns` with the wrong value: the spec's `wrong_namespace`.
fn is_wrong_namespace(e: &ElementX, xlink: bool) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == wrong_namespace(element_view(*e), element_view(*e).attributes.len(), xlink),
        r.1@ <= 3 * attributes_size(attributes_view(e.attributes@)) + 1,
{
    let ghost v = element_view(*e);
    let a = &e.attributes;
    let mut n = a.len();
    let ghost mut cost: nat = 0;
    let name: &'static str = if xlink {
        "xlink"
    } else {
        "xmlns"
    };
    let right: &'static str = if xlink {
        "http://www.w3.org/1999/xlink"
    } else {
        match e.namespace {
            Namespace::Html => "http://www.w3.org/1999/xhtml",
            Namespace::MathMl => "http://www.w3.org/1998/Math/MathML",
            Namespace::Svg => "http://www.w3.org/2000/svg",
        }
    };
    proof {
        assert(v.attributes.take(n as int) =~= v.attributes);
    }
    while n > 0
        invariant
            a == e.attributes,
            v == element_view(*e),
            n <= a@.len(),
            name == if xlink {
                "xlink"
            } else {
                "xmlns"
            },
            right == if xlink {
                "http://www.w3.org/1999/xlink"
            } else {
                match e.namespace {
                    Namespace::Html => "http://www.w3.org/1999/xhtml",
                    Namespace::MathMl => "http://www.w3.org/1998/Math/MathML",
                    Namespace::Svg => "http://www.w3.org/2000/svg",
                }
            },
            wrong_namespace(v, a@.len(), xlink) == wrong_namespace(v, n as nat, xlink),
            cost + 3 * attributes_size(v.attributes.take(n as int)) <= 3 * attributes_size(v.attributes),
        decreases n,
    {
        let x = &a[n - 1];
        proof {
            assert(v.attributes.take(n as int).drop_last() =~= v.attributes.take(n - 1));
            assert(v.attributes[n - 1] == attribute_view(*x));
            cost = cost + 1;
        }
        if let AttributeNamespace::Xmlns = x.namespace {
            let (b, Ghost(c)) = is(&x.name, name);
            let (d, Ghost(f)) = is(&x.value, right);
            proof {
                cost = cost + c + f;
            }
            if b && !d {
                return (true, Ghost(cost));
            }
        }
        n -= 1;
    }
    (false, Ghost(cost + 1))
}

/// Among the attributes is "selected".
#[allow(clippy::ptr_arg)]
pub(super) fn starts_selected(a: &Vec<NodeAttributeX>) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == (value(attributes_view(a@), "selected") is Some),
        r.1@ <= attributes_size(attributes_view(a@)) + 40,
{
    proof {
        reveal_strlit("selected");
    }
    let (w, Ghost(c)) = word("selected");
    let (i, Ghost(d)) = find_value(a, &w);
    (i.is_some(), Ghost(c + d))
}

pub(super) proof fn lemma_one_name(t: &'static str, name: Seq<u32>)
    ensures
        names(seq![t]).contains(name) == (name == str(t)),
{
    assert(names(seq![t])[0] == str(t));
}

/// Element sizes do not depend on the contents of a template.
proof fn lemma_new_size(b: Builder, ns: Namespace, name: Seq<u32>, a: Seq<NodeAttribute>)
    ensures
        data_size(NodeData::Element(new_element(b, ns, name, a))) == element_size(name, a),
{
}

impl Bld {
    /// The flags of new nodes, where `selected` is the first one's.
    pub(super) fn flag_new(&mut self, k: usize, selected: bool) -> (c: Ghost<nat>)
        requires
            1 <= k <= 2,
            exists|n: nat| old(self).selects.inv(n),
        ensures
            final(self).opened@.len() <= usize::MAX,
            final(self).listed@.len() <= usize::MAX,
            *final(self) == (Bld {
                opened: final(self).opened,
                listed: final(self).listed,
                selects: final(self).selects,
                ..*old(self)
            }),
            final(self).opened@ == old(self).opened@ + Seq::new(k as nat, |i: int| false),
            final(self).listed@ == old(self).listed@ + Seq::new(k as nat, |i: int| false),
            forall|n: nat| old(self).selects.inv(n) ==> final(self).selects.inv(n + k as nat),
            final(self).selects.turns == old(self).selects.turns,
            final(self).selects.v() == (Selects {
                selected: if selected {
                    old(self).selects.v().selected.insert(old(self).selects.selected@.len())
                } else {
                    old(self).selects.v().selected
                },
                ..old(self).selects.v()
            }),
            c@ == 5 * k,
    {
        self.opened.push(false);
        self.listed.push(false);
        let Ghost(c) = self.selects.grow(selected);
        let ghost mut cost: nat = c + 2;
        if k == 2 {
            self.opened.push(false);
            self.listed.push(false);
            proof {
                let n = choose|n: nat| old(self).selects.inv(n);
                assert(self.selects.inv(n + 1));
            }
            let Ghost(d) = self.selects.grow(false);
            proof {
                cost = cost + d + 2;
            }
        }
        let _ = (self.opened.len(), self.listed.len());
        assert(self.opened@ =~= old(self).opened@ + Seq::new(k as nat, |i: int| false));
        assert(self.listed@ =~= old(self).listed@ + Seq::new(k as nat, |i: int| false));
        Ghost(cost)
    }

    /// The tree changed, and what goes with it, and `k` nodes are new.
    pub(super) proof fn lemma_tree(a: Bld, b: Bld, k: nat)
        requires
            a.shaped(),
            b == (Bld {
                nodes: b.nodes,
                opened: b.opened,
                listed: b.listed,
                markers: b.markers,
                selects: b.selects,
                cost: b.cost,
                ..a
            }),
            b.nodes.inv(),
            forest(b.nodes.v()),
            b.selects.inv(b.nodes.at@.len()),
            marked(b.nodes.v(), b.markers@),
            brief(b.nodes.v(), b.ops@),
            b.opened@.len() <= usize::MAX,
            b.listed@.len() <= usize::MAX,
            b.nodes.at@.len() == a.nodes.at@.len() + k,
            b.nodes.full@ >= a.nodes.full@,
            b.opened@ == a.opened@ + Seq::new(k, |i: int| false),
            b.listed@ == a.listed@ + Seq::new(k, |i: int| false),
            forall|i: int|
                0 <= i < b.nodes.at@.len() ==> (#[trigger] b.nodes.v().at[i]).children.len() <= b.nodes.full@ + b.ops@,
            forall|id: nat|
                id < a.nodes.at@.len() ==> match a.nodes.v().element(id) {
                    Some(e) => #[trigger] b.nodes.v().element(id) matches Some(f) && f.name == e.name,
                    None => true,
                },
        ensures
            b.shaped(),
            b.unit() >= a.unit(),
    {
        let more = Seq::new(k, |i: int| false);
        lemma_flag_grow(a.opened@, a.stack(), more);
        lemma_flag_grow(a.listed@, elements(a.formatting@), more);
        assert forall|i: int| 0 <= i < b.nodes.at@.len() implies (#[trigger] b.nodes.at@[i]).children@.len()
            <= b.nodes.full@ + b.ops@ by {
            assert(b.nodes.v().at[i] == node_view(b.nodes.at@[i]));
            assert(b.nodes.v().at[i].children.len() == b.nodes.at@[i].children@.len());
        }
        let l = elements(a.formatting@);
        assert forall|j: int| 0 <= j < l.len() implies simple_at(b.nodes.v(), #[trigger] l[j] as nat) by {
            assert(simple_at(a.nodes.v(), l[j] as nat));
            assert(b.nodes.v().element(l[j] as nat) is Some);
        }
    }

    /// What a larger tree adds to what may be spent.
    pub(super) proof fn lemma_credit(a: Bld, b: Bld)
        requires
            a.unit() <= b.unit(),
            a.ops@ == b.ops@,
            a.selects.turns@ == b.selects.turns@,
        ensures
            b.credit() + b.cost@ >= a.credit() + a.cost@,
            a.cost == b.cost && a.priced() ==> b.priced(),
            a.ops@ + a.selects.turns@ >= 1 ==> b.credit() + b.cost@ >= a.credit() + a.cost@ + WORK_C * (b.unit() - a.unit()),
            b.credit() + b.cost@ == a.credit() + a.cost@ + WORK_C * ((a.ops@ + a.selects.turns@) * (b.unit() - a.unit())),
    {
        let (o, t) = (a.ops@ as int, a.selects.turns@ as int);
        let (u, d) = (a.unit() as int, b.unit() - a.unit());
        assert((o + t) * (u + d) == (o + t) * u + (o + t) * d) by (nonlinear_arith);
        assert((o + t) * d >= 0) by (nonlinear_arith)
            requires
                o + t >= 0,
                d >= 0,
        ;
        if o + t >= 1 {
            assert((o + t) * d >= d) by (nonlinear_arith)
                requires
                    o + t >= 1,
                    d >= 0,
            ;
        }
    }

    /// Nodes were added at the end, and nothing else about elements changed.
    pub(super) proof fn lemma_grown(a: Bld, b: Bld, k: nat)
        requires
            a.shaped(),
            b == (Bld {
                nodes: b.nodes,
                opened: b.opened,
                listed: b.listed,
                markers: b.markers,
                selects: b.selects,
                ..a
            }),
            b.nodes.inv(),
            b.selects.inv(b.nodes.at@.len()),
            b.selects.turns == a.selects.turns,
            marked(b.nodes.v(), b.markers@),
            brief(b.nodes.v(), b.ops@),
            b.opened@.len() <= usize::MAX,
            b.listed@.len() <= usize::MAX,
            1 <= k <= 2,
            b.nodes.at@.len() == a.nodes.at@.len() + k,
            b.nodes.full@ >= a.nodes.full@ + 1,
            b.opened@ == a.opened@ + Seq::new(k, |i: int| false),
            b.listed@ == a.listed@ + Seq::new(k, |i: int| false),
            forall|i: int|
                0 <= i < a.nodes.at@.len() ==> #[trigger] b.nodes.v().at[i] == a.nodes.v().at[i],
            forall|i: int|
                a.nodes.at@.len() <= i < b.nodes.at@.len() ==> (#[trigger] b.nodes.v().at[i]).children.len() == 0
                    && b.nodes.v().at[i].parent is None && (b.nodes.v().at[i].data matches NodeData::Element(e) ==> (
                e.content matches Some(c) ==> c < b.nodes.at@.len())),
        ensures
            b.shaped(),
            roomy(b),
            a.priced() ==> b.priced(),
            b.credit() >= a.credit(),
            b.credit() == a.credit() + WORK_C * ((a.ops@ + a.selects.turns@) * (b.unit() - a.unit())),
            a.ops@ + a.selects.turns@ >= 1 ==> b.credit() >= a.credit() + WORK_C * (b.unit() - a.unit()),
            b.unit() >= a.unit() + 1,
            b.unit() - a.unit() == b.nodes.full@ - a.nodes.full@,
            grew(a, b),
    {
        lemma_forest_grown(a.nodes.v(), b.nodes.v());
        assert forall|i: int| 0 <= i < b.nodes.at@.len() implies (#[trigger] b.nodes.v().at[i]).children.len() < b.nodes.full@
            + b.ops@ by {
            if i < a.nodes.at@.len() {
                assert(a.nodes.v().at[i] == node_view(a.nodes.at@[i]));
                assert(a.nodes.v().at[i].children.len() == a.nodes.at@[i].children@.len());
                assert(a.nodes.at@[i].children@.len() <= a.nodes.full@ + a.ops@);
            }
        }
        assert forall|i: int| 0 <= i < b.nodes.at@.len() implies (#[trigger] b.nodes.at@[i]).children@.len()
            < b.nodes.full@ + b.ops@ by {
            assert(b.nodes.v().at[i] == node_view(b.nodes.at@[i]));
            assert(b.nodes.v().at[i].children.len() == b.nodes.at@[i].children@.len());
        }
        assert forall|x: nat| x < a.nodes.at@.len() implies #[trigger] b.nodes.v().element(x) == a.nodes.v().element(x) by {
            assert(b.nodes.v().at[x as int] == a.nodes.v().at[x as int]);
        }
        Bld::lemma_tree(a, b, k);
        Bld::lemma_credit(a, b);
    }

    /// A new node that is not an element. `marker` is for a marker that a template can look for.
    #[allow(unused_variables)]
    pub(super) fn new_node(&mut self, data: NodeDataX, marker: Option<MarkerX>) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            match marker {
                Some(x) => name_in(data_view(data)) == Some(x.name@) && x.id as nat == old(self).nodes.at@.len()
                    && x.name@.len() < data_size(data_view(data)),
                None => name_in(data_view(data)) is None,
            },
            !(data_view(data) is Element),
            data_view(data) matches NodeData::ProcessingInstruction { data, .. } ==> data.len() <= old(self).ops@,
        ensures
            done(*old(self), *final(self), Builder { nodes: old(self).v().nodes.create(data_view(data)), ..old(self).v() }, 0),
            treed(*old(self), *final(self)),
            old(self).ops@ + old(self).selects.turns@ >= 1 ==> final(self).credit() >= old(self).credit() + WORK_C * data_size(
                data_view(data),
            ),
            final(self).selects.turns == old(self).selects.turns,
            final(self).credit() == old(self).credit() + WORK_C * ((old(self).ops@ + old(self).selects.turns@) * data_size(
                data_view(data),
            )),
            final(self).nodes.at@.len() == old(self).nodes.at@.len() + 1,
            roomy(*final(self)),
            final(self).unit() == old(self).unit() + data_size(data_view(data)),
            final(self).ops == old(self).ops,
            c@ <= data_size(data_view(data)) + 9,
    {
        proof {
            lemma_marked_new(self.nodes.v(), data_view(data), self.markers@, marker);
        }
        let ghost n = self.nodes.at@.len();
        let ghost d = data_view(data);
        let c = self.nodes.create(data);
        assert(self.selects.inv(n));
        let Ghost(f) = self.flag_new(1, false);
        if let Some(x) = marker {
            self.markers.push(x);
        }
        proof {
            let (a, b) = (old(self).nodes.v(), self.nodes.v());
            assert forall|i: nat| #[trigger] instruction_at(b, i) <= self.ops@ by {
                assert(instruction_at(a, i) <= self.ops@);
                if i < a.at.len() {
                    assert(b.at[i as int] == a.at[i as int]);
                } else if i == a.at.len() {
                    assert(b.at[i as int].data == d);
                }
            }
            Bld::lemma_grown(*old(self), *self, 1);
        }
        Ghost(c@ + f + 3)
    }

    /// A new element, without its errors. `selected` says that it is an `option` that starts selected.
    pub(super) fn new_element_node(&mut self, x: ElementX, template: bool, selected: bool) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            template ==> x.content is None,
            x.content matches Some(c) ==> c < old(self).nodes.at@.len(),
        ensures
            final(self).v() == ({
                let v = old(self).v();
                let id = v.nodes.at.len();
                let e = Element {
                    content: if template {
                        Some(id + 1)
                    } else {
                        id_view(x.content)
                    },
                    ..element_view(x)
                };
                let n = v.nodes.create(NodeData::Element(e));
                Builder {
                    nodes: if template {
                        n.create(NodeData::Fragment { host: id })
                    } else {
                        n
                    },
                    selects: if selected {
                        Selects { selected: v.selects.selected.insert(id), ..v.selects }
                    } else {
                        v.selects
                    },
                    ..v
                }
            }),
            treed(*old(self), *final(self)),
            roomy(*final(self)),
            old(self).ops@ + old(self).selects.turns@ >= 1 ==> final(self).credit() >= old(self).credit() + WORK_C * element_size(
                x.name@,
                attributes_view(x.attributes@),
            ),
            final(self).unit() >= old(self).unit() + element_size(x.name@, attributes_view(x.attributes@)),
            final(self).unit() - old(self).unit() == final(self).v().nodes.size - old(self).v().nodes.size,
            final(self).v().nodes.at.len() > old(self).v().nodes.at.len(),
            final(self).selects.turns == old(self).selects.turns,
            c@ <= element_size(x.name@, attributes_view(x.attributes@)) + 14,
    {
        let ghost v = self.nodes.v();
        let ghost id = v.at.len();
        let ghost e = Element {
            content: if template {
                Some(id + 1)
            } else {
                id_view(x.content)
            },
            ..element_view(x)
        };
        let ghost ops = self.ops@;
        let ghost n = self.nodes.at@.len();
        let k = if template {
            2
        } else {
            1
        };
        let Ghost(c) = if template {
            self.nodes.create_template(x)
        } else {
            self.nodes.create(NodeDataX::Element(x))
        };
        assert(self.selects.inv(n));
        let Ghost(f) = self.flag_new(k, selected);
        proof {
            let d = NodeData::Element(e);
            let f = NodeData::Fragment { host: id };
            assert(self.nodes.v() == if template {
                v.create(d).create(f)
            } else {
                v.create(d)
            });
            lemma_marked_new(v, d, self.markers@, None);
            lemma_marked_new(v.create(d), f, self.markers@, None);
            assert forall|i: nat| #[trigger] instruction_at(self.nodes.v(), i) <= ops by {
                assert(instruction_at(v, i) <= ops);
                if i < id {
                    assert(self.nodes.v().at[i as int] == v.at[i as int]);
                }
            }
            lemma_create_sized(v, d);
            Bld::lemma_grown(*old(self), *self, k as nat);
        }
        Ghost(c + f + 1)
    }

    /// An error, without counting its step.
    fn note(&mut self, b: bool, kind: Kind)
        requires
            old(self).apart(),
        ensures
            done(*old(self), *final(self), old(self).v().error_if(b, kind), 0),
            *final(self) == (Bld { errors: final(self).errors, ..*old(self) }),
    {
        if b {
            self.errors.push(TreeError { place: Place::Mode(self.mode), kind });
        }
    }

    /// The spec's `create_element`.
    #[allow(clippy::match_like_matches_macro)]
    pub(super) fn new_element(&mut self, namespace: Namespace, name: Vec<u32>, attributes: Vec<NodeAttributeX>) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
        ensures
            done(*old(self), *final(self), old(self).v().create_element(namespace, name@, attributes_view(attributes@)), 0),
            roomy(*final(self)),
            grew(*old(self), *final(self)),
            final(self).unit() >= old(self).unit() + element_size(name@, attributes_view(attributes@)),
            final(self).v().nodes.at.len() > old(self).v().nodes.at.len(),
            final(self).open == old(self).open,
            final(self).formatting == old(self).formatting,
            final(self).ops == old(self).ops,
            c@ <= 12 * element_size(name@, attributes_view(attributes@)) + 60,
    {
        let ghost v = self.v();
        let ghost a = attributes_view(attributes@);
        let ghost e = new_element(self.v(), namespace, name@, a);
        let (t, Ghost(c0)) = is(&name, "template");
        let (o, Ghost(c4)) = is(&name, "option");
        proof {
            reveal_strlit("template");
            reveal_strlit("option");
            lemma_one_name("option", name@);
        }
        let html = match namespace {
            Namespace::Html => true,
            _ => false,
        };
        let template = t && html;
        let (selected, Ghost(c5)) = if o && html {
            starts_selected(&attributes)
        } else {
            (false, Ghost(0))
        };
        let x = ElementX { namespace, name, attributes, content: None };
        proof {
            lemma_wrong_same(e, element_view(x), a.len(), false);
            lemma_wrong_same(e, element_view(x), a.len(), true);
        }
        let (w1, Ghost(c1)) = is_wrong_namespace(&x, false);
        let (w2, Ghost(c2)) = is_wrong_namespace(&x, true);
        let Ghost(c3) = self.new_element_node(x, template, selected);
        assert(self.v().selects == v.selects.created(e, v.nodes.at.len()));
        self.note(w1, Kind::WrongNamespace);
        self.note(w2, Kind::WrongNamespace);
        Ghost(c0 + c1 + c2 + c3 + c4 + c5 + 2)
    }

    /// Which children the nodes have after `insert` or `remove`.
    pub(super) proof fn lemma_moved(a: Bld, b: Bld)
        requires
            a.shaped(),
            b.nodes.inv(),
            forest(b.nodes.v()),
            b == (Bld { nodes: b.nodes, ..a }),
            b.nodes.at@.len() == a.nodes.at@.len(),
            b.nodes.full@ == a.nodes.full@,
            forall|i: int|
                0 <= i < a.nodes.at@.len() ==> {
                    &&& (#[trigger] b.nodes.v().at[i]).children.len() <= b.nodes.full@ + b.ops@
                    &&& b.nodes.v().at[i].data == a.nodes.v().at[i].data
                },
        ensures
            b.shaped(),
            a.priced() ==> b.priced(),
            b.credit() == a.credit(),
            b.unit() == a.unit(),
            grew(a, b),
    {
        let (n, m) = (a.nodes.v(), b.nodes.v());
        assert forall|i: nat| #[trigger] name_at(m, i) == name_at(n, i) by {
            if i < n.at.len() {
                assert(m.at[i as int].data == n.at[i as int].data);
            }
        }
        lemma_marked_same(n, m, a.markers@);
        assert forall|i: nat| #[trigger] instruction_at(m, i) <= b.ops@ by {
            assert(instruction_at(n, i) <= a.ops@);
            if i < n.at.len() {
                assert(m.at[i as int].data == n.at[i as int].data);
            }
        }
        assert forall|x: nat| #[trigger] m.element(x) == n.element(x) by {
            if x < n.at.len() {
                assert(m.at[x as int].data == n.at[x as int].data);
            }
        }
        assert(a.opened@ =~= a.opened@ + Seq::new(0, |i: int| false));
        assert(a.listed@ =~= a.listed@ + Seq::new(0, |i: int| false));
        assert(a.opened.len() <= usize::MAX && a.listed.len() <= usize::MAX);
        Bld::lemma_tree(a, b, 0);
    }

    /// Puts the node `id`, which has no parent, at `l`.
    pub(super) fn link(&mut self, id: usize, l: LocationX) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            roomy(*old(self)),
            id < old(self).nodes.at@.len(),
            l.parent < old(self).nodes.at@.len(),
            old(self).nodes.v().parent(id as nat) is None,
            !(old(self).nodes.v().at[id as int].data is Fragment),
            !inside(old(self).nodes.v(), l.parent as nat, id as nat),
        ensures
            done(
                *old(self),
                *final(self),
                Builder { nodes: old(self).v().nodes.insert(id as nat, location_view(l)), ..old(self).v() },
                0,
            ),
            *final(self) == (Bld { nodes: final(self).nodes, ..*old(self) }),
            treed(*old(self), *final(self)),
            final(self).unit() == old(self).unit(),
            final(self).credit() == old(self).credit(),
            final(self).nodes.at@.len() == old(self).nodes.at@.len(),
            c@ <= 2 * old(self).unit() + 3,
            l.before is None ==> c@ <= 2,
    {
        let ghost v = self.nodes.v();
        proof {
            self.lemma_unit();
            lemma_insert_sized(v, id as nat, location_view(l));
            lemma_forest_insert(v, id as nat, location_view(l));
            assert forall|i: int| 0 <= i < v.at.len() implies {
                &&& (#[trigger] v.insert(id as nat, location_view(l)).at[i]).children.len() <= self.nodes.full@ + self.ops@
                &&& v.insert(id as nat, location_view(l)).at[i].data == v.at[i].data
            } by {
                assert(v.at[i] == node_view(self.nodes.at@[i]));
                assert(v.at[i].children.len() == self.nodes.at@[i].children@.len());
                lemma_place_in(v.children(l.parent as nat), id_view(l.before));
            }
        }
        let c = self.nodes.insert(id, l);
        proof {
            assert(v.children(l.parent as nat).len() + 1 <= old(self).unit());
            Bld::lemma_moved(*old(self), *self);
        }
        c
    }

    /// "The appropriate place for inserting a node", with a target.
    #[allow(clippy::len_zero)]
    pub(super) fn find_place(&self, target: usize) -> (r: (Option<LocationX>, Ghost<nat>))
        requires
            self.inv(),
        ensures
            match r.0 {
                Some(l) => self.v().place_for(target as nat) == Some(location_view(l)),
                None => self.v().place_for(target as nat) is None,
            },
            r.1@ <= 2002 * self.unit() + 8000,
            simple_at(self.v().nodes, target as nat) ==> r.1@ <= 4000 && r.0 == Some(
                LocationX { parent: target, before: None },
            ),
    {
        proof {
            self.lemma_unit();
        }
        if self.foster_parenting {
            let (b, Ghost(c)) = self.nodes.is_html(target, &Set::Words(words!["table", "tbody", "tfoot", "thead", "tr"]));
            proof {
                lemma_simple(self.v().nodes, target as nat);
            }
            if b {
                let (i, Ghost(d)) = self.find_open(&Set::Words(words!["template", "table"]));
                return match i {
                    None => if self.open.len() > 0 {
                        (Some(LocationX { parent: self.open[0], before: None }), Ghost(c + d))
                    } else {
                        (None, Ghost(c + d))
                    },
                    Some(i) => {
                        let last = self.open[i];
                        let (t, Ghost(e)) = self.nodes.is_html(last, &Set::Words(words!["template"]));
                        let (r, Ghost(f)) = if t {
                            self.inside_of(last, None)
                        } else {
                            match self.nodes.parent(last) {
                                Some(p) => self.inside_of(p, Some(last)),
                                None => if i > 0 {
                                    self.inside_of(self.open[i - 1], None)
                                } else {
                                    (None, Ghost(0))
                                },
                            }
                        };
                        (r, Ghost(c + d + e + f))
                    },
                };
            }
            let (r, Ghost(d)) = self.inside_of(target, None);
            (r, Ghost(c + d))
        } else {
            self.inside_of(target, None)
        }
    }

    fn inside_of(&self, target: usize, before: Option<usize>) -> (r: (Option<LocationX>, Ghost<nat>))
        ensures
            match r.0 {
                Some(l) => self.v().inside_of(target as nat, id_view(before)) == Some(location_view(l)),
                None => self.v().inside_of(target as nat, id_view(before)) is None,
            },
            r.1@ <= 2001 + self.patches@.len(),
            simple_at(self.v().nodes, target as nat) ==> r.1@ <= 2000,
            simple_at(self.v().nodes, target as nat) ==> r.0 == Some(LocationX { parent: target, before }),
    {
        proof {
            lemma_simple(self.v().nodes, target as nat);
        }
        let (b, c) = self.nodes.is_html(target, &Set::Words(words!["template"]));
        if b {
            let (k, Ghost(d)) = self.find_patch(target);
            let c = Ghost(c@ + d);
            if let Some(k) = k {
                let p = self.patches[k];
                let before = match p.end {
                    None => None,
                    Some(end) => match self.nodes.parent(end) {
                        Some(q) => if q == p.target {
                            Some(end)
                        } else {
                            None
                        },
                        None => None,
                    },
                };
                return (Some(LocationX { parent: p.target, before }), c);
            }
            match self.nodes.element(target) {
                Some(ElementX { content: Some(x), .. }) => (Some(LocationX { parent: *x, before: None }), c),
                _ => (None, c),
            }
        } else {
            (Some(LocationX { parent: target, before }), c)
        }
    }

    /// The place is at a node.
    pub(super) proof fn lemma_place(self, target: nat)
        requires
            self.shaped(),
            self.aside@.len() == 0,
            target < self.nodes.at@.len(),
        ensures
            self.v().place_for(target) matches Some(l) ==> l.parent < self.nodes.at@.len(),
    {
        let (v, n) = (self.v(), self.nodes.v());
        assert forall|i: int| 0 <= i < v.open.len() implies #[trigger] v.open[i] < n.at.len() by {
            assert(self.open@[i] < self.opened@.len());
        }
        assert forall|t: nat, b: Option<nat>| t < n.at.len() implies (#[trigger] v.inside_of(t, b) matches Some(l) ==> l.parent
            < n.at.len()) by {
            lemma_family(n, t);
            lemma_patch_target(self, t);
        }
        if let Some(i) = v.last_open(v.open.len(), names(seq!["template", "table"])) {
            lemma_last_open_at(v, v.open.len(), names(seq!["template", "table"]));
            let last = v.open[i as int];
            lemma_family(n, last);
        }
    }

    /// The same, where the current node is.
    #[allow(clippy::len_zero)]
    pub(super) fn find_here(&self) -> (r: (Option<LocationX>, Ghost<nat>))
        requires
            self.inv(),
        ensures
            match r.0 {
                Some(l) => self.v().place() == Some(location_view(l)),
                None => self.v().place() is None,
            },
            r.1@ <= 2002 * self.unit() + 8000,
            forall|name: Seq<u32>| near(*self, name) ==> r.1@ <= 4000 && r.0 == Some(
                LocationX { parent: self.open@.last(), before: None },
            ),
    {
        if self.open.len() > 0 {
            self.find_place(self.open[self.open.len() - 1])
        } else {
            (None, Ghost(0))
        }
    }

    /// The spec's `insert_element`, for a new element.
    pub(super) fn link_element(&mut self, id: usize, l: Option<LocationX>) -> (c: Ghost<nat>)
        requires
            old(self).inv(),
            roomy(*old(self)),
            old(self).nodes.v().element(id as nat) is Some,
            old(self).nodes.v().parent(id as nat) is None,
            old(self).nodes.v().children(id as nat).len() == 0,
            l matches Some(l) ==> l.parent < old(self).nodes.at@.len() && l.parent != id,
        ensures
            did(
                *old(self),
                *final(self),
                old(self).v().insert_element(
                    id as nat,
                    match l {
                        Some(l) => Some(location_view(l)),
                        None => None,
                    },
                ),
                0,
            ),
            treed(Bld { broken: final(self).broken, ..*old(self) }, *final(self)),
            c@ <= 30_000 * old(self).unit() + 3000,
            l matches Some(l) && l.before is None && simple_at(old(self).v().nodes, l.parent as nat) && simple_at(
                old(self).v().nodes,
                id as nat,
            ) ==> c@ <= 2010,
    {
        let l = match l {
            None => {
                self.fail();
                return Ghost(1);
            },
            Some(l) => l,
        };
        proof {
            self.lemma_unit();
            lemma_simple(self.v().nodes, id as nat);
            assert(self.v().nodes.children(l.parent as nat).len() + 1 <= self.unit());
            lemma_leaf(self.nodes.v(), l.parent as nat, id as nat, self.nodes.v().at.len());
        }
        let (b, Ghost(c)) = self.nodes.full_document(l.parent);
        if b {
            return Ghost(c);
        }
        let Ghost(f) = self.insert_node(id, l);
        Ghost(c + f)
    }

    /// The spec's `insert`, without counting its steps.
    pub(super) fn insert_new(&mut self, namespace: Namespace, name: Vec<u32>, attributes: Vec<NodeAttributeX>) -> (c: Ghost<nat>)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().insert(namespace, name@, attributes_view(attributes@)), 0),
            final(self).unit() >= old(self).unit() + element_size(name@, attributes_view(attributes@)),
            final(self).formatting == old(self).formatting,
            final(self).ops == old(self).ops,
            final(self).open@ == old(self).open@.push(old(self).nodes.at@.len() as usize),
            final(self).nodes.v().element(old(self).nodes.at@.len()) == Some(
                new_element(old(self).v(), namespace, name@, attributes_view(attributes@)),
            ),
            old(self).nodes.at@.len() <= usize::MAX,
            simple(name@) ==> near(*final(self), name@),
            c@ <= 12 * element_size(name@, attributes_view(attributes@)) + if near(*old(self), name@) {
                7000
            } else {
                33_000 * final(self).unit() + 12000
            },
    {
        let ghost v = self.v();
        let ghost n = name@;
        let ghost a = attributes_view(attributes@);
        let id = self.nodes.at.len();
        let (l, Ghost(c)) = self.find_here();
        let Ghost(d) = self.new_element(namespace, name, attributes);
        let ghost w = *self;
        proof {
            let e = new_element(v, namespace, n, a);
            assert(w.v().nodes.element(id as nat) == Some(e));
            if near(*old(self), n) {
                let p = old(self).open@.last() as nat;
                assert(w.v().nodes.at[p as int] == v.nodes.at[p as int]);
            }
        }
        proof {
            let p = old(self).open@;
            if p.len() > 0 {
                assert(p.last() < old(self).opened@.len());
                old(self).lemma_place(p.last() as nat);
            }
        }
        let Ghost(e) = self.link_element(id, l);
        proof {
            old(self).lemma_fresh();
        }
        self.push(id);
        Ghost(c + d + e)
    }

    /// A new node is neither open nor on the list.
    pub(super) proof fn lemma_fresh(self)
        requires
            self.shaped(),
        ensures
            !self.v().open.contains(self.v().nodes.at.len()),
            forall|x: usize| x as nat >= self.nodes.at@.len() ==> !(#[trigger] elements(self.formatting@).contains(x)),
    {
        let s = self.v().open;
        let n = self.v().nodes.at.len();
        if s.contains(n) {
            let i = s.index_of(n);
            assert(self.stack()[i] < self.opened@.len());
        }
        assert forall|x: usize| x as nat >= self.nodes.at@.len() implies !(#[trigger] elements(self.formatting@).contains(x)) by {
            let l = elements(self.formatting@);
            if l.contains(x) {
                assert(l[l.index_of(x)] < self.listed@.len());
            }
        }
    }
}

/// `wrong_namespace` does not look at a template's contents.
proof fn lemma_wrong_same(e: Element, f: Element, n: nat, xlink: bool)
    requires
        e.namespace == f.namespace,
        e.attributes == f.attributes,
    ensures
        wrong_namespace(e, n, xlink) == wrong_namespace(f, n, xlink),
    decreases n,
{
    if n > 0 {
        lemma_wrong_same(e, f, (n - 1) as nat, xlink);
    }
}

pub(super) proof fn lemma_place_in(s: Seq<nat>, x: Option<nat>)
    ensures
        place_in(s, x) <= s.len(),
{
    if let Some(c) = x {
        lemma_position_in(s, s.len(), c);
    }
}

pub(super) proof fn lemma_position_in(s: Seq<nat>, n: nat, x: nat)
    requires
        n <= s.len(),
    ensures
        n > 0 ==> position(s, n, x) < n,
        n == 0 ==> position(s, n, x) == 0,
    decreases n,
{
    if n > 0 {
        lemma_position_in(s, (n - 1) as nat, x);
    }
}

/// Nothing is in a node without children but itself.
pub(super) proof fn lemma_leaf(n: Nodes, y: nat, x: nat, f: nat)
    requires
        forest(n),
        n.children(x).len() == 0,
    ensures
        inside_from(n, y, x, f) ==> y == x,
    decreases f,
{
    if let Some(p) = n.parent(y) {
        if f > 0 {
            lemma_leaf(n, p, x, (f - 1) as nat);
        }
        lemma_family(n, y);
    }
}

proof fn lemma_last_open_at(b: Builder, n: nat, set: Seq<Seq<u32>>)
    ensures
        b.last_open(n, set) matches Some(i) ==> i < n && i < b.open.len(),
    decreases n,
{
    if n > 0 && n <= b.open.len() {
        lemma_last_open_at(b, (n - 1) as nat, set);
    }
}

/// What patches the tree has its target there.
proof fn lemma_patch_target(b: Bld, id: nat)
    requires
        b.shaped(),
    ensures
        b.v().patch(id) matches Some(p) ==> p.target < b.nodes.at@.len(),
{
    lemma_patch_in(b.v().patches, b.v().patches.len(), id);
    if let Some(p) = b.v().patch(id) {
        let k = choose|k: int| 0 <= k < b.v().patches.len() && #[trigger] b.v().patches[k] == p;
        assert(b.v().patches[k] == patch_view(b.patches@[k]));
    }
}

proof fn lemma_patch_in(s: Seq<pruvo_html_spec::builder::Patch>, n: nat, id: nat)
    requires
        n <= s.len(),
    ensures
        pruvo_html_spec::builder::patch_of(s, n, id) matches Some(p) ==> exists|k: int| 0 <= k < s.len() && #[trigger] s[k] == p,
    decreases n,
{
    if n > 0 {
        lemma_patch_in(s, (n - 1) as nat, id);
        assert(s[n - 1] == s[n - 1]);
    }
}

/// A simple element is none of these.
pub(super) proof fn lemma_simple(n: Nodes, id: nat)
    ensures
        simple_at(n, id) ==> {
            &&& !n.is_html(id, names(seq!["table", "tbody", "tfoot", "thead", "tr"]))
            &&& !n.is_html(id, names(seq!["template"]))
            &&& !n.is_html(id, names(seq!["option", "selectedcontent"]))
        },
{
    let all = seq!["table", "tbody", "tfoot", "thead", "tr", "template", "selectedcontent", "option", "select"];
    let a = names(all);
    let (x, y, z) = (
        names(seq!["table", "tbody", "tfoot", "thead", "tr"]),
        names(seq!["template"]),
        names(seq!["option", "selectedcontent"]),
    );
    if let Some(e) = n.element(id) {
        if x.contains(e.name) {
            let i = x.index_of(e.name);
            assert(a[i] == x[i]);
        }
        if y.contains(e.name) {
            assert(a[5] == y[0]);
        }
        if z.contains(e.name) {
            let i = z.index_of(e.name);
            assert(a[7] == z[0] && a[6] == z[1]);
        }
    }
}

/// `remove` changes no data, and no node has more children after it.
pub(super) proof fn lemma_removed(n: Nodes, id: nat)
    ensures
        n.remove(id).at.len() == n.at.len(),
        forall|i: int|
            0 <= i < n.at.len() ==> {
                &&& (#[trigger] n.remove(id).at[i]).children.len() <= n.at[i].children.len()
                &&& n.remove(id).at[i].data == n.at[i].data
            },
{
    if let Some(p) = n.parent(id) {
        let s = n.children(p);
        lemma_position_in(s, s.len(), id);
    }
}

} // verus!
