//! The operations of the insertion modes that put nodes in the tree or change them.

#[cfg(verus_only)]
use super::insert::{element_size, new_element, roomy};
use super::*;
#[cfg(verus_only)]
use crate::adjust::token_attributes_size;
use crate::marker::find_name;
#[cfg(verus_only)]
use crate::patch::{lemma_marked_same, name_at, name_in};
use crate::result::DoctypeX;
use crate::token::TokX;
use crate::words::word;
#[cfg(verus_only)]
use pruvo_html_spec::body;
#[cfg(verus_only)]
use pruvo_html_spec::builder::{among, attributes_in, bare, has_attribute, same_element};
#[cfg(verus_only)]
use pruvo_html_spec::head::or_empty;
#[cfg(verus_only)]
use pruvo_html_spec::interp::kin::*;
#[cfg(verus_only)]
use pruvo_html_spec::tokenizer::{Attribute, Doctype};
#[cfg(verus_only)]
use pruvo_html_spec::tree::place_in;

verus! {

/// In HTML, the attributes of an element are those of the token.
pub proof fn lemma_html_size(a: Seq<Attribute>)
    ensures
        attributes_size(adjusted(Namespace::Html, a)) == token_attributes_size(a),
    decreases a.len(),
{
    let b = adjusted(Namespace::Html, a);
    if a.len() > 0 {
        assert(b.drop_last() =~= adjusted(Namespace::Html, a.drop_last()));
        lemma_html_size(a.drop_last());
    }
}

/// The nodes that `b` has more than `a`, or that are different there, do not matter for what must hold.
proof fn lemma_reshaped(a: Bld, b: Bld, k: nat)
    requires
        a.shaped(),
        b == (Bld { nodes: b.nodes, opened: b.opened, listed: b.listed, selects: b.selects, ..a }),
        b.nodes.inv(),
        forest(b.nodes.v()),
        b.selects.inv(b.nodes.at@.len()),
        b.selects.turns == a.selects.turns,
        forall|i: nat| #[trigger] instruction_at(b.nodes.v(), i) == instruction_at(a.nodes.v(), i),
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
        forall|i: nat| #[trigger] name_at(b.nodes.v(), i) == name_at(a.nodes.v(), i),
    ensures
        b.shaped(),
        a.priced() ==> b.priced(),
        b.unit() >= a.unit(),
{
    lemma_marked_same(a.nodes.v(), b.nodes.v(), a.markers@);
    assert forall|i: nat| #[trigger] instruction_at(b.nodes.v(), i) <= b.ops@ by {
        assert(instruction_at(a.nodes.v(), i) <= a.ops@);
    }
    Bld::lemma_tree(a, b, k);
    Bld::lemma_credit(a, b);
}

/// Only the nodes are others.
proof fn lemma_nodes_view(a: Bld, b: Bld)
    requires
        b == (Bld { nodes: b.nodes, opened: b.opened, listed: b.listed, selects: b.selects, ..a }),
        b.selects.v() == a.selects.v(),
        b.selects.turns == a.selects.turns,
    ensures
        b.v() == (Builder { nodes: b.nodes.v(), ..a.v() }),
        a.v().nodes == a.nodes.v(),
        b.used() == a.used(),
{
}

/// What an instruction of `k` characters pays for, where the unit is `u`.
proof fn lemma_misc_cost(u: nat, k: nat)
    requires
        u >= 1,
    ensures
        2 * ((k + 1) * u) >= u + k + 1,
        (k + 1) * (k + 1) >= k + 1,
        (k + 1) * (k + 1) >= 1,
{
    assert(2 * ((k + 1) * u) >= u + k + 1) by (nonlinear_arith)
        requires
            u >= 1,
            k >= 0,
    ;
    assert((k + 1) * (k + 1) >= k + 1) by (nonlinear_arith)
        requires
            k >= 0,
    ;
}

/// The tree after a character was put in it.
proof fn lemma_forest_character(n: Nodes, l: Location, c: u32)
    requires
        forest(n),
        l.parent < n.at.len(),
    ensures
        forest(n.insert_character(l, c)),
        forall|i: nat| #[trigger] instruction_at(n.insert_character(l, c), i) == instruction_at(n, i),
{
    let s = n.children(l.parent);
    let i = place_in(s, l.before);
    let r = n.insert_character(l, c);
    if 0 < i <= s.len() && s[i - 1] < n.at.len() && n.at[s[i - 1] as int].data is Text {
        lemma_forest_data(n, r);
    } else {
        let d = NodeData::Text(seq![c]);
        let t = n.create(d);
        lemma_forest_grown(n, t);
        super::insert::lemma_leaf(t, l.parent, n.at.len(), t.at.len());
        lemma_forest_insert(t, n.at.len(), l);
        assert forall|i: nat| #[trigger] instruction_at(r, i) == instruction_at(n, i) by {
            if i < n.at.len() {
                assert(r.at[i as int].data == n.at[i as int].data);
            }
        }
    }
}

proof fn lemma_no_flags(f: Seq<bool>)
    ensures
        f + Seq::new(0, |i: int| false) == f,
{
    assert(f + Seq::new(0, |i: int| false) =~= f);
}

/// The children after a character was put in the tree.
proof fn lemma_character(n: Nodes, l: Location, c: u32, m: nat)
    requires
        forall|i: int| 0 <= i < n.at.len() ==> (#[trigger] n.at[i]).children.len() <= m,
    ensures
        ({
            let r = n.insert_character(l, c);
            &&& n.at.len() <= r.at.len() <= n.at.len() + 1
            &&& forall|i: int| 0 <= i < r.at.len() ==> (#[trigger] r.at[i]).children.len() <= m + 1
            &&& forall|id: nat| id < n.at.len() ==> (n.element(id) is Some ==> #[trigger] r.element(id) == n.element(id))
        }),
{
    let s = n.children(l.parent);
    super::insert::lemma_place_in(s, l.before);
    let t = n.create(NodeData::Text(seq![c]));
    super::insert::lemma_place_in(t.children(l.parent), l.before);
    let i = place_in(s, l.before);
    if 0 < i <= s.len() && s[i - 1] < n.at.len() && n.at[s[i - 1] as int].data is Text {
    } else {
        assert(t.children(l.parent).len() <= m);
        let u = t.insert(n.at.len(), l);
        assert forall|i: int| 0 <= i < u.at.len() implies (#[trigger] u.at[i]).children.len() <= m + 1 by {
            if i < n.at.len() {
                assert(t.at[i] == n.at[i]);
            }
        }
    }
}

/// "Reconstruct" and the adoption agency replace an entry by the element `y`, which is not in the list.
pub(super) proof fn lemma_list_replace(flags: Seq<bool>, s: Seq<EntryX>, i: int, x: usize, y: usize)
    requires
        flagged(flags, elements(s)),
        0 <= i < s.len(),
        s[i] == EntryX::Element(x),
        y < flags.len(),
        !elements(s).contains(y),
    ensures
        x < flags.len(),
        flagged(flags.update(x as int, false).update(y as int, true), elements(s.update(i, EntryX::Element(y)))),
        forall|z: usize| #[trigger] elements(s.update(i, EntryX::Element(y))).contains(z) ==> z == y || elements(s).contains(z),
{
    lemma_list_remove(flags, s, i);
    let r = s.remove(i);
    if elements(r).contains(y) {
        assert(false);
    }
    lemma_list_insert(flags.update(x as int, false), r, i, y);
    assert(r.insert(i, EntryX::Element(y)) =~= s.update(i, EntryX::Element(y)));
}

/// The attribute `a` is one of the attributes `b`.
#[allow(clippy::match_like_matches_macro, clippy::ptr_arg)]
fn is_attribute(b: &Vec<NodeAttributeX>, a: &NodeAttributeX) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == has_attribute(attributes_view(b@), b@.len(), attribute_view(*a)),
        r.1@ <= 3 * attributes_size(attributes_view(b@)) + 1,
{
    let ghost v = attributes_view(b@);
    let ghost x = attribute_view(*a);
    let mut n = b.len();
    let ghost mut cost: nat = 0;
    assert(v.take(n as int) =~= v);
    while n > 0
        invariant
            v == attributes_view(b@),
            x == attribute_view(*a),
            n <= b@.len(),
            has_attribute(v, b@.len(), x) == has_attribute(v, n as nat, x),
            cost + 3 * attributes_size(v.take(n as int)) <= 3 * attributes_size(v),
        decreases n,
    {
        let y = &b[n - 1];
        proof {
            assert(v.take(n as int).drop_last() =~= v.take(n - 1));
            assert(v[n - 1] == attribute_view(*y));
            cost = cost + 1;
        }
        let space = match (a.namespace, y.namespace) {
            (AttributeNamespace::None, AttributeNamespace::None) => true,
            (AttributeNamespace::XLink, AttributeNamespace::XLink) => true,
            (AttributeNamespace::Xml, AttributeNamespace::Xml) => true,
            (AttributeNamespace::Xmlns, AttributeNamespace::Xmlns) => true,
            _ => false,
        };
        if space {
            let (i, Ghost(c)) = crate::chars::same(&y.name, &a.name);
            let (j, Ghost(d)) = if i {
                crate::chars::same(&y.value, &a.value)
            } else {
                (false, Ghost(0))
            };
            proof {
                cost = cost + c + d;
            }
            if i && j {
                return (true, Ghost(cost));
            }
        }
        n -= 1;
    }
    (false, Ghost(cost + 1))
}

/// The spec's `same_element`.
#[allow(clippy::match_like_matches_macro)]
pub(super) fn is_same_element(a: &ElementX, b: &ElementX) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == same_element(element_view(*a), element_view(*b)),
        r.1@ <= 4 * (data_size(NodeData::Element(element_view(*a))) * data_size(NodeData::Element(element_view(*b)))),
{
    let ghost (v, w) = (element_view(*a), element_view(*b));
    let ghost (sa, sb) = (data_size(NodeData::Element(v)) as int, data_size(NodeData::Element(w)) as int);
    let (n, Ghost(c0)) = crate::chars::same(&a.name, &b.name);
    proof {
        assert(c0 <= sa * sb) by (nonlinear_arith)
            requires
                c0 <= sa,
                1 <= sb,
        ;
        assert(1 <= sa * sb) by (nonlinear_arith)
            requires
                1 <= sa,
                1 <= sb,
        ;
    }
    let space = match (a.namespace, b.namespace) {
        (Namespace::Html, Namespace::Html) => true,
        (Namespace::MathMl, Namespace::MathMl) => true,
        (Namespace::Svg, Namespace::Svg) => true,
        _ => false,
    };
    if !n || !space || a.attributes.len() != b.attributes.len() {
        return (false, Ghost(c0));
    }
    let ghost t = 3 * attributes_size(w.attributes) + 2;
    let mut i = a.attributes.len();
    let ghost m = i;
    let ghost mut cost: nat = 0;
    proof {
        assert(0 <= m * t) by (nonlinear_arith)
            requires
                m >= 0,
                t >= 0,
        ;
    }
    while i > 0
        invariant_except_break
            cost <= (m - i) * t,
        invariant
            v == element_view(*a),
            w == element_view(*b),
            i <= m,
            m == a.attributes@.len(),
            t == 3 * attributes_size(w.attributes) + 2,
            attributes_in(v.attributes, m as nat, w.attributes) == attributes_in(v.attributes, i as nat, w.attributes),
        ensures
            attributes_in(v.attributes, m as nat, w.attributes) == (i == 0),
            cost <= m * t,
        decreases i,
    {
        let (y, Ghost(c)) = is_attribute(&b.attributes, &a.attributes[i - 1]);
        proof {
            assert(v.attributes[i - 1] == attribute_view(a.attributes@[i - 1]));
            assert((m - i + 1) * t == (m - i) * t + t) by (nonlinear_arith);
            cost = cost + c + 1;
            assert((m - i + 1) * t <= m * t) by (nonlinear_arith)
                requires
                    i >= 1,
                    t >= 0,
            ;
        }
        if !y {
            break;
        }
        i -= 1;
    }
    proof {
        lemma_attributes_len(v.attributes);
        assert(m * t <= 3 * (sa * sb)) by (nonlinear_arith)
            requires
                m + 1 <= sa,
                0 <= t <= 3 * sb - 1,
        ;
    }
    (i == 0, Ghost(c0 + cost))
}

proof fn lemma_attributes_len(a: Seq<NodeAttribute>)
    ensures
        a.len() <= attributes_size(a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_attributes_len(a.drop_last());
    }
}

/// The empty string for `None`.
fn copy_or_empty(s: &Option<Vec<u32>>) -> (r: (Vec<u32>, Ghost<nat>))
    ensures
        r.0@ == or_empty(crate::result::string_view(*s)),
        r.1@ <= 2 * r.0@.len() + 1,
{
    match s {
        Some(s) => copy(s),
        None => {
            let v: Vec<u32> = Vec::new();
            assert(v@ =~= Seq::empty());
            (v, Ghost(1))
        },
    }
}

/// The new node `id` is a marker that a template can look for, and its name.
#[allow(clippy::manual_map)]
pub(super) fn marker_of(id: usize, d: &NodeDataX) -> (r: (Option<MarkerX>, Ghost<nat>))
    ensures
        match r.0 {
            Some(x) => name_in(data_view(*d)) == Some(x.name@) && x.id == id && x.name@.len() < data_size(data_view(*d)),
            None => name_in(data_view(*d)) is None,
        },
        r.1@ <= match data_view(*d) {
            NodeData::ProcessingInstruction { data, .. } => 200 * ((data.len() + 1) * (data.len() + 1)) + 15,
            _ => 0,
        },
{
    proof {
        reveal_strlit("marker");
        reveal_strlit("start");
    }
    match d {
        NodeDataX::ProcessingInstruction { target, data } => {
            let (a, Ghost(c)) = is(target, "marker");
            let (b, Ghost(e)) = is(target, "start");
            if a || b {
                let (r, Ghost(f)) = find_name(data);
                (match r {
                    Some(name) => Some(MarkerX { id, name }),
                    None => None,
                }, Ghost(c + e + f))
            } else {
                (None, Ghost(c + e))
            }
        },
        _ => (None, Ghost(0)),
    }
}

impl Bld {
    /// Whether the tag name of `tag` is one of `t`.
    pub fn among(&mut self, tag: &TagX, t: &'static [&'static str]) -> (r: bool)
        requires
            old(self).inv(),
            short(t@),
        ensures
            r == among(tag_view(*tag), t@),
            r ==> tag.name@.len() <= 16,
            did(*old(self), *final(self), old(self).v(), 1),
    {
        let (r, Ghost(c)) = crate::words::is_in(&tag.name, t);
        self.pay_flat(Ghost(c), Ghost(0));
        proof {
            if r {
                let i = names(t@).index_of(tag.name@);
                assert(names(t@)[i] == str(t@[i]));
                assert(t@[i]@.len() <= 16);
            }
        }
        r
    }

    /// Whether the tag name of `tag` is the one word in `t`.
    pub fn named(&mut self, tag: &TagX, t: &'static [&'static str]) -> (r: bool)
        requires
            old(self).inv(),
            short(t@),
            t@.len() == 1,
        ensures
            r == (tag.name@ == str(t@[0])),
            r ==> tag.name@.len() <= 16,
            did(*old(self), *final(self), old(self).v(), 1),
    {
        assert(names(t@)[0] == str(t@[0]));
        self.among(tag, t)
    }

    /// The spec's `insert_html`.
    pub fn insert_html(&mut self, tag: &TagX)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().insert_html(tag_view(*tag)), 1),
            final(self).open@ == old(self).open@.push(old(self).nodes.at@.len() as usize),
            old(self).nodes.at@.len() <= usize::MAX,
            final(self).nodes.v().element(old(self).nodes.at@.len()) == Some(
                new_element(old(self).v(), Namespace::Html, tag.name@, adjusted(Namespace::Html, tag_view(*tag).attributes)),
            ),
            final(self).formatting == old(self).formatting,
    {
        let ghost u = self.unit();
        let (name, Ghost(c)) = copy(&tag.name);
        let (attributes, Ghost(d)) = adjust(Namespace::Html, tag);
        proof {
            lemma_html_size(tag_view(*tag).attributes);
        }
        let Ghost(e) = self.insert_new(Namespace::Html, name, attributes);
        self.pay(Ghost(c + d + e), Ghost(1));
    }

    /// The spec's `insert_bare`, for one word.
    pub fn insert_bare(&mut self, t: &'static [&'static str])
        requires
            old(self).inv(),
            short(t@),
            t@.len() == 1,
        ensures
            did(*old(self), *final(self), old(self).v().insert_bare(t@[0]), 1),
    {
        let (name, Ghost(c)) = word(t[0]);
        let attributes: Vec<NodeAttributeX> = Vec::new();
        proof {
            assert(t@[0]@.len() <= 16);
            assert(attributes_view(attributes@) =~= adjusted(Namespace::Html, bare(t@[0]).attributes));
        }
        let Ghost(e) = self.insert_new(Namespace::Html, name, attributes);
        self.pay(Ghost(c + e), Ghost(1));
    }

    pub fn insert_void(&mut self, tag: &TagX)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().insert_void(tag_view(*tag)), 2),
    {
        self.insert_html(tag);
        self.pop();
        self.acknowledge();
    }

    /// The same for the word in `t`, without attributes.
    pub fn insert_void_bare(&mut self, t: &'static [&'static str])
        requires
            old(self).inv(),
            short(t@),
            t@.len() == 1,
        ensures
            did(*old(self), *final(self), old(self).v().insert_void(bare(t@[0])), 2),
    {
        self.insert_bare(t);
        self.pop();
        self.acknowledge();
    }

    /// The spec's `insert_foreign`, where `name` was made from the tag's name in `c` steps.
    #[allow(unused_variables)]
    pub fn insert_foreign(&mut self, ns: Namespace, name: Vec<u32>, tag: &TagX, c: Ghost<nat>)
        requires
            old(self).inv(),
            c@ <= 70 * (tag.name@.len() + 2) + 2 * name@.len(),
        ensures
            did(
                *old(self),
                *final(self),
                old(self).v().insert_foreign(ns, name@, tag_view(*tag)),
                tag_size(tag_view(*tag)) + 2int,
            ),
    {
        let (attributes, Ghost(d)) = adjust(ns, tag);
        let ghost sz = element_size(name@, attributes_view(attributes@));
        let Ghost(e) = self.insert_new(ns, name, attributes);
        proof {
            let k = tag_size(tag_view(*tag));
            let u = self.unit();
            assert(100000 * ((k + 1) * u) >= 100000 * u + 400 * k) by (nonlinear_arith)
                requires
                    u >= 1,
                    k >= 0,
            ;
        }
        self.pay(Ghost(c@ + d + e), Ghost(tag_size(tag_view(*tag)) + 1));
        if tag.self_closing {
            self.pop();
            self.acknowledge();
        }
    }

    pub fn insert_text_element(&mut self, tag: &TagX, s: State)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().insert_text_element(tag_view(*tag), s), 1),
    {
        self.insert_html(tag);
        self.switch_tokenizer(s);
        self.switch_for_now(Mode::Text);
    }

    /// Creates the `html` element, puts it in the document and pushes it. Without a tag, it is bare.
    pub fn insert_in_document(&mut self, tag: Option<&TagX>)
        requires
            old(self).inv(),
        ensures
            did(
                *old(self),
                *final(self),
                ({
                    let id = old(self).v().nodes.at.len();
                    let tag = match tag {
                        Some(t) => tag_view(*t),
                        None => bare("html"),
                    };
                    old(self).v().create_html(tag).insert_element(id, Some(Location { parent: 0, before: None })).push(id)
                }),
                1,
            ),
    {
        let id = self.nodes.at.len();
        let (name, attributes, Ghost(c)) = match tag {
            Some(tag) => {
                let (name, Ghost(c)) = copy(&tag.name);
                let (attributes, Ghost(d)) = adjust(Namespace::Html, tag);
                proof {
                    lemma_html_size(tag_view(*tag).attributes);
                }
                (name, attributes, Ghost(c + d))
            },
            None => {
                let (name, Ghost(c)) = word("html");
                let attributes: Vec<NodeAttributeX> = Vec::new();
                proof {
                    reveal_strlit("html");
                    assert(attributes_view(attributes@) =~= adjusted(Namespace::Html, bare("html").attributes));
                }
                (name, attributes, Ghost(c))
            },
        };
        proof {
            self.lemma_fresh();
        }
        let Ghost(d) = self.new_element(Namespace::Html, name, attributes);
        let ghost w = self.v();
        let l = LocationX { parent: 0, before: None };
        let Ghost(e) = self.link_element(id, Some(l));
        self.push(id);
        self.pay(Ghost(c + d + e), Ghost(1));
    }

    pub fn insert_character(&mut self, c: u32)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().insert_character(c), 1),
    {
        hide(Bld::shaped);
        hide(Bld::priced);
        hide(Bld::v);
        proof {
            self.lemma_here();
        }
        let (l, Ghost(d)) = self.find_here();
        match l {
            None => {
                self.fail();
                self.pay(Ghost(d), Ghost(1));
            },
            Some(l) => {
                let Ghost(e) = self.put_character(l, c);
                self.pay(Ghost(d + e), Ghost(1));
            },
        }
    }

    fn put_character(&mut self, l: LocationX, c: u32) -> (r: Ghost<nat>)
        requires
            old(self).inv(),
            l.parent < old(self).nodes.at@.len(),
        ensures
            did(
                *old(self),
                *final(self),
                Builder { nodes: old(self).v().nodes.insert_character(location_view(l), c), ..old(self).v() },
                0,
            ),
            final(self).unit() >= old(self).unit(),
            r@ <= 3 * old(self).unit() + 13,
    {
        hide(Bld::shaped);
        hide(Bld::priced);
        hide(Bld::v);
        let ghost v = self.nodes.v();
        proof {
            self.lemma_unit();
            self.lemma_forest();
            self.lemma_flags();
            let m = (self.unit() - 1) as nat;
            assert forall|i: int| 0 <= i < v.at.len() implies (#[trigger] v.at[i]).children.len() <= m by {
                assert(v.children(i as nat).len() + 1 <= self.unit());
            }
            lemma_character(v, location_view(l), c, m);
            lemma_insert_character_sized(v, location_view(l), c);
            lemma_forest_character(v, location_view(l), c);
            lemma_no_flags(self.opened@);
            lemma_no_flags(self.listed@);
            assert(v.children(l.parent as nat).len() + 1 <= self.unit());
        }
        let n = self.nodes.at.len();
        let Ghost(e) = self.nodes.insert_character(l, c);
        let ghost mut cost: nat = e + 1;
        if self.nodes.at.len() > n {
            assert(self.selects.inv(n as nat));
            let Ghost(f) = self.flag_new(1, false);
            proof {
                cost = cost + f;
                lemma_reshaped(*old(self), *self, 1);
                lemma_nodes_view(*old(self), *self);
            }
        } else {
            let _ = (self.opened.len(), self.listed.len());
            proof {
                lemma_reshaped(*old(self), *self, 0);
                lemma_nodes_view(*old(self), *self);
            }
        }
        Ghost(cost)
    }

    proof fn lemma_flags(self)
        requires
            self.shaped(),
        ensures
            self.opened@.len() == self.nodes.at@.len(),
            self.listed@.len() == self.nodes.at@.len(),
    {
    }

    /// The new node for a comment or an instruction goes to `l`. Copying it took `c` steps, and finding its place
    /// took `before`.
    #[allow(unused_variables)]
    fn put_misc(&mut self, data: NodeDataX, l: LocationX, k: Ghost<nat>, c: Ghost<nat>, before: Ghost<nat>)
        requires
            old(self).inv(),
            before@ <= 2002 * old(self).unit() + 8000,
            l.parent < old(self).nodes.at@.len(),
            !(data_view(data) is Element),
            !(data_view(data) is Fragment),
            data_view(data) matches NodeData::ProcessingInstruction { data, .. } ==> data.len() <= k@,
            c@ <= 2 * k@ + 2 * data_size(data_view(data)) + 100,
        ensures
            did(
                *old(self),
                *final(self),
                ({
                    let b = old(self).v();
                    let id = b.nodes.at.len();
                    Builder { nodes: b.nodes.create(data_view(data)).insert(id, location_view(l)), ..b }
                }),
                1int + k@,
            ),
    {
        hide(Bld::shaped);
        hide(Bld::priced);
        hide(Bld::v);
        hide(roomy);
        let id = self.next_id();
        let ghost k = k@;
        let ghost u = self.unit();
        let ghost (pu, pk) = ((k + 1) * u, (k + 1) * (k + 1));
        let ghost a = *self;
        proof {
            self.lemma_same_nodes();
            self.lemma_credit_some();
            lemma_misc_cost(u, k);
            if let NodeData::ProcessingInstruction { data, .. } = data_view(data) {
                let m = data.len();
                assert((m + 1) * (m + 1) <= (k + 1) * (k + 1)) by (nonlinear_arith)
                    requires
                        0 <= m <= k,
                ;
            }
        }
        let (marker, n) = marker_of(id, &data);
        // One operation for each character of an instruction, whose name was read.
        self.pay(before, Ghost(k + 1));
        assert(self.credit() >= 100_000 * (pu + pk) - before@);
        self.spend(n);
        let ghost b = *self;
        let Ghost(d) = self.new_node(data, marker);
        proof {
            self.lemma_same_nodes();
            b.lemma_same_nodes();
            self.lemma_new_leaf(id as nat, l.parent as nat);
        }
        let ghost w = *self;
        let Ghost(e) = self.link(id, l);
        proof {
            w.lemma_same_nodes();
        }
        self.spend(Ghost(c@ + d + e));
    }

    pub(super) proof fn lemma_credit_some(self)
        requires
            self.apart(),
        ensures
            self.credit() >= 0,
            self.unit() >= 1,
    {
    }

    /// The spec's `insert_misc`.
    fn insert_misc_at(&mut self, t: &TokX, l: Option<LocationX>, before: Ghost<nat>)
        requires
            old(self).inv(),
            before@ <= 2002 * old(self).unit() + 8000,
            l matches Some(l) ==> l.parent < old(self).nodes.at@.len(),
        ensures
            did(
                *old(self),
                *final(self),
                old(self).v().insert_misc(
                    t.v(),
                    match l {
                        Some(l) => Some(location_view(l)),
                        None => None,
                    },
                ),
                1int + token_size(t.v()),
            ),
    {
        hide(Bld::shaped);
        hide(Bld::priced);
        hide(Bld::v);
        match (t, l) {
            (TokX::Comment(s), Some(l)) => {
                let (s, c) = copy(s);
                self.put_misc(NodeDataX::Comment(s), l, Ghost(token_size(t.v())), c, before);
            },
            (TokX::ProcessingInstruction { target, data }, Some(l)) => {
                let (target, Ghost(c)) = copy(target);
                let (data, Ghost(d)) = copy(data);
                self.put_misc(
                    NodeDataX::ProcessingInstruction { target, data },
                    l,
                    Ghost(token_size(t.v())),
                    Ghost(c + d),
                    before,
                );
            },
            _ => {
                self.fail();
                self.pay(before, Ghost(1));
            },
        }
    }

    pub fn insert_misc_here(&mut self, t: &TokX)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().insert_misc_here(t.v()), 1int + token_size(t.v())),
    {
        proof {
            self.lemma_here();
        }
        let (l, c) = self.find_here();
        self.insert_misc_at(t, l, c);
    }

    /// `insert_misc` as the last child of the node `id`.
    pub fn insert_misc_in(&mut self, t: &TokX, id: usize)
        requires
            old(self).inv(),
            id == 0 || id < old(self).v().nodes.at.len(),
        ensures
            did(
                *old(self),
                *final(self),
                old(self).v().insert_misc(t.v(), Some(Location { parent: id as nat, before: None })),
                1int + token_size(t.v()),
            ),
    {
        proof {
            self.lemma_forest();
        }
        self.insert_misc_at(t, Some(LocationX { parent: id, before: None }), Ghost(0));
    }

    /// Puts a DOCTYPE in the document, unless it has one or an element.
    pub fn insert_doctype(&mut self, d: &DoctypeX)
        requires
            old(self).inv(),
        ensures
            did(
                *old(self),
                *final(self),
                ({
                    let b = old(self).v();
                    let children = b.nodes.children(0);
                    Builder {
                        nodes: if b.nodes.has_element(children, children.len(), true) {
                            b.nodes
                        } else {
                            b.nodes.create(
                                NodeData::Doctype {
                                    name: or_empty(crate::result::string_view(d.name)),
                                    public: or_empty(crate::result::string_view(d.public)),
                                    system: or_empty(crate::result::string_view(d.system)),
                                },
                            ).insert(b.nodes.at.len(), Location { parent: 0, before: None })
                        },
                        ..b
                    }
                }),
                1,
            ),
    {
        proof {
            self.lemma_unit();
            assert(self.nodes.v().children(0).len() + 1 <= self.unit());
        }
        let (b, Ghost(c)) = self.nodes.has_element(0, true);
        if b {
            self.pay(Ghost(c), Ghost(1));
            return;
        }
        let id = self.next_id();
        let (name, Ghost(c1)) = copy_or_empty(&d.name);
        let (public, Ghost(c2)) = copy_or_empty(&d.public);
        let (system, Ghost(c3)) = copy_or_empty(&d.system);
        let Ghost(c4) = self.new_node(NodeDataX::Doctype { name, public, system }, None);
        proof {
            self.lemma_new_leaf(id as nat, 0);
        }
        let Ghost(c5) = self.link(id, LocationX { parent: 0, before: None });
        self.pay(Ghost(c + c1 + c2 + c3 + c4 + c5), Ghost(1));
    }

    /// The spec's `body::add_attributes`.
    pub fn add_attributes(&mut self, id: usize, tag: &TagX)
        requires
            old(self).inv(),
        ensures
            did(
                *old(self),
                *final(self),
                body::add_attributes(old(self).v(), id as nat, tag_view(*tag)),
                tag_size(tag_view(*tag)) as int,
            ),
    {
        let ghost v = self.nodes.v();
        let ghost a = tag_view(*tag).attributes;
        let ghost p = plain(tag.attributes@);
        proof {
            self.lemma_unit();
            lemma_html_size(a);
            assert(adjusted(Namespace::Html, a) =~= p);
            lemma_attributes_len(p);
            lemma_add_attributes_sized(v, id as nat, p, p.len());
            lemma_added(v, id as nat, p, p.len());
            lemma_forest_data(v, v.add_attributes(id as nat, p, p.len()));
            lemma_no_flags(self.opened@);
            lemma_no_flags(self.listed@);
            assert forall|i: int| 0 <= i < v.at.len() implies (#[trigger] v.at[i]).children.len() + 1 <= self.unit() by {
                assert(v.children(i as nat).len() + 1 <= self.unit());
            }
        }
        let Ghost(c) = self.nodes.add_attributes(id, &tag.attributes);
        let _ = (self.opened.len(), self.listed.len());
        proof {
            lemma_reshaped(*old(self), *self, 0);
            let (k, u, z) = (tag_size(tag_view(*tag)), self.unit(), (p.len() + 1) as int);
            assert(z * (self.nodes.full@ + 2) + 2 * k <= 100000 * (k * u)) by (nonlinear_arith)
                requires
                    1 <= z <= k,
                    0 <= self.nodes.full@,
                    self.nodes.full@ + 1 <= u,
            ;
        }
        self.pay(Ghost(c), Ghost(tag_size(tag_view(*tag))));
    }

    /// The node that was made last is in no other, and has nothing in it.
    pub(super) proof fn lemma_new_leaf(self, id: nat, p: nat)
        requires
            self.shaped(),
            id < self.nodes.at@.len(),
            p < self.nodes.at@.len(),
            self.nodes.v().children(id).len() == 0,
            p != id,
        ensures
            !inside(self.nodes.v(), p, id),
    {
        super::insert::lemma_leaf(self.nodes.v(), p, id, self.nodes.v().at.len());
    }

    /// The place for a new node is at a node.
    pub(super) proof fn lemma_here(self)
        requires
            self.inv(),
        ensures
            self.v().place() matches Some(l) ==> l.parent < self.nodes.at@.len(),
    {
        if self.open@.len() > 0 {
            assert(self.open@.last() < self.opened@.len());
            self.lemma_place(self.open@.last() as nat);
        }
    }

    /// Takes the node `id` from its parent, without the steps for what is in it.
    pub(super) fn unlink(&mut self, id: usize) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
        ensures
            done(*old(self), *final(self), Builder { nodes: old(self).v().nodes.remove(id as nat), ..old(self).v() }, 0),
            *final(self) == (Bld { nodes: final(self).nodes, ..*old(self) }),
            treed(*old(self), *final(self)),
            final(self).unit() == old(self).unit(),
            final(self).credit() == old(self).credit(),
            final(self).nodes.v().parent(id as nat) is None,
            final(self).nodes.at@.len() == old(self).nodes.at@.len(),
            c@ <= 2 * old(self).unit() + 2,
            roomy(*old(self)) ==> roomy(*final(self)),
    {
        let ghost v = self.nodes.v();
        proof {
            self.lemma_unit();
            if let Some(p) = v.parent(id as nat) {
                assert(v.children(p).len() + 1 <= self.unit());
            }
            lemma_remove_sized(v, id as nat);
            lemma_forest_remove(v, id as nat);
            super::insert::lemma_removed(v, id as nat);
            assert forall|i: int| 0 <= i < v.at.len() implies (#[trigger] v.at[i]).children.len() + 1 <= self.unit() by {
                assert(v.children(i as nat).len() + 1 <= self.unit());
            }
        }
        let c = self.nodes.remove(id);
        proof {
            Bld::lemma_moved(*old(self), *self);
            if roomy(*old(self)) {
                assert forall|i: int| 0 <= i < self.nodes.at@.len() implies (#[trigger] self.nodes.at@[i]).children@.len()
                    < self.nodes.full@ + self.ops@ by {
                    assert(self.nodes.v().at[i] == node_view(self.nodes.at@[i]));
                    assert(self.nodes.v().at[i].children.len() == self.nodes.at@[i].children@.len());
                    assert(v.at[i] == node_view(old(self).nodes.at@[i]));
                    assert(v.at[i].children.len() == old(self).nodes.at@[i].children@.len());
                }
            }
        }
        c
    }
}

/// Only the attributes of `id` change.
proof fn lemma_added(n: Nodes, id: nat, a: Seq<NodeAttribute>, k: nat)
    requires
        k <= a.len(),
    ensures
        ({
            let r = n.add_attributes(id, a, k);
            &&& r.at.len() == n.at.len()
            &&& forall|i: int| 0 <= i < n.at.len() ==> (#[trigger] r.at[i]).children == n.at[i].children
            &&& forall|i: nat|
                i < n.at.len() ==> match n.element(i) {
                    Some(e) => #[trigger] r.element(i) matches Some(f) && f.name == e.name,
                    None => true,
                }
            &&& forall|i: nat| #[trigger] name_at(r, i) == name_at(n, i)
            &&& forall|i: nat| #[trigger] instruction_at(r, i) == instruction_at(n, i)
            &&& forall|i: int|
                0 <= i < n.at.len() ==> (#[trigger] r.at[i]).parent == n.at[i].parent && akin(n.at[i].data, r.at[i].data)
        }),
    decreases k,
{
    if k > 0 {
        lemma_added(n, id, a, (k - 1) as nat);
        let t = n.add_attributes(id, a, (k - 1) as nat);
        let r = n.add_attributes(id, a, k);
        assert forall|i: int| 0 <= i < n.at.len() implies (#[trigger] r.at[i]).children == n.at[i].children by {
            assert(t.at[i].children == n.at[i].children);
        }
        assert forall|i: nat| #[trigger] name_at(r, i) == name_at(n, i) by {
            assert(name_at(t, i) == name_at(n, i));
        }
        assert forall|i: nat| #[trigger] instruction_at(r, i) == instruction_at(n, i) by {
            assert(instruction_at(t, i) == instruction_at(n, i));
        }
        assert forall|i: int| 0 <= i < n.at.len() implies (#[trigger] r.at[i]).parent == n.at[i].parent && akin(
            n.at[i].data,
            r.at[i].data,
        ) by {
            assert(t.at[i].parent == n.at[i].parent);
        }
        assert forall|i: nat| i < n.at.len() implies match n.element(i) {
            Some(e) => #[trigger] r.element(i) matches Some(f) && f.name == e.name,
            None => true,
        } by {
            assert(n.element(i) matches Some(e) ==> t.element(i) matches Some(f) && f.name == e.name);
        }
    }
}

} // verus!
