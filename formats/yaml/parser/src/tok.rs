//! What the parser reads before it checks anything: the nodes as a list of tokens, in the order of the text,
//! with their tags as written.

#[cfg(verus_only)]
use crate::after::fits;
#[cfg(verus_only)]
use crate::node::{is_props, props_of};
#[cfg(verus_only)]
use crate::props::uri_end;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use pruvo_yaml_spec::tree::{Entry, Item, Node, Props};
use vstd::prelude::*;

verus! {

/// The suffix of a tag shorthand, as it was written: characters that a tag can have, and whole escapes. The
/// invariant spares every token the proof of that.
pub struct Suffix {
    c: Vec<u32>,
}

impl Suffix {
    #[verifier::type_invariant]
    pub closed spec fn inv(&self) -> bool {
        uri_end(true, self.c@, 0) == self.c@.len()
    }

    pub closed spec fn view(&self) -> Seq<u32> {
        self.c@
    }

    pub fn new(c: Vec<u32>) -> (r: Suffix)
        requires
            uri_end(true, c@, 0) == c@.len(),
        ensures
            r@ == c@,
    {
        Suffix { c }
    }

    pub fn chars(&self) -> (r: &Vec<u32>)
        ensures
            r@ == self@,
            uri_end(true, r@, 0) == r@.len(),
    {
        proof {
            use_type_invariant(self);
        }
        &self.c
    }
}

/// A tag as it is written.
pub enum RawTag {
    NonSpecific,
    Full(Vec<u32>),
    Shorthand { handle: Vec<u32>, suffix: Suffix },
}

pub struct RawProps {
    pub tag: Option<RawTag>,
    pub anchor: Option<Vec<u32>>,
}

pub enum Token {
    /// Nothing: where a mapping would start, if what comes next were its first key.
    Skip,
    Alias(Vec<u32>),
    Scalar { props: RawProps, text: Vec<u32>, plain: bool },
    Open { map: bool, props: RawProps },
    Close,
}

impl RawTag {
    pub open spec fn view(&self) -> Tag {
        match *self {
            RawTag::NonSpecific => Tag::NonSpecific,
            RawTag::Full(c) => Tag::Full(c@),
            RawTag::Shorthand { handle, suffix } => Tag::Shorthand { handle: handle@, suffix: suffix@ },
        }
    }
}

impl RawProps {
    pub open spec fn view(&self) -> Props {
        Props {
            tag: match self.tag {
                Some(t) => Some(t@),
                None => None,
            },
            anchor: match self.anchor {
                Some(a) => Some(a@),
                None => None,
            },
        }
    }

    pub fn none() -> (r: RawProps)
        ensures
            r@ == no_props(),
            props_size(r) == 0,
    {
        RawProps { tag: None, anchor: None }
    }
}

/// What a token stands for.
#[verifier::ext_equal]
pub enum Tok {
    Alias(Seq<u32>),
    Scalar { props: Props, text: Seq<u32>, plain: bool },
    Open { map: bool, props: Props },
    Close,
}

pub open spec fn token_view(x: Token) -> Seq<Tok> {
    match x {
        Token::Skip => Seq::empty(),
        Token::Alias(a) => seq![Tok::Alias(a@)],
        Token::Scalar { props, text, plain } => seq![Tok::Scalar { props: props@, text: text@, plain }],
        Token::Open { map, props } => seq![Tok::Open { map, props: props@ }],
        Token::Close => seq![Tok::Close],
    }
}

/// What a list of them does.
pub open spec fn view(xs: Seq<Token>) -> Seq<Tok>
    decreases xs.len(),
{
    if xs.len() == 0 {
        Seq::empty()
    } else {
        view(xs.drop_last()) + token_view(xs.last())
    }
}

/// The tokens of a node.
pub open spec fn toks(n: Node) -> Seq<Tok>
    decreases n,
{
    match n {
        Node::Alias(a) => seq![Tok::Alias(a)],
        Node::Scalar { props, text, plain } => seq![Tok::Scalar { props, text, plain }],
        Node::Sequence { props, nodes } => seq![Tok::Open { map: false, props }] + toks_all(nodes) + seq![
            Tok::Close,
        ],
        Node::Mapping { props, entries } => seq![Tok::Open { map: true, props }] + toks_entries(entries)
            + seq![Tok::Close],
    }
}

pub open spec fn toks_all(ns: Seq<Node>) -> Seq<Tok>
    decreases ns,
{
    if ns.len() == 0 {
        Seq::empty()
    } else {
        toks(ns[0]) + toks_all(ns.drop_first())
    }
}

pub open spec fn toks_entries(es: Seq<Entry>) -> Seq<Tok>
    decreases es,
{
    if es.len() == 0 {
        Seq::empty()
    } else {
        toks(es[0].key) + toks(es[0].value) + toks_entries(es.drop_first())
    }
}

// --- Sizes ----------------------------------------------------------------------------------------

pub open spec fn tag_size(x: RawTag) -> nat {
    match x {
        RawTag::NonSpecific => 0,
        RawTag::Full(c) => c@.len(),
        RawTag::Shorthand { handle, suffix } => handle@.len() + suffix@.len(),
    }
}

/// The characters in it.
pub open spec fn props_size(x: RawProps) -> nat {
    (match x.tag {
        Some(t) => tag_size(t),
        None => 0,
    }) + (match x.anchor {
        Some(a) => a@.len(),
        None => 0,
    })
}

/// One, and the characters in it.
pub open spec fn token_size(x: Token) -> nat {
    match x {
        Token::Alias(a) => 1 + a@.len(),
        Token::Scalar { props, text, .. } => 1 + props_size(props) + text@.len(),
        Token::Open { props, .. } => 1 + props_size(props),
        _ => 1,
    }
}

pub open spec fn size(xs: Seq<Token>) -> nat
    decreases xs.len(),
{
    if xs.len() == 0 {
        0
    } else {
        size(xs.drop_last()) + token_size(xs.last())
    }
}

pub proof fn lemma_size_push(xs: Seq<Token>, x: Token)
    ensures
        size(xs.push(x)) == size(xs) + token_size(x),
{
    assert(xs.push(x).drop_last() =~= xs);
}

pub proof fn lemma_size_set(xs: Seq<Token>, i: int, x: Token)
    requires
        0 <= i < xs.len(),
    ensures
        size(xs.update(i, x)) + token_size(xs[i]) == size(xs) + token_size(x),
    decreases xs.len(),
{
    let ys = xs.update(i, x);
    if i == xs.len() - 1 {
        assert(ys.drop_last() =~= xs.drop_last());
    } else {
        lemma_size_set(xs.drop_last(), i, x);
        assert(ys.drop_last() =~= xs.drop_last().update(i, x));
    }
}

// --- Lists ----------------------------------------------------------------------------------------

pub proof fn lemma_view_push(xs: Seq<Token>, x: Token)
    ensures
        view(xs.push(x)) == view(xs) + token_view(x),
{
    assert(xs.push(x).drop_last() =~= xs);
}

pub proof fn lemma_view_add(a: Seq<Token>, b: Seq<Token>)
    ensures
        view(a + b) == view(a) + view(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(view(a) + view(b) =~= view(a));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_view_add(a, b.drop_last());
        assert(view(a) + view(b.drop_last()) + token_view(b.last()) =~= view(a) + view(b));
    }
}

/// One token in the place of another.
pub proof fn lemma_view_set(xs: Seq<Token>, i: int, x: Token)
    requires
        0 <= i < xs.len(),
    ensures
        view(xs) == view(xs.take(i)) + token_view(xs[i]) + view(xs.skip(i + 1)),
        view(xs.update(i, x)) == view(xs.take(i)) + token_view(x) + view(xs.skip(i + 1)),
{
    let b = xs.skip(i + 1);
    let a = xs.take(i);
    assert(xs =~= a.push(xs[i]) + b);
    assert(xs.update(i, x) =~= a.push(x) + b);
    lemma_view_add(a.push(xs[i]), b);
    lemma_view_add(a.push(x), b);
    lemma_view_push(a, xs[i]);
    lemma_view_push(a, x);
}

pub proof fn lemma_toks_all_push(ns: Seq<Node>, n: Node)
    ensures
        toks_all(ns.push(n)) == toks_all(ns) + toks(n),
    decreases ns.len(),
{
    let m = ns.push(n);
    if ns.len() == 0 {
        assert(m.drop_first() =~= ns);
        assert(toks_all(m) =~= toks(n));
        assert(toks_all(ns) + toks(n) =~= toks(n));
    } else {
        assert(m.drop_first() =~= ns.drop_first().push(n));
        lemma_toks_all_push(ns.drop_first(), n);
        assert(toks_all(m) =~= toks_all(ns) + toks(n));
    }
}

pub proof fn lemma_toks_entries_push(es: Seq<Entry>, x: Entry)
    ensures
        toks_entries(es.push(x)) == toks_entries(es) + toks(x.key) + toks(x.value),
    decreases es.len(),
{
    let m = es.push(x);
    if es.len() == 0 {
        assert(m.drop_first() =~= es);
        assert(toks_entries(m) =~= toks(x.key) + toks(x.value));
        assert(toks_entries(es) + toks(x.key) + toks(x.value) =~= toks(x.key) + toks(x.value));
    } else {
        assert(m.drop_first() =~= es.drop_first().push(x));
        lemma_toks_entries_push(es.drop_first(), x);
        assert(toks_entries(m) =~= toks_entries(es) + toks(x.key) + toks(x.value));
    }
}

/// The items that a collection was given so far: its nodes, or its keys and values in turn.
#[verifier::ext_equal]
pub enum Got {
    Nodes(Seq<Node>),
    Entries(Seq<Entry>),
}

impl Got {
    pub open spec fn items(self) -> Seq<Item> {
        match self {
            Got::Nodes(ns) => nodes(ns),
            Got::Entries(es) => nodes(keys_and_values(es)),
        }
    }

    pub open spec fn toks(self) -> Seq<Tok> {
        match self {
            Got::Nodes(ns) => toks_all(ns),
            Got::Entries(es) => toks_entries(es),
        }
    }

    /// The collection with no properties.
    pub open spec fn node(self) -> Node {
        match self {
            Got::Nodes(ns) => Node::Sequence { props: no_props(), nodes: ns },
            Got::Entries(es) => Node::Mapping { props: no_props(), entries: es },
        }
    }

    pub open spec fn empty(map: bool) -> Got {
        if map {
            Got::Entries(Seq::empty())
        } else {
            Got::Nodes(Seq::empty())
        }
    }

    pub open spec fn node_push(self, x: Node) -> Got {
        match self {
            Got::Nodes(ns) => Got::Nodes(ns.push(x)),
            Got::Entries(es) => self,
        }
    }

    pub open spec fn entry_push(self, key: Node, value: Node) -> Got {
        match self {
            Got::Nodes(ns) => self,
            Got::Entries(es) => Got::Entries(es.push(Entry { key, value })),
        }
    }
}

pub proof fn lemma_keys_push(es: Seq<Entry>, x: Entry)
    ensures
        keys_and_values(es.push(x)) == keys_and_values(es) + seq![x.key, x.value],
    decreases es.len(),
{
    let m = es.push(x);
    if es.len() == 0 {
        assert(m.drop_first() =~= es);
        assert(keys_and_values(m) =~= seq![x.key, x.value]);
        assert(keys_and_values(es) + seq![x.key, x.value] =~= seq![x.key, x.value]);
    } else {
        assert(m.drop_first() =~= es.drop_first().push(x));
        lemma_keys_push(es.drop_first(), x);
        assert(keys_and_values(m) =~= keys_and_values(es) + seq![x.key, x.value]);
    }
}

pub proof fn lemma_got_node(g: Got, x: Node)
    requires
        g is Nodes,
    ensures
        g.node_push(x).items() == g.items() + seq![Item::Node(x)],
        g.node_push(x).toks() == g.toks() + toks(x),
        g.node_push(x) is Nodes,
{
    let ns = g->Nodes_0;
    lemma_toks_all_push(ns, x);
    assert(nodes(ns.push(x)) =~= nodes(ns) + seq![Item::Node(x)]);
}

pub proof fn lemma_got_entry(g: Got, key: Node, value: Node)
    requires
        g is Entries,
    ensures
        g.entry_push(key, value).items() == g.items() + seq![Item::Node(key), Item::Node(value)],
        g.entry_push(key, value).toks() == g.toks() + toks(key) + toks(value),
        g.entry_push(key, value) is Entries,
{
    let es = g->Entries_0;
    let x = Entry { key, value };
    lemma_toks_entries_push(es, x);
    lemma_keys_push(es, x);
    assert(nodes(keys_and_values(es) + seq![key, value]) =~= nodes(keys_and_values(es)) + seq![
        Item::Node(key),
        Item::Node(value),
    ]);
}

pub proof fn lemma_got_empty(map: bool)
    ensures
        Got::empty(map).items() == Seq::<Item>::empty(),
        Got::empty(map).toks() == Seq::<Tok>::empty(),
        Got::empty(map) is Entries == map,
{
    assert(Got::empty(map).items() =~= Seq::<Item>::empty());
}

/// The tokens of a collection, given properties.
pub proof fn lemma_got_toks(g: Got, p: Props)
    ensures
        toks(with_props(g.node(), p)) == seq![Tok::Open { map: g is Entries, props: p }] + g.toks() + seq![
            Tok::Close,
        ],
{
}

// --- Properties -----------------------------------------------------------------------------------

/// Properties read, and the items they were in the order of the text.
pub struct Own {
    pub props: RawProps,
    pub items: Ghost<Seq<Item>>,
}

impl Own {
    pub open spec fn wf(&self) -> bool {
        &&& is_props(self.items@)
        &&& props_of(self.items@) == self.props@
    }

    pub open spec fn size(&self) -> nat {
        props_size(self.props)
    }

    #[allow(clippy::new_without_default)]
    pub fn new() -> (r: Own)
        ensures
            r.wf(),
            r.items@ == Seq::<Item>::empty(),
            r.size() == 0,
    {
        Own { props: RawProps::none(), items: Ghost(Seq::empty()) }
    }

    pub fn is_empty(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.items@.len() == 0),
    {
        self.props.tag.is_none() && self.props.anchor.is_none()
    }
}

/// One property.
pub enum Prop {
    Tag(RawTag),
    Anchor(Vec<u32>),
}

impl Prop {
    pub open spec fn size(&self) -> nat {
        match *self {
            Prop::Tag(t) => tag_size(t),
            Prop::Anchor(a) => a@.len(),
        }
    }

    pub open spec fn view(&self) -> Item {
        match *self {
            Prop::Tag(t) => Item::Tag(t@),
            Prop::Anchor(a) => Item::Anchor(a@),
        }
    }
}

impl Own {
    pub fn fits(&self, x: &Prop) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == fits(self.items@, x@),
    {
        match x {
            Prop::Tag(_) => self.props.tag.is_none(),
            Prop::Anchor(_) => self.props.anchor.is_none(),
        }
    }

    #[allow(non_shorthand_field_patterns)]
    pub fn push(self, x: Prop) -> (r: Own)
        requires
            self.wf(),
            fits(self.items@, x@),
        ensures
            r.wf(),
            r.items@ == self.items@.push(x@),
            r.size() == self.size() + x.size(),
    {
        let ghost o = self.items@;
        let ghost y = x@;
        proof {
            if o.len() == 0 {
                assert(o.push(y) =~= seq![y]);
            } else {
                assert(o =~= seq![o[0]]);
                assert(o.push(y) =~= seq![o[0], y]);
            }
        }
        let Own { props: RawProps { tag, anchor }, .. } = self;
        match x {
            Prop::Tag(t) => Own { props: RawProps { tag: Some(t), anchor }, items: Ghost(o.push(y)) },
            Prop::Anchor(a) => Own { props: RawProps { tag, anchor: Some(a) }, items: Ghost(o.push(y)) },
        }
    }

    /// Whether `b` has no property of a kind that this has.
    pub fn disjoint(&self, b: &Own) -> (r: bool)
        requires
            self.wf(),
            b.wf(),
        ensures
            r == is_props(self.items@ + b.items@),
    {
        let r = !(self.props.tag.is_some() && b.props.tag.is_some()) && !(self.props.anchor.is_some()
            && b.props.anchor.is_some());
        proof {
            let a = self.items@;
            let c = b.items@;
            assert(a + Seq::<Item>::empty() =~= a);
            assert(Seq::<Item>::empty() + c =~= c);
            if a.len() == 1 && c.len() == 1 {
                assert(a + c =~= seq![a[0], c[0]]);
            }
            if !r {
                assert(a.len() > 0 && c.len() > 0);
                let s = a + c;
                if a.len() == 1 && c.len() == 1 {
                    assert(s[0] == a[0] && s[1] == c[0]);
                } else {
                    assert(s.len() > 2);
                }
            }
        }
        r
    }

    /// The properties of both.
    pub fn join(self, b: Own) -> (r: Own)
        requires
            self.wf(),
            b.wf(),
            is_props(self.items@ + b.items@),
        ensures
            r.wf(),
            r.items@ == self.items@ + b.items@,
            r.size() == self.size() + b.size(),
    {
        let ghost a = self.items@;
        let ghost c = b.items@;
        proof {
            assert(a + Seq::<Item>::empty() =~= a);
            assert(Seq::<Item>::empty() + c =~= c);
            if a.len() == 1 && c.len() == 1 {
                assert(a + c =~= seq![a[0], c[0]]);
            } else {
                assert((a + c).len() <= 2);
            }
        }
        let tag = match self.props.tag {
            Some(t) => Some(t),
            None => b.props.tag,
        };
        let anchor = match self.props.anchor {
            Some(t) => Some(t),
            None => b.props.anchor,
        };
        Own { props: RawProps { tag, anchor }, items: Ghost(a + c) }
    }
}

} // verus!
