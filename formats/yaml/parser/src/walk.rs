//! Loading a document (`pruvo_yaml_spec::load`) as a walk over its tokens, with a stack of the collections that
//! are open.

#[cfg(verus_only)]
use crate::folds::*;
#[cfg(verus_only)]
use crate::tok::{Tok, toks, toks_all, toks_entries};
#[cfg(verus_only)]
use crate::types::own_tag;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use pruvo_yaml_spec::load::Loading;
#[cfg(verus_only)]
use pruvo_yaml_spec::load::*;
use pruvo_yaml_spec::tree::Props;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use pruvo_yaml_spec::value::Value;
#[cfg(verus_only)]
use pruvo_yaml_spec::value::*;
use vstd::prelude::*;

verus! {

// --- Tags -----------------------------------------------------------------------------------------

/// `tags_fit` of one token.
pub open spec fn tok_fits(x: Tok) -> bool {
    match x {
        Tok::Scalar { props, text, plain } => scalar_value_of(props.tag, text, plain) is Some,
        Tok::Open { map, props } => collection_tag(props.tag, own_tag(map)) is Some,
        _ => true,
    }
}

pub open spec fn fits_p() -> spec_fn(Tok) -> bool {
    |x: Tok| tok_fits(x)
}

pub proof fn lemma_tags_fit(n: Node)
    ensures
        tags_fit(n) == every(fits_p(), toks(n)),
    decreases n,
{
    let p = fits_p();
    match n {
        Node::Alias(a) => {
            lemma_every_one(p, Tok::Alias(a));
        },
        Node::Scalar { props, text, plain } => {
            lemma_every_one(p, Tok::Scalar { props, text, plain });
        },
        Node::Sequence { props, nodes } => {
            let o = Tok::Open { map: false, props };
            lemma_all_tags_fit(nodes);
            lemma_every_one(p, o);
            lemma_every_one(p, Tok::Close);
            lemma_every_add(p, seq![o], toks_all(nodes));
            lemma_every_add(p, seq![o] + toks_all(nodes), seq![Tok::Close]);
        },
        Node::Mapping { props, entries } => {
            let o = Tok::Open { map: true, props };
            lemma_entries_tags_fit(entries);
            lemma_every_one(p, o);
            lemma_every_one(p, Tok::Close);
            lemma_every_add(p, seq![o], toks_entries(entries));
            lemma_every_add(p, seq![o] + toks_entries(entries), seq![Tok::Close]);
        },
    }
}

proof fn lemma_all_tags_fit(ns: Seq<Node>)
    ensures
        all_tags_fit(ns) == every(fits_p(), toks_all(ns)),
    decreases ns,
{
    if ns.len() > 0 {
        lemma_tags_fit(ns[0]);
        lemma_all_tags_fit(ns.drop_first());
        lemma_every_add(fits_p(), toks(ns[0]), toks_all(ns.drop_first()));
    }
}

proof fn lemma_entries_tags_fit(es: Seq<Entry>)
    ensures
        entries_tags_fit(es) == every(fits_p(), toks_entries(es)),
    decreases es,
{
    if es.len() > 0 {
        let p = fits_p();
        lemma_tags_fit(es[0].key);
        lemma_tags_fit(es[0].value);
        lemma_entries_tags_fit(es.drop_first());
        lemma_every_add(p, toks(es[0].key), toks(es[0].value));
        lemma_every_add(p, toks(es[0].key) + toks(es[0].value), toks_entries(es.drop_first()));
    }
}

// --- Collections of values ------------------------------------------------------------------------

/// The entries whose keys and values are `vs` in turn.
pub open spec fn pairs_of(vs: Seq<Value>) -> Seq<Pair> {
    Seq::new(vs.len() / 2, |i: int| Pair { key: vs[2 * i], value: vs[2 * i + 1] })
}

/// A collection of `vs`, keys and values alike.
pub open spec fn group(map: bool, tag: Option<Seq<u32>>, vs: Seq<Value>) -> Value {
    if map {
        Value::Mapping { tag, entries: pairs_of(vs) }
    } else {
        Value::Sequence { tag, items: vs }
    }
}

pub open spec fn flat(ps: Seq<Pair>) -> Seq<Value> {
    Seq::new(
        2 * ps.len(),
        |i: int|
            if i % 2 == 0 {
                ps[i / 2].key
            } else {
                ps[i / 2].value
            },
    )
}

pub proof fn lemma_flat(ps: Seq<Pair>)
    ensures
        pairs_of(flat(ps)) == ps,
{
    assert(pairs_of(flat(ps)) =~= ps) by {
        assert forall|i: int| 0 <= i < ps.len() implies pairs_of(flat(ps))[i] == ps[i] by {
            assert(flat(ps)[2 * i] == ps[i].key);
            assert(flat(ps)[2 * i + 1] == ps[i].value);
        }
    }
}

// --- The walk -------------------------------------------------------------------------------------

/// A collection that is being loaded: `at` nodes with an anchor started before it.
#[verifier::ext_equal]
pub struct Group {
    pub map: bool,
    pub props: Props,
    pub at: int,
    pub vs: Seq<Value>,
}

impl Group {
    pub open spec fn value(self) -> Value {
        group(self.map, collection_tag(self.props.tag, own_tag(self.map))->0, self.vs)
    }

    pub open spec fn put(self, v: Value) -> Group {
        Group { vs: self.vs.push(v), ..self }
    }

    pub open spec fn put_all(self, vs: Seq<Value>) -> Group {
        Group { vs: self.vs + vs, ..self }
    }
}

/// The open collections, and what is known.
#[verifier::ext_equal]
pub struct Walk {
    pub open: Seq<Group>,
    pub load: Loading,
}

impl Walk {
    /// The last open collection has one more value.
    pub open spec fn put(self, v: Value, load: Loading) -> Walk {
        Walk { open: self.open.drop_last().push(self.open.last().put(v)), load }
    }

    pub open spec fn put_all(self, vs: Seq<Value>, load: Loading) -> Walk {
        Walk { open: self.open.drop_last().push(self.open.last().put_all(vs)), load }
    }

    /// After the token `x`, or `None` if it is an alias inside the node that it names. A node's tokens also never
    /// end a collection that is not open, or a mapping after a key.
    pub open spec fn step(self, x: Tok) -> Option<Walk> {
        let s = self.load;
        match x {
            Tok::Alias(name) => match s.anchored[latest(s.anchored, name)].value {
                Some(v) => Some(self.put(v, Loading { anchored: s.anchored, copied: s.copied + size(v) })),
                None => None,
            },
            Tok::Scalar { props, text, plain } => {
                let v = scalar_value_of(props.tag, text, plain)->0;
                Some(self.put(v, finished(started(s, props), props, s.anchored.len() as int, v)))
            },
            Tok::Open { map, props } => {
                let g = Group { map, props, at: s.anchored.len() as int, vs: Seq::empty() };
                Some(Walk { open: self.open.push(g), load: started(s, props) })
            },
            Tok::Close => if self.open.len() < 2 || (self.open.last().map && self.open.last().vs.len() % 2 != 0) {
                None
            } else {
                let g = self.open.last();
                let v = g.value();
                Some(Walk { open: self.open.drop_last(), load: s }.put(v, finished(s, g.props, g.at, v)))
            },
        }
    }

    pub open spec fn go(self, s: Seq<Tok>) -> Option<Walk>
        decreases s.len(),
    {
        if s.len() == 0 {
            Some(self)
        } else {
            match self.step(s[0]) {
                Some(w) => w.go(s.drop_first()),
                None => None,
            }
        }
    }
}

/// The tokens of a node put its value, as `load_node` has it.
pub proof fn lemma_walk(n: Node, r: Seq<Tok>, w: Walk)
    requires
        w.open.len() > 0,
    ensures
        w.go(toks(n) + r) == match load_node(n, w.load) {
            Some((v, l)) => w.put(v, l).go(r),
            None => None,
        },
    decreases n,
{
    let s = toks(n) + r;
    match n {
        Node::Alias(_) => {
            assert(s.drop_first() =~= r);
        },
        Node::Scalar { .. } => {
            assert(s.drop_first() =~= r);
        },
        Node::Sequence { props, nodes } => {
            let q = seq![Tok::Close] + r;
            assert(s.drop_first() =~= toks_all(nodes) + q);
            assert(q.drop_first() =~= r);
            let b = w.step(s[0])->0;
            lemma_walk_all(nodes, q, b);
            if let Some((vs, l)) = load_all(nodes, b.load) {
                let c = b.put_all(vs, l);
                assert(b.open.last().vs + vs =~= vs);
                assert(c.open.drop_last() =~= w.open);
                assert(q[0] == Tok::Close);
                assert(own_tag(false) == core_tag(str("seq")));
                let v = c.open.last().value();
                assert(Walk { open: c.open.drop_last(), load: c.load }.put(v, w.load).open == w.put(v, w.load).open);
            }
        },
        Node::Mapping { props, entries } => {
            let q = seq![Tok::Close] + r;
            assert(s.drop_first() =~= toks_entries(entries) + q);
            assert(q.drop_first() =~= r);
            let b = w.step(s[0])->0;
            lemma_walk_entries(entries, q, b);
            if let Some((ps, l)) = load_entries(entries, b.load) {
                let c = b.put_all(flat(ps), l);
                assert(b.open.last().vs + flat(ps) =~= flat(ps));
                lemma_flat(ps);
                assert(c.open.drop_last() =~= w.open);
                assert(q[0] == Tok::Close);
                let v = c.open.last().value();
                assert(Walk { open: c.open.drop_last(), load: c.load }.put(v, w.load).open == w.put(v, w.load).open);
            }
        },
    }
}

proof fn lemma_walk_all(ns: Seq<Node>, r: Seq<Tok>, w: Walk)
    requires
        w.open.len() > 0,
    ensures
        w.go(toks_all(ns) + r) == match load_all(ns, w.load) {
            Some((vs, l)) => w.put_all(vs, l).go(r),
            None => None,
        },
    decreases ns,
{
    if ns.len() > 0 {
        let t = ns.drop_first();
        let q = toks_all(t) + r;
        assert(toks_all(ns) + r =~= toks(ns[0]) + q);
        lemma_walk(ns[0], q, w);
        if let Some((v, l)) = load_node(ns[0], w.load) {
            let x = w.put(v, l);
            lemma_walk_all(t, r, x);
            if let Some((vs, m)) = load_all(t, l) {
                assert(x.open.drop_last() =~= w.open.drop_last());
                assert(x.open.last().vs + vs =~= w.open.last().vs + (seq![v] + vs));
            }
        }
    } else {
        assert(toks_all(ns) + r =~= r);
        assert(w.put_all(Seq::empty(), w.load) =~= w) by {
            assert(w.open.last().vs + Seq::<Value>::empty() =~= w.open.last().vs);
            assert(w.put_all(Seq::empty(), w.load).open =~= w.open);
        }
    }
}

proof fn lemma_walk_entries(es: Seq<Entry>, r: Seq<Tok>, w: Walk)
    requires
        w.open.len() > 0,
    ensures
        w.go(toks_entries(es) + r) == match load_entries(es, w.load) {
            Some((ps, l)) => w.put_all(flat(ps), l).go(r),
            None => None,
        },
    decreases es,
{
    if es.len() > 0 {
        let t = es.drop_first();
        let q = toks_entries(t) + r;
        let e = es[0];
        assert(toks_entries(es) + r =~= toks(e.key) + (toks(e.value) + q));
        lemma_walk(e.key, toks(e.value) + q, w);
        if let Some((k, l)) = load_node(e.key, w.load) {
            let x = w.put(k, l);
            lemma_walk(e.value, q, x);
            if let Some((v, m)) = load_node(e.value, l) {
                let y = x.put(v, m);
                lemma_walk_entries(t, r, y);
                if let Some((ps, z)) = load_entries(t, m) {
                    let all = seq![Pair { key: k, value: v }] + ps;
                    assert(y.open.drop_last() =~= w.open.drop_last());
                    assert(flat(all) =~= seq![k, v] + flat(ps)) by {
                        assert forall|i: int| 0 <= i < 2 * all.len() implies flat(all)[i] == (seq![k, v] + flat(ps))[i] by {
                            if i >= 2 {
                                assert(flat(ps)[i - 2] == flat(all)[i]);
                            }
                        }
                    }
                    assert(y.open.last().vs + flat(ps) =~= w.open.last().vs + flat(all));
                }
            }
        }
    } else {
        assert(toks_entries(es) + r =~= r);
        assert(flat(Seq::empty()) =~= Seq::empty());
        assert(w.put_all(Seq::empty(), w.load) =~= w) by {
            assert(w.open.last().vs + Seq::<Value>::empty() =~= w.open.last().vs);
            assert(w.put_all(Seq::empty(), w.load).open =~= w.open);
        }
    }
}

/// Where a document is loaded.
pub open spec fn at_start() -> Walk {
    Walk {
        open: seq![Group { map: false, props: no_props(), at: 0, vs: Seq::empty() }],
        load: Loading { anchored: Seq::empty(), copied: 0 },
    }
}

/// The value of a document over its tokens.
pub proof fn lemma_walked(d: Document)
    ensures
        load_document(d) is Some == at_start().go(toks(d.root)) is Some,
        load_document(d) is Some ==> {
            let w = at_start().go(toks(d.root))->0;
            &&& w.open.len() == 1
            &&& w.open[0].vs == seq![document_value(d)]
            &&& w.load == (load_document(d)->0).1
        },
{
    let w = at_start();
    assert(toks(d.root) + Seq::<Tok>::empty() =~= toks(d.root));
    lemma_walk(d.root, Seq::empty(), w);
    if let Some((v, l)) = load_node(d.root, w.load) {
        assert(w.put(v, l).open[0].vs =~= seq![v]);
    }
}

} // verus!
