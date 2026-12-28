//! The checks of a document (`pruvo_yaml_spec::compose`) as passes over its tokens, and a tree built from
//! them.
//!
//! Each lemma goes over a node, a list of nodes and a list of entries together, as [`toks`] does.

#[cfg(verus_only)]
use crate::tok::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::compose::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::encoding::scalar_value;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use pruvo_yaml_spec::tree::{Node, Props};
use vstd::prelude::*;

verus! {

// --- Something of every token ---------------------------------------------------------------------

pub open spec fn every(p: spec_fn(Tok) -> bool, s: Seq<Tok>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> p(#[trigger] s[i])
}

pub proof fn lemma_every_add(p: spec_fn(Tok) -> bool, a: Seq<Tok>, b: Seq<Tok>)
    ensures
        every(p, a + b) == (every(p, a) && every(p, b)),
{
    let s = a + b;
    if every(p, s) {
        assert forall|i: int| 0 <= i < a.len() implies p(#[trigger] a[i]) by {
            assert(s[i] == a[i]);
        }
        assert forall|i: int| 0 <= i < b.len() implies p(#[trigger] b[i]) by {
            assert(s[a.len() + i] == b[i]);
        }
    }
}

pub proof fn lemma_every_one(p: spec_fn(Tok) -> bool, x: Tok)
    ensures
        every(p, seq![x]) == p(x),
{
    if every(p, seq![x]) {
        assert(p(seq![x][0]));
    }
}

// --- Escapes --------------------------------------------------------------------------------------

pub open spec fn all_scalar(text: Seq<u32>) -> bool {
    forall|i: int| 0 <= i < text.len() ==> scalar_value(#[trigger] text[i] as int)
}

pub open spec fn escape_ok(x: Tok) -> bool {
    match x {
        Tok::Scalar { text, .. } => all_scalar(text),
        _ => true,
    }
}

pub open spec fn escape_p() -> spec_fn(Tok) -> bool {
    |x: Tok| escape_ok(x)
}

pub proof fn lemma_escapes(n: Node)
    ensures
        escapes_ok(n) == every(escape_p(), toks(n)),
    decreases n,
{
    let p = escape_p();
    match n {
        Node::Alias(a) => {
            lemma_every_one(p, Tok::Alias(a));
        },
        Node::Scalar { props, text, plain } => {
            lemma_every_one(p, Tok::Scalar { props, text, plain });
        },
        Node::Sequence { props, nodes } => {
            let o = Tok::Open { map: false, props };
            lemma_all_escapes(nodes);
            lemma_every_one(p, o);
            lemma_every_one(p, Tok::Close);
            lemma_every_add(p, seq![o], toks_all(nodes));
            lemma_every_add(p, seq![o] + toks_all(nodes), seq![Tok::Close]);
        },
        Node::Mapping { props, entries } => {
            let o = Tok::Open { map: true, props };
            lemma_entries_escapes(entries);
            lemma_every_one(p, o);
            lemma_every_one(p, Tok::Close);
            lemma_every_add(p, seq![o], toks_entries(entries));
            lemma_every_add(p, seq![o] + toks_entries(entries), seq![Tok::Close]);
        },
    }
}

proof fn lemma_all_escapes(ns: Seq<Node>)
    ensures
        all_escapes_ok(ns) == every(escape_p(), toks_all(ns)),
    decreases ns,
{
    if ns.len() > 0 {
        lemma_escapes(ns[0]);
        lemma_all_escapes(ns.drop_first());
        lemma_every_add(escape_p(), toks(ns[0]), toks_all(ns.drop_first()));
    }
}

proof fn lemma_entries_escapes(es: Seq<Entry>)
    ensures
        entries_escapes_ok(es) == every(escape_p(), toks_entries(es)),
    decreases es,
{
    if es.len() > 0 {
        let p = escape_p();
        lemma_escapes(es[0].key);
        lemma_escapes(es[0].value);
        lemma_entries_escapes(es.drop_first());
        lemma_every_add(p, toks(es[0].key), toks(es[0].value));
        lemma_every_add(p, toks(es[0].key) + toks(es[0].value), toks_entries(es.drop_first()));
    }
}

// --- Tags -----------------------------------------------------------------------------------------

/// `resolve` of one token.
pub open spec fn resolve_tok(ds: Seq<Directive>, x: Tok) -> Option<Tok> {
    match x {
        Tok::Scalar { props, text, plain } => match resolve_props(ds, props) {
            Some(props) => Some(Tok::Scalar { props, text, plain }),
            None => None,
        },
        Tok::Open { map, props } => match resolve_props(ds, props) {
            Some(props) => Some(Tok::Open { map, props }),
            None => None,
        },
        _ => Some(x),
    }
}

pub open spec fn resolve_p(ds: Seq<Directive>) -> spec_fn(Tok) -> bool {
    |x: Tok| resolve_tok(ds, x) is Some
}

pub open spec fn resolved_toks(ds: Seq<Directive>, s: Seq<Tok>) -> Seq<Tok> {
    s.map_values(|x: Tok| resolve_tok(ds, x)->0)
}

pub proof fn lemma_resolve(ds: Seq<Directive>, n: Node)
    ensures
        resolve(ds, n) is Some == every(resolve_p(ds), toks(n)),
        resolve(ds, n) is Some ==> toks(resolve(ds, n)->0) == resolved_toks(ds, toks(n)),
    decreases n,
{
    let p = resolve_p(ds);
    match n {
        Node::Alias(a) => {
            lemma_every_one(p, Tok::Alias(a));
            assert(toks(n) =~= resolved_toks(ds, toks(n)));
        },
        Node::Scalar { props, text, plain } => {
            lemma_every_one(p, Tok::Scalar { props, text, plain });
            if resolve(ds, n) is Some {
                assert(toks(resolve(ds, n)->0) =~= resolved_toks(ds, toks(n)));
            }
        },
        Node::Sequence { props, nodes } => {
            let o = Tok::Open { map: false, props };
            lemma_resolve_all(ds, nodes);
            lemma_every_one(p, o);
            lemma_every_one(p, Tok::Close);
            lemma_every_add(p, seq![o], toks_all(nodes));
            lemma_every_add(p, seq![o] + toks_all(nodes), seq![Tok::Close]);
            if resolve(ds, n) is Some {
                assert(toks(resolve(ds, n)->0) =~= resolved_toks(ds, toks(n)));
            }
        },
        Node::Mapping { props, entries } => {
            let o = Tok::Open { map: true, props };
            lemma_resolve_entries(ds, entries);
            lemma_every_one(p, o);
            lemma_every_one(p, Tok::Close);
            lemma_every_add(p, seq![o], toks_entries(entries));
            lemma_every_add(p, seq![o] + toks_entries(entries), seq![Tok::Close]);
            if resolve(ds, n) is Some {
                assert(toks(resolve(ds, n)->0) =~= resolved_toks(ds, toks(n)));
            }
        },
    }
}

proof fn lemma_resolve_all(ds: Seq<Directive>, ns: Seq<Node>)
    ensures
        resolve_all(ds, ns) is Some == every(resolve_p(ds), toks_all(ns)),
        resolve_all(ds, ns) is Some ==> toks_all(resolve_all(ds, ns)->0) == resolved_toks(ds, toks_all(ns)),
    decreases ns,
{
    if ns.len() > 0 {
        let rest = ns.drop_first();
        lemma_resolve(ds, ns[0]);
        lemma_resolve_all(ds, rest);
        lemma_every_add(resolve_p(ds), toks(ns[0]), toks_all(rest));
        if resolve_all(ds, ns) is Some {
            let x = resolve(ds, ns[0])->0;
            let xs = resolve_all(ds, rest)->0;
            assert((seq![x] + xs).drop_first() =~= xs);
            assert(toks_all(seq![x] + xs) =~= resolved_toks(ds, toks_all(ns)));
        }
    } else {
        assert(resolved_toks(ds, toks_all(ns)) =~= Seq::empty());
    }
}

proof fn lemma_resolve_entries(ds: Seq<Directive>, es: Seq<Entry>)
    ensures
        resolve_entries(ds, es) is Some == every(resolve_p(ds), toks_entries(es)),
        resolve_entries(ds, es) is Some ==> toks_entries(resolve_entries(ds, es)->0) == resolved_toks(
            ds,
            toks_entries(es),
        ),
    decreases es,
{
    if es.len() > 0 {
        let p = resolve_p(ds);
        let rest = es.drop_first();
        lemma_resolve(ds, es[0].key);
        lemma_resolve(ds, es[0].value);
        lemma_resolve_entries(ds, rest);
        lemma_every_add(p, toks(es[0].key), toks(es[0].value));
        lemma_every_add(p, toks(es[0].key) + toks(es[0].value), toks_entries(rest));
        if resolve_entries(ds, es) is Some {
            let x = Entry { key: resolve(ds, es[0].key)->0, value: resolve(ds, es[0].value)->0 };
            let xs = resolve_entries(ds, rest)->0;
            assert((seq![x] + xs).drop_first() =~= xs);
            assert(toks_entries(seq![x] + xs) =~= resolved_toks(ds, toks_entries(es)));
        }
    } else {
        assert(resolved_toks(ds, toks_entries(es)) =~= Seq::empty());
    }
}

// --- Aliases --------------------------------------------------------------------------------------

/// The anchors seen after one more token.
pub open spec fn anchor_step(x: Tok, seen: Set<Seq<u32>>) -> Option<Set<Seq<u32>>> {
    match x {
        Tok::Alias(a) => if seen.contains(a) {
            Some(seen)
        } else {
            None
        },
        Tok::Scalar { props, .. } => Some(with_anchor(seen, props)),
        Tok::Open { props, .. } => Some(with_anchor(seen, props)),
        Tok::Close => Some(seen),
    }
}

/// The anchors seen after the tokens `s`.
pub open spec fn anchors(s: Seq<Tok>, seen: Set<Seq<u32>>) -> Option<Set<Seq<u32>>>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(seen)
    } else {
        match anchors(s.drop_last(), seen) {
            Some(a) => anchor_step(s.last(), a),
            None => None,
        }
    }
}

pub proof fn lemma_anchors_add(a: Seq<Tok>, b: Seq<Tok>, seen: Set<Seq<u32>>)
    ensures
        anchors(a + b, seen) == match anchors(a, seen) {
            Some(x) => anchors(b, x),
            None => None,
        },
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_anchors_add(a, b.drop_last(), seen);
    }
}

pub proof fn lemma_anchors_one(x: Tok, seen: Set<Seq<u32>>)
    ensures
        anchors(seq![x], seen) == anchor_step(x, seen),
{
    assert(seq![x].drop_last() =~= Seq::empty());
    assert(anchors(Seq::empty(), seen) == Some(seen));
}

pub proof fn lemma_anchors(n: Node, seen: Set<Seq<u32>>)
    ensures
        anchors_after(n, seen) == anchors(toks(n), seen),
    decreases n,
{
    match n {
        Node::Alias(a) => {
            lemma_anchors_one(Tok::Alias(a), seen);
        },
        Node::Scalar { props, text, plain } => {
            lemma_anchors_one(Tok::Scalar { props, text, plain }, seen);
        },
        Node::Sequence { props, nodes } => {
            let o = Tok::Open { map: false, props };
            lemma_anchors_one(o, seen);
            lemma_all_anchors(nodes, with_anchor(seen, props));
            lemma_anchors_add(seq![o], toks_all(nodes), seen);
            lemma_anchors_add(seq![o] + toks_all(nodes), seq![Tok::Close], seen);
            if let Some(s) = anchors_after(n, seen) {
                lemma_anchors_one(Tok::Close, s);
            }
        },
        Node::Mapping { props, entries } => {
            let o = Tok::Open { map: true, props };
            lemma_anchors_one(o, seen);
            lemma_entries_anchors(entries, with_anchor(seen, props));
            lemma_anchors_add(seq![o], toks_entries(entries), seen);
            lemma_anchors_add(seq![o] + toks_entries(entries), seq![Tok::Close], seen);
            if let Some(s) = anchors_after(n, seen) {
                lemma_anchors_one(Tok::Close, s);
            }
        },
    }
}

proof fn lemma_all_anchors(ns: Seq<Node>, seen: Set<Seq<u32>>)
    ensures
        anchors_after_all(ns, seen) == anchors(toks_all(ns), seen),
    decreases ns,
{
    if ns.len() > 0 {
        lemma_anchors(ns[0], seen);
        lemma_anchors_add(toks(ns[0]), toks_all(ns.drop_first()), seen);
        if let Some(s) = anchors_after(ns[0], seen) {
            lemma_all_anchors(ns.drop_first(), s);
        }
    }
}

proof fn lemma_entries_anchors(es: Seq<Entry>, seen: Set<Seq<u32>>)
    ensures
        anchors_after_entries(es, seen) == anchors(toks_entries(es), seen),
    decreases es,
{
    if es.len() > 0 {
        let a = toks(es[0].key);
        let b = toks(es[0].value);
        lemma_anchors(es[0].key, seen);
        lemma_anchors_add(a, b, seen);
        lemma_anchors_add(a + b, toks_entries(es.drop_first()), seen);
        if let Some(s) = anchors_after(es[0].key, seen) {
            lemma_anchors(es[0].value, s);
            if let Some(r) = anchors_after(es[0].value, s) {
                lemma_entries_anchors(es.drop_first(), r);
            }
        }
    }
}

// --- Nesting --------------------------------------------------------------------------------------

/// Collections nest at most `d` deep in the tokens `s`.
pub open spec fn fits_in(s: Seq<Tok>, d: int) -> bool
    decreases s.len(),
{
    if s.len() == 0 {
        true
    } else {
        match s[0] {
            Tok::Open { .. } => d >= 1 && fits_in(s.drop_first(), d - 1),
            Tok::Close => fits_in(s.drop_first(), d + 1),
            _ => fits_in(s.drop_first(), d),
        }
    }
}

pub proof fn lemma_depth(n: Node, r: Seq<Tok>, d: int)
    requires
        d >= 0,
    ensures
        fits_in(toks(n) + r, d) == (depth(n) <= d && fits_in(r, d)),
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
            if d >= 1 {
                lemma_nodes_depth(nodes, q, d - 1);
            }
        },
        Node::Mapping { props, entries } => {
            let q = seq![Tok::Close] + r;
            assert(s.drop_first() =~= toks_entries(entries) + q);
            assert(q.drop_first() =~= r);
            if d >= 1 {
                lemma_entries_depth(entries, q, d - 1);
            }
        },
    }
}

proof fn lemma_nodes_depth(ns: Seq<Node>, r: Seq<Tok>, d: int)
    requires
        d >= 0,
    ensures
        fits_in(toks_all(ns) + r, d) == (nodes_depth(ns) <= d && fits_in(r, d)),
    decreases ns,
{
    if ns.len() > 0 {
        let q = toks_all(ns.drop_first()) + r;
        assert(toks_all(ns) + r =~= toks(ns[0]) + q);
        lemma_depth(ns[0], q, d);
        lemma_nodes_depth(ns.drop_first(), r, d);
    } else {
        assert(toks_all(ns) + r =~= r);
    }
}

proof fn lemma_entries_depth(es: Seq<Entry>, r: Seq<Tok>, d: int)
    requires
        d >= 0,
    ensures
        fits_in(toks_entries(es) + r, d) == (entries_depth(es) <= d && fits_in(r, d)),
    decreases es,
{
    if es.len() > 0 {
        let q = toks_entries(es.drop_first()) + r;
        assert(toks_entries(es) + r =~= toks(es[0].key) + (toks(es[0].value) + q));
        lemma_depth(es[0].key, toks(es[0].value) + q, d);
        lemma_depth(es[0].value, q, d);
        lemma_entries_depth(es.drop_first(), r, d);
    } else {
        assert(toks_entries(es) + r =~= r);
    }
}

// --- The tree -------------------------------------------------------------------------------------

/// A collection that is being built, with its children, keys and values alike.
pub struct Part {
    pub map: bool,
    pub props: Props,
    pub nodes: Seq<Node>,
}

/// The entries whose keys and values are `ns`.
pub open spec fn paired(ns: Seq<Node>) -> Seq<Entry>
    decreases ns.len(),
{
    if ns.len() < 2 {
        Seq::empty()
    } else {
        paired(ns.take(ns.len() - 2)).push(Entry { key: ns[ns.len() - 2], value: ns[ns.len() - 1] })
    }
}

impl Part {
    pub open spec fn node(self) -> Node {
        if self.map {
            Node::Mapping { props: self.props, entries: paired(self.nodes) }
        } else {
            Node::Sequence { props: self.props, nodes: self.nodes }
        }
    }

    pub open spec fn put(self, n: Node) -> Part {
        Part { nodes: self.nodes.push(n), ..self }
    }

    pub open spec fn put_all(self, ns: Seq<Node>) -> Part {
        Part { nodes: self.nodes + ns, ..self }
    }
}

/// The last collection of `st` has one more child.
pub open spec fn put(st: Seq<Part>, n: Node) -> Seq<Part> {
    st.drop_last().push(st.last().put(n))
}

/// What the tokens `s` build in the collections `st`: the only child of the first, if it is all that is left.
pub open spec fn build(s: Seq<Tok>, st: Seq<Part>) -> Option<Node>
    decreases s.len(),
{
    if st.len() == 0 {
        None
    } else if s.len() == 0 {
        if st.len() == 1 && st[0].nodes.len() == 1 {
            Some(st[0].nodes[0])
        } else {
            None
        }
    } else {
        let r = s.drop_first();
        match s[0] {
            Tok::Alias(a) => build(r, put(st, Node::Alias(a))),
            Tok::Scalar { props, text, plain } => build(r, put(st, Node::Scalar { props, text, plain })),
            Tok::Open { map, props } => build(r, st.push(Part { map, props, nodes: Seq::empty() })),
            Tok::Close => if st.len() >= 2 && (st.last().map ==> st.last().nodes.len() % 2 == 0) {
                build(r, put(st.drop_last(), st.last().node()))
            } else {
                None
            },
        }
    }
}

pub proof fn lemma_keys_values_add(a: Seq<Entry>, e: Entry)
    ensures
        keys_and_values(a.push(e)) == keys_and_values(a) + seq![e.key, e.value],
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a.push(e).drop_first() =~= a);
        assert(keys_and_values(a) =~= Seq::empty());
        assert(keys_and_values(a.push(e)) =~= seq![e.key, e.value]);
    } else {
        assert(a.push(e).drop_first() =~= a.drop_first().push(e));
        lemma_keys_values_add(a.drop_first(), e);
        assert(keys_and_values(a.push(e)) =~= keys_and_values(a) + seq![e.key, e.value]);
    }
}

pub proof fn lemma_paired(es: Seq<Entry>)
    ensures
        paired(keys_and_values(es)) == es,
        keys_and_values(es).len() == 2 * es.len(),
    decreases es.len(),
{
    if es.len() > 0 {
        let a = es.drop_last();
        assert(es =~= a.push(es.last()));
        lemma_keys_values_add(a, es.last());
        lemma_paired(a);
        let k = keys_and_values(es);
        assert(k.take(k.len() - 2) =~= keys_and_values(a));
        assert(paired(k) =~= es);
    } else {
        assert(paired(keys_and_values(es)) =~= es);
    }
}

pub proof fn lemma_build(n: Node, r: Seq<Tok>, st: Seq<Part>)
    requires
        st.len() > 0,
    ensures
        build(toks(n) + r, st) == build(r, put(st, n)),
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
            let f = Part { map: false, props, nodes: Seq::empty() };
            assert(s.drop_first() =~= toks_all(nodes) + q);
            assert(q.drop_first() =~= r);
            lemma_build_all(nodes, q, st.push(f));
            let g = f.put_all(nodes);
            assert(g.nodes =~= nodes);
            assert(st.push(f).drop_last() =~= st);
            assert(st.push(g).drop_last() =~= st);
        },
        Node::Mapping { props, entries } => {
            let q = seq![Tok::Close] + r;
            let f = Part { map: true, props, nodes: Seq::empty() };
            assert(s.drop_first() =~= toks_entries(entries) + q);
            assert(q.drop_first() =~= r);
            lemma_build_entries(entries, q, st.push(f));
            let g = f.put_all(keys_and_values(entries));
            assert(g.nodes =~= keys_and_values(entries));
            lemma_paired(entries);
            assert(st.push(f).drop_last() =~= st);
            assert(st.push(g).drop_last() =~= st);
        },
    }
}

proof fn lemma_build_all(ns: Seq<Node>, r: Seq<Tok>, st: Seq<Part>)
    requires
        st.len() > 0,
    ensures
        build(toks_all(ns) + r, st) == build(r, st.drop_last().push(st.last().put_all(ns))),
    decreases ns,
{
    let end = st.drop_last().push(st.last().put_all(ns));
    if ns.len() > 0 {
        let q = toks_all(ns.drop_first()) + r;
        assert(toks_all(ns) + r =~= toks(ns[0]) + q);
        lemma_build(ns[0], q, st);
        let st2 = put(st, ns[0]);
        lemma_build_all(ns.drop_first(), r, st2);
        assert(st2.drop_last() =~= st.drop_last());
        assert(st2.last().put_all(ns.drop_first()).nodes =~= st.last().put_all(ns).nodes);
    } else {
        assert(toks_all(ns) + r =~= r);
        assert(st.last().put_all(ns).nodes =~= st.last().nodes);
        assert(end =~= st);
    }
}

proof fn lemma_build_entries(es: Seq<Entry>, r: Seq<Tok>, st: Seq<Part>)
    requires
        st.len() > 0,
    ensures
        build(toks_entries(es) + r, st) == build(
            r,
            st.drop_last().push(st.last().put_all(keys_and_values(es))),
        ),
    decreases es,
{
    let end = st.drop_last().push(st.last().put_all(keys_and_values(es)));
    if es.len() > 0 {
        let q = toks_entries(es.drop_first()) + r;
        let k = es[0].key;
        let v = es[0].value;
        assert(toks_entries(es) + r =~= toks(k) + (toks(v) + q));
        lemma_build(k, toks(v) + q, st);
        let st2 = put(st, k);
        lemma_build(v, q, st2);
        let st3 = put(st2, v);
        lemma_build_entries(es.drop_first(), r, st3);
        assert(st3.drop_last() =~= st.drop_last());
        assert(st3.last().put_all(keys_and_values(es.drop_first())).nodes =~= st.last().put_all(
            keys_and_values(es),
        ).nodes);
    } else {
        assert(toks_entries(es) + r =~= r);
        assert(st.last().put_all(keys_and_values(es)).nodes =~= st.last().nodes);
        assert(end =~= st);
    }
}

/// Where a tree is built.
pub open spec fn ground() -> Seq<Part> {
    seq![Part { map: false, props: no_props(), nodes: Seq::empty() }]
}

/// The tokens of a node build it.
pub proof fn lemma_built(n: Node)
    ensures
        build(toks(n), ground()) == Some(n),
{
    assert(toks(n) + Seq::<Tok>::empty() =~= toks(n));
    lemma_build(n, Seq::empty(), ground());
    let st = put(ground(), n);
    assert(st.len() == 1 && st[0].nodes =~= seq![n]);
}

/// The nesting of a node, over its tokens.
pub proof fn lemma_nesting(n: Node, d: int)
    requires
        d >= 0,
    ensures
        fits_in(toks(n), d) == (depth(n) <= d),
{
    assert(toks(n) + Seq::<Tok>::empty() =~= toks(n));
    lemma_depth(n, Seq::empty(), d);
}

} // verus!
