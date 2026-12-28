//! What is so of every accepted input, whatever loads it: T4a, that keys are unique, and what the loader may take
//! for granted of the documents that it is given.

#[cfg(verus_only)]
use crate::cells::*;
#[cfg(verus_only)]
use crate::folds::*;
#[cfg(verus_only)]
use crate::graph::{short_p, tok_short};
#[cfg(verus_only)]
use crate::load_theorems::*;
#[cfg(verus_only)]
use crate::measure::*;
#[cfg(verus_only)]
use crate::tok::{Tok, toks, toks_all, toks_entries};
#[cfg(verus_only)]
use pruvo_yaml_spec::compose::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::encoding::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::load::Loading;
#[cfg(verus_only)]
use pruvo_yaml_spec::load::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::outcome::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::stream::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::Directive;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::value::*;
use vstd::prelude::*;

verus! {

// --- Resolving tags -------------------------------------------------------------------------------

proof fn lemma_own_resolved(ds: Seq<Directive>, n: Node, k: bool)
    requires
        resolve(ds, n) is Some,
    ensures
        own(resolve(ds, n)->0, k) == own(n, k),
    decreases n,
{
    match n {
        Node::Sequence { props, nodes } => lemma_own_resolved_all(ds, nodes, k),
        Node::Mapping { props, entries } => lemma_own_resolved_entries(ds, entries, k),
        _ => {},
    }
}

proof fn lemma_own_resolved_all(ds: Seq<Directive>, ns: Seq<Node>, k: bool)
    requires
        resolve_all(ds, ns) is Some,
    ensures
        own_all(resolve_all(ds, ns)->0, k) == own_all(ns, k),
    decreases ns,
{
    if ns.len() > 0 {
        lemma_own_resolved(ds, ns[0], k);
        lemma_own_resolved_all(ds, ns.drop_first(), k);
        let r = resolve_all(ds, ns)->0;
        assert(r.drop_first() =~= resolve_all(ds, ns.drop_first())->0);
    }
}

proof fn lemma_own_resolved_entries(ds: Seq<Directive>, es: Seq<Entry>, k: bool)
    requires
        resolve_entries(ds, es) is Some,
    ensures
        own_entries(resolve_entries(ds, es)->0, k) == own_entries(es, k),
    decreases es,
{
    if es.len() > 0 {
        lemma_own_resolved(ds, es[0].key, k);
        lemma_own_resolved(ds, es[0].value, k);
        lemma_own_resolved_entries(ds, es.drop_first(), k);
        let r = resolve_entries(ds, es)->0;
        assert(r.drop_first() =~= resolve_entries(ds, es.drop_first())->0);
    }
}

proof fn lemma_anchors_resolved(ds: Seq<Directive>, s: Seq<Tok>, seen: Set<Seq<u32>>)
    requires
        every(resolve_p(ds), s),
    ensures
        anchors(resolved_toks(ds, s), seen) == anchors(s, seen),
    decreases s.len(),
{
    let m = resolved_toks(ds, s);
    if s.len() > 0 {
        let r = s.drop_last();
        assert(m.drop_last() =~= resolved_toks(ds, r));
        assert(resolve_p(ds)(s[s.len() - 1]));
        assert(m.last() == resolve_tok(ds, s.last())->0);
        assert forall|i: int| 0 <= i < r.len() implies resolve_p(ds)(#[trigger] r[i]) by {
            assert(r[i] == s[i]);
        }
        lemma_anchors_resolved(ds, r, seen);
    }
}

// --- Texts ----------------------------------------------------------------------------------------

proof fn lemma_short(n: Node)
    requires
        own(n, false) <= usize::MAX / 2,
    ensures
        every(short_p(), toks(n)),
    decreases n,
{
    let p = short_p();
    match n {
        Node::Alias(a) => {
            lemma_every_one(p, Tok::Alias(a));
        },
        Node::Scalar { props, text, plain } => {
            lemma_every_one(p, Tok::Scalar { props, text, plain });
        },
        Node::Sequence { props, nodes } => {
            let o = Tok::Open { map: false, props };
            lemma_all_short(nodes);
            lemma_every_one(p, o);
            lemma_every_one(p, Tok::Close);
            lemma_every_add(p, seq![o], toks_all(nodes));
            lemma_every_add(p, seq![o] + toks_all(nodes), seq![Tok::Close]);
        },
        Node::Mapping { props, entries } => {
            let o = Tok::Open { map: true, props };
            lemma_entries_short(entries);
            lemma_every_one(p, o);
            lemma_every_one(p, Tok::Close);
            lemma_every_add(p, seq![o], toks_entries(entries));
            lemma_every_add(p, seq![o] + toks_entries(entries), seq![Tok::Close]);
        },
    }
}

proof fn lemma_all_short(ns: Seq<Node>)
    requires
        own_all(ns, false) <= usize::MAX / 2,
    ensures
        every(short_p(), toks_all(ns)),
    decreases ns,
{
    if ns.len() > 0 {
        lemma_short(ns[0]);
        lemma_all_short(ns.drop_first());
        lemma_every_add(short_p(), toks(ns[0]), toks_all(ns.drop_first()));
    }
}

proof fn lemma_entries_short(es: Seq<Entry>)
    requires
        own_entries(es, false) <= usize::MAX / 2,
    ensures
        every(short_p(), toks_entries(es)),
    decreases es,
{
    if es.len() > 0 {
        let p = short_p();
        lemma_short(es[0].key);
        lemma_short(es[0].value);
        lemma_entries_short(es.drop_first());
        lemma_every_add(p, toks(es[0].key), toks(es[0].value));
        lemma_every_add(p, toks(es[0].key) + toks(es[0].value), toks_entries(es.drop_first()));
    }
}

// --- What a value takes ---------------------------------------------------------------------------

/// A value is what its node writes, and what its aliases copy.
proof fn lemma_loaded(n: Node, s: Loading)
    requires
        tags_fit(n),
        load_node(n, s) is Some,
    ensures
        ({
            let (v, r) = load_node(n, s)->0;
            size(v) + s.copied <= own(n, true) + r.copied
        }),
    decreases n,
{
    match n {
        Node::Sequence { props, nodes } => {
            lemma_loaded_all(nodes, started(s, props));
        },
        Node::Mapping { props, entries } => {
            lemma_loaded_entries(entries, started(s, props));
        },
        _ => {},
    }
}

proof fn lemma_loaded_all(ns: Seq<Node>, s: Loading)
    requires
        all_tags_fit(ns),
        load_all(ns, s) is Some,
    ensures
        ({
            let (vs, r) = load_all(ns, s)->0;
            items_size(vs) + s.copied <= own_all(ns, true) + r.copied
        }),
    decreases ns,
{
    if ns.len() > 0 {
        let (v, r) = load_node(ns[0], s)->0;
        lemma_loaded(ns[0], s);
        lemma_loaded_all(ns.drop_first(), r);
        let vs = (load_all(ns, s)->0).0;
        assert(vs.drop_first() =~= (load_all(ns.drop_first(), r)->0).0);
    }
}

proof fn lemma_loaded_entries(es: Seq<Entry>, s: Loading)
    requires
        entries_tags_fit(es),
        load_entries(es, s) is Some,
    ensures
        ({
            let (ps, r) = load_entries(es, s)->0;
            entries_size(ps) + s.copied <= own_entries(es, true) + r.copied
        }),
    decreases es,
{
    if es.len() > 0 {
        let (k, q) = load_node(es[0].key, s)->0;
        let (v, r) = load_node(es[0].value, q)->0;
        lemma_loaded(es[0].key, s);
        lemma_loaded(es[0].value, q);
        lemma_loaded_entries(es.drop_first(), r);
        let ps = (load_entries(es, s)->0).0;
        assert(ps.drop_first() =~= (load_entries(es.drop_first(), r)->0).0);
    }
}

// --- Documents ------------------------------------------------------------------------------------

/// The weights of the documents' nodes.
pub open spec fn owns(ds: Seq<Document>, k: bool) -> nat
    decreases ds.len(),
{
    if ds.len() == 0 {
        0
    } else {
        owns(ds.drop_last(), k) + own(ds.last().root, k)
    }
}

proof fn lemma_owns(ds: Seq<Document>, k: bool)
    ensures
        weigh(documents(ds), k) == owns(ds, k),
    decreases ds.len(),
{
    let o = documents(ds);
    if ds.len() > 0 {
        lemma_owns(ds.drop_last(), k);
        lemma_weigh_last_cut(o, k);
        assert(o.drop_last() =~= documents(ds.drop_last()));
    }
}

proof fn lemma_owns_each(ds: Seq<Document>, i: int, k: bool)
    requires
        0 <= i < ds.len(),
    ensures
        own(ds[i].root, k) <= owns(ds, k),
    decreases ds.len(),
{
    if i < ds.len() - 1 {
        lemma_owns_each(ds.drop_last(), i, k);
    }
}

proof fn lemma_owns_resolved(ds: Seq<Document>, k: bool)
    requires
        forall|i: int| 0 <= i < ds.len() ==> resolve((#[trigger] ds[i]).directives, ds[i].root) is Some,
    ensures
        owns(ds.map_values(|d: Document| resolved(d)), k) == owns(ds, k),
    decreases ds.len(),
{
    let es = ds.map_values(|d: Document| resolved(d));
    if ds.len() > 0 {
        let r = ds.drop_last();
        assert(es.drop_last() =~= r.map_values(|d: Document| resolved(d)));
        assert forall|i: int| 0 <= i < r.len() implies resolve((#[trigger] r[i]).directives, r[i].root) is Some by {
            assert(r[i] == ds[i]);
        }
        lemma_owns_resolved(r, k);
        assert(resolve(ds[ds.len() - 1].directives, ds[ds.len() - 1].root) is Some);
        lemma_own_resolved(ds.last().directives, ds.last().root, k);
    }
}

/// The text of `x` is no longer than it.
proof fn lemma_decoded_len(x: Seq<u8>)
    ensures
        decode(x).0.len() <= x.len(),
{
    crate::decode::lemma_decode_len(x);
}

/// What an accepted input is given as.
pub proof fn lemma_accepted(x: Seq<u8>, d: nat, ds: Seq<Document>)
    requires
        spec_result(x, d) == Outcome::Accepted(ds),
    ensures
        owns(ds, true) <= 2 * x.len() + 1,
        forall|i: int| 0 <= i < ds.len() ==> anchors(toks((#[trigger] ds[i]).root), Set::empty()) is Some,
        x.len() <= usize::MAX / 2 ==> forall|i: int| 0 <= i < ds.len() ==> every(short_p(), toks((#[trigger] ds[i]).root)),
{
    let t = decode(x).0;
    let rs = stream_of(t);
    assert(writes(t, rs));
    lemma_decoded_len(x);
    lemma_written(t, rs, true);
    lemma_written(t, rs, false);
    lemma_owns(rs, true);
    lemma_owns(rs, false);
    assert(ds == rs.map_values(|d: Document| resolved(d)));
    lemma_owns_resolved(rs, true);
    lemma_owns_resolved(rs, false);
    assert forall|i: int| 0 <= i < ds.len() implies anchors(toks((#[trigger] ds[i]).root), Set::empty()) is Some by {
        let r = rs[i];
        assert(resolve(r.directives, r.root) is Some);
        assert(aliases_ok(r.root));
        lemma_resolve(r.directives, r.root);
        lemma_anchors(r.root, Set::empty());
        lemma_anchors_resolved(r.directives, toks(r.root), Set::empty());
    }
    if x.len() <= usize::MAX / 2 {
        assert forall|i: int| 0 <= i < ds.len() implies every(short_p(), toks((#[trigger] ds[i]).root)) by {
            lemma_owns_each(ds, i, false);
            lemma_short(ds[i].root);
        }
    }
}

/// The values of the documents are together what their nodes write and what the aliases copy.
pub proof fn lemma_values_size(ds: Seq<Document>)
    requires
        forall|i: int| 0 <= i < ds.len() ==> tags_fit((#[trigger] ds[i]).root),
        forall|i: int| 0 <= i < ds.len() ==> load_document(#[trigger] ds[i]) is Some,
    ensures
        items_size(ds.map_values(|d: Document| document_value(d))) <= owns(ds, true) + copied_in(ds),
    decreases ds.len(),
{
    let vs = ds.map_values(|d: Document| document_value(d));
    if ds.len() > 0 {
        let r = ds.drop_last();
        let us = r.map_values(|d: Document| document_value(d));
        assert forall|i: int| 0 <= i < r.len() implies tags_fit((#[trigger] r[i]).root) by {
            assert(r[i] == ds[i]);
        }
        assert forall|i: int| 0 <= i < r.len() implies load_document(#[trigger] r[i]) is Some by {
            assert(r[i] == ds[i]);
        }
        lemma_values_size(r);
        let d = ds[ds.len() - 1];
        assert(tags_fit(d.root) && load_document(d) is Some);
        lemma_loaded(d.root, Loading { anchored: Seq::empty(), copied: 0 });
        assert(vs =~= us.push(document_value(d)));
        lemma_items_size_push(us, document_value(d));
    }
}

// --- The theorems ---------------------------------------------------------------------------------

pub proof fn lemma_t4a_bounded()
    ensures
        t4a_bounded(),
{
    assert forall|x: Seq<u8>, l: Limits| match #[trigger] load_result(x, l) {
        Loaded::Accepted(vs) => items_size(vs) <= VALUE_SIZE_C as nat * (x.len() + 1) + l.max_copied && forall|i: int|
            0 <= i < vs.len() ==> nesting(#[trigger] vs[i]) <= l.max_depth,
        _ => true,
    } by {
        if let Loaded::Accepted(vs) = load_result(x, l) {
            let ds = spec_result(x, l.max_depth)->Accepted_0;
            assert(spec_result(x, l.max_depth) == Outcome::Accepted(ds));
            lemma_accepted(x, l.max_depth, ds);
            lemma_values_size(ds);
            assert(vs == ds.map_values(|d: Document| document_value(d)));
            assert(VALUE_SIZE_C as nat * (x.len() + 1) >= 2 * x.len() + 1) by (nonlinear_arith)
                requires
                    VALUE_SIZE_C as nat == 2,
            ;
            assert forall|i: int| 0 <= i < vs.len() implies nesting(#[trigger] vs[i]) <= l.max_depth by {
                assert(vs[i] == document_value(ds[i]));
            }
        }
    }
}

pub proof fn lemma_keys_unique()
    ensures
        keys_unique(),
{
    assert forall|x: Seq<u8>, l: Limits| match #[trigger] load_result(x, l) {
        Loaded::Accepted(vs) => forall|i: int| 0 <= i < vs.len() ==> unique_keys(#[trigger] vs[i]),
        _ => true,
    } by {
        if let Loaded::Accepted(vs) = load_result(x, l) {
            let ds = spec_result(x, l.max_depth)->Accepted_0;
            assert(vs == ds.map_values(|d: Document| document_value(d)));
            assert forall|i: int| 0 <= i < vs.len() implies unique_keys(#[trigger] vs[i]) by {
                assert(vs[i] == document_value(ds[i]));
            }
        }
    }
}

proof fn lemma_more_digits(v: Value, in_key: bool, a: nat, b: nat)
    requires
        key_digits_ok(v, in_key, a),
        a <= b,
    ensures
        key_digits_ok(v, in_key, b),
    decreases v,
{
    match v {
        Value::Sequence { tag: _, items } => lemma_items_more_digits(items, in_key, a, b),
        Value::Mapping { tag: _, entries } => lemma_entries_more_digits(entries, in_key, a, b),
        _ => {},
    }
}

proof fn lemma_items_more_digits(vs: Seq<Value>, in_key: bool, a: nat, b: nat)
    requires
        items_key_digits_ok(vs, in_key, a),
        a <= b,
    ensures
        items_key_digits_ok(vs, in_key, b),
    decreases vs,
{
    if vs.len() > 0 {
        lemma_more_digits(vs[0], in_key, a, b);
        lemma_items_more_digits(vs.drop_first(), in_key, a, b);
    }
}

proof fn lemma_entries_more_digits(es: Seq<Pair>, in_key: bool, a: nat, b: nat)
    requires
        entries_key_digits_ok(es, in_key, a),
        a <= b,
    ensures
        entries_key_digits_ok(es, in_key, b),
    decreases es,
{
    if es.len() > 0 {
        lemma_more_digits(es[0].key, true, a, b);
        lemma_more_digits(es[0].value, in_key, a, b);
        lemma_entries_more_digits(es.drop_first(), in_key, a, b);
    }
}

pub proof fn lemma_t4a_monotone()
    ensures
        t4a_monotone(),
{
    assert forall|x: Seq<u8>, l: Limits, m: Limits|
        l.max_depth <= m.max_depth && l.max_copied <= m.max_copied && l.max_key_digits <= m.max_key_digits
            && #[trigger] load_result(x, l) is Accepted implies #[trigger] load_result(x, m) == load_result(x, l) by {
        let ds = spec_result(x, l.max_depth)->Accepted_0;
        assert(spec_result(x, l.max_depth) == Outcome::Accepted(ds));
        assert(spec_result(x, m.max_depth) == Outcome::Accepted(ds));
        assert forall|i: int| 0 <= i < ds.len() implies key_digits_ok(
            document_value(#[trigger] ds[i]),
            false,
            m.max_key_digits,
        ) by {
            lemma_more_digits(document_value(ds[i]), false, l.max_key_digits, m.max_key_digits);
        }
        assert forall|i: int| 0 <= i < ds.len() implies nesting(document_value(#[trigger] ds[i])) <= m.max_depth by {
            assert(nesting(document_value(ds[i])) <= l.max_depth);
        }
    }
}

} // verus!
