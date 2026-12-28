//! One stream of documents at most for each text: the proof of [`stream_unique`]. It goes on from
//! [`crate::one_block`], and follows the steps of [`crate::mstream`].

#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::block::*;
#[cfg(verus_only)]
use crate::directive::*;
#[cfg(verus_only)]
use crate::document::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::mstream::lemma_directives_inj;
#[cfg(verus_only)]
use crate::one::*;
#[cfg(verus_only)]
use crate::one_block::one_rest;
#[cfg(verus_only)]
use crate::parse::lemma_documents_inj;
#[cfg(verus_only)]
use crate::props::lemma_uri_end;
#[cfg(verus_only)]
use crate::rest::lemma_after_comments;
#[cfg(verus_only)]
use crate::run::K;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use crate::stream::*;
#[cfg(verus_only)]
use crate::tags::*;
#[cfg(verus_only)]
use crate::theorems::stream_unique;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::stream::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::Ctx;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::{Directive, Document, Item, Node};
use vstd::prelude::*;

verus! {

broadcast use sets;

proof fn lemma_document_one()
    ensures
        makes_one(directives_and_node()),
{
    let w = directives_and_node();
    assert forall|o: Seq<Item>, x: Item, y: Item| #[trigger] w(o, x) && #[trigger] w(o, y) implies x
        == y by {
        let (c, n) = choose|c: Seq<Directive>, n: Node|
            o == #[trigger] directives(c).push(Item::Node(n)) && x == Item::Document(
                Document { directives: c, root: n },
            );
        let (d, m) = choose|d: Seq<Directive>, m: Node|
            o == #[trigger] directives(d).push(Item::Node(m)) && y == Item::Document(
                Document { directives: d, root: m },
            );
        lemma_directives_inj(c, d, n, m);
    }
}

proof fn lemma_parameters_end(t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        i <= parameters(t, i).0 <= t.len(),
    decreases t.len() - i,
{
    let v = wend(t, i);
    let z = cend(ns(), t, v);
    if 0 <= i < v < z <= t.len() && t[v] != 0x23 {
        lemma_parameters_end(t, z);
    }
}

/// A directive ends after its name starts.
proof fn lemma_directive_at(t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        directive_at(t, i) is Some ==> i < (directive_at(t, i)->0).0 <= t.len(),
{
    let a = cend(ns(), t, i);
    lemma_cend(ns(), t, i);
    lemma_cend(whites(), t, a);
    let v = wend(t, a);
    lemma_parameters_end(t, a);
    let m = cend(digits(), t, v);
    lemma_cend(digits(), t, v);
    if m < t.len() {
        lemma_cend(digits(), t, m + 1);
    }
    if v < t.len() {
        run_handle(t, v, fin(t));
        let h = handle_end(t, v);
        lemma_cend(whites(), t, h);
        lemma_uri_end(false, t, wend(t, h));
    }
}

/// What follows the root of a document that ends at `q` or later.
proof fn ones_doc(t: Seq<u32>, ds: Seq<Item>, o: Seq<Item>, q: int)
    requires
        0 <= q,
    ensures
        ones_line(t, pre(ds, doc_k(t, o)), q),
    decreases t.len() - q, 1int,
{
    let k = pre(o, tail_k(t));
    assert forall|j: int, x: Seq<Item>| q <= j && line_or_end(t, j) implies one(#[trigger] k(j, x)) by {
        one_line_goal(false, t, j, o + x);
    }
    lemma_document_one();
    ones_wrapped(t, k, q, directives_and_node());
    ones_pre(t, doc_k(t, o), q, ds);
}

/// The root of a document at `j`, which can be missing if a `---` is before it.
proof fn one_root(t: Seq<u32>, j: int, opt: bool, ds: Seq<Item>, o: Seq<Item>)
    requires
        0 <= j <= t.len(),
    ensures
        one(
            crate::after::node_goal(
                -1,
                Ctx::BlockIn,
                t.take(limit(t, j)),
                j,
                e(),
                opt,
                false,
                from(j, pre(ds, doc_k(t, o))),
            ),
        ),
    decreases t.len() - j, 2int,
{
    let k = pre(ds, doc_k(t, o));
    let x = limit(t, j);
    let s = t.take(x);
    let l = from(j, k);
    lemma_limit(t, j);
    lemma_limit_cut(t, j);
    lemma_doc_k(t, ds, o);
    lemma_doc_level(t, j, k);
    ones_doc(t, ds, o, j);
    assert forall|p: int, y: Seq<Item>| j <= p && line_or_end(s, p) implies one(#[trigger] l(p, y)) by {
        lemma_take_starts(t, x, p);
        assert(line_or_end(t, p));
        assert(one(k(p, y)));
    }
    one_rest(-1, Ctx::BlockIn, s, j, e(), opt, false, l);
}

/// The lines from `p` on, after the directives `ds`.
proof fn one_dirs(t: Seq<u32>, p: int, ds: Seq<Item>, o: Seq<Item>)
    requires
        0 <= p <= t.len(),
    ensures
        one(dirs_k(t, o)(p, ds)),
    decreases t.len() - p, 3int,
{
    lemma_dirs(t, p, ds, o);
    if p < t.len() && t[p] == 0x25 {
        if let Some((j, d)) = directive_at(t, p + 1) {
            lemma_directive_at(t, p + 1);
            lemma_after_comments(t, j);
            if let Some(q) = after_comments(t, j) {
                one_dirs(t, q, ds + seq![Item::Directive(d)], o);
            }
        }
    } else if lit_at(t, p, dashes()) {
        one_root(t, p + 3, true, ds, o);
    }
}

/// The stream from the line at `p` on, after the documents `o`.
proof fn one_line_goal(head: bool, t: Seq<u32>, p: int, o: Seq<Item>)
    requires
        line_or_end(t, p),
    ensures
        one(line_goal(head, t, p, o)),
    decreases
            t.len() - p,
            if head {
                4int
            } else {
                0
            },
{
    if p < t.len() && rest_of_line(t, p) is Some {
        if head {
            lemma_head_blank(t, p, o);
        } else {
            lemma_tail_blank(t, p, o);
        }
        lemma_before_break(t, p);
        one_line_goal(head, t, rest_of_line(t, p)->0, o);
    } else {
        lemma_line(head, t, p, o);
        if p >= t.len() {
        } else if is_c_byte_order_mark(t[p]) {
            one_line_goal(head, t, p + 1, o);
        } else if marker(dots(), t, p) {
            lemma_after_comments(t, p + 3);
            if let Some(q) = after_comments(t, p + 3) {
                one_line_goal(true, t, q, o);
            }
        } else if marker(dashes(), t, p) {
            one_root(t, p + 3, true, e(), o);
        } else if !head {
        } else if t[p] == 0x25 {
            if let Some((j, d)) = directive_at(t, p + 1) {
                lemma_directive_at(t, p + 1);
                lemma_after_comments(t, j);
                if let Some(q) = after_comments(t, j) {
                    one_dirs(t, q, seq![Item::Directive(d)], o);
                }
            }
        } else {
            one_root(t, p, false, e(), o);
        }
    }
}

/// **One stream per text**, for texts of any length.
pub proof fn lemma_stream_unique()
    ensures
        stream_unique(),
{
    assert forall|t: Seq<u32>, a: Seq<Document>, b: Seq<Document>| #[trigger]
        writes(t, a) && #[trigger] writes(t, b) implies a == b by {
        lemma_stream(t, documents(a));
        lemma_stream(t, documents(b));
        one_line_goal(true, t, 0, e());
        lemma_documents_inj(a, b);
    }
}

} // verus!
