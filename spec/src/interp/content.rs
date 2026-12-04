//! The content of an element as nodes (decision 0012, PR 4b.3): the traces of [43] `content` and
//! [39] `element` in the tree grammar (`tree::tree_content_with`, `tree::tree_element_with`).
//!
//! A trace of content is unique only up to `merge_text`: an empty [14] `CharData` may be read as
//! an empty text node or as nothing, and a character reference gives a text node next to the
//! text around it. So the uniqueness here is of `merge_text` of the traces, which is what an
//! element keeps of its content (`tree::element_node`). `mt_join` says how `merge_text` of a
//! concatenation is made from the parts' (`lemma_mt_append`), so traces with the same
//! `merge_text` stay so when concatenated (`lemma_mt_cong`).

#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;

verus! {

// --- `merge_text` of a concatenation -------------------------------------------------------------

/// What `merge_text` does with the first node `h` before the merged rest `rest`.
pub open spec fn mt_step(h: RawNode, rest: Seq<RawNode>) -> Seq<RawNode> {
    match h {
        RawNode::Text(t) => if t.len() == 0 {
            rest
        } else if rest.len() > 0 && rest[0] is Text {
            seq![RawNode::Text(t + rest[0]->Text_0)] + rest.subrange(1, rest.len() as int)
        } else {
            seq![RawNode::Text(t)] + rest
        },
        _ => seq![h] + rest,
    }
}

/// Two merged lists, one after the other: the text at the end of `a` and the text at the start
/// of `b`, if both are there, become one.
pub open spec fn mt_join(a: Seq<RawNode>, b: Seq<RawNode>) -> Seq<RawNode> {
    if a.len() > 0 && b.len() > 0 && a[a.len() - 1] is Text && b[0] is Text {
        a.subrange(0, a.len() - 1) + seq![RawNode::Text(a[a.len() - 1]->Text_0 + b[0]->Text_0)] + b.subrange(1, b.len() as int)
    } else {
        a + b
    }
}

/// `merge_text` takes the first node, then the rest.
pub proof fn lemma_mt_unfold(ns: Seq<RawNode>)
    requires
        ns.len() > 0,
    ensures
        merge_text(ns) == mt_step(ns[0], merge_text(ns.subrange(1, ns.len() as int))),
{
}

/// The first node of a join is a text when the first node of `a`, or of `b` when `a` is empty,
/// is one.
proof fn lemma_join_first(a: Seq<RawNode>, b: Seq<RawNode>)
    ensures
        mt_join(a, b).len() > 0 <==> (a.len() > 0 || b.len() > 0),
        a.len() > 0 ==> (mt_join(a, b)[0] is Text <==> a[0] is Text),
        a.len() == 0 ==> mt_join(a, b) == b,
        a.len() > 1 ==> mt_join(a, b)[0] == a[0],
        a.len() == 1 && !(b.len() > 0 && a[0] is Text && b[0] is Text) ==> mt_join(a, b)[0] == a[0],
        a.len() == 1 && b.len() > 0 && a[0] is Text && b[0] is Text ==> mt_join(a, b) == seq![
            RawNode::Text(a[0]->Text_0 + b[0]->Text_0),
        ] + b.subrange(1, b.len() as int),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    }
    if a.len() == 1 && b.len() > 0 && a[0] is Text && b[0] is Text {
        assert(a.subrange(0, 0) + seq![RawNode::Text(a[0]->Text_0 + b[0]->Text_0)] + b.subrange(1, b.len() as int) =~= seq![
            RawNode::Text(a[0]->Text_0 + b[0]->Text_0),
        ] + b.subrange(1, b.len() as int));
    }
}

/// The rest of a join after its first node, when `a` has more than one node.
proof fn lemma_join_rest(a: Seq<RawNode>, b: Seq<RawNode>)
    requires
        a.len() > 1,
    ensures
        mt_join(a, b).subrange(1, mt_join(a, b).len() as int) == mt_join(a.subrange(1, a.len() as int), b),
{
    let a1 = a.subrange(1, a.len() as int);
    if b.len() > 0 && a[a.len() - 1] is Text && b[0] is Text {
        assert(a1[a1.len() - 1] == a[a.len() - 1]);
        assert(mt_join(a, b).subrange(1, mt_join(a, b).len() as int) =~= a1.subrange(0, a1.len() - 1) + seq![
            RawNode::Text(a[a.len() - 1]->Text_0 + b[0]->Text_0),
        ] + b.subrange(1, b.len() as int));
    } else {
        assert(a1[a1.len() - 1] == a[a.len() - 1]);
        assert(mt_join(a, b).subrange(1, mt_join(a, b).len() as int) =~= a1 + b);
    }
}

/// Taking one more node first commutes with joining.
proof fn lemma_step_join(h: RawNode, a: Seq<RawNode>, b: Seq<RawNode>)
    ensures
        mt_step(h, mt_join(a, b)) == mt_join(mt_step(h, a), b),
{
    lemma_join_first(a, b);
    match h {
        RawNode::Text(t) => {
            if t.len() == 0 {
            } else if a.len() == 0 {
                assert(mt_step(h, a) == seq![RawNode::Text(t)]);
                if b.len() > 0 && b[0] is Text {
                    lemma_join_first(seq![RawNode::Text(t)], b);
                } else {
                    assert(mt_join(seq![RawNode::Text(t)], b) =~= seq![RawNode::Text(t)] + b);
                }
            } else if a[0] is Text {
                let a1 = a.subrange(1, a.len() as int);
                let sa = mt_step(h, a);
                assert(sa == seq![RawNode::Text(t + a[0]->Text_0)] + a1);
                if a.len() == 1 {
                    assert(a1.len() == 0);
                    if b.len() > 0 && b[0] is Text {
                        lemma_join_first(sa, b);
                        assert(t + a[0]->Text_0 + b[0]->Text_0 =~= t + (a[0]->Text_0 + b[0]->Text_0));
                    } else {
                        assert(mt_join(a, b) =~= a + b);
                        assert(mt_join(sa, b) =~= sa + b);
                        assert(mt_join(a, b).subrange(1, mt_join(a, b).len() as int) =~= b);
                        assert(mt_step(h, mt_join(a, b)) =~= mt_join(sa, b));
                    }
                } else {
                    lemma_join_rest(a, b);
                    lemma_join_rest(sa, b);
                    assert(sa.subrange(1, sa.len() as int) =~= a1);
                    let j = mt_join(a, b);
                    let js = mt_join(sa, b);
                    assert(js[0] == sa[0]);
                    assert(j[0] == a[0]);
                    assert(mt_step(h, j) =~= seq![RawNode::Text(t + a[0]->Text_0)] + j.subrange(1, j.len() as int));
                    assert(js =~= seq![js[0]] + js.subrange(1, js.len() as int));
                }
            } else {
                let sa = mt_step(h, a);
                assert(sa == seq![RawNode::Text(t)] + a);
                lemma_join_first(sa, b);
                lemma_join_rest(sa, b);
                assert(sa.subrange(1, sa.len() as int) =~= a);
                let js = mt_join(sa, b);
                assert(js =~= seq![js[0]] + js.subrange(1, js.len() as int));
            }
        },
        _ => {
            let sa = seq![h] + a;
            assert(mt_step(h, a) == sa);
            if a.len() == 0 {
                assert(mt_join(sa, b) =~= sa + b);
                assert(sa + b =~= seq![h] + b);
            } else {
                lemma_join_rest(sa, b);
                lemma_join_first(sa, b);
                assert(sa.subrange(1, sa.len() as int) =~= a);
                let js = mt_join(sa, b);
                assert(js =~= seq![js[0]] + js.subrange(1, js.len() as int));
            }
        },
    }
}

/// `merge_text` of a concatenation joins the parts' (`mt_join`).
pub proof fn lemma_mt_append(a: Seq<RawNode>, b: Seq<RawNode>)
    ensures
        merge_text(a + b) == mt_join(merge_text(a), merge_text(b)),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        lemma_join_first(merge_text(a), merge_text(b));
    } else {
        let a1 = a.subrange(1, a.len() as int);
        lemma_mt_append(a1, b);
        lemma_mt_unfold(a + b);
        lemma_mt_unfold(a);
        assert((a + b).subrange(1, (a + b).len() as int) =~= a1 + b);
        assert((a + b)[0] == a[0]);
        lemma_step_join(a[0], merge_text(a1), merge_text(b));
    }
}

/// Lists with the same `merge_text`, concatenated, have the same `merge_text`.
pub proof fn lemma_mt_cong(a1: Seq<RawNode>, a2: Seq<RawNode>, b1: Seq<RawNode>, b2: Seq<RawNode>)
    requires
        merge_text(a1) == merge_text(a2),
        merge_text(b1) == merge_text(b2),
    ensures
        merge_text(a1 + b1) == merge_text(a2 + b2),
{
    lemma_mt_append(a1, b1);
    lemma_mt_append(a2, b2);
}

} // verus!
