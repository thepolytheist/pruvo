//! Proofs about the data model in [`crate::model`]: worked examples showing that the shape
//! invariants accept well-shaped trees and reject each kind of ill-shaped one. They guard
//! against an invariant that is accidentally always true (or always false).

#[cfg(verus_only)]
use crate::model::*;
use vstd::prelude::*;

verus! {

pub open spec fn a() -> Chars {
    seq![0x61u32]
}

pub open spec fn name(local: Chars) -> Name {
    Name { namespace: None, local, prefix: None }
}

pub open spec fn element(local: Chars, children: Seq<Node>) -> Element {
    Element {
        name: name(local),
        attributes: Seq::empty(),
        namespace_attributes: Seq::empty(),
        in_scope_namespaces: Seq::empty(),
        children,
    }
}

/// [`inv_children`] means what its documentation says: every child is well-shaped, and no
/// two adjacent children are both text. Reviewers can read this statement instead of the
/// recursive definition.
pub proof fn lemma_inv_children_iff(cs: Seq<Node>)
    ensures
        inv_children(cs) == ((forall|i: int| 0 <= i < cs.len() ==> #[trigger] inv_node(cs[i]))
            && (forall|i: int|
            0 <= i < cs.len() - 1 ==> !(#[trigger] cs[i] is Text && cs[i + 1] is Text))),
    decreases cs.len(),
{
    if cs.len() > 0 {
        let rest = cs.drop_first();
        lemma_inv_children_iff(rest);
        assert forall|i: int| 1 <= i < cs.len() implies cs[i] == rest[i - 1] by {}
        if inv_children(cs) {
            assert forall|i: int| 0 <= i < cs.len() implies #[trigger] inv_node(cs[i]) by {
                if i > 0 {
                    assert(inv_node(rest[i - 1]));
                }
            }
            assert forall|i: int| 0 <= i < cs.len() - 1 implies !(#[trigger] cs[i] is Text
                && cs[i + 1] is Text) by {
                if i > 0 {
                    assert(!(rest[i - 1] is Text && rest[i] is Text));
                }
            }
        } else {
            if (forall|i: int| 0 <= i < cs.len() ==> #[trigger] inv_node(cs[i])) && (forall|i: int|
                0 <= i < cs.len() - 1 ==> !(#[trigger] cs[i] is Text && cs[i + 1] is Text)) {
                assert(inv_node(cs[0]));
                assert forall|i: int| 0 <= i < rest.len() implies #[trigger] inv_node(rest[i]) by {
                    assert(inv_node(cs[i + 1]));
                }
                assert forall|i: int| 0 <= i < rest.len() - 1 implies !(#[trigger] rest[i] is Text
                    && rest[i + 1] is Text) by {
                    assert(!(cs[i + 1] is Text && cs[i + 2] is Text));
                }
                if cs.len() >= 2 {
                    assert(!(cs[0] is Text && cs[1] is Text));
                }
            }
        }
    }
}

proof fn example_well_shaped_tree() {
    // Fuel counts nested unfoldings across both functions: 5 list cells + 1 element.
    reveal_with_fuel(inv_node, 8);
    reveal_with_fuel(inv_children, 8);
    // <a>a<a/>a<!--a--></a>
    let comment = Node::Misc(Misc::Comment(a()));
    let leaf = Node::Element(element(a(), Seq::empty()));
    let kids = seq![Node::Text(a()), leaf, Node::Text(a()), comment];
    assert(kids.drop_first() =~= seq![leaf, Node::Text(a()), comment]);
    assert(kids.drop_first().drop_first() =~= seq![Node::Text(a()), comment]);
    assert(kids.drop_first().drop_first().drop_first() =~= seq![comment]);
    assert(seq![comment].drop_first() =~= Seq::<Node>::empty());
    assert(inv_children(kids));
    let doc = Document {
        xml_declaration: None,
        prolog: seq![Misc::Comment(a())],
        root: element(a(), kids),
        epilog: Seq::empty(),
    };
    assert(inv_document(doc));
    assert(document_children(doc).len() == 2);
}

proof fn example_empty_text_is_rejected() {
    reveal_with_fuel(inv_node, 2);
    reveal_with_fuel(inv_children, 2);
    let kids = seq![Node::Text(Seq::empty())];
    assert(!inv_children(kids));
}

proof fn example_adjacent_text_is_rejected() {
    reveal_with_fuel(inv_node, 2);
    reveal_with_fuel(inv_children, 2);
    let kids = seq![Node::Text(a()), Node::Text(a())];
    assert(!inv_children(kids));
}

proof fn example_bad_shape_deep_in_the_tree_is_rejected() {
    reveal_with_fuel(inv_node, 4);
    reveal_with_fuel(inv_children, 4);
    // <a><a></a></a> where the inner element holds an empty text node
    let inner = Node::Element(element(a(), seq![Node::Text(Seq::empty())]));
    let doc = Document {
        xml_declaration: None,
        prolog: Seq::empty(),
        root: element(a(), seq![inner]),
        epilog: Seq::empty(),
    };
    assert(!inv_document(doc));
}

} // verus!
