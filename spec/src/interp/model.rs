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
        misc_before_root: seq![Misc::Comment(a())],
        root: element(a(), kids),
        misc_after_root: Seq::empty(),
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
        misc_before_root: Seq::empty(),
        root: element(a(), seq![inner]),
        misc_after_root: Seq::empty(),
    };
    assert(!inv_document(doc));
}

/// `1.0`, `1.10`, `UTF-8`, `8bit`, `2.0`, `1.` and `1.x` as code points.
pub open spec fn v1_0() -> Chars {
    seq![0x31u32, 0x2E, 0x30]
}

pub open spec fn v1_10() -> Chars {
    seq![0x31u32, 0x2E, 0x31, 0x30]
}

pub open spec fn utf_8() -> Chars {
    seq![0x55u32, 0x54, 0x46, 0x2D, 0x38]
}

pub open spec fn decl(version: Chars, encoding: Option<Chars>) -> XmlDeclaration {
    XmlDeclaration { version, encoding, standalone: Some(true) }
}

proof fn example_xml_declarations_matching_the_productions() {
    assert(inv_xml_declaration(decl(v1_0(), None)));
    assert(inv_xml_declaration(decl(v1_10(), Some(utf_8()))));
    let doc = Document {
        xml_declaration: Some(decl(v1_0(), Some(utf_8()))),
        misc_before_root: Seq::empty(),
        root: element(a(), Seq::empty()),
        misc_after_root: Seq::empty(),
    };
    assert(inv_document(doc));
}

proof fn example_xml_declarations_violating_the_productions() {
    // VersionNum ::= '1.' [0-9]+
    assert(!inv_xml_declaration(decl(seq![0x32u32, 0x2E, 0x30], None)));  // 2.0
    assert(!inv_xml_declaration(decl(seq![0x31u32, 0x2E], None)));  // 1.
    let one_x = seq![0x31u32, 0x2E, 0x78];  // 1.x
    assert(!(0x30 <= one_x[2] && one_x[2] <= 0x39));
    assert(!inv_xml_declaration(decl(one_x, None)));
    // EncName ::= [A-Za-z] ([A-Za-z0-9._] | '-')*
    assert(!inv_xml_declaration(decl(v1_0(), Some(seq![0x38u32, 0x62, 0x69, 0x74]))));  // 8bit
    let utf_space_8 = seq![0x55u32, 0x54, 0x46, 0x20, 0x38];  // "UTF 8"
    assert(utf_space_8[3] == 0x20);
    assert(!inv_xml_declaration(decl(v1_0(), Some(utf_space_8))));
    // A document carrying a bad declaration is not well-shaped.
    let doc = Document {
        xml_declaration: Some(decl(seq![0x32u32, 0x2E, 0x30], None)),
        misc_before_root: Seq::empty(),
        root: element(a(), Seq::empty()),
        misc_after_root: Seq::empty(),
    };
    assert(!inv_document(doc));
}

} // verus!
