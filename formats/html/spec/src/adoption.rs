//! The adoption agency algorithm, for formatting elements that are not closed in order, and "any other
//! end tag", to which it falls back (§13.2.6.4.7).
//!
//! In `<b>1<p>2</b>3</p>`, the `</b>` closes the outer `<b>` before the `<p>`, and puts a second `<b>`
//! inside the `<p>` around what was there. The steps are the standard's, in its order and with its names.

use crate::builder::Builder;
#[cfg(verus_only)]
use crate::builder::{Entry, entry_of, open_at, special};
#[cfg(verus_only)]
use crate::tokenizer::{Tag, Token};
#[cfg(verus_only)]
use crate::tree::{Location, Namespace, NodeData};
#[cfg(verus_only)]
use crate::tree_errors::Kind;
use vstd::prelude::*;

verus! {

/// Where the inner loop is.
pub struct Inner {
    pub b: Builder,
    pub last_node: nat,
    /// The bookmark: right after this element in the list of active formatting elements, or, with
    /// `None`, where the formatting element is ("bookmarkMoved is false").
    pub bookmark: Option<nat>,
}

/// "Any other end tag": the loop, from the node `n - 1` of the stack down.
pub open spec fn any_other_end_tag_from(b: Builder, tag: Tag, n: nat) -> Builder
    decreases n,
{
    if n == 0 || n > b.open.len() {
        b.fail()
    } else {
        let node = b.open[n - 1];
        if b.nodes.is_html(node, seq![tag.name]) {
            // "Generate implied end tags, except for HTML elements with the same tag name as the token."
            let c = b.implied_end_tags(seq![tag.name]);
            // "If node is not the current node, then this is a parse error. Repeatedly pop … until node
            // has been popped."
            c.error_if(c.open.len() != n, Kind::ElementNotClosed).pop_to((n - 1) as nat)
        } else {
            match b.nodes.element(node) {
                Some(e) => if special(e) {
                    b.unexpected(Token::EndTag(tag))
                } else {
                    any_other_end_tag_from(b, tag, (n - 1) as nat)
                },
                None => b.fail(),
            }
        }
    }
}

/// "Any other end tag".
pub open spec fn any_other_end_tag(b: Builder, tag: Tag) -> Builder {
    any_other_end_tag_from(b, tag, b.open.len())
}

/// The first element in the special category from the place `i` of the stack on.
pub open spec fn furthest_block(b: Builder, i: nat) -> Option<nat>
    decreases b.open.len() - i,
{
    if i >= b.open.len() {
        None
    } else {
        match b.nodes.element(b.open[i as int]) {
            Some(e) if special(e) => Some(i),
            _ => furthest_block(b, i + 1),
        }
    }
}

/// "Create an element for the token for which the element" `id` "was created". The new one is the node
/// `nodes.at.len()`, from before.
pub open spec fn create_again(b: Builder, id: nat) -> Builder {
    match b.nodes.element(id) {
        Some(e) => b.create_element(Namespace::Html, e.name, e.attributes),
        None => b.fail(),
    }
}

/// The inner loop. The last node it handled was at the place `j` of the stack, and `counter` is the
/// innerLoopCounter.
pub open spec fn inner_loop(s: Inner, j: nat, counter: nat, formatting_element: nat) -> Inner
    decreases j,
{
    let b = s.b;
    if j == 0 || j > b.open.len() {
        Inner { b: b.fail(), ..s }
    } else {
        // "Let node be the element immediately above node in the stack of open elements".
        let i = (j - 1) as nat;
        let node = b.open[i as int];
        let counter = counter + 1;
        if node == formatting_element {
            s
        } else {
            let b = if counter > 3 {
                b.forget(node)
            } else {
                b
            };
            match entry_of(b.formatting, b.formatting.len(), node) {
                None => inner_loop(Inner { b: b.close(node), ..s }, i, counter, formatting_element),
                Some(k) => {
                    let new = b.nodes.at.len();
                    let b = create_again(b, node);
                    let b = Builder {
                        formatting: b.formatting.update(k as int, Entry::Element(new)),
                        // "Finish parsing the children of node" does nothing for a formatting element.
                        open: b.open.update(i as int, new),
                        ..b
                    };
                    // "Append lastNode to node", which takes it out of where it was.
                    let b = b.remove_node(s.last_node).insert_node(
                        s.last_node,
                        Location { parent: new, before: None },
                    );
                    let bookmark = match s.bookmark {
                        None => Some(new),
                        moved => moved,
                    };
                    inner_loop(Inner { b, last_node: new, bookmark }, i, counter, formatting_element)
                },
            }
        }
    }
}

/// After the inner loop: puts lastNode at the appropriate place for inserting a node, given the common
/// ancestor.
pub open spec fn place_last_node(b: Builder, last_node: nat, common_ancestor: nat) -> Builder {
    match b.place_for(common_ancestor) {
        None => b.fail(),
        Some(l) => {
            let b = b.remove_node(last_node);
            let nodes = b.nodes;
            // "lastNode is not a host-including inclusive ancestor of target; target is not a Document
            // node, or it does not have an element child; and refNode is null or its parent is target".
            if !nodes.has_ancestor(l.parent, nodes.at.len(), last_node) && !nodes.full_document(l.parent)
                && (l.before is None || nodes.parent(l.before->Some_0) == Some(l.parent)) {
                b.insert_node(last_node, l)
            } else {
                b
            }
        },
    }
}

/// The last steps: a new element takes the children of the furthest block and the place of the formatting
/// element in the list.
pub open spec fn replace_formatting_element(
    b: Builder,
    formatting_element: nat,
    furthest_block: nat,
    bookmark: Option<nat>,
) -> Builder {
    let new = b.nodes.at.len();
    let b = create_again(b, formatting_element);
    // "Remove formattingElement from the list of active formatting elements, and insert newElement into
    // the list … at the position of the aforementioned bookmark."
    let b = match entry_of(b.formatting, b.formatting.len(), formatting_element) {
        None => b.fail(),
        Some(i) => match bookmark {
            None => Builder { formatting: b.formatting.update(i as int, Entry::Element(new)), ..b },
            Some(x) => match entry_of(b.formatting, b.formatting.len(), x) {
                None => b.fail(),
                Some(k) => Builder {
                    formatting: b.formatting.insert(k as int + 1, Entry::Element(new)),
                    ..b
                }.forget(formatting_element),
            },
        },
    };
    // "Remove an element from the stack of open elements given formattingElement, and insert newElement
    // into the stack of open elements immediately below the position of furthestBlock in that stack."
    let b = b.close(formatting_element);
    match open_at(b.open, b.open.len(), furthest_block) {
        None => b.fail(),
        // "Take all of the child nodes of furthestBlock and append them to newElement. Append newElement to
        // furthestBlock." No option gets a select by the first, since newElement is not in the tree yet.
        Some(i) => Builder {
            open: b.open.insert(i as int + 1, new),
            nodes: b.nodes.take_children(furthest_block, new),
            ..b.children_removed(furthest_block, 0, b.nodes.children(furthest_block).len())
        }.insert_node(new, Location { parent: furthest_block, before: None }),
    }
}

/// The outer loop, which runs at most `n` more times.
pub open spec fn outer_loop(b: Builder, tag: Tag, n: nat) -> Builder
    decreases n,
{
    if n == 0 {
        b
    } else {
        match b.formatting_named(b.formatting.len(), tag.name) {
            None => any_other_end_tag(b, tag),
            Some(formatting_element) => match open_at(b.open, b.open.len(), formatting_element) {
                None => b.unexpected(Token::EndTag(tag)).forget(formatting_element),
                Some(i) => if !b.has_node(formatting_element) {
                    b.unexpected(Token::EndTag(tag))
                } else {
                    let b = b.error_if(i + 1 != b.open.len(), Kind::ElementNotClosed);
                    match furthest_block(b, i + 1) {
                        None => b.pop_to(i).forget(formatting_element),
                        Some(j) => if i == 0 {
                            b.fail()
                        } else {
                            let common_ancestor = b.open[i - 1];
                            let block = b.open[j as int];
                            let s = inner_loop(
                                Inner { b, last_node: block, bookmark: None },
                                j,
                                0,
                                formatting_element,
                            );
                            let b = place_last_node(s.b, s.last_node, common_ancestor);
                            outer_loop(
                                replace_formatting_element(b, formatting_element, block, s.bookmark),
                                tag,
                                (n - 1) as nat,
                            )
                        },
                    }
                },
            },
        }
    }
}

/// "Run the adoption agency algorithm for the token".
pub open spec fn adoption_agency(b: Builder, tag: Tag) -> Builder {
    if b.open.len() > 0 && b.current_is(seq![tag.name]) && entry_of(
        b.formatting,
        b.formatting.len(),
        b.open.last(),
    ) is None {
        b.pop()
    } else {
        outer_loop(b, tag, 8)
    }
}

} // verus!
