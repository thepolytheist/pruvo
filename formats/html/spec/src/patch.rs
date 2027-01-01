//! Patching: a `<template for="…">` whose contents are parsed into another part of the tree, where a marker
//! with that name is (§4.12.3, and the tags of `template` in §13.2.6.4.4).

#[cfg(verus_only)]
use crate::builder::{Builder, Mode, Patch, html_integration, mathml_text};
#[cfg(verus_only)]
use crate::tree::{Element, Namespace, NodeData, Nodes, names, position};
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// The first of the first `n` nodes of `s` that is an HTML element with one of the names `set`.
pub open spec fn first_of(nodes: Nodes, s: Seq<nat>, n: nat, set: Seq<Seq<u32>>) -> Option<nat>
    decreases n,
{
    if n == 0 || n > s.len() {
        None
    } else {
        match first_of(nodes, s, (n - 1) as nat, set) {
            Some(x) => Some(x),
            None => if nodes.is_html(s[n - 1], set) {
                Some(s[n - 1])
            } else {
                None
            },
        }
    }
}

/// "The body element" of the document (§3.1.3): "the first of the html element's children that is either a
/// body element or a frameset element", if that is a `body` element. A fragment's nodes are in no document
/// that has one.
pub open spec fn body_element(b: Builder) -> Option<nat> {
    if b.context is Some || b.open.len() == 0 {
        None
    } else {
        let s = b.nodes.children(b.open[0]);
        match first_of(b.nodes, s, s.len(), names(seq!["body", "frameset"])) {
            Some(x) if b.nodes.is_html(x, names(seq!["body"])) => Some(x),
            _ => None,
        }
    }
}

/// Where a template that would go into `parent` looks for its marker: "if scope is the body element of its
/// node document and scope is in the stack of open elements, then set scope to its parent".
pub open spec fn patch_scope(b: Builder, parent: nat) -> nat {
    if body_element(b) == Some(parent) && b.is_open(parent) {
        match b.nodes.parent(parent) {
            Some(p) => p,
            None => parent,
        }
    } else {
        parent
    }
}

/// "Let patchTarget be start's parent": the element that is there, where the contents are parsed. For the
/// node that stands for the place where a fragment goes, that is the fragment context element. For the
/// contents of a template, `None`.
pub open spec fn patch_target(b: Builder, target: nat) -> Option<Element> {
    if b.context is Some && target == 1 {
        b.context
    } else {
        b.nodes.element(target)
    }
}

/// "Resolve a parser context namespace" (§13.2.4.2). A `template` element has no children of its own, but
/// can be the fragment context element, with the HTML namespace as its template content namespace.
pub open spec fn context_namespace(e: Option<Element>) -> Namespace {
    match e {
        Some(e) if !html_integration(e) => e.namespace,
        _ => Namespace::Html,
    }
}

/// The marker `start` is a range that goes to the node that this gives: to itself for a `<?marker>`, and for a
/// `<?start>` to its `<?end>`, or to the end of its parent.
pub open spec fn marker_end(nodes: Nodes, start: nat) -> Option<nat> {
    if nodes.instruction(start) == Some(str("marker")) {
        Some(start)
    } else {
        match nodes.parent(start) {
            Some(p) => {
                let s = nodes.children(p);
                match nodes.matching_end(s, position(s, s.len(), start) + 1, 0) {
                    Some(i) if i < s.len() => Some(s[i as int]),
                    _ => None,
                }
            },
            None => None,
        }
    }
}

/// Removes what is between the markers `start` and `end` in `p`, or from `start` to the end of `p`.
pub open spec fn clear_range(b: Builder, p: nat, start: nat, end: Option<nat>) -> Builder {
    let s = b.nodes.children(p);
    let i = position(s, s.len(), start) + 1;
    let j = match end {
        Some(end) => position(s, s.len(), end),
        None => s.len(),
    };
    Builder {
        nodes: b.nodes.remove_between(p, i, j),
        ..if i <= j {
            b.children_removed(p, i, (j - i) as nat)
        } else {
            b
        }
    }
}

/// `e` "is a MathML annotation-xml element or a MathML text integration point", which no patch goes into.
pub open spec fn refuses_patch(e: Option<Element>) -> bool {
    match e {
        Some(e) => mathml_text(e) || (e.namespace == Namespace::MathMl && e.name == str(
            "annotation-xml",
        )),
        None => false,
    }
}

/// "Prepare content patching" given `scope` and the new `template` element, whose `for` attribute has the
/// value `name`, and then "push a template insertion mode" in the place of the one that was pushed. `None`
/// is the result false.
pub open spec fn prepare_patch(b: Builder, template: nat, scope: nat, name: Seq<u32>) -> Option<Builder> {
    if name.len() == 0 {
        None
    } else {
        match b.nodes.first_marker(b.nodes.children(scope), b.nodes.at.len(), name) {
            None => None,
            Some(start) => match b.nodes.parent(start) {
                // Not reached: a marker that was found is a descendant of `scope`, so it has a parent.
                None => None,
                Some(target) => {
                    let e = patch_target(b, target);
                    let end = marker_end(b.nodes, start);
                    let namespace = context_namespace(e);
                    if refuses_patch(e) {
                        None
                    } else {
                        let mode = if namespace == Namespace::Html {
                            Mode::InTemplate
                        } else {
                            Mode::InBody
                        };
                        Some(
                            Builder {
                                patches: b.patches.push(
                                    Patch { template, target, start, end, namespace },
                                ),
                                ..if end == Some(start) {
                                    b
                                } else {
                                    clear_range(b, target, start, end)
                                }
                            }.pop_template_mode().push_template_mode(mode).switch(mode),
                        )
                    }
                },
            },
        }
    }
}

/// `s` without the last of its first `n` that is for the template `id`.
pub open spec fn without_patch(s: Seq<Patch>, n: nat, id: nat) -> Seq<Patch>
    decreases n,
{
    if n == 0 || n > s.len() {
        s
    } else if s[n - 1].template == id {
        s.remove(n - 1)
    } else {
        without_patch(s, (n - 1) as nat, id)
    }
}

/// At the end tag of "the last template element in the stack of open elements": its markers are removed, "if
/// start's parent is not null" and "if end is not null and end's parent is not null", and its insertion
/// target and its markers are set to null.
pub open spec fn end_patch(b: Builder) -> Builder {
    match b.last_open(b.open.len(), names(seq!["template"])) {
        None => b,
        Some(i) => match b.patch(b.open[i as int]) {
            None => b,
            Some(p) => {
                let nodes = b.nodes.remove(p.start);
                Builder {
                    nodes: match p.end {
                        Some(end) => nodes.remove(end),
                        None => nodes,
                    },
                    patches: without_patch(b.patches, b.patches.len(), p.template),
                    ..b
                }
            },
        },
    }
}

} // verus!
