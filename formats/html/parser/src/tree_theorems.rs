//! The theorem statements of the HTML parser (`formats/html/docs/0004-tree-theorems.md`), written before the
//! parser and its proofs. Those of the tokenizer are in [`crate::theorems`].
//!
//! `parse_total` is proven in [`crate::parse`], and `t4a_size`, `t4a_monotone` and `trees_ok` in
//! [`crate::bounds`]. The entry points of [`crate::parse`] promise the others:
//!
//! ```text
//! pub fn parse(x: &[u8], options: &OptionsX) -> (r: (ParsedX, Ghost<nat>))
//!     requires x@.len() <= usize::MAX / 2,
//!     ensures parse_contract(spec_bytes(x@, options_view(*options)), decode(x@), x@.len(), options_view(*options), r.0, r.1@)
//!
//! pub fn parse_characters(x: &[u32], options: &OptionsX) -> (r: (ParsedX, Ghost<nat>))
//!     requires x@.len() <= usize::MAX / 2,
//!     ensures parse_contract(spec_characters(x@, options_view(*options)), x@, x@.len(), options_view(*options), r.0, r.1@)
//! ```
//!
//! The requirement holds for every slice Rust can make (`isize::MAX` bytes at most), but Verus does not
//! know that. So the theorems cover every input. The ghost `nat` is the step count, erased from the
//! compiled parser.
//!
//! T1 (memory safety), T2 (no panics) and T3 (termination) are properties of the crate, checked by
//! `scripts/check-parser.sh` and Verus.

#[cfg(verus_only)]
use crate::tree_result::{ParsedX, parsed_view};
#[cfg(verus_only)]
use pruvo_core::machine::{Next, after};
#[cfg(verus_only)]
use pruvo_html_spec::builder::Builder;
#[cfg(verus_only)]
use pruvo_html_spec::document::{
    Limits, Options, Outcome, Tree, machine, spec_bytes, spec_characters, start, take_token,
    the_end,
};
#[cfg(verus_only)]
use pruvo_html_spec::input::{decode, preprocess};
#[cfg(verus_only)]
use pruvo_html_spec::outcome;
#[cfg(verus_only)]
use pruvo_html_spec::select::Selects;
#[cfg(verus_only)]
use pruvo_html_spec::tree::{NodeData, Nodes, data_size, names};
use vstd::prelude::*;

verus! {

/// **The spec is total.** Every input has an outcome: the standard's algorithm ends, and never asks for
/// something that is not there. `pruvo_html_spec::interp::whole` proves it.
pub open spec fn parse_total() -> bool {
    &&& forall|x: Seq<u32>, o: Options| #[trigger] spec_characters(x, o) is Some
    &&& forall|x: Seq<u8>, o: Options| #[trigger] spec_bytes(x, o) is Some
}

/// **T5, soundness.** If the parser gives a tree, it and the errors are the spec's.
pub open spec fn parse_sound(spec: Option<Outcome>, r: ParsedX) -> bool {
    r is Tree ==> spec == Some(parsed_view(r))
}

/// **T6, completeness.** If the spec gives a tree, the parser gives it, with the same errors.
pub open spec fn parse_complete(spec: Option<Outcome>, r: ParsedX) -> bool {
    spec matches Some(Outcome::Tree(_)) ==> Some(parsed_view(r)) == spec
}

/// **T7, exact.** The parser's outcome is the spec's: the same tree and errors, or the same reason for
/// giving none. It implies T5 and T6, which are stated on their own so that they map to the plan's table.
pub open spec fn parse_exact(spec: Option<Outcome>, r: ParsedX) -> bool {
    Some(parsed_view(r)) == spec
}

/// The constant of `t4a_size`. It comes from the worst case of each step, all at once, so it is loose.
pub const TREE_SIZE_C: u64 = 13_800;

/// The size of what the parser reads: the input of `n` bytes or characters, and the element that a fragment
/// goes into.
pub open spec fn read_size(n: nat, o: Options) -> nat {
    n + match o.fragment {
        Some(c) => data_size(NodeData::Element(c.element)),
        None => 0,
    }
}

/// `TREE_SIZE_C * (n + 1)^2`.
pub open spec fn square(n: nat) -> nat {
    TREE_SIZE_C as nat * ((n + 1) * (n + 1))
}

/// The size of `t` is what it says, is within the limit, and is at most quadratic in the input, but for what
/// was copied into `selectedcontent` elements. Without such an element, nothing was.
pub open spec fn size_ok(t: Tree, n: nat, o: Options) -> bool {
    &&& t.size == nodes_size(t, t.nodes.len())
    &&& t.size <= o.limits.size
    &&& t.size <= square(n) + t.copied
    &&& t.copied > 0 ==> exists|i: nat|
        #[trigger] (Nodes { at: t.nodes, size: t.size }).is_html(i, names(seq!["selectedcontent"]))
}

/// The sizes of the first `n` nodes together.
pub open spec fn nodes_size(t: Tree, n: nat) -> nat
    decreases n,
{
    if n == 0 || n > t.nodes.len() {
        0
    } else {
        nodes_size(t, (n - 1) as nat) + data_size(t.nodes[n - 1].data)
    }
}

/// **T4a, bounded trees.** A tree is no larger than the caller allows, and, whatever the caller allows, at
/// most quadratic in the input, and what was copied. It is not linear: elements that the standard opens again
/// make a small page give a large tree (record 0001, section 5). What is copied into `selectedcontent`
/// elements can double with each `select` inside another's option, in a template there, so only the caller's limit
/// bounds it (record 0006, section 5).
pub open spec fn t4a_size() -> bool {
    &&& forall|x: Seq<u32>, o: Options|
        #[trigger] spec_characters(x, o) matches Some(Outcome::Tree(t)) ==> size_ok(t, x.len(), o)
    &&& forall|x: Seq<u8>, o: Options|
        #[trigger] spec_bytes(x, o) matches Some(Outcome::Tree(t)) ==> size_ok(t, x.len(), o)
}

/// The options `o` with the limits `l`.
pub open spec fn with_limits(o: Options, l: Limits) -> Options {
    Options { limits: l, ..o }
}

/// **T4a, limits only stop.** An input that gives a tree within some limits gives the same tree within any
/// larger ones.
pub open spec fn t4a_monotone() -> bool {
    &&& forall|x: Seq<u32>, o: Options, l: Limits|
        o.limits.nesting <= l.nesting && o.limits.size <= l.size && (#[trigger] spec_characters(x, o) matches Some(Outcome::Tree(_))) ==> #[trigger] spec_characters(x, with_limits(o, l))
            == spec_characters(x, o)
    &&& forall|x: Seq<u8>, o: Options, l: Limits|
        o.limits.nesting <= l.nesting && o.limits.size <= l.size && (#[trigger] spec_bytes(x, o) matches Some(Outcome::Tree(_))) ==> #[trigger] spec_bytes(x, with_limits(o, l))
            == spec_bytes(x, o)
}

/// The children of the node `i` name nodes, each of them once, and each of them names `i` as its parent.
/// Only the document, an element and the contents of a template have any.
pub open spec fn children_ok(t: Tree, i: int) -> bool {
    let s = t.nodes[i].children;
    &&& s.no_duplicates()
    &&& forall|k: int|
        0 <= k < s.len() ==> #[trigger] s[k] < t.nodes.len() && t.nodes[s[k] as int].parent == Some(
            i as nat,
        )
    &&& s.len() > 0 ==> t.nodes[i].data is Document || t.nodes[i].data is Element
        || t.nodes[i].data is Fragment
}

/// The parent of the node `i` names a node that has `i` among its children.
pub open spec fn parent_ok(t: Tree, i: int) -> bool {
    t.nodes[i].parent matches Some(p) ==> p < t.nodes.len() && t.nodes[p as int].children.contains(
        i as nat,
    )
}

/// The first node, and no other, is the document. A `template` element and its contents name each other.
/// Neither the document nor such contents have a parent.
pub open spec fn data_ok(t: Tree, i: int) -> bool {
    match t.nodes[i].data {
        NodeData::Document => i == 0 && t.nodes[i].parent is None,
        NodeData::Fragment { host } => t.nodes[i].parent is None && host < t.nodes.len()
            && (t.nodes[host as int].data matches NodeData::Element(e) && e.content == Some(i as nat)),
        NodeData::Element(e) => i != 0 && (e.content matches Some(c) ==> c < t.nodes.len()
            && t.nodes[c as int].data == NodeData::Fragment { host: i as nat }),
        _ => i != 0,
    }
}

/// `depth` gives each node a number that is larger than that of the node above it, which is its parent or,
/// for the contents of a template, the template. So no node is inside itself.
pub open spec fn depths_ok(t: Tree, depth: Seq<nat>) -> bool {
    &&& depth.len() == t.nodes.len()
    &&& forall|i: int|
        0 <= i < t.nodes.len() ==> (#[trigger] (Nodes { at: t.nodes, size: t.size }).up(i as nat) matches Some(
            p,
        ) ==> p < depth.len() && depth[p as int] < depth[i])
}

/// The nodes of `t` are a tree, and those outside it are trees of their own.
pub open spec fn tree_ok(t: Tree) -> bool {
    &&& t.root < t.nodes.len()
    &&& forall|i: int|
        #![trigger t.nodes[i]]
        0 <= i < t.nodes.len() ==> children_ok(t, i) && parent_ok(t, i) && data_ok(t, i)
    &&& exists|depth: Seq<nat>| #[trigger] depths_ok(t, depth)
}

/// **A tree is a tree.** A program that goes from the root to the children, and to the contents of
/// templates, never meets a name without a node, nor the same node twice, and comes to an end.
pub open spec fn trees_ok() -> bool {
    &&& forall|x: Seq<u32>, o: Options|
        #[trigger] spec_characters(x, o) matches Some(Outcome::Tree(t)) ==> tree_ok(t)
    &&& forall|x: Seq<u8>, o: Options|
        #[trigger] spec_bytes(x, o) matches Some(Outcome::Tree(t)) ==> tree_ok(t)
}

// The work.

/// The tree builder after the step of the machine from `b`.
pub open spec fn next(x: Seq<u32>, b: Builder) -> Builder {
    if b.tokenizer.emitted.len() > 0 {
        take_token(b)
    } else {
        Builder { tokenizer: outcome::turn(x, b.tokenizer), ..b }
    }
}

/// What the tree builder has of the steps for `select` elements if it ends as `c`: if it was within the limits and
/// stopped, what the standard does at the end is part of it.
pub open spec fn last_selects(limits: Limits, c: Builder) -> Selects {
    if c.nodes.size <= limits.size && c.open.len() <= limits.nesting && c.stopped {
        the_end(c).selects
    } else {
        c.selects
    }
}

/// The machine on the input `x` ends from `b`, and has `s` of the steps for `select` elements then. There is only
/// one such `s`, since the machine goes only one way, and there is one from the start, since it ends.
pub open spec fn ends_with(x: Seq<u32>, limits: Limits, b: Builder, s: Selects) -> bool {
    exists|n: nat|
        (#[trigger] after(machine(x, limits), b, n) matches Next::Go(u) && !(machine(x, limits)(u) is Go) && s == last_selects(
            limits,
            next(x, u),
        ))
}

/// How large the tree became, at most, while the parser worked on an input of size `n`. If the parser gives
/// a tree, that is the tree's size. Otherwise it is within the limit, and quadratic in the input, and larger
/// only by what was copied.
pub open spec fn reached(spec: Option<Outcome>, n: nat, limits: Limits, copied: nat) -> nat {
    match spec {
        Some(Outcome::Tree(t)) => t.size,
        _ => copied + if limits.size <= square(n) {
            limits.size
        } else {
            square(n)
        },
    }
}

/// The constant of `parse_work`: at most 100,000 steps for each thing that an operation looks at, 61,500
/// operations for each character, and 61,642 things for each unit of the input and the tree, and a little for
/// the tokenizer. Each is a worst case that the others exclude, so it is very loose.
pub const PARSE_WORK_C: u64 = 379_100_000_000_000;

/// `steps` is within `PARSE_WORK_C * (n + r + 1) * (n + s + 1)`, for an input of size `n`, where the steps for
/// `select` elements were taken `r` times, and the tree reached the size `s`.
pub open spec fn work_ok(n: nat, r: nat, s: nat, steps: nat) -> bool {
    steps <= PARSE_WORK_C as nat * ((n + r + 1) * (n + s + 1))
}

/// **T4b, bounded work.** The parser takes a number of steps within a constant times
/// `(n + r + 1) * (n + s + 1)`, whatever the outcome, for an input of size `n`, where `s` is the size that the
/// tree reached, and `r` is how often the standard's steps for `select` elements were taken
/// ([`Selects::turns`]). A page without an `option`, a `select` or a `selectedcontent` element has none of them,
/// and then the work is at most quadratic in the input, unless the tree itself is larger than the input. A
/// step is one loop iteration or one recursive call, and allocating or growing a buffer by `k` elements costs
/// `k`, so this bounds the memory too.
///
/// One factor is for the tokens, and for those steps. The other is for what each can make the parser look
/// through: the open elements, the list of active formatting elements, and the nodes.
///
/// Here, `x` is the characters of the input. What uses something left out is not parsed at all.
pub open spec fn parse_work(spec: Option<Outcome>, x: Seq<u32>, n: nat, o: Options, steps: nat) -> bool {
    match spec {
        Some(Outcome::Unsupported(_)) => work_ok(n, 0, 0, steps),
        _ => exists|s: Selects| #[trigger]
            ends_with(preprocess(x), o.limits, start(o), s) && work_ok(n, s.turns, reached(spec, n, o.limits, s.copied), steps),
    }
}

/// What the parser promises, where `spec` is the spec's outcome for an input of `n` bytes or characters with
/// the options `o`. The characters are `x`.
pub open spec fn parse_contract(spec: Option<Outcome>, x: Seq<u32>, n: nat, o: Options, r: ParsedX, steps: nat) -> bool {
    &&& parse_sound(spec, r)
    &&& parse_complete(spec, r)
    &&& parse_exact(spec, r)
    &&& parse_work(spec, x, read_size(n, o), o, steps)
}

} // verus!
