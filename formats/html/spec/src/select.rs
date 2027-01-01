//! `<selectedcontent>`, which a browser fills with a copy of the chosen `option` of its `select`, and with
//! `multiple` with copies of them all (§4.10.7, §4.10.10 and §4.10.17). The parser makes the copies itself: when
//! an `option` or a `selectedcontent` goes into the page, and when an `option` or a `select` is closed.
//!
//! The standard keeps for each `option` and each `selectedcontent` which `select` it belongs to ("cached nearest
//! ancestor select element", "cached select", "disabled"), and updates this whenever the element or an
//! ancestor of it is put somewhere, or taken out. So it always follows from the tree, and here it is read from
//! there: [`Nodes::nearest_select`] and [`Nodes::reflected`].
//!
//! Which options are chosen does not follow from the tree alone, because it matters in which order they came.
//! [`Selects`] has that, and the updates that wait.

use crate::builder::Builder;
#[cfg(verus_only)]
use crate::chars::{digit, whitespace};
use crate::tree::Nodes;
#[cfg(verus_only)]
use crate::tree::{Element, Location, Namespace, NodeData, html_in, names, value};
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// What the standard keeps for `select` and `option` elements while it parses. It is not part of the result.
pub struct Selects {
    /// The `option` elements whose "selectedness" is true (§4.10.10).
    pub selected: Set<nat>,
    /// The `select` elements whose "pending selectedcontent update" is true (§4.10.7).
    pub pending: Set<nat>,
    /// The microtasks: the `select` elements whose pending update is to be performed, in order.
    pub queue: Seq<nat>,
    /// The sizes of all nodes together that were made by copying ([`Nodes::size`]).
    pub copied: nat,
    /// How often the steps of this module were taken for an element. Each time may need a look at the whole
    /// tree, so this is what the promise on the parser's work counts. Nothing else depends on it.
    pub turns: nat,
}

impl Selects {
    /// The element `e` is created as the node `id`: for an `option`, "its selectedness must be set to true if the
    /// element has a selected attribute" (§4.10.10).
    pub open spec fn created(self, e: Element, id: nat) -> Selects {
        if html_in(e, names(seq!["option"])) && value(e.attributes, "selected") is Some {
            Selects { selected: self.selected.insert(id), ..self }
        } else {
            self
        }
    }

    pub open spec fn turn(self) -> Selects {
        Selects { turns: self.turns + 1, ..self }
    }
}

/// `s` starts with a number whose digits so far have the value `v`. What is after the digits is ignored.
pub open spec fn number_from(s: Seq<u32>, v: nat) -> nat
    decreases s.len(),
{
    if s.len() > 0 && digit(s[0]) {
        number_from(s.subrange(1, s.len() as int), 10 * v + (s[0] - 0x30) as nat)
    } else {
        v
    }
}

/// "The rules for parsing non-negative integers" (§2.3.4.2). `None` is an error.
pub open spec fn non_negative(s: Seq<u32>) -> Option<nat>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else {
        let rest = s.subrange(1, s.len() as int);
        if whitespace(s[0] as int) {
            non_negative(rest)
        } else if s[0] == 0x2D || s[0] == 0x2B {
            // "-", with which the value is less than zero unless it is zero, or "+"
            if rest.len() == 0 || !digit(rest[0]) || (s[0] == 0x2D && number_from(rest, 0) != 0) {
                None
            } else {
                Some(number_from(rest, 0))
            }
        } else if digit(s[0]) {
            Some(number_from(s, 0))
        } else {
            None
        }
    }
}

impl Nodes {
    // Reading.

    pub open spec fn has(self, id: nat, attribute: &'static str) -> bool {
        match self.element(id) {
            Some(e) => value(e.attributes, attribute) is Some,
            None => false,
        }
    }

    /// The `select` element `id` "has the multiple attribute".
    pub open spec fn multiple(self, id: nat) -> bool {
        self.has(id, "multiple")
    }

    /// The nodes `todo` and their descendants, in tree order. `n` bounds how many there are, as in
    /// [`Nodes::first_marker`].
    pub open spec fn descendants(self, todo: Seq<nat>, n: nat) -> Seq<nat>
        decreases n,
    {
        if n == 0 || todo.len() == 0 {
            Seq::empty()
        } else {
            seq![todo[0]] + self.descendants(
                self.children(todo[0]) + todo.subrange(1, todo.len() as int),
                (n - 1) as nat,
            )
        }
    }

    /// Going up from `id`, at most `n` steps: the first ancestor that is one of the elements `set`.
    pub open spec fn above(self, id: nat, n: nat, set: Seq<Seq<u32>>) -> Option<nat>
        decreases n,
    {
        if n == 0 {
            None
        } else {
            match self.parent(id) {
                None => None,
                Some(p) => if self.is_html(p, set) {
                    Some(p)
                } else {
                    self.above(p, (n - 1) as nat, set)
                },
            }
        }
    }

    /// "Get the nearest ancestor select" of `id` (§4.10.10), looking at most `n` steps up. `grouped` says that
    /// "ancestorOptgroup is not null".
    pub open spec fn nearest_from(self, id: nat, n: nat, grouped: bool) -> Option<nat>
        decreases n,
    {
        if n == 0 {
            None
        } else {
            match self.parent(id) {
                None => None,
                Some(p) => if self.is_html(p, names(seq!["datalist", "hr", "option", "selectedcontent"])) {
                    None
                } else if self.is_html(p, names(seq!["optgroup"])) {
                    if grouped {
                        None
                    } else {
                        self.nearest_from(p, (n - 1) as nat, true)
                    }
                } else if self.is_html(p, names(seq!["select"])) {
                    Some(p)
                } else {
                    self.nearest_from(p, (n - 1) as nat, grouped)
                },
            }
        }
    }

    /// The "nearest ancestor select" of the `option` element `id`.
    pub open spec fn nearest_select(self, id: nat) -> Option<nat> {
        self.nearest_from(id, self.at.len(), false)
    }

    /// "An option element is disabled if the following steps return true" (§4.10.10).
    pub open spec fn disabled(self, id: nat) -> bool {
        self.has(id, "disabled") || match self.above(
            id,
            self.at.len(),
            names(seq!["select", "hr", "datalist", "option", "optgroup"]),
        ) {
            Some(p) => self.is_html(p, names(seq!["optgroup"])) && self.has(p, "disabled"),
            None => false,
        }
    }

    /// `id` "has an ancestor optgroup in between itself and" `select`.
    pub open spec fn in_group(self, id: nat, select: nat) -> bool {
        match self.above(id, self.at.len(), names(seq!["select", "optgroup"])) {
            Some(p) => p != select && self.is_html(p, names(seq!["optgroup"])),
            None => false,
        }
    }

    /// "Get the list of options" (§4.10.7) is told here to leave out what is in `id`.
    pub open spec fn closed_to_options(self, id: nat, select: nat) -> bool {
        self.is_html(id, names(seq!["select", "hr", "option", "datalist", "selectedcontent"])) || (
        self.is_html(id, names(seq!["optgroup"])) && self.in_group(id, select))
    }

    /// The loop of the same algorithm, over the nodes `todo` and their descendants, at most `n`.
    pub open spec fn options_from(self, select: nat, todo: Seq<nat>, n: nat) -> Seq<nat>
        decreases n,
    {
        if n == 0 || todo.len() == 0 {
            Seq::empty()
        } else {
            let node = todo[0];
            let rest = todo.subrange(1, todo.len() as int);
            let found = if self.is_html(node, names(seq!["option"])) {
                seq![node]
            } else {
                Seq::empty()
            };
            found + self.options_from(
                select,
                if self.closed_to_options(node, select) {
                    rest
                } else {
                    self.children(node) + rest
                },
                (n - 1) as nat,
            )
        }
    }

    /// The "list of options" of the `select` element `id`.
    pub open spec fn options(self, id: nat) -> Seq<nat> {
        self.options_from(id, self.children(id), self.at.len())
    }

    /// The "display size" of the `select` element `id` (§4.10.7).
    pub open spec fn display_size(self, id: nat) -> nat {
        let size = match self.element(id) {
            Some(e) => match value(e.attributes, "size") {
                Some(v) => non_negative(v),
                None => None,
            },
            None => None,
        };
        match size {
            Some(n) => n,
            None => if self.multiple(id) {
                4
            } else {
                1
            },
        }
    }

    /// "Recalculate a selectedcontent element's disabledness" (§4.10.17) for `id`, looking at most `n` steps
    /// up, where `nearest` is the "nearestSelectAncestor" so far. The result is its "cached select", and
    /// whether it is "disabled".
    pub open spec fn reflected_from(self, id: nat, n: nat, nearest: Option<nat>) -> (Option<nat>, bool)
        decreases n,
    {
        if n == 0 {
            (nearest, false)
        } else {
            match self.parent(id) {
                None => (nearest, false),
                Some(p) => if self.is_html(p, names(seq!["select"])) {
                    if nearest is None {
                        self.reflected_from(p, (n - 1) as nat, Some(p))
                    } else {
                        (nearest, true)
                    }
                } else if self.is_html(p, names(seq!["option", "selectedcontent"])) {
                    (nearest, true)
                } else {
                    self.reflected_from(p, (n - 1) as nat, nearest)
                },
            }
        }
    }

    pub open spec fn reflected(self, id: nat) -> (Option<nat>, bool) {
        self.reflected_from(id, self.at.len(), None)
    }

    /// Of the first `n` nodes of `s`, the "selectedcontent elements whose disabled is false".
    pub open spec fn enabled(self, s: Seq<nat>, n: nat) -> Seq<nat>
        decreases n,
    {
        if n == 0 || n > s.len() {
            Seq::empty()
        } else {
            let before = self.enabled(s, (n - 1) as nat);
            if self.is_html(s[n - 1], names(seq!["selectedcontent"])) && !self.reflected(s[n - 1]).1 {
                before.push(s[n - 1])
            } else {
                before
            }
        }
    }

    /// "A list of select's descendants, in tree order, that are selectedcontent elements whose disabled is
    /// false".
    pub open spec fn contents_of(self, select: nat) -> Seq<nat> {
        let s = self.descendants(self.children(select), self.at.len());
        self.enabled(s, s.len())
    }

    /// One of the first `n` nodes of `s` is one of the elements `set`.
    pub open spec fn one_is(self, s: Seq<nat>, n: nat, set: Seq<Seq<u32>>) -> bool
        decreases n,
    {
        n != 0 && n <= s.len() && (self.is_html(s[n - 1], set) || self.one_is(s, (n - 1) as nat, set))
    }

    /// The first node, going up from `id` at most `n` steps, that has no parent.
    pub open spec fn topmost(self, id: nat, n: nat) -> nat
        decreases n,
    {
        match self.parent(id) {
            Some(p) if n > 0 => self.topmost(p, (n - 1) as nat),
            _ => id,
        }
    }

    // Which options are chosen.

    /// The last of the first `n` of the options `s` "whose selectedness is true".
    pub open spec fn last_selected(self, s: Seq<nat>, n: nat, selected: Set<nat>) -> Option<nat>
        decreases n,
    {
        if n == 0 || n > s.len() {
            None
        } else if selected.contains(s[n - 1]) {
            Some(s[n - 1])
        } else {
            self.last_selected(s, (n - 1) as nat, selected)
        }
    }

    /// The first from the place `i` on.
    pub open spec fn first_selected(self, s: Seq<nat>, i: nat, selected: Set<nat>) -> Option<nat>
        decreases s.len() - i,
    {
        if i >= s.len() {
            None
        } else if selected.contains(s[i as int]) {
            Some(s[i as int])
        } else {
            self.first_selected(s, i + 1, selected)
        }
    }

    /// "firstEnabledOption", from the place `i` on.
    pub open spec fn first_enabled(self, s: Seq<nat>, i: nat) -> Option<nat>
        decreases s.len() - i,
    {
        if i >= s.len() {
            None
        } else if !self.disabled(s[i as int]) {
            Some(s[i as int])
        } else {
            self.first_enabled(s, i + 1)
        }
    }

    /// `selected` without the first `n` of `s`, except for `last`.
    pub open spec fn only(self, s: Seq<nat>, n: nat, last: nat, selected: Set<nat>) -> Set<nat>
        decreases n,
    {
        if n == 0 || n > s.len() {
            selected
        } else {
            let t = self.only(s, (n - 1) as nat, last, selected);
            if s[n - 1] == last {
                t
            } else {
                t.remove(s[n - 1])
            }
        }
    }

    /// "The selectedness setting algorithm" (§4.10.7), given `select`: which options are selected after it. What
    /// it returns is whether that changed.
    pub open spec fn settled(self, select: nat, selected: Set<nat>) -> Set<nat> {
        let s = self.options(select);
        if self.multiple(select) {
            selected
        } else {
            match self.last_selected(s, s.len(), selected) {
                Some(last) => self.only(s, s.len(), last, selected),
                None => match self.first_enabled(s, 0) {
                    Some(first) if self.display_size(select) == 1 => selected.insert(first),
                    _ => selected,
                },
            }
        }
    }
}

/// `e` "is excluded from a selectedcontent" (§4.10.17).
pub open spec fn excluded(nodes: Nodes, id: nat) -> bool {
    nodes.is_html(id, names(seq!["script", "frame", "iframe", "embed", "object"])) || match nodes.element(id) {
        Some(e) => e.namespace == Namespace::Svg && e.name == str("script"),
        None => false,
    }
}

impl Builder {
    /// `id` "is connected" (DOM Standard, §4.2.2). A fragment's nodes go into a `DocumentFragment`, so none of
    /// them is.
    pub open spec fn connected(self, id: nat) -> bool {
        self.context is None && self.nodes.topmost(id, self.nodes.at.len()) == 0
    }

    /// Counts one of [`Selects::turns`].
    pub open spec fn turn(self) -> Builder {
        Builder { selects: self.selects.turn(), ..self }
    }

    // Copying.

    /// "Clone a single node", `id`, and "append copy to parent" (DOM Standard, §4.5). The copy is the node
    /// `nodes.at.len()`, from before. For a `template`, the contents of the copy are the node after it.
    pub open spec fn copy_single(self, id: nat, parent: nat) -> Builder {
        if id >= self.nodes.at.len() {
            self
        } else {
            let new = self.nodes.at.len();
            let data = self.nodes.at[id as int].data;
            let nodes = match data {
                NodeData::Element(e) if e.content is Some => self.nodes.create(
                    NodeData::Element(Element { content: Some(new + 1), ..e }),
                ).create(NodeData::Fragment { host: new }),
                _ => self.nodes.create(data),
            };
            let b = Builder {
                nodes: nodes.insert(new, Location { parent, before: None }),
                selects: Selects {
                    selected: match data {
                        NodeData::Element(e) => self.selects.created(e, new).selected,
                        _ => self.selects.selected,
                    },
                    copied: self.selects.copied + (nodes.size - self.nodes.size) as nat,
                    ..self.selects
                },
                ..self
            };
            b.option_joins(new)
        }
    }

    /// The `option` element insertion steps, for an option inside a copy: its `select`, if it has one, is in the
    /// copy too, and "is not connected" or has no `selectedcontent` that is not disabled. So they only
    /// choose the option.
    pub open spec fn option_joins(self, id: nat) -> Builder {
        if self.nodes.is_html(id, names(seq!["option"])) {
            match self.nodes.nearest_select(id) {
                Some(select) => Builder {
                    selects: Selects {
                        selected: self.nodes.settled(select, self.selects.selected),
                        ..self.selects
                    },
                    ..self
                }.turn(),
                None => self.turn(),
            }
        } else {
            self
        }
    }

    /// "Clone a node", `id`, with all that is in it, into `parent`, "with excludeDescendant set to" [`excluded`]
    /// if `exclude`. It is at most `n` deep, and [`Builder::copy_children`] starts with as many as there are
    /// nodes. So the first case does not come up.
    pub open spec fn copy_node(self, id: nat, parent: nat, n: nat, exclude: bool) -> Builder
        decreases n, 0nat,
    {
        if n == 0 {
            self.turn()
        } else {
            let new = self.nodes.at.len();
            let b = self.copy_single(id, parent);
            // The cloning steps of `template` (§4.12.3), which exclude nothing
            let b = match self.nodes.element(id) {
                Some(Element { content: Some(c), .. }) => {
                    let s = self.nodes.children(c);
                    b.copy_nodes(s, s.len(), new + 1, (n - 1) as nat, false)
                },
                _ => b,
            };
            let s = self.nodes.children(id);
            b.copy_nodes(s, s.len(), new, (n - 1) as nat, exclude)
        }
    }

    /// The same for each of the first `k` nodes of `s`, except those that are excluded.
    pub open spec fn copy_nodes(self, s: Seq<nat>, k: nat, parent: nat, n: nat, exclude: bool) -> Builder
        decreases n, k,
    {
        if k == 0 || k > s.len() {
            self
        } else {
            let b = self.copy_nodes(s, (k - 1) as nat, parent, n, exclude);
            if exclude && excluded(b.nodes, s[k - 1]) {
                b.turn()
            } else {
                b.copy_node(s[k - 1], parent, n, exclude)
            }
        }
    }

    /// "Clone an option's children" (§4.10.17), given `option` and the target `parent`.
    pub open spec fn copy_children(self, option: nat, parent: nat) -> Builder {
        let s = self.nodes.children(option);
        self.copy_nodes(s, s.len(), parent, self.nodes.at.len(), true)
    }

    /// For each of the first `k` options of `s`: its copy, with the copies of its children, is appended to
    /// `parent`. Its selectedness is the one's that it is a copy of.
    pub open spec fn copy_options(self, s: Seq<nat>, k: nat, parent: nat) -> Builder
        decreases k,
    {
        if k == 0 || k > s.len() {
            self
        } else {
            let b = self.copy_options(s, (k - 1) as nat, parent);
            let option = s[k - 1];
            let new = b.nodes.at.len();
            let c = b.copy_single(option, parent);
            Builder {
                selects: Selects {
                    selected: if c.selects.selected.contains(option) {
                        c.selects.selected.insert(new)
                    } else {
                        c.selects.selected.remove(new)
                    },
                    ..c.selects
                },
                ..c
            }.copy_children(option, new)
        }
    }

    /// "Replace all" that is in the `selectedcontent` element `id` (§4.10.17): with copies of the children of the
    /// chosen option of `select`, or, if that is `multiple`, with copies of all its options.
    ///
    /// The standard puts the copies together in a `DocumentFragment` first. Here they go to their place at
    /// once. Nothing looks at it in between, and no option or `selectedcontent` inside `id` belongs to
    /// `select` or can be filled, so that the steps for removing and inserting them do nothing.
    ///
    /// Once the tree is larger than the caller allows, nothing more is copied: the outcome is the limit.
    pub open spec fn refill(self, id: nat, select: nat) -> Builder {
        if self.nodes.size > self.most {
            self
        } else {
            let b = Builder {
                nodes: self.nodes.remove_between(id, 0, self.nodes.children(id).len()),
                ..self.turn()
            };
            let s = b.nodes.options(select);
            if b.nodes.multiple(select) {
                // "Clone multiple options into a selectedcontent"
                b.copy_options(s, s.len(), id)
            } else {
                // "Update a selectedcontent"
                match b.nodes.first_selected(s, 0, b.selects.selected) {
                    Some(option) => b.copy_children(option, id),
                    None => b,
                }
            }
        }
    }

    /// The same for each of the first `k` of `s`.
    pub open spec fn refill_each(self, s: Seq<nat>, k: nat, select: nat) -> Builder
        decreases k,
    {
        if k == 0 || k > s.len() {
            self
        } else {
            self.refill_each(s, (k - 1) as nat, select).refill(s[k - 1], select)
        }
    }

    // Updates.

    /// The "pending selectedcontent update" of `select` is set to false.
    pub open spec fn not_pending(self, select: nat) -> Builder {
        Builder {
            selects: Selects { pending: self.selects.pending.remove(select), ..self.selects },
            ..self
        }
    }

    /// "Update a select's descendant selectedcontent elements" (§4.10.17), for one without `multiple`, and
    /// "clone a select's options into its descendant selectedcontent elements", for one with it. The second
    /// does nothing while the `select` is open.
    ///
    /// The standard also has the first for one with `multiple`, when a script or the user chooses another
    /// option. The parser never does that.
    pub open spec fn update(self, select: nat) -> Builder {
        let b = self.not_pending(select).turn();
        if b.nodes.multiple(select) && b.is_open(select) {
            b
        } else {
            let s = b.nodes.contents_of(select);
            b.refill_each(s, s.len(), select)
        }
    }

    /// "Queue an update of a select's descendant selectedcontent elements" (§4.10.7), in the tree `nodes`.
    ///
    /// If a microtask for the same `select` waits already, a second would do nothing, and is left out.
    pub open spec fn queue_update(self, nodes: Nodes, select: nat) -> Builder {
        let s = nodes.descendants(nodes.children(select), nodes.at.len());
        if (nodes.multiple(select) && self.is_open(select)) || self.selects.pending.contains(select)
            || !nodes.one_is(s, s.len(), names(seq!["selectedcontent"])) {
            self
        } else {
            Builder {
                selects: Selects {
                    pending: self.selects.pending.insert(select),
                    queue: if self.selects.queue.contains(select) {
                        self.selects.queue
                    } else {
                        self.selects.queue.push(select)
                    },
                    ..self.selects
                },
                ..self
            }
        }
    }

    /// "Perform a select's pending selectedcontent update" (§4.10.7).
    pub open spec fn perform(self, select: nat) -> Builder {
        if self.selects.pending.contains(select) {
            self.update(select)
        } else {
            self
        }
    }

    /// The first `n` microtasks.
    pub open spec fn perform_first(self, n: nat) -> Builder
        decreases n,
    {
        if n == 0 || n > self.selects.queue.len() {
            self
        } else {
            self.perform_first((n - 1) as nat).perform(self.selects.queue[n - 1])
        }
    }

    /// "Perform a microtask checkpoint" (§8.1.7.3). A fragment is parsed while a script runs, and then there is
    /// none. Performing these tasks queues no other.
    #[verifier::opaque]
    pub open spec fn checkpoint(self) -> Builder {
        if self.context is Some {
            self
        } else {
            let b = self.perform_first(self.selects.queue.len());
            Builder { selects: Selects { queue: Seq::empty(), ..b.selects }, ..b }
        }
    }

    // When elements are inserted, removed and closed.

    /// "Update an option's nearest ancestor select" (§4.10.10), for the `option` element `id`, which has just come
    /// to belong to `select` in the tree `nodes`, or no longer does; and then, if `queue`, "queue an update"
    /// for it. An option never goes from one `select` to another at once: it is taken out first.
    pub open spec fn option_moved(self, nodes: Nodes, id: nat, select: nat, queue: bool) -> Builder {
        let selected = nodes.settled(select, self.selects.selected);
        let b = Builder { selects: Selects { selected, ..self.selects }, ..self };
        if queue && (selected.contains(id) || selected != self.selects.selected || nodes.multiple(select)) {
            b.queue_update(nodes, select)
        } else {
            b
        }
    }

    /// The insertion steps for the first `n` nodes of `s`, which went into the tree together. `before` is the
    /// tree before that.
    pub open spec fn insertion_steps(self, before: Nodes, s: Seq<nat>, n: nat) -> Builder
        decreases n,
    {
        if n == 0 || n > s.len() {
            self
        } else {
            let b = self.insertion_steps(before, s, (n - 1) as nat);
            let id = s[n - 1];
            let b = if b.nodes.is_html(id, names(seq!["option", "selectedcontent"])) {
                b.turn()
            } else {
                b
            };
            if b.nodes.is_html(id, names(seq!["option"])) {
                // The `option` element insertion steps (§4.10.10)
                match b.nodes.nearest_select(id) {
                    Some(select) if before.nearest_select(id) is None => b.option_moved(
                        b.nodes,
                        id,
                        select,
                        b.connected(id),
                    ),
                    _ => b,
                }
            } else if b.nodes.is_html(id, names(seq!["selectedcontent"])) && b.connected(id) {
                // The `selectedcontent` element insertion steps (§4.10.17)
                match b.nodes.reflected(id) {
                    (Some(select), false) => b.queue_update(b.nodes, select),
                    _ => b,
                }
            } else {
                b
            }
        }
    }

    /// The post-connection steps for the first `n` nodes of `s`.
    pub open spec fn connection_steps(self, s: Seq<nat>, n: nat) -> Builder
        decreases n,
    {
        if n == 0 || n > s.len() {
            self
        } else {
            let b = self.connection_steps(s, (n - 1) as nat);
            let id = s[n - 1];
            let b = if b.nodes.is_html(id, names(seq!["option", "selectedcontent"])) {
                b.turn()
            } else {
                b
            };
            if b.nodes.is_html(id, names(seq!["option"])) && b.connected(id) {
                // The `option` element post-connection steps (§4.10.10)
                match b.nodes.nearest_select(id) {
                    Some(select) if !b.nodes.multiple(select) => b.perform(select),
                    _ => b,
                }
            } else if b.nodes.is_html(id, names(seq!["selectedcontent"])) && b.connected(id) {
                // The `selectedcontent` element post-connection steps (§4.10.17)
                match b.nodes.reflected(id).0 {
                    Some(select) => b.perform(select),
                    None => b,
                }
            } else {
                b
            }
        }
    }

    /// "Insert" the node `id`, which has no parent, at `l` (DOM Standard, §4.2.3).
    #[verifier::opaque]
    pub open spec fn insert_node(self, id: nat, l: Location) -> Builder {
        let b = Builder { nodes: self.nodes.insert(id, l), ..self };
        let s = b.nodes.descendants(seq![id], b.nodes.at.len());
        b.insertion_steps(self.nodes, s, s.len()).connection_steps(s, s.len())
    }

    /// The removing steps for the first `n` nodes of `s`, which were taken out of the tree together. The tree
    /// was `before`, and is `after`.
    pub open spec fn removing_steps(self, before: Nodes, after: Nodes, s: Seq<nat>, n: nat) -> Builder
        decreases n,
    {
        if n == 0 || n > s.len() {
            self
        } else {
            let b = self.removing_steps(before, after, s, (n - 1) as nat);
            let id = s[n - 1];
            if b.nodes.is_html(id, names(seq!["option"])) {
                // The `option` element removing steps (§4.10.10)
                match before.nearest_select(id) {
                    Some(select) if after.nearest_select(id) is None => b.turn().option_moved(
                        after,
                        id,
                        select,
                        true,
                    ),
                    _ => b.turn(),
                }
            } else {
                b
            }
        }
    }

    /// The same for the node `id` and all in it.
    pub open spec fn removed(self, before: Nodes, after: Nodes, id: nat) -> Builder {
        let s = after.descendants(seq![id], after.at.len());
        self.removing_steps(before, after, s, s.len())
    }

    /// "Remove" the node `id` (DOM Standard, §4.2.3).
    #[verifier::opaque]
    pub open spec fn remove_node(self, id: nat) -> Builder {
        let nodes = self.nodes.remove(id);
        Builder { nodes, ..self.removed(self.nodes, nodes, id) }
    }

    /// The removing steps, when the children of `p` from the place `i` on are removed one after the other, `n` of
    /// them.
    #[verifier::opaque]
    pub open spec fn children_removed(self, p: nat, i: nat, n: nat) -> Builder
        decreases n,
    {
        if n == 0 || i + n > self.nodes.children(p).len() {
            self
        } else {
            let m = (n - 1) as nat;
            self.children_removed(p, i, m).removed(
                self.nodes.remove_between(p, i, i + m),
                self.nodes.remove_between(p, i, i + n),
                self.nodes.children(p)[(i + m) as int],
            )
        }
    }

    /// "Finish parsing the children of" `id` (§13.2.4.2), which has just left the stack of open elements. Only
    /// `option` and `select` elements have steps for it that change the tree.
    #[verifier::opaque]
    pub open spec fn finish(self, id: nat) -> Builder {
        if self.nodes.is_html(id, names(seq!["option"])) {
            // The `option` element children parsed steps (§4.10.10)
            match self.nodes.nearest_select(id) {
                Some(select) if !self.nodes.multiple(select) && self.selects.selected.contains(id) => self.turn().update(
                    select,
                ),
                _ => self.turn(),
            }
        } else if self.nodes.is_html(id, names(seq!["select"])) {
            // The `select` element children parsed steps (§4.10.7)
            if self.nodes.multiple(id) {
                self.update(id)
            } else {
                self.turn()
            }
        } else {
            self
        }
    }
}

} // verus!
