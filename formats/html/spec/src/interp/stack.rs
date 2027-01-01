//! What holds of the tree builder's memory between tokens, and that each operation of [`crate::builder`]
//! keeps it. The proofs of the insertion modes, in [`super::modes`], are made of these.
//!
//! The proofs look at the stack of open elements only as a sequence of a few classes of elements
//! ([`kinds`]), and at the rest through [`good`].

#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::foreign::at_foreign_template;
#[cfg(verus_only)]
use crate::interp::copies::*;
#[cfg(verus_only)]
use crate::interp::tags::*;
#[cfg(verus_only)]
use crate::tokenizer::*;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

// The nodes.

/// What the proofs need of an element. It never changes.
pub open spec fn kind(n: Nodes, id: nat) -> Option<(Namespace, Seq<u32>, Option<nat>)> {
    match n.element(id) {
        Some(e) => Some((e.namespace, e.name, e.content)),
        None => None,
    }
}

/// `m` is `n` with more nodes, or with nodes in other places: its elements are the same.
pub open spec fn grows(n: Nodes, m: Nodes) -> bool {
    &&& n.at.len() <= m.at.len()
    &&& forall|id: nat| id < n.at.len() ==> #[trigger] kind(m, id) == kind(n, id)
}

/// The class of the node `id`. Elements of SVG and MathML are like any other.
pub open spec fn class_of(n: Nodes, id: nat) -> Class {
    match n.element(id) {
        Some(e) => if e.namespace == Namespace::Html {
            class(e.name)
        } else {
            Class::Other
        },
        None => Class::Other,
    }
}

/// What holds of every node: a template has its contents, and once there is a `head` element, the head
/// element pointer is set.
pub open spec fn nodes_ok(n: Nodes, head: Option<nat>) -> bool {
    forall|id: nat| #[trigger]
        class_of(n, id) is Template || class_of(n, id) is Head ==> {
            &&& class_of(n, id) is Template ==> n.element(id)->Some_0.content is Some
            &&& class_of(n, id) is Head ==> head is Some
        }
}

pub proof fn lemma_kind_class(n: Nodes, m: Nodes, id: nat)
    requires
        kind(m, id) == kind(n, id),
    ensures
        class_of(m, id) == class_of(n, id),
        m.element(id) is Some <==> n.element(id) is Some,
{
}

pub proof fn lemma_grows_trans(a: Nodes, b: Nodes, c: Nodes)
    requires
        grows(a, b),
        grows(b, c),
    ensures
        grows(a, c),
{
    assert forall|id: nat| id < a.at.len() implies #[trigger] kind(c, id) == kind(a, id) by {
        assert(kind(b, id) == kind(a, id));
    }
}

/// Moving nodes about, and adding text, makes no element.
pub open spec fn moves(n: Nodes, m: Nodes) -> bool {
    &&& n.at.len() <= m.at.len()
    &&& forall|id: nat| #[trigger] kind(m, id) == kind(n, id)
}

proof fn lemma_set_children(n: Nodes, id: nat, s: Seq<nat>)
    ensures
        moves(n, n.set_children(id, s)),
        n.set_children(id, s).at.len() == n.at.len(),
{
}

proof fn lemma_set_parent(n: Nodes, id: nat, p: Option<nat>)
    ensures
        moves(n, n.set_parent(id, p)),
        n.set_parent(id, p).at.len() == n.at.len(),
{
}

pub proof fn lemma_insert_node(n: Nodes, id: nat, l: Location)
    ensures
        moves(n, n.insert(id, l)),
        n.insert(id, l).at.len() == n.at.len(),
{
    let s = n.children(l.parent);
    let c = s.insert(place_in(s, l.before) as int, id);
    lemma_set_children(n, l.parent, c);
    lemma_set_parent(n.set_children(l.parent, c), id, Some(l.parent));
    let m = n.set_children(l.parent, c);
    assert forall|x: nat| #[trigger] kind(n.insert(id, l), x) == kind(n, x) by {
        assert(kind(m, x) == kind(n, x));
    }
}

pub proof fn lemma_remove_node(n: Nodes, id: nat)
    ensures
        moves(n, n.remove(id)),
        n.remove(id).at.len() == n.at.len(),
{
    if let Some(p) = n.parent(id) {
        let s = n.children(p);
        let c = s.remove(position(s, s.len(), id) as int);
        let m = n.set_children(p, c);
        lemma_set_children(n, p, c);
        lemma_set_parent(m, id, None);
        assert forall|x: nat| #[trigger] kind(n.remove(id), x) == kind(n, x) by {
            assert(kind(m, x) == kind(n, x));
        }
    }
}

proof fn lemma_clear_parents(n: Nodes, s: Seq<nat>, k: nat)
    ensures
        moves(n, n.clear_parents(s, k)),
        n.clear_parents(s, k).at.len() == n.at.len(),
    decreases k,
{
    if k > 0 && k <= s.len() {
        let m = n.clear_parents(s, (k - 1) as nat);
        lemma_clear_parents(n, s, (k - 1) as nat);
        lemma_set_parent(m, s[k - 1], None);
        assert forall|x: nat| #[trigger] kind(n.clear_parents(s, k), x) == kind(n, x) by {
            assert(kind(m, x) == kind(n, x));
        }
    }
}

pub proof fn lemma_remove_between(n: Nodes, p: nat, i: nat, j: nat)
    ensures
        moves(n, n.remove_between(p, i, j)),
        n.remove_between(p, i, j).at.len() == n.at.len(),
{
    let s = n.children(p);
    if i <= j <= s.len() {
        let gone = s.subrange(i as int, j as int);
        let m = n.clear_parents(gone, gone.len());
        lemma_clear_parents(n, gone, gone.len());
        lemma_set_children(m, p, s.subrange(0, i as int) + s.subrange(j as int, s.len() as int));
        lemma_moves_trans(n, m, n.remove_between(p, i, j));
    }
}

proof fn lemma_set_parents(n: Nodes, s: Seq<nat>, k: nat, p: nat)
    ensures
        moves(n, n.set_parents(s, k, p)),
        n.set_parents(s, k, p).at.len() == n.at.len(),
    decreases k,
{
    if k > 0 && k <= s.len() {
        let m = n.set_parents(s, (k - 1) as nat, p);
        lemma_set_parents(n, s, (k - 1) as nat, p);
        lemma_set_parent(m, s[k - 1], Some(p));
        assert forall|x: nat| #[trigger] kind(n.set_parents(s, k, p), x) == kind(n, x) by {
            assert(kind(m, x) == kind(n, x));
        }
    }
}

pub proof fn lemma_take_children(n: Nodes, from: nat, to: nat)
    ensures
        moves(n, n.take_children(from, to)),
        n.take_children(from, to).at.len() == n.at.len(),
{
    let s = n.children(from);
    let a = n.set_parents(s, s.len(), to);
    let b = a.set_children(from, Seq::empty());
    lemma_set_parents(n, s, s.len(), to);
    lemma_set_children(a, from, Seq::empty());
    lemma_set_children(b, to, s);
    assert forall|x: nat| #[trigger] kind(n.take_children(from, to), x) == kind(n, x) by {
        assert(kind(b, x) == kind(a, x));
        assert(kind(a, x) == kind(n, x));
    }
}

/// A new node that is not an element.
pub proof fn lemma_create_node(n: Nodes, d: NodeData)
    requires
        !(d is Element),
    ensures
        moves(n, n.create(d)),
        n.create(d).at.len() == n.at.len() + 1,
{
    assert forall|x: nat| #[trigger] kind(n.create(d), x) == kind(n, x) by {
        if x < n.at.len() {
            assert(n.create(d).at[x as int] == n.at[x as int]);
        }
    }
}

pub proof fn lemma_moves_trans(a: Nodes, b: Nodes, c: Nodes)
    requires
        moves(a, b),
        moves(b, c),
    ensures
        moves(a, c),
{
    assert forall|x: nat| #[trigger] kind(c, x) == kind(a, x) by {
        assert(kind(b, x) == kind(a, x));
    }
}

pub proof fn lemma_insert_character_node(n: Nodes, l: Location, c: u32)
    ensures
        moves(n, n.insert_character(l, c)),
{
    let s = n.children(l.parent);
    let i = place_in(s, l.before);
    if 0 < i <= s.len() && s[i - 1] < n.at.len() && n.at[s[i - 1] as int].data is Text {
    } else {
        let m = n.create(NodeData::Text(seq![c]));
        lemma_create_node(n, NodeData::Text(seq![c]));
        lemma_insert_node(m, n.at.len(), l);
        lemma_moves_trans(n, m, m.insert(n.at.len(), l));
    }
}

pub proof fn lemma_add_attributes(n: Nodes, id: nat, a: Seq<NodeAttribute>, k: nat)
    ensures
        moves(n, n.add_attributes(id, a, k)),
    decreases k,
{
    if k > 0 && k <= a.len() {
        let m = n.add_attributes(id, a, (k - 1) as nat);
        lemma_add_attributes(n, id, a, (k - 1) as nat);
        assert forall|x: nat| #[trigger] kind(n.add_attributes(id, a, k), x) == kind(n, x) by {
            assert(kind(m, x) == kind(n, x));
        }
    }
}

// The stack, as classes.

pub open spec fn kinds_of(n: Nodes, open: Seq<nat>) -> Seq<Class> {
    Seq::new(open.len(), |i: int| class_of(n, open[i]))
}

/// The stack of open elements, as classes.
pub open spec fn kinds(b: Builder) -> Seq<Class> {
    kinds_of(b.nodes, b.open)
}

/// How many templates are open.
pub open spec fn templates(s: Seq<Class>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        templates(s.drop_last()) + if s.last() is Template {
            1nat
        } else {
            0
        }
    }
}

/// If `s[i]` is a `head` element, a template follows.
pub open spec fn heavy(c: Class) -> bool {
    c is Cell || c is Table || c is Template
}

/// How many cells, tables and templates there are.
pub open spec fn heavies(s: Seq<Class>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        heavies(s.drop_last()) + if heavy(s.last()) {
            1nat
        } else {
            0
        }
    }
}

pub open spec fn head_then(s: Seq<Class>, i: int) -> bool {
    s[i] is Head ==> s[i + 1] is Template
}

/// The stack of an ordinary moment, but for the last element: `html` is at the top and nowhere else, only
/// a template can be open in a `head`, and no `head` or `frameset` is open in a template.
pub open spec fn base(s: Seq<Class>) -> bool {
    &&& s.len() >= 1
    &&& s[0] is Html
    &&& forall|i: int| 1 <= i < s.len() ==> !(#[trigger] s[i] is Html)
    &&& forall|i: int| 0 <= i < s.len() - 1 ==> #[trigger] head_then(s, i)
    &&& forall|i: int, j: int|
        0 <= j < i < s.len() && (#[trigger] s[i] is Head || s[i] is Frameset) ==> !(
        #[trigger] s[j] is Template)
}

/// The same, and the current node is not a `head` element.
pub open spec fn calm(s: Seq<Class>) -> bool {
    base(s) && !(s.last() is Head)
}

pub open spec fn no_template(s: Seq<Class>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> !(#[trigger] s[i] is Template)
}

/// The class ends table scope.
pub open spec fn ends_table_scope(c: Class) -> bool {
    c is Html || c is Template || c is Table
}

/// The last `td` or `th` is at `k`, and it is in table scope.
pub open spec fn cell_at(s: Seq<Class>, k: int) -> bool {
    &&& 0 < k < s.len()
    &&& s[k] is Cell
    &&& forall|j: int| k < j < s.len() ==> !ends_table_scope(#[trigger] s[j])
}

/// "The stack of open elements has a td or th element in table scope."
pub open spec fn cell(s: Seq<Class>) -> bool {
    exists|k: int| #[trigger] cell_at(s, k)
}

/// What an insertion mode needs of the stack, except the two that return to another.
pub open spec fn fit(m: Mode, s: Seq<Class>, head: Option<nat>) -> bool {
    match m {
        Mode::Initial | Mode::BeforeHtml => s.len() == 0 && head is None,
        Mode::BeforeHead => calm(s) && no_template(s) && head is None,
        Mode::AfterHead => calm(s) && no_template(s) && head is Some,
        Mode::InFrameset => calm(s) && no_template(s),
        Mode::InHead => base(s) && s.last() is Head,
        Mode::InHeadNoscript => s.len() >= 2 && s.last() is Noscript && base(s.drop_last())
            && s.drop_last().last() is Head,
        Mode::InCell => calm(s) && cell(s),
        Mode::Text | Mode::InTableText => false,
        _ => calm(s),
    }
}

/// The current insertion mode has what it needs of the stack.
pub open spec fn mode_fits(b: Builder) -> bool {
    let s = kinds(b);
    match b.mode {
        Mode::Text => s.len() >= 1 && !(b.original_mode is Initial || b.original_mode is BeforeHtml) && fit(
            b.original_mode,
            s.drop_last(),
            b.head,
        ) && html_last(b) && plain(s.last()),
        Mode::InTableText => calm(s) && (b.original_mode is InTable || b.original_mode is InTableBody
            || b.original_mode is InRow) && html_last(b) && b.open.len() > 1 && !at_foreign_template(b),
        m => fit(m, s, b.head),
    }
}

/// The current node is an HTML element.
pub open spec fn html_last(b: Builder) -> bool {
    b.open.len() > 0 && (b.nodes.element(b.open.last()) matches Some(e) && e.namespace
        == Namespace::Html)
}

pub open spec fn plain(c: Class) -> bool {
    c is Other || c is Noscript || c is Implied
}

/// A mode that the stack of template insertion modes can hold.
pub open spec fn template_mode(m: Mode) -> bool {
    m is InTemplate || m is InTable || m is InColumnGroup || m is InTableBody || m is InRow || m is InBody
}

pub open spec fn early(m: Mode) -> bool {
    m is Initial || m is BeforeHtml || m is BeforeHead
}

/// Each entry of the list of active formatting elements is a marker or a formatting element.
pub open spec fn list_ok(n: Nodes, s: Seq<Entry>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> entry_ok(n, #[trigger] s[i])
}

pub open spec fn entry_ok(n: Nodes, x: Entry) -> bool {
    match x {
        Entry::Marker => true,
        Entry::Element(id) => n.element(id) matches Some(e) && e.namespace == Namespace::Html && class(
            e.name,
        ) is Other,
    }
}

pub open spec fn open_ok(n: Nodes, s: Seq<nat>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> n.element(#[trigger] s[i]) is Some
}

/// The fragment goes into an HTML element other than `html`, or into SVG or MathML.
pub open spec fn elsewhere(b: Builder) -> bool {
    b.context matches Some(e) && !(e.namespace == Namespace::Html && class(e.name) is Html)
}

/// The fragment goes into a `template` element.
pub open spec fn in_template_context(b: Builder) -> bool {
    b.context_is(names(seq!["template"]))
}

/// What holds whatever the insertion mode is.
pub open spec fn core(b: Builder) -> bool {
    &&& !b.broken
    &&& nodes_ok(b.nodes, b.head)
    &&& open_ok(b.nodes, b.open)
    &&& list_ok(b.nodes, b.formatting)
    &&& templates(kinds(b)) <= b.template_modes.len()
    &&& in_template_context(b) ==> templates(kinds(b)) < b.template_modes.len()
    &&& forall|i: int|
        0 <= i < b.template_modes.len() ==> template_mode(#[trigger] b.template_modes[i])
}

/// The same, with what the insertion mode needs of the rest.
pub open spec fn good(b: Builder) -> bool {
    &&& core(b)
    &&& b.mode is InTemplate || (b.mode is Text && b.original_mode is InTemplate)
        ==> b.template_modes.len() > 0
    &&& b.head is None ==> early(b.mode) || elsewhere(b)
}

/// `c` is `b` with other nodes, another stack and another list, and nothing else that matters here.
pub open spec fn rest(b: Builder, c: Builder) -> bool {
    c == Builder {
        nodes: c.nodes,
        open: c.open,
        formatting: c.formatting,
        errors: c.errors,
        frameset_ok: c.frameset_ok,
        acknowledged: c.acknowledged,
        selects: c.selects,
        skip_newline: c.skip_newline,
        foster_parenting: c.foster_parenting,
        table_characters: c.table_characters,
        quirks: c.quirks,
        ..b
    }
}

/// `c` comes after `b` in an ordinary mode, and everything still holds.
pub open spec fn stays(b: Builder, c: Builder) -> bool {
    &&& rest(b, c)
    &&& good(c)
    &&& grows(b.nodes, c.nodes)
    &&& calm(kinds(c))
    &&& templates(kinds(c)) <= templates(kinds(b))
    &&& heavies(kinds(c)) <= heavies(kinds(b))
}

/// The same, and a table cell that was open is still open.
pub open spec fn keeps(b: Builder, c: Builder) -> bool {
    &&& stays(b, c)
    &&& cell(kinds(b)) ==> cell(kinds(c))
}

pub proof fn lemma_keeps_trans(a: Builder, b: Builder, c: Builder)
    requires
        keeps(a, b),
        keeps(b, c),
    ensures
        keeps(a, c),
{
    lemma_grows_trans(a.nodes, b.nodes, c.nodes);
}

pub proof fn lemma_keeps_self(b: Builder)
    requires
        good(b),
        calm(kinds(b)),
    ensures
        keeps(b, b),
{
}

/// If the elements are the same, so is the stack.
pub proof fn lemma_kinds_grow(n: Nodes, m: Nodes, open: Seq<nat>)
    requires
        grows(n, m),
        open_ok(n, open),
    ensures
        kinds_of(m, open) == kinds_of(n, open),
        open_ok(m, open),
{
    assert forall|i: int| 0 <= i < open.len() implies class_of(m, open[i]) == class_of(n, open[i])
        && m.element(#[trigger] open[i]) is Some by {
        assert(kind(m, open[i]) == kind(n, open[i]));
    }
    assert(kinds_of(m, open) =~= kinds_of(n, open));
}

pub proof fn lemma_list_grow(n: Nodes, m: Nodes, s: Seq<Entry>)
    requires
        grows(n, m),
        list_ok(n, s),
    ensures
        list_ok(m, s),
{
    assert forall|i: int| 0 <= i < s.len() implies entry_ok(m, #[trigger] s[i]) by {
        assert(entry_ok(n, s[i]));
        if let Entry::Element(id) = s[i] {
            assert(kind(m, id) == kind(n, id));
        }
    }
}

/// Moving nodes about changes nothing here.
pub proof fn lemma_moved(b: Builder, c: Builder)
    requires
        good(b),
        c == (Builder { nodes: c.nodes, ..b }),
        moves(b.nodes, c.nodes),
    ensures
        good(c),
        kinds(c) == kinds(b),
        grows(b.nodes, c.nodes),
{
    lemma_kinds_grow(b.nodes, c.nodes, b.open);
    lemma_list_grow(b.nodes, c.nodes, b.formatting);
    assert forall|id: nat| #[trigger]
        class_of(c.nodes, id) is Template || class_of(c.nodes, id) is Head implies {
        &&& class_of(c.nodes, id) is Template ==> c.nodes.element(id)->Some_0.content is Some
        &&& class_of(c.nodes, id) is Head ==> b.head is Some
    } by {
        assert(kind(c.nodes, id) == kind(b.nodes, id));
        assert(class_of(b.nodes, id) == class_of(c.nodes, id));
    }
}

// Changing the classes.

pub proof fn lemma_no_template(s: Seq<Class>)
    ensures
        templates(s) == 0 <==> no_template(s),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        lemma_no_template(t);
        assert(forall|i: int| 0 <= i < t.len() ==> t[i] == #[trigger] s[i]);
        if no_template(t) && !(s.last() is Template) {
            assert(no_template(s));
        }
        if no_template(s) {
            assert(no_template(t));
            assert(!(s[s.len() - 1] is Template));
        }
    }
}

/// Pushes an element of any class.
pub proof fn lemma_push_any(s: Seq<Class>, c: Class)
    requires
        base(s),
        s.last() is Head ==> c is Template,
        !(c is Html),
        c is Head || c is Frameset ==> no_template(s),
    ensures
        base(s.push(c)),
        s.push(c).drop_last() == s,
        c is Cell ==> cell(s.push(c)),
{
    let t = s.push(c);
    assert(t.drop_last() =~= s);
    assert forall|i: int| 0 <= i < t.len() - 1 implies #[trigger] head_then(t, i) by {
        if i < s.len() - 1 {
            assert(head_then(s, i));
        }
    }
    if c is Cell {
        assert(cell_at(t, s.len() as int));
    }
}

pub proof fn lemma_templates_push(s: Seq<Class>, c: Class)
    ensures
        templates(s.push(c)) == templates(s) + if c is Template {
            1nat
        } else {
            0
        },
        heavies(s.push(c)) == heavies(s) + if heavy(c) {
            1nat
        } else {
            0
        },
{
    assert(s.push(c).drop_last() =~= s);
}

/// The first `k` classes have no more templates.
pub proof fn lemma_templates_prefix(s: Seq<Class>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        templates(s.subrange(0, k)) <= templates(s),
        forall|j: int| k <= j < s.len() && #[trigger] s[j] is Template ==> templates(s.subrange(0, k))
            < templates(s),
        heavies(s.subrange(0, k)) <= heavies(s),
        forall|j: int| k <= j < s.len() && heavy(#[trigger] s[j]) ==> heavies(s.subrange(0, k)) < heavies(s),
    decreases s.len() - k,
{
    if k == s.len() {
        assert(s.subrange(0, k) =~= s);
    } else {
        lemma_templates_prefix(s, k + 1);
        assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));
    }
}

/// Two stacks with the same first `k` classes, and no template after them, have as many templates.
pub proof fn lemma_templates_same(s: Seq<Class>, t: Seq<Class>, k: int)
    requires
        0 <= k <= s.len(),
        k <= t.len(),
        s.subrange(0, k) == t.subrange(0, k),
        forall|j: int| k <= j < t.len() ==> !heavy(#[trigger] t[j]),
    ensures
        templates(t) <= templates(s),
        heavies(t) <= heavies(s),
    decreases t.len(),
{
    if t.len() == k {
        assert(t.subrange(0, k) =~= t);
        lemma_templates_prefix(s, k);
    } else {
        assert(t.drop_last().subrange(0, k) =~= t.subrange(0, k));
        lemma_templates_same(s, t.drop_last(), k);
    }
}

/// `t` is `s` with other elements from the place `k` on, none of which the proofs tell apart, except that
/// a `frameset` may still be there.
pub open spec fn retops(s: Seq<Class>, t: Seq<Class>, k: int) -> bool {
    &&& 1 <= k <= s.len()
    &&& k <= t.len()
    &&& s.subrange(0, k) == t.subrange(0, k)
    &&& forall|j: int| k <= j < s.len() ==> !(#[trigger] s[j] is Template)
    &&& forall|j: int|
        k <= j < t.len() ==> (plain(#[trigger] t[j]) || (t[j] is Frameset && no_template(s)))
}

pub proof fn lemma_retops(s: Seq<Class>, t: Seq<Class>, k: int)
    requires
        calm(s),
        retops(s, t, k),
    ensures
        calm(t),
        templates(t) <= templates(s),
        heavies(t) <= heavies(s),
        (forall|j: int| k <= j < s.len() ==> !(#[trigger] s[j] is Cell)) && cell(s) ==> cell(t),
{
    lemma_templates_same(s, t, k);
    assert forall|j: int| 0 <= j < k implies s[j] == t[j] by {
        assert(s.subrange(0, k)[j] == t.subrange(0, k)[j]);
    }
    assert(!(s[k - 1] is Head)) by {
        if k < s.len() {
            assert(head_then(s, k - 1));
            assert(!(s[k] is Template));
        }
    }
    assert forall|i: int| 0 <= i < t.len() - 1 implies #[trigger] head_then(t, i) by {
        if i < k - 1 {
            assert(head_then(s, i));
        } else if i == k - 1 {
        } else {
            assert(plain(t[i]) || t[i] is Frameset);
        }
    }
    if (forall|j: int| k <= j < s.len() ==> !(#[trigger] s[j] is Cell)) && cell(s) {
        let c = choose|c: int| cell_at(s, c);
        assert(c < k);
        assert(cell_at(t, c));
    }
}

/// Pushes an element that the proofs do not tell apart.
pub proof fn lemma_push_plain(s: Seq<Class>, c: Class)
    requires
        calm(s),
        plain(c),
    ensures
        calm(s.push(c)),
        templates(s.push(c)) == templates(s),
        heavies(s.push(c)) == heavies(s),
        cell(s) ==> cell(s.push(c)),
        s.push(c).drop_last() == s,
{
    let t = s.push(c);
    assert(t.drop_last() =~= s);
    assert(s.subrange(0, s.len() as int) =~= t.subrange(0, s.len() as int));
    lemma_retops(s, t, s.len() as int);
    lemma_templates_push(s, c);
}

/// Takes an element that the proofs do not tell apart out of the middle.
pub proof fn lemma_remove_plain(s: Seq<Class>, i: int)
    requires
        calm(s),
        0 <= i < s.len(),
        plain(s[i]),
    ensures
        calm(s.remove(i)),
        templates(s.remove(i)) == templates(s),
        heavies(s.remove(i)) == heavies(s),
        cell(s) ==> cell(s.remove(i)),
{
    let t = s.remove(i);
    lemma_templates_remove(s, i);
    assert(head_then(s, i - 1));
    assert forall|j: int| 0 <= j < t.len() - 1 implies #[trigger] head_then(t, j) by {
        if j < i - 1 {
            assert(head_then(s, j));
        } else if j >= i {
            assert(head_then(s, j + 1));
        }
    }
    assert forall|a: int, b: int|
        0 <= b < a < t.len() && (#[trigger] t[a] is Head || t[a] is Frameset) implies !(
    #[trigger] t[b] is Template) by {
        let a2 = if a < i {
            a
        } else {
            a + 1
        };
        let b2 = if b < i {
            b
        } else {
            b + 1
        };
        assert(t[a] == s[a2] && t[b] == s[b2]);
    }
    if cell(s) {
        let c = choose|c: int| cell_at(s, c);
        assert(cell_at(
            t,
            if c < i {
                c
            } else {
                c - 1
            },
        ));
    }
}

pub proof fn lemma_templates_remove(s: Seq<Class>, i: int)
    requires
        0 <= i < s.len(),
        !heavy(s[i]),
    ensures
        templates(s.remove(i)) == templates(s),
        heavies(s.remove(i)) == heavies(s),
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.remove(i) =~= s.drop_last());
    } else {
        lemma_templates_remove(s.drop_last(), i);
        assert(s.remove(i).drop_last() =~= s.drop_last().remove(i));
    }
}

// Names and scopes.

/// What the four kinds of scope do with the classes.
pub proof fn lemma_ends_scope(s: Scope, e: Element)
    ensures
        e.namespace == Namespace::Html && ends_table_scope(class(e.name)) ==> ends_scope(s, e),
        e.namespace == Namespace::Html && class(e.name) is Cell && !(s is Table) ==> ends_scope(s, e),
        s is Table && ends_scope(s, e) ==> e.namespace == Namespace::Html && ends_table_scope(
            class(e.name),
        ),
{
    class_is();
    set_applet_caption_html_10();
    set_html_table_template();
}

/// Elements of these classes are special.
pub proof fn lemma_special(e: Element)
    ensures
        e.namespace == Namespace::Html && !(class(e.name) is Other || class(e.name) is Implied) ==> special(e),
{
    class_is();
    set_address_applet_area_83();
}

pub proof fn lemma_is_template(n: Nodes, id: nat)
    ensures
        n.is_html(id, names(seq!["template"])) <==> class_of(n, id) is Template,
{
    class_is();
    set_template();
}

/// `has`, spelled out: where the element is, and what is not after it.
pub proof fn lemma_has(b: Builder, n: nat, set: Seq<Seq<u32>>, s: Scope) -> (k: int)
    requires
        b.has_from(n, set, s),
    ensures
        0 <= k < n <= b.open.len(),
        b.nodes.is_html(b.open[k], set),
        forall|j: int|
            k < j < n ==> !b.nodes.is_html(#[trigger] b.open[j], set) && !ends_table_scope(
                kinds(b)[j],
            ) && (kinds(b)[j] is Cell ==> s is Table),
    decreases n,
{
    let e = b.nodes.element(b.open[n - 1])->Some_0;
    lemma_ends_scope(s, e);
    if html_in(e, set) {
        n - 1
    } else {
        lemma_has(b, (n - 1) as nat, set, s)
    }
}

/// The other way round.
pub proof fn lemma_has_not(b: Builder, n: nat, set: Seq<Seq<u32>>, s: Scope, k: int)
    requires
        0 <= k < n <= b.open.len(),
        open_ok(b.nodes, b.open),
        b.nodes.is_html(b.open[k], set),
        s is Table,
        forall|j: int| k < j < n ==> !ends_table_scope(#[trigger] kinds(b)[j]),
    ensures
        b.has_from(n, set, s),
    decreases n,
{
    assert(b.nodes.element(b.open[n - 1]) is Some);
    let e = b.nodes.element(b.open[n - 1])->Some_0;
    lemma_ends_scope(s, e);
    if k < n - 1 {
        assert(!ends_table_scope(kinds(b)[n - 1]));
        lemma_has_not(b, (n - 1) as nat, set, s, k);
    }
}

/// Where `last_open` finds something.
pub proof fn lemma_last_open(b: Builder, n: nat, set: Seq<Seq<u32>>)
    requires
        n <= b.open.len(),
    ensures
        b.last_open(n, set) matches Some(i) ==> i < n && b.nodes.is_html(b.open[i as int], set)
            && forall|j: int| i < j < n ==> !b.nodes.is_html(#[trigger] b.open[j], set),
        b.last_open(n, set) is None ==> forall|j: int|
            0 <= j < n ==> !b.nodes.is_html(#[trigger] b.open[j], set),
    decreases n,
{
    if n > 0 && !b.nodes.is_html(b.open[n - 1], set) {
        lemma_last_open(b, (n - 1) as nat, set);
    }
}

pub proof fn lemma_open_at(s: Seq<nat>, n: nat, x: nat)
    requires
        n <= s.len(),
    ensures
        open_at(s, n, x) matches Some(i) ==> i < n && s[i as int] == x && forall|j: int|
            i < j < n ==> #[trigger] s[j] != x,
        open_at(s, n, x) is None ==> forall|j: int| 0 <= j < n ==> #[trigger] s[j] != x,
    decreases n,
{
    if n > 0 && s[n - 1] != x {
        lemma_open_at(s, (n - 1) as nat, x);
    }
}

pub proof fn lemma_entry_of(s: Seq<Entry>, n: nat, x: nat)
    requires
        n <= s.len(),
    ensures
        entry_of(s, n, x) matches Some(i) ==> i < n && s[i as int] == Entry::Element(x),
        entry_of(s, n, x) is None ==> forall|j: int|
            0 <= j < n ==> #[trigger] s[j] != Entry::Element(x),
    decreases n,
{
    if n > 0 && s[n - 1] != Entry::Element(x) {
        lemma_entry_of(s, (n - 1) as nat, x);
    }
}

// Taking elements off the stack.

/// `c` is `b` with only the first `k` elements open, except for errors and copies of options.
pub open spec fn cut(b: Builder, c: Builder, k: int) -> bool {
    &&& 0 <= k <= b.open.len()
    &&& c == Builder {
        open: b.open.subrange(0, k),
        errors: c.errors,
        nodes: c.nodes,
        selects: c.selects,
        ..b
    }
    &&& copies(b.nodes, c.nodes)
}

/// An element is the same after other nodes were added.
pub proof fn lemma_same_html(n: Nodes, m: Nodes, id: nat)
    requires
        grows(n, m),
        n.element(id) is Some,
    ensures
        kind(m, id) == kind(n, id),
        class_of(m, id) == class_of(n, id),
        m.element(id) is Some,
        forall|set: Seq<Seq<u32>>| #[trigger] m.is_html(id, set) == n.is_html(id, set),
{
    assert(kind(m, id) == kind(n, id));
}

/// Closing one after the other.
pub proof fn lemma_cut_trans(a: Builder, b: Builder, c: Builder, i: int, k: int)
    requires
        cut(a, b, i),
        cut(b, c, k),
    ensures
        cut(a, c, k),
{
    lemma_copies_trans(a.nodes, b.nodes, c.nodes);
    assert(b.open.subrange(0, k) =~= a.open.subrange(0, k));
}

pub proof fn lemma_cut_self(b: Builder)
    ensures
        cut(b, b, b.open.len() as int),
{
    lemma_moves_copies(b.nodes, b.nodes);
    assert(b.open.subrange(0, b.open.len() as int) =~= b.open);
}

/// Closing the current node.
pub proof fn lemma_pop(b: Builder)
    requires
        b.open.len() > 0,
        open_ok(b.nodes, b.open),
    ensures
        cut(b, b.pop(), b.open.len() - 1),
        b.pop().errors == b.errors,
        open_ok(b.pop().nodes, b.pop().open),
        b.pop().open.len() == b.open.len() - 1,
        forall|j: int| 0 <= j < b.open.len() - 1 ==> #[trigger] b.pop().open[j] == b.open[j],
        forall|j: int, set: Seq<Seq<u32>>|
            0 <= j < b.open.len() - 1 ==> #[trigger] b.pop().nodes.is_html(b.open[j], set)
                == b.nodes.is_html(b.open[j], set),
{
    let c = Builder { open: b.open.drop_last(), ..b };
    lemma_finish(c, b.open.last());
    lemma_copies(b.nodes, b.pop().nodes);
    assert(c.open =~= b.open.subrange(0, b.open.len() - 1));
    assert forall|j: int| 0 <= j < b.open.len() - 1 implies b.pop().nodes.element(
        #[trigger] b.open[j],
    ) is Some by {
        assert(b.nodes.element(b.open[j]) is Some);
        lemma_same_html(b.nodes, b.pop().nodes, b.open[j]);
    }
    assert forall|j: int, set: Seq<Seq<u32>>| 0 <= j < b.open.len() - 1 implies #[trigger] b.pop().nodes.is_html(
        b.open[j],
        set,
    ) == b.nodes.is_html(b.open[j], set) by {
        assert(b.nodes.element(b.open[j]) is Some);
        lemma_same_html(b.nodes, b.pop().nodes, b.open[j]);
    }
}

/// Closing all but the first `n`.
pub proof fn lemma_pop_to(b: Builder, n: nat)
    requires
        n <= b.open.len(),
        open_ok(b.nodes, b.open),
    ensures
        cut(b, b.pop_to(n), n as int),
        b.pop_to(n).errors == b.errors,
    decreases b.open.len(),
{
    if n == b.open.len() {
        lemma_cut_self(b);
    } else {
        lemma_pop(b);
        lemma_pop_to(b.pop(), n);
        lemma_cut_trans(b, b.pop(), b.pop_to(n), b.open.len() - 1, n as int);
    }
}

/// Closing elements keeps everything, whatever they were.
pub proof fn lemma_cut(b: Builder, c: Builder, k: int)
    requires
        good(b),
        cut(b, c, k),
    ensures
        good(c),
        kinds(c) == kinds(b).subrange(0, k),
        rest(b, c),
        grows(b.nodes, c.nodes),
{
    lemma_copies(b.nodes, c.nodes);
    lemma_kinds_grow(b.nodes, c.nodes, b.open);
    lemma_list_grow(b.nodes, c.nodes, b.formatting);
    assert(nodes_ok(c.nodes, b.head));
    assert(kinds(c) =~= kinds_of(c.nodes, b.open).subrange(0, k));
    assert(open_ok(c.nodes, c.open)) by {
        assert forall|i: int| 0 <= i < c.open.len() implies c.nodes.element(#[trigger] c.open[i]) is Some by {
            assert(c.nodes.element(b.open[i]) is Some);
        }
    }
    lemma_templates_prefix(kinds(b), k);
}

/// Closing elements that are no templates.
pub proof fn lemma_cut_calm(b: Builder, c: Builder, k: int)
    requires
        good(b),
        calm(kinds(b)),
        cut(b, c, k),
        k >= 1,
        forall|j: int| k <= j < b.open.len() ==> !(#[trigger] kinds(b)[j] is Template),
    ensures
        stays(b, c),
        kinds(c) == kinds(b).subrange(0, k),
        (forall|j: int| k <= j < b.open.len() ==> !(#[trigger] kinds(b)[j] is Cell)) ==> keeps(b, c),
        no_template(kinds(b)) ==> no_template(kinds(c)),
{
    lemma_cut(b, c, k);
    let s = kinds(b);
    assert(s.subrange(0, k).subrange(0, k) =~= s.subrange(0, k));
    lemma_retops(s, s.subrange(0, k), k);
}

pub proof fn lemma_pop_until(b: Builder, set: Seq<Seq<u32>>, k: int)
    requires
        open_ok(b.nodes, b.open),
        0 <= k < b.open.len(),
        b.nodes.is_html(b.open[k], set),
        forall|j: int| k < j < b.open.len() ==> !b.nodes.is_html(#[trigger] b.open[j], set),
    ensures
        cut(b, b.pop_until(set), k),
        b.pop_until(set).errors == b.errors,
    decreases b.open.len(),
{
    let c = b.pop();
    lemma_pop(b);
    if k < b.open.len() - 1 {
        assert(!b.nodes.is_html(b.open[b.open.len() - 1], set));
        assert(c.open[k] == b.open[k]);
        assert forall|j: int| k < j < c.open.len() implies !c.nodes.is_html(
            #[trigger] c.open[j],
            set,
        ) by {
            assert(c.open[j] == b.open[j]);
        }
        lemma_pop_until(c, set, k);
        lemma_cut_trans(b, c, c.pop_until(set), b.open.len() - 1, k);
    }
}

/// `pop_while` closes only elements of `set` that are not in `except`.
pub proof fn lemma_pop_while(b: Builder, set: Seq<Seq<u32>>, except: Seq<Seq<u32>>) -> (k: int)
    requires
        open_ok(b.nodes, b.open),
    ensures
        cut(b, b.pop_while(set, except), k),
        b.pop_while(set, except).errors == b.errors,
        forall|j: int|
            k <= j < b.open.len() ==> b.nodes.is_html(#[trigger] b.open[j], set) && !b.nodes.is_html(
                b.open[j],
                except,
            ),
    decreases b.open.len(),
{
    if b.open.len() > 0 && b.current_is(set) && !b.current_is(except) {
        let c = b.pop();
        lemma_pop(b);
        let k = lemma_pop_while(c, set, except);
        lemma_cut_trans(b, c, c.pop_while(set, except), b.open.len() - 1, k);
        assert forall|j: int| k <= j < b.open.len() implies b.nodes.is_html(#[trigger] b.open[j], set)
            && !b.nodes.is_html(b.open[j], except) by {
            if j < c.open.len() {
                assert(c.open[j] == b.open[j]);
            }
        }
        k
    } else {
        lemma_cut_self(b);
        b.open.len() as int
    }
}

/// Clears the stack back to the last element of `set`.
pub proof fn lemma_clear_back_to(b: Builder, set: Seq<Seq<u32>>, k: int)
    requires
        open_ok(b.nodes, b.open),
        0 <= k < b.open.len(),
        b.nodes.is_html(b.open[k], set),
        forall|j: int| k < j < b.open.len() ==> !b.nodes.is_html(#[trigger] b.open[j], set),
    ensures
        cut(b, b.clear_back_to(set), k + 1),
        b.clear_back_to(set).errors == b.errors,
    decreases b.open.len(),
{
    if k == b.open.len() - 1 {
        lemma_cut_self(b);
    } else {
        assert(!b.nodes.is_html(b.open[b.open.len() - 1], set));
        let c = b.pop();
        lemma_pop(b);
        assert(c.open[k] == b.open[k]);
        assert forall|j: int| k < j < c.open.len() implies !c.nodes.is_html(
            #[trigger] c.open[j],
            set,
        ) by {
            assert(c.open[j] == b.open[j]);
        }
        lemma_clear_back_to(c, set, k);
        lemma_cut_trans(b, c, c.clear_back_to(set), b.open.len() - 1, k + 1);
    }
}

/// "Generate implied end tags" closes only elements that the proofs do not tell apart.
pub proof fn lemma_implied(b: Builder, except: Seq<Seq<u32>>) -> (k: int)
    requires
        good(b),
        calm(kinds(b)),
    ensures
        1 <= k,
        cut(b, b.implied_end_tags(except), k),
        keeps(b, b.implied_end_tags(except)),
        forall|j: int|
            k <= j < b.open.len() ==> b.nodes.is_html(#[trigger] b.open[j], implied())
                && !b.nodes.is_html(b.open[j], except),
{
    let k = lemma_pop_while(b, implied(), except);
    set_dd_dt_li_10();
    assert forall|j: int| k <= j < b.open.len() implies #[trigger] kinds(b)[j] is Implied by {
        assert(b.nodes.is_html(b.open[j], implied()));
    }
    if k == 0 {
        assert(kinds(b)[0] is Implied);
    }
    lemma_cut_calm(b, b.implied_end_tags(except), k);
    k
}

/// Generates implied end tags and closes an element that the stack has in the scope `s`, for all the
/// ways in which the standard says that. `d` is the builder in between, with an error or without.
pub proof fn lemma_close_between(
    b: Builder,
    set: Seq<Seq<u32>>,
    except: Seq<Seq<u32>>,
    d: Builder,
    s: Scope,
) -> (k: int)
    requires
        good(b),
        calm(kinds(b)),
        b.has(set, s),
        d == (Builder { errors: d.errors, ..b.implied_end_tags(except) }),
        forall|x: Seq<u32>| #![trigger class(x)] set.contains(x) ==> plain(class(x)) || class(x) is Cell,
        forall|x: Seq<u32>|
            #![trigger class(x)]
            set.contains(x) && class(x) is Implied ==> except.contains(x),
    ensures
        1 <= k < b.open.len(),
        cut(b, d.pop_until(set), k),
        stays(b, d.pop_until(set)),
        b.nodes.is_html(b.open[k], set),
        !(s is Table) && (forall|x: Seq<u32>| #![trigger class(x)] set.contains(x) ==> plain(class(x)))
            ==> keeps(b, d.pop_until(set)),
        no_template(kinds(b)) ==> no_template(kinds(d.pop_until(set))),
        forall|j: int| k < j < b.open.len() ==> !b.nodes.is_html(#[trigger] b.open[j], set),
{
    let k = lemma_has(b, b.open.len(), set, s);
    let i = lemma_implied(b, except);
    set_dd_dt_li_10();
    let e = b.nodes.element(b.open[k])->Some_0;
    assert(set.contains(e.name));
    assert(plain(class(e.name)) || class(e.name) is Cell);
    assert(kinds(b)[k] == class(e.name));
    if i <= k {
        assert(b.nodes.is_html(b.open[k], implied()));
        assert(!b.nodes.is_html(b.open[k], except));
        assert(implied().contains(e.name));
        assert(false);
    }
    assert(cut(b, d, i));
    lemma_cut(b, d, i);
    assert forall|j: int| 0 <= j < d.open.len() implies #[trigger] d.open[j] == b.open[j] && d.nodes.is_html(
        d.open[j],
        set,
    ) == b.nodes.is_html(b.open[j], set) by {
        assert(b.nodes.element(b.open[j]) is Some);
        lemma_same_html(b.nodes, d.nodes, b.open[j]);
    }
    assert(d.open[k] == b.open[k]);
    lemma_pop_until(d, set, k);
    let r = d.pop_until(set);
    lemma_cut_trans(b, d, r, i, k);
    assert(cut(b, r, k));
    assert forall|j: int| k <= j < b.open.len() implies !(#[trigger] kinds(b)[j] is Template) && (!(
    s is Table) && plain(class(e.name)) ==> !(kinds(b)[j] is Cell)) by {
        if j > k {
            assert(!b.nodes.is_html(b.open[j], set));
        }
    }
    lemma_cut_calm(b, r, k);
    k
}

/// The three steps that close an element, where the stack has it in the scope `s`.
pub proof fn lemma_close_element(
    b: Builder,
    set: Seq<Seq<u32>>,
    except: Seq<Seq<u32>>,
    s: Scope,
) -> (k: int)
    requires
        good(b),
        calm(kinds(b)),
        b.has(set, s),
        forall|x: Seq<u32>| #![trigger class(x)] set.contains(x) ==> plain(class(x)) || class(x) is Cell,
        forall|x: Seq<u32>|
            #![trigger class(x)]
            set.contains(x) && class(x) is Implied ==> except.contains(x),
    ensures
        1 <= k < b.open.len(),
        cut(b, b.close_element(set, except), k),
        stays(b, b.close_element(set, except)),
        b.nodes.is_html(b.open[k], set),
        !(s is Table) && (forall|x: Seq<u32>| #![trigger class(x)] set.contains(x) ==> plain(class(x)))
            ==> keeps(b, b.close_element(set, except)),
        no_template(kinds(b)) ==> no_template(kinds(b.close_element(set, except))),
        forall|j: int| k < j < b.open.len() ==> !b.nodes.is_html(#[trigger] b.open[j], set),
{
    lemma_close_between(b, set, except, b.implied_end_tags(except).expect_current(set), s)
}

/// "Pop … until" an element "has been popped", where the stack has it in the scope `s`.
pub proof fn lemma_pop_until_scope(b: Builder, set: Seq<Seq<u32>>, s: Scope) -> (k: int)
    requires
        good(b),
        calm(kinds(b)),
        b.has(set, s),
        forall|x: Seq<u32>|
            #![trigger class(x)]
            set.contains(x) ==> !(class(x) is Template || class(x) is Html),
    ensures
        1 <= k < b.open.len(),
        cut(b, b.pop_until(set), k),
        b.pop_until(set).errors == b.errors,
        stays(b, b.pop_until(set)),
        b.nodes.is_html(b.open[k], set),
        !(s is Table) && (forall|x: Seq<u32>| #![trigger class(x)] set.contains(x) ==> plain(class(x)))
            ==> keeps(b, b.pop_until(set)),
{
    let k = lemma_has(b, b.open.len(), set, s);
    let e = b.nodes.element(b.open[k])->Some_0;
    assert(set.contains(e.name));
    assert(kinds(b)[k] == class(e.name));
    lemma_pop_until(b, set, k);
    assert forall|j: int| k <= j < b.open.len() implies !(#[trigger] kinds(b)[j] is Template) && (!(
    s is Table) && plain(class(e.name)) ==> !(kinds(b)[j] is Cell)) by {
        if j > k {
            assert(!b.nodes.is_html(b.open[j], set));
        }
    }
    lemma_cut_calm(b, b.pop_until(set), k);
    k
}

// Creating and inserting nodes.

/// There is a place for every node.
pub proof fn lemma_place_for(b: Builder, target: nat)
    requires
        good(b),
        b.open.len() > 0,
        kinds(b)[0] is Html,
    ensures
        b.place_for(target) is Some,
{
    let set = names(seq!["template", "table"]);
    set_template_table();
    class_is();
    lemma_last_open(b, b.open.len(), set);
    if let Some(i) = b.last_open(b.open.len(), set) {
        assert(kinds(b)[i as int] == class_of(b.nodes, b.open[i as int]));
        lemma_inside_of(b, b.open[i as int], None);
        if i > 0 {
            lemma_inside_of(b, b.open[i - 1], None);
        }
        if let Some(p) = b.nodes.parent(b.open[i as int]) {
            lemma_inside_of(b, p, Some(b.open[i as int]));
        }
    }
    lemma_inside_of(b, target, None);
}

pub proof fn lemma_inside_of(b: Builder, target: nat, before: Option<nat>)
    requires
        good(b),
    ensures
        b.inside_of(target, before) is Some,
{
    lemma_is_template(b.nodes, target);
    if class_of(b.nodes, target) is Template {
        assert(b.nodes.element(target)->Some_0.content is Some);
    }
}

/// The class of a new element.
pub open spec fn new_class(ns: Namespace, name: Seq<u32>) -> Class {
    if ns == Namespace::Html {
        class(name)
    } else {
        Class::Other
    }
}

pub proof fn lemma_create_element(b: Builder, ns: Namespace, name: Seq<u32>, a: Seq<NodeAttribute>)
    requires
        good(b),
        new_class(ns, name) is Head ==> b.head is Some,
    ensures
        ({
            let c = b.create_element(ns, name, a);
            &&& rest(b, c)
            &&& good(c)
            &&& c.open == b.open
            &&& c.formatting == b.formatting
            &&& kinds(c) == kinds(b)
            &&& grows(b.nodes, c.nodes)
            &&& c.nodes.at.len() > b.nodes.at.len()
            &&& c.nodes.element(b.nodes.at.len()) matches Some(e) && e.namespace == ns && e.name == name
            &&& class_of(c.nodes, b.nodes.at.len()) == new_class(ns, name)
        }),
{
    let c = b.create_element(ns, name, a);
    let n = b.nodes;
    let m = c.nodes;
    let id = n.at.len();
    class_is();
    assert(m.at[id as int].data is Element);
    assert forall|x: nat| x < id implies #[trigger] kind(m, x) == kind(n, x) by {
        assert(m.at[x as int] == n.at[x as int]);
    }
    lemma_kinds_grow(n, m, b.open);
    lemma_list_grow(n, m, b.formatting);
    assert forall|x: nat| #[trigger] class_of(m, x) is Template || class_of(m, x) is Head implies {
        &&& class_of(m, x) is Template ==> m.element(x)->Some_0.content is Some
        &&& class_of(m, x) is Head ==> b.head is Some
    } by {
        if x < id {
            assert(kind(m, x) == kind(n, x));
            assert(class_of(n, x) == class_of(m, x));
        } else if x > id {
            assert(m.element(x) is None);
        }
    }
}

/// `insert_element` only moves nodes about, and makes copies of options.
pub proof fn lemma_insert_element(b: Builder, id: nat, l: Option<Location>)
    requires
        good(b),
        l is Some,
    ensures
        ({
            let c = b.insert_element(id, l);
            &&& quiet(b, c)
            &&& rest(b, c)
            &&& good(c)
            &&& c.open == b.open
            &&& c.formatting == b.formatting
            &&& kinds(c) == kinds(b)
            &&& grows(b.nodes, c.nodes)
        }),
{
    lemma_insert_quiet(b, id, l->Some_0);
    lemma_quiet_self(b);
    lemma_quiet(b, b.insert_element(id, l));
}

/// The template insertion modes have one for another template.
pub open spec fn room(b: Builder) -> bool {
    &&& templates(kinds(b)) < b.template_modes.len()
    &&& in_template_context(b) ==> templates(kinds(b)) + 1 < b.template_modes.len()
}

/// Pushes the element `id` onto the stack.
pub proof fn lemma_push(b: Builder, id: nat)
    requires
        good(b),
        b.nodes.element(id) is Some,
        class_of(b.nodes, id) is Template ==> room(b),
    ensures
        good(b.push(id)),
        kinds(b.push(id)) == kinds(b).push(class_of(b.nodes, id)),
{
    assert(kinds(b.push(id)) =~= kinds(b).push(class_of(b.nodes, id)));
    lemma_templates_push(kinds(b), class_of(b.nodes, id));
}

/// Inserts an element and opens it.
pub proof fn lemma_insert(b: Builder, ns: Namespace, name: Seq<u32>, a: Seq<NodeAttribute>)
    requires
        good(b),
        b.open.len() > 0,
        kinds(b)[0] is Html,
        new_class(ns, name) is Head ==> b.head is Some,
        new_class(ns, name) is Template ==> room(b),
    ensures
        ({
            let c = b.insert(ns, name, a);
            &&& rest(b, c)
            &&& good(c)
            &&& c.open == b.open.push(b.nodes.at.len())
            &&& c.formatting == b.formatting
            &&& kinds(c) == kinds(b).push(new_class(ns, name))
            &&& grows(b.nodes, c.nodes)
            &&& c.nodes.element(b.nodes.at.len()) matches Some(e) && e.namespace == ns && e.name == name
        }),
{
    let id = b.nodes.at.len();
    let c = b.create_element(ns, name, a);
    lemma_place_for(b, b.open.last());
    lemma_create_element(b, ns, name, a);
    let d = c.insert_element(id, b.place());
    lemma_insert_element(c, id, b.place());
    assert(kind(d.nodes, id) == kind(c.nodes, id));
    lemma_kind_class(c.nodes, d.nodes, id);
    lemma_grows_trans(b.nodes, c.nodes, d.nodes);
    lemma_push(d, id);
}

/// Inserts an element that the proofs do not tell apart, and opens it.
pub proof fn lemma_insert_plain(b: Builder, ns: Namespace, name: Seq<u32>, a: Seq<NodeAttribute>)
    requires
        good(b),
        calm(kinds(b)),
        plain(new_class(ns, name)),
    ensures
        ({
            let c = b.insert(ns, name, a);
            &&& keeps(b, c)
            &&& c.open == b.open.push(b.nodes.at.len())
            &&& c.formatting == b.formatting
            &&& kinds(c) == kinds(b).push(new_class(ns, name))
            &&& c.nodes.element(b.nodes.at.len()) matches Some(e) && e.namespace == ns && e.name == name
        }),
{
    lemma_insert(b, ns, name, a);
    lemma_push_plain(kinds(b), new_class(ns, name));
}

/// Inserts an element and closes it at once.
pub proof fn lemma_insert_pop(b: Builder, ns: Namespace, name: Seq<u32>, a: Seq<NodeAttribute>)
    requires
        good(b),
        b.open.len() > 0,
        kinds(b)[0] is Html,
        plain(new_class(ns, name)),
    ensures
        ({
            let c = b.insert(ns, name, a).pop();
            &&& rest(b, c)
            &&& good(c)
            &&& c.open == b.open
            &&& c.formatting == b.formatting
            &&& kinds(c) == kinds(b)
            &&& grows(b.nodes, c.nodes)
        }),
{
    lemma_insert(b, ns, name, a);
    let c = b.insert(ns, name, a);
    let d = c.pop();
    lemma_pop(c);
    assert(d.open =~= b.open);
    lemma_cut(c, d, b.open.len() as int);
    lemma_grows_trans(b.nodes, c.nodes, d.nodes);
    assert(kinds(d) =~= kinds(b));
}

pub proof fn lemma_insert_character(b: Builder, c: u32)
    requires
        good(b),
        b.open.len() > 0,
        kinds(b)[0] is Html,
    ensures
        ({
            let d = b.insert_character(c);
            &&& d == Builder { nodes: d.nodes, ..b }
            &&& good(d)
            &&& kinds(d) == kinds(b)
            &&& grows(b.nodes, d.nodes)
        }),
{
    lemma_place_for(b, b.open.last());
    lemma_insert_character_node(b.nodes, b.place()->Some_0, c);
    lemma_moved(b, b.insert_character(c));
}

pub open spec fn misc(t: Token) -> bool {
    t is Comment || t is ProcessingInstruction
}

/// A comment or a processing instruction, at any place.
pub proof fn lemma_insert_misc(b: Builder, t: Token, l: Option<Location>)
    requires
        good(b),
        misc(t),
        l is Some,
    ensures
        ({
            let d = b.insert_misc(t, l);
            &&& d == Builder { nodes: d.nodes, ..b }
            &&& good(d)
            &&& kinds(d) == kinds(b)
            &&& grows(b.nodes, d.nodes)
        }),
{
    let data = match t {
        Token::Comment(s) => NodeData::Comment(s),
        Token::ProcessingInstruction { target, data } => NodeData::ProcessingInstruction { target, data },
        _ => NodeData::Document,
    };
    let m = b.nodes.create(data);
    lemma_create_node(b.nodes, data);
    lemma_insert_node(m, b.nodes.at.len(), l->Some_0);
    lemma_moves_trans(b.nodes, m, m.insert(b.nodes.at.len(), l->Some_0));
    lemma_moved(b, b.insert_misc(t, l));
}

pub proof fn lemma_insert_misc_here(b: Builder, t: Token)
    requires
        good(b),
        misc(t),
        b.open.len() > 0,
        kinds(b)[0] is Html,
    ensures
        ({
            let d = b.insert_misc_here(t);
            &&& d == Builder { nodes: d.nodes, ..b }
            &&& good(d)
            &&& kinds(d) == kinds(b)
            &&& grows(b.nodes, d.nodes)
        }),
{
    lemma_place_for(b, b.open.last());
    lemma_insert_misc(b, t, b.place());
}

// The list of active formatting elements.

pub proof fn lemma_insert_marker(b: Builder)
    requires
        good(b),
    ensures
        good(b.insert_marker()),
        kinds(b.insert_marker()) == kinds(b),
{
}

pub proof fn lemma_clear_formatting(b: Builder)
    requires
        good(b),
    ensures
        good(b.clear_formatting()),
        b.clear_formatting() == (Builder { formatting: b.clear_formatting().formatting, ..b }),
    decreases b.formatting.len(),
{
    if b.formatting.len() > 0 && !(b.formatting.last() is Marker) {
        lemma_clear_formatting(Builder { formatting: b.formatting.drop_last(), ..b });
    }
}

pub proof fn lemma_forget(b: Builder, id: nat)
    requires
        good(b),
    ensures
        good(b.forget(id)),
        b.forget(id) == (Builder { formatting: b.forget(id).formatting, ..b }),
{
    lemma_entry_of(b.formatting, b.formatting.len(), id);
}

proof fn lemma_same_entries(b: Builder, n: nat, e: Element)
    ensures
        forall|i: int|
            0 <= i < b.same_entries(n, e).len() ==> #[trigger] b.same_entries(n, e)[i] < n
                <= b.formatting.len(),
    decreases n,
{
    if n > 0 && n <= b.formatting.len() {
        lemma_same_entries(b, (n - 1) as nat, e);
        let r = b.same_entries((n - 1) as nat, e);
        assert forall|i: int| 0 <= i < b.same_entries(n, e).len() implies #[trigger] b.same_entries(
            n,
            e,
        )[i] < n by {
            if i < r.len() {
                assert(r[i] < n - 1);
            }
        }
    }
}

/// The current node goes into the list.
pub proof fn lemma_push_formatting(b: Builder)
    requires
        good(b),
        b.open.len() > 0,
        entry_ok(b.nodes, Entry::Element(b.open.last())),
    ensures
        good(b.push_formatting()),
        b.push_formatting() == (Builder { formatting: b.push_formatting().formatting, ..b }),
{
    let e = b.nodes.element(b.open.last())->Some_0;
    let same = b.same_entries(b.formatting.len(), e);
    lemma_same_entries(b, b.formatting.len(), e);
    if same.len() >= 3 {
        assert(same[0] < b.formatting.len());
    }
}

/// Nothing after the settled entries is a marker.
proof fn lemma_settled(b: Builder, n: nat)
    requires
        n <= b.formatting.len(),
    ensures
        b.settled(n) <= n,
        forall|i: int| b.settled(n) <= i < n ==> #[trigger] b.formatting[i] is Element,
    decreases n,
{
    if n > 0 {
        lemma_settled(b, (n - 1) as nat);
    }
}

proof fn lemma_reopen(b: Builder, n: nat)
    requires
        good(b),
        calm(kinds(b)),
        n <= b.formatting.len(),
        forall|i: int|
            b.formatting.len() - n <= i < b.formatting.len() ==> #[trigger] b.formatting[i] is Element,
    ensures
        keeps(b, b.reopen(n)),
    decreases n,
{
    if n > 0 {
        let i = b.formatting.len() - n;
        assert(entry_ok(b.nodes, b.formatting[i]));
        let x = b.formatting[i]->Element_0;
        let e = b.nodes.element(x)->Some_0;
        let id = b.nodes.at.len();
        let c = b.insert(Namespace::Html, e.name, e.attributes);
        lemma_insert_plain(b, Namespace::Html, e.name, e.attributes);
        let d = Builder { formatting: b.formatting.update(i, Entry::Element(id)), ..c };
        assert forall|j: int| 0 <= j < d.formatting.len() implies entry_ok(
            d.nodes,
            #[trigger] d.formatting[j],
        ) by {
            if j != i {
                assert(entry_ok(c.nodes, c.formatting[j]));
            }
        }
        assert(kinds(d) == kinds(c));
        lemma_reopen(d, (n - 1) as nat);
        lemma_keeps_trans(b, d, d.reopen((n - 1) as nat));
    }
}

/// "Reconstruct the active formatting elements".
pub proof fn lemma_reconstruct(b: Builder)
    requires
        good(b),
        calm(kinds(b)),
    ensures
        keeps(b, b.reconstruct()),
{
    lemma_settled(b, b.formatting.len());
    lemma_reopen(b, (b.formatting.len() - b.settled(b.formatting.len())) as nat);
}

/// Closes one element, wherever it is in the stack.
pub proof fn lemma_close(b: Builder, id: nat)
    requires
        good(b),
        calm(kinds(b)),
        plain(class_of(b.nodes, id)),
    ensures
        keeps(b, b.close(id)),
        b.close(id).formatting == b.formatting,
        b.close(id).open == match open_at(b.open, b.open.len(), id) {
            Some(i) => b.open.remove(i as int),
            None => b.open,
        },
{
    lemma_open_at(b.open, b.open.len(), id);
    if let Some(i) = open_at(b.open, b.open.len(), id) {
        assert(kinds(b)[i as int] == class_of(b.nodes, id));
        lemma_remove_plain(kinds(b), i as int);
        let c = Builder { open: b.open.remove(i as int), ..b };
        assert(kinds(c) =~= kinds(b).remove(i as int));
        assert forall|j: int| 0 <= j < c.open.len() implies c.nodes.element(#[trigger] c.open[j]) is Some by {
            assert(c.open[j] == b.open[if j < i {
                j
            } else {
                j + 1
            }]);
        }
        lemma_finish(c, id);
        lemma_quiet(c, c.finish(id));
    }
}

} // verus!
