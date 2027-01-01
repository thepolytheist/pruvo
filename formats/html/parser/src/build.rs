//! The tree builder's memory, and each thing that an insertion mode can do to it:
//! `pruvo_html_spec::builder`, method by method. [`Bld::v`] says which of the spec's tree builders a
//! [`Bld`] stands for, and each method is proven to do to that what the spec's method of the same name
//! does. So the insertion modes can be written like the spec's, and proven by looking at one after the
//! other.
//!
//! **The cost.** Every method adds its steps to `cost`, which the compiled parser does not have. One
//! *operation* may look at every open element, every entry of the list of active formatting elements and
//! every node, so it takes at most [`WORK_C`] times [`Bld::unit`] steps, and `ops` counts operations. The
//! methods say how many they take ([`did`]).

use crate::adjust::adjust;
#[cfg(verus_only)]
use crate::adjust::tag_size;
use crate::nodes::*;
use crate::patch::{MarkerX, PatchX};
#[cfg(verus_only)]
use crate::patch::{marked, patches_view};
use crate::result::TagX;
#[cfg(verus_only)]
use crate::result::tag_view;
use crate::select::SelectsX;
use crate::tree_result::{ElementX, NodeAttributeX, NodeDataX};
#[cfg(verus_only)]
use crate::tree_result::{attributes_view, data_view, id_view, node_view};
#[cfg(verus_only)]
use crate::words::{SET_C, short};
use crate::words::{Set, copy, is, word, words};
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_html_spec::builder::{
    Builder, Entry, Form, ends_scope, entry_of, foreign_special, open_at, special, wrong_namespace,
};
use pruvo_html_spec::builder::{Mode, Scope};
#[cfg(verus_only)]
use pruvo_html_spec::foreign_names::adjusted;
#[cfg(verus_only)]
use pruvo_html_spec::interp::kin::forest;
#[cfg(verus_only)]
use pruvo_html_spec::interp::sizes::*;
use pruvo_html_spec::quirks::Quirks;
#[cfg(verus_only)]
use pruvo_html_spec::tokenizer::Tag;
use pruvo_html_spec::tokenizer::{State, Token, Tokenizer};
use pruvo_html_spec::tree::{AttributeNamespace, Namespace};
#[cfg(verus_only)]
use pruvo_html_spec::tree::{
    Element, Location, Node, NodeAttribute, NodeData, Nodes, attributes_size, data_size, html_in,
    names,
};
use pruvo_html_spec::tree_errors::{Kind, Place, TreeError};
use vstd::prelude::*;

mod agency;
mod ask;
mod insert;
mod list;
mod ops;
mod patch;
mod select;
mod start;
mod walk;

pub use ask::Known;
#[cfg(verus_only)]
pub use ask::known;
pub use start::Halt;
#[cfg(verus_only)]
pub use start::{halt_view, halts, lemma_start_tokenizer, limits_view};
pub use walk::Stop;

verus! {

/// An entry of the list of active formatting elements.
#[derive(Clone, Copy)]
pub enum EntryX {
    Marker,
    Element(usize),
}

/// The form element pointer.
#[derive(Clone, Copy)]
pub enum FormX {
    Null,
    Outside,
    Element(usize),
}

/// The token is to be processed again.
pub enum Again {
    No,
    Same(Ghost<Token>),
    /// As `img` instead of `image`.
    Image(Ghost<Token>),
}

/// The tree builder.
pub struct Bld {
    pub nodes: NodesX,
    /// The stack of open elements, but for its end that is in `aside`.
    pub open: Vec<usize>,
    /// The end of the stack, its last element first, while the adoption agency works further down.
    pub aside: Vec<usize>,
    /// The list of active formatting elements.
    pub formatting: Vec<EntryX>,
    /// Whether each node is on the stack.
    pub opened: Vec<bool>,
    /// Whether each node is on the list.
    pub listed: Vec<bool>,
    pub mode: Mode,
    pub original_mode: Mode,
    pub template_modes: Vec<Mode>,
    pub patches: Vec<PatchX>,
    /// The markers that a template can look for, with their names.
    pub markers: Vec<MarkerX>,
    pub head: Option<usize>,
    pub form: FormX,
    pub frameset_ok: bool,
    pub foster_parenting: bool,
    pub scripting: bool,
    pub context: Option<ElementX>,
    pub quirks: Quirks,
    pub table_characters: Vec<u32>,
    pub skip_newline: bool,
    pub acknowledged: bool,
    pub again: Again,
    pub errors: Vec<TreeError>,
    pub stopped: bool,
    /// What is kept for `select` and `option` elements.
    pub selects: SelectsX,
    /// The caller's limit on the size of the tree.
    pub most: usize,
    /// The state that the tokenizer is to switch to.
    pub state: Option<State>,
    /// The tokenizer before that.
    pub tokenizer: Ghost<Tokenizer>,
    pub broken: Ghost<bool>,
    pub cost: Ghost<nat>,
    pub ops: Ghost<nat>,
}

pub open spec fn entry_view(e: EntryX) -> Entry {
    match e {
        EntryX::Marker => Entry::Marker,
        EntryX::Element(x) => Entry::Element(x as nat),
    }
}

pub open spec fn entries(s: Seq<EntryX>) -> Seq<Entry> {
    s.map_values(|e: EntryX| entry_view(e))
}

pub open spec fn form_view(f: FormX) -> Form {
    match f {
        FormX::Null => Form::Null,
        FormX::Outside => Form::Outside,
        FormX::Element(x) => Form::Element(x as nat),
    }
}

/// The most steps of one operation, for each thing that it may look at.
pub const WORK_C: u64 = 100_000;

/// `flags` says of each node whether it is in `s`, which names each once.
pub open spec fn flagged(flags: Seq<bool>, s: Seq<usize>) -> bool {
    &&& s.no_duplicates()
    &&& forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] < flags.len()
    &&& forall|i: usize| i < flags.len() ==> #[trigger] flags[i as int] == s.contains(i)
}

/// The elements of a list of active formatting elements.
pub open spec fn elements(s: Seq<EntryX>) -> Seq<usize>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        match s.last() {
            EntryX::Marker => elements(s.drop_last()),
            EntryX::Element(x) => elements(s.drop_last()).push(x),
        }
    }
}

/// An element with this name is put where the current node is, and nothing depends on it.
pub open spec fn simple(name: Seq<u32>) -> bool {
    !names(
        seq!["table", "tbody", "tfoot", "thead", "tr", "template", "selectedcontent", "option", "select"],
    ).contains(name)
}

/// The names "input" and "font" differ.
pub proof fn lemma_input_font()
    ensures
        str("input") != str("font"),
{
    reveal_strlit("input");
    reveal_strlit("font");
    assert(str("input").len() == 5 && str("font").len() == 4);
}

/// The formatting elements are such.
pub proof fn lemma_simple_name(name: Seq<u32>)
    requires
        names(
            seq!["a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong", "tt", "u"],
        ).contains(name),
    ensures
        simple(name),
{
    let f = seq!["a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong", "tt", "u"];
    let t = seq!["table", "tbody", "tfoot", "thead", "tr", "template", "selectedcontent", "option", "select"];
    if names(t).contains(name) {
        let i = names(f).index_of(name);
        let j = names(t).index_of(name);
        assert(str(f[i]) == str(t[j]));
        lemma_first_letters(i, j);
    }
}

/// The start tags that go on the list are such.
pub proof fn lemma_simple_tag(tag: Tag)
    requires
        tag.name == str("a") || tag.name == str("nobr") || pruvo_html_spec::builder::among(
            tag,
            seq!["b", "big", "code", "em", "font", "i", "s", "small", "strike", "strong", "tt", "u"],
        ),
    ensures
        simple(tag.name),
{
    let t = seq!["b", "big", "code", "em", "font", "i", "s", "small", "strike", "strong", "tt", "u"];
    let f = seq!["a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong", "tt", "u"];
    let n = names(f);
    if tag.name == str("a") {
        assert(n[0] == tag.name);
    } else if tag.name == str("nobr") {
        assert(n[7] == tag.name);
    } else {
        let i = names(t).index_of(tag.name);
        assert(names(t)[i] == tag.name);
        assert(n[if i < 6 { i + 1 } else { i + 2 }] == tag.name);
    }
    lemma_simple_name(tag.name);
}

/// The node `id` is an element with such a name.
pub open spec fn simple_at(n: Nodes, id: nat) -> bool {
    n.element(id) matches Some(e) && simple(e.name)
}

/// How long the data of the processing instruction `id` is.
pub open spec fn instruction_at(n: Nodes, id: nat) -> nat {
    if id < n.at.len() {
        match n.at[id as int].data {
            NodeData::ProcessingInstruction { data, .. } => data.len(),
            _ => 0,
        }
    } else {
        0
    }
}

/// No processing instruction is longer than `m`.
pub open spec fn brief(n: Nodes, m: nat) -> bool {
    forall|i: nat| #[trigger] instruction_at(n, i) <= m
}

/// The nodes that there were are still there, with what they are.
pub open spec fn grew(a: Bld, b: Bld) -> bool {
    &&& b.nodes.at@.len() >= a.nodes.at@.len()
    &&& forall|x: nat| x < a.nodes.at@.len() ==> #[trigger] b.nodes.v().element(x) == a.nodes.v().element(x)
}

/// `b` is `a` but for the tree and what goes with it.
pub open spec fn treed(a: Bld, b: Bld) -> bool {
    &&& b == (Bld {
        nodes: b.nodes,
        opened: b.opened,
        listed: b.listed,
        markers: b.markers,
        selects: b.selects,
        cost: b.cost,
        ..a
    })
    &&& b.apart()
    &&& b.unit() >= a.unit()
    &&& grew(a, b)
}

/// `b` stands for `v`, and came from `a` in at most `k` operations. The token is not to be processed again
/// if it was not before.
pub open spec fn did(a: Bld, b: Bld, v: Builder, k: int) -> bool {
    &&& b.v() == v
    &&& b.inv()
    &&& b.again == a.again
    &&& b.tokenizer == a.tokenizer
    &&& b.used() <= a.used() + k
}

/// "Change the token's tag name to "img"".
pub open spec fn image(t: Token) -> Token {
    Token::StartTag(Tag { name: str("img"), ..t->StartTag_0 })
}

/// How large the names and the attributes of a token are, for the work that depends on them. The rest of a
/// token only goes into the tree.
pub open spec fn token_size(t: Token) -> nat {
    match t {
        Token::StartTag(tag) => tag_size(tag),
        Token::EndTag(tag) => tag_size(tag),
        Token::Doctype(d) => crate::quirks::doctype_size(d),
        // The name of a marker is read from its data.
        Token::ProcessingInstruction { data, .. } => data.len(),
        _ => 0,
    }
}

/// The token to process again, if there is one, is `t`, or `img` for `image`.
pub open spec fn again_ok(a: Bld, b: Bld, t: Token) -> bool {
    match b.again {
        Again::No => a.again is No,
        Again::Same(u) => b.again == a.again || u@ == t,
        Again::Image(u) => b.again == a.again || (t is StartTag && u@ == image(t)),
    }
}

/// What an insertion mode does with the token `t`: `b` stands for `v`, and came from `a` in at most `k`
/// operations, and in more for a large token only if it is not to be processed again.
pub open spec fn turned(a: Bld, b: Bld, v: Builder, k: int, t: Token) -> bool {
    &&& b.v() == v
    &&& b.inv()
    &&& b.tokenizer == a.tokenizer
    &&& again_ok(a, b, t)
    &&& b.used() <= a.used() + k + if b.again == a.again {
        40 * token_size(t)
    } else {
        0
    }
}

/// The attributes of the element that a fragment goes into: they are looked at like a node's.
#[verifier::opaque]
pub closed spec fn context_size(c: Option<ElementX>) -> nat {
    match c {
        Some(e) => attributes_size(attributes_view(e.attributes@)),
        None => 0,
    }
}

/// The same while a part of the stack is aside, and stays there.
pub open spec fn done(a: Bld, b: Bld, v: Builder, k: int) -> bool {
    &&& b.v() == v
    &&& b.apart()
    &&& b.aside == a.aside
    &&& b.again == a.again
    &&& b.tokenizer == a.tokenizer
    &&& b.used() <= a.used() + k
}

/// `b` is `a` but for what the proof counts.
pub open spec fn counted(a: Bld, b: Bld) -> bool {
    b == Bld { cost: b.cost, ops: b.ops, ..a }
}

proof fn lemma_first_letters(i: int, j: int)
    requires
        0 <= i < 14,
        0 <= j < 9,
    ensures
        ({
            let f = seq!["a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong", "tt", "u"];
            let t = seq!["table", "tbody", "tfoot", "thead", "tr", "template", "selectedcontent", "option", "select"];
            str(f[i]) != str(t[j])
        }),
{
    reveal_strlit("a");
    reveal_strlit("b");
    reveal_strlit("big");
    reveal_strlit("code");
    reveal_strlit("em");
    reveal_strlit("font");
    reveal_strlit("i");
    reveal_strlit("nobr");
    reveal_strlit("s");
    reveal_strlit("small");
    reveal_strlit("strike");
    reveal_strlit("strong");
    reveal_strlit("tt");
    reveal_strlit("u");
    reveal_strlit("table");
    reveal_strlit("tbody");
    reveal_strlit("tfoot");
    reveal_strlit("thead");
    reveal_strlit("tr");
    reveal_strlit("template");
    reveal_strlit("selectedcontent");
    reveal_strlit("option");
    reveal_strlit("select");
    let f = seq!["a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong", "tt", "u"];
    let t = seq!["table", "tbody", "tfoot", "thead", "tr", "template", "selectedcontent", "option", "select"];
    let (x, y) = (str(f[i]), str(t[j]));
    if x == y {
        assert(x.len() == y.len());
        assert(x[0] == y[0]);
        assert(x[1] == y[1]);
    }
}

proof fn lemma_flag_push(flags: Seq<bool>, s: Seq<usize>, x: usize)
    requires
        flagged(flags, s),
        x < flags.len(),
        !s.contains(x),
    ensures
        flagged(flags.update(x as int, true), s.push(x)),
{
    let t = s.push(x);
    assert forall|i: usize| i < flags.len() implies #[trigger] flags.update(x as int, true)[i as int] == t.contains(i) by {
        if s.contains(i) {
            assert(t[s.index_of(i)] == i);
        }
        assert(t[s.len() as int] == x);
        if t.contains(i) && i != x {
            let k = t.index_of(i);
            assert(s[k] == i);
        }
    }
}

proof fn lemma_flag_remove(flags: Seq<bool>, s: Seq<usize>, k: int)
    requires
        flagged(flags, s),
        0 <= k < s.len(),
    ensures
        flagged(flags.update(s[k] as int, false), s.remove(k)),
        !s.remove(k).contains(s[k]),
{
    let t = s.remove(k);
    let x = s[k];
    assert forall|i: int| 0 <= i < t.len() implies #[trigger] t[i] == s[if i < k { i } else { i + 1 }] by {}
    assert forall|i: usize| i < flags.len() implies #[trigger] flags.update(x as int, false)[i as int] == t.contains(i) by {
        if t.contains(i) {
            let j = t.index_of(i);
            assert(s[if j < k { j } else { j + 1 }] == i);
        }
        if s.contains(i) && i != x {
            let j = s.index_of(i);
            assert(t[if j < k { j } else { j - 1 }] == i);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < t.len() implies t[i] != t[j] by {
        assert(s[if i < k { i } else { i + 1 }] != s[if j < k { j } else { j + 1 }]);
    }
}

proof fn lemma_flag_grow(flags: Seq<bool>, s: Seq<usize>, more: Seq<bool>)
    requires
        flagged(flags, s),
        flags.len() + more.len() <= usize::MAX,
        forall|i: int| 0 <= i < more.len() ==> !(#[trigger] more[i]),
    ensures
        flagged(flags + more, s),
{
    let g = flags + more;
    assert forall|i: usize| i < g.len() implies #[trigger] g[i as int] == s.contains(i) by {
        if i < flags.len() {
            assert(g[i as int] == flags[i as int]);
        } else {
            assert(g[i as int] == more[i - flags.len()]);
        }
    }
}

/// A stack of open elements is not longer than there are nodes.
proof fn lemma_flag_len(at: Seq<Node>, s: Seq<usize>)
    requires
        s.no_duplicates(),
        forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] < at.len(),
    ensures
        s.len() <= sum(at, ids(s)),
        sum(at, ids(s)) <= total(at),
{
    let t = ids(s);
    assert(t.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < j < t.len() implies t[i] != t[j] by {
            assert(s[i] != s[j]);
        }
    }
    lemma_sum_total(at, t);
    lemma_sum_least(at, s);
}

proof fn lemma_sum_least(at: Seq<Node>, s: Seq<usize>)
    requires
        forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] < at.len(),
    ensures
        s.len() <= sum(at, ids(s)),
    decreases s.len(),
{
    if s.len() > 0 {
        let r = s.drop_last();
        assert(ids(s).drop_last() =~= ids(r));
        assert forall|k: int| 0 <= k < r.len() implies #[trigger] r[k] < at.len() by {
            assert(s[k] < at.len());
        }
        assert(s[s.len() - 1] < at.len());
        lemma_sum_least(at, r);
    }
}

// The list of active formatting elements, as the elements in it.

proof fn lemma_elements_push(s: Seq<EntryX>, e: EntryX)
    ensures
        elements(s.push(e)) == match e {
            EntryX::Marker => elements(s),
            EntryX::Element(x) => elements(s).push(x),
        },
{
    assert(s.push(e).drop_last() =~= s);
}

proof fn lemma_elements_add(s: Seq<EntryX>, t: Seq<EntryX>)
    ensures
        elements(s + t) == elements(s) + elements(t),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(s + t =~= s);
        assert(elements(s) + elements(t) =~= elements(s));
    } else {
        assert((s + t).drop_last() =~= s + t.drop_last());
        lemma_elements_add(s, t.drop_last());
        if let EntryX::Element(x) = t.last() {
            assert(elements(s) + elements(t.drop_last()).push(x) =~= (elements(s) + elements(t.drop_last())).push(x));
        }
    }
}

/// The entry `i`, with those before and after it.
proof fn lemma_elements_at(s: Seq<EntryX>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        elements(s) == elements(s.take(i)) + elements(seq![s[i]]) + elements(s.skip(i + 1)),
        elements(s.remove(i)) == elements(s.take(i)) + elements(s.skip(i + 1)),
        elements(seq![s[i]]) == match s[i] {
            EntryX::Marker => Seq::empty(),
            EntryX::Element(x) => seq![x],
        },
{
    assert(s =~= s.take(i) + seq![s[i]] + s.skip(i + 1));
    assert(s.remove(i) =~= s.take(i) + s.skip(i + 1));
    lemma_elements_add(s.take(i) + seq![s[i]], s.skip(i + 1));
    lemma_elements_add(s.take(i), seq![s[i]]);
    lemma_elements_add(s.take(i), s.skip(i + 1));
    let one = seq![s[i]];
    let none = Seq::<EntryX>::empty();
    assert(one.drop_last() =~= none);
    assert(elements(none) =~= Seq::empty());
    if let EntryX::Element(x) = s[i] {
        assert(elements(one) =~= seq![x]);
    }
}

/// An element is in `elements` if there is an entry for it.
proof fn lemma_elements_has(s: Seq<EntryX>, i: int)
    requires
        0 <= i < s.len(),
        s[i] is Element,
    ensures
        elements(s).contains(s[i]->Element_0),
        elements(s)[elements(s.take(i)).len() as int] == s[i]->Element_0,
{
    lemma_elements_at(s, i);
    let k = elements(s.take(i)).len() as int;
    assert(elements(s)[k] == s[i]->Element_0);
}

proof fn lemma_elements_from(s: Seq<EntryX>, x: usize) -> (i: int)
    requires
        elements(s).contains(x),
    ensures
        0 <= i < s.len(),
        s[i] == EntryX::Element(x),
    decreases s.len(),
{
    let n = s.len() - 1;
    if s.len() == 0 {
        assert(false);
        0
    } else if s[n] == EntryX::Element(x) {
        n
    } else {
        let r = elements(s.drop_last());
        if let EntryX::Element(y) = s[n] {
            let k = elements(s).index_of(x);
            assert(r[k] == x);
        }
        lemma_elements_from(s.drop_last(), x)
    }
}

proof fn lemma_elements_len(s: Seq<EntryX>)
    ensures
        elements(s).len() <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_elements_len(s.drop_last());
    }
}

/// Taking the entry `i` out of the list.
proof fn lemma_list_remove(flags: Seq<bool>, s: Seq<EntryX>, i: int)
    requires
        flagged(flags, elements(s)),
        0 <= i < s.len(),
    ensures
        match s[i] {
            EntryX::Marker => flagged(flags, elements(s.remove(i))),
            EntryX::Element(x) => x < flags.len() && flagged(flags.update(x as int, false), elements(s.remove(i))),
        },
        forall|y: usize| #[trigger] elements(s.remove(i)).contains(y) ==> elements(s).contains(y),
{
    lemma_elements_at(s, i);
    let (a, b) = (elements(s.take(i)), elements(s.skip(i + 1)));
    match s[i] {
        EntryX::Marker => {
            assert(elements(s) =~= a + b);
        },
        EntryX::Element(x) => {
            let k = a.len() as int;
            assert(elements(s)[k] == x);
            assert(elements(s).remove(k) =~= a + b);
            lemma_flag_remove(flags, elements(s), k);
            assert forall|y: usize| elements(s.remove(i)).contains(y) implies elements(s).contains(y) by {
                let j = (a + b).index_of(y);
                assert(elements(s)[if j < k { j } else { j + 1 }] == y);
            }
        },
    }
}

/// Putting the element `x`, which is not in the list, at the place `i`.
proof fn lemma_list_insert(flags: Seq<bool>, s: Seq<EntryX>, i: int, x: usize)
    requires
        flagged(flags, elements(s)),
        0 <= i <= s.len(),
        x < flags.len(),
        !elements(s).contains(x),
    ensures
        flagged(flags.update(x as int, true), elements(s.insert(i, EntryX::Element(x)))),
        forall|y: usize| #[trigger] elements(s.insert(i, EntryX::Element(x))).contains(y) ==> y == x || elements(s).contains(y),
{
    let t = s.insert(i, EntryX::Element(x));
    lemma_elements_at(t, i);
    assert(t.remove(i) =~= s);
    let (a, b) = (elements(t.take(i)), elements(t.skip(i + 1)));
    let u = elements(t);
    let k = a.len() as int;
    assert(elements(s) == a + b);
    assert(u =~= a + seq![x] + b);
    assert(u.remove(k) =~= a + b);
    assert forall|j: int| 0 <= j < u.len() && j != k implies #[trigger] u[j] == elements(s)[if j < k { j } else { j - 1 }] by {}
    assert(u[k] == x);
    let g = flags.update(x as int, true);
    assert forall|m: int, n: int| 0 <= m < n < u.len() implies u[m] != u[n] by {
        if m == k {
            assert(elements(s).contains(u[n]));
        } else if n == k {
            assert(elements(s).contains(u[m]));
        }
    }
    assert forall|y: usize| #[trigger] u.contains(y) implies y == x || elements(s).contains(y) by {
        let j = u.index_of(y);
        if j != k {
            assert(elements(s)[if j < k { j } else { j - 1 }] == y);
        }
    }
    assert forall|y: usize| y < g.len() implies #[trigger] g[y as int] == u.contains(y) by {
        if y != x && elements(s).contains(y) {
            let j = elements(s).index_of(y);
            assert(u[if j < k { j } else { j + 1 }] == y);
        }
    }
    assert forall|j: int| 0 <= j < u.len() implies #[trigger] u[j] < g.len() by {
        assert(u.contains(u[j]));
    }
}

// Where a node is on the stack, and an element on the list.

proof fn lemma_open_at(s: Seq<nat>, n: nat, x: nat)
    requires
        n <= s.len(),
    ensures
        match open_at(s, n, x) {
            Some(i) => i < n && s[i as int] == x && forall|j: int| i < j < n ==> s[j] != x,
            None => forall|j: int| 0 <= j < n ==> s[j] != x,
        },
    decreases n,
{
    if n > 0 {
        lemma_open_at(s, (n - 1) as nat, x);
    }
}

proof fn lemma_entry_of(s: Seq<Entry>, n: nat, x: nat)
    requires
        n <= s.len(),
    ensures
        match entry_of(s, n, x) {
            Some(i) => i < n && s[i as int] == Entry::Element(x) && forall|j: int| i < j < n ==> s[j] != Entry::Element(x),
            None => forall|j: int| 0 <= j < n ==> s[j] != Entry::Element(x),
        },
    decreases n,
{
    if n > 0 {
        lemma_entry_of(s, (n - 1) as nat, x);
    }
}

// What an element is.

fn is_in_html(e: &ElementX, set: &Set) -> (r: (bool, Ghost<nat>))
    requires
        set.ok(),
    ensures
        r.0 == html_in(element_view(*e), set.v()),
        r.1@ <= SET_C * set.weight(),
{
    if let Namespace::Html = e.namespace {
        set.has(&e.name)
    } else {
        (false, Ghost(0))
    }
}

fn is_word(e: &ElementX, t: &'static [&'static str]) -> (r: (bool, Ghost<nat>))
    requires
        short(t@),
    ensures
        r.0 == html_in(element_view(*e), names(t@)),
        r.1@ <= SET_C,
{
    is_in_html(e, &Set::Words(t))
}

/// The special elements outside HTML.
fn is_foreign_special(e: &ElementX) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == foreign_special(element_view(*e)),
        r.1@ <= SET_C,
{
    match e.namespace {
        Namespace::Html => (false, Ghost(0)),
        Namespace::MathMl => Set::Words(words!["mi", "mo", "mn", "ms", "mtext", "annotation-xml"]).has(&e.name),
        Namespace::Svg => Set::Words(words!["foreignObject", "desc", "title"]).has(&e.name),
    }
}

/// The special elements of HTML.
fn special_words() -> (r: &'static [&'static str])
    ensures
        short(r@),
        r@ == seq![
            "address", "applet", "area", "article", "aside", "base", "basefont", "bgsound",
            "blockquote", "body", "br", "button", "caption", "center", "col", "colgroup", "dd",
            "details", "dir", "div", "dl", "dt", "embed", "fieldset", "figcaption", "figure",
            "footer", "form", "frame", "frameset", "h1", "h2", "h3", "h4", "h5", "h6", "head",
            "header", "hgroup", "hr", "html", "iframe", "img", "input", "keygen", "li", "link",
            "listing", "main", "marquee", "menu", "meta", "nav", "noembed", "noframes",
            "noscript", "object", "ol", "p", "param", "plaintext", "pre", "script", "search",
            "section", "select", "source", "style", "summary", "table", "tbody", "td",
            "template", "textarea", "tfoot", "th", "thead", "title", "tr", "track", "ul", "wbr",
            "xmp",
        ],
{
    words![
        "address", "applet", "area", "article", "aside", "base", "basefont", "bgsound",
        "blockquote", "body", "br", "button", "caption", "center", "col", "colgroup", "dd",
        "details", "dir", "div", "dl", "dt", "embed", "fieldset", "figcaption", "figure",
        "footer", "form", "frame", "frameset", "h1", "h2", "h3", "h4", "h5", "h6", "head",
        "header", "hgroup", "hr", "html", "iframe", "img", "input", "keygen", "li", "link",
        "listing", "main", "marquee", "menu", "meta", "nav", "noembed", "noframes",
        "noscript", "object", "ol", "p", "param", "plaintext", "pre", "script", "search",
        "section", "select", "source", "style", "summary", "table", "tbody", "td",
        "template", "textarea", "tfoot", "th", "thead", "title", "tr", "track", "ul", "wbr",
        "xmp",
    ]
}

/// "Special".
pub fn is_special(e: &ElementX) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == special(element_view(*e)),
        r.1@ <= SET_C,
{
    match e.namespace {
        Namespace::Html => Set::Words(special_words()).has(&e.name),
        _ => is_foreign_special(e),
    }
}

/// `e` ends the scope `s`.
fn is_scope_end(s: Scope, e: &ElementX) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == ends_scope(s, element_view(*e)),
        r.1@ <= 6000,
{
    if let Scope::Table = s {
        return is_word(e, words!["html", "table", "template"]);
    }
    let (a, Ghost(c)) = is_foreign_special(e);
    let (b, Ghost(d)) = is_word(
        e,
        words!["applet", "caption", "html", "table", "td", "th", "marquee", "object", "select", "template"],
    );
    if a || b {
        return (true, Ghost(c + d));
    }
    let (l, Ghost(f)) = match s {
        Scope::ListItem => is_word(e, words!["ol", "ul"]),
        Scope::Button => is_word(e, words!["button"]),
        _ => (false, Ghost(0)),
    };
    (l, Ghost(c + d + f))
}

/// What `open_at` and the like need of the places of the stack.
proof fn lemma_nonlinear(k: int, w: int, u: int, c: int)
    requires
        0 <= c <= (2001 * w + 6000) * (k + 1),
        0 <= k < u,
        1 <= w,
    ensures
        c <= WORK_C * (w * u),
{
    assert((2001 * w + 6000) * (k + 1) <= (8001 * w) * u) by (nonlinear_arith)
        requires
            0 <= k < u,
            1 <= w,
    ;
    assert((8001 * w) * u <= 100000 * (w * u)) by (nonlinear_arith)
        requires
            1 <= w,
            0 <= u,
    ;
}

impl Bld {
    /// The stack of open elements.
    pub open spec fn stack(self) -> Seq<usize> {
        if self.aside@.len() == 0 {
            self.open@
        } else {
            self.open@ + self.aside@.reverse()
        }
    }

    /// The spec's tree builder that this one stands for.
    pub closed spec fn v(self) -> Builder {
        Builder {
            tokenizer: match self.state {
                Some(s) => self.tokenizer@.switch(s),
                None => self.tokenizer@,
            },
            nodes: self.nodes.v(),
            open: ids(self.stack()),
            formatting: entries(self.formatting@),
            mode: self.mode,
            original_mode: self.original_mode,
            template_modes: self.template_modes@,
            patches: patches_view(self.patches@),
            head: id_view(self.head),
            form: form_view(self.form),
            frameset_ok: self.frameset_ok,
            foster_parenting: self.foster_parenting,
            scripting: self.scripting,
            context: match self.context {
                Some(e) => Some(element_view(e)),
                None => None,
            },
            quirks: self.quirks,
            table_characters: self.table_characters@,
            skip_newline: self.skip_newline,
            acknowledged: self.acknowledged,
            again: match self.again {
                Again::No => None,
                Again::Same(t) => Some(t@),
                Again::Image(t) => Some(t@),
            },
            errors: self.errors@,
            stopped: self.stopped,
            selects: self.selects.v(),
            most: self.most as nat,
            broken: self.broken@,
        }
    }

    /// How much one operation may look at.
    pub closed spec fn unit(self) -> nat {
        self.nodes.full@ + self.ops@ + 1
    }

    /// The operations so far, and one for each entry of the list, which pays for taking it out.
    pub closed spec fn used(self) -> nat {
        self.ops@ + self.formatting@.len()
    }

    /// The steps that the operations, and the turns of the steps for `select`, may still take.
    pub closed spec fn credit(self) -> int {
        WORK_C * ((self.ops@ + self.selects.turns@) * self.unit()) - self.cost@
    }

    /// The steps so far are within what these may take.
    pub closed spec fn priced(self) -> bool {
        self.credit() >= 0
    }

    /// The memory is as it must be, whatever the cost.
    pub closed spec fn shaped(self) -> bool {
        let n = self.nodes.at@.len();
        &&& self.nodes.inv()
        &&& n > 0
        &&& forest(self.nodes.v())
        &&& self.selects.inv(n)
        &&& brief(self.nodes.v(), self.ops@)
        &&& forall|k: int| 0 <= k < self.patches@.len() ==> (#[trigger] self.patches@[k]).target < n
        &&& self.opened@.len() == n
        &&& self.listed@.len() == n
        &&& flagged(self.opened@, self.stack())
        &&& flagged(self.listed@, elements(self.formatting@))
        &&& forall|k: int|
            0 <= k < elements(self.formatting@).len() ==> simple_at(
                self.nodes.v(),
                #[trigger] elements(self.formatting@)[k] as nat,
            )
        &&& forall|i: int|
            0 <= i < n ==> (#[trigger] self.nodes.at@[i]).children@.len() <= self.nodes.full@ + self.ops@
        &&& self.formatting@.len() <= self.ops@
        &&& self.template_modes@.len() <= self.ops@
        &&& self.patches@.len() <= self.ops@
        &&& marked(self.nodes.v(), self.markers@)
        &&& context_size(self.context) < self.unit()
    }

    /// The memory and the cost are as they must be, also while a part of the stack is aside.
    pub closed spec fn apart(self) -> bool {
        self.shaped() && self.priced()
    }

    pub open spec fn inv(self) -> bool {
        self.apart() && self.aside@.len() == 0
    }

    /// Everything is no more than a unit.
    proof fn lemma_unit(self)
        requires
            self.shaped(),
        ensures
            self.stack().len() + 1 <= self.unit(),
            self.open@.len() + 1 <= self.unit(),
            self.nodes.at@.len() + 1 <= self.unit(),
            self.formatting@.len() + 1 <= self.unit(),
            self.template_modes@.len() + 1 <= self.unit(),
            self.patches@.len() + 1 <= self.unit(),
            forall|id: nat| #[trigger] self.nodes.v().children(id).len() + 1 <= self.unit(),
            self.v().nodes == self.nodes.v(),
    {
        lemma_flag_len(self.nodes.v().at, self.stack());
        lemma_total_len(self.nodes.v().at);
        assert forall|id: nat| #[trigger] self.nodes.v().children(id).len() + 1 <= self.unit() by {
            if id < self.nodes.at@.len() {
                assert(self.nodes.v().at[id as int] == node_view(self.nodes.at@[id as int]));
            }
        }
    }

    /// Counts `c` steps as `k` operations.
    #[allow(unused_variables)]
    fn pay(&mut self, c: Ghost<nat>, k: Ghost<nat>)
        requires
            old(self).apart(),
            c@ <= WORK_C * (k@ * old(self).unit()),
        ensures
            final(self).apart(),
            counted(*old(self), *final(self)),
            final(self).v() == old(self).v(),
            final(self).ops@ == old(self).ops@ + k@,
            final(self).used() == old(self).used() + k@,
            final(self).unit() == old(self).unit() + k@,
            final(self).credit() >= old(self).credit() - c@ + WORK_C * (k@ * old(self).unit() + k@ * k@),
    {
        proof {
            let (o, u, j) = ((self.ops@ + self.selects.turns@) as int, self.unit() as int, k@ as int);
            self.cost@ = self.cost@ + c@;
            self.ops@ = self.ops@ + k@;
            assert((o + j) * (u + j) >= o * u + j * u + j * j) by (nonlinear_arith)
                requires
                    o >= 0,
                    u >= 0,
                    j >= 0,
            ;
        }
    }

    /// Counts a turn of the steps for `select`, which may take as many steps as an operation.
    fn turn(&mut self)
        requires
            old(self).apart(),
        ensures
            final(self).apart(),
            final(self).v() == old(self).v().turn(),
            final(self).selects.v() == old(self).selects.v().turn(),
            final(self).selects == (SelectsX { turns: final(self).selects.turns, ..old(self).selects }),
            final(self).selects.turns@ == old(self).selects.turns@ + 1,
            final(self).credit() >= old(self).credit() + WORK_C * old(self).unit(),
            final(self).credit() >= WORK_C * old(self).unit(),
            final(self).unit() == old(self).unit(),
            *final(self) == (Bld { selects: final(self).selects, ..*old(self) }),
    {
        self.selects.turn();
        proof {
            let (o, u) = ((self.ops@ + old(self).selects.turns@) as int, self.unit() as int);
            assert(WORK_C * ((o + 1) * u) == WORK_C * (o * u) + WORK_C * u) by (nonlinear_arith);
        }
    }

    /// Counts `c` steps of such a turn.
    #[allow(unused_variables)]
    fn spend(&mut self, c: Ghost<nat>)
        requires
            old(self).apart(),
            c@ <= old(self).credit(),
        ensures
            final(self).apart(),
            final(self).v() == old(self).v(),
            final(self).credit() == old(self).credit() - c@,
            final(self).unit() == old(self).unit(),
            *final(self) == (Bld { cost: final(self).cost, ..*old(self) }),
    {
        proof {
            self.cost@ = self.cost@ + c@;
        }
    }

    /// Counts one turn of a loop of the run, and the few steps that it takes itself.
    #[allow(unused_variables)]
    pub fn count(&mut self, c: Ghost<nat>)
        requires
            old(self).inv(),
            c@ <= 100,
        ensures
            did(*old(self), *final(self), old(self).v(), 1),
            counted(*old(self), *final(self)),
    {
        proof {
            assert(1 * self.unit() >= 1);
        }
        self.pay(c, Ghost(1));
    }

    /// The steps, by the operations and the size of the tree.
    pub proof fn lemma_cost(self)
        requires
            self.inv(),
        ensures
            self.cost@ <= WORK_C * ((self.used() + self.v().selects.turns) * (self.v().nodes.size + self.used() + 1)),
    {
        let (o, u, f) = (self.ops@ as int, self.used() as int, self.nodes.full@ as int);
        let t = self.selects.turns@ as int;
        assert((o + t) * (f + o + 1) <= (u + t) * (f + u + 1)) by (nonlinear_arith)
            requires
                0 <= o <= u,
                0 <= f,
                0 <= t,
        ;
    }

    /// Counts what looking at no more than `n` places took, with a test of weight `w` for each.
    #[allow(unused_variables)]
    fn pay_loop(&mut self, c: Ghost<nat>, n: Ghost<nat>, w: Ghost<nat>)
        requires
            old(self).apart(),
            c@ <= (2001 * w@ + 6000) * (n@ + 1),
            n@ < old(self).unit(),
            w@ >= 1,
        ensures
            final(self).apart(),
            counted(*old(self), *final(self)),
            final(self).v() == old(self).v(),
            final(self).ops@ == old(self).ops@ + w@,
            final(self).used() == old(self).used() + w@,
            final(self).unit() == old(self).unit() + w@,
    {
        proof {
            lemma_nonlinear(n@ as int, w@ as int, self.unit() as int, c@ as int);
        }
        self.pay(c, w);
    }

    /// The same for a test of weight 1.
    #[allow(unused_variables)]
    fn pay_flat(&mut self, c: Ghost<nat>, n: Ghost<nat>)
        requires
            old(self).apart(),
            c@ <= 8001 * (n@ + 1),
            n@ < old(self).unit(),
        ensures
            final(self).apart(),
            counted(*old(self), *final(self)),
            final(self).v() == old(self).v(),
            final(self).ops@ == old(self).ops@ + 1,
            final(self).used() == old(self).used() + 1,
            final(self).unit() == old(self).unit() + 1,
    {
        proof {
            let u = self.unit();
            assert(8001 * (n@ + 1) <= WORK_C * (1 * u)) by (nonlinear_arith)
                requires
                    n@ < u,
            ;
        }
        self.pay(c, Ghost(1));
    }

    /// Counts a few steps as one operation.
    fn pay_one(&mut self)
        requires
            old(self).apart(),
        ensures
            final(self).apart(),
            counted(*old(self), *final(self)),
            final(self).v() == old(self).v(),
            final(self).ops@ == old(self).ops@ + 1,
            final(self).used() == old(self).used() + 1,
            final(self).unit() == old(self).unit() + 1,
    {
        self.pay(Ghost(1), Ghost(1));
    }

    // The parser itself.

    /// The standard asks for something that is not there. The spec's proofs say that this never happens, so
    /// only the proof knows of it.
    pub fn fail(&mut self)
        requires
            old(self).apart(),
        ensures
            done(*old(self), *final(self), old(self).v().fail(), 0),
            quiet(*old(self), *final(self)),
            *final(self) == (Bld { broken: final(self).broken, ..*old(self) }),
    {
        proof {
            self.broken@ = true;
        }
    }

    pub fn switch(&mut self, m: Mode)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().switch(m), 0),
            final(self).open == old(self).open,
            final(self).nodes == old(self).nodes,
            final(self).ops@ >= old(self).ops@,
    {
        self.mode = m;
    }

    pub fn switch_for_now(&mut self, m: Mode)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().switch_for_now(m), 0),
    {
        self.original_mode = self.mode;
        self.mode = m;
    }

    pub fn switch_tokenizer(&mut self, s: State)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().switch_tokenizer(s), 0),
    {
        self.state = Some(s);
    }

    /// "Reprocess the token".
    pub fn reprocess(&mut self, t: Ghost<Token>)
        requires
            old(self).inv(),
        ensures
            turned(*old(self), *final(self), old(self).v().reprocess(t@), 0, t@),
            final(self).again == Again::Same(t),
    {
        self.again = Again::Same(t);
    }

    /// The same for the start tag "image", as "img".
    #[allow(unused_variables)]
    pub fn reprocess_image(&mut self, t: Ghost<Token>)
        requires
            old(self).inv(),
            t@ is StartTag,
        ensures
            turned(*old(self), *final(self), old(self).v().reprocess(image(t@)), 0, t@),
            final(self).again is Image,
    {
        self.again = Again::Image(Ghost(image(t@)));
    }

    pub fn stop(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().stop(), 0),
    {
        self.stopped = true;
    }

    pub fn set_frameset_ok(&mut self, b: bool)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), Builder { frameset_ok: b, ..old(self).v() }, 0),
    {
        self.frameset_ok = b;
    }

    pub fn frameset_not_ok(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().frameset_not_ok(), 0),
    {
        self.frameset_ok = false;
    }

    pub fn acknowledge(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().acknowledge(), 0),
    {
        self.acknowledged = true;
    }

    pub fn set_quirks(&mut self, q: Quirks)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), Builder { quirks: q, ..old(self).v() }, 0),
    {
        self.quirks = q;
    }

    pub fn set_form(&mut self, f: FormX)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), Builder { form: form_view(f), ..old(self).v() }, 0),
    {
        self.form = f;
    }

    pub fn set_head(&mut self, h: usize)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), Builder { head: Some(h as nat), ..old(self).v() }, 0),
    {
        self.head = Some(h);
    }

    pub fn set_skip_newline(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), Builder { skip_newline: true, ..old(self).v() }, 0),
    {
        self.skip_newline = true;
    }

    pub fn set_foster_parenting(&mut self, b: bool)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), Builder { foster_parenting: b, ..old(self).v() }, 0),
    {
        self.foster_parenting = b;
    }

    pub fn clear_table_characters(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), Builder { table_characters: Seq::empty(), ..old(self).v() }, 0),
    {
        self.table_characters = Vec::new();
        assert(self.table_characters@ =~= Seq::empty());
    }

    pub fn push_table_character(&mut self, c: u32)
        requires
            old(self).inv(),
        ensures
            did(
                *old(self),
                *final(self),
                Builder { table_characters: old(self).v().table_characters.push(c), ..old(self).v() },
                1,
            ),
    {
        self.pay_one();
        self.table_characters.push(c);
    }

    // What there is.

    pub fn mode(&self) -> (r: Mode)
        ensures
            r == self.v().mode,
    {
        self.mode
    }

    pub fn original_mode(&self) -> (r: Mode)
        ensures
            r == self.v().original_mode,
    {
        self.original_mode
    }

    pub fn head(&self) -> (r: Option<usize>)
        ensures
            id_view(r) == self.v().head,
    {
        self.head
    }

    pub fn form(&self) -> (r: FormX)
        ensures
            form_view(r) == self.v().form,
    {
        self.form
    }

    pub fn frameset_ok(&self) -> (r: bool)
        ensures
            r == self.v().frameset_ok,
    {
        self.frameset_ok
    }

    pub fn scripting(&self) -> (r: bool)
        ensures
            r == self.v().scripting,
    {
        self.scripting
    }

    pub fn quirks(&self) -> (r: Quirks)
        ensures
            r == self.v().quirks,
    {
        self.quirks
    }

    pub fn is_fragment(&self) -> (r: bool)
        ensures
            r == self.v().context is Some,
    {
        self.context.is_some()
    }

    /// How many elements are open.
    pub fn depth(&self) -> (r: usize)
        requires
            self.aside@.len() == 0,
        ensures
            r as nat == self.v().open.len(),
    {
        self.open.len()
    }

    /// The `i`th open element.
    pub fn opened(&self, i: usize) -> (r: usize)
        requires
            self.inv(),
            i < self.v().open.len(),
        ensures
            r as nat == self.v().open[i as int],
            r < self.v().nodes.at.len(),
    {
        proof {
            assert(self.stack()[i as int] < self.opened@.len());
        }
        self.open[i]
    }

    pub fn template_depth(&self) -> (r: usize)
        ensures
            r as nat == self.v().template_modes.len(),
    {
        self.template_modes.len()
    }

    /// The name of the next node.
    pub fn next_id(&self) -> (r: usize)
        ensures
            r as nat == self.v().nodes.at.len(),
    {
        self.nodes.at.len()
    }

    pub fn element(&self, id: usize) -> (r: Option<&ElementX>)
        ensures
            match r {
                Some(e) => self.v().nodes.element(id as nat) == Some(element_view(*e)),
                None => self.v().nodes.element(id as nat) is None,
            },
    {
        self.nodes.element(id)
    }

    // Errors.

    pub fn error(&mut self, kind: Kind)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().error(kind), 1),
    {
        self.pay_one();
        self.errors.push(TreeError { place: Place::Mode(self.mode), kind });
    }

    pub fn error_if(&mut self, b: bool, kind: Kind)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().error_if(b, kind), 1),
    {
        if b {
            self.error(kind);
        }
    }

    pub fn error_in_foreign(&mut self, kind: Kind)
        requires
            old(self).inv(),
        ensures
            did(
                *old(self),
                *final(self),
                Builder { errors: old(self).v().errors.push(TreeError { place: Place::ForeignContent, kind }), ..old(self).v() },
                1,
            ),
    {
        self.pay_one();
        self.errors.push(TreeError { place: Place::ForeignContent, kind });
    }

    // The stack of open elements.

    fn node_is(&self, i: usize, set: &Set) -> (r: (bool, Ghost<nat>))
        requires
            i < self.open@.len(),
            set.ok(),
        ensures
            r.0 == self.v().nodes.is_html(self.v().open[i as int], set.v()),
            r.1@ <= SET_C * set.weight(),
    {
        self.nodes.is_html(self.open[i], set)
    }

    #[allow(clippy::len_zero)]
    fn last_is(&self, set: &Set) -> (r: (bool, Ghost<nat>))
        requires
            self.aside@.len() == 0,
            set.ok(),
        ensures
            r.0 == self.v().current_is(set.v()),
            r.1@ <= SET_C * set.weight(),
    {
        if self.open.len() == 0 {
            (false, Ghost(0))
        } else {
            self.node_is(self.open.len() - 1, set)
        }
    }

    /// The node `id` is an HTML element with one of the names `set`.
    pub fn is_html(&mut self, id: usize, set: &Set) -> (r: bool)
        requires
            old(self).inv(),
            set.ok(),
        ensures
            r == old(self).v().nodes.is_html(id as nat, set.v()),
            did(*old(self), *final(self), old(self).v(), set.weight() as int),
    {
        let (r, Ghost(c)) = self.nodes.is_html(id, set);
        proof {
            lemma_test(set.weight(), c);
        }
        self.pay_loop(Ghost(c), Ghost(0), Ghost(set.weight()));
        r
    }

    pub fn current_is(&mut self, set: &Set) -> (r: bool)
        requires
            old(self).inv(),
            set.ok(),
        ensures
            r == old(self).v().current_is(set.v()),
            did(*old(self), *final(self), old(self).v(), set.weight() as int),
    {
        let (r, Ghost(c)) = self.last_is(set);
        proof {
            lemma_test(set.weight(), c);
        }
        self.pay_loop(Ghost(c), Ghost(0), Ghost(set.weight()));
        r
    }

    /// The adjusted current node.
    #[allow(clippy::len_zero)]
    pub fn adjusted_current(&self) -> (r: Option<&ElementX>)
        requires
            self.aside@.len() == 0,
        ensures
            match r {
                Some(e) => self.v().adjusted_current() == Some(element_view(*e)),
                None => self.v().adjusted_current() is None,
            },
    {
        if self.context.is_some() && self.open.len() == 1 {
            self.context.as_ref()
        } else if self.open.len() > 0 {
            self.nodes.element(self.open[self.open.len() - 1])
        } else {
            None
        }
    }

    pub fn context_is(&mut self, set: &Set) -> (r: bool)
        requires
            old(self).inv(),
            set.ok(),
        ensures
            r == old(self).v().context_is(set.v()),
            did(*old(self), *final(self), old(self).v(), set.weight() as int),
    {
        let (r, Ghost(c)) = match &self.context {
            Some(e) => is_in_html(e, set),
            None => (false, Ghost(0)),
        };
        proof {
            lemma_test(set.weight(), c);
        }
        self.pay_loop(Ghost(c), Ghost(0), Ghost(set.weight()));
        r
    }

    /// Pushes the element `id`, which is not open.
    pub fn push(&mut self, id: usize)
        requires
            old(self).inv(),
            id < old(self).v().nodes.at.len(),
            !old(self).v().open.contains(id as nat),
        ensures
            did(*old(self), *final(self), old(self).v().push(id as nat), 0),
            quiet(*old(self), *final(self)),
            final(self).open@ == old(self).open@.push(id),
            final(self).nodes == old(self).nodes,
    {
        proof {
            lemma_ids_contains(self.open@, id);
            lemma_ids_push(self.open@, id);
            lemma_flag_push(self.opened@, self.open@, id);
        }
        self.open.push(id);
        self.opened[id] = true;
        assert(self.opened@ =~= old(self).opened@.update(id as int, true));
    }

    /// Takes the element at the place `i` off the stack.
    #[verifier::rlimit(30)]
    fn take_off(&mut self, i: usize)
        requires
            old(self).apart(),
            i < old(self).open@.len(),
        ensures
            done(*old(self), *final(self), Builder { open: old(self).v().open.remove(i as int), ..old(self).v() }, 0),
            *final(self) == (Bld { open: final(self).open, opened: final(self).opened, ..*old(self) }),
            final(self).open@ == old(self).open@.remove(i as int),
            old(self).v().open[i as int] == old(self).open@[i as int] as nat,
    {
        let id = self.open[i];
        let ghost s = self.stack();
        proof {
            lemma_flag_remove(self.opened@, s, i as int);
        }
        if i == self.open.len() - 1 {
            let _ = self.open.pop();
            assert(self.open@ =~= old(self).open@.remove(i as int));
        } else {
            let _ = self.open.remove(i);
        }
        self.opened[id] = false;
        assert(self.opened@ =~= old(self).opened@.update(id as int, false));
        assert(self.stack() =~= s.remove(i as int));
        assert(ids(self.stack()) =~= ids(s).remove(i as int));
    }

    /// Takes the last element of `open` off the stack, and finishes parsing its children. What this takes
    /// whatever the element is comes back.
    fn drop_current(&mut self) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            old(self).open@.len() > 0,
        ensures
            final(self).v() == (Builder {
                open: old(self).v().open.remove(old(self).open@.len() - 1),
                ..old(self).v()
            }).finish(old(self).open@.last() as nat),
            old(self).inv() ==> did(*old(self), *final(self), old(self).v().pop(), 0),
            quiet(*old(self), *final(self)),
            final(self).open@ == old(self).open@.drop_last(),
            c@ <= 2100,
    {
        let ghost s = self.open@;
        let ghost v = self.v();
        let last = self.open.len() - 1;
        let id = self.open[last];
        self.take_off(last);
        let ghost w = *self;
        let Ghost(c) = self.finish_one(id);
        proof {
            assert(s.remove(s.len() - 1) =~= s.drop_last());
            if old(self).aside@.len() == 0 {
                assert(v.open.remove(s.len() - 1) =~= v.open.drop_last());
                assert(v.open.last() == id as nat);
            }
            assert(w.unit() == old(self).unit());
        }
        Ghost(c)
    }

    #[allow(clippy::len_zero)]
    pub fn pop(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().pop(), 1),
    {
        if self.open.len() > 0 {
            let Ghost(c) = self.drop_current();
            self.pay_flat(Ghost(c), Ghost(0));
        } else {
            self.fail();
        }
    }

    /// Pops the current node, which is the element `t`, one word.
    pub fn pop_the(&mut self, t: &'static [&'static str])
        requires
            old(self).inv(),
            short(t@),
            t@.len() == 1,
        ensures
            did(*old(self), *final(self), old(self).v().pop_the(t@[0]), 2),
    {
        assert(names(t@) =~= names(seq![t@[0]]));
        if self.current_is(&Set::Words(t)) {
            self.pop();
        } else {
            self.fail();
        }
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    pub fn close(&mut self, id: usize)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().close(id as nat), 1),
            quiet(Bld { ops: final(self).ops, ..*old(self) }, *final(self)),
            forall|x: usize| #[trigger] final(self).open@.contains(x) ==> old(self).open@.contains(x),
    {
        let ghost s = self.v().open;
        let ghost o = self.open@;
        proof {
            lemma_open_at(s, s.len(), id as nat);
            self.lemma_unit();
        }
        let ghost n = self.open@.len();
        let ghost mut cost: nat = 2;
        if id < self.opened.len() && self.opened[id] {
            proof {
                lemma_ids_contains(self.open@, id);
            }
            let mut i = self.open.len();
            while i > 0 && self.open[i - 1] != id
                invariant
                    *self == *old(self),
                    s == ids(self.open@),
                    i <= s.len() == n,
                    s.len() == self.open@.len(),
                    forall|j: int| i <= j < s.len() ==> s[j] != id as nat,
                decreases i,
            {
                i -= 1;
            }
            if i > 0 {
                self.take_off(i - 1);
                proof {
                    assert forall|x: usize| #[trigger] self.open@.contains(x) implies o.contains(x) by {
                        let j = self.open@.index_of(x);
                        assert(o[if j < i - 1 { j } else { j + 1 }] == x);
                    }
                }
                let Ghost(c) = self.finish_one(id);
                proof {
                    cost = cost + c;
                }
            }
            proof {
                cost = cost + 2 * n;
            }
        } else {
            proof {
                lemma_ids_contains(self.open@, id);
                if let Some(i) = open_at(s, s.len(), id as nat) {
                    assert(s.contains(id as nat));
                    assert(self.open@[i as int] == id);
                }
            }
        }
        self.pay_flat(Ghost(cost), Ghost(n));
    }

    #[allow(clippy::len_zero)]
    pub fn pop_until(&mut self, set: &Set)
        requires
            old(self).inv(),
            set.ok(),
        ensures
            did(*old(self), *final(self), old(self).v().pop_until(set.v()), set.weight() as int),
    {
        let ghost v = self.v();
        let ghost n = self.open@.len();
        let ghost mut cost: nat = 0;
        let ghost w = set.weight();
        proof {
            self.lemma_unit();
        }
        loop
            invariant
                self.inv(),
                quiet(*old(self), *self),
                v == old(self).v(),
                set.ok(),
                w == set.weight(),
                w >= 1,
                n < self.unit(),
                self.open@.len() <= n,
                v.pop_until(set.v()) == self.v().pop_until(set.v()),
                cost <= (2001 * w + 6000) * (n - self.open@.len()),
            decreases self.open@.len(),
        {
            if self.open.len() == 0 {
                self.fail();
                proof {
                    lemma_fewer(w, n as int, n + 1int, cost);
                }
                self.pay_loop(Ghost(cost), Ghost(n), Ghost(w));
                return;
            }
            let (b, Ghost(c)) = self.last_is(set);
            let ghost m = self.open@.len();
            let Ghost(d) = self.drop_current();
            proof {
                lemma_test_more(w, c);
                lemma_more(w, n - m, cost, c + d + 1);
                cost = cost + c + d + 1;
            }
            if b {
                proof {
                    lemma_fewer(w, n - self.open@.len(), n + 1int, cost);
                }
                self.pay_loop(Ghost(cost), Ghost(n), Ghost(w));
                return;
            }
        }
    }

    pub fn pop_to(&mut self, k: usize)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().pop_to(k as nat), 1),
    {
        if k > self.open.len() {
            self.fail();
            return;
        }
        let ghost v = self.v();
        let ghost n = self.open@.len();
        let ghost mut cost: nat = 1;
        proof {
            self.lemma_unit();
        }
        while self.open.len() > k
            invariant
                self.inv(),
                quiet(*old(self), *self),
                v == old(self).v(),
                n < self.unit(),
                k <= self.open@.len() <= n,
                v.pop_to(k as nat) == self.v().pop_to(k as nat),
                cost <= 2101 * (n - self.open@.len()) + 1,
            decreases self.open@.len(),
        {
            let Ghost(d) = self.drop_current();
            proof {
                cost = cost + d + 1;
            }
        }
        self.pay_flat(Ghost(cost), Ghost(n));
    }

    #[allow(clippy::len_zero)]
    pub fn clear_back_to(&mut self, set: &Set)
        requires
            old(self).inv(),
            set.ok(),
        ensures
            did(*old(self), *final(self), old(self).v().clear_back_to(set.v()), set.weight() as int),
    {
        let ghost v = self.v();
        let ghost n = self.open@.len();
        let ghost mut cost: nat = 0;
        let ghost w = set.weight();
        proof {
            self.lemma_unit();
        }
        loop
            invariant
                self.inv(),
                quiet(*old(self), *self),
                v == old(self).v(),
                set.ok(),
                w == set.weight(),
                w >= 1,
                n < self.unit(),
                self.open@.len() <= n,
                v.clear_back_to(set.v()) == self.v().clear_back_to(set.v()),
                cost <= (2001 * w + 6000) * (n - self.open@.len()),
            decreases self.open@.len(),
        {
            if self.open.len() == 0 {
                self.fail();
                proof {
                    lemma_fewer(w, n as int, n + 1int, cost);
                }
                self.pay_loop(Ghost(cost), Ghost(n), Ghost(w));
                return;
            }
            let (b, Ghost(c)) = self.last_is(set);
            let ghost m = self.open@.len();
            proof {
                lemma_test_more(w, c);
            }
            if b {
                proof {
                    lemma_more(w, n - m, cost, c + 1);
                    lemma_fewer(w, n - m + 1, n + 1int, cost + c + 1);
                }
                self.pay_loop(Ghost(cost + c + 1), Ghost(n), Ghost(w));
                return;
            }
            let Ghost(d) = self.drop_current();
            proof {
                lemma_more(w, n - m, cost, c + d + 1);
                cost = cost + c + d + 1;
            }
        }
    }

    #[allow(clippy::len_zero, unused_assignments)]
    pub fn pop_while(&mut self, set: &'static [&'static str], except: &Set)
        requires
            old(self).inv(),
            short(set@),
            except.ok(),
        ensures
            did(*old(self), *final(self), old(self).v().pop_while(names(set@), except.v()), except.weight() as int),
    {
        let ghost v = self.v();
        let ghost n = self.open@.len();
        let ghost mut cost: nat = 0;
        let ghost w = except.weight();
        let words = Set::Words(set);
        proof {
            self.lemma_unit();
        }
        loop
            invariant
                self.inv(),
                quiet(*old(self), *self),
                v == old(self).v(),
                except.ok(),
                w == except.weight(),
                w >= 1,
                words == Set::Words(set),
                words.ok(),
                n < self.unit(),
                self.open@.len() <= n,
                v.pop_while(names(set@), except.v()) == self.v().pop_while(names(set@), except.v()),
                cost <= (2001 * w + 6000) * (n - self.open@.len()),
            decreases self.open@.len(),
        {
            let mut go = false;
            let ghost m = self.open@.len();
            if self.open.len() > 0 {
                let (a, Ghost(c)) = self.last_is(&words);
                let (b, Ghost(d)) = if a {
                    self.last_is(except)
                } else {
                    (false, Ghost(0))
                };
                go = a && !b;
                proof {
                    lemma_test_more(w, d);
                    lemma_test(1, c);
                }
                if go {
                    let Ghost(e) = self.drop_current();
                    proof {
                        lemma_more(w, n - m, cost, c + d + e + 1);
                        cost = cost + c + d + e + 1;
                    }
                    continue;
                }
                proof {
                    lemma_more(w, n - m, cost, c + d + 1);
                    cost = cost + c + d + 1;
                    lemma_fewer(w, n - m + 1, n + 1int, cost);
                }
            } else {
                proof {
                    lemma_fewer(w, n as int, n + 1int, cost);
                }
            }
            self.pay_loop(Ghost(cost), Ghost(n), Ghost(w));
            return;
        }
    }

    pub fn implied_end_tags(&mut self, except: &Set)
        requires
            old(self).inv(),
            except.ok(),
        ensures
            did(*old(self), *final(self), old(self).v().implied_end_tags(except.v()), except.weight() as int),
    {
        self.pop_while(words!["dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc"], except);
    }

    pub fn expect_current(&mut self, set: &Set)
        requires
            old(self).inv(),
            set.ok(),
        ensures
            did(*old(self), *final(self), old(self).v().expect_current(set.v()), set.weight() + 1int),
    {
        let b = self.current_is(set);
        self.error_if(!b, Kind::ElementNotClosed);
    }

    pub fn has(&mut self, set: &Set, s: Scope) -> (r: bool)
        requires
            old(self).inv(),
            set.ok(),
        ensures
            r == old(self).v().has(set.v(), s),
            did(*old(self), *final(self), old(self).v(), set.weight() as int),
    {
        let ghost v = self.v();
        let ghost n = self.open@.len();
        let ghost mut cost: nat = 0;
        let ghost w = set.weight();
        proof {
            self.lemma_unit();
        }
        let mut i = self.open.len();
        let mut found = false;
        proof {
            lemma_fewer(w, 0, n + 1int, cost);
        }
        while i > 0
            invariant_except_break
                !found,
                cost <= (2001 * w + 6000) * (n + 1),
                v.has(set.v(), s) == v.has_from(i as nat, set.v(), s),
                cost <= (2001 * w + 6000) * (n - i),
            invariant
                *self == *old(self),
                v == self.v(),
                self.open@.len() == n,
                i <= n,
                set.ok(),
                w == set.weight(),
                w >= 1,
            ensures
                found == v.has(set.v(), s),
                cost <= (2001 * w + 6000) * (n + 1),
            decreases i,
        {
            proof {
                lemma_fewer(w, n - i, n + 1int, cost);
            }
            match self.nodes.element(self.open[i - 1]) {
                None => {
                    break;
                },
                Some(e) => {
                    let (a, Ghost(c)) = is_in_html(e, set);
                    let (b, Ghost(d)) = if a {
                        (true, Ghost(0))
                    } else {
                        is_scope_end(s, e)
                    };
                    proof {
                        lemma_test_more(w, c);
                        lemma_more(w, n - i, cost, c + d + 1);
                        cost = cost + c + d + 1;
                        lemma_fewer(w, n - i + 1, n + 1int, cost);
                    }
                    if a || b {
                        found = a;
                        break;
                    }
                },
            }
            i -= 1;
        }
        self.pay_loop(Ghost(cost), Ghost(n), Ghost(w));
        found
    }

    pub fn has_node(&mut self, id: usize) -> (r: bool)
        requires
            old(self).inv(),
        ensures
            r == old(self).v().has_node(id as nat),
            did(*old(self), *final(self), old(self).v(), 1),
    {
        let ghost v = self.v();
        let ghost n = self.open@.len();
        let ghost mut cost: nat = 0;
        proof {
            self.lemma_unit();
        }
        let mut i = self.open.len();
        let mut found = false;
        while i > 0
            invariant_except_break
                !found,
                v.has_node(id as nat) == v.has_node_from(i as nat, id as nat),
                cost <= 6001 * (n - i),
            invariant
                *self == *old(self),
                v == self.v(),
                self.open@.len() == n,
                i <= n,
            ensures
                found == v.has_node(id as nat),
                cost <= 6001 * n,
            decreases i,
        {
            if self.open[i - 1] == id {
                found = true;
                break;
            }
            match self.nodes.element(self.open[i - 1]) {
                None => {
                    break;
                },
                Some(e) => {
                    let (b, Ghost(d)) = is_scope_end(Scope::Default, e);
                    proof {
                        cost = cost + d + 1;
                    }
                    if b {
                        break;
                    }
                },
            }
            i -= 1;
        }
        self.pay_flat(Ghost(cost), Ghost(n));
        found
    }

    fn find_open(&self, set: &Set) -> (r: (Option<usize>, Ghost<nat>))
        requires
            self.aside@.len() == 0,
            set.ok(),
            set.weight() == 1,
        ensures
            id_view(r.0) == self.v().last_open(self.v().open.len(), set.v()),
            r.0 matches Some(i) ==> i < self.v().open.len(),
            r.1@ <= 2001 * self.v().open.len(),
    {
        let ghost v = self.v();
        let ghost n = self.open@.len();
        let ghost mut cost: nat = 0;
        let mut i = self.open.len();
        while i > 0
            invariant
                v == self.v(),
                self.open@.len() == n,
                v.open.len() == n,
                i <= n,
                set.ok(),
                set.weight() == 1,
                v.last_open(n, set.v()) == v.last_open(i as nat, set.v()),
                cost <= 2001 * (n - i),
            decreases i,
        {
            let (b, Ghost(c)) = self.node_is(i - 1, set);
            proof {
                lemma_test(1, c);
                cost = cost + c + 1;
                assert(v.open[i - 1] == self.v().open[i - 1]);
                assert(b ==> v.last_open(i as nat, set.v()) == Some((i - 1) as nat));
                assert(!b ==> v.last_open(i as nat, set.v()) == v.last_open((i - 1) as nat, set.v()));
            }
            if b {
                return (Some(i - 1), Ghost(cost));
            }
            i -= 1;
        }
        (None, Ghost(cost))
    }

    pub fn has_template(&mut self) -> (r: bool)
        requires
            old(self).inv(),
        ensures
            r == old(self).v().has_template(),
            did(*old(self), *final(self), old(self).v(), 1),
    {
        proof {
            self.lemma_unit();
        }
        let ghost n = self.open@.len();
        let (r, Ghost(c)) = self.find_open(&Set::Words(words!["template"]));
        self.pay_flat(Ghost(c), Ghost(n));
        r.is_some()
    }

    pub fn in_template_contents(&mut self) -> (r: bool)
        requires
            old(self).inv(),
        ensures
            r == old(self).v().in_template_contents(),
            did(*old(self), *final(self), old(self).v(), 2),
    {
        let a = self.has_template();
        a || self.context_is(&Set::Words(words!["template"]))
    }

    /// One of the open elements is none of the elements `set`.
    pub fn other_open(&mut self, set: &'static [&'static str]) -> (r: bool)
        requires
            old(self).inv(),
            short(set@),
        ensures
            r == old(self).v().other_open(old(self).v().open.len(), names(set@)),
            did(*old(self), *final(self), old(self).v(), 1),
    {
        let ghost v = self.v();
        let ghost n = self.open@.len();
        let ghost mut cost: nat = 0;
        let words = Set::Words(set);
        proof {
            self.lemma_unit();
        }
        let mut i = self.open.len();
        let mut found = false;
        while i > 0
            invariant_except_break
                !found,
                v.other_open(n, names(set@)) == v.other_open(i as nat, names(set@)),
                cost <= 2001 * (n - i),
            invariant
                *self == *old(self),
                v == self.v(),
                self.open@.len() == n,
                i <= n,
                words == Set::Words(set),
                words.ok(),
            ensures
                found == v.other_open(n, names(set@)),
                cost <= 2001 * n,
            decreases i,
        {
            let (b, Ghost(c)) = self.node_is(i - 1, &words);
            proof {
                lemma_test(1, c);
                cost = cost + c + 1;
            }
            if !b {
                found = true;
                break;
            }
            i -= 1;
        }
        self.pay_flat(Ghost(cost), Ghost(n));
        found
    }

    pub fn close_p_in_scope(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().close_p_in_scope(), 5),
    {
        if self.has(&Set::Words(words!["p"]), Scope::Button) {
            self.close_p();
        }
    }

    pub fn close_p(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().close_p(), 4),
    {
        let p = Set::Words(words!["p"]);
        self.close_element(&p, &p);
    }

    pub fn close_element(&mut self, set: &Set, except: &Set)
        requires
            old(self).inv(),
            set.ok(),
            except.ok(),
        ensures
            did(
                *old(self),
                *final(self),
                old(self).v().close_element(set.v(), except.v()),
                2 * set.weight() + except.weight() + 1int,
            ),
    {
        self.implied_end_tags(except);
        self.expect_current(set);
        self.pop_until(set);
    }

    // The insertion mode.

    pub fn push_template_mode(&mut self, m: Mode)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().push_template_mode(m), 1),
            final(self).open == old(self).open,
            final(self).nodes == old(self).nodes,
            final(self).ops@ >= old(self).ops@,
    {
        self.pay_one();
        self.template_modes.push(m);
    }

    #[allow(clippy::len_zero)]
    pub fn pop_template_mode(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().pop_template_mode(), 0),
            final(self).open == old(self).open,
            final(self).nodes == old(self).nodes,
            final(self).ops@ >= old(self).ops@,
    {
        if self.template_modes.len() > 0 {
            let _ = self.template_modes.pop();
            assert(self.template_modes@ =~= old(self).template_modes@.drop_last());
        } else {
            self.fail();
        }
    }

    /// The mode that an open element stands for: one step of the spec's `reset_from`.
    #[allow(clippy::len_zero)]
    fn mode_for(&self, e: &ElementX, last: bool) -> (r: (Option<Mode>, bool, Ghost<nat>))
        ensures
            ({
                let v = self.v();
                let e = element_view(*e);
                match r.0 {
                    // The mode, or a failure.
                    Some(m) => forall|n: nat|
                        n >= 1 && n <= v.open.len() && last == (n == 1) && (if last && v.context is Some {
                            v.context
                        } else {
                            v.nodes.element(v.open[n - 1])
                        }) == Some(e) ==> #[trigger] v.reset_from(n) == if r.1 { v.fail() } else { v.switch(m) },
                    None => !last && forall|n: nat|
                        n >= 1 && n <= v.open.len() && last == (n == 1) && v.nodes.element(v.open[n - 1])
                            == Some(e) ==> #[trigger] v.reset_from(n) == v.reset_from((n - 1) as nat),
                }
            }),
            r.2@ <= 22000,
    {
        let (b, Ghost(c1)) = is_word(e, words!["td", "th"]);
        if b && !last {
            return (Some(Mode::InCell), false, Ghost(c1));
        }
        let (b, Ghost(c2)) = is_word(e, words!["tr"]);
        if b {
            return (Some(Mode::InRow), false, Ghost(c1 + c2));
        }
        let (b, Ghost(c3)) = is_word(e, words!["tbody", "thead", "tfoot"]);
        if b {
            return (Some(Mode::InTableBody), false, Ghost(c1 + c2 + c3));
        }
        let (b, Ghost(c4)) = is_word(e, words!["caption"]);
        let ghost c = c1 + c2 + c3 + c4;
        if b {
            return (Some(Mode::InCaption), false, Ghost(c));
        }
        let (b, Ghost(c5)) = is_word(e, words!["colgroup"]);
        if b {
            return (Some(Mode::InColumnGroup), false, Ghost(c + c5));
        }
        let (b, Ghost(c6)) = is_word(e, words!["table"]);
        if b {
            return (Some(Mode::InTable), false, Ghost(c + c5 + c6));
        }
        let (b, Ghost(c7)) = is_word(e, words!["template"]);
        let ghost c = c + c5 + c6 + c7;
        if b {
            return if self.template_modes.len() > 0 {
                (Some(self.template_modes[self.template_modes.len() - 1]), false, Ghost(c))
            } else {
                (Some(self.mode), true, Ghost(c))
            };
        }
        let (b, Ghost(c8)) = is_word(e, words!["head"]);
        if b && !last {
            return (Some(Mode::InHead), false, Ghost(c + c8));
        }
        let (b, Ghost(c9)) = is_word(e, words!["body"]);
        if b {
            return (Some(Mode::InBody), false, Ghost(c + c8 + c9));
        }
        let (b, Ghost(c10)) = is_word(e, words!["frameset"]);
        let ghost c = c + c8 + c9 + c10;
        if b {
            return (Some(Mode::InFrameset), false, Ghost(c));
        }
        let (b, Ghost(c11)) = is_word(e, words!["html"]);
        if b {
            let m = if self.head.is_none() {
                Mode::BeforeHead
            } else {
                Mode::AfterHead
            };
            return (Some(m), false, Ghost(c + c11));
        }
        if last {
            (Some(Mode::InBody), false, Ghost(c + c11))
        } else {
            (None, false, Ghost(c + c11))
        }
    }

    pub fn reset_mode(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().reset_mode(), 8),
    {
        let ghost v = self.v();
        let ghost n = self.open@.len();
        let ghost mut cost: nat = 0;
        proof {
            self.lemma_unit();
        }
        let mut i = self.open.len();
        let mut found: Option<Mode> = None;
        while i > 0
            invariant_except_break
                found is None,
                v.reset_mode() == v.reset_from(i as nat),
                cost <= 22001 * (n - i),
            invariant
                *self == *old(self),
                v == self.v(),
                self.open@.len() == n,
                i <= n,
            ensures
                v.reset_mode() == match found {
                    Some(m) => v.switch(m),
                    None => v.fail(),
                },
                cost <= 22001 * n,
            decreases i,
        {
            let last = i == 1;
            let e = if last && self.context.is_some() {
                self.context.as_ref()
            } else {
                self.nodes.element(self.open[i - 1])
            };
            match e {
                None => {
                    break;
                },
                Some(e) => {
                    let (m, bad, Ghost(c)) = self.mode_for(e, last);
                    proof {
                        cost = cost + c + 1;
                    }
                    if m.is_some() {
                        if !bad {
                            found = m;
                        }
                        break;
                    }
                },
            }
            i -= 1;
        }
        proof {
            let u = self.unit();
            assert(22001 * n <= 100000 * (8 * u)) by (nonlinear_arith)
                requires
                    n < u,
            ;
        }
        self.pay(Ghost(cost), Ghost(8));
        match found {
            Some(m) => self.switch(m),
            None => self.fail(),
        }
    }

    pub fn close_template(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().close_template(), 10),
    {
        self.pop_until(&Set::Words(words!["template"]));
        self.clear_formatting();
        self.pop_template_mode();
        self.reset_mode();
    }

    // The list of active formatting elements.

    /// Takes the entry `i` out of the list.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
    fn take_out(&mut self, i: usize)
        requires
            old(self).apart(),
            i < old(self).formatting@.len(),
        ensures
            done(
                *old(self),
                *final(self),
                Builder { formatting: old(self).v().formatting.remove(i as int), ..old(self).v() },
                -1,
            ),
            final(self).nodes == old(self).nodes,
            final(self).open == old(self).open,
            final(self).ops == old(self).ops,
            final(self).cost == old(self).cost,
            final(self).formatting@ == old(self).formatting@.remove(i as int),
            forall|y: usize| #[trigger] elements(final(self).formatting@).contains(y) ==> elements(old(self).formatting@).contains(y),
    {
        let ghost s = self.formatting@;
        let e = self.formatting[i];
        proof {
            lemma_list_remove(self.listed@, s, i as int);
        }
        if i == self.formatting.len() - 1 {
            let _ = self.formatting.pop();
            assert(self.formatting@ =~= s.remove(i as int));
        } else {
            let _ = self.formatting.remove(i);
        }
        if let EntryX::Element(x) = e {
            self.listed[x] = false;
            assert(self.listed@ =~= old(self).listed@.update(x as int, false));
        }
        proof {
            assert(entries(self.formatting@) =~= entries(s).remove(i as int));
            let (a, b) = (elements(self.formatting@), elements(s));
            assert forall|k: int| 0 <= k < a.len() implies simple_at(self.nodes.v(), #[trigger] a[k] as nat) by {
                assert(a.contains(a[k]));
                assert(b.contains(a[k]));
                assert(b[b.index_of(a[k])] == a[k]);
            }
        }
    }

    #[allow(clippy::len_zero)]
    pub fn clear_formatting(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().clear_formatting(), 1),
    {
        let ghost v = self.v();
        let ghost n = self.formatting@.len();
        proof {
            self.lemma_unit();
        }
        self.pay_flat(Ghost(n + 1), Ghost(n));
        let ghost start = *self;
        while self.formatting.len() > 0
            invariant_except_break
                v.clear_formatting() == self.v().clear_formatting(),
            invariant
                did(start, *self, self.v(), 0),
            ensures
                did(start, *self, v.clear_formatting(), 0),
            decreases self.formatting@.len(),
        {
            let last = self.formatting.len() - 1;
            let e = self.formatting[last];
            let ghost s = self.v().formatting;
            assert(s.remove(last as int) =~= s.drop_last());
            assert(s.last() == entry_view(e));
            self.take_out(last);
            if let EntryX::Marker = e {
                break;
            }
        }
    }

    pub fn insert_marker(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().insert_marker(), 2),
    {
        self.pay_one();
        proof {
            lemma_elements_push(self.formatting@, EntryX::Marker);
        }
        self.formatting.push(EntryX::Marker);
        assert(entries(self.formatting@) =~= entries(old(self).formatting@).push(Entry::Marker));
    }

    /// Where the element `id` is on the list.
    #[allow(clippy::collapsible_if)]
    fn find_entry(&self, id: usize) -> (r: (Option<usize>, Ghost<nat>))
        requires
            self.apart(),
        ensures
            id_view(r.0) == entry_of(self.v().formatting, self.v().formatting.len(), id as nat),
            r.0 matches Some(i) ==> i < self.formatting@.len() && self.formatting@[i as int] == EntryX::Element(id),
            r.0 is None ==> r.1@ <= 1,
            r.1@ <= self.formatting@.len() + 1,
            r.0 is Some <==> id < self.listed@.len() && self.listed@[id as int],
            r.0 is Some <==> elements(self.formatting@).contains(id),
    {
        let ghost s = self.v().formatting;
        proof {
            lemma_entry_of(s, s.len(), id as nat);
            if elements(self.formatting@).contains(id) {
                let i = lemma_elements_from(self.formatting@, id);
                assert(s[i] == Entry::Element(id as nat));
                let l = elements(self.formatting@);
                assert(l[l.index_of(id)] < self.listed@.len());
            }
            assert forall|j: int| 0 <= j < s.len() && s[j] == Entry::Element(id as nat) implies elements(self.formatting@).contains(id) by {
                assert(self.formatting@[j] == EntryX::Element(id));
                lemma_elements_has(self.formatting@, j);
            }
        }
        if !(id < self.listed.len() && self.listed[id]) {
            return (None, Ghost(1));
        }
        let mut i = self.formatting.len();
        while i > 0
            invariant
                self.apart(),
                s == self.v().formatting,
                id < self.listed@.len(),
                self.listed@[id as int],
                i <= s.len(),
                forall|j: int| i <= j < s.len() ==> s[j] != Entry::Element(id as nat),
            decreases i,
        {
            if let EntryX::Element(x) = self.formatting[i - 1] {
                if x == id {
                    proof {
                        assert(s[i - 1] == Entry::Element(id as nat));
                        lemma_entry_of(s, s.len(), id as nat);
                        lemma_elements_has(self.formatting@, i - 1);
                    }
                    return (Some(i - 1), Ghost((s.len() - i + 1) as nat));
                }
            }
            i -= 1;
        }
        proof {
            lemma_entry_of(s, s.len(), id as nat);
        }
        (None, Ghost(1))
    }

    /// Takes the element `id` out of the list, if it is there.
    pub fn forget(&mut self, id: usize)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().forget(id as nat), 1),
    {
        let (i, Ghost(c)) = self.find_entry(id);
        proof {
            self.lemma_unit();
        }
        let ghost n = self.formatting@.len();
        self.pay_flat(Ghost(c + n), Ghost(n));
        if let Some(i) = i {
            self.take_out(i);
        }
    }

    pub fn formatting_named(&mut self, name: &Set) -> (r: Option<usize>)
        requires
            old(self).inv(),
            name.ok(),
            name.v().len() == 1,
        ensures
            id_view(r) == old(self).v().formatting_named(old(self).v().formatting.len(), name.v()[0]),
            did(*old(self), *final(self), old(self).v(), name.weight() as int),
    {
        let ghost v = self.v();
        let ghost n = self.formatting@.len();
        let ghost w = name.weight();
        let ghost mut cost: nat = 0;
        proof {
            self.lemma_unit();
            assert(name.v() =~= seq![name.v()[0]]);
        }
        let mut i = self.formatting.len();
        let mut found: Option<usize> = None;
        proof {
            lemma_fewer(w, 0, n + 1int, cost);
        }
        while i > 0
            invariant_except_break
                cost <= (2001 * w + 6000) * (n + 1),
                found is None,
                v.formatting_named(n, name.v()[0]) == v.formatting_named(i as nat, name.v()[0]),
                cost <= (2001 * w + 6000) * (n - i),
            invariant
                *self == *old(self),
                v == self.v(),
                self.formatting@.len() == n,
                i <= n,
                name.ok(),
                name.v() == seq![name.v()[0]],
                w == name.weight(),
                w >= 1,
            ensures
                id_view(found) == v.formatting_named(n, name.v()[0]),
                cost <= (2001 * w + 6000) * (n + 1),
            decreases i,
        {
            proof {
                lemma_fewer(w, n - i, n + 1int, cost);
            }
            assert(v.formatting[i - 1] == entry_view(self.formatting@[i - 1]));
            match self.formatting[i - 1] {
                EntryX::Marker => {
                    break;
                },
                EntryX::Element(x) => {
                    let (b, Ghost(c)) = self.nodes.is_html(x, name);
                    proof {
                        lemma_test(w, c);
                        lemma_more(w, n - i, cost, c + 1);
                        cost = cost + c + 1;
                        lemma_fewer(w, n - i + 1, n + 1int, cost);
                    }
                    if b {
                        found = Some(x);
                        break;
                    }
                },
            }
            i -= 1;
        }
        self.pay_loop(Ghost(cost), Ghost(n), Ghost(w));
        found
    }
}

/// `b` is `a` but for the stack of open elements, the tree and what goes with it.
pub open spec fn quiet(a: Bld, b: Bld) -> bool {
    &&& treed(Bld { open: b.open, broken: b.broken, ..a }, b)
}

/// One test of a loop.
proof fn lemma_test(w: nat, c: nat)
    requires
        c <= SET_C * w,
    ensures
        c + 1 <= 2001 * w + 6000,
        c <= (2001 * w + 6000) * 1,
        w == 1 ==> c <= 2000,
        w >= 1 ==> c + 2001 <= 2001 * w + 6000,
{
    assert(SET_C * w <= 2000 * w) by (nonlinear_arith);
}

proof fn lemma_test_more(w: nat, c: nat)
    requires
        c <= SET_C * w,
        w >= 1,
    ensures
        c + 6000 + 1 <= 2001 * w + 6000,
{
    assert(SET_C * w <= 2000 * w) by (nonlinear_arith);
}

proof fn lemma_more(w: nat, k: int, c: nat, d: nat)
    requires
        k >= 0,
        c <= (2001 * w + 6000) * k,
        d <= 2001 * w + 6000,
    ensures
        c + d <= (2001 * w + 6000) * (k + 1),
{
    let s = (2001 * w + 6000) as int;
    assert(s * (k + 1) == s * k + s) by (nonlinear_arith);
}

proof fn lemma_fewer(w: nat, j: int, k: int, c: nat)
    requires
        0 <= j <= k,
        c <= (2001 * w + 6000) * j,
    ensures
        c <= (2001 * w + 6000) * k,
{
    let s = (2001 * w + 6000) as int;
    assert(s * j <= s * k) by (nonlinear_arith)
        requires
            0 <= j <= k,
            s >= 0,
    ;
}

} // verus!
