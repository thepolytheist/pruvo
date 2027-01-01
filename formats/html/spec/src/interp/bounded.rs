//! What [`super::bounds`] says of a step, for the whole run, from the start to the outcome.

#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::document::*;
#[cfg(verus_only)]
use crate::input::{decode, decode_from, normalize_from, preprocess, utf16_mark};
#[cfg(verus_only)]
use crate::interp::bounds::*;
#[cfg(verus_only)]
use crate::interp::grown::*;
#[cfg(verus_only)]
use crate::interp::grown_adopt::listed_in;
#[cfg(verus_only)]
use crate::interp::modes::*;
#[cfg(verus_only)]
use crate::interp::stack::*;
#[cfg(verus_only)]
use crate::interp::total::rank;
#[cfg(verus_only)]
use crate::interp::weights::*;
#[cfg(verus_only)]
use crate::interp::whole::*;
#[cfg(verus_only)]
use crate::outcome;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_core::interp::machine::{lemma_done, lemma_go};
#[cfg(verus_only)]
use pruvo_core::machine::Next;
use vstd::prelude::*;

verus! {

/// The nodes of `t` are a tree, no larger than `z` and than the limit.
pub open spec fn tree_within(t: Tree, limits: Limits, z: int) -> bool {
    &&& t.size <= z
    &&& t.size <= limits.size
    &&& t.root < t.nodes.len()
    &&& exists|d: Seq<nat>| #[trigger] tree_with(Nodes { at: t.nodes, size: t.size }, Seq::empty(), Seq::empty(), Seq::empty(), d)
}

proof fn lemma_tree_within(b: Builder, limits: Limits, z: int)
    requires
        is_treed(b),
        b.nodes.size <= z,
        b.nodes.size <= limits.size,
        b.context is Some ==> b.nodes.at.len() >= 2,
    ensures
        tree_within(tree_of(b), limits, z),
{
    reveal(treed);
    let d = choose|d: Seq<nat>| #[trigger] tree_with(b.nodes, b.open, b.formatting, b.patches, d);
    assert(tree_with(b.nodes, Seq::empty(), Seq::empty(), Seq::empty(), d));
    let t = tree_of(b);
    assert(Nodes { at: t.nodes, size: t.size } == b.nodes);
}

/// The whole run.
proof fn lemma_run(x: Seq<u32>, limits: Limits, b: Builder, k: int, z: int)
    requires
        holds(x, b),
        !b.stopped,
        kept(x, b, k, z),
    ensures
        pruvo_core::machine::outcome(machine(x, limits), b) matches Some(Outcome::Tree(t)) ==> tree_within(t, limits, z),
    decreases
            (if ended(b) {
                0nat
            } else {
                1nat
            }),
            x.len() - b.tokenizer.pos,
            rank(b.tokenizer.state, b.tokenizer.next(x)),
            b.tokenizer.emitted.len(),
            weight(b, first(b)),
{
    hide(outcome::turn);
    hide(take_token);
    hide(ready);
    hide(kinds);
    hide(kept);
    hide(is_treed);
    hide(tree_within);
    let c = if b.tokenizer.emitted.len() > 0 {
        take_token(b)
    } else {
        Builder { tokenizer: outcome::turn(x, b.tokenizer), ..b }
    };
    if b.tokenizer.emitted.len() > 0 {
        lemma_builder_step(x, b);
        lemma_kept_builder(x, b, k, z);
    } else {
        lemma_tokenizer_step(x, b);
        lemma_kept_tokenizer(x, b, k, z);
    }
    lemma_done(machine(x, limits), b);
    lemma_go(machine(x, limits), b);
    if let Next::Go(c) = machine(x, limits)(b) {
        lemma_run(x, limits, c, k, z);
    }
    if c.stopped && c.nodes.size <= limits.size {
        lemma_tree_within(c, limits, z);
    }
}

// The start.

proof fn lemma_document_treed(scripting: bool)
    ensures
        ({
            let b = document_start(scripting);
            &&& is_treed(b)
            &&& b.nodes.size == 1
            &&& listed_in(b) == 0
        }),
{
    reveal(treed);
    let b = document_start(scripting);
    let n = b.nodes;
    assert(n.at.len() == 1);
    assert(n.at[0].data is Document);
    crate::interp::sizes::lemma_total_push(Seq::empty(), n.at[0]);
    assert(Seq::<Node>::empty().push(n.at[0]) =~= n.at);
    assert(tree_with(n, b.open, b.formatting, b.patches, seq![0nat]));
}

/// The root of a fragment's document.
proof fn lemma_fragment_treed(context: Context, scripting: bool)
    ensures
        ({
            let b = fragment_start(context, scripting);
            &&& is_treed(b)
            &&& b.nodes.size <= 7
            &&& b.nodes.at.len() >= 2
            &&& listed_in(b) == 0
        }),
{
    hide(Builder::reset_from);
    hide(Builder::reset_mode);
    let e = context.element;
    lemma_document_treed(scripting);
    let b = Builder {
        tokenizer: outcome::initial(
            outcome::Start { content: fragment_content(e, scripting), last_start_tag: None, foreign: false },
        ),
        context: Some(e),
        quirks: context.quirks,
        ..document_start(scripting)
    };
    let a = Seq::<NodeAttribute>::empty();
    let l = Location { parent: 0, before: None };
    let m = b.create_element(Namespace::Html, str("html"), a);
    lemma_create_element_same(b, Namespace::Html, str("html"), a);
    lemma_document(b);
    lemma_new(b, Namespace::Html, str("html"), a, Some(l), b.open);
    reveal_strlit("html");
    reveal_strlit("template");
    assert(str("html").len() == 4 && str("template").len() == 8);
    assert(m.nodes.at.len() == 2);
    assert(m.nodes.at[0] == b.nodes.at[0]);
    assert(m.nodes.children(0).len() == 0);
    assert(!m.nodes.full_document(0));
    assert(m.insert_element(1, Some(l)).nodes == m.nodes.insert(1, l));
    assert(new_size(str("html"), a) <= 5);
    let c = Builder { nodes: m.nodes.insert(1, l), ..m }.push(1);
    let f = if html_in(e, names(seq!["template"])) {
        c.push_template_mode(Mode::InTemplate)
    } else {
        c
    };
    crate::interp::stack::lemma_insert_node(m.nodes, 1, l);
    assert(c.nodes.at.len() == 2);
    assert(c.nodes.size <= 7);
    assert(is_treed(f));
    step_reset_mode(f);
    let g = f.reset_mode();
    let r = fragment_start(context, scripting);
    assert(r.nodes == g.nodes && r.open == g.open && r.formatting == g.formatting);
    lemma_same_nodes(f);
    lemma_fragment_start(Seq::empty(), context, scripting);
    assert(!r.broken && !g.broken);
    assert(is_treed(g));
}

proof fn lemma_same_nodes(b: Builder)
    ensures
        b.reset_mode().nodes == b.nodes,
        b.reset_mode().formatting == b.formatting,
{
    lemma_same_nodes_from(b, b.open.len());
}

proof fn lemma_same_nodes_from(b: Builder, n: nat)
    ensures
        b.reset_from(n).nodes == b.nodes,
        b.reset_from(n).formatting == b.formatting,
    decreases n,
{
    if n > 0 {
        lemma_same_nodes_from(b, (n - 1) as nat);
    }
}

// The size.

/// How large the tokens of `n` characters are together, and one more for the end.
pub open spec fn tokens_of(n: nat) -> int {
    3 * n + 1int
}

/// How often the tree builder processes a token, for `n` characters.
pub open spec fn calls_of(n: nat) -> int {
    34 * tokens_of(n) + 33
}

/// How large the tree gets, for `n` characters.
pub open spec fn tree_of_size(n: nat) -> int {
    7 + 45 * tokens_of(n) * calls_of(n) + (tokens_of(n) + 2) * tokens_of(n)
}

/// What holds at the start.
pub proof fn lemma_start(x: Seq<u32>, o: Options)
    ensures
        holds(x, start(o)),
        !start(o).stopped,
        start(o).nodes.size <= 7,
        purse(x, start(o)) == tokens_of(x.len()),
        waiting(start(o)) == 0,
        kept(x, start(o), tokens_of(x.len()), tree_of_size(x.len())),
        calls(x, start(o)) <= calls_of(x.len()),
{
    hide(holds);
    hide(document_start);
    hide(fragment_start);
    hide(is_treed);
    hide(kinds);
    let b = start(o);
    let n = x.len();
    match o.fragment {
        Some(c) => {
            lemma_fragment_start(x, c, o.scripting);
            lemma_fragment_treed(c, o.scripting);
            lemma_fragment_tokenizer(x, c, o.scripting);
            assert(heavies(kinds(b)) <= 1) by {
                assert(kinds(b).drop_last() =~= Seq::empty());
                assert(heavies(kinds(b).drop_last()) == 0);
            }
        },
        None => {
            lemma_document_start(x, o.scripting);
            lemma_document_treed(o.scripting);
            lemma_document_tokenizer(x, o.scripting);
        },
    }
    let k = tokens_of(n);
    assert(purse(x, b) == k);
    assert(calls(x, b) <= calls_of(n));
    assert(45 * k * calls(x, b) <= 45 * k * calls_of(n)) by (nonlinear_arith)
        requires
            k >= 0,
            calls(x, b) <= calls_of(n),
    ;
    assert((k + 2) * (purse(x, b) + waiting(b)) == (k + 2) * k);
}

proof fn lemma_document_tokenizer(x: Seq<u32>, scripting: bool)
    ensures
        ({
            let b = document_start(scripting);
            &&& purse(x, b) == tokens_of(x.len())
            &&& b.tokenizer.emitted.len() == 0
            &&& waiting(b) == 0
            &&& kinds(b).len() == 0
            &&& b.context is None
        }),
{
    lemma_stock_start(x, outcome::Start { content: outcome::Content::Data, last_start_tag: None, foreign: false });
}

proof fn lemma_fragment_tokenizer(x: Seq<u32>, context: Context, scripting: bool)
    ensures
        ({
            let b = fragment_start(context, scripting);
            &&& purse(x, b) == tokens_of(x.len())
            &&& b.tokenizer.emitted.len() == 0
            &&& waiting(b) == 0
        }),
{
    hide(kinds);
    let b = fragment_start(context, scripting);
    let s = outcome::Start {
        content: fragment_content(context.element, scripting),
        last_start_tag: None,
        foreign: false,
    };
    lemma_stock_start(x, s);
    lemma_fragment_start(x, context, scripting);
    lemma_stock_foreign(x, outcome::initial(s), b.tokenizer);
}

/// Rounds the size up to a constant times the square.
pub proof fn lemma_square(n: nat)
    ensures
        tree_of_size(n) <= 13_800 * ((n + 1) * (n + 1)),
{
    let m = n + 1;
    assert(7 + 45 * (3 * n + 1) * (34 * (3 * n + 1) + 33) + (3 * n + 3) * (3 * n + 1) <= 13_800 * ((n + 1) * (n + 1))) by (nonlinear_arith);
}

/// Decoding and normalizing make nothing longer.
proof fn lemma_normalize_len(x: Seq<u32>, i: int)
    requires
        0 <= i,
    ensures
        i <= x.len() ==> normalize_from(x, i).len() <= x.len() - i,
        i > x.len() ==> normalize_from(x, i).len() == 0,
    decreases x.len() - i,
{
    if i < x.len() {
        lemma_normalize_len(x, i + 1);
        if i + 1 < x.len() {
            lemma_normalize_len(x, i + 2);
        }
    }
}

proof fn lemma_decode_len(x: Seq<u8>, i: int)
    requires
        0 <= i,
    ensures
        i <= x.len() ==> decode_from(x, i).len() <= x.len() - i,
        i > x.len() ==> decode_from(x, i).len() == 0,
    decreases x.len() - i,
{
    if i < x.len() {
        let rest = x.subrange(i, x.len() as int);
        if let Some((c, n)) = pruvo_core::utf8::utf8_first(rest) {
            assert(1 <= n <= rest.len());
            lemma_decode_len(x, i + n);
        } else {
            lemma_decode_len(x, i + crate::input::ill_formed_len(rest));
        }
    }
}

/// **The nodes that a parse gives are a tree, at most quadratic in the input**, on characters.
pub proof fn characters_tree(x: Seq<u32>, o: Options)
    ensures
        spec_characters(x, o) matches Some(Outcome::Tree(t)) ==> tree_within(t, o.limits, 13_800int * ((x.len() + 1) * (x.len() + 1))),
{
    hide(tree_with);
    let y = preprocess(x);
    lemma_normalize_len(x, 0);
    lemma_start(y, o);
    lemma_run(y, o.limits, start(o), tokens_of(y.len()), tree_of_size(y.len()));
    lemma_square(y.len());
    assert((y.len() + 1) * (y.len() + 1) <= (x.len() + 1) * (x.len() + 1)) by (nonlinear_arith)
        requires
            y.len() <= x.len(),
    ;
}

/// The same, on bytes.
pub proof fn bytes_tree(x: Seq<u8>, o: Options)
    ensures
        spec_bytes(x, o) matches Some(Outcome::Tree(t)) ==> tree_within(t, o.limits, 13_800int * ((x.len() + 1) * (x.len() + 1))),
{
    let y = decode(x);
    lemma_decode_len(x, 0);
    lemma_decode_len(x, 3);
    characters_tree(y, o);
    assert((y.len() + 1) * (y.len() + 1) <= (x.len() + 1) * (x.len() + 1)) by (nonlinear_arith)
        requires
            y.len() <= x.len(),
    ;
}

} // verus!
