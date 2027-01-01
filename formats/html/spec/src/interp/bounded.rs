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
use crate::interp::grown_adopt::{listed_in, net};
#[cfg(verus_only)]
use crate::interp::grown_copies::*;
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

/// The nodes of `t` are a tree, no larger than the limit, and no larger than `z` and what was copied. Nothing
/// is copied without a `selectedcontent` element.
pub open spec fn tree_within(t: Tree, limits: Limits, z: int) -> bool {
    &&& t.size <= z + t.copied
    &&& t.copied > 0 ==> has_target(Nodes { at: t.nodes, size: t.size })
    &&& t.size <= limits.size
    &&& t.root < t.nodes.len()
    &&& exists|d: Seq<nat>| #[trigger] tree_with(Nodes { at: t.nodes, size: t.size }, Seq::empty(), Seq::empty(), Seq::empty(), d)
}

proof fn lemma_tree_within(b: Builder, limits: Limits, z: int)
    requires
        is_treed(b),
        net(b) <= z,
        paid(b.nodes, b.selects.copied),
        b.nodes.size <= limits.size,
        b.context is Some ==> b.nodes.at.len() >= 2,
    ensures
        tree_within(tree_of(b), limits, z),
{
    reveal(treed);
    reveal(paid);
    let d = choose|d: Seq<nat>| #[trigger] tree_with(b.nodes, b.open, b.formatting, b.patches, d);
    assert(tree_with(b.nodes, Seq::empty(), Seq::empty(), Seq::empty(), d));
    let t = tree_of(b);
    assert(Nodes { at: t.nodes, size: t.size } == b.nodes);
}

/// The stack is emptied.
proof fn step_pop_all(b: Builder)
    ensures
        step(b, pop_all(b), 0, 0),
        b.nodes.at.len() <= pop_all(b).nodes.at.len(),
        pop_all(b).context == b.context,
        pop_all(b).broken == b.broken,
    decreases b.open.len(),
{
    if b.open.len() > 0 {
        let c = Builder { open: b.open.drop_last(), ..b };
        step_pop(b);
        crate::interp::copies::lemma_finish(c, b.open.last());
        crate::interp::copies::lemma_copies(c.nodes, c.finish(b.open.last()).nodes);
        step_pop_all(b.pop());
    }
}

/// The end leaves a tree, no larger but for what it copies.
pub proof fn lemma_the_end(b: Builder)
    requires
        is_treed(b),
        !b.broken,
        paid(b.nodes, b.selects.copied),
    ensures
        is_treed(the_end(b)),
        net(the_end(b)) <= net(b),
        paid(the_end(b).nodes, the_end(b).selects.copied),
        b.nodes.at.len() <= the_end(b).nodes.at.len(),
        the_end(b).context == b.context,
{
    let c = pop_all(b);
    step_pop_all(b);
    crate::interp::copies::lemma_checkpoint(c);
    crate::interp::copies::lemma_copies(c.nodes, c.checkpoint().nodes);
    lemma_checkpoint_spread(c);
    lemma_spreads(c.nodes, c.checkpoint().nodes, c.open, c.formatting, c.patches);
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
    hide(the_end);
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
    if c.stopped && !c.broken {
        lemma_the_end(c);
        if the_end(c).nodes.size <= limits.size {
            lemma_tree_within(the_end(c), limits, z);
        }
    }
}

// The start.

proof fn lemma_document_treed(scripting: bool)
    ensures
        ({
            let b = document_start(scripting);
            &&& is_treed(b)
            &&& b.nodes.size == 1
            &&& b.selects.copied == 0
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
            &&& b.selects.copied == 0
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
    lemma_new_nodes(b, Namespace::Html, str("html"), a, l, b.open);
    reveal_strlit("html");
    reveal_strlit("template");
    assert(str("html").len() == 4 && str("template").len() == 8);
    assert(m.nodes.at.len() == 2);
    assert(m.nodes.at[0] == b.nodes.at[0]);
    assert(m.nodes.children(0).len() == 0);
    assert(!m.nodes.full_document(0));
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
        b.reset_mode().selects == b.selects,
{
    lemma_same_nodes_from(b, b.open.len());
}

proof fn lemma_same_nodes_from(b: Builder, n: nat)
    ensures
        b.reset_from(n).nodes == b.nodes,
        b.reset_from(n).formatting == b.formatting,
        b.reset_from(n).selects == b.selects,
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

/// None of it looks at the limit.
proof fn lemma_most(x: Seq<u32>, b: Builder, most: nat)
    ensures
        ({
            let c = Builder { most, ..b };
            &&& holds(x, c) == holds(x, b)
            &&& purse(x, c) == purse(x, b)
            &&& waiting(c) == waiting(b)
            &&& kinds(c) == kinds(b)
            &&& is_treed(c) == is_treed(b)
            &&& listed_in(c) == listed_in(b)
            &&& calls(x, c) == calls(x, b)
        }),
{
    let c = Builder { most, ..b };
    if ready(fresh(b)) {
        lemma_ready_same(fresh(b), fresh(c));
    }
    if ready(fresh(c)) {
        lemma_ready_same(fresh(c), fresh(b));
    }
    lemma_weight(b, first(b));
    assert(first(c) == first(b));
}

/// What holds at the start.
pub proof fn lemma_start(x: Seq<u32>, o: Options)
    ensures
        holds(x, start(o)),
        !start(o).stopped,
        start(o).nodes.size <= 7,
        start(o).selects.copied == 0,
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
    let b = match o.fragment {
        Some(c) => fragment_start(c, o.scripting),
        None => document_start(o.scripting),
    };
    lemma_most(x, b, o.limits.size);
    assert(start(o) == (Builder { most: o.limits.size, ..b }));
    reveal(paid);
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

/// **The nodes that a parse gives are a tree, within the caller's limit on its size, and at most quadratic in the
/// input but for what was copied into `selectedcontent` elements**, on characters.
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
