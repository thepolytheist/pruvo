//! What the run of the parser costs, for [`crate::run`]: each turn of the tree builder is paid by the bounds
//! on the tokens and on how often one is handed on (`pruvo_html_spec::interp::bounds`).

#[cfg(verus_only)]
use crate::build::{Bld, token_size};
#[cfg(verus_only)]
use crate::tokenize::left;
#[cfg(verus_only)]
use crate::tree_theorems::{PARSE_WORK_C, reached};
#[cfg(verus_only)]
use pruvo_html_spec::builder::{Builder, Mode};
#[cfg(verus_only)]
use pruvo_html_spec::document::{Limits, Outcome, take_token, the_end};
#[cfg(verus_only)]
use pruvo_html_spec::interp::bounded::{
    calls_of, lemma_square, lemma_the_end, tokens_of, tree_of_size,
};
#[cfg(verus_only)]
use pruvo_html_spec::interp::bounds::*;
#[cfg(verus_only)]
use pruvo_html_spec::interp::grown::is_treed;
#[cfg(verus_only)]
use pruvo_html_spec::interp::grown_adopt::net;
#[cfg(verus_only)]
use pruvo_html_spec::interp::grown_copies::paid;
#[cfg(verus_only)]
use pruvo_html_spec::interp::modes::weight;
#[cfg(verus_only)]
use pruvo_html_spec::interp::total::{advances, rank, runs};
#[cfg(verus_only)]
use pruvo_html_spec::interp::whole::{first, holds, lemma_builder_step};
#[cfg(verus_only)]
use pruvo_html_spec::interp::{grown, lengths};
#[cfg(verus_only)]
use pruvo_html_spec::select::Selects;
#[cfg(verus_only)]
use pruvo_html_spec::tokenizer::{Attribute, Token, Tokenizer};
use vstd::prelude::*;

verus! {

/// What the spec's proofs say between two steps, for the input `x`.
pub open spec fn bounded(x: Seq<u32>, w: Builder) -> bool {
    kept(x, w, tokens_of(x.len()), tree_of_size(x.len()))
}

/// The operations of the tree builder `b`, and the most that can still come where the parser is `w`.
pub open spec fn bill(x: Seq<u32>, b: Bld, w: Builder) -> int {
    b.used() + 600 * calls(x, w) + 100 * (purse(x, w) + waiting(w))
}

/// The tree is within the bound for `x`, and at most one step past the limit, but for what was copied.
pub open spec fn reached_by(x: Seq<u32>, l: Limits, w: Builder) -> bool {
    &&& net(w) <= tree_of_size(x.len())
    &&& net(w) <= l.size + 47 * tokens_of(x.len())
    &&& is_treed(w)
    &&& paid(w.nodes, w.selects.copied)
    &&& !w.broken
}

/// The end copies only.
pub proof fn lemma_reached_end(x: Seq<u32>, l: Limits, w: Builder)
    requires
        reached_by(x, l, w),
    ensures
        reached_by(x, l, the_end(w)) || the_end(w).broken,
        net(the_end(w)) <= net(w),
{
    hide(the_end);
    lemma_the_end(w);
}

/// The most operations of the turn in which the first token of `w` is taken and `n` comes out.
pub open spec fn turn_work(w: Builder, n: Builder) -> int {
    457 + (if w.mode == Mode::InTableText && !(first(w) is Character) {
        20 * w.table_characters.len() + 0int
    } else {
        0
    }) + if n.again is None {
        40 * token_size(first(w)) + 0int
    } else {
        0
    }
}

proof fn lemma_attributes_size(a: Seq<Attribute>)
    ensures
        crate::adjust::token_attributes_size(a) == lengths::tag_attributes_size(a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_attributes_size(a.drop_last());
    }
}

/// The size of a token here is part of its size in the spec's bounds.
pub proof fn lemma_token_sizes(t: Token)
    ensures
        token_size(t) <= grown::token_size(t),
{
    match t {
        Token::StartTag(tag) => lemma_attributes_size(tag.attributes),
        Token::EndTag(tag) => lemma_attributes_size(tag.attributes),
        _ => {},
    }
}

/// One turn is paid.
pub proof fn lemma_turn_paid(x: Seq<u32>, l: Limits, a: Bld, b: Bld, w: Builder, n: Builder)
    requires
        holds(x, w),
        !w.stopped,
        w.tokenizer.emitted.len() > 0,
        bounded(x, w),
        n == take_token(w),
        w.nodes.size <= l.size,
        b.used() <= a.used() + turn_work(w, n),
    ensures
        reached_by(x, l, n),
        b.used() + 40 + 60 * purse(x, w) <= bill(x, a, w),
        !n.stopped ==> {
            &&& bounded(x, n)
            &&& 0 <= calls(x, n) < calls(x, w)
            &&& bill(x, b, n) + 40 + 60 * (purse(x, w) - purse(x, n)) <= bill(x, a, w)
            &&& purse(x, n) + grown::token_size(first(w)) <= purse(x, w) + handed_size(n)
        },
        grown::token_size(first(w)) <= purse(x, w),
{
    hide(holds);
    hide(take_token);
    hide(calls);
    hide(purse);
    hide(token_size);
    hide(grown::token_size);
    hide(tree_of_size);
    let (k, z) = (tokens_of(x.len()), tree_of_size(x.len()));
    lemma_kept_builder(x, w, k, z);
    lemma_token_sizes(first(w));
    assert(first(w) is Character ==> token_size(first(w)) == 0) by {
        reveal(token_size);
    }
    lemma_purse(x, w);
    lemma_tokens_first(w.tokenizer.emitted);
    lemma_token_size(first(w));
    lemma_calls(x, w);
    lemma_builder_step(x, w);
    if !n.stopped {
        lemma_purse(x, n);
        lemma_calls_least(x, n);
    }
}

/// Nothing that the bill counts is negative.
pub proof fn lemma_calls_least(x: Seq<u32>, w: Builder)
    requires
        purse(x, w) >= 0,
    ensures
        calls(x, w) >= 0,
{
    hide(weight);
    lemma_weight(w, first(w));
}

/// The tokenizer's step costs the tree builder nothing.
pub proof fn lemma_step_free(x: Seq<u32>, b: Bld, v: Builder, n: Builder)
    requires
        holds(x, v),
        v.tokenizer.emitted.len() == 0,
        bounded(x, v),
        n == (Builder { tokenizer: pruvo_html_spec::outcome::turn(x, v.tokenizer), ..v }),
    ensures
        bounded(x, n),
        bill(x, b, n) <= bill(x, b, v),
{
    hide(holds);
    hide(calls);
    hide(purse);
    hide(pruvo_html_spec::outcome::turn);
    lemma_kept_tokenizer(x, v, tokens_of(x.len()), tree_of_size(x.len()));
}

/// Each step of the tokenizer leaves fewer.
pub(crate) proof fn lemma_left(x: Seq<u32>, t: Tokenizer, u: Tokenizer, v: Tokenizer)
    requires
        advances(x, t, u),
        !(u.emitted.len() > 0 && u.emitted.last() is EndOfFile),
        v.pos == u.pos,
        rank(v.state, v.next(x)) <= rank(u.state, u.next(x)),
    ensures
        left(x, v) + 1 <= left(x, t),
{
}

// The whole run.

/// The bound of `parse_work` with the constant `c`, where the steps for `select` elements are `s`.
pub open spec fn within(c: int, spec: Option<Outcome>, n: nat, limits: Limits, s: Selects, steps: nat) -> bool {
    steps <= c * ((n + s.turns + 1) * (n + reached(spec, n, limits, s.copied) + 1))
}

/// A few more steps for each of `n` characters, of which `m` were left.
pub proof fn lemma_within(c: int, spec: Option<Outcome>, m: nat, n: nat, limits: Limits, t: Selects, steps: nat, more: nat)
    requires
        0 <= c,
        within(c, spec, m, limits, t, steps),
        m <= n,
        more <= 5 * (n + 1),
    ensures
        within(c + 5, spec, n, limits, t, steps + more),
{
    let (s, r) = (reached(spec, m, limits, t.copied) as int, reached(spec, n, limits, t.copied) as int);
    let k = t.turns as int;
    assert((m + 1) * (m + 1) <= (n + 1) * (n + 1)) by (nonlinear_arith)
        requires
            0 <= m <= n,
    ;
    assert(s <= r);
    let (a, b) = ((m + k + 1) * (m + s + 1), (n + k + 1) * (n + r + 1));
    assert(a <= b) by (nonlinear_arith)
        requires
            a == (m + k + 1) * (m + s + 1),
            b == (n + k + 1) * (n + r + 1),
            0 <= m <= n,
            0 <= k,
            0 <= s <= r,
    ;
    assert(n + 1 <= b) by (nonlinear_arith)
        requires
            b == (n + k + 1) * (n + r + 1),
            0 <= n,
            0 <= k,
            0 <= r,
    ;
    assert(c * a <= c * b) by (nonlinear_arith)
        requires
            0 <= c,
            a <= b,
    ;
    assert((c + 5) * b == c * b + 5 * b) by (nonlinear_arith);
}

/// What the run costs in all, for `n` characters and `e` for the element that a fragment goes into: `tok`
/// steps of the tokenizer, and `tree` of the tree builder, in `u` operations and the turns that `t` counts, on a
/// tree of the size `f`.
pub proof fn lemma_all(spec: Option<Outcome>, n: nat, e: nat, limits: Limits, t: Selects, tok: nat, tree: nat, u: nat, f: nat)
    requires
        tok <= 1200 * (5 * n + 5),
        u <= 208 + e + 600 * calls_of(n) + 100 * tokens_of(n),
        tree <= 100_000 * ((u + t.turns) * (f + u + 1)),
        match spec {
            Some(Outcome::Tree(t)) => t.size == f,
            _ => f <= tree_of_size(n) + t.copied && f <= limits.size + 47 * tokens_of(n) + t.copied,
        },
    ensures
        within(PARSE_WORK_C - 10, spec, n + e, limits, t, tok + tree),
{
    let m = n + e;
    let r = t.turns as int;
    let s = reached(spec, m, limits, t.copied) as int;
    lemma_square(n);
    assert((n + 1) * (n + 1) <= (m + 1) * (m + 1)) by (nonlinear_arith)
        requires
            0 <= n <= m,
    ;
    assert(f <= s + 47 * tokens_of(n));
    assert(u <= 61_500 * (m + 1));
    let g = m + s + 1;
    assert(f + u + 1 <= 61_642 * g);
    let h = m + r + 1;
    let q = h * g;
    assert((u + r) * (f + u + 1) <= (61_500 * 61_642) * q) by (nonlinear_arith)
        requires
            0 <= u + r <= 61_500 * h,
            0 <= f + u + 1 <= 61_642 * g,
            q == h * g,
            0 <= g,
            0 <= h,
    ;
    assert(m + 1 <= q) by (nonlinear_arith)
        requires
            q == h * g,
            0 <= m,
            m + 1 <= h,
            1 <= g,
    ;
    assert((PARSE_WORK_C - 10) * q >= 100_000 * ((61_500 * 61_642) * q) + 6_000 * q) by (nonlinear_arith)
        requires
            q >= 0,
            PARSE_WORK_C == 379_100_000_000_000,
    ;
}

} // verus!
