//! The run of the parser: the tokenizer takes its steps, and the tree builder takes each token as soon as
//! there is one ([`pruvo_html_spec::document::machine`]).

#[cfg(verus_only)]
use crate::build::{Again, halt_view, halts, known, limits_view};
use crate::build::{Bld, Halt, Known};
use crate::modes::dispatch::dispatch;
#[cfg(verus_only)]
use crate::modes::dispatch::{may_go, mode_work};
use crate::result::TokenX;
#[cfg(verus_only)]
use crate::result::{token_view, tokens_view};
#[cfg(verus_only)]
use crate::tally::*;
use crate::tok::Tok;
#[cfg(verus_only)]
use crate::tok::{STEP_C, solid};
use crate::token::TokX;
#[cfg(verus_only)]
use crate::tokenize::left;
use crate::tokenize::turn;
use crate::tree_result::LimitsX;
#[cfg(verus_only)]
use crate::tree_theorems::{ends_with, last_selects, next};
use crate::words::word;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_core::interp::machine::{lemma_done, lemma_go};
#[cfg(verus_only)]
use pruvo_core::machine::{Next, after, outcome};
use pruvo_html_spec::builder::Builder;
#[cfg(verus_only)]
use pruvo_html_spec::document::{Limits, Outcome, machine, parser_step, take_token};
#[cfg(verus_only)]
use pruvo_html_spec::interp::bounds::{calls, handed_size, kept, purse, waiting};
#[cfg(verus_only)]
use pruvo_html_spec::interp::grown;
#[cfg(verus_only)]
use pruvo_html_spec::interp::modes::*;
#[cfg(verus_only)]
use pruvo_html_spec::interp::stack::*;
#[cfg(verus_only)]
use pruvo_html_spec::interp::total::rank;
#[cfg(verus_only)]
use pruvo_html_spec::interp::whole::*;
#[cfg(verus_only)]
use pruvo_html_spec::select::Selects;
use pruvo_html_spec::tokenizer::Token;
#[cfg(verus_only)]
use pruvo_html_spec::tokenizer::{Tokenizer, characters};
use pruvo_html_spec::tree_errors::Kind;
#[cfg(verus_only)]
use pruvo_html_spec::{document, outcome as tokens};
use vstd::prelude::*;

verus! {

/// The spec's parser that the tokenizer `k` and the tree builder `b` stand for, where the tokens `q` wait.
pub open spec fn whole(k: Tok, b: Bld, q: Seq<Token>) -> Builder {
    Builder { tokenizer: Tokenizer { emitted: q, ..k.v() }, ..b.v() }
}

/// The machine goes on from `v` to `w`, and so has the same end.
pub open spec fn leads(x: Seq<u32>, l: Limits, v: Builder, w: Builder) -> bool {
    &&& outcome(machine(x, l), v) == outcome(machine(x, l), w)
    &&& forall|s: Selects| #[trigger] ends_with(x, l, w, s) ==> ends_with(x, l, v, s)
}

/// The machine ends from `v`, with the tree builder `c`, for the reason `h`.
pub open spec fn stops(x: Seq<u32>, l: Limits, v: Builder, h: Halt, c: Builder) -> bool {
    &&& outcome(machine(x, l), v) == Some(halt_view(h, c, l))
    &&& ends_with(x, l, v, last_selects(l, c))
}

proof fn lemma_leads(x: Seq<u32>, l: Limits, u: Builder, v: Builder, w: Builder)
    requires
        leads(x, l, u, v),
    ensures
        leads(x, l, v, w) ==> leads(x, l, u, w),
        forall|h: Halt, c: Builder| #[trigger] stops(x, l, v, h, c) ==> stops(x, l, u, h, c),
        leads(x, l, v, v),
{
    hide(ends_with);
}

proof fn lemma_leads_self(x: Seq<u32>, l: Limits, v: Builder)
    ensures
        leads(x, l, v, v),
{
}

/// What holds between two tokens.
pub open spec fn going(x: Seq<u32>, l: Limits, k: Tok, b: Bld, q: Seq<Token>) -> bool {
    &&& k.inv()
    &&& !k.done
    &&& k.v().emitted == Seq::<Token>::empty()
    &&& b.inv()
    &&& holds(x, whole(k, b, q))
    &&& halts(b.v(), l) is None
    &&& bounded(x, whole(k, b, q))
}

/// The parser goes on from `v` to `w`, no further from the end.
pub open spec fn went(x: Seq<u32>, l: Limits, v: Builder, w: Builder) -> bool {
    &&& leads(x, l, v, w)
    &&& w.tokenizer.pos == v.tokenizer.pos
    &&& rank(w.tokenizer.state, w.tokenizer.next(x)) <= rank(v.tokenizer.state, v.tokenizer.next(x))
    &&& ended(v) ==> ended(w)
}

/// What the run has after it gave some tokens to the tree builder: it stops with the spec's outcome, or it
/// goes on.
pub open spec fn fed(x: Seq<u32>, l: Limits, k0: Tok, b0: Bld, q0: Seq<Token>, k: Tok, b: Bld, q: Seq<Token>, r: Option<Halt>) -> bool {
    match r {
        Some(h) => stops(x, l, whole(k0, b0, q0), h, whole(k, b, seq![])) && b.inv() && halts(
            b.v(),
            l,
        ) == Some(h),
        None => {
            &&& going(x, l, k, b, q)
            &&& went(x, l, whole(k0, b0, q0), whole(k, b, q))
            &&& k0.ready() ==> k.ready()
        },
    }
}

/// What that took: it is paid by what the tokens had left, with `e` to spare. The tokenizer took no step.
pub open spec fn spent(x: Seq<u32>, l: Limits, k0: Tok, b0: Bld, q0: Seq<Token>, k: Tok, b: Bld, q: Seq<Token>, r: Option<Halt>, e: int) -> bool {
    &&& k.psi() == k0.psi()
    &&& match r {
        Some(_) => b.used() + e <= bill(x, b0, whole(k0, b0, q0)) && reached_by(x, l, b.v()),
        None => bill(x, b, whole(k, b, q)) + e <= bill(x, b0, whole(k0, b0, q0)),
    }
}

/// The step of the machine, but for `broken`.
proof fn lemma_step(x: Seq<u32>, l: Limits, b: Builder, c: Builder)
    requires
        !c.broken,
        !c.tokenizer.broken,
        c == if b.tokenizer.emitted.len() > 0 {
            take_token(b)
        } else {
            Builder { tokenizer: tokens::turn(x, b.tokenizer), ..b }
        },
    ensures
        match halts(c, l) {
            Some(h) => stops(x, l, b, h, c),
            None => leads(x, l, b, c) && !c.stopped,
        },
{
    hide(tokens::turn);
    hide(take_token);
    hide(document::the_end);
    let m = machine(x, l);
    lemma_go(m, b);
    lemma_done(m, b);
    assert(m(b) == parser_step(x, l, b));
    assert(c == next(x, b));
    if let Next::Go(_) = m(b) {
        assert forall|s: Selects| #[trigger] ends_with(x, l, c, s) implies ends_with(x, l, b, s) by {
            let n = choose|n: nat|
                (#[trigger] after(m, c, n) matches Next::Go(u) && !(m(u) is Go) && s == last_selects(l, next(x, u)));
            assert(after(m, b, n + 1) == after(m, c, n));
        }
    } else {
        assert(after(m, b, 0) == Next::<Builder, Outcome>::Go(b));
    }
}

/// The head is not open "after head", which may put it on the stack again.
proof fn lemma_may_go(b: Builder)
    requires
        ready(b),
    ensures
        may_go(b),
{
    if b.mode is AfterHead {
        let h = b.head->Some_0;
        assert(b.nodes.element(h) is Some);
        if b.open.contains(h) {
            let i = b.open.index_of(h);
            assert(kinds(b)[i] == class_of(b.nodes, h));
            assert(head_then(kinds(b), i));
        }
    }
}

/// What is known where a mode processes the first token of `w`.
proof fn lemma_taking(x: Seq<u32>, w: Builder)
    requires
        holds(x, w),
        w.tokenizer.emitted.len() > 0,
        !(w.skip_newline && w.tokenizer.emitted[0] == Token::Character(0xA)),
    ensures
        may_go(taking(w)),
        switched(taking(w), document::dispatch(taking(w), w.tokenizer.emitted[0]), w.tokenizer.emitted[0]),
{
    hide(document::dispatch);
    let t = w.tokenizer.emitted[0];
    let c = taking(w);
    lemma_ready_same(fresh(w), c);
    lemma_may_go(c);
    lemma_dispatch(c, t);
}

/// `img`, as the tag that was `image`.
fn rename(t: &mut TokX) -> (c: Ghost<nat>)
    requires
        old(t).v() is StartTag,
    ensures
        final(t).v() == crate::build::image(old(t).v()),
        c@ <= 7,
{
    if let TokX::StartTag(tag) = t {
        let (name, c) = word("img");
        proof {
            reveal_strlit("img");
        }
        tag.name = name;
        c
    } else {
        Ghost(0)
    }
}

proof fn lemma_img()
    ensures
        str("img") != str("font"),
        str("img") != str("input"),
{
    reveal_strlit("img");
    reveal_strlit("font");
    reveal_strlit("input");
    assert(str("img").len() == 3 && str("font").len() == 4 && str("input").len() == 5);
}

/// The token that is to be processed again, after `t`.
pub open spec fn handed_on(t: Token, r: Option<bool>) -> Option<Token> {
    match r {
        None => None,
        Some(false) => Some(t),
        Some(true) => Some(crate::build::image(t)),
    }
}

/// One turn of the tree builder, with the token `t`: the spec's `take_token`. The token is still there if it
/// is to be processed again, as `img` if so.
#[verifier::rlimit(60)]
#[allow(clippy::collapsible_if, unused_variables)]
fn take(k: &mut Tok, b: &mut Bld, t: &TokX, what: Known, x: Ghost<Seq<u32>>, q: Ghost<Seq<Token>>) -> (r: Option<bool>)
    requires
        old(k).inv(),
        old(k).v().emitted == Seq::<Token>::empty(),
        old(b).inv(),
        known(t.v(), what),
        holds(x@, whole(*old(k), *old(b), seq![t.v()] + q@)),
    ensures
        final(k).inv(),
        final(k).v().emitted == Seq::<Token>::empty(),
        final(k).done == old(k).done,
        old(k).ready() ==> final(k).ready(),
        final(b).inv(),
        take_token(whole(*old(k), *old(b), seq![t.v()] + q@)) == whole(
            *final(k),
            *final(b),
            match r {
                None => q@,
                Some(false) => seq![t.v()] + q@,
                Some(true) => seq![crate::build::image(t.v())] + q@,
            },
        ),
        r == Some(true) ==> t.v() is StartTag,
        final(k).psi() == old(k).psi(),
        final(b).used() <= old(b).used() + turn_work(
            whole(*old(k), *old(b), seq![t.v()] + q@),
            take_token(whole(*old(k), *old(b), seq![t.v()] + q@)),
        ),
        final(b).v().again == handed_on(t.v(), r),
{
    hide(Tok::psi);
    hide(turn_work);
    hide(holds);
    hide(Tok::inv);
    hide(Tok::ready);
    hide(Tok::v);
    hide(document::dispatch);
    hide(may_go);
    hide(mode_work);
    hide(crate::build::token_size);
    hide(document::tell_tokenizer);
    hide(Builder::error_if);
    hide(switched);
    let ghost w = whole(*k, *b, seq![t.v()] + q@);
    let ghost c = taking(w);
    let ghost tz = Tokenizer { emitted: q@, ..k.v() };
    proof {
        assert(w.tokenizer.emitted[0] == t.v());
        assert(w.tokenizer.emitted.subrange(1, w.tokenizer.emitted.len() as int) =~= q@);
    }
    let ghost before = b.used();
    let skip = b.skips_newline();
    b.begin(Ghost(tz));
    assert(b.v() == c);
    if skip {
        if let TokX::Character(a) = t {
            if *a == 0xA {
                proof {
                    assert(mode_work(c, t.v()) >= 0) by {
                        reveal(mode_work);
                    }
                    lemma_work(w, c, None, before, b.used());
                }
                return None;
            }
        }
    }
    proof {
        lemma_taking(x@, w);
    }
    dispatch(b, t, what);
    let r = take_rest(k, b, t, q, Ghost(c));
    proof {
        lemma_work(w, c, r, before, b.used());
    }
    r
}

/// The operations of a turn, as `tally` counts them.
proof fn lemma_work(w: Builder, c: Builder, r: Option<bool>, before: nat, now: nat)
    requires
        w.tokenizer.emitted.len() > 0,
        c == taking(w),
        r is None <==> take_token(w).again is None,
        now <= before + mode_work(c, w.tokenizer.emitted[0]) + 17 + if r is None {
            40 * crate::build::token_size(w.tokenizer.emitted[0])
        } else {
            0
        },
    ensures
        now <= before + turn_work(w, take_token(w)),
{
    hide(take_token);
    hide(crate::build::token_size);
}

/// What a mode leaves of the tokenizer.
proof fn lemma_switched(c: Builder, d: Builder, t: Token)
    requires
        switched(c, d, t),
    ensures
        d.tokenizer.emitted == c.tokenizer.emitted,
        d.tokenizer.state == c.tokenizer.state || d.tokenizer.state is Rcdata || d.tokenizer.state is Rawtext
            || d.tokenizer.state is ScriptData || d.tokenizer.state is Plaintext,
{
}

proof fn lemma_told_as(d: Builder, e: bool)
    ensures
        ({
            let n = d.error_if(e, Kind::NonVoidHtmlElementStartTagWithTrailingSolidus);
            n == (Builder { errors: n.errors, ..d })
        }),
{
}

/// The tokenizer `k` and the tree builder `b` stand for `n`, once the tokenizer is told.
proof fn lemma_whole_is(k: Tok, b: Bld, n: Builder, q: Seq<Token>)
    requires
        b.v() == (Builder { tokenizer: b.v().tokenizer, ..n }),
        n.tokenizer.emitted == q,
        k.v() == (Tokenizer {
            foreign: b.v().current_namespace() matches Some(ns) && ns != pruvo_html_spec::tree::Namespace::Html,
            emitted: Seq::empty(),
            ..n.tokenizer
        }),
    ensures
        document::tell_tokenizer(n) == whole(k, b, q),
{
}

/// What comes after a mode has processed the token `t`.
#[verifier::rlimit(60)]
#[allow(unused_variables)]
fn take_rest(k: &mut Tok, b: &mut Bld, t: &TokX, q: Ghost<Seq<Token>>, c: Ghost<Builder>) -> (r: Option<bool>)
    requires
        old(k).inv(),
        old(k).v().emitted == Seq::<Token>::empty(),
        old(b).inv(),
        old(b).tokenizer@ == (Tokenizer { emitted: q@, ..old(k).v() }),
        c@.tokenizer == old(b).tokenizer@,
        switched(c@, old(b).v(), t.v()),
        match old(b).again {
            Again::No => true,
            Again::Same(u) => u@ == t.v(),
            Again::Image(u) => t.v() is StartTag && u@ == crate::build::image(t.v()),
        },
    ensures
        final(k).inv(),
        final(k).v().emitted == Seq::<Token>::empty(),
        final(k).done == old(k).done,
        old(k).ready() ==> final(k).ready(),
        final(b).inv(),
        ({
            let d = old(b).v();
            document::tell_tokenizer(
                match d.again {
                    Some(u) => Builder {
                        tokenizer: Tokenizer { emitted: seq![u] + d.tokenizer.emitted, ..d.tokenizer },
                        ..d
                    },
                    None => d.error_if(
                        t.v() is StartTag && t.v()->StartTag_0.self_closing && !d.acknowledged,
                        Kind::NonVoidHtmlElementStartTagWithTrailingSolidus,
                    ),
                },
            )
        }) == whole(
            *final(k),
            *final(b),
            match r {
                None => q@,
                Some(false) => seq![t.v()] + q@,
                Some(true) => seq![crate::build::image(t.v())] + q@,
            },
        ),
        r == Some(true) ==> t.v() is StartTag,
        final(k).psi() == old(k).psi(),
        final(b).used() <= old(b).used() + 2,
        r is None <==> old(b).again is No,
        final(b).v().again == handed_on(t.v(), r),
{
    hide(Tok::psi);
    hide(Tok::inv);
    hide(Tok::ready);
    hide(Tok::v);
    hide(whole);
    hide(switched);
    hide(document::tell_tokenizer);
    hide(Builder::error_if);
    hide(Builder::current_namespace);
    let ghost d = b.v();
    let ghost k0 = k.v();
    proof {
        lemma_switched(c@, d, t.v());
    }
    let s = b.new_state();
    let again = b.is_again();
    if again.is_none() {
        let open = match t {
            TokX::StartTag(tag) => tag.self_closing,
            _ => false,
        };
        let e = open && !b.is_acknowledged();
        b.error_if(e, Kind::NonVoidHtmlElementStartTagWithTrailingSolidus);
    }
    let foreign = b.is_foreign();
    k.tell(s, foreign);
    proof {
        let flag = t.v() is StartTag && t.v()->StartTag_0.self_closing && !d.acknowledged;
        let n = match d.again {
            Some(u) => Builder { tokenizer: Tokenizer { emitted: seq![u] + d.tokenizer.emitted, ..d.tokenizer }, ..d },
            None => d.error_if(flag, Kind::NonVoidHtmlElementStartTagWithTrailingSolidus),
        };
        lemma_told_as(d, flag);
        lemma_whole_is(*k, *b, n, n.tokenizer.emitted);
    }
    again
}

/// A turn of the tree builder in the run: `v` is where the run started, and `n` comes after `w`.
proof fn lemma_turned(x: Seq<u32>, l: Limits, v: Builder, w: Builder, n: Builder)
    requires
        went(x, l, v, w),
        holds(x, w),
        w.tokenizer.emitted.len() > 0,
        n == take_token(w),
        !w.stopped,
    ensures
        match halts(n, l) {
            Some(h) => stops(x, l, v, h, n),
            None => holds(x, n) && went(x, l, v, n) && nearer(x, n, w) && !n.stopped,
        },
        n.tokenizer.pos == w.tokenizer.pos,
        rank(n.tokenizer.state, n.tokenizer.next(x)) <= rank(w.tokenizer.state, w.tokenizer.next(x)),
{
    hide(holds);
    hide(take_token);
    hide(rank);
    hide(closer);
    lemma_builder_step(x, w);
    lemma_step(x, l, w, n);
    lemma_leads(x, l, v, w, n);
    lemma_same_place(x, w);
}

/// The tree builder leaves the place of the tokenizer.
proof fn lemma_same_place(x: Seq<u32>, w: Builder)
    requires
        holds(x, w),
        w.tokenizer.emitted.len() > 0,
    ensures
        take_token(w).tokenizer.pos == w.tokenizer.pos,
        rank(take_token(w).tokenizer.state, take_token(w).tokenizer.next(x)) <= rank(
            w.tokenizer.state,
            w.tokenizer.next(x),
        ),
{
    hide(document::dispatch);
    hide(holds);
    let t = w.tokenizer.emitted[0];
    if !(w.skip_newline && t == Token::Character(0xA)) {
        lemma_taking(x, w);
    }
}

/// Which tokens wait does not matter once the parser stops.
proof fn lemma_halt(x: Seq<u32>, l: Limits, h: Halt, k: Tok, b: Bld, q: Seq<Token>)
    ensures
        forall|v: Builder| #[trigger] stops(x, l, v, h, whole(k, b, q)) ==> stops(x, l, v, h, whole(k, b, seq![])),
{
    hide(document::the_end);
    hide(ends_with);
    hide(outcome);
    pruvo_html_spec::interp::ending::lemma_the_end_apart(whole(k, b, q), whole(k, b, seq![]));
    pruvo_html_spec::interp::ending::lemma_the_end_apart(whole(k, b, seq![]), whole(k, b, q));
}

/// What one turn of `feed` leaves of the bill. `v` is where `feed` started, with a token of the size `z`.
#[verifier::rlimit(40)]
proof fn lemma_feed_turn(x: Seq<u32>, l: Limits, v: Builder, w: Builder, n: Builder, b0: Bld, a: Bld, b: Bld, z: int)
    requires
        holds(x, w),
        halts(w, l) is None,
        w.tokenizer.emitted.len() > 0,
        bounded(x, w),
        n == take_token(w),
        b.used() <= a.used() + turn_work(w, n),
        bill(x, a, w) + 60 * (purse(x, v) - purse(x, w)) <= bill(x, b0, v) + z + 3,
        purse(x, w) + z <= purse(x, v) + grown::token_size(first(w)),
        z >= 0,
    ensures
        reached_by(x, l, n),
        b.used() + 30 <= bill(x, b0, v),
        !n.stopped ==> {
            &&& bounded(x, n)
            &&& 0 <= calls(x, n) < calls(x, w)
            &&& bill(x, b, n) + 60 * (purse(x, v) - purse(x, n)) <= bill(x, b0, v) + z
            &&& purse(x, n) + z <= purse(x, v) + handed_size(n)
            &&& n.again is None ==> bill(x, b, n) + 30 <= bill(x, b0, v)
        },
{
    hide(holds);
    hide(take_token);
    hide(calls);
    hide(purse);
    hide(turn_work);
    hide(bounded);
    hide(reached_by);
    hide(grown::token_size);
    lemma_turn_paid(x, l, a, b, w, n);
}

/// Processes the token `t`, as often as the modes hand it on.
#[verifier::rlimit(120)]
fn feed(k: &mut Tok, b: &mut Bld, t: TokX, l: &LimitsX, x: Ghost<Seq<u32>>, q: Ghost<Seq<Token>>) -> (r: Option<Halt>)
    requires
        going(x@, limits_view(*l), *old(k), *old(b), seq![t.v()] + q@),
    ensures
        fed(x@, limits_view(*l), *old(k), *old(b), seq![t.v()] + q@, *final(k), *final(b), q@, r),
        spent(x@, limits_view(*l), *old(k), *old(b), seq![t.v()] + q@, *final(k), *final(b), q@, r, 30),
{
    hide(holds);
    hide(Tok::inv);
    hide(Tok::ready);
    hide(Tok::v);
    hide(Tok::psi);
    hide(leads);
    hide(stops);
    hide(ended);
    hide(take_token);
    hide(rank);
    hide(calls);
    hide(purse);
    hide(waiting);
    hide(kept);
    hide(turn_work);
    hide(crate::build::token_size);
    hide(grown::token_size);
    let ghost lim = limits_view(*l);
    let ghost t0 = t.v();
    let ghost z = crate::build::token_size(t0) as int;
    let mut now = t;
    let mut what = b.know(&now);
    let ghost v0 = whole(*old(k), *old(b), seq![t0] + q@);
    proof {
        lemma_token_sizes(t0);
        lemma_leads_self(x@, lim, v0);
    }
    loop
        invariant
            lim == limits_view(*l),
            t0 == t.v(),
            z >= 0,
            known(now.v(), what),
            going(x@, lim, *k, *b, seq![now.v()] + q@),
            went(x@, lim, v0, whole(*k, *b, seq![now.v()] + q@)),
            old(k).ready() ==> k.ready(),
            v0 == whole(*old(k), *old(b), seq![t0] + q@),
            k.psi() == old(k).psi(),
            bill(x@, *b, whole(*k, *b, seq![now.v()] + q@)) + 60 * (purse(x@, v0) - purse(x@, whole(*k, *b, seq![now.v()] + q@)))
                <= bill(x@, *old(b), v0) + z + 2,
            purse(x@, whole(*k, *b, seq![now.v()] + q@)) + z <= purse(x@, v0) + grown::token_size(now.v()),
        ensures
            false,
        decreases calls(x@, whole(*k, *b, seq![now.v()] + q@)),
    {
        let ghost w = whole(*k, *b, seq![now.v()] + q@);
        let ghost n = take_token(w);
        proof {
            lemma_turned(x@, lim, v0, w, n);
        }
        b.count(Ghost(1));
        assert(w == whole(*k, *b, seq![now.v()] + q@));
        let ghost a = *b;
        let again = take(k, b, &now, what, x, q);
        let ghost u = match again {
            None => q@,
            Some(false) => seq![now.v()] + q@,
            Some(true) => seq![crate::build::image(now.v())] + q@,
        };
        assert(n == whole(*k, *b, u));
        assert(first(w) == now.v());
        proof {
            lemma_feed_turn(x@, lim, v0, w, n, *old(b), a, *b, z);
        }
        let h = b.halts(l);
        if let Some(h) = h {
            proof {
                lemma_halt(x@, lim, h, *k, *b, u);
            }
            return Some(h);
        }
        match again {
            None => {
                return None;
            },
            Some(false) => {},
            Some(true) => {
                proof {
                    lemma_img();
                }
                let c = rename(&mut now);
                b.count(c);
                what = Known { font: false, hidden: false };
            },
        }
        assert(seq![now.v()] + q@ == u);
        assert(n == whole(*k, *b, u));
    }
}

/// Two parts of the run, one after the other.
#[verifier::rlimit(40)]
proof fn lemma_fed(x: Seq<u32>, l: Limits, k0: Tok, b0: Bld, q0: Seq<Token>, k1: Tok, b1: Bld, q1: Seq<Token>, k: Tok, b: Bld, q: Seq<Token>, r: Option<Halt>, d: int, e: int)
    requires
        fed(x, l, k0, b0, q0, k1, b1, q1, None),
        fed(x, l, k1, b1, q1, k, b, q, r),
        spent(x, l, k0, b0, q0, k1, b1, q1, None, d),
        spent(x, l, k1, b1, q1, k, b, q, r, e),
    ensures
        fed(x, l, k0, b0, q0, k, b, q, r),
        spent(x, l, k0, b0, q0, k, b, q, r, d + e),
        r is Some ==> forall|p: Seq<Token>| #[trigger] spent(x, l, k0, b0, q0, k, b, p, r, d + e),
        r is Some ==> forall|p: Seq<Token>| #[trigger] fed(x, l, k0, b0, q0, k, b, p, r),
{
    hide(holds);
    hide(Tok::inv);
    hide(Tok::ready);
    hide(Tok::v);
    hide(Tok::psi);
    hide(rank);
    hide(ended);
    hide(bill);
    hide(leads);
    hide(stops);
    lemma_leads(x, l, whole(k0, b0, q0), whole(k1, b1, q1), whole(k, b, q));
}

/// One turn of a loop, counted.
proof fn lemma_counted(x: Seq<u32>, l: Limits, k0: Tok, b0: Bld, q0: Seq<Token>, k: Tok, a: Bld, b: Bld, q: Seq<Token>, e: int)
    requires
        fed(x, l, k0, b0, q0, k, a, q, None),
        spent(x, l, k0, b0, q0, k, a, q, None, e),
        b.v() == a.v(),
        b.inv(),
        b.used() <= a.used() + 1,
    ensures
        fed(x, l, k0, b0, q0, k, b, q, None),
        spent(x, l, k0, b0, q0, k, b, q, None, e - 1),
{
    hide(holds);
    hide(Tok::inv);
    hide(Tok::ready);
    hide(Tok::v);
    hide(Tok::psi);
    hide(rank);
    hide(ended);
    hide(bounded);
}

/// The start of a part, and its end if it goes on.
proof fn lemma_fed_ends(x: Seq<u32>, l: Limits, k0: Tok, b0: Bld, q0: Seq<Token>, k: Tok, b: Bld, q: Seq<Token>)
    ensures
        going(x, l, k0, b0, q0) ==> fed(x, l, k0, b0, q0, k0, b0, q0, None),
        spent(x, l, k0, b0, q0, k0, b0, q0, None, 0),
        fed(x, l, k0, b0, q0, k, b, q, None) ==> going(x, l, k, b, q) && b.inv(),
{
}

/// What `n` characters leave to spare: enough for the loops that give them.
pub open spec fn least(n: nat) -> int {
    if n > 0 {
        20
    } else {
        0
    }
}

proof fn lemma_spare(x: Seq<u32>, l: Limits, k0: Tok, b0: Bld, q0: Seq<Token>, k: Tok, b: Bld, q: Seq<Token>, r: Option<Halt>, d: int, e: int)
    requires
        spent(x, l, k0, b0, q0, k, b, q, r, d),
        e <= d,
    ensures
        spent(x, l, k0, b0, q0, k, b, q, r, e),
{
}

/// Gives the characters `s` to the tree builder.
#[allow(clippy::ptr_arg, unused_variables)]
fn feed_text(k: &mut Tok, b: &mut Bld, s: &Vec<u32>, l: &LimitsX, x: Ghost<Seq<u32>>, q: Ghost<Seq<Token>>) -> (r: Option<Halt>)
    requires
        going(x@, limits_view(*l), *old(k), *old(b), characters(s@) + q@),
    ensures
        fed(x@, limits_view(*l), *old(k), *old(b), characters(s@) + q@, *final(k), *final(b), q@, r),
        spent(x@, limits_view(*l), *old(k), *old(b), characters(s@) + q@, *final(k), *final(b), q@, r, least(s@.len())),
{
    hide(going);
    hide(fed);
    hide(spent);
    let mut i: usize = 0;
    let ghost lim = limits_view(*l);
    let ghost q0 = characters(s@) + q@;
    assert(s@.skip(0) =~= s@);
    proof {
        lemma_fed_ends(x@, lim, *k, *b, q0, *k, *b, q0);
    }
    while i < s.len()
        invariant
            i <= s@.len(),
            lim == limits_view(*l),
            q0 == characters(s@) + q@,
            fed(x@, lim, *old(k), *old(b), q0, *k, *b, characters(s@.skip(i as int)) + q@, None),
            spent(x@, lim, *old(k), *old(b), q0, *k, *b, characters(s@.skip(i as int)) + q@, None, least(i as nat)),
        decreases s@.len() - i,
    {
        let ghost b2 = *b;
        proof {
            lemma_fed_ends(x@, lim, *old(k), *old(b), q0, *k, *b, characters(s@.skip(i as int)) + q@);
        }
        b.count(Ghost(1));
        proof {
            lemma_counted(x@, lim, *old(k), *old(b), q0, *k, b2, *b, characters(s@.skip(i as int)) + q@, least(i as nat));
        }
        let c = s[i];
        let ghost rest = characters(s@.skip(i + 1)) + q@;
        proof {
            assert(characters(s@.skip(i as int)) + q@ =~= seq![Token::Character(c)] + rest);
        }
        let ghost (k1, b1) = (*k, *b);
        proof {
            lemma_fed_ends(x@, lim, *old(k), *old(b), q0, *k, *b, characters(s@.skip(i as int)) + q@);
        }
        let r = feed(k, b, TokX::Character(c), l, x, Ghost(rest));
        proof {
            lemma_fed(x@, lim, *old(k), *old(b), q0, k1, b1, characters(s@.skip(i as int)) + q@, *k, *b, rest, r, least(i as nat) - 1, 30);
            lemma_spare(x@, lim, *old(k), *old(b), q0, *k, *b, if r is Some {
                q@
            } else {
                rest
            }, r, least(i as nat) + 29, 20);
        }
        if r.is_some() {
            return r;
        }
        i += 1;
    }
    assert(characters(s@.skip(i as int)) + q@ =~= q@);
    None
}

/// The tokens of the first of `s`, and of the others.
proof fn lemma_first(s: Seq<TokenX>)
    requires
        s.len() > 0,
    ensures
        tokens_view(s) == token_view(s[0]) + tokens_view(s.skip(1)),
    decreases s.len(),
{
    if s.len() == 1 {
        assert(s.skip(1) =~= Seq::empty());
        assert(s.drop_last() =~= Seq::empty());
        assert(tokens_view(s.drop_last()) =~= Seq::empty());
        assert(tokens_view(s) =~= token_view(s[0]) + tokens_view(s.skip(1)));
    } else {
        let p = s.drop_last();
        lemma_first(p);
        assert(p.skip(1) =~= s.skip(1).drop_last());
        assert(s.skip(1).last() == s.last());
        assert(p[0] == s[0]);
        assert(tokens_view(s) =~= token_view(s[0]) + tokens_view(s.skip(1)));
    }
}

/// Gives the token `t` to the tree builder, or its characters.
fn feed_token(k: &mut Tok, b: &mut Bld, t: TokenX, l: &LimitsX, x: Ghost<Seq<u32>>, q: Ghost<Seq<Token>>) -> (r: Option<Halt>)
    requires
        going(x@, limits_view(*l), *old(k), *old(b), token_view(t) + q@),
        t matches TokenX::Text(s) ==> s@.len() > 0,
    ensures
        fed(x@, limits_view(*l), *old(k), *old(b), token_view(t) + q@, *final(k), *final(b), q@, r),
        spent(x@, limits_view(*l), *old(k), *old(b), token_view(t) + q@, *final(k), *final(b), q@, r, 20),
{
    hide(going);
    hide(fed);
    hide(spent);
    let ghost q0 = token_view(t) + q@;
    let t = match t {
        TokenX::Text(s) => {
            return feed_text(k, b, &s, l, x, q);
        },
        TokenX::Doctype(d) => TokX::Doctype(d),
        TokenX::StartTag(t) => TokX::StartTag(t),
        TokenX::EndTag(t) => TokX::EndTag(t),
        TokenX::Comment(s) => TokX::Comment(s),
        TokenX::ProcessingInstruction { target, data } => TokX::ProcessingInstruction { target, data },
        TokenX::EndOfFile => TokX::EndOfFile,
    };
    let r = feed(k, b, t, l, x, q);
    proof {
        lemma_spare(x@, limits_view(*l), *old(k), *old(b), q0, *k, *b, q@, r, 30, 20);
    }
    r
}

/// Gives the tokens `ts` and the characters `s` after them to the tree builder.
#[verifier::rlimit(40)]
fn feed_all(k: &mut Tok, b: &mut Bld, ts: Vec<TokenX>, s: &Vec<u32>, l: &LimitsX, x: Ghost<Seq<u32>>) -> (r: Option<Halt>)
    requires
        going(x@, limits_view(*l), *old(k), *old(b), tokens_view(ts@) + characters(s@)),
        solid(ts@),
    ensures
        fed(x@, limits_view(*l), *old(k), *old(b), tokens_view(ts@) + characters(s@), *final(k), *final(b), Seq::empty(), r),
        spent(x@, limits_view(*l), *old(k), *old(b), tokens_view(ts@) + characters(s@), *final(k), *final(b), Seq::empty(), r, 0),
{
    hide(going);
    hide(fed);
    hide(spent);
    hide(token_view);
    let ghost lim = limits_view(*l);
    let ghost all = ts@;
    let ghost q0 = tokens_view(ts@) + characters(s@);
    let ghost none = Seq::<Token>::empty();
    let mut left = ts;
    let mut i: usize = 0;
    assert(all.skip(0) =~= all);
    proof {
        lemma_fed_ends(x@, lim, *k, *b, q0, *k, *b, q0);
    }
    while i < left.len()
        invariant
            all == ts@,
            solid(all),
            i <= left@.len() == all.len(),
            lim == limits_view(*l),
            none == Seq::<Token>::empty(),
            q0 == tokens_view(all) + characters(s@),
            forall|j: int| i <= j < all.len() ==> left@[j] == all[j],
            fed(x@, lim, *old(k), *old(b), q0, *k, *b, tokens_view(all.skip(i as int)) + characters(s@), None),
            spent(x@, lim, *old(k), *old(b), q0, *k, *b, tokens_view(all.skip(i as int)) + characters(s@), None, 0),
        decreases left@.len() - i,
    {
        let ghost b2 = *b;
        proof {
            lemma_fed_ends(x@, lim, *old(k), *old(b), q0, *k, *b, tokens_view(all.skip(i as int)) + characters(s@));
        }
        b.count(Ghost(1));
        proof {
            lemma_counted(x@, lim, *old(k), *old(b), q0, *k, b2, *b, tokens_view(all.skip(i as int)) + characters(s@), 0);
        }
        let mut t = TokenX::EndOfFile;
        left.set_and_swap(i, &mut t);
        let ghost rest = tokens_view(all.skip(i + 1)) + characters(s@);
        proof {
            lemma_first(all.skip(i as int));
            assert(all.skip(i as int).skip(1) =~= all.skip(i + 1));
            assert(tokens_view(all.skip(i as int)) + characters(s@) =~= token_view(t) + rest);
        }
        let ghost (k1, b1) = (*k, *b);
        proof {
            lemma_fed_ends(x@, lim, *old(k), *old(b), q0, *k, *b, tokens_view(all.skip(i as int)) + characters(s@));
        }
        let r = feed_token(k, b, t, l, x, Ghost(rest));
        proof {
            lemma_fed(x@, lim, *old(k), *old(b), q0, k1, b1, tokens_view(all.skip(i as int)) + characters(s@), *k, *b, rest, r, -1, 20);
            assert(r is Some ==> fed(x@, lim, *old(k), *old(b), q0, *k, *b, none, r));
            lemma_spare(x@, lim, *old(k), *old(b), q0, *k, *b, if r is Some {
                none
            } else {
                rest
            }, r, 19, 0);
        }
        if r.is_some() {
            return r;
        }
        i += 1;
    }
    assert(all.skip(i as int) =~= Seq::empty());
    assert(tokens_view(all.skip(i as int)) + characters(s@) =~= characters(s@) + Seq::<Token>::empty());
    let ghost (k1, b1) = (*k, *b);
    proof {
        lemma_fed_ends(x@, lim, *old(k), *old(b), q0, *k, *b, characters(s@) + Seq::<Token>::empty());
    }
    let r = feed_text(k, b, s, l, x, Ghost(Seq::empty()));
    proof {
        lemma_fed(x@, lim, *old(k), *old(b), q0, k1, b1, characters(s@) + Seq::<Token>::empty(), *k, *b, Seq::empty(), r, 0, least(s@.len()));
        lemma_spare(x@, lim, *old(k), *old(b), q0, *k, *b, Seq::empty(), r, least(s@.len()), 0);
    }
    r
}

/// The tokenizer is in the input as long as no token waits.
proof fn lemma_ready_in(k: Tok, x: Seq<u32>, v: Builder)
    requires
        holds(x, v),
        v.tokenizer == k.v(),
        k.v().emitted == Seq::<Token>::empty(),
    ensures
        k.pos <= x.len(),
        k.v().pos <= x.len(),
{
}

/// Each round takes the tokenizer closer to the end.
proof fn lemma_round(x: Seq<u32>, l: Limits, v: Builder, n: Builder, z: Builder)
    requires
        pruvo_html_spec::interp::total::advances(x, v.tokenizer, n.tokenizer),
        went(x, l, n, z),
        v.tokenizer.emitted == Seq::<Token>::empty(),
        z.tokenizer.emitted == Seq::<Token>::empty(),
    ensures
        ({
            let (t, u) = (v.tokenizer, z.tokenizer);
            t.pos < u.pos <= x.len() || (u.pos == t.pos && rank(u.state, u.next(x)) < rank(t.state, t.next(x)))
        }),
{
    hide(rank);
    hide(leads);
    hide(stops);
}

proof fn lemma_not_ended(x: Seq<u32>, v: Builder)
    requires
        holds(x, v),
        v.tokenizer.emitted == Seq::<Token>::empty(),
    ensures
        pruvo_html_spec::interp::total::runs(x, v.tokenizer),
{
}

proof fn lemma_done_ended(k: Tok, n: Builder)
    requires
        k.inv(),
        n.tokenizer == k.v(),
    ensures
        k.done == ended(n),
{
}

pub proof fn lemma_ready_inv(k: Tok)
    ensures
        k.ready() ==> k.inv() && !k.done,
{
}

/// The same, as `left` counts it.
proof fn lemma_left_after(x: Seq<u32>, l: Limits, v: Builder, n: Builder, z: Builder)
    requires
        pruvo_html_spec::interp::total::advances(x, v.tokenizer, n.tokenizer),
        went(x, l, n, z),
        !ended(n),
    ensures
        left(x, z.tokenizer) + 1 <= left(x, v.tokenizer),
{
    hide(rank);
    hide(leads);
    hide(stops);
    hide(left);
    lemma_left(x, v.tokenizer, n.tokenizer, z.tokenizer);
}

proof fn lemma_not_done(x: Seq<u32>, l: Limits, n: Builder, z: Builder)
    requires
        went(x, l, n, z),
        z.tokenizer.emitted == Seq::<Token>::empty(),
    ensures
        !ended(n),
{
}

/// A step of the tokenizer in the run.
proof fn lemma_stepped(x: Seq<u32>, l: Limits, v: Builder, n: Builder)
    requires
        holds(x, v),
        halts(v, l) is None,
        v.tokenizer.emitted == Seq::<Token>::empty(),
        n == (Builder { tokenizer: tokens::turn(x, v.tokenizer), ..v }),
    ensures
        holds(x, n),
        pruvo_html_spec::interp::total::advances(x, v.tokenizer, n.tokenizer),
        leads(x, l, v, n),
{
    hide(holds);
    hide(nearer);
    hide(take_token);
    hide(tokens::turn);
    hide(leads);
    hide(stops);
    lemma_not_ended(x, v);
    pruvo_html_spec::interp::total::lemma_turn(x, v.tokenizer);
    lemma_tokenizer_step(x, v);
    lemma_step(x, l, v, n);
}

/// One step of the tokenizer, and all tokens that it gives.
#[verifier::rlimit(60)]
fn round(x: &[u32], l: &LimitsX, k: &mut Tok, b: &mut Bld) -> (r: Option<Halt>)
    requires
        x@.len() <= usize::MAX / 2,
        old(k).ready(),
        going(x@, limits_view(*l), *old(k), *old(b), seq![]),
    ensures
        final(b).inv(),
        ({
            let lim = limits_view(*l);
            let v = whole(*old(k), *old(b), seq![]);
            let z = whole(*final(k), *final(b), seq![]);
            match r {
                Some(h) => {
                    &&& stops(x@, lim, v, h, z)
                    &&& halts(final(b).v(), limits_view(*l)) == Some(h)
                    &&& final(b).used() <= bill(x@, *old(b), v)
                    &&& reached_by(x@, limits_view(*l), final(b).v())
                },
                None => {
                    let (t, u) = (v.tokenizer, z.tokenizer);
                    &&& bill(x@, *final(b), z) <= bill(x@, *old(b), v)
                    &&& left(x@, u) + 1 <= left(x@, t)
                    &&& leads(x@, lim, v, z)
                    &&& final(k).ready()
                    &&& going(x@, limits_view(*l), *final(k), *final(b), seq![])
                    &&& t.pos < u.pos <= x.len() || (u.pos == t.pos && rank(u.state, u.next(x@)) < rank(
                        t.state,
                        t.next(x@),
                    ))
                },
            }
        }),
        final(k).psi() <= old(k).psi() + STEP_C - 1,
{
    hide(Tok::psi);
    hide(left);
    hide(bill);
    hide(bounded);
    hide(reached_by);
    hide(holds);
    hide(ended);
    hide(leads);
    hide(stops);
    hide(Tok::inv);
    hide(Tok::ready);
    hide(Tok::v);
    hide(rank);
    hide(tokens::turn);
    let ghost lim = limits_view(*l);
    let ghost v = whole(*k, *b, seq![]);
    assert(v.tokenizer == k.v());
    proof {
        lemma_ready_inv(*k);
        lemma_ready_in(*k, x@, v);
    }
    turn(k, x);
    let ghost n = whole(*k, *b, k.v().emitted);
    proof {
        assert(n.tokenizer == k.v());
        lemma_stepped(x@, lim, v, n);
        lemma_step_free(x@, *b, v, n);
        lemma_ready_inv(*k);
        lemma_done_ended(*k, n);
    }
    let (ts, s) = k.take();
    assert(n == whole(*k, *b, tokens_view(ts@) + characters(s@)));
    let r = feed_all(k, b, ts, &s, l, Ghost(x@));
    proof {
        if r is None {
            let z = whole(*k, *b, seq![]);
            lemma_round(x@, lim, v, n, z);
            lemma_not_done(x@, lim, n, z);
            lemma_left_after(x@, lim, v, n, z);
        }
        lemma_leads(x@, lim, v, n, whole(*k, *b, seq![]));
    }
    r
}

/// The parser stops after the first step if the start passes a limit.
proof fn lemma_first_halt(x: Seq<u32>, l: Limits, v: Builder, h: Halt)
    requires
        holds(x, v),
        v.tokenizer.emitted == Seq::<Token>::empty(),
        !v.stopped,
        halts(v, l) == Some(h),
    ensures
        stops(x, l, v, h, v),
{
    hide(holds);
    hide(nearer);
    hide(take_token);
    hide(tokens::turn);
    hide(leads);
    hide(outcome);
    hide(ends_with);
    hide(document::the_end);
    let n = Builder { tokenizer: tokens::turn(x, v.tokenizer), ..v };
    lemma_not_ended(x, v);
    pruvo_html_spec::interp::total::lemma_turn(x, v.tokenizer);
    lemma_tokenizer_step(x, v);
    lemma_step(x, l, v, n);
    assert(halts(n, l) == Some(h));
    assert(stops(x, l, v, h, n));
    assert(h is Limit);
}

proof fn lemma_left_least(x: Seq<u32>, t: Tokenizer)
    requires
        t.pos <= x.len(),
    ensures
        left(x, t) >= 0,
{
    hide(rank);
}

proof fn lemma_paid(k: Tok)
    ensures
        k.cost@ <= k.psi(),
{
}

/// One more step changes nothing else.
proof fn lemma_one_more(a: Tok, k: Tok)
    requires
        k == (Tok { cost: Ghost(a.cost@ + 1), ..a }),
    ensures
        k.v() == a.v(),
        k.inv() == a.inv(),
        k.ready() == a.ready(),
        k.done == a.done,
        k.psi() == a.psi() + 1,
        k.cost@ <= k.psi(),
        forall|b: Bld, q: Seq<Token>| #[trigger] whole(k, b, q) == whole(a, b, q),
{
}

/// The run, from where the tokenizer `k` and the tree builder `b` are.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub(crate) fn run(x: &[u32], l: &LimitsX, k: &mut Tok, b: &mut Bld) -> (h: Halt)
    requires
        x@.len() <= usize::MAX / 2,
        old(k).ready(),
        old(b).inv(),
        old(k).v().emitted == Seq::<Token>::empty(),
        holds(x@, whole(*old(k), *old(b), seq![])),
        !old(b).v().stopped,
        bounded(x@, whole(*old(k), *old(b), seq![])),
        reached_by(x@, limits_view(*l), old(b).v()),
        old(b).used() <= bill(x@, *old(b), whole(*old(k), *old(b), seq![])),
    ensures
        final(b).inv(),
        halts(final(b).v(), limits_view(*l)) == Some(h),
        final(b).used() <= bill(x@, *old(b), whole(*old(k), *old(b), seq![])),
        reached_by(x@, limits_view(*l), final(b).v()),
        final(k).cost@ <= old(k).psi() + STEP_C * (left(x@, old(k).v()) + 1),
        stops(x@, limits_view(*l), whole(*old(k), *old(b), seq![]), h, whole(*final(k), *final(b), seq![])),
{
    hide(Tok::psi);
    hide(left);
    hide(bill);
    hide(bounded);
    hide(reached_by);
    hide(machine);
    hide(holds);
    hide(ended);
    hide(leads);
    hide(stops);
    hide(Tok::v);
    hide(Tok::inv);
    hide(Tok::ready);
    hide(rank);
    hide(tokens::turn);
    proof {
        lemma_ready_inv(*k);
    }
    let ghost lim = limits_view(*l);
    let ghost first = whole(*k, *b, seq![]);
    let ghost paid = old(k).psi() + STEP_C * (left(x@, old(k).v()) + 1);
    if let Some(h) = b.halts(l) {
        proof {
            lemma_first_halt(x@, lim, first, h);
            lemma_ready_in(*k, x@, first);
            lemma_left_least(x@, k.v());
            lemma_paid(*k);
        }
        return h;
    }
    proof {
        lemma_ready_in(*k, x@, first);
        lemma_ready_inv(*k);
        lemma_leads_self(x@, lim, first);
    }
    loop
        invariant
            x@.len() <= usize::MAX / 2,
            lim == limits_view(*l),
            first == whole(*old(k), *old(b), seq![]),
            k.ready(),
            going(x@, lim, *k, *b, seq![]),
            k.v().pos <= x@.len(),
            leads(x@, lim, first, whole(*k, *b, seq![])),
            bill(x@, *b, whole(*k, *b, seq![])) <= bill(x@, *old(b), first),
            k.psi() + STEP_C * (left(x@, k.v()) + 1) <= paid,
            paid == old(k).psi() + STEP_C * (left(x@, old(k).v()) + 1),
        decreases x@.len() - k.v().pos, rank(k.v().state, k.v().next(x@)),
    {
        proof {
            lemma_left_least(x@, k.v());
        }
        let ghost v = whole(*k, *b, seq![]);
        let h = round(x, l, k, b);
        let ghost before = *k;
        proof {
            k.cost@ = k.cost@ + 1;
            lemma_one_more(before, *k);
            lemma_leads(x@, lim, first, v, whole(*k, *b, seq![]));
        }
        if let Some(h) = h {
            return h;
        }
    }
}

} // verus!
