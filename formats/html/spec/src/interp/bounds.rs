//! The bounds on the tree, over the whole run of the parser: it is a tree, within the caller's limit on its size,
//! and its size but for what was copied into `selectedcontent` elements is at most quadratic in the input
//! (`formats/html/docs/0004-tree-theorems.md`, section 7 and the amendment of 2027-01-01).
//!
//! [`super::weights`] bounds the tokens, [`super::modes`] how often one is handed on, and
//! [`super::grown_rest`] what the tree builder makes of one. Here they are added up: [`calls`] is how many
//! more times the tree builder can be asked, and [`books`] keeps the tree's size and what can still come.

#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::document::*;
#[cfg(verus_only)]
use crate::interp::grown::*;
#[cfg(verus_only)]
use crate::interp::grown_adopt::{listed_in, net};
#[cfg(verus_only)]
use crate::interp::grown_copies::paid;
#[cfg(verus_only)]
use crate::interp::grown_modes::*;
#[cfg(verus_only)]
use crate::interp::grown_rest::*;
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
use crate::table::in_table_text;
#[cfg(verus_only)]
use crate::tokenizer::*;
#[cfg(verus_only)]
use pruvo_core::interp::machine::{lemma_done, lemma_go};
#[cfg(verus_only)]
use pruvo_core::machine::Next;
use vstd::prelude::*;

verus! {

/// The size of the tokens that wait, or that the rest of the input can still make.
pub open spec fn purse(x: Seq<u32>, b: Builder) -> int {
    if ended(b) {
        tokens_size(b.tokenizer.emitted) as int
    } else {
        stock(x, b.tokenizer) + 1
    }
}

/// How many more times the tree builder can process a token.
pub open spec fn calls(x: Seq<u32>, b: Builder) -> int {
    34 * purse(x, b) + if b.tokenizer.emitted.len() > 0 {
        weight(b, first(b))
    } else {
        11 * heavies(kinds(b)) + 22int
    }
}

/// How many characters wait for the end of a table's text.
pub open spec fn waiting(b: Builder) -> nat {
    if b.mode is InTableText {
        b.table_characters.len()
    } else {
        0
    }
}

/// The size that the tree has, and what can still come, where the tokens are no larger than `k` together.
pub open spec fn books(x: Seq<u32>, b: Builder, k: int) -> int {
    net(b) + 45 * k * calls(x, b) + (k + 2) * (purse(x, b) + waiting(b))
}

/// What holds between two steps, besides [`holds`].
pub open spec fn kept(x: Seq<u32>, b: Builder, k: int, z: int) -> bool {
    &&& is_treed(b)
    &&& listed_in(b) + purse(x, b) <= k
    &&& purse(x, b) + waiting(b) <= k
    &&& books(x, b, k) <= z
    &&& paid(b.nodes, b.selects.copied)
    &&& b.context is Some ==> b.nodes.at.len() >= 2
}

/// The tokenizer's step.
pub proof fn lemma_kept_tokenizer(x: Seq<u32>, b: Builder, k: int, z: int)
    requires
        holds(x, b),
        b.tokenizer.emitted.len() == 0,
        kept(x, b, k, z),
    ensures
        ({
            let c = Builder { tokenizer: outcome::turn(x, b.tokenizer), ..b };
            &&& kept(x, c, k, z)
            &&& calls(x, c) <= calls(x, b)
            &&& purse(x, c) <= purse(x, b)
        }),
{
    hide(outcome::turn);
    hide(ready);
    let t = b.tokenizer;
    let c = Builder { tokenizer: outcome::turn(x, t), ..b };
    lemma_spends(x, t);
    assert(kinds(c) == kinds(b));
    assert(purse(x, c) <= purse(x, b));
    lemma_weight(c, first(c));
    lemma_purse(x, b);
    lemma_books(net(b), net(b), 0, k, calls(x, b), calls(x, c), purse(x, b), purse(x, c), waiting(b) as int, waiting(b) as int);
}

pub proof fn lemma_weight(b: Builder, t: Token)
    ensures
        11 * heavies(kinds(b)) <= weight(b, t) <= 11 * heavies(kinds(b)) + 22,
{
}

/// Adds up one step: it makes the tree larger by `g`, and by the characters that waited, if any.
proof fn lemma_books(n: int, m: int, g: int, k: int, c0: int, c1: int, p0: int, p1: int, w0: int, w1: int)
    requires
        0 <= k,
        0 <= w0,
        0 <= g <= 45 * k,
        c1 <= c0,
        g > 0 ==> c1 < c0,
        p1 + w1 <= p0 + w0,
        m <= n + g || (p1 <= p0 && w1 == 0 && c1 < c0 && m <= n + g + 2 * w0),
    ensures
        m + 45 * k * c1 + (k + 2) * (p1 + w1) <= n + 45 * k * c0 + (k + 2) * (p0 + w0),
{
    if g > 0 {
        assert(45 * k * c1 + 45 * k <= 45 * k * c0) by (nonlinear_arith)
            requires
                0 <= k,
                c1 + 1 <= c0,
        ;
    } else {
        assert(45 * k * c1 <= 45 * k * c0) by (nonlinear_arith)
            requires
                0 <= k,
                c1 <= c0,
        ;
    }
    if m <= n + g {
        assert((k + 2) * (p1 + w1) <= (k + 2) * (p0 + w0)) by (nonlinear_arith)
            requires
                0 <= k,
                p1 + w1 <= p0 + w0,
        ;
    } else {
        assert((k + 2) * (p1 + w1) + 2 * w0 <= (k + 2) * (p0 + w0)) by (nonlinear_arith)
            requires
                0 <= k,
                0 <= w0,
                p1 <= p0,
                w1 == 0,
        ;
    }
}

/// The purse is never empty before the end.
pub proof fn lemma_purse(x: Seq<u32>, b: Builder)
    requires
        holds(x, b),
    ensures
        tokens_size(b.tokenizer.emitted) <= purse(x, b),
{
    if !ended(b) {
        lemma_stock(x, b.tokenizer);
    }
}

pub proof fn lemma_token_size(t: Token)
    ensures
        token_size(t) >= 1,
{
}

pub proof fn lemma_tokens_first(s: Seq<Token>)
    requires
        s.len() > 0,
    ensures
        tokens_size(s) == token_size(s[0]) + tokens_size(s.subrange(1, s.len() as int)),
    decreases s.len(),
{
    let r = s.subrange(1, s.len() as int);
    if s.len() == 1 {
        assert(s.drop_last() =~= Seq::empty());
        assert(tokens_size(s.drop_last()) == 0);
        assert(tokens_size(r) == 0);
    } else {
        lemma_tokens_first(s.drop_last());
        assert(r.drop_last() =~= s.drop_last().subrange(1, s.len() - 1));
    }
}

/// What the tree builder has done with the first token, in numbers.
pub open spec fn numbers(x: Seq<u32>, b: Builder, c: Builder) -> bool {
    &&& calls(x, c) < calls(x, b)
    &&& purse(x, c) <= purse(x, b)
    &&& purse(x, c) + token_size(first(b)) <= purse(x, b) + handed_size(c)
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn lemma_numbers(x: Seq<u32>, b: Builder, d: Builder)
    requires
        took(x, b, d),
        !d.stopped,
        handed(taking(b), d) ==> token_size(d.again->Some_0) <= token_size(first(b)),
    ensures
        numbers(x, b, given_back(d)),
{
    hide(good);
    hide(mode_fits);
    hide(ready);
    hide(grows);
    hide(heavies);
    let q = b.tokenizer.emitted;
    let t = q[0];
    let c = taking(b);
    let r = given_back(d);
    let p = r.tokenizer.emitted;
    let rest = c.tokenizer.emitted;
    assert(c.again is None);
    assert(kinds(c) == kinds(b));
    assert(kinds(r) == kinds(d));
    assert(d.tokenizer.emitted == rest);
    lemma_tokens_first(q);
    lemma_token_size(t);
    if let Some(u) = d.again {
        lemma_tokens_first(p);
        assert(p.subrange(1, p.len() as int) =~= rest);
        assert(q.len() == 1 ==> (t is EndOfFile <==> u is EndOfFile));
    }
    assert(rest.len() > 0 ==> rest.last() == q.last());
    assert(p.len() > 1 ==> p.last() == q.last());
    lemma_stock_switched(x, b.tokenizer, r.tokenizer);
    lemma_weight(b, t);
    lemma_weight(r, first(r));
}

/// Only its table characters change, or it leaves the mode.
proof fn lemma_waiting(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InTableText,
    ensures
        ({
            let c = in_table_text(b, t);
            &&& t is Character ==> c.nodes == b.nodes && c.selects == b.selects && c.open == b.open && c.formatting == b.formatting && c.mode == b.mode && c.stopped == b.stopped && c.again is None && c.table_characters.len() <= b.table_characters.len() + 1
            &&& !(t is Character) ==> !(c.mode is InTableText)
        }),
{
    hide(crate::table::table_characters_otherwise);
    hide(crate::table::insert_table_characters);
    hide(good);
    hide(grows);
    if !(t is Character) {
        let s = b.table_characters;
        assert(crate::interp::in_body::fine(b)) by {
            reveal(good);
        }
        crate::interp::in_table::lemma_pending(b, s, s.len());
    }
}

proof fn lemma_told_only(d: Builder)
    ensures
        ({
            let y = tell_tokenizer(d);
            y == (Builder { tokenizer: Tokenizer { foreign: y.tokenizer.foreign, ..d.tokenizer }, ..d })
        }),
{
    hide(Builder::adjusted_current);
}

proof fn lemma_error_only(d: Builder, e: bool, k: crate::tree_errors::Kind)
    ensures
        d.error_if(e, k) == (Builder { errors: d.error_if(e, k).errors, ..d }),
{
}

/// [`take_token`], in the parts that `whole` names.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn lemma_take(b: Builder)
    requires
        b.tokenizer.emitted.len() > 0,
        !(b.skip_newline && first(b) == Token::Character(0xA)),
    ensures
        ({
            let r = given_back(dispatch(taking(b), first(b)));
            let y = take_token(b);
            y == (Builder {
                tokenizer: Tokenizer { foreign: y.tokenizer.foreign, ..r.tokenizer },
                errors: y.errors,
                ..r
            })
        }),
{
    hide(dispatch);
    hide(tell_tokenizer);
    hide(Builder::error_if);
    let t = first(b);
    let d = dispatch(taking(b), t);
    let k = crate::tree_errors::Kind::NonVoidHtmlElementStartTagWithTrailingSolidus;
    let e = t is StartTag && t->StartTag_0.self_closing && !d.acknowledged;
    lemma_error_only(d, e, k);
    lemma_told_only(d.error_if(e, k));
    lemma_told_only(given_back(d));
}

/// What the tree builder's step makes of the tree and the lists.
pub open spec fn next_kept(x: Seq<u32>, b: Builder, c: Builder, k: int, z: int) -> bool {
    &&& is_treed(c)
    &&& net(c) <= z
    &&& net(c) <= net(b) + 47 * k
    &&& paid(c.nodes, c.selects.copied)
    &&& c.context is Some ==> c.nodes.at.len() >= 2
    &&& !c.stopped ==> kept(x, c, k, z) && calls(x, c) < calls(x, b) && pays(x, b, c)
}

/// The tokens that wait pay for the first of them, once it is not handed on, and the characters that wait
/// in a table for the token after them.
pub open spec fn pays(x: Seq<u32>, b: Builder, c: Builder) -> bool {
    let (p, r) = (purse(x, b), purse(x, c));
    &&& r + waiting(c) <= p + waiting(b)
    &&& if first(b) is Character {
        waiting(c) <= waiting(b) + 1
    } else {
        waiting(c) == 0
    }
    &&& r <= p
    &&& r + token_size(first(b)) <= p + handed_size(c)
}

/// The size of the token that is to be processed again, if there is one.
pub open spec fn handed_size(c: Builder) -> nat {
    match c.again {
        Some(u) => token_size(u),
        None => 0,
    }
}

/// The numbers of one step, added up.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn lemma_next(x: Seq<u32>, b: Builder, c: Builder, k: int, z: int)
    requires
        holds(x, b),
        b.tokenizer.emitted.len() > 0,
        kept(x, b, k, z),
        is_treed(c),
        paid(c.nodes, c.selects.copied),
        !c.stopped ==> holds(x, c),
        c.context is Some ==> c.nodes.at.len() >= 2,
        !c.stopped ==> numbers(x, b, c),
        listed_in(c) <= listed_in(b) + if c.again is Some {
            0
        } else {
            token_size(first(b))
        },
        c.stopped ==> !(b.mode is InTableText) || !(first(b) is Character),
        if b.mode is InTableText && first(b) is Character {
            net(c) == net(b) && c.again is None && waiting(c) <= waiting(b) + 1
        } else {
            net(c) <= net(b) + 45 * (listed_in(b) + token_size(first(b))) + 2 * waiting(b) && waiting(c) == 0
        },
    ensures
        next_kept(x, b, c, k, z),
{
    hide(is_treed);
    hide(calls);
    hide(waiting);
    hide(ended);
    hide(holds);
    let t = first(b);
    let l = listed_in(b) as int;
    let g = 45 * (l + token_size(t));
    lemma_purse(x, b);
    lemma_tokens_first(b.tokenizer.emitted);
    lemma_token_size(t);
    let (n, m) = (net(b), net(c));
    let (c0, p0, w0) = (calls(x, b), purse(x, b), waiting(b) as int);
    lemma_calls(x, b);
    if b.mode is InTableText && t is Character {
        lemma_books(n, m, 0, k, c0, calls(x, c), p0, purse(x, c), w0, waiting(c) as int);
    } else if c.stopped {
        lemma_books(n, m, g, k, c0, 0, p0, 0, w0, 0);
    } else {
        lemma_books(n, m, g, k, c0, calls(x, c), p0, purse(x, c), w0, 0);
    }
    if !c.stopped {
        lemma_purse(x, c);
        lemma_calls_kept(x, c, k);
    } else {
        assert(45 * k * 0 == 0);
        assert((k + 2) * 0 == 0);
    }
}

pub proof fn lemma_calls(x: Seq<u32>, b: Builder)
    requires
        purse(x, b) >= 1,
    ensures
        calls(x, b) >= 34,
{
    lemma_weight(b, first(b));
}

/// The tree is no larger than the books say, and what was copied.
proof fn lemma_calls_kept(x: Seq<u32>, b: Builder, k: int)
    requires
        k >= 0,
        purse(x, b) >= 0,
    ensures
        net(b) <= books(x, b, k),
{
    lemma_weight(b, first(b));
    assert(0 <= 45 * k * calls(x, b)) by (nonlinear_arith)
        requires
            0 <= k,
            0 <= calls(x, b),
    ;
    assert(0 <= (k + 2) * (purse(x, b) + waiting(b))) by (nonlinear_arith)
        requires
            0 <= k,
            0 <= purse(x, b),
    ;
}

/// The tree builder's step.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn lemma_kept_builder(x: Seq<u32>, b: Builder, k: int, z: int)
    requires
        holds(x, b),
        !b.stopped,
        b.tokenizer.emitted.len() > 0,
        kept(x, b, k, z),
    ensures
        next_kept(x, b, take_token(b), k, z),
{
    hide(good);
    hide(mode_fits);
    hide(is_treed);
    hide(weight);
    hide(tokens_size);
    hide(token_size);
    hide(dispatch);
    hide(in_table_text);
    hide(numbers);
    hide(next_kept);
    hide(purse);
    hide(calls);
    let t = first(b);
    let c = taking(b);
    let y = take_token(b);
    assert(kinds(c) == kinds(b));
    lemma_ready_same(fresh(b), c);
    assert(is_treed(c)) by {
        reveal(is_treed);
    }
    lemma_builder_step(x, b);
    if b.skip_newline && t == Token::Character(0xA) {
        assert(y == c);
        lemma_skipped(x, b);
        lemma_next_skipped(x, b, k, z);
    } else {
        assert(token_ok(c, t)) by {
            let q = b.tokenizer.emitted;
            assert(q.len() == 1 ==> q.last() == t);
        }
        let d = dispatch(c, t);
        let r = given_back(d);
        lemma_dispatch(c, t);
        step_dispatch(c, t);
        lemma_take(b);
        assert(!c.broken && !d.broken) by {
            reveal(good);
        }
        assert(is_treed(d) && listed_in(d) <= listed_in(b) + more_listed(c, d, t) && net(d) <= net(b) + growth_all(c, t)
            && paid(d.nodes, d.selects.copied)) by {
            reveal(is_treed);
        }
        lemma_treed_told(d, r, y);
        if !d.stopped {
            lemma_numbers(x, b, d);
            lemma_numbers_told(x, r, y);
            assert(numbers(x, b, y)) by {
                reveal(numbers);
            }
        }
        if b.mode is InTableText {
            lemma_text_dispatch(c, t);
            lemma_waiting(c, t);
        }
        lemma_next(x, b, y, k, z);
    }
}

proof fn lemma_next_skipped(x: Seq<u32>, b: Builder, k: int, z: int)
    requires
        holds(x, b),
        b.tokenizer.emitted.len() > 0,
        kept(x, b, k, z),
        !b.stopped,
        first(b) is Character,
        is_treed(taking(b)),
        holds(x, taking(b)),
        calls(x, taking(b)) < calls(x, b),
        purse(x, taking(b)) + 1 <= purse(x, b),
    ensures
        next_kept(x, b, taking(b), k, z),
{
    hide(is_treed);
    hide(calls);
    hide(purse);
    hide(holds);
    let c = taking(b);
    let n = net(b);
    let w = waiting(b) as int;
    assert(waiting(c) == w);
    lemma_purse(x, b);
    lemma_tokens_first(b.tokenizer.emitted);
    lemma_token_size(first(b));
    lemma_purse(x, c);
    lemma_books(n, n, 0, k, calls(x, b), calls(x, c), purse(x, b), purse(x, c), w, w);
    lemma_calls_kept(x, c, k);
}

proof fn lemma_skipped(x: Seq<u32>, b: Builder)
    requires
        holds(x, b),
        b.tokenizer.emitted.len() > 0,
        !(first(b) is EndOfFile),
    ensures
        calls(x, taking(b)) < calls(x, b),
        purse(x, taking(b)) + 1 <= purse(x, b),
{
    hide(good);
    hide(mode_fits);
    let q = b.tokenizer.emitted;
    let c = taking(b);
    lemma_tokens_first(q);
    lemma_token_size(q[0]);
    assert(kinds(c) == kinds(b));
    let rest = c.tokenizer.emitted;
    assert(rest.len() > 0 ==> rest.last() == q.last());
    lemma_stock_switched(x, b.tokenizer, c.tokenizer);
    lemma_weight(b, q[0]);
    lemma_weight(c, first(c));
}

proof fn lemma_html_last(b: Builder, t: Token)
    requires
        html_last(b),
        b.open.len() > 1,
        !crate::foreign::at_foreign_template(b),
    ensures
        for_html(b, t),
{
    assert(b.adjusted_current() == b.nodes.element(b.open.last()));
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn lemma_text_mode(b: Builder, t: Token)
    requires
        b.mode is InTableText,
    ensures
        by_mode(b, t) == in_table_text(b, t),
{
    hide(in_table_text);
    hide(crate::head::initial);
    hide(crate::head::before_html);
    hide(crate::head::before_head);
    hide(crate::head::in_head);
    hide(crate::head::in_head_noscript);
    hide(crate::head::after_head);
    hide(crate::body::in_body);
    hide(crate::table::in_table);
    hide(crate::table::in_caption);
    hide(crate::table::in_column_group);
    hide(crate::table::in_table_body);
    hide(crate::table::in_row);
    hide(crate::table::in_cell);
    hide(crate::template::in_template);
    hide(crate::after::after_body);
    hide(crate::after::in_frameset);
    hide(crate::after::after_frameset);
    hide(crate::after::after_after_body);
    hide(crate::after::after_after_frameset);
    hide(crate::head::text);
}

/// In a table's text, every token is for HTML content.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn lemma_text_dispatch(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InTableText,
    ensures
        dispatch(b, t) == in_table_text(b, t),
{
    hide(good);
    hide(in_table_text);
    hide(by_mode);
    hide(for_html);
    hide(crate::foreign::in_foreign_content);
    hide(html_last);
    hide(crate::foreign::at_foreign_template);
    assert(mode_fits(b));
    lemma_html_last(b, t);
    lemma_text_mode(b, t);
}

/// Errors, the flag for foreign content and the queue change neither the tree nor the numbers.
proof fn lemma_treed_told(d: Builder, r: Builder, y: Builder)
    requires
        r == given_back(d),
        y.nodes == r.nodes,
        y.open == r.open,
        y.formatting == r.formatting,
        y.patches == r.patches,
    ensures
        is_treed(d) ==> is_treed(y),
        listed_in(y) == listed_in(d),
{
}

proof fn lemma_numbers_told(x: Seq<u32>, r: Builder, y: Builder)
    requires
        y == (Builder {
            tokenizer: Tokenizer { foreign: y.tokenizer.foreign, ..r.tokenizer },
            errors: y.errors,
            ..r
        }),
    ensures
        purse(x, y) == purse(x, r),
        calls(x, y) == calls(x, r),
        waiting(y) == waiting(r),
{
    hide(heavies);
    assert(kinds(y) == kinds(r));
    lemma_stock_foreign(x, r.tokenizer, y.tokenizer);
}

} // verus!
