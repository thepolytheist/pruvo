//! The parser is total: for every input, scripting flag, fragment and limits it ends, and nothing that the
//! standard asks for is missing on the way (`formats/html/docs/0001-scope.md`, section 6).
//!
//! [`super::total`] proves that of the tokenizer alone. Here, [`holds`] adds what the tree builder needs
//! between two steps, and the proof goes over the steps with a measure that has the input that is left
//! first, then the tokens that wait, and then how far a token can still be handed on
//! ([`super::modes`]).

#[cfg(verus_only)]
use crate::after::{
    after_after_body, after_after_frameset, after_body, after_frameset, in_frameset,
};
#[cfg(verus_only)]
use crate::body::in_body;
#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::chars::space;
#[cfg(verus_only)]
use crate::document::*;
#[cfg(verus_only)]
use crate::foreign::*;
#[cfg(verus_only)]
use crate::foreign_names::{adjusted, svg_element};
#[cfg(verus_only)]
use crate::head::{
    after_head, before_head, before_html, end_template, in_head, in_head_noscript, initial, text,
};
#[cfg(verus_only)]
use crate::input::{decode, preprocess, utf16_mark};
#[cfg(verus_only)]
use crate::interp::copies::*;
#[cfg(verus_only)]
use crate::interp::in_body::*;
#[cfg(verus_only)]
use crate::interp::in_head::*;
#[cfg(verus_only)]
use crate::interp::in_table::*;
#[cfg(verus_only)]
use crate::interp::modes::*;
#[cfg(verus_only)]
use crate::interp::stack::*;
#[cfg(verus_only)]
use crate::interp::tags::*;
#[cfg(verus_only)]
use crate::interp::tokens::*;
#[cfg(verus_only)]
use crate::interp::total::{self, lemma_turn, rank, runs};
#[cfg(verus_only)]
use crate::outcome;
#[cfg(verus_only)]
use crate::table::{
    in_caption, in_cell, in_column_group, in_row, in_table, in_table_body, in_table_text,
};
#[cfg(verus_only)]
use crate::template::in_template;
#[cfg(verus_only)]
use crate::tokenizer::*;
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

/// In the "text" insertion mode, only these tokens come.
pub open spec fn token_ok(b: Builder, t: Token) -> bool {
    b.mode is Text ==> t is Character || t is EndTag || t is EndOfFile
}

/// Every insertion mode, together.
#[verifier::spinoff_prover]
proof fn lemma_by_mode(b: Builder, t: Token)
    requires
        ready(b),
        token_ok(b, t),
        t is Character ==> !at_foreign_template(b),
    ensures
        after(b, by_mode(b, t), t),
        b.mode is Text && t is Character ==> by_mode(b, t).again is None,
        b.mode is Text && !(t is Character) ==> !(by_mode(b, t).mode is Text),
{
    hide(after);
    hide(ready);
    hide(initial);
    hide(before_html);
    hide(before_head);
    hide(in_head);
    hide(in_head_noscript);
    hide(after_head);
    hide(in_body);
    hide(in_table);
    hide(in_table_text);
    hide(in_caption);
    hide(in_column_group);
    hide(in_table_body);
    hide(in_row);
    hide(in_cell);
    hide(in_template);
    hide(after_body);
    hide(in_frameset);
    hide(after_frameset);
    hide(after_after_body);
    hide(after_after_frameset);
    hide(text);
    match b.mode {
        Mode::Initial => lemma_initial(b, t),
        Mode::BeforeHtml => lemma_before_html(b, t),
        Mode::BeforeHead => lemma_before_head(b, t),
        Mode::InHead => lemma_in_head(b, t),
        Mode::InHeadNoscript => lemma_in_head_noscript(b, t),
        Mode::AfterHead => lemma_after_head(b, t),
        Mode::InBody => lemma_in_body(b, t),
        Mode::Text => lemma_text(b, t),
        Mode::InTable => lemma_in_table(b, t),
        Mode::InTableText => lemma_in_table_text(b, t),
        Mode::InCaption => lemma_in_caption(b, t),
        Mode::InColumnGroup => lemma_in_column_group(b, t),
        Mode::InTableBody => lemma_in_table_body(b, t),
        Mode::InRow => lemma_in_row(b, t),
        Mode::InCell => lemma_in_cell(b, t),
        Mode::InTemplate => lemma_in_template(b, t),
        Mode::AfterBody => lemma_after_body(b, t),
        Mode::InFrameset => lemma_in_frameset(b, t),
        Mode::AfterFrameset => lemma_after_frameset(b, t),
        Mode::AfterAfterBody => lemma_after_after_body(b, t),
        Mode::AfterAfterFrameset => lemma_after_after_frameset(b, t),
    }
}

// Foreign content.

/// The modes in which the adjusted current node can be an element of SVG or MathML.
pub open spec fn foreign_ready(b: Builder) -> bool {
    &&& ready(b)
    &&& calm_mode(b.mode)
    &&& fine(b)
}

pub proof fn lemma_foreign_ready(b: Builder)
    requires
        ready(b),
        b.current_namespace() matches Some(ns) && ns != Namespace::Html,
    ensures
        foreign_ready(b),
{
    let s = kinds(b);
    assert(b.open.len() > 0);
    let k = b.open.len() - 1;
    assert(s[k] == class_of(b.nodes, b.open.last()));
    lemma_ready_root(b);
    lemma_is_template(b.nodes, b.open.last());
    if b.mode is InHeadNoscript {
        let p = s.drop_last();
        assert(p[0] == s[0]);
        assert(p[p.len() - 1] is Head);
    }
}

/// An ordinary change that opens nothing, and then a mode's step.
proof fn lemma_then_mode(b: Builder, c: Builder, t: Token)
    requires
        foreign_ready(b),
        keeps(b, c),
        c.open.len() <= b.open.len(),
        !(t is Character),
    ensures
        after(b, by_mode(c, t), t),
{
    hide(by_mode);
    lemma_refit(b, c);
    lemma_by_mode(c, t);
    let d = by_mode(c, t);
    lemma_grows_trans(b.nodes, c.nodes, d.nodes);
}

pub proof fn lemma_pop_foreign(b: Builder)
    requires
        fine(b),
    ensures
        keeps(b, pop_foreign(b)),
        pop_foreign(b).open.len() <= b.open.len(),
    decreases b.open.len(),
{
    let k = b.open.len() - 1;
    lemma_keeps_self(b);
    assert(b.nodes.element(b.open[k]) is Some);
    let e = b.nodes.element(b.open.last())->Some_0;
    if !takes_html(e) {
        let c = b.pop();
        lemma_pop(b);
        assert(kinds(b)[k] is Other);
        lemma_cut_calm(b, c, k);
        lemma_pop_foreign(c);
        lemma_keeps_trans(b, c, pop_foreign(c));
    }
}

/// The builder is ready for a mode's step after foreign content was left.
pub proof fn lemma_ready_break(b: Builder, t: Token)
    requires
        foreign_ready(b),
    ensures
        ready(pop_foreign(b.unexpected_in_foreign(t))),
        pop_foreign(b.unexpected_in_foreign(t)).mode == b.mode,
{
    let u = b.unexpected_in_foreign(t);
    lemma_keeps_self(b);
    lemma_flagged(b, b, u);
    lemma_pop_foreign(u);
    lemma_keeps_trans(b, u, pop_foreign(u));
    lemma_refit(b, pop_foreign(u));
}

/// Errors do not matter.
pub proof fn lemma_ready_errors(b: Builder, c: Builder)
    requires
        foreign_ready(b),
        c == (Builder { errors: c.errors, ..b }),
    ensures
        foreign_ready(c),
        c.open.len() > 0 ==> class_of(c.nodes, c.open[0]) == class_of(b.nodes, b.open[0]),
{
    lemma_keeps_self(b);
    lemma_flagged(b, b, c);
    lemma_refit(b, c);
}

proof fn lemma_break_out(b: Builder, t: Token)
    requires
        foreign_ready(b),
        t is StartTag || t is EndTag,
    ensures
        after(b, break_out(b, t), t),
{
    hide(by_mode);
    let u = b.unexpected_in_foreign(t);
    lemma_keeps_self(b);
    lemma_flagged(b, b, u);
    lemma_pop_foreign(u);
    lemma_keeps_trans(b, u, pop_foreign(u));
    lemma_keeps_after(b, u, t);
    lemma_then_mode(b, pop_foreign(u), t);
}

proof fn lemma_foreign_start(b: Builder, tag: Tag)
    requires
        foreign_ready(b),
        b.current_namespace() matches Some(ns) && ns != Namespace::Html,
    ensures
        after(b, foreign_start_tag(b, tag), Token::StartTag(tag)),
{
    let ns = b.current_namespace()->Some_0;
    let name = if ns == Namespace::Svg {
        svg_element(tag.name)
    } else {
        tag.name
    };
    lemma_k_foreign(b, ns, name, tag);
    lemma_keeps_after(b, b.insert_foreign(ns, name, tag), Token::StartTag(tag));
}

/// `u` is `b` but for errors.
proof fn lemma_at_template(b: Builder, u: Builder, tag: Tag)
    requires
        foreign_ready(b),
        flagged(b, u),
    ensures
        after(b, end_tag_at_template(u, tag), Token::EndTag(tag)),
{
    hide(in_head);
    hide(after);
    lemma_keeps_self(b);
    lemma_flagged(b, b, u);
    lemma_refit(b, u);
    lemma_keeps_after(b, u, Token::EndTag(tag));
    if tag.name == str("template") {
        lemma_foreign_template(b, u, tag);
    }
}

proof fn lemma_foreign_template(b: Builder, u: Builder, tag: Tag)
    requires
        foreign_ready(b),
        keeps(b, u),
        ready(u),
        tag.name == str("template"),
    ensures
        after(b, in_head(u, Token::EndTag(tag)), Token::EndTag(tag)),
{
    hide(end_template);
    hide(in_head);
    let t = Token::EndTag(tag);
    lemma_template_end(u, tag);
    lemma_then(b, u, in_head(u, t), t);
}

/// All nodes from the place `n` of the stack on are elements of SVG or MathML.
pub open spec fn foreign_from(b: Builder, n: int) -> bool {
    forall|j: int|
        n <= j < b.open.len() ==> b.nodes.element(#[trigger] b.open[j])->Some_0.namespace
            != Namespace::Html
}

proof fn lemma_foreign_end_from(b: Builder, u: Builder, tag: Tag, n: nat)
    requires
        foreign_ready(b),
        flagged(b, u),
        1 <= n <= u.open.len(),
        n == 1 || foreign_from(u, n - 1),
    ensures
        after(b, foreign_end_tag_from(u, tag, n), Token::EndTag(tag)),
    decreases n,
{
    hide(by_mode);
    hide(after);
    let t = Token::EndTag(tag);
    lemma_keeps_self(b);
    lemma_flagged(b, b, u);
    if n == 1 {
        lemma_keeps_after(b, u, t);
    } else {
        assert(u.nodes.element(u.open[n - 1]) is Some);
        assert(u.nodes.element(u.open[n - 2]) is Some);
        let node = u.nodes.element(u.open[n - 1])->Some_0;
        let previous = u.nodes.element(u.open[n - 2])->Some_0;
        if same_lowercase(node, tag) {
            let c = u.pop_to((n - 1) as nat);
            lemma_pop_to(u, (n - 1) as nat);
            assert forall|j: int| n - 1 <= j < u.open.len() implies #[trigger] kinds(u)[j] is Other by {
                assert(u.nodes.element(u.open[j])->Some_0.namespace != Namespace::Html);
            }
            lemma_cut_calm(u, c, n - 1);
            lemma_keeps_trans(b, u, c);
            lemma_keeps_after(b, c, t);
        } else if previous.namespace != Namespace::Html {
            lemma_foreign_end_from(b, u, tag, (n - 1) as nat);
        } else {
            lemma_at_template(b, u, tag);
            lemma_then_mode(b, u, t);
        }
    }
}

proof fn lemma_foreign_end(b: Builder, tag: Tag)
    requires
        foreign_ready(b),
        b.current_namespace() matches Some(ns) && ns != Namespace::Html,
    ensures
        after(b, foreign_end_tag(b, tag), Token::EndTag(tag)),
{
    hide(by_mode);
    hide(after);
    hide(foreign_end_tag_from);
    hide(end_tag_at_template);
    let k = b.open.len() - 1;
    assert(b.nodes.element(b.open[k]) is Some);
    let node = b.nodes.element(b.open.last())->Some_0;
    let u = if same_lowercase(node, tag) {
        b
    } else {
        b.unexpected_in_foreign(Token::EndTag(tag))
    };
    assert(flagged(b, u));
    lemma_at_template(b, u, tag);
    if !b.current_is(names(seq!["template"])) {
        lemma_foreign_end_from(b, u, tag, u.open.len());
    }
}

#[verifier::spinoff_prover]
proof fn lemma_foreign(b: Builder, t: Token)
    requires
        ready(b),
        !for_html(b, t),
    ensures
        after(b, in_foreign_content(b, t), t),
{
    hide(by_mode);
    hide(after);
    hide(breaks_out);
    hide(break_out);
    hide(foreign_end_tag);
    hide(foreign_start_tag);
    lemma_foreign_ready(b);
    let u = b.unexpected_in_foreign(t);
    lemma_keeps_self(b);
    lemma_flagged(b, b, u);
    match t {
        Token::Character(c) => {
            lemma_insert_character(b, c);
            lemma_insert_character(u, 0xFFFD);
            let d = b.insert_character(c);
            lemma_flagged(b, d, d.frameset_not_ok());
            lemma_keeps_after(b, d, t);
            lemma_keeps_after(b, d.frameset_not_ok(), t);
            lemma_keeps_trans(b, u, u.insert_character(0xFFFD));
            lemma_keeps_after(b, u.insert_character(0xFFFD), t);
        },
        Token::Comment(_) => lemma_misc_after(b, t),
        Token::ProcessingInstruction { .. } => lemma_misc_after(b, t),
        Token::Doctype(_) => lemma_keeps_after(b, u, t),
        Token::StartTag(tag) => {
            lemma_break_out(b, t);
            lemma_foreign_start(b, tag);
        },
        Token::EndTag(tag) => {
            lemma_break_out(b, t);
            lemma_foreign_end(b, tag);
        },
        Token::EndOfFile => {},
    }
}

/// The dispatcher.
pub proof fn lemma_dispatch(b: Builder, t: Token)
    requires
        ready(b),
        token_ok(b, t),
    ensures
        after(b, dispatch(b, t), t),
        b.mode is Text && t is Character ==> dispatch(b, t).again is None,
        b.mode is Text && !(t is Character) ==> !(dispatch(b, t).mode is Text),
{
    hide(by_mode);
    hide(in_foreign_content);
    if for_html(b, t) {
        assert(t is Character ==> !at_foreign_template(b)) by {
            if b.open.len() > 0 {
                lemma_is_template(b.nodes, b.open.last());
                assert(names(seq!["template"])[0] == str("template"));
                lemma_names();
                set_template();
                if b.context is Some && b.open.len() == 1 {
                    lemma_ready_root(b);
                    assert(kinds(b)[0] == class_of(b.nodes, b.open[0]));
                }
            }
        }
        lemma_by_mode(b, t);
    } else {
        lemma_foreign_ready(b);
        lemma_foreign(b, t);
    }
}

// The whole parser.

/// The end of the file is among the tokens that wait.
pub open spec fn ended(b: Builder) -> bool {
    b.tokenizer.emitted.len() > 0 && b.tokenizer.emitted.last() is EndOfFile
}

/// The builder without a token to process again, which [`take_token`] has put among the others.
pub open spec fn fresh(b: Builder) -> Builder {
    Builder { again: None, ..b }
}

/// What holds between two steps of the parser on `x`.
pub open spec fn holds(x: Seq<u32>, b: Builder) -> bool {
    let q = b.tokenizer.emitted;
    &&& ready(fresh(b))
    &&& ended(b) || runs(x, b.tokenizer)
    &&& !b.tokenizer.broken
    &&& starts_last(q)
    &&& b.mode is Text ==> text_tokens(q) && (in_text(b.tokenizer) || text_ends(q))
}

/// The first token that waits, or any if there is none.
pub open spec fn first(b: Builder) -> Token {
    if b.tokenizer.emitted.len() > 0 {
        b.tokenizer.emitted[0]
    } else {
        Token::EndOfFile
    }
}

/// `c` is closer to the end than `b`.
pub open spec fn nearer(x: Seq<u32>, c: Builder, b: Builder) -> bool {
    let (t, u) = (b.tokenizer, c.tokenizer);
    let (r, s) = (rank(t.state, t.next(x)), rank(u.state, u.next(x)));
    ||| ended(c) && !ended(b)
    ||| (ended(c) <==> ended(b)) && {
        ||| u.pos > t.pos && u.pos <= x.len()
        ||| u.pos == t.pos && {
            ||| s < r
            ||| s == r && {
                ||| u.emitted.len() < t.emitted.len()
                ||| u.emitted.len() == t.emitted.len() && closer(c, first(c), b, first(b))
            }
        }
    }
}

/// The tokenizer's step.
pub proof fn lemma_tokenizer_step(x: Seq<u32>, b: Builder)
    requires
        holds(x, b),
        b.tokenizer.emitted.len() == 0,
    ensures
        ({
            let c = Builder { tokenizer: outcome::turn(x, b.tokenizer), ..b };
            &&& holds(x, c)
            &&& nearer(x, c, b)
            &&& !c.broken
        }),
{
    hide(outcome::turn);
    hide(ready);
    hide(in_text);
    let t = b.tokenizer;
    lemma_turn(x, t);
    lemma_emits(x, t);
    let c = Builder { tokenizer: outcome::turn(x, t), ..b };
    lemma_ready_same(fresh(b), fresh(c));
    assert(!b.broken) by {
        reveal(ready);
    }
}

/// `ready` does not look at the tokenizer and the flags.
pub proof fn lemma_ready_same(b: Builder, c: Builder)
    requires
        ready(b),
        c == (Builder {
            tokenizer: c.tokenizer,
            errors: c.errors,
            skip_newline: c.skip_newline,
            acknowledged: c.acknowledged,
            most: c.most,
            ..b
        }),
    ensures
        ready(c),
        kinds(c) == kinds(b),
{
    assert(kinds(c) == kinds(b));
}

/// What the tree builder's step needs of the builder that a mode gives.
proof fn lemma_after_ready(b: Builder, d: Builder, t: Token)
    requires
        ready(b),
        after(b, d, t),
    ensures
        ready(fresh(d)),
        kinds(fresh(d)) == kinds(d),
{
    let c = fresh(d);
    assert(kinds(c) == kinds(d));
    if let Some(h) = b.head {
        assert(b.nodes.element(h) is Some);
        assert(kind(d.nodes, h) == kind(b.nodes, h));
        lemma_kind_class(b.nodes, d.nodes, h);
    }
    if let Form::Element(f) = b.form {
        assert(kind(d.nodes, f) == kind(b.nodes, f));
        lemma_kind_class(b.nodes, d.nodes, f);
    }
}

/// The builder that processes the first token.
pub open spec fn taking(b: Builder) -> Builder {
    Builder {
        tokenizer: Tokenizer {
            emitted: b.tokenizer.emitted.subrange(1, b.tokenizer.emitted.len() as int),
            ..b.tokenizer
        },
        skip_newline: false,
        acknowledged: false,
        again: None,
        ..b
    }
}

/// The builder after it, with the token among those that wait if it is to be processed again.
pub open spec fn given_back(d: Builder) -> Builder {
    match d.again {
        Some(u) => Builder {
            tokenizer: Tokenizer { emitted: seq![u] + d.tokenizer.emitted, ..d.tokenizer },
            ..d
        },
        None => d,
    }
}

/// The first token that waited, and what a mode made of it.
pub open spec fn took(x: Seq<u32>, b: Builder, d: Builder) -> bool {
    &&& holds(x, b)
    &&& b.tokenizer.emitted.len() > 0
    &&& after(taking(b), d, b.tokenizer.emitted[0])
    &&& b.mode is Text && b.tokenizer.emitted[0] is Character ==> d.again is None
    &&& b.mode is Text && !(b.tokenizer.emitted[0] is Character) ==> !(d.mode is Text)
}

proof fn lemma_back_ready(x: Seq<u32>, b: Builder, d: Builder)
    requires
        took(x, b, d),
    ensures
        ready(fresh(given_back(d))),
        kinds(given_back(d)) == kinds(d),
        kinds(taking(b)) == kinds(b),
        !d.broken,
{
    hide(good);
    hide(mode_fits);
    hide(closer);
    let c = taking(b);
    let r = given_back(d);
    lemma_ready_same(fresh(b), c);
    lemma_after_ready(c, d, b.tokenizer.emitted[0]);
    assert(kinds(c) == kinds(b));
    assert(kinds(r) == kinds(d));
    lemma_ready_same(fresh(d), fresh(r));
    assert(!d.broken) by {
        reveal(good);
    }
}

proof fn lemma_back_queue(x: Seq<u32>, b: Builder, d: Builder)
    requires
        took(x, b, d),
        !d.stopped,
    ensures
        ({
            let r = given_back(d);
            let q = r.tokenizer.emitted;
            &&& starts_last(q)
            &&& d.mode is Text ==> text_tokens(q) && (in_text(d.tokenizer) || text_ends(q))
            &&& ended(r) <==> ended(b)
            &&& d.again is None ==> q.len() < b.tokenizer.emitted.len()
            &&& d.again matches Some(u) ==> q.len() == b.tokenizer.emitted.len() && q[0] == u
        }),
{
    hide(good);
    hide(mode_fits);
    hide(ready);
    hide(closer);
    hide(kinds);
    hide(grows);
    hide(runs);
    let q = b.tokenizer.emitted;
    let t = q[0];
    let rest = taking(b).tokenizer.emitted;
    let p = given_back(d).tokenizer.emitted;
    assert(d.tokenizer.emitted == rest);
    assert(rest.len() > 0 ==> rest.last() == q.last());
    assert(q.len() == 1 ==> q.last() == t);
    assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == q[i + 1]);
    if t is StartTag && q.len() > 1 {
        assert(!(q[0] is StartTag));
    }
    if let Some(u) = d.again {
        assert(p[0] == u);
        assert(forall|i: int| 1 <= i < p.len() ==> #[trigger] p[i] == rest[i - 1]);
    }
}

proof fn lemma_back_tokenizer(x: Seq<u32>, b: Builder, d: Builder)
    requires
        took(x, b, d),
    ensures
        !d.tokenizer.broken,
        d.tokenizer.pos == b.tokenizer.pos,
        runs(x, b.tokenizer) ==> runs(x, given_back(d).tokenizer),
        rank(d.tokenizer.state, d.tokenizer.next(x)) <= rank(
            b.tokenizer.state,
            b.tokenizer.next(x),
        ),
{
    hide(good);
    hide(mode_fits);
    hide(ready);
    hide(closer);
    hide(kinds);
    hide(grows);
}

/// `holds`, after a mode has processed the first token.
proof fn lemma_given_back(x: Seq<u32>, b: Builder, d: Builder)
    requires
        took(x, b, d),
    ensures
        !d.stopped ==> holds(x, given_back(d)) && nearer(x, given_back(d), b),
        !d.broken,
        !d.tokenizer.broken,
{
    hide(good);
    hide(mode_fits);
    hide(ready);
    hide(kinds);
    hide(grows);
    hide(runs);
    hide(rank);
    hide(in_text);
    lemma_back_ready(x, b, d);
    lemma_back_tokenizer(x, b, d);
    if !d.stopped {
        lemma_back_queue(x, b, d);
    }
}

/// The tree builder's step.
#[verifier::spinoff_prover]
pub proof fn lemma_builder_step(x: Seq<u32>, b: Builder)
    requires
        holds(x, b),
        b.tokenizer.emitted.len() > 0,
    ensures
        ({
            let c = take_token(b);
            &&& !c.broken
            &&& !c.tokenizer.broken
            &&& !c.stopped ==> holds(x, c) && nearer(x, c, b)
        }) || b.stopped,
{
    hide(dispatch);
    hide(good);
    hide(mode_fits);
    let t = b.tokenizer.emitted[0];
    let q = b.tokenizer.emitted;
    let c = taking(b);
    assert(kinds(c) == kinds(b));
    lemma_ready_same(fresh(b), c);
    if b.skip_newline && t == Token::Character(0xA) {
        let rest = c.tokenizer.emitted;
        assert(rest.len() > 0 ==> rest.last() == q.last());
        assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == q[i + 1]);
        assert(fresh(c) == c);
        assert(q.len() == 1 ==> q.last() == t);
        assert(!b.broken) by {
            reveal(good);
        }
    } else {
        assert(token_ok(c, t)) by {
            assert(q.len() == 1 ==> q.last() == t);
        }
        lemma_dispatch(c, t);
        let d = dispatch(c, t);
        lemma_given_back(x, b, d);
        let r = given_back(d);
        let z = take_token(b);
        lemma_told(x, b, r, z);
    }
}

/// Errors, and what the tokenizer is told, change nothing.
proof fn lemma_told(x: Seq<u32>, b: Builder, r: Builder, z: Builder)
    requires
        z == (Builder {
            tokenizer: Tokenizer { foreign: z.tokenizer.foreign, ..r.tokenizer },
            errors: z.errors,
            ..r
        }),
    ensures
        holds(x, r) ==> holds(x, z),
        holds(x, r) && nearer(x, r, b) ==> nearer(x, z, b),
{
    assert(kinds(z) == kinds(r));
    if holds(x, r) {
        lemma_ready_same(fresh(r), fresh(z));
    }
}

/// The parser ends from every place it can be in.
proof fn lemma_whole(x: Seq<u32>, limits: Limits, b: Builder)
    requires
        holds(x, b),
        !b.stopped,
    ensures
        pruvo_core::machine::outcome(machine(x, limits), b) is Some,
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
    if b.tokenizer.emitted.len() > 0 {
        lemma_builder_step(x, b);
    } else {
        lemma_tokenizer_step(x, b);
    }
    lemma_done(machine(x, limits), b);
    lemma_go(machine(x, limits), b);
    if let Next::Go(c) = machine(x, limits)(b) {
        lemma_whole(x, limits, c);
    }
}

// The start.

pub proof fn lemma_document_start(x: Seq<u32>, scripting: bool)
    ensures
        holds(x, document_start(scripting)),
        !document_start(scripting).stopped,
{
    let b = document_start(scripting);
    assert(kinds(b).len() == 0);
    assert forall|id: nat| class_of(b.nodes, id) is Other by {
        assert(b.nodes.element(id) is None);
    }
}

pub proof fn lemma_fragment_start(x: Seq<u32>, context: Context, scripting: bool)
    ensures
        holds(x, fragment_start(context, scripting)),
        !fragment_start(context, scripting).stopped,
        kinds(fragment_start(context, scripting)) == seq![Class::Html],
{
    hide(Builder::reset_from);
    lemma_names();
    class_is();
    set_template();
    lemma_document_start(x, scripting);
    let e = context.element;
    let a = document_start(scripting);
    let b = Builder {
        tokenizer: outcome::initial(
            outcome::Start {
                content: fragment_content(e, scripting),
                last_start_tag: None,
                foreign: false,
            },
        ),
        context: Some(e),
        quirks: context.quirks,
        ..a
    };
    // Until the root is there, the proofs treat the fragment like a document.
    let c = b.create_element(Namespace::Html, str("html"), Seq::empty());
    let l = Location { parent: 0, before: None };
    let d = Builder { nodes: c.nodes.insert(1, l), ..c }.push(1);
    let template = html_in(e, names(seq!["template"]));
    let f = if template {
        d.push_template_mode(Mode::InTemplate)
    } else {
        d
    };
    let a2 = a.create_element(Namespace::Html, str("html"), Seq::empty());
    lemma_create_element(a, Namespace::Html, str("html"), Seq::empty());
    assert(c.nodes == a2.nodes);
    let a3 = Builder { nodes: a2.nodes.insert(1, l), ..a2 };
    lemma_insert_node(a2.nodes, 1, l);
    lemma_moved(a2, a3);
    assert(kind(a3.nodes, 1) == kind(a2.nodes, 1));
    lemma_kind_class(a2.nodes, a3.nodes, 1);
    let s = kinds(f);
    assert(f.nodes == a3.nodes);
    assert(f.open =~= seq![1nat]);
    assert(s.len() == 1);
    assert(s[0] == class_of(a3.nodes, 1));
    assert(s[0] is Html);
    lemma_no_template(s);
    assert(core(f));
    lemma_reset(f);
    let g = f.reset_mode();
    let r = fragment_start(context, scripting);
    assert(kinds(r) == kinds(g));
    assert(kinds(fresh(r)) == kinds(g));
    assert(s =~= seq![Class::Html]);
}

/// **The spec is total**, on characters: every input has an outcome.
pub proof fn characters_total(x: Seq<u32>, options: Options)
    ensures
        spec_characters(x, options) is Some,
{
    match options.fragment {
        Some(context) => lemma_fragment_start(preprocess(x), context, options.scripting),
        None => lemma_document_start(preprocess(x), options.scripting),
    }
    lemma_whole(preprocess(x), options.limits, start(options));
}

/// **The spec is total**, on bytes.
pub proof fn bytes_total(x: Seq<u8>, options: Options)
    ensures
        spec_bytes(x, options) is Some,
{
    characters_total(decode(x), options);
}

} // verus!
