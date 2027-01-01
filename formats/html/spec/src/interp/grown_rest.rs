//! What the other insertion modes, foreign content and the dispatcher do to the shape and the size of the
//! tree: see [`super::grown_modes`].

#[cfg(verus_only)]
use crate::adoption::*;
#[cfg(verus_only)]
use crate::after::*;
#[cfg(verus_only)]
use crate::body::*;
#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::document::*;
#[cfg(verus_only)]
use crate::foreign::*;
#[cfg(verus_only)]
use crate::head::*;
#[cfg(verus_only)]
use crate::interp::adopt::{has_entry, lemma_adoption_agency, lemma_error, lemma_formatting_named};
#[cfg(verus_only)]
use crate::interp::compose::only_compose;
#[cfg(verus_only)]
use crate::interp::grown::*;
#[cfg(verus_only)]
use crate::interp::grown_adopt::*;
#[cfg(verus_only)]
use crate::interp::grown_copies::*;
#[cfg(verus_only)]
use crate::interp::grown_modes::*;
#[cfg(verus_only)]
use crate::interp::in_body::*;
#[cfg(verus_only)]
use crate::interp::lengths::*;
#[cfg(verus_only)]
use crate::interp::modes::*;
#[cfg(verus_only)]
use crate::interp::shape::*;
#[cfg(verus_only)]
use crate::interp::sizes::*;
#[cfg(verus_only)]
use crate::interp::stack::{base, calm, class_of, good, kinds, lemma_open_at, lemma_reconstruct};
#[cfg(verus_only)]
use crate::interp::stack::{core, fit, html_last, mode_fits, plain};
#[cfg(verus_only)]
use crate::interp::tags::*;
#[cfg(verus_only)]
use crate::interp::whole::*;
#[cfg(verus_only)]
use crate::patch::*;
#[cfg(verus_only)]
use crate::quirks::Quirks;
#[cfg(verus_only)]
use crate::table::*;
#[cfg(verus_only)]
use crate::template::*;
#[cfg(verus_only)]
use crate::tokenizer::*;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use crate::tree_errors::Kind;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// What processing the token `t` can add to the size of the tree, in any mode.
pub open spec fn growth_all(b: Builder, t: Token) -> nat {
    growth(b, t) + if b.mode is InTableText {
        2 * b.table_characters.len()
    } else {
        0
    }
}

/// `c` is `b` after it processed `t`, in any mode.
pub open spec fn moved_all(b: Builder, c: Builder, t: Token) -> bool {
    &&& widened(b, c, growth_all(b, t), more_listed(b, c, t))
    &&& handed(b, c) ==> token_size(c.again->Some_0) <= token_size(t)
}

proof fn lemma_other_flags(b: Builder, c: Builder)
    requires
        fine(b),
        rooted(b),
        c == (Builder { errors: c.errors, foster_parenting: c.foster_parenting, ..b }),
    ensures
        fine(c),
        rooted(c),
{
    assert(kinds(c) == kinds(b));
}

/// Most modes find `html` first in the stack.
proof fn lemma_rooted(b: Builder)
    requires
        ready(b),
        !(b.mode is Initial),
        !(b.mode is BeforeHtml),
    ensures
        rooted(b),
        b.open.len() > 0,
{
    lemma_ready_root(b);
    assert(kinds(b)[0] == class_of(b.nodes, b.open[0]));
}

// Tables.

pub proof fn step_in_table_otherwise(b: Builder, t: Token)
    requires
        fine(b),
        rooted(b),
    ensures
        moved(b, in_table_otherwise(b, t), t),
{
    hide(in_body);
    let c = Builder { foster_parenting: true, ..b.unexpected(t) };
    lemma_other_flags(b, c);
    step_in_body(c, t);
}

/// A character that does not belong in a table.
proof fn step_other_character(b: Builder, c: u32)
    ensures
        step(b, in_table_otherwise(b, Token::Character(c)), listed_in(b) + 2, 0),
{
    hide(in_body);
    let t = Token::Character(c);
    step_in_body_other(Builder { foster_parenting: true, ..b.unexpected(t) }, t);
}

/// Every active formatting element that can be reconstructed is open.
spec fn settled(b: Builder) -> bool {
    b.settled(b.formatting.len()) == b.formatting.len()
}

/// Reconstructing opens the last of the list, if it does anything.
proof fn lemma_settles(b: Builder, n: nat)
    ensures
        n > 0 && !b.reopen(n).broken ==> settled(b.reopen(n)),
    decreases n,
{
    if 0 < n <= b.formatting.len() {
        let i = b.formatting.len() - n;
        if let Entry::Element(x) = b.formatting[i] {
            if let Some(e) = b.nodes.element(x) {
                let id = b.nodes.at.len();
                let c = b.insert(Namespace::Html, e.name, e.attributes);
                let d = Builder { formatting: b.formatting.update(i, Entry::Element(id)), ..c };
                lemma_settles(d, (n - 1) as nat);
                if n == 1 {
                    assert(d.reopen(0) == d);
                    assert(d.open.last() == id);
                    assert(d.open.contains(id));
                    assert(d.formatting[d.formatting.len() - 1] == Entry::Element(id));
                }
            }
        }
    }
}

/// A character in a table, in its parts.
proof fn lemma_character_parts(b: Builder, c: u32)
    ensures
        ({
            let t = Token::Character(c);
            let e = Builder { foster_parenting: true, ..b.unexpected(t) };
            let z = in_table_otherwise(b, t);
            let d = if c == 0 {
                e
            } else {
                e.reconstruct().insert_character(c)
            };
            &&& z.nodes == d.nodes
            &&& z.open == d.open
            &&& z.formatting == d.formatting
            &&& z.selects == d.selects
            &&& z.broken == d.broken
        }),
{
    hide(crate::body::start_tag);
    hide(crate::body::end_tag);
    hide(crate::template::end_of_file_in_template);
    hide(Builder::reconstruct);
    hide(Builder::insert_character);
}

proof fn lemma_character_lists(b: Builder, c: u32)
    ensures
        b.insert_character(c).open == b.open,
        b.insert_character(c).formatting == b.formatting,
        b.broken ==> b.insert_character(c).broken,
{
}

/// A character in a table reconstructs the list only if that was not done before.
proof fn step_settling_character(b: Builder, c: u32)
    ensures
        ({
            let d = in_table_otherwise(b, Token::Character(c));
            &&& step(b, d, listed_in(b) + 2, 0)
            &&& settled(b) ==> step(b, d, 2, 0)
            &&& !d.broken ==> settled(d) || (d.nodes == b.nodes && settled(b) == settled(d))
        }),
{
    hide(in_table_otherwise);
    hide(Builder::insert_character);
    hide(Builder::reopen);
    hide(Builder::settled);
    lemma_character_parts(b, c);
    step_other_character(b, c);
    let t = Token::Character(c);
    let e = Builder { foster_parenting: true, ..b.unexpected(t) };
    let n = (e.formatting.len() - e.settled(e.formatting.len())) as nat;
    lemma_same_settled(b, e, b.formatting.len());
    lemma_settles(e, n);
    lemma_settled_most(e, e.formatting.len());
    if c != 0 {
        let r = e.reconstruct();
        let d = r.insert_character(c);
        lemma_character_lists(r, c);
        lemma_same_settled(r, d, r.formatting.len());
        let z = in_table_otherwise(b, t);
        lemma_same_settled(d, z, d.formatting.len());
        step_insert_character(r, c);
        if settled(b) {
            assert(r == e) by {
                reveal(Builder::reopen);
            }
        }
    } else {
        let z = in_table_otherwise(b, t);
        lemma_same_settled(b, z, b.formatting.len());
    }
}

proof fn lemma_settled_most(b: Builder, n: nat)
    ensures
        b.settled(n) <= n,
    decreases n,
{
    if n > 0 {
        lemma_settled_most(b, (n - 1) as nat);
    }
}

proof fn lemma_same_settled(b: Builder, c: Builder, n: nat)
    requires
        b.open == c.open,
        b.formatting == c.formatting,
    ensures
        b.settled(n) == c.settled(n),
    decreases n,
{
    if n > 0 {
        lemma_same_settled(b, c, (n - 1) as nat);
    }
}

proof fn step_table_characters(b: Builder, s: Seq<u32>, n: nat)
    ensures
        step(b, table_characters_otherwise(b, s, n), 2 * n + if settled(table_characters_otherwise(b, s, n)) {
            listed_in(b)
        } else {
            0
        }, 0),
        step(b, insert_table_characters(b, s, n), 2 * n, 0),
    decreases n,
{
    hide(in_table_otherwise);
    hide(Builder::insert_character);
    hide(settled);
    if n > 0 && n <= s.len() {
        let k = (n - 1) as nat;
        step_table_characters(b, s, k);
        step_settling_character(table_characters_otherwise(b, s, k), s[n - 1]);
        step_insert_character(insert_table_characters(b, s, k), s[n - 1]);
    }
}

pub proof fn step_in_table_text(b: Builder, t: Token)
    requires
        b.mode is InTableText,
    ensures
        moved_all(b, in_table_text(b, t), t),
{
    hide(table_characters_otherwise);
    hide(insert_table_characters);
    let s = b.table_characters;
    step_table_characters(b, s, s.len());
}

proof fn step_start_table_form(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let id = b.nodes.at.len();
            let c = b.unexpected(t).insert_html(tag);
            &&& moved(b, c.pop(), t)
            &&& moved(b, Builder { form: Form::Element(id), ..c }.pop(), t)
        }),
{
    broadcast use steps;
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_start_tag_in_table(b: Builder, tag: Tag)
    requires
        fine(b),
        rooted(b),
    ensures
        moved(b, start_tag_in_table(b, tag), Token::StartTag(tag)),
{
    hide(in_table_otherwise);
    hide(in_head);
    only_compose!();
    broadcast use steps;
    lemma_bare();
    step_in_table_otherwise(b, Token::StartTag(tag));
    step_in_head(b, Token::StartTag(tag));
    step_start_table_form(b, tag);
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_in_table(b: Builder, t: Token)
    requires
        fine(b),
        rooted(b),
    ensures
        moved(b, in_table(b, t), t),
{
    hide(in_table_otherwise);
    hide(in_head);
    hide(in_body);
    hide(start_tag_in_table);
    only_compose!();
    broadcast use steps;
    step_in_table_otherwise(b, t);
    step_in_head(b, t);
    step_in_body(b, t);
    if let Token::StartTag(tag) = t {
        step_start_tag_in_table(b, tag);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_in_caption(b: Builder, t: Token)
    requires
        fine(b),
        rooted(b),
    ensures
        moved(b, in_caption(b, t), t),
{
    hide(in_body);
    only_compose!();
    broadcast use steps;
    step_in_body(b, t);
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_in_column_group(b: Builder, t: Token)
    requires
        fine(b),
        rooted(b),
    ensures
        moved(b, in_column_group(b, t), t),
{
    hide(in_body);
    hide(in_head);
    hide(start_html);
    only_compose!();
    broadcast use steps;
    step_in_body(b, t);
    step_in_head(b, t);
    if let Token::StartTag(tag) = t {
        step_start_html(b, tag);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_in_table_body(b: Builder, t: Token)
    requires
        fine(b),
        rooted(b),
    ensures
        moved(b, in_table_body(b, t), t),
{
    hide(in_table);
    only_compose!();
    broadcast use steps;
    lemma_bare();
    step_in_table(b, t);
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_in_row(b: Builder, t: Token)
    requires
        fine(b),
        rooted(b),
    ensures
        moved(b, in_row(b, t), t),
{
    hide(in_table);
    only_compose!();
    broadcast use steps;
    lemma_bare();
    step_in_table(b, t);
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_in_cell(b: Builder, t: Token)
    requires
        fine(b),
        rooted(b),
    ensures
        moved(b, in_cell(b, t), t),
{
    hide(in_body);
    only_compose!();
    broadcast use steps;
    step_in_body(b, t);
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_in_template(b: Builder, t: Token)
    requires
        fine(b),
        rooted(b),
    ensures
        moved(b, in_template(b, t), t),
{
    hide(in_body);
    hide(in_head);
    hide(end_of_file_in_template);
    only_compose!();
    broadcast use steps;
    step_in_body(b, t);
    step_in_head(b, t);
    step_end_of_file_in_template(b);
}

// After the body, and framesets.

/// A comment after the body goes into `html`.
proof fn step_misc_at_root(b: Builder, t: Token)
    requires
        rooted(b),
        b.open.len() > 0,
    ensures
        moved(b, b.insert_misc(t, Some(Location { parent: b.open[0], before: None })), t),
{
    if is_treed(b) {
        lemma_treed(b.nodes, b.open, b.formatting, b.patches);
        assert(b.nodes.element(b.open[0]) is Some);
        lemma_holder(b.nodes, b.open[0] as int);
        set_template();
        let e = b.nodes.element(b.open[0])->Some_0;
        assert(class(e.name) is Html);
    }
    lemma_insert_misc(b, t, Some(Location { parent: b.open[0], before: None }));
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_after_body(b: Builder, t: Token)
    requires
        fine(b),
        rooted(b),
        b.open.len() > 0,
    ensures
        moved(b, after_body(b, t), t),
{
    hide(in_body);
    hide(start_html);
    only_compose!();
    broadcast use steps;
    step_in_body(b, t);
    step_misc_at_root(b, t);
    if let Token::StartTag(tag) = t {
        step_start_html(b, tag);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_in_frameset(b: Builder, t: Token)
    requires
        rooted(b),
    ensures
        moved(b, in_frameset(b, t), t),
{
    hide(in_head);
    hide(start_html);
    only_compose!();
    broadcast use steps;
    step_in_head(b, t);
    if let Token::StartTag(tag) = t {
        step_start_html(b, tag);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_after_frameset(b: Builder, t: Token)
    requires
        rooted(b),
    ensures
        moved(b, after_frameset(b, t), t),
{
    hide(in_head);
    hide(start_html);
    only_compose!();
    broadcast use steps;
    step_in_head(b, t);
    if let Token::StartTag(tag) = t {
        step_start_html(b, tag);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_after_after_body(b: Builder, t: Token)
    requires
        fine(b),
        rooted(b),
    ensures
        moved(b, after_after_body(b, t), t),
{
    hide(in_body);
    only_compose!();
    broadcast use steps;
    step_in_body(b, t);
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_after_after_frameset(b: Builder, t: Token)
    requires
        fine(b),
        rooted(b),
    ensures
        moved(b, after_after_frameset(b, t), t),
{
    hide(in_body);
    hide(in_head);
    only_compose!();
    broadcast use steps;
    step_in_body(b, t);
    step_in_head(b, t);
}

// Before the body.

proof fn step_initial_doctype(b: Builder, d: Doctype)
    ensures
        moved(b, initial_doctype(b, d), Token::Doctype(d)),
{
    let data = NodeData::Doctype { name: or_empty(d.name), public: or_empty(d.public), system: or_empty(d.system) };
    let l = Location { parent: 0, before: None };
    lemma_document(b);
    if is_treed(b) {
        lemma_leaf(b, data, l);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_initial(b: Builder, t: Token)
    ensures
        moved(b, initial(b, t), t),
{
    hide(initial_doctype);
    only_compose!();
    broadcast use steps;
    if let Token::Doctype(d) = t {
        step_initial_doctype(b, d);
    }
}

proof fn step_insert_root(b: Builder, tag: Tag)
    ensures
        step(b, insert_root(b, tag), tag_size(tag) + 1, 0),
{
    lemma_document(b);
    let a = crate::foreign_names::adjusted(Namespace::Html, tag.attributes);
    let l = Some(Location { parent: 0, before: None });
    lemma_adjusted_size(Namespace::Html, tag.attributes);
    lemma_create_element_same(b, Namespace::Html, tag.name, a);
    lemma_insert_element_same(b.create_element(Namespace::Html, tag.name, a), b.nodes.at.len(), l);
    if is_treed(b) {
        lemma_new(b, Namespace::Html, tag.name, a, l, b.open);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_before_html(b: Builder, t: Token)
    ensures
        moved(b, before_html(b, t), t),
{
    hide(insert_root);
    only_compose!();
    broadcast use steps;
    lemma_bare();
    step_insert_root(b, bare("html"));
    if let Token::StartTag(tag) = t {
        step_insert_root(b, tag);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_before_head(b: Builder, t: Token)
    requires
        rooted(b),
    ensures
        moved(b, before_head(b, t), t),
{
    hide(start_html);
    only_compose!();
    broadcast use steps;
    lemma_bare();
    if let Token::StartTag(tag) = t {
        step_start_html(b, tag);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_in_head_noscript(b: Builder, t: Token)
    requires
        rooted(b),
    ensures
        moved(b, in_head_noscript(b, t), t),
{
    hide(start_html);
    hide(in_head);
    only_compose!();
    broadcast use steps;
    step_in_head(b, t);
    if let Token::StartTag(tag) = t {
        step_start_html(b, tag);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_text(b: Builder, t: Token)
    ensures
        moved(b, text(b, t), t),
{
    only_compose!();
    broadcast use steps;
    crate::interp::copies::lemma_checkpoint(b);
    lemma_checkpoint_spread(b);
    lemma_spread_step(b, b.checkpoint());
}

/// The element for `tag` goes into the `head` element `h`, which is open only for that.
proof fn lemma_in_closed_head(b: Builder, h: nat, tag: Tag)
    requires
        is_treed(b),
        b.nodes.element(h) is Some,
    ensures
        ({
            let id = b.nodes.at.len();
            let c = Builder { open: b.open.push(h), ..b }.insert_html(tag);
            !c.broken ==> {
                &&& c.open == b.open.push(h).push(id)
                &&& id != h
                &&& treed(c.nodes, b.open, c.formatting, c.patches)
                &&& treed(c.nodes, b.open.push(id), c.formatting, c.patches)
                &&& net(c) <= net(b) + tag_size(tag) + 1
                &&& pays(b, c)
                &&& listed_in(c) == listed_in(b)
            }
        }),
{
    let p = Builder { open: b.open.push(h), ..b };
    let a = crate::foreign_names::adjusted(Namespace::Html, tag.attributes);
    lemma_treed(b.nodes, b.open, b.formatting, b.patches);
    assert forall|i: int| 0 <= i < p.open.len() implies p.nodes.element(#[trigger] p.open[i]) is Some by {
        if i < b.open.len() {
            assert(b.nodes.element(b.open[i]) is Some);
        }
    }
    lemma_place_for(p, h);
    assert(p.open.last() == h);
    assert(p.patches == b.patches);
    lemma_adjusted_size(Namespace::Html, tag.attributes);
    lemma_create_element_same(p, Namespace::Html, tag.name, a);
    lemma_insert_element_same(p.create_element(Namespace::Html, tag.name, a), p.nodes.at.len(), p.place());
    lemma_new(p, Namespace::Html, tag.name, a, p.place(), b.open);
}

/// Closing the `head` again.
proof fn lemma_close_head(open: Seq<nat>, h: nat, id: nat)
    requires
        h != id,
    ensures
        open_at(open.push(h), open.len() + 1, h) == Some(open.len()),
        open_at(open.push(h).push(id), open.len() + 2, h) == Some(open.len()),
        open.push(h).remove(open.len() as int) == open,
        open.push(h).push(id).remove(open.len() as int) == open.push(id),
{
    lemma_open_at(open.push(h), open.len() + 1, h);
    lemma_open_at(open.push(h).push(id), open.len() + 2, h);
    assert(open.push(h)[open.len() as int] == h);
    assert(open.push(h).push(id)[open.len() as int] == h);
    assert(open.push(h).push(id)[open.len() as int + 1] == id);
    assert(open.push(h).remove(open.len() as int) =~= open);
    assert(open.push(h).push(id).remove(open.len() as int) =~= open.push(id));
}

/// The `head` element leaves the stack again, and everything else stays: `o` is the stack then.
proof fn lemma_head_closed(b: Builder, v: Builder, o: Seq<nat>, h: nat, s: nat)
    requires
        v.again == b.again,
        b.broken ==> v.broken,
        is_treed(b) && !v.broken ==> {
            &&& open_at(v.open, v.open.len(), h) matches Some(k) && v.open.remove(k as int) == o
            &&& treed(v.nodes, o, v.formatting, v.patches)
            &&& net(v) <= net(b) + s
            &&& pays(b, v)
            &&& listed_in(v) <= listed_in(b)
        },
    ensures
        step(b, v.close(h), s, 0),
{
    if let Some(k) = open_at(v.open, v.open.len(), h) {
        lemma_open_at(v.open, v.open.len(), h);
        lemma_finish_step(Builder { open: v.open.remove(k as int), ..v }, h);
    }
}

/// The current node leaves the stack, and its nodes stay a tree for the other stack too.
proof fn lemma_popped(q: Builder, o: Seq<nat>)
    requires
        q.open.len() > 0,
    ensures
        q.pop().open == q.open.drop_last(),
        q.pop().formatting == q.formatting,
        q.pop().patches == q.patches,
        q.pop().broken == q.broken,
        q.pop().again == q.again,
        treed(q.nodes, o, q.formatting, q.patches) ==> {
            &&& treed(q.pop().nodes, o, q.formatting, q.patches)
            &&& net(q.pop()) == net(q)
            &&& pays(q, q.pop())
            &&& listed_in(q.pop()) == listed_in(q)
        },
{
    let c = Builder { open: q.open.drop_last(), ..q };
    lemma_finish_step(c, q.open.last());
    lemma_finish_spread(c, q.open.last());
    if treed(q.nodes, o, q.formatting, q.patches) {
        lemma_spreads(q.nodes, q.pop().nodes, o, q.formatting, q.patches);
    }
}

/// The elements that belong in the head, one by one.
proof fn lemma_head_elements(tag: Tag)
    requires
        among(tag, head_elements()),
        tag.name != str("html"),
    ensures
        among(tag, seq!["base", "basefont", "bgsound", "link", "meta"]) || tag.name == str("title")
            || among(tag, seq!["noframes", "style"]) || tag.name == str("script") || tag.name == str("template"),
        tag.name != str("noscript"),
{
    reveal_strlit("noscript");
    reveal_strlit("base");
    reveal_strlit("basefont");
    reveal_strlit("bgsound");
    reveal_strlit("link");
    reveal_strlit("meta");
    reveal_strlit("noframes");
    reveal_strlit("script");
    reveal_strlit("style");
    reveal_strlit("template");
    reveal_strlit("title");
    assert(str("noscript")[0] == 'n' as u32);
    assert(str("noscript")[2] == 's' as u32);
    assert(str("basefont")[0] == 'b' as u32);
    assert(str("noframes")[2] == 'f' as u32);
    assert(str("template")[0] == 't' as u32);
    set_base_basefont_bgsound_10();
    set_base_basefont_bgsound_5();
    let c = class(tag.name);
    assert(names(head_elements()).contains(tag.name));
    assert(class(tag.name) is Other || class(tag.name) is Template);
    let s = names(seq!["noframes", "style"]);
    assert(s[0] == str("noframes"));
    assert(s[1] == str("style"));
}

/// An element goes into the head, which is then closed, and stays open itself or not.
proof fn step_head_element(b: Builder, h: nat, tag: Tag, s: State)
    requires
        !b.broken,
        b.nodes.element(h) is Some,
    ensures
        ({
            let p = Builder { open: b.open.push(h), ..b };
            &&& step(b, p.insert_void(tag).close(h), tag_size(tag) + 1, 0)
            &&& step(b, p.insert_text_element(tag, s).close(h), tag_size(tag) + 1, 0)
            &&& step(b, p.insert_html(tag).close(h), tag_size(tag) + 1, 0)
        }),
{
    hide(Builder::insert_html);
    hide(Builder::close);
    hide(Builder::pop);
    let p = Builder { open: b.open.push(h), ..b };
    let q = p.insert_html(tag);
    let id = b.nodes.at.len();
    let n = tag_size(tag) + 1;
    step_insert_html(p, tag);
    if is_treed(b) {
        lemma_in_closed_head(b, h, tag);
    }
    let v = q.pop().acknowledge();
    let w = q.switch_tokenizer(s).switch_for_now(Mode::Text);
    if is_treed(b) && !q.broken {
        lemma_close_head(b.open, h, id);
        lemma_popped(q, b.open);
        assert(q.open.drop_last() =~= b.open.push(h));
    }
    if q.open.len() > 0 {
        lemma_popped(q, b.open);
    } else {
        reveal(Builder::pop);
    }
    lemma_head_closed(b, q, b.open.push(id), h, n);
    lemma_head_closed(b, v, b.open, h, n);
    lemma_head_closed(b, w, b.open.push(id), h, n);
}

/// The builder when a template starts, before its element is made.
spec fn before_template(b: Builder) -> Builder {
    Builder {
        formatting: b.formatting.push(Entry::Marker),
        frameset_ok: false,
        mode: Mode::InTemplate,
        template_modes: b.template_modes.push(Mode::InTemplate),
        ..b
    }
}

/// The builder when the template's element was made and it patches the tree, if it does.
spec fn patching(m: Builder, tag: Tag) -> Option<Builder> {
    match (token_value(tag, "for"), m.place()) {
        (Some(name), Some(l)) if !wants_shadow_root(tag) => {
            let c = m.create_html(tag);
            prepare_patch(c, m.nodes.at.len(), patch_scope(c, l.parent), name)
        },
        _ => None,
    }
}

proof fn lemma_before_template(b: Builder, tag: Tag)
    ensures
        ({
            let m = before_template(b);
            start_template(b, tag) == match patching(m, tag) {
                Some(d) => d.push(m.nodes.at.len()),
                None => m.insert_html(tag),
            }
        }),
{
    hide(prepare_patch);
    hide(patch_scope);
}

/// The same for a template, which starts with a marker.
proof fn step_head_template(b: Builder, h: nat, tag: Tag)
    requires
        !b.broken,
        b.nodes.element(h) is Some,
        tag.name == str("template"),
    ensures
        step(b, start_template(Builder { open: b.open.push(h), ..b }, tag).close(h), tag_size(tag) + 1, 0),
{
    hide(prepare_patch);
    hide(patch_scope);
    hide(Builder::insert_html);
    hide(Builder::close);
    hide(start_template);
    let p = Builder { open: b.open.push(h), ..b };
    let m = before_template(b);
    step_insert_marker(b);
    step_head_element(m, h, tag, State::Data);
    let q = Builder { open: m.open.push(h), ..m };
    let r = q.insert_html(tag);
    let v = start_template(p, tag);
    lemma_before_template(p, tag);
    assert(before_template(p) == q);
    if let Some(d) = patching(q, tag) {
        let name = token_value(tag, "for")->Some_0;
        let l = q.place()->Some_0;
        let id = m.nodes.at.len();
        lemma_start_patch(q, tag, l, m.open, name);
        if is_treed(m) {
            lemma_treed(m.nodes, m.open, m.formatting, m.patches);
            lemma_close_head(m.open, h, id);
        }
        lemma_head_closed(m, v, m.open.push(id), h, tag_size(tag) + 1);
    } else {
        assert(v == r);
    }
}

/// "After head": an element that belongs in the head.
proof fn step_back_in_head(b: Builder, h: nat, tag: Tag)
    requires
        !b.broken,
        b.nodes.element(h) is Some,
        among(tag, head_elements()),
        tag.name != str("html"),
    ensures
        ({
            let t = Token::StartTag(tag);
            moved(b, in_head(b.unexpected(t).push(h), t).close(h), t)
        }),
{
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    hide(Builder::close);
    hide(start_template);
    let t = Token::StartTag(tag);
    let u = b.unexpected(t);
    lemma_head_elements(tag);
    step_head_element(u, h, tag, State::Rcdata);
    step_head_element(u, h, tag, State::Rawtext);
    step_head_element(u, h, tag, State::ScriptData);
    if tag.name == str("template") {
        step_head_template(u, h, tag);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_after_head(b: Builder, t: Token)
    requires
        rooted(b),
        !b.broken,
        b.head matches Some(h) ==> b.nodes.element(h) is Some,
    ensures
        moved(b, after_head(b, t), t),
{
    hide(start_html);
    hide(in_head);
    only_compose!();
    broadcast use steps;
    lemma_bare();
    step_in_head(b, t);
    if let Token::StartTag(tag) = t {
        step_start_html(b, tag);
        if let Some(h) = b.head {
            if among(tag, head_elements()) && tag.name != str("html") {
                step_back_in_head(b, h, tag);
            }
        }
    }
}


// Foreign content.

proof fn step_pop_foreign(b: Builder)
    ensures
        step(b, pop_foreign(b), 0, 0),
    decreases b.open.len(),
{
    step_pop(b);
    if b.open.len() > 0 {
        step_pop_foreign(b.pop());
    }
}

proof fn step_foreign_start(b: Builder, tag: Tag)
    ensures
        moved(b, foreign_start_tag(b, tag), Token::StartTag(tag)),
{
    if let Some(ns) = b.current_namespace() {
        lemma_svg_length(tag.name);
        step_insert_foreign(
            b,
            ns,
            if ns == Namespace::Svg {
                crate::foreign_names::svg_element(tag.name)
            } else {
                tag.name
            },
            tag,
        );
    }
}

/// Each mode.
#[verifier::spinoff_prover]
pub proof fn step_by_mode(b: Builder, t: Token)
    requires
        ready(b),
    ensures
        moved_all(b, by_mode(b, t), t),
{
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
    if !(b.mode is Initial || b.mode is BeforeHtml) {
        lemma_rooted(b);
    }
    match b.mode {
        Mode::Initial => step_initial(b, t),
        Mode::BeforeHtml => step_before_html(b, t),
        Mode::BeforeHead => step_before_head(b, t),
        Mode::InHead => step_in_head(b, t),
        Mode::InHeadNoscript => step_in_head_noscript(b, t),
        Mode::AfterHead => step_after_head(b, t),
        Mode::InBody => step_in_body(b, t),
        Mode::Text => step_text(b, t),
        Mode::InTable => step_in_table(b, t),
        Mode::InTableText => step_in_table_text(b, t),
        Mode::InCaption => step_in_caption(b, t),
        Mode::InColumnGroup => step_in_column_group(b, t),
        Mode::InTableBody => step_in_table_body(b, t),
        Mode::InRow => step_in_row(b, t),
        Mode::InCell => step_in_cell(b, t),
        Mode::InTemplate => step_in_template(b, t),
        Mode::AfterBody => step_after_body(b, t),
        Mode::InFrameset => step_in_frameset(b, t),
        Mode::AfterFrameset => step_after_frameset(b, t),
        Mode::AfterAfterBody => step_after_after_body(b, t),
        Mode::AfterAfterFrameset => step_after_after_frameset(b, t),
    }
}

proof fn step_break_out(b: Builder, t: Token)
    requires
        foreign_ready(b),
    ensures
        moved(b, break_out(b, t), t),
{
    hide(by_mode);
    let u = b.unexpected_in_foreign(t);
    lemma_ready_break(b, t);
    let c = pop_foreign(u);
    step_pop_foreign(u);
    step_by_mode(c, t);
}

proof fn step_foreign_end_from(b: Builder, u: Builder, tag: Tag, n: nat)
    requires
        foreign_ready(b),
        rooted(b),
        u == b || u == b.unexpected_in_foreign(Token::EndTag(tag)),
    ensures
        moved(b, foreign_end_tag_from(u, tag, n), Token::EndTag(tag)),
    decreases n,
{
    hide(by_mode);
    hide(in_head);
    let t = Token::EndTag(tag);
    lemma_ready_errors(b, u);
    step_pop_to(u, (n - 1) as nat);
    step_in_head(u, t);
    step_by_mode(u, t);
    if n > 1 {
        step_foreign_end_from(b, u, tag, (n - 1) as nat);
    }
}

proof fn step_foreign_end(b: Builder, tag: Tag)
    requires
        foreign_ready(b),
        rooted(b),
    ensures
        moved(b, foreign_end_tag(b, tag), Token::EndTag(tag)),
{
    hide(in_head);
    hide(foreign_end_tag_from);
    let t = Token::EndTag(tag);
    let u = b.unexpected_in_foreign(t);
    lemma_ready_errors(b, b);
    lemma_ready_errors(b, u);
    step_in_head(b, t);
    step_in_head(u, t);
    step_foreign_end_from(b, b, tag, b.open.len());
    step_foreign_end_from(b, u, tag, b.open.len());
}

proof fn step_foreign(b: Builder, t: Token)
    requires
        foreign_ready(b),
        rooted(b),
    ensures
        moved(b, in_foreign_content(b, t), t),
{
    hide(break_out);
    hide(foreign_start_tag);
    hide(foreign_end_tag);
    hide(breaks_out);
    let u = b.unexpected_in_foreign(t);
    step_break_out(b, t);
    if let Token::Character(c) = t {
        step_insert_character(b, c);
        step_insert_character(u, 0xFFFD);
    }
    step_insert_misc_here(b, t);
    if let Token::StartTag(tag) = t {
        step_foreign_start(b, tag);
    }
    if let Token::EndTag(tag) = t {
        step_foreign_end(b, tag);
    }
}

/// The dispatcher.
pub proof fn step_dispatch(b: Builder, t: Token)
    requires
        ready(b),
    ensures
        moved_all(b, dispatch(b, t), t),
{
    hide(by_mode);
    hide(in_foreign_content);
    if for_html(b, t) {
        step_by_mode(b, t);
    } else {
        lemma_foreign_ready(b);
        lemma_rooted(b);
        step_foreign(b, t);
    }
}

} // verus!
