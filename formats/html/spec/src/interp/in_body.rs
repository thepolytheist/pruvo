//! The "in body" insertion mode ([`crate::body`]) does what [`super::modes`] says, in every mode that
//! uses its rules.

#[cfg(verus_only)]
use crate::adoption::{adoption_agency, any_other_end_tag};
#[cfg(verus_only)]
use crate::body::*;
#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::chars::space;
#[cfg(verus_only)]
use crate::foreign_names::adjusted;
#[cfg(verus_only)]
use crate::head::in_head;
#[cfg(verus_only)]
use crate::interp::adopt::*;
#[cfg(verus_only)]
use crate::interp::copies::*;
#[cfg(verus_only)]
use crate::interp::in_head::*;
#[cfg(verus_only)]
use crate::interp::modes::*;
#[cfg(verus_only)]
use crate::interp::stack::*;
#[cfg(verus_only)]
use crate::interp::tags::*;
#[cfg(verus_only)]
use crate::quirks::Quirks;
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

/// The modes that use the rules of "in body" for a tag.
pub open spec fn body_mode(m: Mode) -> bool {
    calm_mode(m) && !(m is BeforeHead || m is AfterHead || m is InFrameset || m is AfterFrameset)
}

/// Before a tag is processed with these rules.
pub open spec fn body_ready(b: Builder) -> bool {
    ready(b) && body_mode(b.mode)
}

/// Before one of these operations.
pub open spec fn fine(b: Builder) -> bool {
    good(b) && calm(kinds(b))
}

pub proof fn lemma_body_ready(b: Builder)
    requires
        ready(b),
        body_mode(b.mode) || b.mode is InTableText,
    ensures
        fine(b),
{
}

/// `d` is `c` but for flags and errors.
pub open spec fn flagged(c: Builder, d: Builder) -> bool {
    d == Builder {
        errors: d.errors,
        frameset_ok: d.frameset_ok,
        acknowledged: d.acknowledged,
        skip_newline: d.skip_newline,
        foster_parenting: d.foster_parenting,
        ..c
    }
}

pub proof fn lemma_flagged(b: Builder, c: Builder, d: Builder)
    requires
        keeps(b, c),
        flagged(c, d),
    ensures
        keeps(b, d),
        fine(d),
{
    assert(kinds(d) == kinds(c));
}

pub proof fn lemma_one(x: Seq<u32>)
    ensures
        seq![x].contains(x),
        forall|y: Seq<u32>| #[trigger] seq![x].contains(y) ==> y == x,
{
    assert(seq![x][0] == x);
}

// Each operation, for an ordinary moment.

pub proof fn lemma_k_reconstruct(b: Builder)
    requires
        fine(b),
    ensures
        keeps(b, b.reconstruct()),
        fine(b.reconstruct()),
{
    lemma_reconstruct(b);
}

pub proof fn lemma_k_insert(b: Builder, tag: Tag)
    requires
        fine(b),
        plain(class(tag.name)),
    ensures
        ({
            let c = b.insert_html(tag);
            &&& keeps(b, c)
            &&& fine(c)
            &&& c.nodes.element(b.nodes.at.len()) matches Some(e) && e.namespace == Namespace::Html
                && e.name == tag.name
            &&& c.open == b.open.push(b.nodes.at.len())
        }),
{
    lemma_insert_plain(b, Namespace::Html, tag.name, adjusted(Namespace::Html, tag.attributes));
}

pub proof fn lemma_k_void(b: Builder, tag: Tag)
    requires
        fine(b),
        plain(class(tag.name)),
    ensures
        keeps(b, b.insert_void(tag)),
        fine(b.insert_void(tag)),
{
    lemma_void(b, tag);
}

/// The current node is one of these, and is closed.
pub proof fn lemma_k_pop(b: Builder, set: Seq<Seq<u32>>)
    requires
        fine(b),
        b.current_is(set),
        forall|x: Seq<u32>| #![trigger class(x)] set.contains(x) ==> plain(class(x)),
    ensures
        keeps(b, b.pop()),
        fine(b.pop()),
{
    let k = b.open.len() - 1;
    let e = b.nodes.element(b.open.last())->Some_0;
    assert(set.contains(e.name));
    assert(plain(class(e.name)));
    assert(kinds(b)[k] == class_of(b.nodes, b.open.last()));
    lemma_pop(b);
    lemma_cut_calm(b, b.pop(), k);
}

pub proof fn lemma_k_implied(b: Builder, except: Seq<Seq<u32>>)
    requires
        fine(b),
    ensures
        keeps(b, b.implied_end_tags(except)),
        fine(b.implied_end_tags(except)),
{
    let k = lemma_implied(b, except);
}

/// "If the stack of open elements has a p element in button scope, then close a p element".
pub proof fn lemma_k_close_p(b: Builder)
    requires
        fine(b),
    ensures
        keeps(b, b.close_p_in_scope()),
        fine(b.close_p_in_scope()),
{
    let set = names(seq!["p"]);
    set_p();
    lemma_keeps_self(b);
    if b.has(set, Scope::Button) {
        let k = lemma_close_element(b, set, set, Scope::Button);
    }
}

/// Pushes a formatting element, just inserted.
proof fn lemma_k_formatting(b: Builder, tag: Tag)
    requires
        fine(b),
        class(tag.name) is Other,
    ensures
        keeps(b, b.insert_html(tag).push_formatting()),
{
    lemma_k_insert(b, tag);
    let c = b.insert_html(tag);
    lemma_push_formatting(c);
    assert(kinds(c.push_formatting()) == kinds(c));
}

/// Closes an element that is in scope.
proof fn lemma_k_pop_until(b: Builder, set: Seq<Seq<u32>>, s: Scope)
    requires
        fine(b),
        b.has(set, s),
        !(s is Table),
        forall|x: Seq<u32>| #![trigger class(x)] set.contains(x) ==> plain(class(x)),
    ensures
        keeps(b, b.pop_until(set)),
        fine(b.pop_until(set)),
{
    let k = lemma_pop_until_scope(b, set, s);
}

pub proof fn lemma_has_same(b: Builder, c: Builder, n: nat, set: Seq<Seq<u32>>, s: Scope)
    requires
        c.open == b.open,
        c.nodes == b.nodes,
    ensures
        c.has_from(n, set, s) == b.has_from(n, set, s),
    decreases n,
{
    if n > 0 {
        lemma_has_same(b, c, (n - 1) as nat, set, s);
    }
}

// The start tags.

/// The loop that closes the list item before.
proof fn lemma_close_item(b: Builder, n: nat, set: Seq<&'static str>)
    requires
        fine(b),
        1 <= n <= b.open.len(),
        forall|x: Seq<u32>| #![trigger class(x)] names(set).contains(x) ==> class(x) is Implied,
        forall|j: int|
            n <= j < b.open.len() ==> !b.nodes.is_html(#[trigger] b.open[j], names(set)) && plain(
                class_of(b.nodes, b.open[j]),
            ),
    ensures
        keeps(b, close_item(b, n, set)),
        fine(close_item(b, n, set)),
    decreases n,
{
    let node = b.open[n - 1];
    assert(b.nodes.element(node) is Some);
    let e = b.nodes.element(node)->Some_0;
    lemma_special(e);
    set_address_div_p();
    lemma_keeps_self(b);
    assert(kinds(b)[n - 1] == class_of(b.nodes, node));
    if html_in(e, names(set)) {
        let one = seq![e.name];
        lemma_one(e.name);
        assert(class(e.name) is Implied);
        assert forall|j: int| n - 1 < j < b.open.len() implies !ends_table_scope(
            #[trigger] kinds(b)[j],
        ) by {
            assert(plain(class_of(b.nodes, b.open[j])));
        }
        lemma_has_not(b, b.open.len(), one, Scope::Table, n - 1);
        let k = lemma_close_element(b, one, one, Scope::Table);
        assert(b.nodes.is_html(b.open[k], one));
        assert(b.nodes.is_html(b.open[k], names(set)));
        assert(k == n - 1);
        let r = b.close_element(one, one);
        assert forall|j: int| k <= j < b.open.len() implies plain(#[trigger] kinds(b)[j]) by {
            if j > k {
                assert(plain(class_of(b.nodes, b.open[j])));
            }
        }
        lemma_cut_calm(b, r, k);
    } else if special(e) && !html_in(e, names(seq!["address", "div", "p"])) {
    } else {
        if n == 1 {
            assert(kinds(b)[0] is Html);
        }
        lemma_close_item(b, (n - 1) as nat, set);
    }
}


proof fn s_item(b: Builder, tag: Tag, set: Seq<&'static str>)
    requires
        body_ready(b),
        class(tag.name) is Implied,
        forall|x: Seq<u32>| #![trigger class(x)] names(set).contains(x) ==> class(x) is Implied,
    ensures
        after(b, start_item(b, tag, set), Token::StartTag(tag)),
{
    let c = b.frameset_not_ok();
    lemma_keeps_self(b);
    lemma_flagged(b, b, c);
    lemma_close_item(c, c.open.len(), set);
    let d = close_item(c, c.open.len(), set);
    lemma_k_close_p(d);
    lemma_k_insert(d.close_p_in_scope(), tag);
    lemma_keeps_trans(b, c, d);
    lemma_keeps_trans(b, d, d.close_p_in_scope());
    lemma_keeps_trans(b, d.close_p_in_scope(), start_item(b, tag, set));
    lemma_keeps_after(b, start_item(b, tag, set), Token::StartTag(tag));
}

/// Closes a `p` element and opens this one.
proof fn lemma_k_block(b: Builder, tag: Tag)
    requires
        fine(b),
        plain(class(tag.name)),
    ensures
        keeps(b, b.close_p_in_scope().insert_html(tag)),
        fine(b.close_p_in_scope().insert_html(tag)),
{
    lemma_k_close_p(b);
    lemma_k_insert(b.close_p_in_scope(), tag);
    lemma_keeps_trans(b, b.close_p_in_scope(), b.close_p_in_scope().insert_html(tag));
}

proof fn s_block(b: Builder, tag: Tag)
    requires
        body_ready(b),
        plain(class(tag.name)),
    ensures
        after(b, b.close_p_in_scope().insert_html(tag), Token::StartTag(tag)),
        after(
            b,
            Builder {
                skip_newline: true,
                ..b.close_p_in_scope().insert_html(tag).frameset_not_ok()
            },
            Token::StartTag(tag),
        ),
        after(
            b,
            b.close_p_in_scope().insert_html(tag).switch_tokenizer(State::Plaintext),
            Token::StartTag(tag),
        ),
{
    let t = Token::StartTag(tag);
    lemma_k_block(b, tag);
    let c = b.close_p_in_scope().insert_html(tag);
    lemma_keeps_after(b, c, t);
    let d = Builder { skip_newline: true, ..c.frameset_not_ok() };
    lemma_flagged(b, c, d);
    lemma_keeps_after(b, d, t);
    let e = c.switch_tokenizer(State::Plaintext);
    assert(kinds(e) == kinds(c));
}

proof fn s_heading(b: Builder, tag: Tag)
    requires
        body_ready(b),
        plain(class(tag.name)),
    ensures
        ({
            let c = b.close_p_in_scope();
            let d = if c.current_is(names(headings())) {
                c.error(Kind::ElementNotClosed).pop()
            } else {
                c
            };
            after(b, d.insert_html(tag), Token::StartTag(tag))
        }),
{
    lemma_k_close_p(b);
    let c = b.close_p_in_scope();
    let u = c.error(Kind::ElementNotClosed);
    lemma_flagged(b, c, u);
    set_h1_h2_h3_6();
    let d = if c.current_is(names(headings())) {
        lemma_k_pop(u, names(headings()));
        lemma_keeps_trans(b, u, u.pop());
        u.pop()
    } else {
        c
    };
    lemma_k_insert(d, tag);
    lemma_keeps_trans(b, d, d.insert_html(tag));
    lemma_keeps_after(b, d.insert_html(tag), Token::StartTag(tag));
}

/// The form element pointer changes.
pub proof fn lemma_with_form(b: Builder, c: Builder, f: Form, t: Token)
    requires
        after(b, c, t),
        form_ok(Builder { form: f, ..c }),
    ensures
        after(b, Builder { form: f, ..c }, t),
{
    let d = Builder { form: f, ..c };
    assert(kinds(d) == kinds(c));
}

proof fn s_form(b: Builder, tag: Tag)
    requires
        body_ready(b),
        plain(class(tag.name)),
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = b.close_p_in_scope();
            let d = c.insert_html(tag);
            &&& after(b, d, t)
            &&& after(b, Builder { form: Form::Element(c.nodes.at.len()), ..d }, t)
        }),
{
    s_block(b, tag);
    let c = b.close_p_in_scope();
    lemma_k_close_p(b);
    lemma_k_insert(c, tag);
    lemma_with_form(b, c.insert_html(tag), Form::Element(c.nodes.at.len()), Token::StartTag(tag));
}

/// After the elements that are to be open again: this one.
proof fn lemma_k_again(b: Builder, tag: Tag)
    requires
        fine(b),
        plain(class(tag.name)),
    ensures
        keeps(b, b.reconstruct().insert_html(tag)),
        fine(b.reconstruct().insert_html(tag)),
{
    lemma_k_reconstruct(b);
    lemma_k_insert(b.reconstruct(), tag);
    lemma_keeps_trans(b, b.reconstruct(), b.reconstruct().insert_html(tag));
}

proof fn s_button(b: Builder, tag: Tag)
    requires
        body_ready(b),
        class(tag.name) is Other,
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = if b.has(names(seq!["button"]), Scope::Default) {
                b.unexpected(t).implied_end_tags(Seq::empty()).pop_until(names(seq!["button"]))
            } else {
                b
            };
            after(b, c.reconstruct().insert_html(tag).frameset_not_ok(), t)
        }),
{
    let t = Token::StartTag(tag);
    let set = names(seq!["button"]);
    set_button();
    lemma_keeps_self(b);
    let u = b.unexpected(t);
    let c = if b.has(set, Scope::Default) {
        lemma_flagged(b, b, u);
        lemma_has_same(b, u, b.open.len(), set, Scope::Default);
        let d = u.implied_end_tags(Seq::empty());
        let k = lemma_close_between(u, set, Seq::empty(), d, Scope::Default);
        lemma_keeps_trans(b, u, d.pop_until(set));
        d.pop_until(set)
    } else {
        b
    };
    lemma_k_again(c, tag);
    let r = c.reconstruct().insert_html(tag);
    lemma_keeps_trans(b, c, r);
    lemma_flagged(b, r, r.frameset_not_ok());
    lemma_keeps_after(b, r.frameset_not_ok(), t);
}

proof fn s_formatting(b: Builder, tag: Tag)
    requires
        body_ready(b),
        class(tag.name) is Other,
    ensures
        after(b, b.reconstruct().insert_html(tag).push_formatting(), Token::StartTag(tag)),
{
    lemma_k_reconstruct(b);
    let c = b.reconstruct();
    lemma_k_formatting(c, tag);
    lemma_keeps_trans(b, c, c.insert_html(tag).push_formatting());
    lemma_keeps_after(b, c.insert_html(tag).push_formatting(), Token::StartTag(tag));
}

proof fn lemma_named_is_formatting(b: Builder, n: nat, name: Seq<u32>)
    requires
        good(b),
        n <= b.formatting.len(),
    ensures
        b.formatting_named(n, name) matches Some(x) ==> class_of(b.nodes, x) is Other
            && b.nodes.element(x) is Some,
    decreases n,
{
    if n > 0 {
        if let Entry::Element(x) = b.formatting[n - 1] {
            assert(entry_ok(b.nodes, b.formatting[n - 1]));
            lemma_named_is_formatting(b, (n - 1) as nat, name);
        }
    }
}

proof fn s_a(b: Builder, tag: Tag)
    requires
        body_ready(b),
        class(tag.name) is Other,
    ensures
        after(b, start_a(b, tag), Token::StartTag(tag)),
{
    let t = Token::StartTag(tag);
    let old = b.formatting_named(b.formatting.len(), str("a"));
    lemma_named_is_formatting(b, b.formatting.len(), str("a"));
    lemma_keeps_self(b);
    let c = match old {
        Some(x) => {
            let u = b.unexpected(t);
            lemma_flagged(b, b, u);
            lemma_adoption_agency(u, tag);
            let d = adoption_agency(u, tag);
            lemma_keeps_trans(b, u, d);
            lemma_forget(d, x);
            let e = d.forget(x);
            assert(kinds(e) == kinds(d));
            assert(kind(d.nodes, x) == kind(b.nodes, x));
            lemma_kind_class(b.nodes, d.nodes, x);
            lemma_close(e, x);
            lemma_keeps_trans(b, e, e.close(x));
            e.close(x)
        },
        None => b,
    };
    lemma_k_reconstruct(c);
    let d = c.reconstruct();
    lemma_k_formatting(d, tag);
    let r = d.insert_html(tag).push_formatting();
    lemma_keeps_trans(b, c, d);
    lemma_keeps_trans(b, d, r);
    lemma_keeps_after(b, r, t);
}

proof fn s_nobr(b: Builder, tag: Tag)
    requires
        body_ready(b),
        class(tag.name) is Other,
    ensures
        after(b, start_nobr(b, tag), Token::StartTag(tag)),
{
    let t = Token::StartTag(tag);
    lemma_k_reconstruct(b);
    let c = b.reconstruct();
    let d = if c.has(names(seq!["nobr"]), Scope::Default) {
        let u = c.unexpected(t);
        lemma_flagged(b, c, u);
        lemma_adoption_agency(u, tag);
        let v = adoption_agency(u, tag);
        lemma_keeps_trans(b, u, v);
        lemma_k_reconstruct(v);
        lemma_keeps_trans(b, v, v.reconstruct());
        v.reconstruct()
    } else {
        c
    };
    lemma_k_formatting(d, tag);
    let r = d.insert_html(tag).push_formatting();
    lemma_keeps_trans(b, d, r);
    lemma_keeps_after(b, r, t);
}

proof fn s_marker(b: Builder, tag: Tag)
    requires
        body_ready(b),
        class(tag.name) is Other,
    ensures
        after(
            b,
            b.reconstruct().insert_html(tag).insert_marker().frameset_not_ok(),
            Token::StartTag(tag),
        ),
{
    lemma_k_again(b, tag);
    let c = b.reconstruct().insert_html(tag);
    lemma_insert_marker(c);
    let d = c.insert_marker();
    assert(keeps(b, d));
    lemma_flagged(b, d, d.frameset_not_ok());
    lemma_keeps_after(b, d.frameset_not_ok(), Token::StartTag(tag));
}

proof fn s_table(b: Builder, tag: Tag)
    requires
        body_ready(b),
        class(tag.name) is Table,
    ensures
        ({
            let c = if b.quirks != Quirks::Quirks {
                b.close_p_in_scope()
            } else {
                b
            };
            after(
                b,
                c.insert_html(tag).frameset_not_ok().switch(Mode::InTable),
                Token::StartTag(tag),
            )
        }),
{
    lemma_keeps_self(b);
    lemma_k_close_p(b);
    let c = if b.quirks != Quirks::Quirks {
        b.close_p_in_scope()
    } else {
        b
    };
    lemma_insert(c, Namespace::Html, tag.name, adjusted(Namespace::Html, tag.attributes));
    lemma_push_any(kinds(c), Class::Table);
    let d = c.insert_html(tag);
    let e = d.frameset_not_ok().switch(Mode::InTable);
    assert(kinds(e) == kinds(d));
    lemma_grows_trans(b.nodes, c.nodes, d.nodes);
}

proof fn s_void_again(b: Builder, tag: Tag)
    requires
        body_ready(b),
        plain(class(tag.name)),
    ensures
        after(b, b.reconstruct().insert_void(tag).frameset_not_ok(), Token::StartTag(tag)),
{
    lemma_k_reconstruct(b);
    let c = b.reconstruct();
    lemma_k_void(c, tag);
    let d = c.insert_void(tag);
    lemma_keeps_trans(b, c, d);
    lemma_flagged(b, d, d.frameset_not_ok());
    lemma_keeps_after(b, d.frameset_not_ok(), Token::StartTag(tag));
}

proof fn s_input(b: Builder, tag: Tag)
    requires
        body_ready(b),
        plain(class(tag.name)),
    ensures
        after(b, start_input(b, tag), Token::StartTag(tag)),
{
    let t = Token::StartTag(tag);
    let set = names(seq!["select"]);
    let u = b.unexpected(t);
    set_select();
    lemma_only_error(b, t);
    lemma_keeps_self(b);
    if !b.context_is(set) {
        let c = if b.has(set, Scope::Default) {
            lemma_flagged(b, b, u);
            lemma_has_same(b, u, b.open.len(), set, Scope::Default);
            lemma_k_pop_until(u, set, Scope::Default);
            lemma_keeps_trans(b, u, u.pop_until(set));
            u.pop_until(set)
        } else {
            b
        };
        lemma_k_reconstruct(c);
        let d = c.reconstruct();
        lemma_k_void(d, tag);
        let e = d.insert_void(tag);
        lemma_keeps_trans(b, c, d);
        lemma_keeps_trans(b, d, e);
        lemma_flagged(b, e, e.frameset_not_ok());
        lemma_keeps_after(b, e, t);
        lemma_keeps_after(b, e.frameset_not_ok(), t);
    }
}

/// Leaving an option, or not.
proof fn lemma_k_leave_option(b: Builder, except: Seq<&'static str>, set: Seq<&'static str>)
    requires
        fine(b),
    ensures
        keeps(b, leave_option(b, except, set)),
        fine(leave_option(b, except, set)),
{
    lemma_k_implied(b, names(except));
    lemma_flagged(b, b.implied_end_tags(names(except)), leave_option(b, except, set));
}

proof fn s_hr(b: Builder, tag: Tag)
    requires
        body_ready(b),
        plain(class(tag.name)),
    ensures
        ({
            let c = b.close_p_in_scope();
            let d = if c.has(names(seq!["select"]), Scope::Default) {
                leave_option(c, seq![], seq!["option", "optgroup"])
            } else {
                c
            };
            after(b, d.insert_void(tag).frameset_not_ok(), Token::StartTag(tag))
        }),
{
    hide(leave_option);
    hide(Builder::has_from);
    hide(Builder::reconstruct);
    hide(Builder::insert);
    hide(kinds);
    hide(calm);
    hide(core);
    lemma_k_close_p(b);
    let c = b.close_p_in_scope();
    lemma_k_leave_option(c, seq![], seq!["option", "optgroup"]);
    lemma_keeps_self(c);
    let d = if c.has(names(seq!["select"]), Scope::Default) {
        leave_option(c, seq![], seq!["option", "optgroup"])
    } else {
        c
    };
    lemma_keeps_trans(b, c, d);
    lemma_k_void(d, tag);
    let e = d.insert_void(tag);
    lemma_keeps_trans(b, d, e);
    lemma_flagged(b, e, e.frameset_not_ok());
    lemma_keeps_after(b, e.frameset_not_ok(), Token::StartTag(tag));
}

proof fn s_image(b: Builder, tag: Tag)
    requires
        body_ready(b),
        tag.name == str("image"),
    ensures
        ({
            let t = Token::StartTag(tag);
            after(b, b.unexpected(t).reprocess(Token::StartTag(Tag { name: str("img"), ..tag })), t)
        }),
{
    let t = Token::StartTag(tag);
    let c = b.unexpected(t).reprocess(Token::StartTag(Tag { name: str("img"), ..tag }));
    assert(kinds(c) == kinds(b));
    lemma_names();
    reveal_strlit("image");
    reveal_strlit("img");
    reveal_strlit("tr");
    reveal_strlit("col");
    assert(str("tr").len() == 2 && str("col")[0] == 'c' as u32 && str("img")[0] == 'i' as u32);
    assert(str("image").len() == 5);
    assert(str("img").len() == 3);
}

/// Opens an element with text in it, after an ordinary change.
proof fn lemma_text_then(b: Builder, c: Builder, tag: Tag, s: State)
    requires
        body_ready(b),
        keeps(b, c),
        plain(class(tag.name)),
        text_state(s),
    ensures
        after(b, c.insert_text_element(tag, s), Token::StartTag(tag)),
{
    lemma_refit(b, c);
    lemma_text_element(c, tag, s);
    lemma_then(b, c, c.insert_text_element(tag, s), Token::StartTag(tag));
}

proof fn s_text(b: Builder, tag: Tag)
    requires
        body_ready(b),
        plain(class(tag.name)),
    ensures
        ({
            let t = Token::StartTag(tag);
            &&& after(
                b,
                Builder {
                    skip_newline: true,
                    ..b.insert_text_element(tag, State::Rcdata).frameset_not_ok()
                },
                t,
            )
            &&& after(
                b,
                b.close_p_in_scope().reconstruct().frameset_not_ok().insert_text_element(
                    tag,
                    State::Rawtext,
                ),
                t,
            )
            &&& after(b, b.frameset_not_ok().insert_text_element(tag, State::Rawtext), t)
            &&& after(b, b.insert_text_element(tag, State::Rawtext), t)
        }),
{
    let t = Token::StartTag(tag);
    lemma_text_element(b, tag, State::Rawtext);
    lemma_text_element(b, tag, State::Rcdata);
    let c = b.insert_text_element(tag, State::Rcdata);
    assert(kinds(Builder { skip_newline: true, ..c.frameset_not_ok() }) == kinds(c));
    lemma_keeps_self(b);
    lemma_flagged(b, b, b.frameset_not_ok());
    lemma_text_then(b, b.frameset_not_ok(), tag, State::Rawtext);
    lemma_k_close_p(b);
    let d = b.close_p_in_scope();
    lemma_k_reconstruct(d);
    lemma_keeps_trans(b, d, d.reconstruct());
    let e = d.reconstruct();
    lemma_flagged(b, e, e.frameset_not_ok());
    lemma_text_then(b, e.frameset_not_ok(), tag, State::Rawtext);
}

proof fn s_select(b: Builder, tag: Tag)
    requires
        body_ready(b),
        plain(class(tag.name)),
    ensures
        ({
            let t = Token::StartTag(tag);
            let set = names(seq!["select"]);
            &&& b.has(set, Scope::Default) ==> after(b, b.unexpected(t).pop_until(set), t)
            &&& after(b, b.reconstruct().insert_html(tag).frameset_not_ok(), t)
        }),
{
    let t = Token::StartTag(tag);
    let set = names(seq!["select"]);
    let u = b.unexpected(t);
    set_select();
    lemma_keeps_self(b);
    if b.has(set, Scope::Default) {
        lemma_flagged(b, b, u);
        lemma_has_same(b, u, b.open.len(), set, Scope::Default);
        lemma_k_pop_until(u, set, Scope::Default);
        lemma_keeps_trans(b, u, u.pop_until(set));
        lemma_keeps_after(b, u.pop_until(set), t);
    }
    lemma_k_again(b, tag);
    let c = b.reconstruct().insert_html(tag);
    lemma_flagged(b, c, c.frameset_not_ok());
    lemma_keeps_after(b, c.frameset_not_ok(), t);
}

proof fn s_option(b: Builder, tag: Tag)
    requires
        body_ready(b),
        plain(class(tag.name)),
    ensures
        after(b, start_option(b, tag), Token::StartTag(tag)),
{
    hide(leave_option);
    hide(Builder::has_from);
    hide(Builder::reconstruct);
    hide(Builder::insert);
    hide(kinds);
    hide(calm);
    hide(core);
    lemma_keeps_self(b);
    set_option();
    let c = if b.has(names(seq!["select"]), Scope::Default) {
        lemma_k_leave_option(b, seq!["optgroup"], seq!["option"]);
        lemma_k_leave_option(b, seq![], seq!["option", "optgroup"]);
        if tag.name == str("option") {
            leave_option(b, seq!["optgroup"], seq!["option"])
        } else {
            leave_option(b, seq![], seq!["option", "optgroup"])
        }
    } else if b.current_is(names(seq!["option"])) {
        lemma_k_pop(b, names(seq!["option"]));
        b.pop()
    } else {
        b
    };
    lemma_k_again(c, tag);
    let r = c.reconstruct().insert_html(tag);
    lemma_keeps_trans(b, c, r);
    lemma_keeps_after(b, r, Token::StartTag(tag));
}

proof fn s_ruby(b: Builder, tag: Tag)
    requires
        body_ready(b),
        plain(class(tag.name)),
    ensures
        after(b, start_ruby(b, tag), Token::StartTag(tag)),
{
    let (except, expected) = if among(tag, seq!["rb", "rtc"]) {
        (names(seq![]), names(seq!["ruby"]))
    } else {
        (names(seq!["rtc"]), names(seq!["rtc", "ruby"]))
    };
    lemma_keeps_self(b);
    let c = if b.has(names(seq!["ruby"]), Scope::Default) {
        lemma_k_implied(b, except);
        b.implied_end_tags(except)
    } else {
        b
    };
    let d = c.expect_current(expected);
    lemma_flagged(b, c, d);
    lemma_k_insert(d, tag);
    lemma_keeps_trans(b, d, d.insert_html(tag));
    lemma_keeps_after(b, d.insert_html(tag), Token::StartTag(tag));
}

/// Inserts an element of SVG or MathML.
pub proof fn lemma_k_foreign(b: Builder, ns: Namespace, name: Seq<u32>, tag: Tag)
    requires
        fine(b),
        ns != Namespace::Html || plain(class(name)),
    ensures
        keeps(b, b.insert_foreign(ns, name, tag)),
        fine(b.insert_foreign(ns, name, tag)),
{
    let a = adjusted(ns, tag.attributes);
    lemma_insert_plain(b, ns, name, a);
    lemma_insert_pop(b, ns, name, a);
    let c = b.insert(ns, name, a).pop();
    assert(kinds(c.acknowledge()) == kinds(c));
    assert(keeps(b, c.acknowledge()));
}

proof fn s_foreign(b: Builder, ns: Namespace, tag: Tag)
    requires
        body_ready(b),
        ns != Namespace::Html,
    ensures
        after(b, b.reconstruct().insert_foreign(ns, tag.name, tag), Token::StartTag(tag)),
{
    lemma_k_reconstruct(b);
    let c = b.reconstruct();
    lemma_k_foreign(c, ns, tag.name, tag);
    lemma_keeps_trans(b, c, c.insert_foreign(ns, tag.name, tag));
    lemma_keeps_after(b, c.insert_foreign(ns, tag.name, tag), Token::StartTag(tag));
}

proof fn s_any(b: Builder, tag: Tag)
    requires
        body_ready(b),
        plain(class(tag.name)),
    ensures
        after(b, b.reconstruct().insert_html(tag), Token::StartTag(tag)),
{
    lemma_k_again(b, tag);
    lemma_keeps_after(b, b.reconstruct().insert_html(tag), Token::StartTag(tag));
}

proof fn s_body(b: Builder, tag: Tag)
    requires
        body_ready(b),
    ensures
        after(b, start_body(b, tag), Token::StartTag(tag)),
{
    let t = Token::StartTag(tag);
    let c = b.unexpected(t).frameset_not_ok();
    lemma_only_error(b, t);
    assert(kinds(c) == kinds(b));
    lemma_attributes(c, b.open[1], tag);
    lemma_same_stack(b, add_attributes(c, b.open[1], tag), t);
}

proof fn s_frameset(b: Builder, tag: Tag)
    requires
        body_ready(b),
        class(tag.name) is Frameset,
    ensures
        after(b, start_frameset(b, tag), Token::StartTag(tag)),
{
    let t = Token::StartTag(tag);
    let u = b.unexpected(t);
    lemma_only_error(b, t);
    assert(kinds(u) == kinds(b));
    if body_is_second(b) && b.frameset_ok {
        let c = u.remove_node(b.open[1]);
        lemma_remove_quiet(u, b.open[1]);
        lemma_quiet(u, c);
        let d = c.pop_to(1);
        lemma_pop_to(c, 1);
        lemma_cut(c, d, 1);
        let s = kinds(d);
        assert(s.len() == 1);
        assert(s[0] == kinds(b)[0]);
        assert(no_template(s));
        assert(heavies(s) <= 1) by {
            assert(s.drop_last() =~= Seq::empty());
            assert(heavies(s.drop_last()) == 0);
        }
        lemma_insert(d, Namespace::Html, tag.name, adjusted(Namespace::Html, tag.attributes));
        lemma_push_any(s, Class::Frameset);
        lemma_no_template(s);
        lemma_templates_push(s, Class::Frameset);
        let e = d.insert_html(tag);
        lemma_no_template(kinds(e));
        assert(kinds(e.switch(Mode::InFrameset)) == kinds(e));
        lemma_grows_trans(b.nodes, c.nodes, d.nodes);
        lemma_grows_trans(b.nodes, d.nodes, e.nodes);
    }
}


/// A start tag, in the first half of the standard's list.
pub open spec fn first_half(tag: Tag) -> bool {
    tag.name == str("html") || among(tag, head_elements()) || tag.name == str("body") || tag.name == str(
        "frameset",
    ) || among(
        tag,
        seq![
            "address", "article", "aside", "blockquote", "center", "details", "dialog", "dir", "div",
            "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup", "main", "menu",
            "nav", "ol", "p", "search", "section", "summary", "ul",
        ],
    ) || among(tag, headings()) || among(tag, seq!["pre", "listing"]) || tag.name == str("form")
        || tag.name == str("li") || among(tag, seq!["dd", "dt"]) || tag.name == str("plaintext")
        || tag.name == str("button") || tag.name == str("a") || among(
        tag,
        seq!["b", "big", "code", "em", "font", "i", "s", "small", "strike", "strong", "tt", "u"],
    ) || tag.name == str("nobr") || among(tag, seq!["applet", "marquee", "object"])
}

/// The classes of the names in these lists.
proof fn first_classes(tag: Tag)
    ensures
        among(tag, seq!["address", "article", "aside", "blockquote", "center", "details", "dialog", "dir", "div", "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup", "main", "menu", "nav", "ol", "p", "search", "section", "summary", "ul"]) ==> class(tag.name) is Implied || class(tag.name) is Other,
        among(tag, seq!["pre", "listing"]) ==> class(tag.name) is Other,
        among(tag, seq!["dd", "dt"]) ==> class(tag.name) is Implied,
        among(tag, seq!["b", "big", "code", "em", "font", "i", "s", "small", "strike", "strong", "tt", "u"]) ==> class(tag.name) is Other,
        among(tag, seq!["applet", "marquee", "object"]) ==> class(tag.name) is Other,
        among(tag, headings()) ==> class(tag.name) is Other,
{
    let c = class(tag.name);
    set_address_article_aside_25();
    set_pre_listing();
    set_dd_dt();
    set_b_big_code_12();
    set_applet_marquee_object();
    set_h1_h2_h3_6();
}

proof fn lemma_start_first(b: Builder, tag: Tag)
    requires
        body_ready(b),
        first_half(tag),
    ensures
        after(b, start_tag(b, tag), Token::StartTag(tag)),
{
    hide(among);
    hide(after);
    hide(ready);
    hide(start_html);
    hide(start_body);
    hide(start_frameset);
    hide(start_item);
    hide(start_a);
    hide(start_nobr);
    hide(start_input);
    hide(start_option);
    hide(start_ruby);
    hide(in_head);
    hide(leave_option);
    hide(Builder::insert);
    hide(Builder::insert_html);
    hide(Builder::insert_void);
    hide(Builder::insert_foreign);
    hide(Builder::insert_text_element);
    hide(Builder::reconstruct);
    hide(Builder::has_from);
    hide(Builder::pop_until);
    hide(Builder::pop_while);
    hide(Builder::close_p_in_scope);
    hide(Builder::push_formatting);
    hide(Builder::last_open);
    hide(html_in);
    hide(special);
    hide(names);
    lemma_names();
    class_is();
    first_classes(tag);
    let t = Token::StartTag(tag);
    lemma_only_error(b, t);
    if tag.name == str("html") {
        lemma_start_html(b, tag);
    } else if among(tag, head_elements()) {
        lemma_head_element(b, tag);
    } else if tag.name == str("body") {
        s_body(b, tag);
    } else if tag.name == str("frameset") {
        s_frameset(b, tag);
    } else if among(
        tag,
        seq![
            "address", "article", "aside", "blockquote", "center", "details", "dialog", "dir", "div",
            "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup", "main", "menu",
            "nav", "ol", "p", "search", "section", "summary", "ul",
        ],
    ) {
        s_block(b, tag);
    } else if among(tag, headings()) {
        s_heading(b, tag);
    } else if among(tag, seq!["pre", "listing"]) {
        s_block(b, tag);
    } else if tag.name == str("form") {
        s_form(b, tag);
        s_block(b, tag);
    } else if tag.name == str("li") {
        set_li();
        s_item(b, tag, seq!["li"]);
    } else if among(tag, seq!["dd", "dt"]) {
        set_dd_dt();
        s_item(b, tag, seq!["dd", "dt"]);
    } else if tag.name == str("plaintext") {
        s_block(b, tag);
    } else if tag.name == str("button") {
        s_button(b, tag);
    } else if tag.name == str("a") {
        s_a(b, tag);
    } else if among(
        tag,
        seq!["b", "big", "code", "em", "font", "i", "s", "small", "strike", "strong", "tt", "u"],
    ) {
        s_formatting(b, tag);
    } else if tag.name == str("nobr") {
        s_nobr(b, tag);
    } else {
        s_marker(b, tag);
    }
}

/// The classes of the names in these lists.
proof fn second_classes(tag: Tag)
    ensures
        among(tag, seq!["area", "br", "embed", "img", "keygen", "wbr"]) ==> class(tag.name) is Other,
        among(tag, seq!["param", "source", "track"]) ==> class(tag.name) is Other,
        among(tag, seq!["option", "optgroup"]) ==> class(tag.name) is Implied,
        among(tag, seq!["rb", "rtc", "rp", "rt"]) ==> class(tag.name) is Implied,
        among(tag, seq!["caption", "col", "colgroup", "frame", "head", "tbody", "td", "tfoot", "th", "thead", "tr"]) ==> class(tag.name) is Cell || class(tag.name) is Head || class(tag.name) is Other,
        among(tag, head_elements()) <== class(tag.name) is Template,
        among(
            tag,
            seq![
                "caption", "col", "colgroup", "frame", "head", "tbody", "td", "tfoot", "th", "thead",
                "tr",
            ],
        ) <== class(tag.name) is Head || class(tag.name) is Cell,
{
    let c = class(tag.name);
    set_area_br_embed_6();
    set_param_source_track();
    set_option_optgroup();
    set_rb_rtc_rp_4();
    set_caption_col_colgroup_11();
    set_base_basefont_bgsound_10();
    class_is();
}

#[verifier::rlimit(60)]
proof fn lemma_start_second(b: Builder, tag: Tag)
    requires
        body_ready(b),
        !first_half(tag),
    ensures
        after(b, start_tag(b, tag), Token::StartTag(tag)),
{
    hide(among);
    hide(after);
    hide(ready);
    hide(start_html);
    hide(start_body);
    hide(start_frameset);
    hide(start_item);
    hide(start_a);
    hide(start_nobr);
    hide(start_input);
    hide(start_option);
    hide(start_ruby);
    hide(in_head);
    hide(leave_option);
    hide(Builder::insert);
    hide(Builder::insert_html);
    hide(Builder::insert_void);
    hide(Builder::insert_foreign);
    hide(Builder::insert_text_element);
    hide(Builder::reconstruct);
    hide(Builder::has_from);
    hide(Builder::pop_until);
    hide(Builder::pop_while);
    hide(Builder::close_p_in_scope);
    hide(Builder::push_formatting);
    hide(Builder::last_open);
    hide(html_in);
    hide(special);
    hide(names);
    lemma_names();
    class_is();
    second_classes(tag);
    let t = Token::StartTag(tag);
    lemma_only_error(b, t);
    if tag.name == str("table") {
        s_table(b, tag);
    } else if among(tag, seq!["area", "br", "embed", "img", "keygen", "wbr"]) {
        s_void_again(b, tag);
    } else if tag.name == str("input") {
        s_input(b, tag);
    } else if among(tag, seq!["param", "source", "track"]) {
        lemma_void_after(b, tag);
    } else if tag.name == str("hr") {
        s_hr(b, tag);
    } else if tag.name == str("image") {
        s_image(b, tag);
    } else if tag.name == str("textarea") || tag.name == str("xmp") || tag.name == str("iframe")
        || tag.name == str("noembed") || (b.scripting && tag.name == str("noscript")) {
        s_text(b, tag);
    } else if tag.name == str("select") {
        s_select(b, tag);
    } else if among(tag, seq!["option", "optgroup"]) {
        s_option(b, tag);
    } else if among(tag, seq!["rb", "rtc", "rp", "rt"]) {
        s_ruby(b, tag);
    } else if tag.name == str("math") {
        s_foreign(b, Namespace::MathMl, tag);
    } else if tag.name == str("svg") {
        s_foreign(b, Namespace::Svg, tag);
    } else if among(
        tag,
        seq![
            "caption", "col", "colgroup", "frame", "head", "tbody", "td", "tfoot", "th", "thead",
            "tr",
        ],
    ) {
    } else {
        s_any(b, tag);
    }
}

pub proof fn lemma_start_tag(b: Builder, tag: Tag)
    requires
        body_ready(b),
    ensures
        after(b, start_tag(b, tag), Token::StartTag(tag)),
{
    hide(start_tag);
    hide(after);
    hide(ready);
    if first_half(tag) {
        lemma_start_first(b, tag);
    } else {
        lemma_start_second(b, tag);
    }
}

// The end tags.

proof fn e_block(b: Builder, tag: Tag, s: Scope)
    requires
        body_ready(b),
        plain(class(tag.name)),
        !(s is Table),
        b.has(seq![tag.name], s),
    ensures
        ({
            let t = Token::EndTag(tag);
            let same = seq![tag.name];
            &&& class(tag.name) is Other ==> after(b, b.close_element(same, Seq::empty()), t)
            &&& class(tag.name) is Other ==> after(
                b,
                b.close_element(same, Seq::empty()).clear_formatting(),
                t,
            )
            &&& after(b, b.close_element(same, same), t)
        }),
{
    let t = Token::EndTag(tag);
    let same = seq![tag.name];
    lemma_one(tag.name);
    let k = lemma_close_element(b, same, same, s);
    lemma_keeps_after(b, b.close_element(same, same), t);
    if class(tag.name) is Other {
        let k = lemma_close_element(b, same, Seq::empty(), s);
        let c = b.close_element(same, Seq::empty());
        lemma_keeps_after(b, c, t);
        lemma_clear_formatting(c);
        assert(kinds(c.clear_formatting()) == kinds(c));
        lemma_keeps_after(b, c.clear_formatting(), t);
    }
}

proof fn e_p(b: Builder, tag: Tag)
    requires
        body_ready(b),
    ensures
        ({
            let t = Token::EndTag(tag);
            &&& !b.has(names(seq!["p"]), Scope::Button) ==> after(
                b,
                b.unexpected(t).insert_bare("p").close_p(),
                t,
            )
            &&& b.has(names(seq!["p"]), Scope::Button) ==> after(b, b.close_p(), t)
        }),
{
    let t = Token::EndTag(tag);
    let set = names(seq!["p"]);
    set_p();
    lemma_names();
    if b.has(set, Scope::Button) {
        let k = lemma_close_element(b, set, set, Scope::Button);
        lemma_keeps_after(b, b.close_p(), t);
    } else {
        let u = b.unexpected(t);
        lemma_keeps_self(b);
        lemma_flagged(b, b, u);
        lemma_k_insert(u, bare("p"));
        let c = u.insert_bare("p");
        assert(set.contains(str("p")));
        assert(c.open.last() == b.nodes.at.len());
        assert(c.has_from(c.open.len(), set, Scope::Button));
        let k = lemma_close_element(c, set, set, Scope::Button);
        lemma_keeps_trans(b, u, c);
        lemma_keeps_trans(b, c, c.close_p());
        lemma_keeps_after(b, c.close_p(), t);
    }
}

proof fn e_heading(b: Builder, tag: Tag)
    requires
        body_ready(b),
        b.has(names(headings()), Scope::Default),
    ensures
        after(
            b,
            b.implied_end_tags(Seq::empty()).expect_current(seq![tag.name]).pop_until(
                names(headings()),
            ),
            Token::EndTag(tag),
        ),
{
    let set = names(headings());
    set_h1_h2_h3_6();
    let d = b.implied_end_tags(Seq::empty()).expect_current(seq![tag.name]);
    let k = lemma_close_between(b, set, Seq::empty(), d, Scope::Default);
    lemma_keeps_after(b, d.pop_until(set), Token::EndTag(tag));
}

proof fn e_br(b: Builder, tag: Tag)
    requires
        body_ready(b),
    ensures
        ({
            let t = Token::EndTag(tag);
            after(b, b.unexpected(t).reconstruct().insert_void(bare("br")).frameset_not_ok(), t)
        }),
{
    lemma_names();
    let t = Token::EndTag(tag);
    let u = b.unexpected(t);
    lemma_keeps_self(b);
    lemma_flagged(b, b, u);
    lemma_k_reconstruct(u);
    let c = u.reconstruct();
    lemma_keeps_trans(b, u, c);
    lemma_k_void(c, bare("br"));
    let d = c.insert_void(bare("br"));
    lemma_keeps_trans(b, c, d);
    lemma_flagged(b, d, d.frameset_not_ok());
    lemma_keeps_after(b, d.frameset_not_ok(), t);
}

#[verifier::rlimit(60)]
proof fn e_form(b: Builder, tag: Tag)
    requires
        body_ready(b),
    ensures
        after(b, end_form(b, tag), Token::EndTag(tag)),
{
    hide(after);
    hide(heavies);
    hide(templates);
    let t = Token::EndTag(tag);
    lemma_only_error(b, t);
    lemma_keeps_self(b);
    if b.in_template_contents() {
        let set = names(seq!["form"]);
        set_form();
        if b.has(set, Scope::Default) {
            let k = lemma_close_element(b, set, Seq::empty(), Scope::Default);
            lemma_keeps_after(b, b.close_element(set, Seq::empty()), t);
        }
    } else {
        let c = Builder { form: Form::Null, ..b };
        assert(kinds(c) == kinds(b));
        lemma_with_form(b, b.unexpected(t), Form::Null, t);
        if let Form::Element(node) = b.form {
            if b.has_node(node) {
                assert(ready(c));
                lemma_close_form(c, node, t);
                lemma_formless(b, c, close_form(c, node), t);
            }
        }
    }
}

/// The end of the form `node`, which the form element pointer named.
spec fn close_form(c: Builder, node: nat) -> Builder {
    let d = c.implied_end_tags(Seq::empty());
    d.error_if(d.open.len() == 0 || d.open.last() != node, Kind::ElementNotClosed).close(node)
}

proof fn lemma_close_form(c: Builder, node: nat, t: Token)
    requires
        body_ready(c),
        plain(class_of(c.nodes, node)),
        node < c.nodes.at.len(),
        !(t is EndOfFile),
    ensures
        after(c, close_form(c, node), t),
        close_form(c, node).form == c.form,
{
    hide(after);
    hide(heavies);
    hide(templates);
    lemma_k_implied(c, Seq::empty());
    let d = c.implied_end_tags(Seq::empty());
    let e = d.error_if(d.open.len() == 0 || d.open.last() != node, Kind::ElementNotClosed);
    lemma_flagged(c, d, e);
    assert(kind(e.nodes, node) == kind(c.nodes, node));
    lemma_kind_class(c.nodes, e.nodes, node);
    lemma_close(e, node);
    lemma_keeps_trans(c, e, e.close(node));
    lemma_keeps_after(c, e.close(node), t);
}

proof fn lemma_formless(b: Builder, c: Builder, d: Builder, t: Token)
    requires
        after(c, d, t),
        c == (Builder { form: Form::Null, ..b }),
        d.form is Null,
    ensures
        after(b, d, t),
{
    assert(kinds(b) == kinds(c));
}

proof fn e_body(b: Builder, t: Token)
    requires
        body_ready(b),
        t is EndTag,
    ensures
        after(b, end_body(b, t), t),
        b.mode is InBody && class(t->EndTag_0.name) is Html ==> after(b, end_body(b, t).reprocess(t), t),
{
    let c = end_body(b, t);
    assert(kinds(c) == kinds(b));
    assert(kinds(c.reprocess(t)) == kinds(b));
}

proof fn e_other(b: Builder, tag: Tag)
    requires
        body_ready(b),
        !(class(tag.name) is Html),
        !(class(tag.name) is Template),
        class(tag.name) is Cell ==> !(b.mode is InCell),
    ensures
        after(b, any_other_end_tag(b, tag), Token::EndTag(tag)),
{
    lemma_any_other_end_tag(b, tag);
    lemma_keeps_after(b, any_other_end_tag(b, tag), Token::EndTag(tag));
}

proof fn e_formatting(b: Builder, tag: Tag)
    requires
        body_ready(b),
        class(tag.name) is Other,
    ensures
        after(b, adoption_agency(b, tag), Token::EndTag(tag)),
{
    lemma_adoption_agency(b, tag);
    lemma_keeps_after(b, adoption_agency(b, tag), Token::EndTag(tag));
}

/// The classes of the names in these lists.
proof fn end_classes(tag: Tag)
    ensures
        among(tag, seq!["address", "article", "aside", "blockquote", "button", "center", "details", "dialog", "dir", "div", "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup", "listing", "main", "menu", "nav", "ol", "pre", "search", "section", "select", "summary", "ul"]) ==> class(tag.name) is Other,
        among(tag, seq!["dd", "dt"]) ==> class(tag.name) is Implied,
        among(tag, seq!["a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong", "tt", "u"]) ==> class(tag.name) is Other,
        among(tag, seq!["applet", "marquee", "object"]) ==> class(tag.name) is Other,
        among(tag, headings()) ==> class(tag.name) is Other,
{
    let c = class(tag.name);
    set_address_article_aside_28();
    set_dd_dt();
    set_a_b_big_14();
    set_applet_marquee_object();
    set_h1_h2_h3_6();
}

/// An end tag. The modes that would lose their cell with it handle it themselves.
#[verifier::rlimit(60)]
pub proof fn lemma_end_tag(b: Builder, tag: Tag)
    requires
        body_ready(b),
        class(tag.name) is Html ==> b.mode is InBody,
        class(tag.name) is Cell ==> !(b.mode is InCell),
    ensures
        after(b, end_tag(b, tag), Token::EndTag(tag)),
{
    hide(among);
    hide(after);
    hide(ready);
    hide(in_head);
    hide(end_body);
    hide(end_form);
    hide(adoption_agency);
    hide(any_other_end_tag);
    hide(Builder::close_element);
    hide(Builder::clear_formatting);
    hide(Builder::has_from);
    hide(Builder::reconstruct);
    hide(Builder::insert);
    hide(Builder::insert_void);
    hide(Builder::insert_bare);
    hide(Builder::close_p);
    hide(Builder::pop_while);
    hide(Builder::pop_until);
    hide(Builder::last_open);
    hide(html_in);
    hide(special);
    hide(names);
    lemma_names();
    class_is();
    end_classes(tag);
    let t = Token::EndTag(tag);
    let same = seq![tag.name];
    lemma_only_error(b, t);
    if tag.name == str("template") {
        reveal(in_head);
        lemma_end_template(b, tag);
    } else if tag.name == str("body") || tag.name == str("html") {
        e_body(b, t);
    } else if among(
        tag,
        seq![
            "address", "article", "aside", "blockquote", "button", "center", "details", "dialog",
            "dir", "div", "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup",
            "listing", "main", "menu", "nav", "ol", "pre", "search", "section", "select", "summary",
            "ul",
        ],
    ) {
        if b.has(same, Scope::Default) {
            e_block(b, tag, Scope::Default);
        }
    } else if tag.name == str("form") {
        e_form(b, tag);
    } else if tag.name == str("p") {
        e_p(b, tag);
    } else if tag.name == str("li") {
        if b.has(same, Scope::ListItem) {
            e_block(b, tag, Scope::ListItem);
        }
    } else if among(tag, seq!["dd", "dt"]) {
        if b.has(same, Scope::Default) {
            e_block(b, tag, Scope::Default);
        }
    } else if among(tag, headings()) {
        if b.has(names(headings()), Scope::Default) {
            e_heading(b, tag);
        }
    } else if among(
        tag,
        seq![
            "a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong",
            "tt", "u",
        ],
    ) {
        e_formatting(b, tag);
    } else if among(tag, seq!["applet", "marquee", "object"]) {
        if b.has(same, Scope::Default) {
            e_block(b, tag, Scope::Default);
        }
    } else if tag.name == str("br") {
        e_br(b, tag);
    } else {
        e_other(b, tag);
    }
}

/// A character.
pub proof fn lemma_k_character(b: Builder, c: u32)
    requires
        fine(b),
    ensures
        keeps(b, b.reconstruct().insert_character(c)),
        keeps(b, b.reconstruct().insert_character(c).frameset_not_ok()),
{
    lemma_k_reconstruct(b);
    let d = b.reconstruct();
    lemma_insert_character(d, c);
    let e = d.insert_character(c);
    lemma_keeps_trans(b, d, e);
    lemma_flagged(b, e, e.frameset_not_ok());
}

/// What the "in body" insertion mode does with characters, also while table text is pending.
pub proof fn lemma_body_character(b: Builder, c: u32)
    requires
        fine(b),
    ensures
        keeps(b, in_body(b, Token::Character(c))),
{
    hide(start_tag);
    hide(end_tag);
    hide(keeps);
    hide(calm);
    hide(core);
    hide(kinds);
    hide(Builder::insert_character);
    hide(Builder::reconstruct);
    lemma_keeps_self(b);
    lemma_flagged(b, b, b.unexpected(Token::Character(c)));
    lemma_k_character(b, c);
}

proof fn lemma_body_end(b: Builder)
    requires
        body_ready(b),
    ensures
        after(b, in_body(b, Token::EndOfFile), Token::EndOfFile),
{
    hide(start_tag);
    hide(end_tag);
    hide(Builder::close_template);
    hide(Builder::last_open);
    let t = Token::EndOfFile;
    lemma_end_of_file_in_template(b);
    let c = b.error_if(b.other_open(b.open.len(), may_stay_open()), Kind::ElementNotClosed).stop();
    assert(kinds(c) == kinds(b));
}

/// The "in body" insertion mode.
pub proof fn lemma_in_body(b: Builder, t: Token)
    requires
        body_ready(b),
        t matches Token::EndTag(tag) ==> {
            &&& class(tag.name) is Html ==> b.mode is InBody
            &&& class(tag.name) is Cell ==> !(b.mode is InCell)
        },
    ensures
        after(b, in_body(b, t), t),
{
    hide(start_tag);
    hide(end_tag);
    hide(after);
    hide(Builder::insert_character);
    hide(Builder::reconstruct);
    hide(Builder::insert_misc_here);
    hide(Builder::close_template);
    hide(Builder::last_open);
    hide(Builder::other_open);
    match t {
        Token::Character(c) => {
            lemma_body_character(b, c);
            lemma_keeps_after(b, in_body(b, t), t);
        },
        Token::Comment(_) => lemma_misc_after(b, t),
        Token::ProcessingInstruction { .. } => lemma_misc_after(b, t),
        Token::Doctype(_) => lemma_only_error(b, t),
        Token::StartTag(tag) => lemma_start_tag(b, tag),
        Token::EndTag(tag) => lemma_end_tag(b, tag),
        Token::EndOfFile => lemma_body_end(b),
    }
}

} // verus!
