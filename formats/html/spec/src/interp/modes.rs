//! What every insertion mode does with a token: everything that [`super::stack`] says still holds after
//! it, and if the token is to be processed again, that is a step closer to the end ([`after`]). This file
//! has what the modes share; the modes are in [`super::in_head`], [`super::in_body`] and
//! [`super::in_table`].

#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::interp::stack::*;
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

/// The head element pointer points to a `head` element.
pub open spec fn head_ok(b: Builder) -> bool {
    b.head matches Some(h) ==> class_of(b.nodes, h) is Head
}

/// The form element pointer points to an ordinary element of the tree, if to any.
pub open spec fn form_ok(b: Builder) -> bool {
    b.form matches Form::Element(f) ==> f < b.nodes.at.len() && plain(class_of(b.nodes, f))
}

/// What holds before the tree builder processes a token.
pub open spec fn ready(b: Builder) -> bool {
    &&& good(b)
    &&& mode_fits(b)
    &&& head_ok(b)
    &&& form_ok(b)
    &&& b.again is None
}

// How close to the end the processing of a token is.

pub open spec fn start_of(t: Token, c: Class) -> bool {
    t is StartTag && class(t->StartTag_0.name) == c
}

pub open spec fn start_named(t: Token, name: &'static str) -> bool {
    t is StartTag && t->StartTag_0.name == str(name)
}

/// How many times modes can still hand on the token `t`, with 100 for each element that they can open
/// on the way. Closing an element makes up for that.
pub open spec fn rank_of(m: Mode, t: Token) -> int {
    let table = start_of(t, Class::Table);
    let cell = start_of(t, Class::Cell);
    match m {
        Mode::Initial => 208,
        Mode::BeforeHtml => 207,
        Mode::BeforeHead => 105,
        Mode::InHead => 4,
        Mode::InHeadNoscript => 0,
        Mode::AfterHead => 103,
        Mode::InBody => 2,
        Mode::Text => 0,
        Mode::InTableText => 0,
        Mode::InTable => if table {
            20
        } else if cell {
            210
        } else {
            110
        },
        Mode::InCaption => if table {
            2
        } else {
            120
        },
        Mode::InColumnGroup => if table || start_named(t, "col") {
            2
        } else {
            120
        },
        Mode::InTableBody => if table {
            20
        } else if cell {
            103
        } else if start_named(t, "tr") {
            2
        } else {
            12
        },
        Mode::InRow => if table {
            20
        } else {
            2
        },
        Mode::InCell => 0,
        Mode::InTemplate => if table {
            10
        } else {
            300
        },
        Mode::AfterBody => if t is EndTag && class(t->EndTag_0.name) is Html {
            1
        } else {
            3
        },
        Mode::InFrameset => 0,
        Mode::AfterFrameset => 0,
        Mode::AfterAfterBody => 4,
        Mode::AfterAfterFrameset => 0,
    }
}

pub open spec fn weight(b: Builder, t: Token) -> int {
    100 * b.open.len() + rank_of(b.mode, t)
}

/// `image` becomes `img`, once.
pub open spec fn image(t: Token) -> int {
    if start_named(t, "image") {
        1
    } else {
        0
    }
}

/// The mode ends with this token, and gives it to the mode before.
pub open spec fn ending(b: Builder, t: Token) -> int {
    if (b.mode is Text || b.mode is InTableText) && !(t is Character) {
        1
    } else {
        0
    }
}

/// `c` with the token `u` is closer to the end than `b` with `t`.
pub open spec fn closer(c: Builder, u: Token, b: Builder, t: Token) -> bool {
    image(u) < image(t) || (image(u) == image(t) && (ending(c, u) < ending(b, t) || (ending(c, u) == ending(
        b,
        t,
    ) && (templates(kinds(c)) < templates(kinds(b)) || (templates(kinds(c)) == templates(kinds(b))
        && weight(c, u) < weight(b, t))))))
}

/// The states in which the tokenizer reads the text of an element.
pub open spec fn text_state(s: State) -> bool {
    s is Rcdata || s is Rawtext || s is ScriptData
}

/// The tree builder leaves the tokenizer alone, except that a start tag can switch it.
pub open spec fn switched(b: Builder, c: Builder, t: Token) -> bool {
    c.tokenizer == b.tokenizer || {
        &&& t is StartTag
        &&& c.tokenizer == b.tokenizer.switch(c.tokenizer.state)
        &&& text_state(c.tokenizer.state) || c.tokenizer.state is Plaintext
    }
}

/// What holds of `c`, which is `b` after it processed the token `t`.
pub open spec fn after(b: Builder, c: Builder, t: Token) -> bool {
    &&& good(c)
    &&& mode_fits(c)
    &&& grows(b.nodes, c.nodes)
    &&& c.head == b.head || head_ok(c)
    &&& c.form == b.form || form_ok(c)
    &&& c.context == b.context
    &&& switched(b, c, t)
    &&& c.mode is Text && !(b.mode is Text) ==> t is StartTag && c.again is None && text_state(
        c.tokenizer.state,
    )
    &&& match c.again {
        None => t is EndOfFile ==> c.stopped,
        Some(u) => (u == t || (t is StartTag && u is StartTag)) && closer(c, u, b, t),
    }
}

/// `after` needs only what it names of `b` and `c`.
pub proof fn lemma_after_same(b: Builder, c: Builder, b2: Builder, c2: Builder, t: Token)
    requires
        after(b, c, t),
        b2 == (Builder { foster_parenting: b2.foster_parenting, errors: b2.errors, ..b }),
        c2 == (Builder { foster_parenting: c2.foster_parenting, errors: c2.errors, ..c }),
    ensures
        after(b2, c2, t),
{
    assert(kinds(b2) == kinds(b));
    assert(kinds(c2) == kinds(c));
}

/// The modes whose stack has an `html` element and no loose end.
pub open spec fn settled_mode(m: Mode) -> bool {
    !(m is Initial || m is BeforeHtml || m is Text || m is InTableText)
}

pub proof fn lemma_root(m: Mode, s: Seq<Class>, head: Option<nat>)
    requires
        fit(m, s, head),
        settled_mode(m),
    ensures
        s.len() > 0,
        s[0] is Html,
{
    if m is InHeadNoscript {
        assert(s.drop_last()[0] == s[0]);
    }
}

pub proof fn lemma_ready_root(b: Builder)
    requires
        mode_fits(b),
        !(b.mode is Initial),
        !(b.mode is BeforeHtml),
    ensures
        b.open.len() > 0,
        kinds(b)[0] is Html,
        b.mode is Text ==> b.open.len() > 1,
{
    let s = kinds(b);
    if b.mode is Text {
        lemma_root(b.original_mode, s.drop_last(), b.head);
        assert(s.drop_last()[0] == s[0]);
    } else if !(b.mode is InTableText) {
        lemma_root(b.mode, s, b.head);
    }
}

/// Nothing changes on the stack.
pub proof fn lemma_same_stack(b: Builder, c: Builder, t: Token)
    requires
        ready(b),
        good(c),
        rest(b, c),
        c.open == b.open,
        kinds(c) == kinds(b),
        grows(b.nodes, c.nodes),
        !(t is EndOfFile),
    ensures
        after(b, c, t),
{
    if b.mode is Text {
        assert(b.nodes.element(b.open.last()) is Some);
        assert(kind(c.nodes, b.open.last()) == kind(b.nodes, b.open.last()));
    }
}

/// The modes for which the stack is only calm, or which need something that ordinary elements do not
/// change.
pub open spec fn calm_mode(m: Mode) -> bool {
    settled_mode(m) && !(m is InHead || m is InHeadNoscript)
}

/// `c` comes after `b` in an ordinary mode, and still has what the mode needs.
pub open spec fn suits(b: Builder, c: Builder) -> bool {
    stays(b, c) && (b.mode is InCell && cell(kinds(b)) ==> cell(kinds(c)))
}

/// An ordinary change keeps what such a mode needs.
pub proof fn lemma_refit(b: Builder, c: Builder)
    requires
        ready(b),
        suits(b, c),
        calm_mode(b.mode) || b.mode is InTableText,
    ensures
        mode_fits(c),
        ready(c),
{
    lemma_no_template(kinds(b));
    lemma_no_template(kinds(c));
    if let Some(h) = b.head {
        assert(b.nodes.element(h) is Some);
        assert(kind(c.nodes, h) == kind(b.nodes, h));
        lemma_kind_class(b.nodes, c.nodes, h);
    }
    if let Form::Element(f) = b.form {
        assert(kind(c.nodes, f) == kind(b.nodes, f));
        lemma_kind_class(b.nodes, c.nodes, f);
    }
}

pub proof fn lemma_keeps_after(b: Builder, c: Builder, t: Token)
    requires
        ready(b),
        suits(b, c),
        calm_mode(b.mode) || b.mode is InTableText,
        !(t is EndOfFile),
    ensures
        after(b, c, t),
{
    lemma_refit(b, c);
}

/// An ordinary change and then a mode's step, which does not hand on the token.
pub proof fn lemma_then(b: Builder, c: Builder, d: Builder, t: Token)
    requires
        ready(b),
        stays(b, c),
        after(c, d, t),
        d.again is None,
    ensures
        after(b, d, t),
{
    lemma_grows_trans(b.nodes, c.nodes, d.nodes);
}

/// What `reset_from` goes past.
spec fn passed(b: Builder, n: nat) -> bool {
    forall|i: int|
        n <= i < b.open.len() ==> kinds(b)[i] is Other || kinds(b)[i] is Implied || #[trigger] kinds(b)[i] is Noscript
}

/// The class of the node that `reset_from` looks at.
spec fn reset_class(b: Builder, n: nat) -> Class {
    let node = if n == 1 && b.context is Some {
        b.context
    } else {
        b.nodes.element(b.open[n - 1])
    };
    match node {
        Some(e) if e.namespace == Namespace::Html => class(e.name),
        _ => Class::Other,
    }
}

/// What `reset_from` does at one node, by its class.
proof fn lemma_reset_step(b: Builder, n: nat) -> (k: Class)
    requires
        1 <= n <= b.open.len(),
        b.nodes.element(b.open[n - 1]) is Some,
    ensures
        k == reset_class(b, n),
        ({
            let c = b.reset_from(n);
            let last = n == 1;
            match k {
                Class::Template => b.template_modes.len() > 0 ==> c == b.switch(b.template_modes.last()),
                Class::Html => c == b.switch(
                    if b.head is None {
                        Mode::BeforeHead
                    } else {
                        Mode::AfterHead
                    },
                ),
                Class::Frameset => c == b.switch(Mode::InFrameset),
                Class::Table => c == b.switch(Mode::InTable),
                Class::Head if !last => c == b.switch(Mode::InHead),
                Class::Cell if !last => c == b.switch(Mode::InCell),
                _ => {
                    ||| c == b.switch(c.mode) && (c.mode is InRow || c.mode is InTableBody
                        || c.mode is InCaption || c.mode is InColumnGroup || c.mode is InBody)
                    ||| !last && c == b.reset_from((n - 1) as nat)
                },
            }
        }),
{
    class_is();
    lemma_names();
    set_td_th();
    set_tr();
    set_tbody_thead_tfoot();
    set_caption();
    set_colgroup();
    set_table();
    set_template();
    set_head();
    set_body();
    set_frameset();
    set_html();
    reset_class(b, n)
}

proof fn lemma_reset_from(b: Builder, n: nat)
    requires
        core(b),
        base(kinds(b)),
        1 <= n <= b.open.len(),
        passed(b, n),
        b.head is None ==> elsewhere(b) || b.open.len() == 1,
    ensures
        ({
            let c = b.reset_from(n);
            &&& good(c)
            &&& mode_fits(c)
            &&& c == Builder { mode: c.mode, ..b }
            &&& settled_mode(c.mode)
            &&& !(c.mode is InHeadNoscript)
        }),
    decreases n,
{
    let s = kinds(b);
    let last = n == 1;
    assert(b.nodes.element(b.open[n - 1]) is Some);
    let k = lemma_reset_step(b, n);
    let c = b.reset_from(n);
    assert(!(b.context is Some && last) ==> s[n - 1] == class_of(b.nodes, b.open[n - 1]));
    assert(calm(s) || s[n - 1] is Head);
    assert(s[n - 1] is Head ==> n == b.open.len()) by {
        if s[n - 1] is Head && n < b.open.len() {
            assert(head_then(s, n - 1));
            assert(plain(s[n as int]));
        }
    }
    if (k is Template) {
        if last && b.context is Some {
            assert(in_template_context(b)) by {
                class_is();
                set_template();
            }
        } else {
            lemma_templates_prefix(s, 0);
            assert(b.template_modes.len() > 0);
        }
        let m = b.template_modes.last();
        assert(b.template_modes[b.template_modes.len() - 1] == m);
        assert(template_mode(m));
    } else if k is Html {
        if !last {
            assert(s[n - 1] is Html);
            assert(false);
        }
        assert(no_template(s)) by {
            assert forall|i: int| 0 <= i < s.len() implies !(#[trigger] s[i] is Template) by {
                if i > 0 {
                    assert(plain(s[i]));
                }
            }
        }
    } else if k is Frameset {
        assert(no_template(s)) by {
            assert forall|i: int| 0 <= i < s.len() implies !(#[trigger] s[i] is Template) by {
                if i >= n {
                    assert(plain(s[i]));
                } else if last {
                } else {
                    assert(s[n - 1] is Frameset);
                }
            }
        }
    } else if k is Cell && !last {
        assert(cell_at(s, n - 1)) by {
            assert forall|j: int| n - 1 < j < s.len() implies !ends_table_scope(#[trigger] s[j]) by {
                assert(plain(s[j]));
            }
        }
    } else if !last && !(k is Head) && !(k is Table) && c == b.reset_from((n - 1) as nat) {
        assert(plain(k));
        lemma_reset_from(b, (n - 1) as nat);
    }
}

/// "Reset the insertion mode appropriately" finds a mode that the stack fits.
pub proof fn lemma_reset(b: Builder)
    requires
        core(b),
        base(kinds(b)),
        b.head is None ==> elsewhere(b) || b.open.len() == 1,
    ensures
        ({
            let c = b.reset_mode();
            &&& good(c)
            &&& mode_fits(c)
            &&& c == Builder { mode: c.mode, ..b }
            &&& settled_mode(c.mode)
            &&& !(c.mode is InHeadNoscript)
        }),
{
    lemma_reset_from(b, b.open.len());
}

} // verus!
