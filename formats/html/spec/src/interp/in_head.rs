//! The insertion modes before the body, templates, and the "text" insertion mode ([`crate::head`],
//! [`crate::template`]): each does what [`super::modes`] says.

#[cfg(verus_only)]
use crate::body::*;
#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::chars::whitespace;
#[cfg(verus_only)]
use crate::foreign_names::adjusted;
#[cfg(verus_only)]
use crate::head::*;
#[cfg(verus_only)]
use crate::interp::copies::*;
#[cfg(verus_only)]
use crate::interp::modes::*;
#[cfg(verus_only)]
use crate::interp::stack::*;
#[cfg(verus_only)]
use crate::interp::tags::*;
#[cfg(verus_only)]
use crate::patch::{end_patch, marker_end, patch_scope, prepare_patch};
#[cfg(verus_only)]
use crate::quirks::*;
#[cfg(verus_only)]
use crate::template::*;
#[cfg(verus_only)]
use crate::tokenizer::*;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

// What several modes do.

/// Opens an element with text in it.
pub proof fn lemma_text_element(b: Builder, tag: Tag, s: State)
    requires
        ready(b),
        settled_mode(b.mode),
        !(b.mode is BeforeHead),
        plain(class(tag.name)),
        text_state(s),
    ensures
        after(b, b.insert_text_element(tag, s), Token::StartTag(tag)),
{
    lemma_ready_root(b);
    let a = adjusted(Namespace::Html, tag.attributes);
    lemma_insert(b, Namespace::Html, tag.name, a);
    let c = b.insert_html(tag);
    let d = b.insert_text_element(tag, s);
    assert(kinds(d) == kinds(c));
    assert(kinds(c).drop_last() =~= kinds(b));
    assert(c.open.last() == b.nodes.at.len());
}

/// Inserts an element and closes it at once.
pub proof fn lemma_void(b: Builder, tag: Tag)
    requires
        good(b),
        b.open.len() > 0,
        kinds(b)[0] is Html,
        plain(class(tag.name)),
    ensures
        ({
            let c = b.insert_void(tag);
            &&& rest(b, c)
            &&& good(c)
            &&& c.open == b.open
            &&& kinds(c) == kinds(b)
            &&& grows(b.nodes, c.nodes)
        }),
{
    let a = adjusted(Namespace::Html, tag.attributes);
    lemma_insert_pop(b, Namespace::Html, tag.name, a);
    let c = b.insert_html(tag).pop();
    assert(kinds(b.insert_void(tag)) == kinds(c));
}

pub proof fn lemma_void_after(b: Builder, tag: Tag)
    requires
        ready(b),
        settled_mode(b.mode),
        plain(class(tag.name)),
    ensures
        after(b, b.insert_void(tag), Token::StartTag(tag)),
{
    lemma_ready_root(b);
    lemma_void(b, tag);
    lemma_same_stack(b, b.insert_void(tag), Token::StartTag(tag));
}

/// Adding attributes changes no element that the proofs look at.
pub proof fn lemma_attributes(b: Builder, id: nat, tag: Tag)
    requires
        good(b),
    ensures
        ({
            let c = add_attributes(b, id, tag);
            &&& c == Builder { nodes: c.nodes, ..b }
            &&& good(c)
            &&& kinds(c) == kinds(b)
            &&& grows(b.nodes, c.nodes)
        }),
{
    let a = adjusted(Namespace::Html, tag.attributes);
    lemma_add_attributes(b.nodes, id, a, a.len());
    lemma_moved(b, add_attributes(b, id, tag));
}

/// A start tag whose tag name is "html".
pub proof fn lemma_start_html(b: Builder, tag: Tag)
    requires
        ready(b),
        settled_mode(b.mode),
    ensures
        after(b, start_html(b, tag), Token::StartTag(tag)),
{
    let t = Token::StartTag(tag);
    let c = b.unexpected(t);
    lemma_ready_root(b);
    assert(kinds(c) == kinds(b));
    lemma_attributes(c, b.open[0], tag);
    lemma_same_stack(b, start_html(b, tag), t);
}

/// An error, and nothing else.
pub proof fn lemma_only_error(b: Builder, t: Token)
    requires
        ready(b),
        !(t is EndOfFile),
    ensures
        after(b, b.unexpected(t), t),
{
    assert(kinds(b.unexpected(t)) == kinds(b));
    lemma_same_stack(b, b.unexpected(t), t);
}

/// Nothing at all.
pub proof fn lemma_ignored(b: Builder, t: Token)
    requires
        ready(b),
        !(t is EndOfFile),
    ensures
        after(b, b, t),
{
    lemma_same_stack(b, b, t);
}

pub proof fn lemma_misc_after(b: Builder, t: Token)
    requires
        ready(b),
        misc(t),
        !(b.mode is Initial),
        !(b.mode is BeforeHtml),
    ensures
        after(b, b.insert_misc_here(t), t),
{
    lemma_ready_root(b);
    lemma_insert_misc_here(b, t);
    lemma_same_stack(b, b.insert_misc_here(t), t);
}

pub proof fn lemma_misc_in_document(b: Builder, t: Token)
    requires
        ready(b),
        misc(t),
    ensures
        after(b, b.insert_misc_in_document(t), t),
{
    lemma_insert_misc(b, t, Some(Location { parent: 0, before: None }));
    lemma_same_stack(b, b.insert_misc_in_document(t), t);
}

pub proof fn lemma_character_after(b: Builder, c: u32)
    requires
        ready(b),
        !(b.mode is Initial),
        !(b.mode is BeforeHtml),
    ensures
        after(b, b.insert_character(c), Token::Character(c)),
{
    lemma_ready_root(b);
    lemma_insert_character(b, c);
    lemma_same_stack(b, b.insert_character(c), Token::Character(c));
}

// Templates.

/// A start tag whose tag name is "template".
pub proof fn lemma_start_template(b: Builder, tag: Tag)
    requires
        good(b),
        base(kinds(b)),
        b.head is Some || elsewhere(b),
        tag.name == str("template"),
    ensures
        ({
            let c = start_template(b, tag);
            &&& good(c)
            &&& c.mode is InTemplate || c.mode is InBody
            &&& c.open == b.open.push(b.nodes.at.len())
            &&& kinds(c) == kinds(b).push(Class::Template)
            &&& grows(b.nodes, c.nodes)
            &&& c.head == b.head
            &&& c.form == b.form
            &&& c.context == b.context
            &&& c.tokenizer == b.tokenizer
            &&& c.again == b.again
        }),
{
    lemma_names();
    let d = b.insert_marker().frameset_not_ok().switch(Mode::InTemplate).push_template_mode(
        Mode::InTemplate,
    );
    assert(kinds(d) == kinds(b));
    assert forall|i: int| 0 <= i < d.template_modes.len() implies template_mode(
        #[trigger] d.template_modes[i],
    ) by {
        if i < b.template_modes.len() {
            assert(d.template_modes[i] == b.template_modes[i]);
        }
    }
    assert(good(d));
    lemma_insert(d, Namespace::Html, tag.name, adjusted(Namespace::Html, tag.attributes));
    assert(kinds(d.insert_html(tag)) == kinds(b).push(Class::Template));
    if let (Some(name), Some(l)) = (token_value(tag, "for"), d.place()) {
        let id = d.nodes.at.len();
        let c = d.create_html(tag);
        assert(good(d));
        lemma_create_element(d, Namespace::Html, tag.name, adjusted(Namespace::Html, tag.attributes));
        if let Some(p) = prepare_patch(c, id, patch_scope(c, l.parent), name) {
            lemma_prepare_patch(c, id, patch_scope(c, l.parent), name);
            assert(kind(p.nodes, id) == kind(c.nodes, id));
            lemma_kind_class(c.nodes, p.nodes, id);
            lemma_push(p, id);
            lemma_grows_trans(b.nodes, c.nodes, p.nodes);
            assert(p.push(id).open == b.open.push(id));
        }
    }
}

/// What a patch does before its contents are parsed.
pub proof fn lemma_prepare_patch(b: Builder, template: nat, scope: nat, name: Seq<u32>)
    requires
        good(b),
        b.template_modes.len() > 0,
        b.mode is InTemplate,
    ensures
        prepare_patch(b, template, scope, name) matches Some(c) ==> {
            &&& good(c)
            &&& c == Builder {
                nodes: c.nodes,
                selects: c.selects,
                patches: c.patches,
                mode: c.mode,
                template_modes: c.template_modes,
                ..b
            }
            &&& c.mode is InTemplate || c.mode is InBody
            &&& c.template_modes.len() == b.template_modes.len()
            &&& kinds(c) == kinds(b)
            &&& moves(b.nodes, c.nodes)
            &&& c.nodes.at.len() == b.nodes.at.len()
        },
{
    if let Some(c) = prepare_patch(b, template, scope, name) {
        let start = b.nodes.first_marker(b.nodes.children(scope), b.nodes.at.len(), name)->Some_0;
        let p = b.nodes.parent(start)->Some_0;
        let end = marker_end(b.nodes, start);
        let s = b.nodes.children(p);
        let i = position(s, s.len(), start) + 1;
        let j = match end {
            Some(end) => position(s, s.len(), end),
            None => s.len(),
        };
        lemma_remove_between(b.nodes, p, i, j);
        if i <= j {
            lemma_children_removed(b, p, i, (j - i) as nat);
        }
        let d = Builder { nodes: c.nodes, selects: c.selects, ..b };
        lemma_moves_copies(b.nodes, c.nodes);
        lemma_quiet(b, d);
        assert(kinds(c) == kinds(d));
        let n = b.template_modes.len();
        assert forall|i: int| 0 <= i < n implies template_mode(#[trigger] c.template_modes[i]) by {
            if i < n - 1 {
                assert(c.template_modes[i] == b.template_modes[i]);
            }
        }
    }
}

/// Where the last template is on the stack.
proof fn lemma_find_template(b: Builder) -> (k: int)
    requires
        b.has_template(),
        b.open.len() > 0,
        kinds(b)[0] is Html,
    ensures
        0 < k < b.open.len(),
        kinds(b)[k] is Template,
        b.nodes.is_html(b.open[k], names(seq!["template"])),
        forall|j: int|
            k < j < b.open.len() ==> !b.nodes.is_html(#[trigger] b.open[j], names(seq!["template"])),
{
    let set = names(seq!["template"]);
    lemma_last_open(b, b.open.len(), set);
    let k = b.last_open(b.open.len(), set)->Some_0 as int;
    lemma_is_template(b.nodes, b.open[k]);
    assert(kinds(b)[k] == class_of(b.nodes, b.open[k]));
    k
}

/// The steps that close a template.
pub proof fn lemma_close_template(b: Builder)
    requires
        good(b),
        base(kinds(b)),
        b.has_template(),
        b.head is Some || elsewhere(b),
    ensures
        ({
            let c = b.close_template();
            &&& good(c)
            &&& mode_fits(c)
            &&& settled_mode(c.mode)
            &&& c == Builder {
                open: c.open,
                formatting: c.formatting,
                template_modes: c.template_modes,
                mode: c.mode,
                nodes: c.nodes,
                selects: c.selects,
                ..b
            }
            &&& grows(b.nodes, c.nodes)
            &&& templates(kinds(c)) < templates(kinds(b))
            &&& heavies(kinds(c)) < heavies(kinds(b))
        }),
{
    let set = names(seq!["template"]);
    let k = lemma_find_template(b);
    lemma_pop_until(b, set, k);
    let c = b.pop_until(set);
    lemma_cut(b, c, k);
    let s = kinds(b);
    lemma_templates_prefix(s, k);
    lemma_clear_formatting(c);
    let d = c.clear_formatting();
    let e = d.pop_template_mode();
    assert(kinds(d) == kinds(c));
    assert(kinds(e) == kinds(c));
    assert forall|i: int| 0 <= i < e.template_modes.len() implies template_mode(
        #[trigger] e.template_modes[i],
    ) by {
        assert(e.template_modes[i] == b.template_modes[i]);
    }
    assert(core(e));
    let p = s.subrange(0, k);
    assert forall|i: int| 0 <= i < p.len() - 1 implies #[trigger] head_then(p, i) by {
        assert(head_then(s, i));
    }
    assert(base(p));
    lemma_reset(e);
    assert(kinds(e.reset_mode()) == kinds(e));
}

/// An end tag whose tag name is "template".
pub proof fn lemma_end_template(b: Builder, tag: Tag)
    requires
        ready(b),
        settled_mode(b.mode),
    ensures
        after(b, end_template(b, tag), Token::EndTag(tag)),
        end_template(b, tag).again is None,
{
    let t = Token::EndTag(tag);
    lemma_ready_root(b);
    lemma_only_error(b, t);
    if b.has_template() {
        let k = lemma_find_template(b);
        assert(calm(kinds(b))) by {
            let s = kinds(b);
            lemma_no_template(s);
            if b.mode is InHead {
                assert(s[k] is Template && s[s.len() - 1] is Head);
            } else if b.mode is InHeadNoscript {
                let p = s.drop_last();
                assert(p[k] is Template && p[p.len() - 1] is Head);
            }
        }
        let all = thoroughly_implied();
        let i = lemma_pop_while(b, all, Seq::empty());
        set_caption_colgroup_dd_18();
        let c = b.pop_while(all, Seq::empty());
        assert forall|j: int| i <= j < b.open.len() implies plain(#[trigger] kinds(b)[j])
            || kinds(b)[j] is Cell by {
            assert(b.nodes.is_html(b.open[j], all));
        }
        lemma_cut_calm(b, c, i);
        let d = c.expect_current(names(seq!["template"]));
        assert(kinds(d) == kinds(c));
        assert(k < i);
        lemma_last_open(d, d.open.len(), names(seq!["template"]));
        assert(d.open[k] == b.open[k]);
        lemma_same_html(b.nodes, d.nodes, b.open[k]);
        assert(d.has_template());
        lemma_end_patch(d);
        let e = end_patch(d);
        lemma_last_open(e, e.open.len(), names(seq!["template"]));
        lemma_is_template(e.nodes, e.open[k]);
        lemma_is_template(d.nodes, d.open[k]);
        assert(kinds(e)[k] == class_of(e.nodes, e.open[k]));
        assert(kinds(d)[k] == class_of(d.nodes, d.open[k]));
        lemma_close_template(e);
        lemma_grows_trans(b.nodes, d.nodes, e.nodes);
        lemma_grows_trans(b.nodes, e.nodes, e.close_template().nodes);
    }
}

/// Removing the markers only moves nodes about.
proof fn lemma_end_patch(b: Builder)
    requires
        good(b),
    ensures
        ({
            let c = end_patch(b);
            &&& good(c)
            &&& c == Builder { nodes: c.nodes, patches: c.patches, ..b }
            &&& kinds(c) == kinds(b)
            &&& moves(b.nodes, c.nodes)
        }),
{
    let c = end_patch(b);
    if let Some(i) = b.last_open(b.open.len(), names(seq!["template"])) {
        if let Some(p) = b.patch(b.open[i as int]) {
            let n = b.nodes.remove(p.start);
            lemma_remove_node(b.nodes, p.start);
            if let Some(end) = p.end {
                lemma_remove_node(n, end);
                lemma_moves_trans(b.nodes, n, n.remove(end));
            }
        }
    }
    let d = Builder { nodes: c.nodes, ..b };
    lemma_moved(b, d);
    assert(kinds(c) == kinds(d));
}

/// The end of the file, with templates open.
pub proof fn lemma_end_of_file_in_template(b: Builder)
    requires
        ready(b),
        calm_mode(b.mode),
        b.head is Some || elsewhere(b) || !b.has_template(),
    ensures
        after(b, end_of_file_in_template(b), Token::EndOfFile),
{
    let t = Token::EndOfFile;
    lemma_ready_root(b);
    if b.has_template() {
        let c = b.unexpected(t);
        assert(kinds(c) == kinds(b));
        lemma_last_open(c, c.open.len(), names(seq!["template"]));
        lemma_last_open(b, b.open.len(), names(seq!["template"]));
        assert(c.has_template());
        lemma_close_template(c);
        let d = c.close_template();
        assert(kinds(d.reprocess(t)) == kinds(d));
    } else {
        assert(kinds(b.stop()) == kinds(b));
    }
}

/// The start tags that the "in head" insertion mode handles for others.
pub open spec fn head_start(tag: Tag) -> bool {
    among(tag, head_elements())
}

/// A start tag that belongs in the head, in any mode but "after head".
pub proof fn lemma_head_element(b: Builder, tag: Tag)
    requires
        ready(b),
        settled_mode(b.mode),
        !(b.mode is BeforeHead),
        head_start(tag),
        tag.name == str("template") ==> !(b.mode is InHeadNoscript),
    ensures
        after(b, in_head(b, Token::StartTag(tag)), Token::StartTag(tag)),
{
    hide(start_template);
    hide(after);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    lemma_names();
    class_is();
    set_base_basefont_bgsound_10();
    set_base_basefont_bgsound_5();
    set_noframes_style();
    let t = Token::StartTag(tag);
    assert(!(class(tag.name) is Html));
    if class(tag.name) is Template {
        lemma_template_after(b, tag);
    } else if among(tag, seq!["base", "basefont", "bgsound", "link", "meta"]) {
        lemma_void_after(b, tag);
    } else if tag.name == str("title") {
        lemma_text_element(b, tag, State::Rcdata);
    } else if among(tag, seq!["noframes", "style"]) {
        lemma_text_element(b, tag, State::Rawtext);
    } else {
        lemma_text_element(b, tag, State::ScriptData);
    }
}

proof fn lemma_template_after(b: Builder, tag: Tag)
    requires
        ready(b),
        settled_mode(b.mode),
        !(b.mode is BeforeHead),
        !(b.mode is InHeadNoscript),
        tag.name == str("template"),
    ensures
        after(b, start_template(b, tag), Token::StartTag(tag)),
{
    lemma_start_template(b, tag);
    lemma_push_any(kinds(b), Class::Template);
}

// The modes.

/// Pops the current node, which is a `head` or `noscript` element.
proof fn lemma_pop_the(b: Builder, name: &'static str)
    requires
        good(b),
        b.open.len() > 0,
        kinds(b).last() is Head && name == "head" || kinds(b).last() is Noscript && name == "noscript",
    ensures
        ({
            let c = b.pop_the(name);
            &&& c == Builder { open: c.open, nodes: c.nodes, selects: c.selects, ..b }
            &&& grows(b.nodes, c.nodes)
            &&& c.open.len() == b.open.len() - 1
            &&& good(c)
            &&& kinds(c) == kinds(b).drop_last()
            &&& templates(kinds(c)) <= templates(kinds(b))
            &&& heavies(kinds(c)) <= heavies(kinds(b))
        }),
{
    class_is();
    set_head();
    set_noscript();
    let c = b.pop();
    let k = b.open.len() - 1;
    assert(kinds(b)[k] == class_of(b.nodes, b.open.last()));
    lemma_pop(b);
    lemma_cut(b, c, k);
    lemma_templates_prefix(kinds(b), k);
    assert(kinds(b).subrange(0, k) =~= kinds(b).drop_last());
}

/// After the head has been closed.
proof fn lemma_head_closed(b: Builder)
    requires
        ready(b),
        b.mode is InHead,
    ensures
        ({
            let c = b.pop_the("head").switch(Mode::AfterHead);
            &&& c == Builder {
                open: c.open,
                nodes: c.nodes,
                selects: c.selects,
                mode: Mode::AfterHead,
                ..b
            }
            &&& grows(b.nodes, c.nodes)
            &&& c.open.len() == b.open.len() - 1
            &&& good(c)
            &&& mode_fits(c)
            &&& templates(kinds(c)) == templates(kinds(b))
            &&& heavies(kinds(c)) == heavies(kinds(b))
        }),
{
    let s = kinds(b);
    lemma_pop_the(b, "head");
    let c = b.pop_the("head").switch(Mode::AfterHead);
    assert(kinds(c) == s.drop_last());
    let p = s.drop_last();
    let k = s.len() - 1;
    assert(s[k] is Head);
    assert(no_template(s)) by {
        assert forall|i: int| 0 <= i < s.len() implies !(#[trigger] s[i] is Template) by {
            if i < k {
                assert(s[k] is Head);
            }
        }
    }
    assert(p[0] == s[0]);
    assert forall|i: int| 0 <= i < p.len() implies !(#[trigger] p[i] is Template) && !(p[i] is Head) by {
        assert(p[i] == s[i]);
        assert(head_then(s, i));
    }
    lemma_no_template(p);
    lemma_no_template(s);
}

/// "Anything else" in the head.
proof fn lemma_in_head_otherwise(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InHead,
    ensures
        after(b, b.pop_the("head").switch(Mode::AfterHead), t) || t is EndOfFile,
        after(b, in_head_otherwise(b, t), t),
{
    lemma_head_closed(b);
    let d = b.pop_the("head").switch(Mode::AfterHead);
    assert(kinds(d.reprocess(t)) == kinds(d));
}

/// A `noscript` element in the head.
proof fn lemma_start_noscript(b: Builder, tag: Tag)
    requires
        ready(b),
        b.mode is InHead,
        class(tag.name) is Noscript,
    ensures
        after(b, b.insert_html(tag).switch(Mode::InHeadNoscript), Token::StartTag(tag)),
{
    lemma_ready_root(b);
    let a = adjusted(Namespace::Html, tag.attributes);
    lemma_insert(b, Namespace::Html, tag.name, a);
    let c = b.insert_html(tag);
    let e = c.switch(Mode::InHeadNoscript);
    assert(kinds(e) == kinds(c));
    assert(kinds(c).drop_last() =~= kinds(b));
}

pub proof fn lemma_in_head(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InHead,
    ensures
        after(b, in_head(b, t), t),
{
    hide(after);
    hide(ready);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    hide(Builder::insert_character);
    hide(Builder::insert_misc_here);
    hide(Builder::insert_misc_in_document);
    hide(Builder::insert_html);
    hide(Builder::insert_bare);
    hide(Builder::pop_the);
    hide(start_html);
    hide(start_template);
    hide(end_template);
    hide(in_head_otherwise);
    lemma_names();
    class_is();
    set_base_basefont_bgsound_10();
    set_base_basefont_bgsound_5();
    set_noframes_style();
    if !(t is EndOfFile) {
        lemma_only_error(b, t);
    }
    lemma_in_head_otherwise(b, t);
    match t {
        Token::Character(c) => lemma_character_after(b, c),
        Token::Comment(_) => lemma_misc_after(b, t),
        Token::ProcessingInstruction { .. } => lemma_misc_after(b, t),
        Token::StartTag(tag) => {
            if tag.name == str("html") {
                lemma_start_html(b, tag);
            } else if head_start(tag) {
                lemma_head_element(b, tag);
            } else if tag.name == str("noscript") {
                if b.scripting {
                    lemma_text_element(b, tag, State::Rawtext);
                } else {
                    lemma_start_noscript(b, tag);
                }
            }
        },
        Token::EndTag(tag) => {
            if tag.name == str("template") {
                lemma_end_template(b, tag);
            }
        },
        _ => {},
    }
}

/// Leaving a `noscript` element in the head.
proof fn lemma_noscript_closed(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InHeadNoscript,
    ensures
        after(b, b.pop_the("noscript").switch(Mode::InHead), t) || t is EndOfFile,
        after(b, b.unexpected(t).pop_the("noscript").switch(Mode::InHead).reprocess(t), t),
{
    lemma_ready_root(b);
    let u = b.unexpected(t);
    assert(kinds(u) == kinds(b));
    lemma_pop_the(b, "noscript");
    lemma_pop_the(u, "noscript");
    let c = b.pop_the("noscript").switch(Mode::InHead);
    let d = u.pop_the("noscript").switch(Mode::InHead).reprocess(t);
    assert(kinds(c) == kinds(b).drop_last());
    assert(kinds(d) == kinds(b).drop_last());
}

pub proof fn lemma_in_head_noscript(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InHeadNoscript,
    ensures
        after(b, in_head_noscript(b, t), t),
{
    hide(after);
    hide(ready);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    hide(Builder::insert_character);
    hide(Builder::insert_misc_here);
    hide(Builder::insert_misc_in_document);
    hide(Builder::insert_html);
    hide(Builder::insert_bare);
    hide(Builder::pop_the);
    hide(start_html);
    hide(start_template);
    hide(end_template);
    lemma_names();
    class_is();
    set_basefont_bgsound_link_6();
    set_base_basefont_bgsound_10();
    set_base_basefont_bgsound_5();
    set_noframes_style();
    set_head_noscript();
    if !(t is EndOfFile) {
        lemma_only_error(b, t);
    }
    lemma_noscript_closed(b, t);
    match t {
        Token::Character(c) => lemma_character_after(b, c),
        Token::Comment(_) => lemma_misc_after(b, t),
        Token::ProcessingInstruction { .. } => lemma_misc_after(b, t),
        Token::StartTag(tag) => {
            if tag.name == str("html") {
                lemma_start_html(b, tag);
            } else if head_start(tag) && tag.name != str("template") {
                lemma_head_element(b, tag);
            }
        },
        _ => {},
    }
}

pub proof fn lemma_initial(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is Initial,
    ensures
        after(b, initial(b, t), t),
{
    assert(kinds(initial(b, t)) =~= kinds(b));
    match t {
        Token::Character(c) if whitespace(c as int) => lemma_ignored(b, t),
        Token::Comment(_) => lemma_misc_in_document(b, t),
        Token::ProcessingInstruction { .. } => lemma_misc_in_document(b, t),
        Token::Doctype(d) => {
            let c = initial(b, t);
            let id = b.nodes.at.len();
            let data = NodeData::Doctype {
                name: or_empty(d.name),
                public: or_empty(d.public),
                system: or_empty(d.system),
            };
            let l = Location { parent: 0, before: None };
            let m = b.nodes.create(data);
            lemma_create_node(b.nodes, data);
            lemma_insert_node(m, id, l);
            lemma_moves_trans(b.nodes, m, m.insert(id, l));
            let e = Builder { nodes: c.nodes, ..b };
            lemma_moved(b, e);
            assert(kinds(c) =~= kinds(b));
        },
        _ => {},
    }
}

proof fn lemma_insert_root(b: Builder, tag: Tag)
    requires
        ready(b),
        b.mode is BeforeHtml,
        tag.name == str("html"),
    ensures
        ({
            let c = insert_root(b, tag);
            &&& c == Builder {
                nodes: c.nodes,
                open: c.open,
                errors: c.errors,
                selects: c.selects,
                mode: Mode::BeforeHead,
                ..b
            }
            &&& good(c)
            &&& mode_fits(c)
            &&& c.open.len() == 1
            &&& templates(kinds(c)) == templates(kinds(b))
            &&& heavies(kinds(c)) == heavies(kinds(b))
            &&& grows(b.nodes, c.nodes)
        }),
{
    lemma_names();
    let id = b.nodes.at.len();
    let a = adjusted(Namespace::Html, tag.attributes);
    let l = Location { parent: 0, before: None };
    lemma_create_element(b, Namespace::Html, tag.name, a);
    let c = b.create_html(tag);
    lemma_insert_element(c, id, Some(l));
    let d = c.insert_element(id, Some(l));
    assert(kind(d.nodes, id) == kind(c.nodes, id));
    lemma_kind_class(c.nodes, d.nodes, id);
    lemma_grows_trans(b.nodes, c.nodes, d.nodes);
    lemma_push(d, id);
    let e = d.push(id);
    let r = insert_root(b, tag);
    assert(kinds(r) == kinds(e));
    assert(kinds(e).drop_last() =~= kinds(b));
    let s = kinds(r);
    assert(s.len() == 1);
    assert(s[0] is Html);
}

pub proof fn lemma_before_html(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is BeforeHtml,
    ensures
        after(b, before_html(b, t), t),
{
    let r = bare("html");
    lemma_insert_root(b, r);
    let c = insert_root(b, r);
    assert(kinds(c.reprocess(t)) == kinds(c));
    assert(after(b, c.reprocess(t), t));
    if !(t is EndOfFile) {
        lemma_only_error(b, t);
    }
    match t {
        Token::Character(c) if whitespace(c as int) => lemma_ignored(b, t),
        Token::Comment(_) => lemma_misc_in_document(b, t),
        Token::ProcessingInstruction { .. } => lemma_misc_in_document(b, t),
        Token::StartTag(tag) => {
            if tag.name == str("html") {
                lemma_insert_root(b, tag);
            }
        },
        _ => {},
    }
}

proof fn lemma_insert_head(b: Builder, tag: Tag)
    requires
        ready(b),
        b.mode is BeforeHead,
        tag.name == str("head"),
    ensures
        ({
            let c = insert_head(b, tag);
            &&& good(c)
            &&& mode_fits(c)
            &&& head_ok(c)
            &&& c.mode is InHead
            &&& c.open.len() == b.open.len() + 1
            &&& templates(kinds(c)) == templates(kinds(b))
            &&& heavies(kinds(c)) == heavies(kinds(b))
            &&& grows(b.nodes, c.nodes)
            &&& c.form == b.form
            &&& c.context == b.context
            &&& c.tokenizer == b.tokenizer
            &&& c.again is None
        }),
{
    lemma_names();
    let id = b.nodes.at.len();
    let a = adjusted(Namespace::Html, tag.attributes);
    let p = Builder { head: Some(id), ..b };
    assert(kinds(p) == kinds(b));
    assert(good(p));
    lemma_place_for(b, b.open.last());
    lemma_create_element(p, Namespace::Html, tag.name, a);
    let m = b.create_html(tag);
    let q = Builder { head: Some(id), ..m };
    assert(q == p.create_html(tag));
    let l = b.place()->Some_0;
    lemma_quiet_self(m);
    lemma_insert_quiet(m, id, l);
    let n = m.insert_element(id, Some(l));
    let d = Builder { head: Some(id), ..n };
    assert(quiet(q, d));
    lemma_quiet(q, d);
    lemma_same_html(q.nodes, d.nodes, id);
    lemma_push(d, id);
    lemma_grows_trans(b.nodes, q.nodes, d.nodes);
    let c = insert_head(b, tag);
    assert(c == d.push(id).switch(Mode::InHead));
    assert(kinds(c) == kinds(d.push(id)));
    assert(kinds(c)[b.open.len() as int] == class_of(c.nodes, id));
    lemma_push_any(kinds(b), Class::Head);
    lemma_templates_push(kinds(b), Class::Head);
}

pub proof fn lemma_before_head(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is BeforeHead,
    ensures
        after(b, before_head(b, t), t),
{
    let r = bare("head");
    lemma_insert_head(b, r);
    let c = insert_head(b, r);
    assert(kinds(c.reprocess(t)) == kinds(c));
    assert(after(b, c.reprocess(t), t));
    if !(t is EndOfFile) {
        lemma_only_error(b, t);
    }
    match t {
        Token::Character(c) if whitespace(c as int) => lemma_ignored(b, t),
        Token::Comment(_) => lemma_misc_after(b, t),
        Token::ProcessingInstruction { .. } => lemma_misc_after(b, t),
        Token::StartTag(tag) => {
            if tag.name == str("html") {
                lemma_start_html(b, tag);
            } else if tag.name == str("head") {
                lemma_insert_head(b, tag);
            }
        },
        _ => {},
    }
}

/// A `body` or `frameset` element after the head.
proof fn lemma_after_head_insert(b: Builder, tag: Tag, m: Mode)
    requires
        ready(b),
        b.mode is AfterHead,
        class(tag.name) is Other && m is InBody || class(tag.name) is Frameset && m is InFrameset,
    ensures
        ({
            let c = b.insert_html(tag);
            let d = c.switch(m);
            &&& rest(b, c)
            &&& good(d)
            &&& mode_fits(d)
            &&& kinds(d) == kinds(c)
            &&& c.open.len() == b.open.len() + 1
            &&& templates(kinds(d)) == templates(kinds(b))
            &&& heavies(kinds(d)) == heavies(kinds(b))
            &&& grows(b.nodes, c.nodes)
        }),
{
    lemma_ready_root(b);
    let a = adjusted(Namespace::Html, tag.attributes);
    lemma_insert(b, Namespace::Html, tag.name, a);
    lemma_push_any(kinds(b), class(tag.name));
    lemma_templates_push(kinds(b), class(tag.name));
    let c = b.insert_html(tag);
    assert(kinds(c.switch(m)) == kinds(c));
    lemma_no_template(kinds(b));
    lemma_no_template(kinds(c));
}

/// What a start tag that belongs in the head does after the head: the `head` element is open again for
/// a moment.
proof fn lemma_back_in_head(b: Builder, tag: Tag)
    requires
        ready(b),
        b.mode is AfterHead,
        head_start(tag),
    ensures
        ({
            let t = Token::StartTag(tag);
            after(b, in_head(b.unexpected(t).push(b.head->Some_0), t).close(b.head->Some_0), t)
        }),
{
    hide(after);
    hide(ready);
    hide(start_template);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    lemma_names();
    class_is();
    set_base_basefont_bgsound_10();
    set_base_basefont_bgsound_5();
    set_noframes_style();
    if tag.name == str("template") {
        lemma_back_for_template(b, tag);
    } else if among(tag, seq!["base", "basefont", "bgsound", "link", "meta"]) {
        lemma_back_for_void(b, tag);
    } else if tag.name == str("title") {
        lemma_back_for_text(b, tag, State::Rcdata);
    } else if among(tag, seq!["noframes", "style"]) {
        lemma_back_for_text(b, tag, State::Rawtext);
    } else {
        lemma_back_for_text(b, tag, State::ScriptData);
    }
}

/// The `head` element is open again.
pub proof fn lemma_head_again(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is AfterHead,
    ensures
        ({
            let p = b.unexpected(t).push(b.head->Some_0);
            &&& good(p)
            &&& kinds(p) == kinds(b).push(Class::Head)
            &&& base(kinds(p))
            &&& templates(kinds(p)) == templates(kinds(b))
            &&& heavies(kinds(p)) == heavies(kinds(b))
            &&& b.head->Some_0 < b.nodes.at.len()
        }),
{
    let u = b.unexpected(t);
    assert(kinds(u) == kinds(b));
    lemma_push(u, b.head->Some_0);
    lemma_push_any(kinds(b), Class::Head);
    lemma_templates_push(kinds(b), Class::Head);
}

/// And closed again: with the element `id`, which is new, after it.
pub proof fn lemma_head_out(b: Builder, r: Builder, h: nat, id: nat, k: Class)
    requires
        core(r),
        h != id,
        r.open == b.open.push(h).push(id),
        kinds(r) == kinds(b).push(Class::Head).push(k),
        kinds(b).len() == b.open.len(),
    ensures
        ({
            let c = r.close(h);
            &&& c == Builder { open: b.open.push(id), nodes: c.nodes, selects: c.selects, ..r }
            &&& grows(r.nodes, c.nodes)
            &&& kinds(c) == kinds(b).push(k)
            &&& core(c)
            &&& templates(kinds(c)) == templates(kinds(r))
            &&& heavies(kinds(c)) == heavies(kinds(r))
            &&& kinds(c).drop_last() == kinds(b)
        }),
{
    let n = b.open.len();
    let s = kinds(b);
    lemma_open_at(r.open, r.open.len(), h);
    assert(r.open[n as int] == h);
    assert(r.open[n as int + 1] == id);
    assert(open_at(r.open, r.open.len(), h) == Some(n));
    let c = Builder { open: r.open.remove(n as int), ..r };
    assert(c.open =~= b.open.push(id));
    assert(kinds(c) =~= s.push(k)) by {
        assert(kinds(r)[n as int + 1] == k);
        assert forall|i: int| 0 <= i < n implies #[trigger] kinds(c)[i] == s[i] by {
            assert(kinds(r)[i] == s[i]);
        }
    }
    assert(s.push(k).drop_last() =~= s);
    lemma_templates_push(s, Class::Head);
    lemma_templates_push(s.push(Class::Head), k);
    lemma_templates_push(s, k);
    assert forall|i: int| 0 <= i < c.open.len() implies r.open.contains(#[trigger] c.open[i]) by {
        assert(r.open[if i < n {
            i
        } else {
            n as int + 1
        }] == c.open[i]);
    }
    lemma_after_close(r, c);
    lemma_finish(c, h);
    lemma_quiet_core(c, r.close(h));
}

proof fn lemma_back_for_template(b: Builder, tag: Tag)
    requires
        ready(b),
        b.mode is AfterHead,
        tag.name == str("template"),
    ensures
        ({
            let t = Token::StartTag(tag);
            after(b, start_template(b.unexpected(t).push(b.head->Some_0), tag).close(b.head->Some_0), t)
        }),
{
    let t = Token::StartTag(tag);
    let h = b.head->Some_0;
    let p = b.unexpected(t).push(h);
    lemma_head_again(b, t);
    lemma_start_template(p, tag);
    let r = start_template(p, tag);
    lemma_head_out(b, r, h, b.nodes.at.len(), Class::Template);
    lemma_grows_trans(b.nodes, r.nodes, r.close(h).nodes);
    lemma_push_any(kinds(b), Class::Template);
}

proof fn lemma_back_for_text(b: Builder, tag: Tag, s: State)
    requires
        ready(b),
        b.mode is AfterHead,
        plain(class(tag.name)),
        text_state(s),
    ensures
        ({
            let t = Token::StartTag(tag);
            after(
                b,
                b.unexpected(t).push(b.head->Some_0).insert_text_element(tag, s).close(b.head->Some_0),
                t,
            )
        }),
{
    let t = Token::StartTag(tag);
    let h = b.head->Some_0;
    let p = b.unexpected(t).push(h);
    lemma_head_again(b, t);
    lemma_insert(p, Namespace::Html, tag.name, adjusted(Namespace::Html, tag.attributes));
    let q = p.insert_html(tag);
    let r = p.insert_text_element(tag, s);
    assert(kinds(r) == kinds(q));
    lemma_head_out(b, r, h, b.nodes.at.len(), class(tag.name));
    lemma_same_html(r.nodes, r.close(h).nodes, b.nodes.at.len());
    lemma_grows_trans(b.nodes, r.nodes, r.close(h).nodes);
}

proof fn lemma_back_for_void(b: Builder, tag: Tag)
    requires
        ready(b),
        b.mode is AfterHead,
        plain(class(tag.name)),
    ensures
        ({
            let t = Token::StartTag(tag);
            after(b, b.unexpected(t).push(b.head->Some_0).insert_void(tag).close(b.head->Some_0), t)
        }),
{
    let t = Token::StartTag(tag);
    let h = b.head->Some_0;
    let p = b.unexpected(t).push(h);
    let n = b.open.len();
    let s = kinds(b);
    lemma_head_again(b, t);
    lemma_void(p, tag);
    let r = p.insert_void(tag);
    lemma_open_at(r.open, r.open.len(), h);
    assert(r.open[n as int] == h);
    assert(open_at(r.open, r.open.len(), h) == Some(n));
    let c = Builder { open: r.open.remove(n as int), ..r };
    assert(c.open =~= b.open);
    assert(kinds(c) =~= s) by {
        assert forall|i: int| 0 <= i < n implies #[trigger] kinds(c)[i] == s[i] by {
            assert(kinds(r)[i] == s[i]);
        }
    }
    assert(core(c)) by {
        assert forall|i: int| 0 <= i < c.open.len() implies r.open.contains(#[trigger] c.open[i]) by {
            assert(r.open[i] == c.open[i]);
        }
        lemma_after_close(r, c);
    }
    lemma_finish(c, h);
    lemma_quiet_core(c, r.close(h));
    lemma_grows_trans(b.nodes, r.nodes, r.close(h).nodes);
    lemma_same_stack(b, r.close(h), t);
}

/// Fewer open elements, all of which were open before.
proof fn lemma_after_close(r: Builder, c: Builder)
    requires
        core(r),
        c == (Builder { open: c.open, ..r }),
        templates(kinds(c)) <= templates(kinds(r)),
        heavies(kinds(c)) <= heavies(kinds(r)),
        c.open.len() <= r.open.len(),
        forall|i: int| 0 <= i < c.open.len() ==> r.open.contains(#[trigger] c.open[i]),
    ensures
        core(c),
{
    assert forall|i: int| 0 <= i < c.open.len() implies c.nodes.element(#[trigger] c.open[i]) is Some by {
        let j = r.open.index_of(c.open[i]);
        assert(r.nodes.element(r.open[j]) is Some);
    }
}

/// "Anything else" after the head, and the start tags "body" and "frameset".
proof fn lemma_after_head_otherwise(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is AfterHead,
    ensures
        after(
            b,
            Builder { frameset_ok: true, ..b.insert_bare("body") }.switch(Mode::InBody).reprocess(t),
            t,
        ),
        t matches Token::StartTag(tag) ==> {
            &&& class(tag.name) is Other ==> after(
                b,
                b.insert_html(tag).frameset_not_ok().switch(Mode::InBody),
                t,
            )
            &&& class(tag.name) is Frameset ==> after(b, b.insert_html(tag).switch(Mode::InFrameset), t)
        },
{
    lemma_names();
    let r = bare("body");
    lemma_after_head_insert(b, r, Mode::InBody);
    let c = Builder { frameset_ok: true, ..b.insert_bare("body") }.switch(Mode::InBody).reprocess(t);
    assert(kinds(c) == kinds(b.insert_html(r)));
    if let Token::StartTag(tag) = t {
        if class(tag.name) is Other {
            lemma_after_head_insert(b, tag, Mode::InBody);
            let d = b.insert_html(tag).frameset_not_ok().switch(Mode::InBody);
            assert(kinds(d) == kinds(b.insert_html(tag)));
        } else if class(tag.name) is Frameset {
            lemma_after_head_insert(b, tag, Mode::InFrameset);
        }
    }
}

pub proof fn lemma_after_head(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is AfterHead,
    ensures
        after(b, after_head(b, t), t),
{
    hide(after);
    hide(ready);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    hide(Builder::insert_character);
    hide(Builder::insert_misc_here);
    hide(Builder::insert_misc_in_document);
    hide(Builder::insert_html);
    hide(Builder::insert_bare);
    hide(Builder::pop_the);
    hide(start_html);
    hide(start_template);
    hide(end_template);
    lemma_names();
    class_is();
    set_base_basefont_bgsound_10();
    lemma_after_head_otherwise(b, t);
    assert(b.head is Some) by {
        reveal(ready);
    }
    if !(t is EndOfFile) {
        lemma_only_error(b, t);
    }
    match t {
        Token::Character(c) => lemma_character_after(b, c),
        Token::Comment(_) => lemma_misc_after(b, t),
        Token::ProcessingInstruction { .. } => lemma_misc_after(b, t),
        Token::StartTag(tag) => {
            if tag.name == str("html") {
                lemma_start_html(b, tag);
            } else if head_start(tag) {
                lemma_back_in_head(b, tag);
            }
        },
        Token::EndTag(tag) => {
            if tag.name == str("template") {
                lemma_end_template(b, tag);
            }
        },
        _ => {},
    }
}

pub proof fn lemma_text(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is Text,
        t is Character || t is EndTag || t is EndOfFile,
    ensures
        after(b, text(b, t), t),
        t is Character ==> text(b, t).again is None,
        !(t is Character) ==> !(text(b, t).mode is Text),
{
    lemma_ready_root(b);
    if let Token::Character(c) = t {
        lemma_character_after(b, c);
    } else {
        let u = b.unexpected(t);
        assert(kinds(u) == kinds(b));
        let k = b.open.len() - 1;
        let c = text(b, t);
        let a = match t {
            Token::EndTag(tag) if tag.name == str("script") => b.checkpoint(),
            _ => b,
        };
        lemma_checkpoint(b);
        lemma_quiet_self(b);
        lemma_quiet(b, a);
        let p = a.pop();
        lemma_pop(a);
        lemma_cut(a, p, k);
        lemma_grows_trans(b.nodes, a.nodes, p.nodes);
        if t is EndOfFile {
            let v = Builder { open: u.open.drop_last(), ..u };
            lemma_pop(u);
            lemma_cut(u, u.pop(), k);
            assert(kinds(c) == kinds(u.pop()));
        } else {
            assert(kinds(c) == kinds(p));
        }
        assert(kinds(b).subrange(0, k) =~= kinds(b).drop_last());
        lemma_templates_prefix(kinds(b), k);
    }
}

} // verus!
