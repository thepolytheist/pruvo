//! The insertion modes of tables, of templates, and after the body ([`crate::table`],
//! [`crate::template`], [`crate::after`]): each does what [`super::modes`] says.

#[cfg(verus_only)]
use crate::after::*;
#[cfg(verus_only)]
use crate::body::*;
#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::chars::space;
#[cfg(verus_only)]
use crate::foreign::at_foreign_template;
#[cfg(verus_only)]
use crate::foreign_names::adjusted;
#[cfg(verus_only)]
use crate::head::*;
#[cfg(verus_only)]
use crate::interp::copies::*;
#[cfg(verus_only)]
use crate::interp::in_body::*;
#[cfg(verus_only)]
use crate::interp::in_head::*;
#[cfg(verus_only)]
use crate::interp::modes::*;
#[cfg(verus_only)]
use crate::interp::stack::*;
#[cfg(verus_only)]
use crate::interp::tags::*;
#[cfg(verus_only)]
use crate::table::*;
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

/// The modes that use the rules of "in table".
pub open spec fn table_mode(m: Mode) -> bool {
    m is InTable || m is InTableBody || m is InRow
}

/// Clears the stack back to one of these elements, `template` and `html` among them.
proof fn lemma_clear(b: Builder, set: Seq<Seq<u32>>)
    requires
        fine(b),
        forall|x: Seq<u32>|
            #![trigger class(x)]
            class(x) is Template || class(x) is Html ==> set.contains(x),
    ensures
        ({
            let c = b.clear_back_to(set);
            &&& stays(b, c)
            &&& fine(c)
            &&& c.open.len() <= b.open.len()
            &&& c == Builder { open: c.open, nodes: c.nodes, selects: c.selects, ..b }
        }),
{
    lemma_last_open(b, b.open.len(), set);
    assert(b.nodes.is_html(b.open[0], set)) by {
        assert(kinds(b)[0] == class_of(b.nodes, b.open[0]));
    }
    let k = b.last_open(b.open.len(), set)->Some_0 as int;
    lemma_clear_back_to(b, set, k);
    let c = b.clear_back_to(set);
    assert forall|j: int| k + 1 <= j < b.open.len() implies !(#[trigger] kinds(b)[j] is Template) by {
        assert(!b.nodes.is_html(b.open[j], set));
        assert(b.nodes.element(b.open[j]) is Some);
    }
    lemma_cut_calm(b, c, k + 1);
}

/// The same, where one of the elements `wanted` is in table scope: the current node is then one of these,
/// and is closed too.
proof fn lemma_clear_pop(b: Builder, set: Seq<Seq<u32>>, wanted: Seq<Seq<u32>>)
    requires
        fine(b),
        b.has(wanted, Scope::Table),
        forall|x: Seq<u32>| #![trigger class(x)] wanted.contains(x) ==> plain(class(x)),
        forall|x: Seq<u32>|
            #![trigger class(x)]
            set.contains(x) <==> wanted.contains(x) || class(x) is Template || class(x) is Html,
    ensures
        ({
            let d = b.clear_back_to(set);
            let c = d.pop();
            &&& d.current_is(wanted)
            &&& stays(b, c)
            &&& fine(c)
            &&& c.open.len() < b.open.len()
            &&& c == Builder { open: c.open, nodes: c.nodes, selects: c.selects, ..b }
        }),
{
    let k = lemma_has(b, b.open.len(), wanted, Scope::Table);
    let n = b.open[k];
    let e = b.nodes.element(n)->Some_0;
    assert(wanted.contains(e.name));
    assert(kinds(b)[k] == class(e.name));
    assert forall|j: int| k < j < b.open.len() implies !b.nodes.is_html(#[trigger] b.open[j], set) by {
        assert(!ends_table_scope(kinds(b)[j]));
        assert(b.nodes.element(b.open[j]) is Some);
    }
    lemma_clear_back_to(b, set, k);
    let d = b.clear_back_to(set);
    let c = d.pop();
    lemma_cut(b, d, k + 1);
    lemma_pop(d);
    lemma_cut_trans(b, d, c, k + 1, k);
    assert(d.open.last() == n);
    lemma_same_html(b.nodes, d.nodes, n);
    assert forall|j: int| k <= j < b.open.len() implies !(#[trigger] kinds(b)[j] is Template) by {
        if j > k {
            assert(!ends_table_scope(kinds(b)[j]));
        }
    }
    lemma_cut_calm(b, c, k);
}

/// The modes that need nothing but a calm stack, or a cell.
pub open spec fn open_mode(m: Mode) -> bool {
    m is InTable || m is InCaption || m is InColumnGroup || m is InTableBody || m is InRow
        || m is InBody || m is InCell
}

/// Opens an element, and goes to another mode.
proof fn lemma_enter(b: Builder, c: Builder, tag: Tag, m: Mode)
    requires
        ready(b),
        body_mode(b.mode),
        stays(b, c),
        c.form == b.form,
        plain(class(tag.name)) && !(m is InCell) || class(tag.name) is Cell,
        open_mode(m),
    ensures
        ({
            let d = c.insert_html(tag).switch(m);
            &&& d.open.len() == c.open.len() + 1
            &&& templates(kinds(d)) <= templates(kinds(b))
            &&& heavies(kinds(d)) <= heavies(kinds(b)) + if class(tag.name) is Cell {
                1nat
            } else {
                0
            }
            &&& ready(d)
            &&& grows(b.nodes, d.nodes)
            &&& d.head == b.head
            &&& d.form == b.form
            &&& d.context == b.context
            &&& d.tokenizer == b.tokenizer
        }),
{
    lemma_insert(c, Namespace::Html, tag.name, adjusted(Namespace::Html, tag.attributes));
    lemma_push_any(kinds(c), class(tag.name));
    lemma_templates_push(kinds(c), class(tag.name));
    let d = c.insert_html(tag);
    let e = d.switch(m);
    assert(kinds(e) == kinds(d));
    lemma_grows_trans(b.nodes, c.nodes, d.nodes);
    lemma_pointers(b, e);
}

/// The two element pointers still point to such elements.
proof fn lemma_pointers(b: Builder, c: Builder)
    requires
        ready(b),
        grows(b.nodes, c.nodes),
        c.head == b.head,
        c.form == b.form,
    ensures
        head_ok(c),
        form_ok(c),
{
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

/// Goes to another mode, with fewer elements.
proof fn lemma_leave(b: Builder, c: Builder, m: Mode)
    requires
        ready(b),
        body_mode(b.mode),
        stays(b, c),
        open_mode(m) && !(m is InCell),
    ensures
        good(c.switch(m)),
        mode_fits(c.switch(m)),
        kinds(c.switch(m)) == kinds(c),
{
    assert(kinds(c.switch(m)) == kinds(c));
}

/// Hands on the token.
proof fn lemma_hand_on(b: Builder, c: Builder, t: Token)
    requires
        ready(b),
        good(c),
        mode_fits(c),
        grows(b.nodes, c.nodes),
        c.head == b.head,
        c.form == b.form,
        c.context == b.context,
        c.tokenizer == b.tokenizer,
        !(c.mode is Text || c.mode is InTableText),
        templates(kinds(c)) <= templates(kinds(b)),
        heavies(kinds(c)) <= heavies(kinds(b)),
        weight(c, t) < weight(b, t),
    ensures
        after(b, c.reprocess(t), t),
{
    assert(kinds(c.reprocess(t)) == kinds(c));
}

// "In table".

/// Starts a caption.
proof fn t_caption(b: Builder, tag: Tag)
    requires
        ready(b),
        table_mode(b.mode),
        class(tag.name) is Other,
    ensures
        after(
            b,
            to_table(b).insert_marker().insert_html(tag).switch(Mode::InCaption),
            Token::StartTag(tag),
        ),
{
    class_is();
    set_table_template_html();
    lemma_clear(b, names(seq!["table", "template", "html"]));
    let c = to_table(b);
    lemma_insert_marker(c);
    lemma_enter(b, c.insert_marker(), tag, Mode::InCaption);
}

proof fn t_part(b: Builder, tag: Tag, m: Mode)
    requires
        ready(b),
        table_mode(b.mode),
        class(tag.name) is Other,
        m is InColumnGroup || m is InTableBody,
    ensures
        after(b, to_table(b).insert_html(tag).switch(m), Token::StartTag(tag)),
{
    class_is();
    set_table_template_html();
    lemma_clear(b, names(seq!["table", "template", "html"]));
    lemma_enter(b, to_table(b), tag, m);
}

proof fn t_col(b: Builder, tag: Tag)
    requires
        ready(b),
        b.mode is InTable,
        tag.name == str("col"),
    ensures
        ({
            let t = Token::StartTag(tag);
            after(
                b,
                to_table(b).insert_bare("colgroup").switch(Mode::InColumnGroup).reprocess(t),
                t,
            )
        }),
{
    lemma_names();
    class_is();
    set_table_template_html();
    let t = Token::StartTag(tag);
    lemma_clear(b, names(seq!["table", "template", "html"]));
    lemma_enter(b, to_table(b), bare("colgroup"), Mode::InColumnGroup);
    lemma_hand_on(b, to_table(b).insert_bare("colgroup").switch(Mode::InColumnGroup), t);
}

proof fn t_row(b: Builder, tag: Tag)
    requires
        ready(b),
        b.mode is InTable,
        class(tag.name) is Cell || tag.name == str("tr"),
    ensures
        ({
            let t = Token::StartTag(tag);
            after(b, to_table(b).insert_bare("tbody").switch(Mode::InTableBody).reprocess(t), t)
        }),
{
    lemma_names();
    class_is();
    set_table_template_html();
    let t = Token::StartTag(tag);
    lemma_clear(b, names(seq!["table", "template", "html"]));
    lemma_enter(b, to_table(b), bare("tbody"), Mode::InTableBody);
    lemma_hand_on(b, to_table(b).insert_bare("tbody").switch(Mode::InTableBody), t);
}

/// The end of a table.
proof fn lemma_close_table(b: Builder, u: Builder)
    requires
        ready(b),
        table_mode(b.mode),
        b.has(names(seq!["table"]), Scope::Table),
        u == (Builder { errors: u.errors, ..b }),
    ensures
        ({
            let c = u.pop_until(names(seq!["table"])).reset_mode();
            &&& good(c)
            &&& mode_fits(c)
            &&& settled_mode(c.mode)
            &&& templates(kinds(c)) <= templates(kinds(b))
            &&& heavies(kinds(c)) < heavies(kinds(b))
            &&& c == Builder { open: c.open, mode: c.mode, nodes: c.nodes, selects: c.selects, ..u }
            &&& grows(b.nodes, c.nodes)
            &&& c.open.len() < b.open.len()
        }),
{
    let set = names(seq!["table"]);
    set_table();
    assert(kinds(u) == kinds(b));
    lemma_has_same(b, u, b.open.len(), set, Scope::Table);
    let k = lemma_pop_until_scope(u, set, Scope::Table);
    let c = u.pop_until(set);
    assert(kinds(u)[k] is Table);
    lemma_cut(u, c, k);
    lemma_templates_prefix(kinds(u), k);
    lemma_reset(c);
    assert(kinds(c.reset_mode()) == kinds(c));
}

proof fn t_table(b: Builder, t: Token)
    requires
        ready(b),
        table_mode(b.mode),
        b.has(names(seq!["table"]), Scope::Table),
        t matches Token::StartTag(tag) && class(tag.name) is Table || t is EndTag,
    ensures
        t is EndTag ==> after(b, b.pop_until(names(seq!["table"])).reset_mode(), t),
        t is StartTag ==> after(
            b,
            b.unexpected(t).pop_until(names(seq!["table"])).reset_mode().reprocess(t),
            t,
        ),
{
    lemma_close_table(b, b);
    let u = b.unexpected(t);
    lemma_close_table(b, u);
    if t is StartTag {
        lemma_hand_on(b, u.pop_until(names(seq!["table"])).reset_mode(), t);
    }
}

proof fn t_input(b: Builder, tag: Tag)
    requires
        ready(b),
        table_mode(b.mode),
        plain(class(tag.name)),
    ensures
        after(b, b.unexpected(Token::StartTag(tag)).insert_void(tag), Token::StartTag(tag)),
{
    let t = Token::StartTag(tag);
    let u = b.unexpected(t);
    lemma_keeps_self(b);
    lemma_flagged(b, b, u);
    lemma_k_void(u, tag);
    lemma_keeps_trans(b, u, u.insert_void(tag));
    lemma_keeps_after(b, u.insert_void(tag), t);
}

proof fn t_form(b: Builder, tag: Tag)
    requires
        ready(b),
        table_mode(b.mode),
        plain(class(tag.name)),
        tag.name == str("form"),
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = b.unexpected(t).insert_html(tag);
            &&& after(b, c.pop(), t)
            &&& after(b, Builder { form: Form::Element(b.nodes.at.len()), ..c }.pop(), t)
        }),
{
    let t = Token::StartTag(tag);
    let u = b.unexpected(t);
    lemma_keeps_self(b);
    lemma_flagged(b, b, u);
    let a = adjusted(Namespace::Html, tag.attributes);
    lemma_insert_pop(u, Namespace::Html, tag.name, a);
    lemma_insert(u, Namespace::Html, tag.name, a);
    let c = u.insert_html(tag);
    assert(keeps(u, c.pop()));
    lemma_keeps_trans(b, u, c.pop());
    lemma_keeps_after(b, c.pop(), t);
    let f = Form::Element(b.nodes.at.len());
    lemma_pop(c);
    lemma_copies(c.nodes, c.pop().nodes);
    lemma_same_html(c.nodes, c.pop().nodes, b.nodes.at.len());
    lemma_with_form(b, c.pop(), f, t);
    let x = c.open.last();
    let e = c.nodes.element(x)->Some_0;
    assert(e.name == str("form"));
    assert(!html_in(e, names(seq!["option"])) && !html_in(e, names(seq!["select"]))) by {
        reveal_strlit("form");
        reveal_strlit("option");
        reveal_strlit("select");
        assert(names(seq!["option"]) =~= seq![str("option")]);
        assert(names(seq!["select"]) =~= seq![str("select")]);
        assert(str("form").len() == 4);
    }
    let c0 = Builder { open: c.open.drop_last(), ..c };
    lemma_finish_other(c0, x);
    lemma_finish_other(Builder { form: f, ..c0 }, x);
    assert(Builder { form: f, ..c }.pop() == Builder { form: f, ..c.pop() });
}

/// "Anything else" in a table.
proof fn t_otherwise(b: Builder, t: Token)
    requires
        ready(b),
        table_mode(b.mode),
        t matches Token::EndTag(tag) ==> !(class(tag.name) is Html),
    ensures
        after(b, in_table_otherwise(b, t), t),
{
    hide(in_body);
    hide(after);
    let c = Builder { foster_parenting: true, ..b.unexpected(t) };
    assert(kinds(c) == kinds(b));
    assert(body_ready(c));
    lemma_in_body(c, t);
    lemma_after_same(c, in_body(c, t), b, in_table_otherwise(b, t), t);
}

proof fn t_characters(b: Builder, t: Token)
    requires
        ready(b),
        table_mode(b.mode),
        t is Character,
        b.current_is(names(seq!["table", "tbody", "template", "tfoot", "thead", "tr"])),
        t is Character ==> !at_foreign_template(b),
    ensures
        after(
            b,
            Builder { table_characters: Seq::empty(), ..b }.switch_for_now(
                Mode::InTableText,
            ).reprocess(t),
            t,
        ),
{
    let c = Builder { table_characters: Seq::empty(), ..b }.switch_for_now(Mode::InTableText).reprocess(
        t,
    );
    assert(kinds(c) == kinds(b));
    if b.open.len() == 1 {
        class_is();
        set_table_tbody_template_6();
        assert(kinds(b)[0] == class_of(b.nodes, b.open[0]));
    }
}

/// The start tags that "in table body" and "in row" handle themselves.
pub open spec fn table_part(t: Token) -> bool {
    t matches Token::StartTag(tag) && among(
        tag,
        seq!["caption", "col", "colgroup", "tbody", "td", "tfoot", "th", "thead", "tr"],
    )
}

/// The classes of the names in the lists of the table modes.
proof fn table_classes(tag: Tag)
    ensures
        among(tag, seq!["tbody", "tfoot", "thead"]) ==> class(tag.name) is Other,
        among(tag, seq!["td", "th", "tr"]) ==> class(tag.name) is Cell || tag.name == str("tr"),
        among(tag, seq!["style", "script", "template"]) ==> among(tag, head_elements()),
        class(tag.name) is Cell ==> among(tag, seq!["td", "th", "tr"]) && among(
            tag,
            seq!["body", "caption", "col", "colgroup", "html", "tbody", "td", "tfoot", "th", "thead", "tr"],
        ),
        class(tag.name) is Html ==> among(
            tag,
            seq!["body", "caption", "col", "colgroup", "html", "tbody", "td", "tfoot", "th", "thead", "tr"],
        ),
        among(
            tag,
            seq!["caption", "col", "colgroup", "tbody", "td", "tfoot", "th", "thead", "tr"],
        ) <==> tag.name == str("caption") || tag.name == str("col") || tag.name == str("colgroup")
            || among(tag, seq!["tbody", "tfoot", "thead"]) || among(tag, seq!["td", "th", "tr"]),
{
    let c = class(tag.name);
    class_is();
    lemma_names();
    set_tbody_tfoot_thead();
    set_td_th_tr();
    set_style_script_template();
    set_base_basefont_bgsound_10();
    set_body_caption_col_11();
    set_caption_col_colgroup_9();
}

/// A start tag in a table.
#[verifier::spinoff_prover]
proof fn lemma_start_in_table(b: Builder, tag: Tag)
    requires
        ready(b),
        table_mode(b.mode),
        table_part(Token::StartTag(tag)) ==> b.mode is InTable,
    ensures
        after(b, start_tag_in_table(b, tag), Token::StartTag(tag)),
{
    hide(among);
    hide(after);
    hide(ready);
    hide(in_head);
    hide(start_html);
    hide(Builder::insert);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    hide(Builder::insert_character);
    hide(Builder::insert_misc_here);
    hide(Builder::has_from);
    hide(Builder::pop_until);
    hide(Builder::pop_while);
    hide(Builder::reset_from);
    hide(Builder::last_open);
    hide(html_in);
    hide(special);
    hide(names);
    hide(in_table_otherwise);
    hide(to_table);
    hide(hidden);
    lemma_names();
    class_is();
    table_classes(tag);
    let t = Token::StartTag(tag);
    lemma_only_error(b, t);
    if tag.name == str("caption") {
        t_caption(b, tag);
    } else if tag.name == str("colgroup") {
        t_part(b, tag, Mode::InColumnGroup);
    } else if tag.name == str("col") {
        t_col(b, tag);
    } else if among(tag, seq!["tbody", "tfoot", "thead"]) {
        t_part(b, tag, Mode::InTableBody);
    } else if among(tag, seq!["td", "th", "tr"]) {
        t_row(b, tag);
    } else if tag.name == str("table") {
        if b.has(names(seq!["table"]), Scope::Table) {
            t_table(b, t);
        }
    } else if among(tag, seq!["style", "script", "template"]) {
        lemma_head_element(b, tag);
    } else if tag.name == str("input") && hidden(tag) {
        t_input(b, tag);
    } else if tag.name == str("form") {
        t_form(b, tag);
    } else {
        t_otherwise(b, t);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_in_table(b: Builder, t: Token)
    requires
        ready(b),
        table_mode(b.mode),
        table_part(t) ==> b.mode is InTable,
        t is Character ==> !at_foreign_template(b),
    ensures
        after(b, in_table(b, t), t),
{
    hide(among);
    hide(after);
    hide(ready);
    hide(in_head);
    hide(start_html);
    hide(Builder::insert);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    hide(Builder::insert_character);
    hide(Builder::insert_misc_here);
    hide(Builder::has_from);
    hide(Builder::pop_until);
    hide(Builder::pop_while);
    hide(Builder::reset_from);
    hide(Builder::last_open);
    hide(html_in);
    hide(special);
    hide(names);
    hide(in_table_otherwise);
    hide(in_body);
    hide(start_tag_in_table);
    lemma_names();
    class_is();
    if !(t is EndOfFile) {
        lemma_only_error(b, t);
    }
    match t {
        Token::Character(_) => {
            if b.current_is(names(seq!["table", "tbody", "template", "tfoot", "thead", "tr"])) {
                t_characters(b, t);
            }
            t_otherwise(b, t);
        },
        Token::Comment(_) => lemma_misc_after(b, t),
        Token::ProcessingInstruction { .. } => lemma_misc_after(b, t),
        Token::Doctype(_) => {},
        Token::StartTag(tag) => lemma_start_in_table(b, tag),
        Token::EndTag(tag) => {
            table_classes(tag);
            if tag.name == str("table") {
                if b.has(names(seq!["table"]), Scope::Table) {
                    t_table(b, t);
                }
            } else if tag.name == str("template") {
                lemma_template_end(b, tag);
            } else if !(class(tag.name) is Html) {
                t_otherwise(b, t);
            }
        },
        Token::EndOfFile => lemma_in_body(b, t),
    }
}

/// An end tag whose tag name is "template", which goes to "in head".
pub proof fn lemma_template_end(b: Builder, tag: Tag)
    requires
        ready(b),
        settled_mode(b.mode),
        tag.name == str("template"),
    ensures
        after(b, in_head(b, Token::EndTag(tag)), Token::EndTag(tag)),
        in_head(b, Token::EndTag(tag)).again is None,
{
    lemma_names();
    class_is();
    lemma_end_template(b, tag);
}

// "In table text".

pub proof fn lemma_pending(b: Builder, s: Seq<u32>, n: nat)
    requires
        fine(b),
        n <= s.len(),
    ensures
        keeps(b, table_characters_otherwise(b, s, n)),
        keeps(b, insert_table_characters(b, s, n)),
    decreases n,
{
    hide(in_body);
    lemma_keeps_self(b);
    if n > 0 {
        let x = Token::Character(s[n - 1]);
        lemma_pending(b, s, (n - 1) as nat);
        let c = table_characters_otherwise(b, s, (n - 1) as nat);
        let d = Builder { foster_parenting: true, ..c.unexpected(x) };
        lemma_flagged(b, c, d);
        lemma_body_character(d, s[n - 1]);
        let e = in_body(d, x);
        lemma_keeps_trans(b, d, e);
        lemma_flagged(b, e, in_table_otherwise(c, x));
        let f = insert_table_characters(b, s, (n - 1) as nat);
        lemma_insert_character(f, s[n - 1]);
        lemma_keeps_trans(b, f, f.insert_character(s[n - 1]));
    }
}

pub proof fn lemma_in_table_text(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InTableText,
    ensures
        after(b, in_table_text(b, t), t),
{
    hide(table_characters_otherwise);
    hide(insert_table_characters);
    hide(has_other);
    if t is Character {
        lemma_only_error(b, t);
        let c = in_table_text(b, t);
        assert(kinds(c) == kinds(b));
    } else {
        let s = b.table_characters;
        lemma_pending(b, s, s.len());
        let c = if has_other(s, s.len()) {
            table_characters_otherwise(b, s, s.len())
        } else {
            insert_table_characters(b, s, s.len())
        };
        let d = in_table_text(b, t);
        assert(d == c.switch(c.original_mode).reprocess(t));
        assert(kinds(d) == kinds(c));
    }
}

// "In caption".

proof fn lemma_close_caption(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InCaption,
        b.has(names(seq!["caption"]), Scope::Table),
        t is StartTag || t is EndTag,
        start_of(t, Class::Table) ==> false,
    ensures
        after(b, close_caption(b), t),
        after(b, close_caption(b).reprocess(t), t),
{
    let set = names(seq!["caption"]);
    set_caption();
    let k = lemma_close_element(b, set, Seq::empty(), Scope::Table);
    let c = b.close_element(set, Seq::empty());
    lemma_clear_formatting(c);
    let d = c.clear_formatting();
    assert(kinds(d) == kinds(c));
    lemma_leave(b, d, Mode::InTable);
    lemma_hand_on(b, close_caption(b), t);
}

/// The lists of "in caption", "in cell" and others that end with a call to "in body".
proof fn caption_classes(tag: Tag)
    ensures
        among(
            tag,
            seq!["caption", "col", "colgroup", "tbody", "td", "tfoot", "th", "thead", "tr"],
        ) ==> !(class(tag.name) is Table),
        class(tag.name) is Html ==> among(
            tag,
            seq!["body", "col", "colgroup", "html", "tbody", "td", "tfoot", "th", "thead", "tr"],
        ),
        class(tag.name) is Html ==> among(tag, seq!["body", "caption", "col", "colgroup", "html"]),
        class(tag.name) is Cell <==> among(tag, seq!["td", "th"]),
{
    let c = class(tag.name);
    class_is();
    set_caption_col_colgroup_9();
    set_body_col_colgroup_10();
    set_body_caption_col_5();
    set_td_th();
}

#[verifier::spinoff_prover]
pub proof fn lemma_in_caption(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InCaption,
    ensures
        after(b, in_caption(b, t), t),
{
    hide(among);
    hide(after);
    hide(ready);
    hide(in_head);
    hide(start_html);
    hide(Builder::insert);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    hide(Builder::insert_character);
    hide(Builder::insert_misc_here);
    hide(Builder::pop_until);
    hide(Builder::pop_while);
    hide(Builder::reset_from);
    hide(Builder::last_open);
    hide(html_in);
    hide(special);
    hide(names);
    hide(in_body);
    hide(close_caption);
    lemma_names();
    class_is();
    let has = b.has(names(seq!["caption"]), Scope::Table);
    if !(t is EndOfFile) {
        lemma_only_error(b, t);
    }
    match t {
        Token::StartTag(tag) => {
            caption_classes(tag);
            if has && !(class(tag.name) is Table) {
                lemma_close_caption(b, t);
            }
            lemma_in_body(b, t);
        },
        Token::EndTag(tag) => {
            caption_classes(tag);
            if has {
                lemma_close_caption(b, t);
            }
            if !(class(tag.name) is Html) {
                lemma_in_body(b, t);
            }
        },
        _ => lemma_in_body(b, t),
    }
}

// "In column group".

#[verifier::spinoff_prover]
pub proof fn lemma_in_column_group(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InColumnGroup,
    ensures
        after(b, in_column_group(b, t), t),
{
    hide(among);
    hide(after);
    hide(ready);
    hide(in_head);
    hide(start_html);
    hide(Builder::insert);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    hide(Builder::insert_character);
    hide(Builder::insert_misc_here);
    hide(Builder::has_from);
    hide(Builder::pop_until);
    hide(Builder::pop_while);
    hide(Builder::reset_from);
    hide(Builder::last_open);
    hide(html_in);
    hide(special);
    hide(names);
    hide(in_body);
    lemma_names();
    class_is();
    if !(t is EndOfFile) {
        lemma_only_error(b, t);
        if b.current_is(names(seq!["colgroup"])) {
            lemma_close_colgroup(b, t);
        }
    }
    match t {
        Token::Character(c) => lemma_character_after(b, c),
        Token::Comment(_) => lemma_misc_after(b, t),
        Token::ProcessingInstruction { .. } => lemma_misc_after(b, t),
        Token::Doctype(_) => {},
        Token::StartTag(tag) => {
            lemma_start_html(b, tag);
            if tag.name == str("col") {
                lemma_void_after(b, tag);
            } else if tag.name == str("template") {
                set_base_basefont_bgsound_10();
                assert(head_start(tag)) by {
                    reveal(among);
                }
                lemma_head_element(b, tag);
            }
        },
        Token::EndTag(tag) => {
            if tag.name == str("template") {
                lemma_template_end(b, tag);
            }
        },
        Token::EndOfFile => lemma_in_body(b, t),
    }
}

proof fn lemma_close_colgroup(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InColumnGroup,
        b.current_is(names(seq!["colgroup"])),
        !(t is EndOfFile),
    ensures
        after(b, b.pop().switch(Mode::InTable), t),
        !start_named(t, "col") ==> after(b, b.pop().switch(Mode::InTable).reprocess(t), t),
{
    set_colgroup();
    lemma_k_pop(b, names(seq!["colgroup"]));
    lemma_leave(b, b.pop(), Mode::InTable);
    if !start_named(t, "col") {
        lemma_hand_on(b, b.pop().switch(Mode::InTable), t);
    }
}

// "In table body".

proof fn b_row(b: Builder, tag: Tag)
    requires
        ready(b),
        b.mode is InTableBody,
        class(tag.name) is Other,
    ensures
        after(b, to_table_body(b).insert_html(tag).switch(Mode::InRow), Token::StartTag(tag)),
{
    class_is();
    set_tbody_tfoot_thead_5();
    lemma_clear(b, names(seq!["tbody", "tfoot", "thead", "template", "html"]));
    lemma_enter(b, to_table_body(b), tag, Mode::InRow);
}

proof fn b_cell(b: Builder, tag: Tag)
    requires
        ready(b),
        b.mode is InTableBody,
        class(tag.name) is Cell,
    ensures
        ({
            let t = Token::StartTag(tag);
            after(
                b,
                to_table_body(b.unexpected(t)).insert_bare("tr").switch(Mode::InRow).reprocess(t),
                t,
            )
        }),
{
    lemma_names();
    class_is();
    set_tbody_tfoot_thead_5();
    let t = Token::StartTag(tag);
    let u = b.unexpected(t);
    lemma_keeps_self(b);
    lemma_flagged(b, b, u);
    lemma_clear(u, names(seq!["tbody", "tfoot", "thead", "template", "html"]));
    let c = to_table_body(u);
    lemma_enter(b, c, bare("tr"), Mode::InRow);
    lemma_hand_on(b, c.insert_bare("tr").switch(Mode::InRow), t);
}

/// The end of a table body.
proof fn b_close(b: Builder, t: Token, wanted: Seq<Seq<u32>>)
    requires
        ready(b),
        b.mode is InTableBody,
        b.has(wanted, Scope::Table),
        within(wanted, names(seq!["tbody", "tfoot", "thead"])),
        t is StartTag || t is EndTag,
        !start_of(t, Class::Cell),
        !start_of(t, Class::Table),
        !start_named(t, "tr"),
    ensures
        after(b, to_table_body(b).pop().switch(Mode::InTable), t),
        after(b, to_table_body(b).pop().switch(Mode::InTable).reprocess(t), t),
{
    class_is();
    set_tbody_tfoot_thead();
    set_tbody_tfoot_thead_5();
    let all = names(seq!["tbody", "tfoot", "thead"]);
    lemma_wider(b, b.open.len(), wanted, all);
    lemma_clear_pop(b, names(seq!["tbody", "tfoot", "thead", "template", "html"]), all);
    let c = to_table_body(b).pop();
    lemma_leave(b, c, Mode::InTable);
    lemma_hand_on(b, c.switch(Mode::InTable), t);
}

pub open spec fn within(set: Seq<Seq<u32>>, more: Seq<Seq<u32>>) -> bool {
    forall|x: Seq<u32>| #[trigger] set.contains(x) ==> more.contains(x)
}

/// If the stack has one of the elements `set` in table scope, it has one of more elements there.
proof fn lemma_wider(b: Builder, n: nat, set: Seq<Seq<u32>>, more: Seq<Seq<u32>>)
    requires
        b.has_from(n, set, Scope::Table),
        within(set, more),
    ensures
        b.has_from(n, more, Scope::Table),
    decreases n,
{
    let e = b.nodes.element(b.open[n - 1])->Some_0;
    if !html_in(e, more) {
        lemma_wider(b, (n - 1) as nat, set, more);
    }
}

/// The lists of "in table body" and "in row".
proof fn row_classes(tag: Tag)
    ensures
        class(tag.name) is Cell <==> among(tag, seq!["th", "td"]),
        among(tag, seq!["caption", "col", "colgroup", "tbody", "tfoot", "thead"]) ==> class(
            tag.name,
        ) is Other && tag.name != str("tr"),
        among(tag, seq!["caption", "col", "colgroup", "tbody", "tfoot", "thead", "tr"]) ==> class(
            tag.name,
        ) is Other,
        table_part(Token::StartTag(tag)) ==> among(tag, seq!["th", "td"]) || tag.name == str("tr")
            || among(tag, seq!["caption", "col", "colgroup", "tbody", "tfoot", "thead"]),
        table_part(Token::StartTag(tag)) ==> among(tag, seq!["th", "td"]) || among(
            tag,
            seq!["caption", "col", "colgroup", "tbody", "tfoot", "thead", "tr"],
        ),
        among(tag, seq!["tbody", "tfoot", "thead"]) ==> tag.name == str("tbody") || tag.name == str(
            "tfoot",
        ) || tag.name == str("thead"),
{
    let c = class(tag.name);
    class_is();
    set_th_td();
    set_caption_col_colgroup_6();
    set_caption_col_colgroup_7();
    set_caption_col_colgroup_9();
    set_tbody_tfoot_thead();
    reveal_strlit("tr");
    reveal_strlit("caption");
    reveal_strlit("col");
    reveal_strlit("colgroup");
    reveal_strlit("tbody");
    reveal_strlit("tfoot");
    reveal_strlit("thead");
    assert(str("tr").len() == 2);
    assert(str("caption").len() == 7);
    assert(str("col").len() == 3);
    assert(str("colgroup").len() == 8);
    assert(str("tbody").len() == 5);
    assert(str("tfoot").len() == 5);
    assert(str("thead").len() == 5);
}

/// The parts of a table, as sets.
proof fn lemma_parts(tag: Tag)
    ensures
        within(names(seq!["tbody", "thead", "tfoot"]), names(seq!["tbody", "tfoot", "thead"])),
        among(tag, seq!["tbody", "tfoot", "thead"]) ==> within(
            seq![tag.name],
            names(seq!["tbody", "tfoot", "thead"]),
        ),
{
    set_tbody_thead_tfoot();
    set_tbody_tfoot_thead();
    lemma_one(tag.name);
    let set = names(seq!["tbody", "thead", "tfoot"]);
    let more = names(seq!["tbody", "tfoot", "thead"]);
    assert forall|x: Seq<u32>| #[trigger] set.contains(x) implies more.contains(x) by {
        let c = class(x);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_in_table_body(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InTableBody,
        t is Character ==> !at_foreign_template(b),
    ensures
        after(b, in_table_body(b, t), t),
{
    hide(among);
    hide(after);
    hide(ready);
    hide(in_head);
    hide(start_html);
    hide(Builder::insert);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    hide(Builder::insert_character);
    hide(Builder::insert_misc_here);
    hide(Builder::has_from);
    hide(Builder::pop_until);
    hide(Builder::pop_while);
    hide(Builder::reset_from);
    hide(Builder::last_open);
    hide(html_in);
    hide(special);
    hide(names);
    hide(in_table);
    hide(to_table_body);
    lemma_names();
    class_is();
    if !(t is EndOfFile) {
        lemma_only_error(b, t);
    }
    let all = names(seq!["tbody", "thead", "tfoot"]);
    match t {
        Token::StartTag(tag) => {
            row_classes(tag);
            lemma_parts(tag);
            if tag.name == str("tr") {
                b_row(b, tag);
            } else if class(tag.name) is Cell {
                b_cell(b, tag);
            } else if among(tag, seq!["caption", "col", "colgroup", "tbody", "tfoot", "thead"]) {
                if b.has(all, Scope::Table) {
                    b_close(b, t, all);
                }
            } else {
                lemma_in_table(b, t);
            }
        },
        Token::EndTag(tag) => {
            row_classes(tag);
            lemma_parts(tag);
            if among(tag, seq!["tbody", "tfoot", "thead"]) {
                if b.has(seq![tag.name], Scope::Table) {
                    b_close(b, t, seq![tag.name]);
                }
            } else if tag.name == str("table") {
                if b.has(all, Scope::Table) {
                    b_close(b, t, all);
                }
            } else {
                lemma_in_table(b, t);
            }
        },
        _ => lemma_in_table(b, t),
    }
}

// "In row".

proof fn r_cell(b: Builder, tag: Tag)
    requires
        ready(b),
        b.mode is InRow,
        class(tag.name) is Cell,
    ensures
        after(
            b,
            to_table_row(b).insert_html(tag).switch(Mode::InCell).insert_marker(),
            Token::StartTag(tag),
        ),
{
    class_is();
    set_tr_template_html();
    lemma_clear(b, names(seq!["tr", "template", "html"]));
    let c = to_table_row(b);
    lemma_enter(b, c, tag, Mode::InCell);
    let d = c.insert_html(tag).switch(Mode::InCell);
    lemma_insert_marker(d);
}

/// The end of a row.
proof fn r_close(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InRow,
        b.has(names(seq!["tr"]), Scope::Table),
        t is StartTag || t is EndTag,
        !start_of(t, Class::Cell),
        !start_of(t, Class::Table),
    ensures
        ({
            let c = to_table_row(b).pop_the("tr").switch(Mode::InTableBody);
            &&& after(b, c, t)
            &&& after(b, c.reprocess(t), t)
        }),
{
    class_is();
    set_tr();
    set_tr_template_html();
    let one = names(seq!["tr"]);
    lemma_clear_pop(b, names(seq!["tr", "template", "html"]), one);
    let c = to_table_row(b).pop_the("tr");
    assert(c == to_table_row(b).pop());
    lemma_leave(b, c, Mode::InTableBody);
    lemma_hand_on(b, c.switch(Mode::InTableBody), t);
}

#[verifier::spinoff_prover]
pub proof fn lemma_in_row(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InRow,
        t is Character ==> !at_foreign_template(b),
    ensures
        after(b, in_row(b, t), t),
{
    hide(among);
    hide(after);
    hide(ready);
    hide(in_head);
    hide(start_html);
    hide(Builder::insert);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    hide(Builder::insert_character);
    hide(Builder::insert_misc_here);
    hide(Builder::has_from);
    hide(Builder::pop_until);
    hide(Builder::pop_while);
    hide(Builder::reset_from);
    hide(Builder::last_open);
    hide(html_in);
    hide(special);
    hide(names);
    hide(in_table);
    hide(to_table_row);
    hide(Builder::pop_the);
    lemma_names();
    class_is();
    if !(t is EndOfFile) {
        lemma_only_error(b, t);
        lemma_ignored(b, t);
    }
    let has = b.has(names(seq!["tr"]), Scope::Table);
    match t {
        Token::StartTag(tag) => {
            row_classes(tag);
            if class(tag.name) is Cell {
                r_cell(b, tag);
            } else if among(tag, seq!["caption", "col", "colgroup", "tbody", "tfoot", "thead", "tr"]) {
                if has {
                    r_close(b, t);
                }
            } else {
                lemma_in_table(b, t);
            }
        },
        Token::EndTag(tag) => {
            if has {
                r_close(b, t);
            }
            lemma_in_table(b, t);
        },
        _ => lemma_in_table(b, t),
    }
}

// "In cell".

/// "The stack of open elements has a td or th element in table scope."
proof fn lemma_cell_there(b: Builder)
    requires
        ready(b),
        b.mode is InCell,
    ensures
        b.has(names(seq!["td", "th"]), Scope::Table),
{
    class_is();
    set_td_th();
    let k = choose|k: int| cell_at(kinds(b), k);
    assert(kinds(b)[k] == class_of(b.nodes, b.open[k]));
    lemma_has_not(b, b.open.len(), names(seq!["td", "th"]), Scope::Table, k);
}

proof fn lemma_close_cell(b: Builder, t: Token, set: Seq<Seq<u32>>)
    requires
        ready(b),
        b.mode is InCell,
        b.has(set, Scope::Table),
        forall|x: Seq<u32>| #![trigger class(x)] set.contains(x) ==> class(x) is Cell,
        t is StartTag || t is EndTag,
    ensures
        ({
            let c = b.close_element(set, Seq::empty()).clear_formatting().switch(Mode::InRow);
            &&& after(b, c, t)
            &&& after(b, c.reprocess(t), t)
        }),
{
    let k = lemma_close_element(b, set, Seq::empty(), Scope::Table);
    let c = b.close_element(set, Seq::empty());
    assert(kinds(b)[k] is Cell);
    lemma_cut(b, c, k);
    lemma_templates_prefix(kinds(b), k);
    lemma_clear_formatting(c);
    let d = c.clear_formatting();
    assert(kinds(d) == kinds(c));
    lemma_leave(b, d, Mode::InRow);
    lemma_hand_on(b, d.switch(Mode::InRow), t);
}

#[verifier::spinoff_prover]
pub proof fn lemma_in_cell(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InCell,
    ensures
        after(b, in_cell(b, t), t),
{
    hide(among);
    hide(after);
    hide(ready);
    hide(in_head);
    hide(start_html);
    hide(Builder::insert);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    hide(Builder::insert_character);
    hide(Builder::insert_misc_here);
    hide(Builder::has_from);
    hide(Builder::pop_until);
    hide(Builder::pop_while);
    hide(Builder::reset_from);
    hide(Builder::last_open);
    hide(html_in);
    hide(special);
    hide(names);
    hide(in_body);
    hide(Builder::close_element);
    hide(Builder::clear_formatting);
    class_is();
    lemma_cell_there(b);
    let both = names(seq!["td", "th"]);
    if !(t is EndOfFile) {
        lemma_only_error(b, t);
    }
    match t {
        Token::StartTag(tag) => {
            set_td_th();
            lemma_close_cell(b, t, both);
            lemma_in_body(b, t);
        },
        Token::EndTag(tag) => {
            caption_classes(tag);
            set_td_th();
            lemma_one(tag.name);
            lemma_close_cell(b, t, both);
            if class(tag.name) is Cell {
                if b.has(seq![tag.name], Scope::Table) {
                    lemma_close_cell(b, t, seq![tag.name]);
                }
            } else if !(class(tag.name) is Html) {
                lemma_in_body(b, t);
            }
        },
        _ => lemma_in_body(b, t),
    }
}

// "In template".

proof fn lemma_change(b: Builder, m: Mode, t: Token)
    requires
        ready(b),
        b.mode is InTemplate,
        template_mode(m),
        rank_of(m, t) < rank_of(Mode::InTemplate, t),
    ensures
        after(b, change_template_mode(b, m, t), t),
{
    let c = b.pop_template_mode().push_template_mode(m).switch(m);
    assert(kinds(c) == kinds(b));
    assert forall|i: int| 0 <= i < c.template_modes.len() implies template_mode(
        #[trigger] c.template_modes[i],
    ) by {
        if i < b.template_modes.len() - 1 {
            assert(c.template_modes[i] == b.template_modes[i]);
        }
    }
    lemma_hand_on(b, c, t);
}

#[verifier::spinoff_prover]
pub proof fn lemma_in_template(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InTemplate,
    ensures
        after(b, in_template(b, t), t),
{
    hide(among);
    hide(after);
    hide(ready);
    hide(in_head);
    hide(start_html);
    hide(Builder::insert);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    hide(Builder::insert_character);
    hide(Builder::insert_misc_here);
    hide(Builder::has_from);
    hide(Builder::pop_until);
    hide(Builder::pop_while);
    hide(Builder::reset_from);
    hide(Builder::last_open);
    hide(html_in);
    hide(special);
    hide(names);
    hide(in_body);
    hide(change_template_mode);
    hide(end_of_file_in_template);
    lemma_names();
    class_is();
    if !(t is EndOfFile) {
        lemma_only_error(b, t);
    }
    match t {
        Token::StartTag(tag) => {
            if among(tag, head_elements()) {
                lemma_head_element(b, tag);
            } else if among(tag, seq!["caption", "colgroup", "tbody", "tfoot", "thead"]) {
                set_caption_colgroup_tbody_5();
                assert(class(tag.name) is Other) by {
                    reveal(among);
                }
                lemma_change(b, Mode::InTable, t);
            } else if tag.name == str("col") {
                lemma_change(b, Mode::InColumnGroup, t);
            } else if tag.name == str("tr") {
                lemma_change(b, Mode::InTableBody, t);
            } else if among(tag, seq!["td", "th"]) {
                caption_classes(tag);
                lemma_change(b, Mode::InRow, t);
            } else {
                lemma_change(b, Mode::InBody, t);
            }
        },
        Token::EndTag(tag) => {
            if tag.name == str("template") {
                lemma_template_end(b, tag);
            }
        },
        Token::EndOfFile => {
            assert(b.head is Some || elsewhere(b)) by {
                reveal(ready);
            }
            lemma_end_of_file_in_template(b);
        },
        _ => lemma_in_body(b, t),
    }
}

// After the body, and framesets.

/// A mode with nothing but a calm stack.
proof fn lemma_only_mode(b: Builder, m: Mode, t: Token)
    requires
        ready(b),
        body_mode(b.mode),
        m is AfterAfterBody || m is AfterAfterFrameset || m is InBody,
    ensures
        !(t is EndOfFile) ==> after(b, b.switch(m), t),
        m is InBody && (b.mode is AfterBody || b.mode is AfterAfterBody) && (t matches Token::EndTag(tag)
            ==> !(class(tag.name) is Html) || b.mode is AfterAfterBody) ==> after(
            b,
            b.unexpected(t).switch(m).reprocess(t),
            t,
        ),
{
    assert(kinds(b.switch(m)) == kinds(b));
    let c = b.unexpected(t).switch(m).reprocess(t);
    assert(kinds(c) == kinds(b));
}

proof fn lemma_stop(b: Builder, t: Token)
    requires
        ready(b),
        !(b.mode is Text),
    ensures
        after(b, b.stop(), t),
        after(b, b.unexpected(t).stop(), t),
{
    assert(kinds(b.stop()) == kinds(b));
    assert(kinds(b.unexpected(t).stop()) == kinds(b));
}

#[verifier::spinoff_prover]
pub proof fn lemma_after_body(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is AfterBody,
    ensures
        after(b, after_body(b, t), t),
{
    hide(among);
    hide(after);
    hide(ready);
    hide(in_head);
    hide(start_html);
    hide(Builder::insert);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    hide(Builder::insert_character);
    hide(Builder::insert_misc_here);
    hide(Builder::has_from);
    hide(Builder::pop_until);
    hide(Builder::pop_while);
    hide(Builder::reset_from);
    hide(Builder::last_open);
    hide(html_in);
    hide(special);
    hide(names);
    hide(in_body);
    hide(Builder::insert_misc);
    lemma_names();
    class_is();
    lemma_stop(b, t);
    assert(b.open.len() > 0) by {
        reveal(ready);
    }
    lemma_only_mode(b, Mode::AfterAfterBody, t);
    lemma_only_mode(b, Mode::InBody, t);
    if !(t is EndOfFile) {
        lemma_only_error(b, t);
    }
    match t {
        Token::Character(_) => lemma_in_body(b, t),
        Token::Comment(_) => lemma_misc_at_root(b, t),
        Token::ProcessingInstruction { .. } => lemma_misc_at_root(b, t),
        Token::StartTag(tag) => lemma_start_html(b, tag),
        _ => {},
    }
}

proof fn lemma_misc_at_root(b: Builder, t: Token)
    requires
        ready(b),
        misc(t),
    ensures
        after(b, b.insert_misc(t, Some(Location { parent: b.open[0], before: None })), t),
{
    let l = Some(Location { parent: b.open[0], before: None });
    lemma_insert_misc(b, t, l);
    lemma_same_stack(b, b.insert_misc(t, l), t);
}

/// Opens a `frameset` element in another.
proof fn f_open(b: Builder, tag: Tag)
    requires
        ready(b),
        b.mode is InFrameset,
        class(tag.name) is Frameset,
    ensures
        after(b, b.insert_html(tag), Token::StartTag(tag)),
{
    lemma_insert(b, Namespace::Html, tag.name, adjusted(Namespace::Html, tag.attributes));
    lemma_push_any(kinds(b), Class::Frameset);
    lemma_no_template(kinds(b));
    lemma_templates_push(kinds(b), Class::Frameset);
    lemma_no_template(kinds(b.insert_html(tag)));
}

proof fn f_close(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InFrameset,
        b.open.len() != 1,
        t is EndTag,
    ensures
        after(b, b.pop(), t),
        after(b, b.pop().switch(Mode::AfterFrameset), t),
{
    let k = b.open.len() - 1;
    let c = b.pop();
    lemma_pop(b);
    assert forall|j: int| k <= j < b.open.len() implies !(#[trigger] kinds(b)[j] is Template) by {}
    lemma_cut_calm(b, c, k);
    let d = c.switch(Mode::AfterFrameset);
    assert(kinds(d) == kinds(c));
}

#[verifier::spinoff_prover]
pub proof fn lemma_in_frameset(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is InFrameset,
    ensures
        after(b, in_frameset(b, t), t),
{
    hide(among);
    hide(after);
    hide(ready);
    hide(in_head);
    hide(start_html);
    hide(Builder::insert);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    hide(Builder::insert_character);
    hide(Builder::insert_misc_here);
    hide(Builder::pop_until);
    hide(Builder::pop_while);
    hide(Builder::reset_from);
    hide(Builder::last_open);
    hide(html_in);
    hide(names);
    lemma_names();
    class_is();
    lemma_stop(b, t);
    if !(t is EndOfFile) {
        lemma_only_error(b, t);
    }
    match t {
        Token::Character(c) => lemma_character_after(b, c),
        Token::Comment(_) => lemma_misc_after(b, t),
        Token::ProcessingInstruction { .. } => lemma_misc_after(b, t),
        Token::StartTag(tag) => {
            lemma_start_html(b, tag);
            if tag.name == str("frameset") {
                f_open(b, tag);
            } else if tag.name == str("frame") {
                lemma_void_after(b, tag);
            } else if tag.name == str("noframes") {
                lemma_noframes(b, tag);
            }
        },
        Token::EndTag(tag) => {
            if b.open.len() != 1 {
                f_close(b, t);
            }
        },
        _ => {},
    }
}

/// A start tag whose tag name is "noframes", which goes to "in head".
proof fn lemma_noframes(b: Builder, tag: Tag)
    requires
        ready(b),
        settled_mode(b.mode),
        !(b.mode is BeforeHead),
        tag.name == str("noframes"),
    ensures
        after(b, in_head(b, Token::StartTag(tag)), Token::StartTag(tag)),
{
    lemma_names();
    class_is();
    set_base_basefont_bgsound_10();
    lemma_head_element(b, tag);
}

#[verifier::spinoff_prover]
pub proof fn lemma_after_frameset(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is AfterFrameset,
    ensures
        after(b, after_frameset(b, t), t),
{
    hide(among);
    hide(after);
    hide(ready);
    hide(in_head);
    hide(start_html);
    hide(Builder::insert);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    hide(Builder::insert_character);
    hide(Builder::insert_misc_here);
    hide(Builder::pop_until);
    hide(Builder::pop_while);
    hide(Builder::reset_from);
    hide(Builder::last_open);
    hide(html_in);
    hide(names);
    lemma_names();
    lemma_stop(b, t);
    let c = b.switch(Mode::AfterAfterFrameset);
    if !(t is EndOfFile) {
        lemma_only_error(b, t);
        assert(after(b, c, t)) by {
            reveal(after);
            reveal(ready);
            assert(kinds(c) == kinds(b));
        }
    }
    match t {
        Token::Character(c) => lemma_character_after(b, c),
        Token::Comment(_) => lemma_misc_after(b, t),
        Token::ProcessingInstruction { .. } => lemma_misc_after(b, t),
        Token::StartTag(tag) => {
            lemma_start_html(b, tag);
            if tag.name == str("noframes") {
                lemma_noframes(b, tag);
            }
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_after_after_body(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is AfterAfterBody,
    ensures
        after(b, after_after_body(b, t), t),
{
    hide(among);
    hide(after);
    hide(ready);
    hide(in_head);
    hide(start_html);
    hide(Builder::insert);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    hide(Builder::insert_character);
    hide(Builder::insert_misc_here);
    hide(Builder::insert_misc_in_document);
    hide(Builder::has_from);
    hide(Builder::pop_until);
    hide(Builder::pop_while);
    hide(Builder::reset_from);
    hide(Builder::last_open);
    hide(html_in);
    hide(special);
    hide(names);
    hide(in_body);
    lemma_names();
    class_is();
    lemma_stop(b, t);
    lemma_only_mode(b, Mode::InBody, t);
    match t {
        Token::Comment(_) => lemma_misc_in_document(b, t),
        Token::ProcessingInstruction { .. } => lemma_misc_in_document(b, t),
        Token::EndTag(_) => {},
        _ => lemma_in_body(b, t),
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_after_after_frameset(b: Builder, t: Token)
    requires
        ready(b),
        b.mode is AfterAfterFrameset,
    ensures
        after(b, after_after_frameset(b, t), t),
{
    hide(among);
    hide(after);
    hide(ready);
    hide(in_head);
    hide(start_html);
    hide(Builder::insert);
    hide(Builder::insert_void);
    hide(Builder::insert_text_element);
    hide(Builder::insert_character);
    hide(Builder::insert_misc_here);
    hide(Builder::insert_misc_in_document);
    hide(Builder::has_from);
    hide(Builder::pop_until);
    hide(Builder::pop_while);
    hide(Builder::reset_from);
    hide(Builder::last_open);
    hide(html_in);
    hide(special);
    hide(names);
    hide(in_body);
    lemma_names();
    lemma_stop(b, t);
    if !(t is EndOfFile) {
        lemma_only_error(b, t);
    }
    match t {
        Token::Comment(_) => lemma_misc_in_document(b, t),
        Token::ProcessingInstruction { .. } => lemma_misc_in_document(b, t),
        Token::EndTag(_) => {},
        Token::StartTag(tag) => {
            lemma_in_body(b, t);
            if tag.name == str("noframes") {
                lemma_noframes(b, tag);
            }
        },
        _ => lemma_in_body(b, t),
    }
}

} // verus!
