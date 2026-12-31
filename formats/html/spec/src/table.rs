//! The insertion modes of tables (§13.2.6.4.9 to §13.2.6.4.15).

#[cfg(verus_only)]
use crate::body::{hidden, in_body, start_html};
#[cfg(verus_only)]
use crate::builder::{Builder, Form, Mode, Scope, among};
#[cfg(verus_only)]
use crate::chars::whitespace;
#[cfg(verus_only)]
use crate::head::in_head;
#[cfg(verus_only)]
use crate::tokenizer::{Tag, Token};
#[cfg(verus_only)]
use crate::tree::names;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// "Clear the stack back to a table context".
pub open spec fn to_table(b: Builder) -> Builder {
    b.clear_back_to(names(seq!["table", "template", "html"]))
}

/// "Clear the stack back to a table body context".
pub open spec fn to_table_body(b: Builder) -> Builder {
    b.clear_back_to(names(seq!["tbody", "tfoot", "thead", "template", "html"]))
}

/// "Clear the stack back to a table row context".
pub open spec fn to_table_row(b: Builder) -> Builder {
    b.clear_back_to(names(seq!["tr", "template", "html"]))
}

/// §13.2.6.4.9, "in table": "Parse error. Enable foster parenting, process the token using the rules for
/// the "in body" insertion mode, and then disable foster parenting."
pub open spec fn in_table_otherwise(b: Builder, t: Token) -> Builder {
    Builder {
        foster_parenting: false,
        ..in_body(Builder { foster_parenting: true, ..b.unexpected(t) }, t)
    }
}

/// §13.2.6.4.9, "in table": a start tag.
pub open spec fn start_tag_in_table(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    if tag.name == str("caption") {
        // "caption"
        to_table(b).insert_marker().insert_html(tag).switch(Mode::InCaption)
    } else if tag.name == str("colgroup") {
        // "colgroup"
        to_table(b).insert_html(tag).switch(Mode::InColumnGroup)
    } else if tag.name == str("col") {
        // "col"
        to_table(b).insert_bare("colgroup").switch(Mode::InColumnGroup).reprocess(t)
    } else if among(tag, seq!["tbody", "tfoot", "thead"]) {
        // "tbody", "tfoot", "thead"
        to_table(b).insert_html(tag).switch(Mode::InTableBody)
    } else if among(tag, seq!["td", "th", "tr"]) {
        // "td", "th", "tr"
        to_table(b).insert_bare("tbody").switch(Mode::InTableBody).reprocess(t)
    } else if tag.name == str("table") {
        // "table"
        if !b.has(names(seq!["table"]), Scope::Table) {
            b.unexpected(t)
        } else {
            b.unexpected(t).pop_until(names(seq!["table"])).reset_mode().reprocess(t)
        }
    } else if among(tag, seq!["style", "script", "template"]) {
        // "style", "script", "template"
        in_head(b, t)
    } else if tag.name == str("input") && hidden(tag) {
        // "input"
        b.unexpected(t).insert_void(tag)
    } else if tag.name == str("form") {
        // "form"
        if !(b.form is Null) && !b.in_template_contents() {
            b.unexpected(t)
        } else {
            let id = b.nodes.at.len();
            let c = b.unexpected(t).insert_html(tag);
            if b.in_template_contents() {
                c.pop()
            } else {
                Builder { form: Form::Element(id), ..c }.pop()
            }
        }
    } else {
        // Anything else
        in_table_otherwise(b, t)
    }
}

/// §13.2.6.4.9, the "in table" insertion mode.
pub open spec fn in_table(b: Builder, t: Token) -> Builder {
    match t {
        // A character token, if the current node is one of these
        Token::Character(_) if b.current_is(
            names(seq!["table", "tbody", "template", "tfoot", "thead", "tr"]),
        ) => Builder { table_characters: Seq::empty(), ..b }.switch_for_now(Mode::InTableText).reprocess(
            t,
        ),
        // A comment token; a processing instruction token
        Token::Comment(_) | Token::ProcessingInstruction { .. } => b.insert_misc_here(t),
        // A DOCTYPE token
        Token::Doctype(_) => b.unexpected(t),
        Token::StartTag(tag) => start_tag_in_table(b, tag),
        Token::EndTag(tag) => if tag.name == str("table") {
            // "table"
            if !b.has(names(seq!["table"]), Scope::Table) {
                b.unexpected(t)
            } else {
                b.pop_until(names(seq!["table"])).reset_mode()
            }
        } else if among(
            tag,
            seq![
                "body", "caption", "col", "colgroup", "html", "tbody", "td", "tfoot", "th", "thead",
                "tr",
            ],
        ) {
            b.unexpected(t)
        } else if tag.name == str("template") {
            // "template"
            in_head(b, t)
        } else {
            in_table_otherwise(b, t)
        },
        // An end-of-file token
        Token::EndOfFile => in_body(b, t),
        // Anything else
        _ => in_table_otherwise(b, t),
    }
}

/// One of the first `n` characters of `s` is not ASCII whitespace.
pub open spec fn has_other(s: Seq<u32>, n: nat) -> bool
    decreases n,
{
    n != 0 && n <= s.len() && (!whitespace(s[n - 1] as int) || has_other(s, (n - 1) as nat))
}

/// "Reprocess the character tokens in the pending table character tokens list using the rules given in the
/// "anything else" entry in the "in table" insertion mode", for its first `n`.
pub open spec fn table_characters_otherwise(b: Builder, s: Seq<u32>, n: nat) -> Builder
    decreases n,
{
    if n == 0 || n > s.len() {
        b
    } else {
        in_table_otherwise(
            table_characters_otherwise(b, s, (n - 1) as nat),
            Token::Character(s[n - 1]),
        )
    }
}

/// "Insert the characters given by the pending table character tokens list", for its first `n`.
pub open spec fn insert_table_characters(b: Builder, s: Seq<u32>, n: nat) -> Builder
    decreases n,
{
    if n == 0 || n > s.len() {
        b
    } else {
        insert_table_characters(b, s, (n - 1) as nat).insert_character(s[n - 1])
    }
}

/// §13.2.6.4.10, the "in table text" insertion mode.
pub open spec fn in_table_text(b: Builder, t: Token) -> Builder {
    match t {
        // A character token that is U+0000 NULL
        Token::Character(0) => b.unexpected(t),
        // Any other character token
        Token::Character(c) => Builder { table_characters: b.table_characters.push(c), ..b },
        // Anything else
        _ => {
            let s = b.table_characters;
            let b = if has_other(s, s.len()) {
                table_characters_otherwise(b, s, s.len())
            } else {
                insert_table_characters(b, s, s.len())
            };
            b.switch(b.original_mode).reprocess(t)
        },
    }
}

/// "Generate implied end tags. Now, if the current node is not a caption element, then this is a parse
/// error. Repeatedly pop … until a caption element has been popped. Clear the list of active formatting
/// elements up to the last marker. Switch the insertion mode to "in table"."
pub open spec fn close_caption(b: Builder) -> Builder {
    b.close_element(names(seq!["caption"]), Seq::empty()).clear_formatting().switch(Mode::InTable)
}

/// §13.2.6.4.11, the "in caption" insertion mode.
pub open spec fn in_caption(b: Builder, t: Token) -> Builder {
    let has_caption = b.has(names(seq!["caption"]), Scope::Table);
    match t {
        // An end tag whose tag name is "caption"
        Token::EndTag(tag) if tag.name == str("caption") => if !has_caption {
            b.unexpected(t)
        } else {
            close_caption(b)
        },
        // A start tag whose tag name is one of these; an end tag whose tag name is "table"
        Token::StartTag(tag) if among(
            tag,
            seq!["caption", "col", "colgroup", "tbody", "td", "tfoot", "th", "thead", "tr"],
        ) => if !has_caption {
            b.unexpected(t)
        } else {
            close_caption(b).reprocess(t)
        },
        Token::EndTag(tag) if tag.name == str("table") => if !has_caption {
            b.unexpected(t)
        } else {
            close_caption(b).reprocess(t)
        },
        // An end tag whose tag name is one of these
        Token::EndTag(tag) if among(
            tag,
            seq!["body", "col", "colgroup", "html", "tbody", "td", "tfoot", "th", "thead", "tr"],
        ) => b.unexpected(t),
        // Anything else
        _ => in_body(b, t),
    }
}

/// §13.2.6.4.12, the "in column group" insertion mode.
pub open spec fn in_column_group(b: Builder, t: Token) -> Builder {
    let in_colgroup = b.current_is(names(seq!["colgroup"]));
    match t {
        // A character token that is ASCII whitespace
        Token::Character(c) if whitespace(c as int) => b.insert_character(c),
        // A comment token; a processing instruction token
        Token::Comment(_) | Token::ProcessingInstruction { .. } => b.insert_misc_here(t),
        // A DOCTYPE token
        Token::Doctype(_) => b.unexpected(t),
        // A start tag whose tag name is "html"
        Token::StartTag(tag) if tag.name == str("html") => start_html(b, tag),
        // A start tag whose tag name is "col"
        Token::StartTag(tag) if tag.name == str("col") => b.insert_void(tag),
        // An end tag whose tag name is "colgroup"
        Token::EndTag(tag) if tag.name == str("colgroup") => if !in_colgroup {
            b.unexpected(t)
        } else {
            b.pop().switch(Mode::InTable)
        },
        // An end tag whose tag name is "col"
        Token::EndTag(tag) if tag.name == str("col") => b.unexpected(t),
        // A start tag, or an end tag, whose tag name is "template"
        Token::StartTag(tag) if tag.name == str("template") => in_head(b, t),
        Token::EndTag(tag) if tag.name == str("template") => in_head(b, t),
        // An end-of-file token
        Token::EndOfFile => in_body(b, t),
        // Anything else
        _ => if !in_colgroup {
            b.unexpected(t)
        } else {
            b.pop().switch(Mode::InTable).reprocess(t)
        },
    }
}

/// §13.2.6.4.13, the "in table body" insertion mode.
pub open spec fn in_table_body(b: Builder, t: Token) -> Builder {
    let leave = if !b.has(names(seq!["tbody", "thead", "tfoot"]), Scope::Table) {
        b.unexpected(t)
    } else {
        to_table_body(b).pop().switch(Mode::InTable).reprocess(t)
    };
    match t {
        // A start tag whose tag name is "tr"
        Token::StartTag(tag) if tag.name == str("tr") => to_table_body(b).insert_html(tag).switch(
            Mode::InRow,
        ),
        // A start tag whose tag name is one of "th", "td"
        Token::StartTag(tag) if among(tag, seq!["th", "td"]) => to_table_body(
            b.unexpected(t),
        ).insert_bare("tr").switch(Mode::InRow).reprocess(t),
        // An end tag whose tag name is one of "tbody", "tfoot", "thead"
        Token::EndTag(tag) if among(tag, seq!["tbody", "tfoot", "thead"]) => if !b.has(
            seq![tag.name],
            Scope::Table,
        ) {
            b.unexpected(t)
        } else {
            to_table_body(b).pop().switch(Mode::InTable)
        },
        // A start tag whose tag name is one of these; an end tag whose tag name is "table"
        Token::StartTag(tag) if among(
            tag,
            seq!["caption", "col", "colgroup", "tbody", "tfoot", "thead"],
        ) => leave,
        Token::EndTag(tag) if tag.name == str("table") => leave,
        // An end tag whose tag name is one of these
        Token::EndTag(tag) if among(
            tag,
            seq!["body", "caption", "col", "colgroup", "html", "td", "th", "tr"],
        ) => b.unexpected(t),
        // Anything else
        _ => in_table(b, t),
    }
}

/// §13.2.6.4.14, the "in row" insertion mode.
pub open spec fn in_row(b: Builder, t: Token) -> Builder {
    let has_row = b.has(names(seq!["tr"]), Scope::Table);
    // "Clear the stack back to a table row context. Pop the current node (which will be a tr element)
    // from the stack of open elements. Switch the insertion mode to "in table body"."
    let closed = to_table_row(b).pop_the("tr").switch(Mode::InTableBody);
    match t {
        // A start tag whose tag name is one of "th", "td"
        Token::StartTag(tag) if among(tag, seq!["th", "td"]) => to_table_row(b).insert_html(tag).switch(
            Mode::InCell,
        ).insert_marker(),
        // An end tag whose tag name is "tr"
        Token::EndTag(tag) if tag.name == str("tr") => if !has_row {
            b.unexpected(t)
        } else {
            closed
        },
        // A start tag whose tag name is one of these; an end tag whose tag name is "table"
        Token::StartTag(tag) if among(
            tag,
            seq!["caption", "col", "colgroup", "tbody", "tfoot", "thead", "tr"],
        ) => if !has_row {
            b.unexpected(t)
        } else {
            closed.reprocess(t)
        },
        Token::EndTag(tag) if tag.name == str("table") => if !has_row {
            b.unexpected(t)
        } else {
            closed.reprocess(t)
        },
        // An end tag whose tag name is one of "tbody", "tfoot", "thead"
        Token::EndTag(tag) if among(tag, seq!["tbody", "tfoot", "thead"]) => if !b.has(
            seq![tag.name],
            Scope::Table,
        ) {
            b.unexpected(t)
        } else if !has_row {
            b
        } else {
            closed.reprocess(t)
        },
        // An end tag whose tag name is one of these
        Token::EndTag(tag) if among(
            tag,
            seq!["body", "caption", "col", "colgroup", "html", "td", "th"],
        ) => b.unexpected(t),
        // Anything else
        _ => in_table(b, t),
    }
}

/// "Close the cell".
pub open spec fn close_cell(b: Builder) -> Builder {
    b.close_element(names(seq!["td", "th"]), Seq::empty()).clear_formatting().switch(Mode::InRow)
}

/// §13.2.6.4.15, the "in cell" insertion mode.
pub open spec fn in_cell(b: Builder, t: Token) -> Builder {
    match t {
        // An end tag whose tag name is one of "td", "th"
        Token::EndTag(tag) if among(tag, seq!["td", "th"]) => if !b.has(seq![tag.name], Scope::Table) {
            b.unexpected(t)
        } else {
            b.close_element(seq![tag.name], Seq::empty()).clear_formatting().switch(Mode::InRow)
        },
        // A start tag whose tag name is one of these
        Token::StartTag(tag) if among(
            tag,
            seq!["caption", "col", "colgroup", "tbody", "td", "tfoot", "th", "thead", "tr"],
        ) => if b.has(names(seq!["td", "th"]), Scope::Table) {
            close_cell(b).reprocess(t)
        } else {
            // "Assert: the stack of open elements has a td or th element in table scope."
            b.fail()
        },
        // An end tag whose tag name is one of these
        Token::EndTag(tag) if among(tag, seq!["body", "caption", "col", "colgroup", "html"]) => b.unexpected(
            t,
        ),
        // An end tag whose tag name is one of these
        Token::EndTag(tag) if among(tag, seq!["table", "tbody", "tfoot", "thead", "tr"]) => if !b.has(
            seq![tag.name],
            Scope::Table,
        ) {
            b.unexpected(t)
        } else {
            close_cell(b).reprocess(t)
        },
        // Anything else
        _ => in_body(b, t),
    }
}

} // verus!
