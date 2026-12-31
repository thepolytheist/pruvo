//! The "in template" insertion mode: `pruvo_html_spec::template`.

use crate::build::Bld;
#[cfg(verus_only)]
use crate::build::turned;
use crate::modes::body::in_body;
use crate::modes::head::in_head;
#[cfg(verus_only)]
use crate::modes::only_compose;
use crate::token::TokX;
#[cfg(verus_only)]
use crate::words::short;
use crate::words::words;
use pruvo_html_spec::builder::Mode;
#[cfg(verus_only)]
use pruvo_html_spec::builder::among;
#[cfg(verus_only)]
use pruvo_html_spec::template;
#[cfg(verus_only)]
use pruvo_html_spec::tokenizer::Token;
use pruvo_html_spec::tree_errors::Kind;
use vstd::prelude::*;

verus! {

#[allow(unused_variables)]
fn change_template_mode(b: &mut Bld, m: Mode, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), template::change_template_mode(old(b).v(), m, t.v()), 1, t.v()),
{
    b.pop_template_mode();
    b.push_template_mode(m);
    b.switch(m);
    b.reprocess(Ghost(t.v()));
}

pub fn end_of_file_in_template(b: &mut Bld)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), template::end_of_file_in_template(old(b).v()), 12, Token::EndOfFile),
{
    if !b.has_template() {
        b.stop();
    } else {
        b.error(Kind::UnexpectedEndOfFile);
        b.close_template();
        b.reprocess(Ghost(Token::EndOfFile));
    }
}

pub fn in_template(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), template::in_template(old(b).v(), t.v()), 410, t.v()),
{
    hide(pruvo_html_spec::body::in_body);
    hide(pruvo_html_spec::head::in_head);
    only_compose!();
    match t {
        TokX::StartTag(tag) => {
            if b.among(
                tag,
                words![
                    "base", "basefont", "bgsound", "link", "meta", "noframes", "script", "style", "template",
                    "title",
                ],
            ) {
                in_head(b, t);
                return;
            }
            let m = if b.among(tag, words!["caption", "colgroup", "tbody", "tfoot", "thead"]) {
                Mode::InTable
            } else if b.named(tag, words!["col"]) {
                Mode::InColumnGroup
            } else if b.named(tag, words!["tr"]) {
                Mode::InTableBody
            } else if b.among(tag, words!["td", "th"]) {
                Mode::InRow
            } else {
                Mode::InBody
            };
            change_template_mode(b, m, t);
        },
        TokX::EndTag(tag) => if b.named(tag, words!["template"]) {
            in_head(b, t);
        } else {
            b.error(t.kind());
        },
        TokX::EndOfFile => end_of_file_in_template(b),
        _ => in_body(b, t),
    }
}

} // verus!
