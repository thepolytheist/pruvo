//! The tokenizer: which function is which state, the loop over them, and the two entry points.

use crate::chars::append;
use crate::input::{decode, is_utf16, preprocess};
use crate::result::{OutcomeX, StartX};
#[cfg(verus_only)]
use crate::result::{outcome_view, start_view, string_view, tokens_view};
#[cfg(verus_only)]
use crate::theorems::{TOKENIZE_WORK_C, contract, lg, size, spec_total, t4b_work};
use crate::tok::*;
use crate::{comment, doctype, instruction, reference, script, tag, text};
#[cfg(verus_only)]
use pruvo_core::interp::machine::{lemma_done, lemma_go};
#[cfg(verus_only)]
use pruvo_core::machine::outcome;
#[cfg(verus_only)]
use pruvo_html_spec as states;
#[cfg(verus_only)]
use pruvo_html_spec::interp::total::{bytes_total, characters_total, lemma_turn, rank, runs};
#[cfg(verus_only)]
use pruvo_html_spec::outcome as spec;
use pruvo_html_spec::outcome::{Content, Unsupported};
use pruvo_html_spec::tokenizer::State;
#[cfg(verus_only)]
use pruvo_html_spec::tokenizer::Tokenizer;
use vstd::prelude::*;

verus! {

/// Consumes the next input character, for the state that comes next.
fn consume(k: &mut Tok, x: &[u32]) -> (c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos <= x@.len() <= usize::MAX / 2,
    ensures
        c == old(k).v().next(x@),
        c is Some ==> old(k).pos < x@.len(),
        final(k).v() == old(k).v().consume(x@),
        final(k).ready(),
        final(k).pos == old(k).pos + 1,
        final(k).state == old(k).state,
        final(k).psi() <= old(k).psi() + 1,
{
    let c = k.next(x);
    k.consume(x);
    c
}

/// One step: the spec's `turn`.
pub(crate) fn turn(k: &mut Tok, x: &[u32])
    requires
        old(k).ready(),
        old(k).pos <= x@.len() <= usize::MAX / 2,
    ensures
        final(k).v() == spec::turn(x@, old(k).v()),
        final(k).psi() <= old(k).psi() + STEP_C - 1,
        if final(k).done {
            final(k).inv()
        } else {
            final(k).ready()
        },
{
    hide(Tok::ready);
    hide(Tok::inv);
    hide(Tok::v);
    hide(Tok::psi);
    hide(Tokenizer::consume);
    hide(Tokenizer::next);
    hide(states::comment::markup_declaration_open);
    hide(states::reference::named_character_reference);
    hide(states::reference::numeric_character_reference_end);
    hide(states::text::data);
    hide(states::text::rcdata);
    hide(states::text::rawtext);
    hide(states::script::script_data);
    hide(states::text::plaintext);
    hide(states::tag::tag_open);
    hide(states::tag::end_tag_open);
    hide(states::tag::tag_name);
    hide(states::text::rcdata_less_than_sign);
    hide(states::text::rcdata_end_tag_open);
    hide(states::text::rcdata_end_tag_name);
    hide(states::text::rawtext_less_than_sign);
    hide(states::text::rawtext_end_tag_open);
    hide(states::text::rawtext_end_tag_name);
    hide(states::script::script_data_less_than_sign);
    hide(states::script::script_data_end_tag_open);
    hide(states::script::script_data_end_tag_name);
    hide(states::script::script_data_escape_start);
    hide(states::script::script_data_escape_start_dash);
    hide(states::script::script_data_escaped);
    hide(states::script::script_data_escaped_dash);
    hide(states::script::script_data_escaped_dash_dash);
    hide(states::script::script_data_escaped_less_than_sign);
    hide(states::script::script_data_escaped_end_tag_open);
    hide(states::script::script_data_escaped_end_tag_name);
    hide(states::script::script_data_double_escape_start);
    hide(states::script::script_data_double_escaped);
    hide(states::script::script_data_double_escaped_dash);
    hide(states::script::script_data_double_escaped_dash_dash);
    hide(states::script::script_data_double_escaped_less_than_sign);
    hide(states::script::script_data_double_escape_end);
    hide(states::tag::before_attribute_name);
    hide(states::tag::attribute_name);
    hide(states::tag::after_attribute_name);
    hide(states::tag::before_attribute_value);
    hide(states::tag::attribute_value_double_quoted);
    hide(states::tag::attribute_value_single_quoted);
    hide(states::tag::attribute_value_unquoted);
    hide(states::tag::after_attribute_value_quoted);
    hide(states::tag::self_closing_start_tag);
    hide(states::comment::bogus_comment);
    hide(states::comment::comment_start);
    hide(states::comment::comment_start_dash);
    hide(states::comment::comment);
    hide(states::comment::comment_less_than_sign);
    hide(states::comment::comment_less_than_sign_bang);
    hide(states::comment::comment_less_than_sign_bang_dash);
    hide(states::comment::comment_less_than_sign_bang_dash_dash);
    hide(states::comment::comment_end_dash);
    hide(states::comment::comment_end);
    hide(states::comment::comment_end_bang);
    hide(states::doctype::doctype);
    hide(states::doctype::before_doctype_name);
    hide(states::doctype::doctype_name);
    hide(states::doctype::after_doctype_name);
    hide(states::doctype::after_doctype_public_keyword);
    hide(states::doctype::before_doctype_public_identifier);
    hide(states::doctype::doctype_public_identifier_double_quoted);
    hide(states::doctype::doctype_public_identifier_single_quoted);
    hide(states::doctype::after_doctype_public_identifier);
    hide(states::doctype::between_doctype_public_and_system_identifiers);
    hide(states::doctype::after_doctype_system_keyword);
    hide(states::doctype::before_doctype_system_identifier);
    hide(states::doctype::doctype_system_identifier_double_quoted);
    hide(states::doctype::doctype_system_identifier_single_quoted);
    hide(states::doctype::after_doctype_system_identifier);
    hide(states::doctype::bogus_doctype);
    hide(states::comment::cdata_section);
    hide(states::comment::cdata_section_bracket);
    hide(states::comment::cdata_section_end);
    hide(states::instruction::processing_instruction_open);
    hide(states::instruction::processing_instruction_target);
    hide(states::instruction::after_processing_instruction_target);
    hide(states::instruction::processing_instruction_data);
    hide(states::instruction::processing_instruction_questionable);
    hide(states::reference::character_reference);
    hide(states::reference::ambiguous_ampersand);
    hide(states::reference::numeric_character_reference);
    hide(states::reference::hexadecimal_character_reference_start);
    hide(states::reference::hexadecimal_character_reference);
    hide(states::reference::decimal_character_reference);
    assert(k.v().state == k.state) by {
        reveal(Tok::v);
    }
    // These three look at the input before they consume any of it.
    match k.state {
        State::MarkupDeclarationOpen => {
            return comment::markup_declaration_open(k, x);
        },
        State::NamedCharacterReference => {
            return reference::named_character_reference(k, x);
        },
        State::NumericCharacterReferenceEnd => {
            return reference::numeric_character_reference_end(k);
        },
        _ => {},
    }
    let c = consume(k, x);
    match k.state {
        State::Data => text::data(k, c),
        State::Rcdata => text::rcdata(k, c),
        State::Rawtext => text::rawtext(k, c),
        State::ScriptData => script::script_data(k, c),
        State::Plaintext => text::plaintext(k, c),
        State::TagOpen => tag::tag_open(k, c),
        State::EndTagOpen => tag::end_tag_open(k, c),
        State::TagName => tag::tag_name(k, c),
        State::RcdataLessThanSign => text::rcdata_less_than_sign(k, c),
        State::RcdataEndTagOpen => text::rcdata_end_tag_open(k, c),
        State::RcdataEndTagName => text::rcdata_end_tag_name(k, c),
        State::RawtextLessThanSign => text::rawtext_less_than_sign(k, c),
        State::RawtextEndTagOpen => text::rawtext_end_tag_open(k, c),
        State::RawtextEndTagName => text::rawtext_end_tag_name(k, c),
        State::ScriptDataLessThanSign => script::script_data_less_than_sign(k, c),
        State::ScriptDataEndTagOpen => script::script_data_end_tag_open(k, c),
        State::ScriptDataEndTagName => script::script_data_end_tag_name(k, c),
        State::ScriptDataEscapeStart => script::script_data_escape_start(k, c),
        State::ScriptDataEscapeStartDash => script::script_data_escape_start_dash(k, c),
        State::ScriptDataEscaped => script::script_data_escaped(k, c),
        State::ScriptDataEscapedDash => script::script_data_escaped_dash(k, c),
        State::ScriptDataEscapedDashDash => script::script_data_escaped_dash_dash(k, c),
        State::ScriptDataEscapedLessThanSign => script::script_data_escaped_less_than_sign(k, c),
        State::ScriptDataEscapedEndTagOpen => script::script_data_escaped_end_tag_open(k, c),
        State::ScriptDataEscapedEndTagName => script::script_data_escaped_end_tag_name(k, c),
        State::ScriptDataDoubleEscapeStart => script::script_data_double_escape_start(k, c),
        State::ScriptDataDoubleEscaped => script::script_data_double_escaped(k, c),
        State::ScriptDataDoubleEscapedDash => script::script_data_double_escaped_dash(k, c),
        State::ScriptDataDoubleEscapedDashDash => script::script_data_double_escaped_dash_dash(k, c),
        State::ScriptDataDoubleEscapedLessThanSign => script::script_data_double_escaped_less_than_sign(k, c),
        State::ScriptDataDoubleEscapeEnd => script::script_data_double_escape_end(k, c),
        State::BeforeAttributeName => tag::before_attribute_name(k, c),
        State::AttributeName => tag::attribute_name(k, c),
        State::AfterAttributeName => tag::after_attribute_name(k, c),
        State::BeforeAttributeValue => tag::before_attribute_value(k, c),
        State::AttributeValueDoubleQuoted => tag::attribute_value_double_quoted(k, c),
        State::AttributeValueSingleQuoted => tag::attribute_value_single_quoted(k, c),
        State::AttributeValueUnquoted => tag::attribute_value_unquoted(k, c),
        State::AfterAttributeValueQuoted => tag::after_attribute_value_quoted(k, c),
        State::SelfClosingStartTag => tag::self_closing_start_tag(k, c),
        State::BogusComment => comment::bogus_comment(k, c),
        State::CommentStart => comment::comment_start(k, c),
        State::CommentStartDash => comment::comment_start_dash(k, c),
        State::Comment => comment::comment(k, c),
        State::CommentLessThanSign => comment::comment_less_than_sign(k, c),
        State::CommentLessThanSignBang => comment::comment_less_than_sign_bang(k, c),
        State::CommentLessThanSignBangDash => comment::comment_less_than_sign_bang_dash(k, c),
        State::CommentLessThanSignBangDashDash => comment::comment_less_than_sign_bang_dash_dash(k, c),
        State::CommentEndDash => comment::comment_end_dash(k, c),
        State::CommentEnd => comment::comment_end(k, c),
        State::CommentEndBang => comment::comment_end_bang(k, c),
        State::Doctype => doctype::doctype(k, c),
        State::BeforeDoctypeName => doctype::before_doctype_name(k, c),
        State::DoctypeName => doctype::doctype_name(k, c),
        State::AfterDoctypeName => doctype::after_doctype_name(k, c, x),
        State::AfterDoctypePublicKeyword => doctype::after_doctype_public_keyword(k, c),
        State::BeforeDoctypePublicIdentifier => doctype::before_doctype_public_identifier(k, c),
        State::DoctypePublicIdentifierDoubleQuoted => doctype::doctype_public_identifier_double_quoted(k, c),
        State::DoctypePublicIdentifierSingleQuoted => doctype::doctype_public_identifier_single_quoted(k, c),
        State::AfterDoctypePublicIdentifier => doctype::after_doctype_public_identifier(k, c),
        State::BetweenDoctypePublicAndSystemIdentifiers => doctype::between_doctype_public_and_system_identifiers(k, c),
        State::AfterDoctypeSystemKeyword => doctype::after_doctype_system_keyword(k, c),
        State::BeforeDoctypeSystemIdentifier => doctype::before_doctype_system_identifier(k, c),
        State::DoctypeSystemIdentifierDoubleQuoted => doctype::doctype_system_identifier_double_quoted(k, c),
        State::DoctypeSystemIdentifierSingleQuoted => doctype::doctype_system_identifier_single_quoted(k, c),
        State::AfterDoctypeSystemIdentifier => doctype::after_doctype_system_identifier(k, c),
        State::BogusDoctype => doctype::bogus_doctype(k, c),
        State::CdataSection => comment::cdata_section(k, c),
        State::CdataSectionBracket => comment::cdata_section_bracket(k, c),
        State::CdataSectionEnd => comment::cdata_section_end(k, c),
        State::ProcessingInstructionOpen => instruction::processing_instruction_open(k, c),
        State::ProcessingInstructionTarget => instruction::processing_instruction_target(k, c),
        State::AfterProcessingInstructionTarget => instruction::after_processing_instruction_target(k, c),
        State::ProcessingInstructionData => instruction::processing_instruction_data(k, c),
        State::ProcessingInstructionQuestionable => instruction::processing_instruction_questionable(k, c),
        State::CharacterReference => reference::character_reference(k, c),
        State::AmbiguousAmpersand => reference::ambiguous_ampersand(k, c),
        State::NumericCharacterReference => reference::numeric_character_reference(k, c),
        State::HexadecimalCharacterReferenceStart => reference::hexadecimal_character_reference_start(k, c),
        State::HexadecimalCharacterReference => reference::hexadecimal_character_reference(k, c),
        State::DecimalCharacterReference => reference::decimal_character_reference(k, c),
        // Those three.
        State::MarkupDeclarationOpen | State::NamedCharacterReference | State::NumericCharacterReferenceEnd => {},
    }
}

pub(crate) fn content_state(c: Content) -> (r: State)
    ensures
        r == spec::content_state(c),
{
    match c {
        Content::Data => State::Data,
        Content::Rcdata => State::Rcdata,
        Content::Rawtext => State::Rawtext,
        Content::ScriptData => State::ScriptData,
        Content::Plaintext => State::Plaintext,
        Content::CdataSection => State::CdataSection,
    }
}

/// The tokenizer before its first step.
pub(crate) fn initial(start: &StartX) -> (k: Tok)
    ensures
        k.v() == spec::initial(start_view(*start)),
        k.ready(),
        k.psi() <= 2 * size(0, *start),
{
    let ghost mut cost: nat = 0;
    let last_start_tag = match &start.last_start_tag {
        Some(s) => {
            let mut t: Vec<u32> = Vec::new();
            let Ghost(c) = append(&mut t, s);
            proof {
                assert(t@ =~= s@);
                cost = c;
            }
            Some(t)
        },
        None => None,
    };
    let k = Tok {
        state: content_state(start.content),
        return_state: State::Data,
        pos: 0,
        checked: 0,
        cur: Cur::None,
        duplicate: false,
        last_start_tag,
        buffer: Vec::new(),
        code: 0,
        foreign: start.foreign,
        emitted: Vec::new(),
        text: Vec::new(),
        errors: Vec::new(),
        done: false,
        full_code: Ghost(0),
        broken: Ghost(false),
        cost: Ghost(cost),
        owed: Ghost(0),
    };
    proof {
        assert(k.v().emitted =~= Seq::empty());
        assert(k.v().errors =~= Seq::empty());
        assert(k.v().temporary_buffer =~= Seq::empty());
    }
    k
}

/// How many steps are left at most. `interp::total` proves that each one lowers it.
pub(crate) open spec fn left(x: Seq<u32>, t: Tokenizer) -> int {
    5 * (x.len() - t.pos) + rank(t.state, t.next(x))
}

/// The tokens of the characters `x`, whose newlines are normalized.
#[allow(non_shorthand_field_patterns)]
fn run(x: &[u32], start: &StartX) -> (r: (OutcomeX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        ({
            let t = outcome(spec::machine(x@), spec::initial(start_view(*start)));
            t is Some && r.0 is Tokens && outcome_view(r.0) == spec::Outcome::Tokens(t->Some_0.emitted, t->Some_0.errors)
        }),
        r.1@ <= STEP_C * (5 * x@.len() + 5) + 2 * size(0, *start),
{
    hide(spec::turn);
    let mut k = initial(start);
    let ghost m = spec::machine(x@);
    let ghost first = k.v();
    let ghost most = STEP_C * (5 * x@.len() + 5) + 2 * size(0, *start);
    while !k.done
        invariant
            x@.len() <= usize::MAX / 2,
            m == spec::machine(x@),
            if k.done {
                &&& k.inv()
                &&& outcome(m, first) == Some(k.v())
                &&& k.psi() <= most
            } else {
                &&& k.ready()
                &&& runs(x@, k.v())
                &&& outcome(m, first) == outcome(m, k.v())
                &&& k.psi() + STEP_C * (left(x@, k.v()) + 1) <= most
            },
        decreases
            if k.done {
                0
            } else {
                left(x@, k.v()) + 1
            },
    {
        let ghost v = k.v();
        turn(&mut k, x);
        proof {
            k.cost@ = k.cost@ + 1;
            lemma_turn(x@, v);
            lemma_go(m, v);
            lemma_done(m, v);
            assert(m(v) == spec::tokenizer_step(x@, v));
        }
    }
    let Tok { emitted, errors, cost, .. } = k;
    (OutcomeX::Tokens(emitted, errors), cost)
}

/// The tokens and parse errors of the characters `x`.
pub fn tokenize_characters(x: &[u32], start: &StartX) -> (r: (OutcomeX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        contract(spec::spec_characters(x@, start_view(*start)), size(x@.len(), *start), r.0, r.1@),
{
    let (y, Ghost(c1)) = preprocess(x);
    let (r, Ghost(c2)) = run(&y, start);
    proof {
        lemma_work(size(x@.len(), *start), c1 + c2);
    }
    (r, Ghost(c1 + c2))
}

/// The tokens and parse errors of the bytes `x`, which are read as UTF-8.
pub fn tokenize(x: &[u8], start: &StartX) -> (r: (OutcomeX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        contract(spec::spec_bytes(x@, start_view(*start)), size(x@.len(), *start), r.0, r.1@),
{
    if is_utf16(x) {
        proof {
            lemma_work(size(x@.len(), *start), 1);
        }
        return (OutcomeX::Unsupported(Unsupported::Encoding), Ghost(1));
    }
    let (y, Ghost(c0)) = decode(x);
    let (z, Ghost(c1)) = preprocess(&y);
    let (r, Ghost(c2)) = run(&z, start);
    proof {
        lemma_work(size(x@.len(), *start), c0 + c1 + c2);
    }
    (r, Ghost(c0 + c1 + c2))
}

/// Linear work is within T4b's bound.
proof fn lemma_work(n: nat, steps: nat)
    requires
        steps <= TOKENIZE_WORK_C * (n + 1),
    ensures
        t4b_work(n, steps),
{
    let a = TOKENIZE_WORK_C as nat * (n + 1);
    assert(a <= a * (lg(n) + 1)) by (nonlinear_arith);
}

/// **The spec is total**, as `theorems::spec_total` states it.
pub proof fn lemma_spec_total()
    ensures
        spec_total(),
{
    assert forall|x: Seq<u32>, s: spec::Start| #[trigger] spec::spec_characters(x, s) is Some by {
        characters_total(x, s);
    }
    assert forall|x: Seq<u8>, s: spec::Start| #[trigger] spec::spec_bytes(x, s) is Some by {
        bytes_total(x, s);
    }
}

} // verus!
