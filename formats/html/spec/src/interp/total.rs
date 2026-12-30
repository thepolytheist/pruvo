//! The tokenizer is total: for every input it ends, and nothing that the standard asks for is missing
//! on the way (`formats/html/docs/0001-scope.md`, section 6).
//!
//! [`fits`] says what each state needs, such as a current tag token in the tag name state, and [`rank`]
//! orders the states so that every step either consumes a character or goes down. [`lemma_turn`]
//! proves both for every state, one at a time, and [`lemma_total`] runs the machine by induction.

#[cfg(verus_only)]
use crate::chars::*;
#[cfg(verus_only)]
use crate::entities::{has_at, longest, name, rows};
#[cfg(verus_only)]
use crate::input::preprocess;
#[cfg(verus_only)]
use crate::outcome::*;
#[cfg(verus_only)]
use crate::tokenizer::*;
#[cfg(verus_only)]
use crate::{comment, doctype, instruction, reference, script, tag, text};
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_core::interp::machine::{lemma_done, lemma_go};
#[cfg(verus_only)]
use pruvo_core::machine::{Next, outcome};
use vstd::prelude::*;

verus! {

/// The current token is a tag.
pub open spec fn has_tag(t: Tokenizer) -> bool {
    t.tag() is Some
}

/// The current token is a tag with a current attribute.
pub open spec fn has_attribute(t: Tokenizer) -> bool {
    t.tag() is Some && t.tag()->Some_0.attributes.len() > 0
}

/// The current token is a comment.
pub open spec fn has_comment(t: Tokenizer) -> bool {
    t.current matches Some(Token::Comment(_))
}

/// The current token is a processing instruction.
pub open spec fn has_instruction(t: Tokenizer) -> bool {
    t.current matches Some(Token::ProcessingInstruction { .. })
}

/// The current token is a DOCTYPE.
pub open spec fn has_doctype(t: Tokenizer) -> bool {
    t.current matches Some(Token::Doctype(_))
}

/// The states to which a character reference returns, with what they need.
pub open spec fn returns(t: Tokenizer) -> bool {
    match t.return_state {
        State::Data | State::Rcdata => true,
        State::AttributeValueDoubleQuoted
        | State::AttributeValueSingleQuoted
        | State::AttributeValueUnquoted => has_attribute(t),
        _ => false,
    }
}

/// What the state of `t` needs is there.
pub open spec fn fits(t: Tokenizer) -> bool {
    match t.state {
        State::TagName
        | State::BeforeAttributeName
        | State::AfterAttributeName
        | State::AfterAttributeValueQuoted
        | State::SelfClosingStartTag
        | State::RcdataEndTagName
        | State::RawtextEndTagName
        | State::ScriptDataEndTagName
        | State::ScriptDataEscapedEndTagName => has_tag(t),
        State::AttributeName
        | State::BeforeAttributeValue
        | State::AttributeValueDoubleQuoted
        | State::AttributeValueSingleQuoted
        | State::AttributeValueUnquoted => has_attribute(t),
        State::BogusComment
        | State::CommentStart
        | State::CommentStartDash
        | State::Comment
        | State::CommentLessThanSign
        | State::CommentLessThanSignBang
        | State::CommentLessThanSignBangDash
        | State::CommentLessThanSignBangDashDash
        | State::CommentEndDash
        | State::CommentEnd
        | State::CommentEndBang => has_comment(t),
        State::DoctypeName => t.current matches Some(Token::Doctype(d)) && d.name is Some,
        State::DoctypePublicIdentifierDoubleQuoted
        | State::DoctypePublicIdentifierSingleQuoted => t.current matches Some(Token::Doctype(d))
            && d.public is Some,
        State::DoctypeSystemIdentifierDoubleQuoted
        | State::DoctypeSystemIdentifierSingleQuoted => t.current matches Some(Token::Doctype(d))
            && d.system is Some,
        State::AfterDoctypeName
        | State::AfterDoctypePublicKeyword
        | State::BeforeDoctypePublicIdentifier
        | State::AfterDoctypePublicIdentifier
        | State::BetweenDoctypePublicAndSystemIdentifiers
        | State::AfterDoctypeSystemKeyword
        | State::BeforeDoctypeSystemIdentifier
        | State::AfterDoctypeSystemIdentifier
        | State::BogusDoctype => has_doctype(t),
        State::AfterProcessingInstructionTarget
        | State::ProcessingInstructionData
        | State::ProcessingInstructionQuestionable => has_instruction(t),
        State::CharacterReference
        | State::NamedCharacterReference
        | State::AmbiguousAmpersand
        | State::NumericCharacterReference
        | State::HexadecimalCharacterReferenceStart
        | State::HexadecimalCharacterReference
        | State::DecimalCharacterReference
        | State::NumericCharacterReferenceEnd => returns(t),
        _ => true,
    }
}

/// The attribute name state leaves at `c` without consuming it, and the state after it consumes it.
pub open spec fn ends_name(c: Option<u32>) -> bool {
    match c {
        Some(c) => space(c) || c == 0x2F || c == 0x3E,
        None => true,
    }
}

/// How many more steps can come before the next input character `c` is consumed, at most.
pub open spec fn rank(s: State, c: Option<u32>) -> nat {
    match s {
        State::AttributeName => if ends_name(c) {
            1
        } else {
            0
        },
        State::AfterAttributeName => if ends_name(c) {
            0
        } else {
            1
        },
        State::CharacterReference => 4,
        State::NamedCharacterReference
        | State::NumericCharacterReference
        | State::HexadecimalCharacterReferenceStart
        | State::ProcessingInstructionOpen => 3,
        State::HexadecimalCharacterReference
        | State::DecimalCharacterReference
        | State::ProcessingInstructionTarget
        | State::AfterAttributeValueQuoted
        | State::SelfClosingStartTag
        | State::RcdataEndTagOpen
        | State::RawtextEndTagOpen
        | State::ScriptDataEndTagOpen
        | State::ScriptDataEscapedEndTagOpen
        | State::ScriptDataEscapedLessThanSign
        | State::CommentLessThanSignBangDash
        | State::CommentLessThanSignBangDashDash => 2,
        State::Data
        | State::Rcdata
        | State::Rawtext
        | State::ScriptData
        | State::Plaintext
        | State::ScriptDataEscaped
        | State::ScriptDataDoubleEscaped
        | State::TagName
        | State::AttributeValueDoubleQuoted
        | State::AttributeValueSingleQuoted
        | State::AttributeValueUnquoted
        | State::BogusComment
        | State::Comment
        | State::BeforeDoctypeName
        | State::BogusDoctype
        | State::CdataSection
        | State::ProcessingInstructionData => 0,
        _ => 1,
    }
}

/// What holds of the tokenizer before each step.
pub open spec fn runs(x: Seq<u32>, t: Tokenizer) -> bool {
    &&& 0 <= t.pos <= x.len()
    &&& !t.broken
    &&& fits(t)
    // The before attribute name state comes here with no attribute, but only before one of these.
    &&& t.state is AfterAttributeName ==> has_attribute(t) || match t.next(x) {
        Some(c) => c == 0x2F || c == 0x3E,
        None => true,
    }
}

/// `u` is a good place to be one step after `t`: the end, or closer to it.
pub open spec fn advances(x: Seq<u32>, t: Tokenizer, u: Tokenizer) -> bool {
    &&& !u.broken
    &&& {
        ||| u.emitted.len() > 0 && u.emitted.last() is EndOfFile
        ||| {
            &&& runs(x, u)
            &&& u.pos >= t.pos
            &&& u.pos > t.pos || rank(u.state, u.next(x)) < rank(t.state, t.next(x))
        }
    }
}

/// `k` is `t` once it has consumed a character: only its place and its errors have changed.
pub open spec fn consumed(t: Tokenizer, k: Tokenizer) -> bool {
    &&& k.pos == t.pos + 1
    &&& k == Tokenizer { pos: k.pos, checked: k.checked, errors: k.errors, ..t }
}

proof fn lemma_consume(x: Seq<u32>, t: Tokenizer)
    ensures
        consumed(t, t.consume(x)),
{
}

} // verus!

/// For each state that consumes a character first: what its function gives is a step closer to the end.
/// Each is its own lemma, so that the solver sees one state at a time.
macro_rules! advancing {
    ($($lemma:ident: $state:ident, $module:ident::$f:ident;)*) => {
        verus! {
            $(
                proof fn $lemma(x: Seq<u32>, t: Tokenizer, k: Tokenizer)
                    requires
                        runs(x, t),
                        t.state is $state,
                        consumed(t, k),
                    ensures
                        advances(x, t, $module::$f(k, t.next(x))),
                {
                }
            )*
        }
    };
}

advancing! {
    lemma_data: Data, text::data;
    lemma_rcdata: Rcdata, text::rcdata;
    lemma_rawtext: Rawtext, text::rawtext;
    lemma_script_data: ScriptData, script::script_data;
    lemma_plaintext: Plaintext, text::plaintext;
    lemma_tag_open: TagOpen, tag::tag_open;
    lemma_end_tag_open: EndTagOpen, tag::end_tag_open;
    lemma_tag_name: TagName, tag::tag_name;
    lemma_rcdata_less_than_sign: RcdataLessThanSign, text::rcdata_less_than_sign;
    lemma_rcdata_end_tag_open: RcdataEndTagOpen, text::rcdata_end_tag_open;
    lemma_rcdata_end_tag_name: RcdataEndTagName, text::rcdata_end_tag_name;
    lemma_rawtext_less_than_sign: RawtextLessThanSign, text::rawtext_less_than_sign;
    lemma_rawtext_end_tag_open: RawtextEndTagOpen, text::rawtext_end_tag_open;
    lemma_rawtext_end_tag_name: RawtextEndTagName, text::rawtext_end_tag_name;
    lemma_script_data_less_than_sign: ScriptDataLessThanSign, script::script_data_less_than_sign;
    lemma_script_data_end_tag_open: ScriptDataEndTagOpen, script::script_data_end_tag_open;
    lemma_script_data_end_tag_name: ScriptDataEndTagName, script::script_data_end_tag_name;
    lemma_script_data_escape_start: ScriptDataEscapeStart, script::script_data_escape_start;
    lemma_script_data_escape_start_dash: ScriptDataEscapeStartDash, script::script_data_escape_start_dash;
    lemma_script_data_escaped: ScriptDataEscaped, script::script_data_escaped;
    lemma_script_data_escaped_dash: ScriptDataEscapedDash, script::script_data_escaped_dash;
    lemma_script_data_escaped_dash_dash: ScriptDataEscapedDashDash, script::script_data_escaped_dash_dash;
    lemma_script_data_escaped_less_than_sign: ScriptDataEscapedLessThanSign, script::script_data_escaped_less_than_sign;
    lemma_script_data_escaped_end_tag_open: ScriptDataEscapedEndTagOpen, script::script_data_escaped_end_tag_open;
    lemma_script_data_escaped_end_tag_name: ScriptDataEscapedEndTagName, script::script_data_escaped_end_tag_name;
    lemma_script_data_double_escape_start: ScriptDataDoubleEscapeStart, script::script_data_double_escape_start;
    lemma_script_data_double_escaped: ScriptDataDoubleEscaped, script::script_data_double_escaped;
    lemma_script_data_double_escaped_dash: ScriptDataDoubleEscapedDash, script::script_data_double_escaped_dash;
    lemma_script_data_double_escaped_dash_dash: ScriptDataDoubleEscapedDashDash, script::script_data_double_escaped_dash_dash;
    lemma_script_data_double_escaped_less_than_sign: ScriptDataDoubleEscapedLessThanSign, script::script_data_double_escaped_less_than_sign;
    lemma_script_data_double_escape_end: ScriptDataDoubleEscapeEnd, script::script_data_double_escape_end;
    lemma_before_attribute_name: BeforeAttributeName, tag::before_attribute_name;
    lemma_attribute_name: AttributeName, tag::attribute_name;
    lemma_after_attribute_name: AfterAttributeName, tag::after_attribute_name;
    lemma_before_attribute_value: BeforeAttributeValue, tag::before_attribute_value;
    lemma_attribute_value_double_quoted: AttributeValueDoubleQuoted, tag::attribute_value_double_quoted;
    lemma_attribute_value_single_quoted: AttributeValueSingleQuoted, tag::attribute_value_single_quoted;
    lemma_attribute_value_unquoted: AttributeValueUnquoted, tag::attribute_value_unquoted;
    lemma_after_attribute_value_quoted: AfterAttributeValueQuoted, tag::after_attribute_value_quoted;
    lemma_self_closing_start_tag: SelfClosingStartTag, tag::self_closing_start_tag;
    lemma_bogus_comment: BogusComment, comment::bogus_comment;
    lemma_comment_start: CommentStart, comment::comment_start;
    lemma_comment_start_dash: CommentStartDash, comment::comment_start_dash;
    lemma_comment: Comment, comment::comment;
    lemma_comment_less_than_sign: CommentLessThanSign, comment::comment_less_than_sign;
    lemma_comment_less_than_sign_bang: CommentLessThanSignBang, comment::comment_less_than_sign_bang;
    lemma_comment_less_than_sign_bang_dash: CommentLessThanSignBangDash, comment::comment_less_than_sign_bang_dash;
    lemma_comment_less_than_sign_bang_dash_dash: CommentLessThanSignBangDashDash, comment::comment_less_than_sign_bang_dash_dash;
    lemma_comment_end_dash: CommentEndDash, comment::comment_end_dash;
    lemma_comment_end: CommentEnd, comment::comment_end;
    lemma_comment_end_bang: CommentEndBang, comment::comment_end_bang;
    lemma_doctype: Doctype, doctype::doctype;
    lemma_before_doctype_name: BeforeDoctypeName, doctype::before_doctype_name;
    lemma_doctype_name: DoctypeName, doctype::doctype_name;
    lemma_after_doctype_public_keyword: AfterDoctypePublicKeyword, doctype::after_doctype_public_keyword;
    lemma_before_doctype_public_identifier: BeforeDoctypePublicIdentifier, doctype::before_doctype_public_identifier;
    lemma_doctype_public_identifier_double_quoted: DoctypePublicIdentifierDoubleQuoted, doctype::doctype_public_identifier_double_quoted;
    lemma_doctype_public_identifier_single_quoted: DoctypePublicIdentifierSingleQuoted, doctype::doctype_public_identifier_single_quoted;
    lemma_after_doctype_public_identifier: AfterDoctypePublicIdentifier, doctype::after_doctype_public_identifier;
    lemma_between_doctype_public_and_system_identifiers: BetweenDoctypePublicAndSystemIdentifiers, doctype::between_doctype_public_and_system_identifiers;
    lemma_after_doctype_system_keyword: AfterDoctypeSystemKeyword, doctype::after_doctype_system_keyword;
    lemma_before_doctype_system_identifier: BeforeDoctypeSystemIdentifier, doctype::before_doctype_system_identifier;
    lemma_doctype_system_identifier_double_quoted: DoctypeSystemIdentifierDoubleQuoted, doctype::doctype_system_identifier_double_quoted;
    lemma_doctype_system_identifier_single_quoted: DoctypeSystemIdentifierSingleQuoted, doctype::doctype_system_identifier_single_quoted;
    lemma_after_doctype_system_identifier: AfterDoctypeSystemIdentifier, doctype::after_doctype_system_identifier;
    lemma_bogus_doctype: BogusDoctype, doctype::bogus_doctype;
    lemma_cdata_section: CdataSection, comment::cdata_section;
    lemma_cdata_section_bracket: CdataSectionBracket, comment::cdata_section_bracket;
    lemma_cdata_section_end: CdataSectionEnd, comment::cdata_section_end;
    lemma_processing_instruction_open: ProcessingInstructionOpen, instruction::processing_instruction_open;
    lemma_processing_instruction_target: ProcessingInstructionTarget, instruction::processing_instruction_target;
    lemma_after_processing_instruction_target: AfterProcessingInstructionTarget, instruction::after_processing_instruction_target;
    lemma_processing_instruction_data: ProcessingInstructionData, instruction::processing_instruction_data;
    lemma_processing_instruction_questionable: ProcessingInstructionQuestionable, instruction::processing_instruction_questionable;
    lemma_character_reference: CharacterReference, reference::character_reference;
    lemma_ambiguous_ampersand: AmbiguousAmpersand, reference::ambiguous_ampersand;
    lemma_numeric_character_reference: NumericCharacterReference, reference::numeric_character_reference;
    lemma_hexadecimal_character_reference_start: HexadecimalCharacterReferenceStart, reference::hexadecimal_character_reference_start;
    lemma_hexadecimal_character_reference: HexadecimalCharacterReference, reference::hexadecimal_character_reference;
    lemma_decimal_character_reference: DecimalCharacterReference, reference::decimal_character_reference;
}

verus! {

proof fn lemma_markup_declaration_open(x: Seq<u32>, t: Tokenizer)
    requires
        runs(x, t),
        t.state is MarkupDeclarationOpen,
    ensures
        advances(x, t, comment::markup_declaration_open(t, x)),
{
    reveal_strlit("--");
    reveal_strlit("[CDATA[");
}

proof fn lemma_after_doctype_name(x: Seq<u32>, t: Tokenizer, k: Tokenizer)
    requires
        runs(x, t),
        t.state is AfterDoctypeName,
        consumed(t, k),
    ensures
        advances(x, t, doctype::after_doctype_name(k, t.next(x), x)),
{
}

proof fn lemma_named_character_reference(x: Seq<u32>, t: Tokenizer)
    requires
        runs(x, t),
        t.state is NamedCharacterReference,
    ensures
        advances(x, t, reference::named_character_reference(t, x)),
{
    lemma_longest(x, t.pos, rows());
}

proof fn lemma_numeric_character_reference_end(x: Seq<u32>, t: Tokenizer)
    requires
        runs(x, t),
        t.state is NumericCharacterReferenceEnd,
    ensures
        advances(x, t, reference::numeric_character_reference_end(t)),
{
}

/// The name that the input has at `i` is in it.
proof fn lemma_longest(x: Seq<u32>, i: int, n: nat)
    ensures
        longest(x, i, n) matches Some(k) ==> has_at(x, i, name(k)),
    decreases n,
{
    if n > 0 {
        lemma_longest(x, i, (n - 1) as nat);
    }
}

/// Every state, with what it needs, does something the standard defines, and gets closer to the end.
pub proof fn lemma_turn(x: Seq<u32>, t: Tokenizer)
    requires
        runs(x, t),
    ensures
        advances(x, t, turn(x, t)),
{
    let k = t.consume(x);
    lemma_consume(x, t);
    match t.state {
        State::Data => lemma_data(x, t, k),
        State::Rcdata => lemma_rcdata(x, t, k),
        State::Rawtext => lemma_rawtext(x, t, k),
        State::ScriptData => lemma_script_data(x, t, k),
        State::Plaintext => lemma_plaintext(x, t, k),
        State::TagOpen => lemma_tag_open(x, t, k),
        State::EndTagOpen => lemma_end_tag_open(x, t, k),
        State::TagName => lemma_tag_name(x, t, k),
        State::RcdataLessThanSign => lemma_rcdata_less_than_sign(x, t, k),
        State::RcdataEndTagOpen => lemma_rcdata_end_tag_open(x, t, k),
        State::RcdataEndTagName => lemma_rcdata_end_tag_name(x, t, k),
        State::RawtextLessThanSign => lemma_rawtext_less_than_sign(x, t, k),
        State::RawtextEndTagOpen => lemma_rawtext_end_tag_open(x, t, k),
        State::RawtextEndTagName => lemma_rawtext_end_tag_name(x, t, k),
        State::ScriptDataLessThanSign => lemma_script_data_less_than_sign(x, t, k),
        State::ScriptDataEndTagOpen => lemma_script_data_end_tag_open(x, t, k),
        State::ScriptDataEndTagName => lemma_script_data_end_tag_name(x, t, k),
        State::ScriptDataEscapeStart => lemma_script_data_escape_start(x, t, k),
        State::ScriptDataEscapeStartDash => lemma_script_data_escape_start_dash(x, t, k),
        State::ScriptDataEscaped => lemma_script_data_escaped(x, t, k),
        State::ScriptDataEscapedDash => lemma_script_data_escaped_dash(x, t, k),
        State::ScriptDataEscapedDashDash => lemma_script_data_escaped_dash_dash(x, t, k),
        State::ScriptDataEscapedLessThanSign => lemma_script_data_escaped_less_than_sign(x, t, k),
        State::ScriptDataEscapedEndTagOpen => lemma_script_data_escaped_end_tag_open(x, t, k),
        State::ScriptDataEscapedEndTagName => lemma_script_data_escaped_end_tag_name(x, t, k),
        State::ScriptDataDoubleEscapeStart => lemma_script_data_double_escape_start(x, t, k),
        State::ScriptDataDoubleEscaped => lemma_script_data_double_escaped(x, t, k),
        State::ScriptDataDoubleEscapedDash => lemma_script_data_double_escaped_dash(x, t, k),
        State::ScriptDataDoubleEscapedDashDash => lemma_script_data_double_escaped_dash_dash(x, t, k),
        State::ScriptDataDoubleEscapedLessThanSign => lemma_script_data_double_escaped_less_than_sign(x, t, k),
        State::ScriptDataDoubleEscapeEnd => lemma_script_data_double_escape_end(x, t, k),
        State::BeforeAttributeName => lemma_before_attribute_name(x, t, k),
        State::AttributeName => lemma_attribute_name(x, t, k),
        State::AfterAttributeName => lemma_after_attribute_name(x, t, k),
        State::BeforeAttributeValue => lemma_before_attribute_value(x, t, k),
        State::AttributeValueDoubleQuoted => lemma_attribute_value_double_quoted(x, t, k),
        State::AttributeValueSingleQuoted => lemma_attribute_value_single_quoted(x, t, k),
        State::AttributeValueUnquoted => lemma_attribute_value_unquoted(x, t, k),
        State::AfterAttributeValueQuoted => lemma_after_attribute_value_quoted(x, t, k),
        State::SelfClosingStartTag => lemma_self_closing_start_tag(x, t, k),
        State::BogusComment => lemma_bogus_comment(x, t, k),
        State::MarkupDeclarationOpen => lemma_markup_declaration_open(x, t),
        State::CommentStart => lemma_comment_start(x, t, k),
        State::CommentStartDash => lemma_comment_start_dash(x, t, k),
        State::Comment => lemma_comment(x, t, k),
        State::CommentLessThanSign => lemma_comment_less_than_sign(x, t, k),
        State::CommentLessThanSignBang => lemma_comment_less_than_sign_bang(x, t, k),
        State::CommentLessThanSignBangDash => lemma_comment_less_than_sign_bang_dash(x, t, k),
        State::CommentLessThanSignBangDashDash => lemma_comment_less_than_sign_bang_dash_dash(x, t, k),
        State::CommentEndDash => lemma_comment_end_dash(x, t, k),
        State::CommentEnd => lemma_comment_end(x, t, k),
        State::CommentEndBang => lemma_comment_end_bang(x, t, k),
        State::Doctype => lemma_doctype(x, t, k),
        State::BeforeDoctypeName => lemma_before_doctype_name(x, t, k),
        State::DoctypeName => lemma_doctype_name(x, t, k),
        State::AfterDoctypeName => lemma_after_doctype_name(x, t, k),
        State::AfterDoctypePublicKeyword => lemma_after_doctype_public_keyword(x, t, k),
        State::BeforeDoctypePublicIdentifier => lemma_before_doctype_public_identifier(x, t, k),
        State::DoctypePublicIdentifierDoubleQuoted => lemma_doctype_public_identifier_double_quoted(x, t, k),
        State::DoctypePublicIdentifierSingleQuoted => lemma_doctype_public_identifier_single_quoted(x, t, k),
        State::AfterDoctypePublicIdentifier => lemma_after_doctype_public_identifier(x, t, k),
        State::BetweenDoctypePublicAndSystemIdentifiers => lemma_between_doctype_public_and_system_identifiers(x, t, k),
        State::AfterDoctypeSystemKeyword => lemma_after_doctype_system_keyword(x, t, k),
        State::BeforeDoctypeSystemIdentifier => lemma_before_doctype_system_identifier(x, t, k),
        State::DoctypeSystemIdentifierDoubleQuoted => lemma_doctype_system_identifier_double_quoted(x, t, k),
        State::DoctypeSystemIdentifierSingleQuoted => lemma_doctype_system_identifier_single_quoted(x, t, k),
        State::AfterDoctypeSystemIdentifier => lemma_after_doctype_system_identifier(x, t, k),
        State::BogusDoctype => lemma_bogus_doctype(x, t, k),
        State::CdataSection => lemma_cdata_section(x, t, k),
        State::CdataSectionBracket => lemma_cdata_section_bracket(x, t, k),
        State::CdataSectionEnd => lemma_cdata_section_end(x, t, k),
        State::ProcessingInstructionOpen => lemma_processing_instruction_open(x, t, k),
        State::ProcessingInstructionTarget => lemma_processing_instruction_target(x, t, k),
        State::AfterProcessingInstructionTarget => lemma_after_processing_instruction_target(x, t, k),
        State::ProcessingInstructionData => lemma_processing_instruction_data(x, t, k),
        State::ProcessingInstructionQuestionable => lemma_processing_instruction_questionable(x, t, k),
        State::CharacterReference => lemma_character_reference(x, t, k),
        State::NamedCharacterReference => lemma_named_character_reference(x, t),
        State::AmbiguousAmpersand => lemma_ambiguous_ampersand(x, t, k),
        State::NumericCharacterReference => lemma_numeric_character_reference(x, t, k),
        State::HexadecimalCharacterReferenceStart => lemma_hexadecimal_character_reference_start(x, t, k),
        State::HexadecimalCharacterReference => lemma_hexadecimal_character_reference(x, t, k),
        State::DecimalCharacterReference => lemma_decimal_character_reference(x, t, k),
        State::NumericCharacterReferenceEnd => lemma_numeric_character_reference_end(x, t),
    }
}

/// The machine ends from every place it can be in.
pub proof fn lemma_total(x: Seq<u32>, t: Tokenizer)
    requires
        runs(x, t),
    ensures
        outcome(machine(x), t) is Some,
    decreases x.len() - t.pos, rank(t.state, t.next(x)),
{
    hide(turn);
    lemma_turn(x, t);
    lemma_done(machine(x), t);
    lemma_go(machine(x), t);
    if let Next::Go(u) = machine(x)(t) {
        lemma_total(x, u);
    }
}

/// **The spec is total**, on characters: every input has an outcome.
pub proof fn characters_total(x: Seq<u32>, s: Start)
    ensures
        spec_characters(x, s) is Some,
{
    hide(turn);
    lemma_total(preprocess(x), initial(s));
}

/// **The spec is total**, on bytes.
pub proof fn bytes_total(x: Seq<u8>, s: Start)
    ensures
        spec_bytes(x, s) is Some,
{
    characters_total(crate::input::decode(x), s);
}

} // verus!
