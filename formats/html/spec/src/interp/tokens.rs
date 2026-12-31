//! What the tokenizer emits in one step, for the tree builder: a start tag only as the last token, and in
//! the text of an element only characters, an end tag or the end of the file.

#[cfg(verus_only)]
use crate::chars::*;
#[cfg(verus_only)]
use crate::interp::total::*;
#[cfg(verus_only)]
use crate::outcome::*;
#[cfg(verus_only)]
use crate::tokenizer::*;
#[cfg(verus_only)]
use crate::{comment, doctype, instruction, reference, script, tag, text};
use vstd::prelude::*;

verus! {

/// The current token is an end tag.
pub open spec fn at_end_tag(t: Tokenizer) -> bool {
    t.current matches Some(Token::EndTag(_))
}

/// The tokenizer reads the text of an element, or the end tag that may end it.
pub open spec fn in_text(t: Tokenizer) -> bool {
    match t.state {
        State::Rcdata
        | State::Rawtext
        | State::ScriptData
        | State::RcdataLessThanSign
        | State::RcdataEndTagOpen
        | State::RawtextLessThanSign
        | State::RawtextEndTagOpen
        | State::ScriptDataLessThanSign
        | State::ScriptDataEndTagOpen
        | State::ScriptDataEscapeStart
        | State::ScriptDataEscapeStartDash
        | State::ScriptDataEscaped
        | State::ScriptDataEscapedDash
        | State::ScriptDataEscapedDashDash
        | State::ScriptDataEscapedLessThanSign
        | State::ScriptDataEscapedEndTagOpen
        | State::ScriptDataDoubleEscapeStart
        | State::ScriptDataDoubleEscaped
        | State::ScriptDataDoubleEscapedDash
        | State::ScriptDataDoubleEscapedDashDash
        | State::ScriptDataDoubleEscapedLessThanSign
        | State::ScriptDataDoubleEscapeEnd => true,
        State::RawtextEndTagName
        | State::RcdataEndTagName
        | State::ScriptDataEndTagName
        | State::ScriptDataEscapedEndTagName => at_end_tag(t),
        State::BeforeAttributeName
        | State::AttributeName
        | State::AfterAttributeName
        | State::BeforeAttributeValue
        | State::AttributeValueDoubleQuoted
        | State::AttributeValueSingleQuoted
        | State::AttributeValueUnquoted
        | State::AfterAttributeValueQuoted
        | State::SelfClosingStartTag => at_end_tag(t),
        State::CharacterReference
        | State::NamedCharacterReference
        | State::AmbiguousAmpersand
        | State::NumericCharacterReference
        | State::HexadecimalCharacterReferenceStart
        | State::HexadecimalCharacterReference
        | State::DecimalCharacterReference
        | State::NumericCharacterReferenceEnd => t.return_state is Rcdata || (at_end_tag(t) && !(
        t.return_state is Data)),
        _ => false,
    }
}

/// Only the last token can be a start tag.
pub open spec fn starts_last(s: Seq<Token>) -> bool {
    forall|i: int| 0 <= i < s.len() - 1 ==> !(#[trigger] s[i] is StartTag)
}

/// Characters, and at the end perhaps an end tag or the end of the file.
pub open spec fn text_tokens(s: Seq<Token>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() - 1 ==> #[trigger] s[i] is Character
    &&& s.len() > 0 ==> s.last() is Character || s.last() is EndTag || s.last() is EndOfFile
}

/// The text ends with the last token.
pub open spec fn text_ends(s: Seq<Token>) -> bool {
    s.len() > 0 && !(s.last() is Character)
}

/// What `u`, the step after `t`, has emitted.
pub open spec fn emits(t: Tokenizer, u: Tokenizer) -> bool {
    &&& starts_last(u.emitted)
    &&& in_text(t) ==> text_tokens(u.emitted) && (in_text(u) || text_ends(u.emitted))
}

} // verus!

/// For each state that consumes a character first: what its function emits.
macro_rules! emitting {
    ($($lemma:ident: $state:ident, $module:ident::$f:ident;)*) => {
        verus! {
            $(
                proof fn $lemma(x: Seq<u32>, t: Tokenizer, k: Tokenizer)
                    requires
                        runs(x, t),
                        t.emitted.len() == 0,
                        t.state is $state,
                        consumed(t, k),
                    ensures
                        emits(t, $module::$f(k, t.next(x))),
                {
                }
            )*
        }
    };
}

emitting! {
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
        t.emitted.len() == 0,
        t.state is MarkupDeclarationOpen,
    ensures
        emits(t, comment::markup_declaration_open(t, x)),
{
}

proof fn lemma_after_doctype_name(x: Seq<u32>, t: Tokenizer, k: Tokenizer)
    requires
        runs(x, t),
        t.emitted.len() == 0,
        t.state is AfterDoctypeName,
        consumed(t, k),
    ensures
        emits(t, doctype::after_doctype_name(k, t.next(x), x)),
{
}

proof fn lemma_named_character_reference(x: Seq<u32>, t: Tokenizer)
    requires
        runs(x, t),
        t.emitted.len() == 0,
        t.state is NamedCharacterReference,
    ensures
        emits(t, reference::named_character_reference(t, x)),
{
}

proof fn lemma_numeric_character_reference_end(x: Seq<u32>, t: Tokenizer)
    requires
        runs(x, t),
        t.emitted.len() == 0,
        t.state is NumericCharacterReferenceEnd,
    ensures
        emits(t, reference::numeric_character_reference_end(t)),
{
}

/// Every state emits only what the tree builder can take.
pub proof fn lemma_emits(x: Seq<u32>, t: Tokenizer)
    requires
        runs(x, t),
        t.emitted.len() == 0,
    ensures
        emits(t, turn(x, t)),
{
    let k = t.consume(x);
    lemma_consumed(x, t);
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

proof fn lemma_consumed(x: Seq<u32>, t: Tokenizer)
    ensures
        consumed(t, t.consume(x)),
{
}

} // verus!
