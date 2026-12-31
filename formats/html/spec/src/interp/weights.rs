//! The tokens together are no larger than a constant times the input: what the tokenizer has emitted, what
//! it is still making, and three for each character that is left never grow
//! (`formats/html/docs/0004-tree-theorems.md`, section 7).

#[cfg(verus_only)]
use crate::entities::{longest, name, rows, stands_for};
#[cfg(verus_only)]
use crate::interp::grown::{tag_size, token_size};
#[cfg(verus_only)]
use crate::interp::lengths::tag_attributes_size;
#[cfg(verus_only)]
use crate::interp::modes::text_state;
#[cfg(verus_only)]
use crate::interp::total::{consumed, ends_name, runs};
#[cfg(verus_only)]
use crate::outcome::{Start, initial, turn};
#[cfg(verus_only)]
use crate::tokenizer::*;
#[cfg(verus_only)]
use crate::{comment, doctype, instruction, reference, script, tag, text};
use vstd::prelude::*;

verus! {

/// The sizes of the tokens `s` together.
pub open spec fn tokens_size(s: Seq<Token>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        tokens_size(s.drop_last()) + token_size(s.last())
    }
}

pub broadcast proof fn lemma_tokens_push(s: Seq<Token>, t: Token)
    ensures
        #[trigger] tokens_size(s.push(t)) == tokens_size(s) + token_size(t),
{
    assert(s.push(t).drop_last() =~= s);
}

pub broadcast proof fn lemma_tokens_none(s: Seq<Token>)
    ensures
        s.len() == 0 ==> #[trigger] tokens_size(s) == 0,
{
}

pub broadcast proof fn lemma_tokens_characters(s: Seq<Token>, c: Seq<u32>)
    ensures
        #[trigger] tokens_size(s + characters(c)) == tokens_size(s) + c.len(),
    decreases c.len(),
{
    if c.len() == 0 {
        assert(s + characters(c) =~= s);
    } else {
        lemma_tokens_characters(s, c.drop_last());
        assert((s + characters(c)).drop_last() =~= s + characters(c.drop_last()));
    }
}

broadcast proof fn lemma_attributes_none(a: Seq<Attribute>)
    ensures
        a.len() == 0 ==> #[trigger] tag_attributes_size(a) == 0,
{
}

broadcast proof fn lemma_attributes_push(a: Seq<Attribute>, x: Attribute)
    ensures
        #[trigger] tag_attributes_size(a.push(x)) == tag_attributes_size(a) + 1 + x.name.len() + x.value.len(),
{
    assert(a.push(x).drop_last() =~= a);
}

broadcast proof fn lemma_attributes_last(a: Seq<Attribute>)
    requires
        a.len() > 0,
    ensures
        tag_attributes_size(a) == #[trigger] tag_attributes_size(a.drop_last()) + 1 + a.last().name.len() + a.last().value.len(),
{
}

broadcast group sizes {
    lemma_tokens_push,
    lemma_tokens_none,
    lemma_tokens_characters,
    lemma_attributes_none,
    lemma_attributes_push,
}

/// The state still works on the current token.
spec fn token_live(t: Tokenizer) -> bool {
    match t.state {
        State::TagName
        | State::BeforeAttributeName
        | State::AttributeName
        | State::AfterAttributeName
        | State::BeforeAttributeValue
        | State::AttributeValueDoubleQuoted
        | State::AttributeValueSingleQuoted
        | State::AttributeValueUnquoted
        | State::AfterAttributeValueQuoted
        | State::SelfClosingStartTag
        | State::RcdataEndTagName
        | State::RawtextEndTagName
        | State::ScriptDataEndTagName
        | State::ScriptDataEscapedEndTagName
        | State::BogusComment
        | State::CommentStart
        | State::CommentStartDash
        | State::Comment
        | State::CommentLessThanSign
        | State::CommentLessThanSignBang
        | State::CommentLessThanSignBangDash
        | State::CommentLessThanSignBangDashDash
        | State::CommentEndDash
        | State::CommentEnd
        | State::CommentEndBang
        | State::DoctypeName
        | State::AfterDoctypeName
        | State::AfterDoctypePublicKeyword
        | State::BeforeDoctypePublicIdentifier
        | State::DoctypePublicIdentifierDoubleQuoted
        | State::DoctypePublicIdentifierSingleQuoted
        | State::AfterDoctypePublicIdentifier
        | State::BetweenDoctypePublicAndSystemIdentifiers
        | State::AfterDoctypeSystemKeyword
        | State::BeforeDoctypeSystemIdentifier
        | State::DoctypeSystemIdentifierDoubleQuoted
        | State::DoctypeSystemIdentifierSingleQuoted
        | State::AfterDoctypeSystemIdentifier
        | State::BogusDoctype
        | State::AfterProcessingInstructionTarget
        | State::ProcessingInstructionData
        | State::ProcessingInstructionQuestionable => true,
        State::CharacterReference
        | State::NamedCharacterReference
        | State::AmbiguousAmpersand
        | State::NumericCharacterReference
        | State::HexadecimalCharacterReferenceStart
        | State::HexadecimalCharacterReference
        | State::DecimalCharacterReference
        | State::NumericCharacterReferenceEnd => t.in_attribute(),
        _ => false,
    }
}

/// The state still works on the temporary buffer, and can turn it into tokens.
spec fn buffer_live(s: State) -> bool {
    match s {
        State::RcdataEndTagOpen
        | State::RcdataEndTagName
        | State::RawtextEndTagOpen
        | State::RawtextEndTagName
        | State::ScriptDataEndTagOpen
        | State::ScriptDataEndTagName
        | State::ScriptDataEscapedEndTagOpen
        | State::ScriptDataEscapedEndTagName
        | State::ProcessingInstructionOpen
        | State::ProcessingInstructionTarget
        | State::NamedCharacterReference
        | State::NumericCharacterReference
        | State::HexadecimalCharacterReferenceStart
        | State::HexadecimalCharacterReference
        | State::DecimalCharacterReference
        | State::NumericCharacterReferenceEnd => true,
        _ => false,
    }
}

/// What the state can add for characters that it has consumed and not written anywhere yet.
spec fn owed(s: State, c: Option<u32>) -> nat {
    match s {
        // Another attribute can start only if the name does not end here.
        State::AfterAttributeName => if ends_name(c) {
            0
        } else {
            2
        },
        State::BeforeAttributeName
        | State::AfterAttributeValueQuoted
        | State::SelfClosingStartTag => 2,
        State::AttributeName => 1,
        State::CharacterReference
        | State::RcdataEndTagOpen
        | State::RawtextEndTagOpen
        | State::ScriptDataEndTagOpen
        | State::ScriptDataEscapedEndTagOpen
        | State::CommentEndBang => 3,
        State::NamedCharacterReference
        | State::EndTagOpen
        | State::RcdataEndTagName
        | State::RawtextEndTagName
        | State::ScriptDataEndTagName
        | State::ScriptDataEscapedEndTagName
        | State::CommentEnd
        | State::CommentLessThanSignBangDashDash
        | State::ProcessingInstructionOpen
        | State::ProcessingInstructionTarget
        | State::CdataSectionEnd => 2,
        State::TagOpen
        | State::RcdataLessThanSign
        | State::RawtextLessThanSign
        | State::ScriptDataLessThanSign
        | State::ScriptDataEscapedLessThanSign
        | State::CommentStartDash
        | State::CommentEndDash
        | State::CommentLessThanSignBangDash
        | State::CdataSectionBracket
        | State::MarkupDeclarationOpen
        | State::ProcessingInstructionQuestionable
        | State::Doctype
        | State::BeforeDoctypeName
        | State::NumericCharacterReference
        | State::HexadecimalCharacterReferenceStart
        | State::HexadecimalCharacterReference
        | State::DecimalCharacterReference
        | State::NumericCharacterReferenceEnd => 1,
        _ => 0,
    }
}

/// What the tokenizer has made and can still make.
pub closed spec fn stock(x: Seq<u32>, t: Tokenizer) -> int {
    tokens_size(t.emitted) + (if token_live(t) && t.current is Some {
        token_size(t.current->Some_0)
    } else {
        0
    }) + (if buffer_live(t.state) {
        t.temporary_buffer.len()
    } else {
        0
    }) + owed(t.state, t.next(x)) + 3 * (x.len() - t.pos)
}

/// `u` comes one step after `t`, and the stock has not grown, except by the end of the file.
pub open spec fn spends(x: Seq<u32>, t: Tokenizer, u: Tokenizer) -> bool {
    if u.emitted.len() > 0 && u.emitted.last() is EndOfFile {
        tokens_size(u.emitted) <= stock(x, t) + 1
    } else {
        stock(x, u) <= stock(x, t)
    }
}

} // verus!

/// For each state that consumes a character first. Each is its own lemma, so that the solver sees one state
/// at a time.
macro_rules! spending {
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
                        spends(x, t, $module::$f(k, t.next(x))),
                {
                    hide(tokens_size);
                    hide(tag_attributes_size);
                    broadcast use sizes;
                    reveal_strlit("<");
                    reveal_strlit("!");
                    reveal_strlit("-");
                    reveal_strlit("--");
                    reveal_strlit("--!");
                    if let Some(tag) = t.tag() {
                        if tag.attributes.len() > 0 {
                            lemma_attributes_last(tag.attributes);
                        }
                    }
                }
            )*
        }
    };
}

spending! {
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
        spends(x, t, comment::markup_declaration_open(t, x)),
{
    broadcast use sizes;
    reveal_strlit("--");
    reveal_strlit("[CDATA[");
    reveal_strlit("DOCTYPE");
}

proof fn lemma_after_doctype_name(x: Seq<u32>, t: Tokenizer, k: Tokenizer)
    requires
        runs(x, t),
        t.emitted.len() == 0,
        t.state is AfterDoctypeName,
        consumed(t, k),
    ensures
        spends(x, t, doctype::after_doctype_name(k, t.next(x), x)),
{
    broadcast use sizes;
}

proof fn lemma_named_character_reference(x: Seq<u32>, t: Tokenizer)
    requires
        runs(x, t),
        t.emitted.len() == 0,
        t.state is NamedCharacterReference,
    ensures
        spends(x, t, reference::named_character_reference(t, x)),
{
    hide(tokens_size);
    hide(tag_attributes_size);
    broadcast use sizes;
    if let Some(tag) = t.tag() {
        if tag.attributes.len() > 0 {
            lemma_attributes_last(tag.attributes);
        }
    }
    if let Some(row) = longest(x, t.pos, rows()) {
        crate::entities::lemma_stands_for(row);
    }
}

proof fn lemma_numeric_character_reference_end(x: Seq<u32>, t: Tokenizer)
    requires
        runs(x, t),
        t.emitted.len() == 0,
        t.state is NumericCharacterReferenceEnd,
    ensures
        spends(x, t, reference::numeric_character_reference_end(t)),
{
    hide(tokens_size);
    hide(tag_attributes_size);
    broadcast use sizes;
    if let Some(tag) = t.tag() {
        if tag.attributes.len() > 0 {
            lemma_attributes_last(tag.attributes);
        }
    }
}

/// No state makes more than it has.
pub proof fn lemma_spends(x: Seq<u32>, t: Tokenizer)
    requires
        runs(x, t),
        t.emitted.len() == 0,
    ensures
        spends(x, t, turn(x, t)),
{
    let k = t.consume(x);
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

/// The tokens that wait are a part of the stock.
pub proof fn lemma_stock(x: Seq<u32>, t: Tokenizer)
    requires
        t.pos <= x.len(),
    ensures
        tokens_size(t.emitted) <= stock(x, t),
{
}

/// The tree builder takes tokens and can switch to a state for text, which has nothing to work on.
pub proof fn lemma_stock_switched(x: Seq<u32>, t: Tokenizer, u: Tokenizer)
    requires
        u == (Tokenizer { state: u.state, emitted: u.emitted, ..t }),
        u.state == t.state || text_state(u.state) || u.state is Plaintext,
    ensures
        stock(x, u) - tokens_size(u.emitted) <= stock(x, t) - tokens_size(t.emitted),
{
}

pub proof fn lemma_stock_foreign(x: Seq<u32>, t: Tokenizer, u: Tokenizer)
    requires
        u == (Tokenizer { foreign: u.foreign, ..t }),
    ensures
        stock(x, u) == stock(x, t),
{
}

/// At the start, the stock is the input.
pub proof fn lemma_stock_start(x: Seq<u32>, s: Start)
    ensures
        stock(x, initial(s)) == 3 * x.len(),
{
}

} // verus!
