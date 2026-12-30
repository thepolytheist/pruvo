//! The tokenizer's memory, and each thing that a state can do to it (§13.2.5). The states are in the
//! modules after this one. They read like the standard's text, because every phrase it repeats is a
//! function here:
//!
//! | The standard | Here |
//! |---|---|
//! | "Consume the next input character" | `consume`, done before the state's function is called |
//! | "Switch to the X state" | `switch(State::X)` |
//! | "Reconsume in the X state" | `reconsume(State::X)` |
//! | "This is an X parse error" | `error(Error::X)` |
//! | "Emit the current input character as a character token" | `emit_char(c)` |
//! | "Emit the current tag token", or another | `emit_current()` |
//! | "Emit an end-of-file token" | `emit_eof()` |
//!
//! Where the standard speaks of something that is not there, such as "the current tag token" when the
//! current token is a comment, the tokenizer is `broken`. `interp::total` proves that no input does this.

use crate::errors::Error;
#[cfg(verus_only)]
use crate::input::input_error;
use vstd::prelude::*;

verus! {

/// An attribute of a tag.
pub struct Attribute {
    pub name: Seq<u32>,
    pub value: Seq<u32>,
}

/// A start or end tag token.
pub struct Tag {
    pub name: Seq<u32>,
    pub self_closing: bool,
    pub attributes: Seq<Attribute>,
}

/// A DOCTYPE token. `None` is "missing", which is not the empty string.
pub struct Doctype {
    pub name: Option<Seq<u32>>,
    pub public: Option<Seq<u32>>,
    pub system: Option<Seq<u32>>,
    pub force_quirks: bool,
}

/// What the tokenizer emits.
pub enum Token {
    Doctype(Doctype),
    StartTag(Tag),
    EndTag(Tag),
    Comment(Seq<u32>),
    ProcessingInstruction { target: Seq<u32>, data: Seq<u32> },
    Character(u32),
    EndOfFile,
}

/// The states of §13.2.5.1 to §13.2.5.84, in the standard's order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    Data,
    Rcdata,
    Rawtext,
    ScriptData,
    Plaintext,
    TagOpen,
    EndTagOpen,
    TagName,
    RcdataLessThanSign,
    RcdataEndTagOpen,
    RcdataEndTagName,
    RawtextLessThanSign,
    RawtextEndTagOpen,
    RawtextEndTagName,
    ScriptDataLessThanSign,
    ScriptDataEndTagOpen,
    ScriptDataEndTagName,
    ScriptDataEscapeStart,
    ScriptDataEscapeStartDash,
    ScriptDataEscaped,
    ScriptDataEscapedDash,
    ScriptDataEscapedDashDash,
    ScriptDataEscapedLessThanSign,
    ScriptDataEscapedEndTagOpen,
    ScriptDataEscapedEndTagName,
    ScriptDataDoubleEscapeStart,
    ScriptDataDoubleEscaped,
    ScriptDataDoubleEscapedDash,
    ScriptDataDoubleEscapedDashDash,
    ScriptDataDoubleEscapedLessThanSign,
    ScriptDataDoubleEscapeEnd,
    BeforeAttributeName,
    AttributeName,
    AfterAttributeName,
    BeforeAttributeValue,
    AttributeValueDoubleQuoted,
    AttributeValueSingleQuoted,
    AttributeValueUnquoted,
    AfterAttributeValueQuoted,
    SelfClosingStartTag,
    BogusComment,
    MarkupDeclarationOpen,
    CommentStart,
    CommentStartDash,
    Comment,
    CommentLessThanSign,
    CommentLessThanSignBang,
    CommentLessThanSignBangDash,
    CommentLessThanSignBangDashDash,
    CommentEndDash,
    CommentEnd,
    CommentEndBang,
    Doctype,
    BeforeDoctypeName,
    DoctypeName,
    AfterDoctypeName,
    AfterDoctypePublicKeyword,
    BeforeDoctypePublicIdentifier,
    DoctypePublicIdentifierDoubleQuoted,
    DoctypePublicIdentifierSingleQuoted,
    AfterDoctypePublicIdentifier,
    BetweenDoctypePublicAndSystemIdentifiers,
    AfterDoctypeSystemKeyword,
    BeforeDoctypeSystemIdentifier,
    DoctypeSystemIdentifierDoubleQuoted,
    DoctypeSystemIdentifierSingleQuoted,
    AfterDoctypeSystemIdentifier,
    BogusDoctype,
    CdataSection,
    CdataSectionBracket,
    CdataSectionEnd,
    ProcessingInstructionOpen,
    ProcessingInstructionTarget,
    AfterProcessingInstructionTarget,
    ProcessingInstructionData,
    ProcessingInstructionQuestionable,
    CharacterReference,
    NamedCharacterReference,
    AmbiguousAmpersand,
    NumericCharacterReference,
    HexadecimalCharacterReferenceStart,
    HexadecimalCharacterReference,
    DecimalCharacterReference,
    NumericCharacterReferenceEnd,
}

/// The tokenizer.
pub struct Tokenizer {
    pub state: State,
    /// Where the next input character is. The end of the input counts as a character, so that it can be
    /// reconsumed like any other.
    pub pos: int,
    /// The characters before this place have had their own errors reported ([`input_error`]).
    pub checked: int,
    pub return_state: State,
    /// The current token, if one was created: "the current tag token" and so on.
    pub current: Option<Token>,
    /// The current attribute, which is the last one of the current tag, has the name of an earlier one.
    /// The standard removes it from the tag at once, but goes on writing its value. Here it is removed
    /// when the next attribute starts or the tag is emitted.
    pub duplicate: bool,
    /// The tag name of the last start tag that was emitted.
    pub last_start_tag: Option<Seq<u32>>,
    pub temporary_buffer: Seq<u32>,
    pub character_reference_code: nat,
    /// "There is an adjusted current node and its parser namespace is not the HTML namespace". The tree
    /// builder keeps this.
    pub foreign: bool,
    /// The tokens emitted, and not yet taken by the tree builder.
    pub emitted: Seq<Token>,
    pub errors: Seq<Error>,
    pub broken: bool,
}

/// `tag` with the last attribute's name and value changed to `a`'s.
pub open spec fn with_last(tag: Tag, a: Attribute) -> Tag {
    Tag { attributes: tag.attributes.drop_last().push(a), ..tag }
}

/// One of the first `n` attributes of `tag` has the name `name`.
pub open spec fn has_name(tag: Tag, n: nat, name: Seq<u32>) -> bool
    decreases n,
{
    if n == 0 || n > tag.attributes.len() {
        false
    } else {
        tag.attributes[n - 1].name == name || has_name(tag, (n - 1) as nat, name)
    }
}

/// `s` as character tokens.
pub open spec fn characters(s: Seq<u32>) -> Seq<Token> {
    s.map_values(|c: u32| Token::Character(c))
}

impl Tokenizer {
    // The input.

    /// The next input character of `x`, or `None` at its end.
    pub open spec fn next(self, x: Seq<u32>) -> Option<u32> {
        if 0 <= self.pos < x.len() {
            Some(x[self.pos])
        } else {
            None
        }
    }

    /// Reports the error that the next input character of `x` is, if it is one and this is the first
    /// time that the tokenizer comes to it.
    pub open spec fn check(self, x: Seq<u32>) -> Tokenizer {
        if self.checked <= self.pos < x.len() {
            let t = Tokenizer { checked: self.pos + 1, ..self };
            match input_error(x[self.pos]) {
                Some(e) => t.error(e),
                None => t,
            }
        } else {
            self
        }
    }

    /// "Consume the next input character".
    pub open spec fn consume(self, x: Seq<u32>) -> Tokenizer {
        self.check(x).skip(1)
    }

    /// Consumes `n` characters that the state has looked at already.
    pub open spec fn skip(self, n: int) -> Tokenizer {
        Tokenizer { pos: self.pos + n, ..self }
    }

    // The state.

    pub open spec fn switch(self, s: State) -> Tokenizer {
        Tokenizer { state: s, ..self }
    }

    /// The character just consumed is the next one again.
    pub open spec fn reconsume(self, s: State) -> Tokenizer {
        self.skip(-1).switch(s)
    }

    pub open spec fn set_return_state(self, s: State) -> Tokenizer {
        Tokenizer { return_state: s, ..self }
    }

    // Errors and tokens.

    pub open spec fn error(self, e: Error) -> Tokenizer {
        Tokenizer { errors: self.errors.push(e), ..self }
    }

    pub open spec fn error_if(self, b: bool, e: Error) -> Tokenizer {
        if b {
            self.error(e)
        } else {
            self
        }
    }

    /// The standard asks for something that is not there.
    pub open spec fn fail(self) -> Tokenizer {
        Tokenizer { broken: true, ..self }
    }

    pub open spec fn emit(self, t: Token) -> Tokenizer {
        Tokenizer { emitted: self.emitted.push(t), ..self }
    }

    pub open spec fn emit_char(self, c: u32) -> Tokenizer {
        self.emit(Token::Character(c))
    }

    pub open spec fn emit_chars(self, s: Seq<u32>) -> Tokenizer {
        Tokenizer { emitted: self.emitted + characters(s), ..self }
    }

    pub open spec fn emit_eof(self) -> Tokenizer {
        self.emit(Token::EndOfFile)
    }

    /// "Emit the current token". An end tag with attributes or a self-closing flag is an error (§13.2.5).
    pub open spec fn emit_current(self) -> Tokenizer {
        match self.current {
            Some(Token::StartTag(_)) => {
                let t = self.remove_duplicate();
                match t.current {
                    Some(Token::StartTag(tag)) => Tokenizer {
                        last_start_tag: Some(tag.name),
                        ..t.emit(Token::StartTag(tag))
                    },
                    _ => self.fail(),
                }
            },
            Some(Token::EndTag(_)) => {
                let t = self.remove_duplicate();
                match t.current {
                    Some(Token::EndTag(tag)) => t.error_if(
                        tag.attributes.len() > 0,
                        Error::EndTagWithAttributes,
                    ).error_if(tag.self_closing, Error::EndTagWithTrailingSolidus).emit(
                        Token::EndTag(tag),
                    ),
                    _ => self.fail(),
                }
            },
            Some(t) => self.emit(t),
            None => self.fail(),
        }
    }

    // The current token.

    pub open spec fn create(self, t: Token) -> Tokenizer {
        Tokenizer { current: Some(t), duplicate: false, ..self }
    }

    /// "Create a new start tag token, set its tag name to the empty string".
    pub open spec fn create_start_tag(self) -> Tokenizer {
        self.create(
            Token::StartTag(Tag { name: Seq::empty(), self_closing: false, attributes: Seq::empty() }),
        )
    }

    /// "Create a new end tag token, set its tag name to the empty string".
    pub open spec fn create_end_tag(self) -> Tokenizer {
        self.create(
            Token::EndTag(Tag { name: Seq::empty(), self_closing: false, attributes: Seq::empty() }),
        )
    }

    /// The current tag token, a start or an end tag.
    pub open spec fn tag(self) -> Option<Tag> {
        match self.current {
            Some(Token::StartTag(tag)) => Some(tag),
            Some(Token::EndTag(tag)) => Some(tag),
            _ => None,
        }
    }

    /// The current tag token becomes `tag`, of the same kind.
    pub open spec fn set_tag(self, tag: Tag) -> Tokenizer {
        match self.current {
            Some(Token::StartTag(_)) => Tokenizer { current: Some(Token::StartTag(tag)), ..self },
            Some(Token::EndTag(_)) => Tokenizer { current: Some(Token::EndTag(tag)), ..self },
            _ => self.fail(),
        }
    }

    /// "Append … to the current tag token's tag name".
    pub open spec fn append_tag_name(self, c: u32) -> Tokenizer {
        match self.tag() {
            Some(tag) => self.set_tag(Tag { name: tag.name.push(c), ..tag }),
            None => self.fail(),
        }
    }

    /// "Set the self-closing flag of the current tag token".
    pub open spec fn set_self_closing(self) -> Tokenizer {
        match self.tag() {
            Some(tag) => self.set_tag(Tag { self_closing: true, ..tag }),
            None => self.fail(),
        }
    }

    /// The current end tag token "is an appropriate end tag token": it has the name of the last start tag
    /// emitted, if any.
    pub open spec fn appropriate_end_tag(self) -> bool {
        match self.current {
            Some(Token::EndTag(tag)) => self.last_start_tag == Some(tag.name),
            _ => false,
        }
    }

    // The current attribute.

    /// Removes the current attribute from its tag if it is a duplicate.
    pub open spec fn remove_duplicate(self) -> Tokenizer {
        match self.tag() {
            Some(tag) => if self.duplicate && tag.attributes.len() > 0 {
                Tokenizer {
                    duplicate: false,
                    ..self.set_tag(Tag { attributes: tag.attributes.drop_last(), ..tag })
                }
            } else {
                self
            },
            None => self,
        }
    }

    /// "Start a new attribute in the current tag token", with the name `name` and an empty value.
    pub open spec fn start_attribute(self, name: Seq<u32>) -> Tokenizer {
        let t = self.remove_duplicate();
        match t.tag() {
            Some(tag) => t.set_tag(
                Tag { attributes: tag.attributes.push(Attribute { name, value: Seq::empty() }), ..tag },
            ),
            None => t.fail(),
        }
    }

    /// "Append … to the current attribute's name".
    pub open spec fn append_attribute_name(self, c: u32) -> Tokenizer {
        match self.tag() {
            Some(tag) => if tag.attributes.len() > 0 {
                let a = tag.attributes.last();
                self.set_tag(with_last(tag, Attribute { name: a.name.push(c), ..a }))
            } else {
                self.fail()
            },
            None => self.fail(),
        }
    }

    /// "Append … to the current attribute's value", for each character of `s`.
    pub open spec fn append_attribute_value(self, s: Seq<u32>) -> Tokenizer {
        match self.tag() {
            Some(tag) => if tag.attributes.len() > 0 {
                let a = tag.attributes.last();
                self.set_tag(with_last(tag, Attribute { value: a.value + s, ..a }))
            } else {
                self.fail()
            },
            None => self.fail(),
        }
    }

    /// "When the user agent leaves the attribute name state": if the tag has an earlier attribute with the
    /// same name, that is an error, and the current one goes.
    pub open spec fn leave_attribute_name(self) -> Tokenizer {
        match self.tag() {
            Some(tag) => if tag.attributes.len() > 0 {
                if has_name(tag, (tag.attributes.len() - 1) as nat, tag.attributes.last().name) {
                    Tokenizer { duplicate: true, ..self.error(Error::DuplicateAttribute) }
                } else {
                    self
                }
            } else {
                self.fail()
            },
            None => self.fail(),
        }
    }

    // Comments and processing instructions.

    /// "Create a comment token whose data is" `data`.
    pub open spec fn create_comment(self, data: Seq<u32>) -> Tokenizer {
        self.create(Token::Comment(data))
    }

    /// "Append … to the comment token's data", for each character of `s`.
    pub open spec fn append_comment(self, s: Seq<u32>) -> Tokenizer {
        match self.current {
            Some(Token::Comment(data)) => Tokenizer { current: Some(Token::Comment(data + s)), ..self },
            _ => self.fail(),
        }
    }

    /// "Convert the temporary buffer to a comment".
    pub open spec fn convert_buffer_to_comment(self) -> Tokenizer {
        self.create_comment(seq![0x3Fu32] + self.temporary_buffer)
    }

    /// "Append … to the current processing instruction token's data".
    pub open spec fn append_instruction(self, c: u32) -> Tokenizer {
        match self.current {
            Some(Token::ProcessingInstruction { target, data }) => Tokenizer {
                current: Some(Token::ProcessingInstruction { target, data: data.push(c) }),
                ..self
            },
            _ => self.fail(),
        }
    }

    // The temporary buffer, and character references.

    pub open spec fn set_buffer(self, s: Seq<u32>) -> Tokenizer {
        Tokenizer { temporary_buffer: s, ..self }
    }

    pub open spec fn append_buffer(self, c: u32) -> Tokenizer {
        Tokenizer { temporary_buffer: self.temporary_buffer.push(c), ..self }
    }

    pub open spec fn set_code(self, n: nat) -> Tokenizer {
        Tokenizer { character_reference_code: n, ..self }
    }

    /// "The character reference was consumed as part of an attribute".
    pub open spec fn in_attribute(self) -> bool {
        match self.return_state {
            State::AttributeValueDoubleQuoted => true,
            State::AttributeValueSingleQuoted => true,
            State::AttributeValueUnquoted => true,
            _ => false,
        }
    }

    /// "Flush code points consumed as a character reference".
    pub open spec fn flush(self) -> Tokenizer {
        if self.in_attribute() {
            self.append_attribute_value(self.temporary_buffer)
        } else {
            self.emit_chars(self.temporary_buffer)
        }
    }

    // DOCTYPEs.

    /// "Create a new DOCTYPE token", with everything missing and the force-quirks flag off.
    pub open spec fn create_doctype(self) -> Tokenizer {
        self.create(
            Token::Doctype(Doctype { name: None, public: None, system: None, force_quirks: false }),
        )
    }

    /// The current DOCTYPE token becomes `d`.
    pub open spec fn set_doctype(self, d: Doctype) -> Tokenizer {
        match self.current {
            Some(Token::Doctype(_)) => Tokenizer { current: Some(Token::Doctype(d)), ..self },
            _ => self.fail(),
        }
    }

    /// "Set the token's name to" `c`.
    pub open spec fn set_doctype_name(self, c: u32) -> Tokenizer {
        match self.current {
            Some(Token::Doctype(d)) => self.set_doctype(Doctype { name: Some(seq![c]), ..d }),
            _ => self.fail(),
        }
    }

    /// "Append … to the current DOCTYPE token's name".
    pub open spec fn append_doctype_name(self, c: u32) -> Tokenizer {
        match self.current {
            Some(Token::Doctype(d)) => match d.name {
                Some(s) => self.set_doctype(Doctype { name: Some(s.push(c)), ..d }),
                None => self.fail(),
            },
            _ => self.fail(),
        }
    }

    /// "Set the current DOCTYPE token's force-quirks flag to on".
    pub open spec fn force_quirks(self) -> Tokenizer {
        match self.current {
            Some(Token::Doctype(d)) => self.set_doctype(Doctype { force_quirks: true, ..d }),
            _ => self.fail(),
        }
    }

    /// "Set the current DOCTYPE token's public identifier to the empty string (not missing)".
    pub open spec fn empty_public(self) -> Tokenizer {
        match self.current {
            Some(Token::Doctype(d)) => self.set_doctype(Doctype { public: Some(Seq::empty()), ..d }),
            _ => self.fail(),
        }
    }

    /// "Append … to the current DOCTYPE token's public identifier".
    pub open spec fn append_public(self, c: u32) -> Tokenizer {
        match self.current {
            Some(Token::Doctype(d)) => match d.public {
                Some(s) => self.set_doctype(Doctype { public: Some(s.push(c)), ..d }),
                None => self.fail(),
            },
            _ => self.fail(),
        }
    }

    /// "Set the current DOCTYPE token's system identifier to the empty string (not missing)".
    pub open spec fn empty_system(self) -> Tokenizer {
        match self.current {
            Some(Token::Doctype(d)) => self.set_doctype(Doctype { system: Some(Seq::empty()), ..d }),
            _ => self.fail(),
        }
    }

    /// "Append … to the current DOCTYPE token's system identifier".
    pub open spec fn append_system(self, c: u32) -> Tokenizer {
        match self.current {
            Some(Token::Doctype(d)) => match d.system {
                Some(s) => self.set_doctype(Doctype { system: Some(s.push(c)), ..d }),
                None => self.fail(),
            },
            _ => self.fail(),
        }
    }
}

} // verus!
