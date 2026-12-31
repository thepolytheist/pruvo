//! The tokenizer's memory, and each thing that a state can do to it: `pruvo_html_spec::tokenizer`, method
//! by method. [`Tok::v`] says which of the spec's tokenizers a [`Tok`] stands for, and each method is
//! proven to do to that what the spec's method of the same name does.
//!
//! What the spec copies is moved here. A token that is emitted leaves only its value for the proof
//! ([`Cur::Spent`]), and the states that need the current token never come to a spent one ([`Tok::ready`]).
//!
//! **The cost.** Every method adds its steps to `cost`, which the compiled tokenizer does not have. Work
//! on a string that was read character by character is paid when its characters are read: [`Tok::psi`] is
//! the cost so far with what has been paid ahead, and each method adds a constant to it at most.

use crate::chars::{append, has, has_ignoring_case, input_error, same};
#[cfg(verus_only)]
use crate::index::ADD_C;
use crate::index::Index;
use crate::names;
use crate::result::{AttributeX, DoctypeX, TagX, TokenX};
#[cfg(verus_only)]
use crate::result::{string_view, tag_view, token_view, tokens_view};
#[cfg(verus_only)]
use pruvo_html_spec::chars::matches_ignoring_case;
use pruvo_html_spec::entities::row;
#[cfg(verus_only)]
use pruvo_html_spec::entities::{has_at, longest, name, rows, stands_for};
use pruvo_html_spec::errors::Error;
#[cfg(verus_only)]
use pruvo_html_spec::interp::entities::lemma_short;
#[cfg(verus_only)]
use pruvo_html_spec::reference;
#[cfg(verus_only)]
use pruvo_html_spec::tokenizer::{Attribute, Doctype, Tag, Tokenizer, characters, has_name};
use pruvo_html_spec::tokenizer::{State, Token};
use vstd::prelude::*;

verus! {

/// A tag that is being read.
pub struct TagC {
    pub end: bool,
    pub name: Vec<u32>,
    pub self_closing: bool,
    /// The attributes before the current one.
    pub attributes: Vec<AttributeX>,
    /// Their names, once there are [`MANY`].
    pub index: Option<Index>,
    /// The current attribute.
    pub attribute: Option<AttributeX>,
}

/// With so many attributes, their names go into an [`Index`].
pub const MANY: usize = 8;

/// The current token.
pub enum Cur {
    None,
    Tag(TagC),
    Doctype(DoctypeX),
    Comment(Vec<u32>),
    Instruction(Vec<u32>, Vec<u32>),
    /// It was emitted, and this was its value.
    Spent(Ghost<Token>),
}

/// The tokenizer.
pub struct Tok {
    pub state: State,
    pub return_state: State,
    pub pos: usize,
    pub checked: usize,
    pub cur: Cur,
    pub duplicate: bool,
    pub last_start_tag: Option<Vec<u32>>,
    pub buffer: Vec<u32>,
    /// The character reference code, or 0x110000 if it is more.
    pub code: u32,
    pub foreign: bool,
    /// The tokens emitted, up to the text at their end.
    pub emitted: Vec<TokenX>,
    /// The text at their end.
    pub text: Vec<u32>,
    pub errors: Vec<Error>,
    /// The end of the file was emitted.
    pub done: bool,
    pub full_code: Ghost<nat>,
    pub broken: Ghost<bool>,
    pub cost: Ghost<nat>,
    /// Steps paid ahead for work on the temporary buffer, a tag's name or an attribute's name.
    pub owed: Ghost<nat>,
}

pub open spec fn attribute_view(a: AttributeX) -> Attribute {
    Attribute { name: a.name@, value: a.value@ }
}

pub open spec fn attributes_view(s: Seq<AttributeX>) -> Seq<Attribute> {
    s.map_values(|a: AttributeX| Attribute { name: a.name@, value: a.value@ })
}

pub open spec fn tagc_view(t: TagC) -> Tag {
    Tag {
        name: t.name@,
        self_closing: t.self_closing,
        attributes: match t.attribute {
            Some(a) => attributes_view(t.attributes@).push(attribute_view(a)),
            None => attributes_view(t.attributes@),
        },
    }
}

pub open spec fn doctype_view(d: DoctypeX) -> Doctype {
    Doctype { name: string_view(d.name), public: string_view(d.public), system: string_view(d.system), force_quirks: d.force_quirks }
}

pub open spec fn cur_view(c: Cur) -> Option<Token> {
    match c {
        Cur::None => None,
        Cur::Tag(t) => Some(if t.end { Token::EndTag(tagc_view(t)) } else { Token::StartTag(tagc_view(t)) }),
        Cur::Doctype(d) => Some(Token::Doctype(doctype_view(d))),
        Cur::Comment(s) => Some(Token::Comment(s@)),
        Cur::Instruction(target, data) => Some(Token::ProcessingInstruction { target: target@, data: data@ }),
        Cur::Spent(t) => Some(t@),
    }
}

/// What adding the names of `s` to an index costs at most.
pub open spec fn names_weight(s: Seq<AttributeX>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        names_weight(s.drop_last()) + ADD_C as nat * (s.last().name@.len() + 1)
    }
}

/// The steps paid ahead for the current token.
pub open spec fn weight(c: Cur) -> nat {
    match c {
        Cur::Tag(t) => 2 * t.name@.len() + match t.index {
            Some(_) => 0,
            None => names_weight(t.attributes@),
        } + match t.attribute {
            Some(a) => ADD_C as nat * (a.name@.len() + 1),
            None => 0,
        },
        _ => 0,
    }
}

/// `set` has the names of the attributes `s`, and no others.
pub open spec fn names_of(set: Set<Seq<u32>>, s: Seq<AttributeX>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() ==> set.contains((#[trigger] s[i]).name@)
    &&& forall|n: Seq<u32>| #[trigger] set.contains(n) ==> exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).name@ == n
}

pub open spec fn tag_ok(t: TagC) -> bool {
    &&& t.attribute is None ==> t.attributes@.len() == 0
    &&& match t.index {
        Some(x) => x.wf() && names_of(x@, t.attributes@),
        None => t.attributes@.len() < MANY,
    }
}

/// The states that need the current token.
pub open spec fn needs_token(s: State) -> bool {
    match s {
        State::TagName
        | State::RcdataEndTagName
        | State::RawtextEndTagName
        | State::ScriptDataEndTagName
        | State::ScriptDataEscapedEndTagName
        | State::BeforeAttributeName
        | State::AttributeName
        | State::AfterAttributeName
        | State::BeforeAttributeValue
        | State::AttributeValueDoubleQuoted
        | State::AttributeValueSingleQuoted
        | State::AttributeValueUnquoted
        | State::AfterAttributeValueQuoted
        | State::SelfClosingStartTag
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
        _ => false,
    }
}

/// The states of character references.
pub open spec fn in_reference(s: State) -> bool {
    match s {
        State::CharacterReference
        | State::NamedCharacterReference
        | State::AmbiguousAmpersand
        | State::NumericCharacterReference
        | State::HexadecimalCharacterReferenceStart
        | State::HexadecimalCharacterReference
        | State::DecimalCharacterReference
        | State::NumericCharacterReferenceEnd => true,
        _ => false,
    }
}

/// The states that a character reference returns to.
pub open spec fn returns_to(s: State) -> bool {
    match s {
        State::Data
        | State::Rcdata
        | State::AttributeValueDoubleQuoted
        | State::AttributeValueSingleQuoted
        | State::AttributeValueUnquoted => true,
        _ => false,
    }
}

/// `b` is `a` in everything but where it is, its state, its errors and its text.
pub open spec fn still(a: Tok, b: Tok) -> bool {
    &&& b.cur == a.cur
    &&& b.buffer == a.buffer
    &&& b.owed@ == a.owed@
    &&& b.return_state == a.return_state
    &&& b.done == a.done
}

/// `b` stands for `v`, and came from `a` in the same place for at most `c` more steps.
pub open spec fn did(a: Tok, b: Tok, v: Tokenizer, c: int) -> bool {
    &&& b.v() == v
    &&& b.inv()
    &&& b.pos == a.pos
    &&& b.psi() <= a.psi() + c
}

/// The most that one step adds to [`Tok::psi`].
pub const STEP_C: u64 = 1200;

/// `b` is one step after `a`: it stands for `v`, and is ready for the next step or done.
pub open spec fn stepped(a: Tok, b: Tok, v: Tokenizer) -> bool {
    &&& b.v() == v
    &&& b.psi() <= a.psi() + STEP_C - 10
    &&& if b.done {
        b.inv()
    } else {
        b.ready()
    }
}

/// No text among the tokens is empty, so there are no more of them than the spec has.
pub open spec fn solid(s: Seq<TokenX>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i] matches TokenX::Text(c) ==> c@.len() > 0)
}

impl Tok {
    /// The spec's tokenizer that this one stands for.
    pub open spec fn v(self) -> Tokenizer {
        Tokenizer {
            state: self.state,
            pos: self.pos as int,
            checked: self.checked as int,
            return_state: self.return_state,
            current: cur_view(self.cur),
            duplicate: self.duplicate,
            last_start_tag: string_view(self.last_start_tag),
            temporary_buffer: self.buffer@,
            character_reference_code: self.full_code@,
            foreign: self.foreign,
            emitted: tokens_view(self.emitted@) + characters(self.text@),
            errors: self.errors@,
            broken: self.broken@,
        }
    }

    pub open spec fn inv(self) -> bool {
        &&& solid(self.emitted@)
        &&& self.cur matches Cur::Tag(t) ==> tag_ok(t)
        &&& self.code == if self.full_code@ > 0x110000 {
            0x110000
        } else {
            self.full_code@
        }
        &&& self.done == ({
            let e = self.v().emitted;
            e.len() > 0 && e.last() is EndOfFile
        })
        &&& self.duplicate ==> self.cur matches Cur::Tag(TagC { attribute: Some(_), .. })
    }

    /// The cost so far, with what is paid ahead.
    pub open spec fn psi(self) -> nat {
        self.cost@ + self.owed@ + weight(self.cur)
    }

    pub open spec fn tag_len(self) -> nat {
        match self.cur {
            Cur::Tag(t) => t.name@.len(),
            _ => 0,
        }
    }

    pub open spec fn attribute_len(self) -> nat {
        match self.cur {
            Cur::Tag(TagC { attribute: Some(a), .. }) => a.name@.len(),
            _ => 0,
        }
    }

    /// What the state still has to do with strings is paid.
    pub open spec fn paid(self) -> bool {
        match self.state {
            State::RcdataEndTagOpen
            | State::RawtextEndTagOpen
            | State::ScriptDataEndTagOpen
            | State::ScriptDataEscapedEndTagOpen
            | State::ProcessingInstructionOpen
            | State::ProcessingInstructionTarget
            | State::NamedCharacterReference
            | State::NumericCharacterReference
            | State::HexadecimalCharacterReferenceStart => self.owed@ >= 2 * self.buffer@.len(),
            State::RcdataEndTagName
            | State::RawtextEndTagName
            | State::ScriptDataEndTagName
            | State::ScriptDataEscapedEndTagName => self.owed@ >= 2 * self.buffer@.len() + self.tag_len(),
            State::AttributeName => self.owed@ >= 9 * self.attribute_len(),
            _ => true,
        }
    }

    /// What holds before each step, besides the invariant.
    pub open spec fn ready(self) -> bool {
        &&& self.inv()
        &&& !self.done
        &&& self.paid()
        &&& in_reference(self.state) ==> returns_to(self.return_state)
        &&& needs_token(self.state) || (in_reference(self.state) && needs_token(self.return_state)) ==> !(self.cur is Spent)
    }

    // The input.

    /// The next input character, or `None` at the end.
    pub fn next(&self, x: &[u32]) -> (r: Option<u32>)
        ensures
            r == self.v().next(x@),
    {
        if self.pos < x.len() {
            Some(x[self.pos])
        } else {
            None
        }
    }

    pub fn check(&mut self, x: &[u32])
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().check(x@), 1),
            still(*old(self), *final(self)),
            final(self).state == old(self).state,
    {
        if self.checked <= self.pos && self.pos < x.len() {
            self.checked = self.pos + 1;
            if let Some(e) = input_error(x[self.pos]) {
                self.error(e);
            }
        }
    }

    pub fn consume(&mut self, x: &[u32])
        requires
            old(self).inv(),
            old(self).pos <= x@.len(),
            x@.len() <= usize::MAX / 2,
        ensures
            final(self).v() == old(self).v().consume(x@),
            final(self).inv(),
            final(self).pos == old(self).pos + 1,
            final(self).psi() <= old(self).psi() + 1,
            still(*old(self), *final(self)),
            final(self).state == old(self).state,
    {
        self.check(x);
        self.skip(1);
    }

    pub fn skip(&mut self, n: usize)
        requires
            old(self).inv(),
            old(self).pos + n <= usize::MAX,
        ensures
            final(self).v() == old(self).v().skip(n as int),
            final(self).inv(),
            final(self).pos == old(self).pos + n,
            final(self).psi() == old(self).psi(),
            still(*old(self), *final(self)),
            final(self).state == old(self).state,
    {
        self.pos += n;
    }

    // The state.

    pub fn switch(&mut self, s: State)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().switch(s), 0),
            still(*old(self), *final(self)),
            final(self).state == s,
    {
        self.state = s;
    }

    pub fn reconsume(&mut self, s: State)
        requires
            old(self).inv(),
            old(self).pos >= 1,
        ensures
            final(self).v() == old(self).v().reconsume(s),
            final(self).inv(),
            final(self).pos == old(self).pos - 1,
            final(self).psi() == old(self).psi(),
            still(*old(self), *final(self)),
            final(self).state == s,
    {
        self.pos -= 1;
        self.state = s;
    }

    pub fn reconsume_in_return_state(&mut self)
        requires
            old(self).inv(),
            old(self).pos >= 1,
        ensures
            final(self).v() == reference::reconsume_in_return_state(old(self).v()),
            final(self).inv(),
            final(self).psi() == old(self).psi(),
            still(*old(self), *final(self)),
            final(self).state == old(self).return_state,
    {
        self.reconsume(self.return_state);
    }

    pub fn set_return_state(&mut self, s: State)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().set_return_state(s), 0),
            final(self).cur == old(self).cur,
            final(self).done == old(self).done,
            final(self).return_state == s,
    {
        self.return_state = s;
    }

    // Errors and tokens.

    /// Takes the tokens out: those before the text at their end, and that text.
    pub fn take(&mut self) -> (r: (Vec<TokenX>, Vec<u32>))
        requires
            old(self).inv(),
        ensures
            tokens_view(r.0@) + characters(r.1@) == old(self).v().emitted,
            solid(r.0@),
            final(self).v() == (Tokenizer { emitted: Seq::empty(), ..old(self).v() }),
            final(self).inv(),
            !final(self).done,
            !old(self).done && old(self).ready() ==> final(self).ready(),
            final(self).psi() == old(self).psi(),
    {
        let mut tokens: Vec<TokenX> = Vec::new();
        core::mem::swap(&mut self.emitted, &mut tokens);
        let mut text: Vec<u32> = Vec::new();
        core::mem::swap(&mut self.text, &mut text);
        self.done = false;
        assert(self.v().emitted =~= Seq::empty());
        (tokens, text)
    }

    /// The tree builder tells the tokenizer in which state to go on, and whether it is in foreign content.
    pub fn tell(&mut self, s: Option<State>, foreign: bool)
        requires
            old(self).inv(),
            s matches Some(s) ==> s is Rcdata || s is Rawtext || s is ScriptData || s is Plaintext || s == old(self).v().state,
        ensures
            final(self).v() == (Tokenizer {
                foreign,
                state: match s {
                    Some(s) => s,
                    None => old(self).v().state,
                },
                ..old(self).v()
            }),
            final(self).inv(),
            final(self).done == old(self).done,
            old(self).ready() ==> final(self).ready(),
            final(self).psi() == old(self).psi(),
    {
        if let Some(s) = s {
            self.state = s;
        }
        self.foreign = foreign;
    }

    pub fn error(&mut self, e: Error)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().error(e), 1),
            still(*old(self), *final(self)),
            final(self).state == old(self).state,
    {
        self.errors.push(e);
        proof {
            self.cost@ = self.cost@ + 1;
        }
    }

    /// Something that is not there is asked for. No input comes here, by `interp::total`.
    fn fail(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().fail(), 0),
            still(*old(self), *final(self)),
            final(self).state == old(self).state,
    {
        proof {
            self.broken@ = true;
        }
    }

    /// Adds the token `t`, after the text before it.
    fn push(&mut self, t: TokenX, Ghost(g): Ghost<Token>)
        requires
            old(self).inv(),
            token_view(t) == seq![g],
        ensures
            final(self).v() == old(self).v().emit(g),
            final(self).pos == old(self).pos,
            final(self).cost@ == old(self).cost@ + 2,
            final(self).cur == old(self).cur,
            final(self).buffer == old(self).buffer,
            final(self).owed == old(self).owed,
            final(self).state == old(self).state,
            final(self).return_state == old(self).return_state,
            final(self).done == old(self).done,
            final(self).code == old(self).code,
            solid(final(self).emitted@),
    {
        let ghost e = self.emitted@;
        let ghost s = self.text@;
        if !self.text.is_empty() {
            let mut text = Vec::new();
            core::mem::swap(&mut self.text, &mut text);
            self.emitted.push(TokenX::Text(text));
            proof {
                lemma_tokens_push(e, TokenX::Text(text));
            }
        }
        let ghost e1 = self.emitted@;
        self.emitted.push(t);
        proof {
            assert(token_view(t).len() == 1);
            lemma_tokens_push(e1, t);
            assert(characters(self.text@) =~= Seq::empty());
            assert(tokens_view(self.emitted@) + characters(self.text@) =~= (tokens_view(e) + characters(s)).push(g));
            self.cost@ = self.cost@ + 2;
        }
    }

    pub fn emit_char(&mut self, c: u32)
        requires
            old(self).inv(),
            !old(self).done,
        ensures
            did(*old(self), *final(self), old(self).v().emit_char(c), 1),
            still(*old(self), *final(self)),
            final(self).state == old(self).state,
    {
        let ghost s = self.text@;
        self.text.push(c);
        proof {
            assert(tokens_view(self.emitted@) + characters(self.text@) =~= (tokens_view(self.emitted@) + characters(s)).push(Token::Character(c)));
            self.cost@ = self.cost@ + 1;
        }
    }

    /// "Emit" each character of the temporary buffer.
    pub fn emit_buffer(&mut self)
        requires
            old(self).inv(),
            !old(self).done,
            old(self).owed@ >= 2 * old(self).buffer@.len(),
        ensures
            did(*old(self), *final(self), old(self).v().emit_chars(old(self).v().temporary_buffer), 0),
            final(self).cur == old(self).cur,
            final(self).return_state == old(self).return_state,
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        let ghost s = self.text@;
        let ghost b = self.buffer@;
        let Ghost(c) = append(&mut self.text, &self.buffer);
        proof {
            let e = tokens_view(self.emitted@);
            assert(characters(s + b) =~= characters(s) + characters(b));
            assert(e + characters(self.text@) =~= (e + characters(s)) + characters(b));
            if b.len() > 0 {
                assert(self.v().emitted.last() == Token::Character(b.last()));
            } else {
                assert(self.v().emitted =~= e + characters(s));
            }
            self.cost@ = self.cost@ + c;
            self.owed@ = (self.owed@ - c) as nat;
        }
    }

    pub fn emit_eof(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().emit_eof(), 2),
            final(self).done,
    {
        self.push(TokenX::EndOfFile, Ghost(Token::EndOfFile));
        self.done = true;
    }

    pub fn emit_current(&mut self)
        requires
            old(self).inv(),
            !old(self).done,
            !(old(self).cur is Spent),
        ensures
            did(*old(self), *final(self), old(self).v().emit_current(), 10),
            !final(self).done,
            final(self).state == old(self).state,
    {
        let ghost v = self.v();
        let mut cur = Cur::Spent(Ghost(match v.remove_duplicate().current {
            Some(t) => t,
            None => arbitrary(),
        }));
        core::mem::swap(&mut self.cur, &mut cur);
        match cur {
            Cur::None => {
                self.cur = Cur::None;
                proof {
                    self.broken@ = true;
                }
            },
            Cur::Tag(t) => self.emit_tag(t, Ghost(*old(self))),
            Cur::Doctype(d) => {
                let ghost g = Token::Doctype(doctype_view(d));
                self.push(TokenX::Doctype(d), Ghost(g));
            },
            Cur::Comment(s) => {
                let ghost g = Token::Comment(s@);
                self.push(TokenX::Comment(s), Ghost(g));
            },
            Cur::Instruction(target, data) => {
                let ghost g = Token::ProcessingInstruction { target: target@, data: data@ };
                self.push(TokenX::ProcessingInstruction { target, data }, Ghost(g));
            },
            Cur::Spent(_) => {},
        }
    }

    /// Emits the tag `t`, which was the current token of `o`.
    #[allow(non_shorthand_field_patterns)]
    fn emit_tag(&mut self, t: TagC, Ghost(o): Ghost<Tok>)
        requires
            o.inv(),
            !o.done,
            o.cur == Cur::Tag(t),
            old(self).cur == Cur::Spent(Ghost(o.v().remove_duplicate().current->Some_0)),
            *old(self) == (Tok { cur: old(self).cur, ..o }),
        ensures
            did(o, *final(self), o.v().emit_current(), 10),
            !final(self).done,
            final(self).state == o.state,
    {
        let ghost view = tagc_view(t);
        let TagC { end, name, self_closing, mut attributes, index: _, attribute } = t;
        let ghost before = attributes@;
        if let Some(a) = attribute {
            if !self.duplicate {
                attributes.push(a);
                proof {
                    assert(attributes_view(attributes@) =~= view.attributes);
                }
            } else {
                assert(attributes_view(before) =~= view.attributes.drop_last());
            }
        }
        self.duplicate = false;
        let ghost w = o.v().remove_duplicate();
        let tag = TagX { name, self_closing, attributes };
        proof {
            assert(tag_view(tag) == (Tag { attributes: attributes_view(attributes@), ..view }));
            assert(w.tag() == Some(tag_view(tag)));
            assert(self.v().current == w.current);
        }
        if end {
            if !tag.attributes.is_empty() {
                self.error(Error::EndTagWithAttributes);
            }
            if tag.self_closing {
                self.error(Error::EndTagWithTrailingSolidus);
            }
            let ghost g = Token::EndTag(tag_view(tag));
            self.push(TokenX::EndTag(tag), Ghost(g));
        } else {
            let mut last: Vec<u32> = Vec::new();
            let Ghost(c) = append(&mut last, &tag.name);
            proof {
                assert(last@ =~= tag.name@);
                self.cost@ = self.cost@ + c;
            }
            self.last_start_tag = Some(last);
            let ghost g = Token::StartTag(tag_view(tag));
            self.push(TokenX::StartTag(tag), Ghost(g));
        }
    }

    // The current token.

    fn create(&mut self, c: Cur)
        requires
            old(self).inv(),
            cur_view(c) is Some,
            weight(c) == 0,
            c matches Cur::Tag(t) ==> tag_ok(t),
        ensures
            did(*old(self), *final(self), old(self).v().create(cur_view(c)->Some_0), 0),
            final(self).cur == c,
            final(self).buffer == old(self).buffer,
            final(self).owed == old(self).owed,
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        self.cur = c;
        self.duplicate = false;
    }

    fn create_tag(&mut self, end: bool)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), if end { old(self).v().create_end_tag() } else { old(self).v().create_start_tag() }, 0),
            !(final(self).cur is Spent),
            final(self).tag_len() == 0,
            final(self).buffer == old(self).buffer,
            final(self).owed == old(self).owed,
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        let t = TagC { end, name: Vec::new(), self_closing: false, attributes: Vec::new(), index: None, attribute: None };
        proof {
            assert(attributes_view(t.attributes@) =~= Seq::empty());
            assert(t.name@ =~= Seq::empty());
        }
        self.create(Cur::Tag(t));
    }

    pub fn create_start_tag(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().create_start_tag(), 0),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        self.create_tag(false);
    }

    pub fn create_end_tag(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().create_end_tag(), 0),
            !(final(self).cur is Spent),
            final(self).tag_len() == 0,
            final(self).buffer == old(self).buffer,
            final(self).owed == old(self).owed,
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        self.create_tag(true);
    }

    pub fn append_tag_name(&mut self, c: u32)
        requires
            old(self).inv(),
            !(old(self).cur is Spent),
        ensures
            did(*old(self), *final(self), old(self).v().append_tag_name(c), 4),
            !(final(self).cur is Spent),
            final(self).tag_len() <= old(self).tag_len() + 1,
            final(self).buffer == old(self).buffer,
            final(self).owed@ == old(self).owed@ + 1,
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        proof {
            self.owed@ = self.owed@ + 1;
            self.cost@ = self.cost@ + 1;
        }
        match &mut self.cur {
            Cur::Tag(t) => {
                t.name.push(c);
            },
            _ => {
                self.fail();
            },
        }
    }

    pub fn set_self_closing(&mut self)
        requires
            old(self).inv(),
            !(old(self).cur is Spent),
        ensures
            did(*old(self), *final(self), old(self).v().set_self_closing(), 0),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        match &mut self.cur {
            Cur::Tag(t) => {
                t.self_closing = true;
            },
            _ => {
                self.fail();
            },
        }
    }

    pub fn appropriate_end_tag(&mut self) -> (r: bool)
        requires
            old(self).inv(),
            !(old(self).cur is Spent),
            old(self).owed@ >= 2 * old(self).buffer@.len() + old(self).tag_len(),
        ensures
            r == old(self).v().appropriate_end_tag(),
            did(*old(self), *final(self), old(self).v(), 1),
            final(self).cur == old(self).cur,
            final(self).buffer == old(self).buffer,
            final(self).owed@ >= 2 * final(self).buffer@.len(),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        let (r, Ghost(c)) = match (&self.cur, &self.last_start_tag) {
            (Cur::Tag(t), Some(last)) => if t.end {
                same(&t.name, last)
            } else {
                (false, Ghost(0))
            },
            _ => (false, Ghost(0)),
        };
        proof {
            self.cost@ = self.cost@ + c;
            self.owed@ = (self.owed@ - (if c == 0 { 0 } else { c - 1 })) as nat;
        }
        r
    }

    // The current attribute.

    /// Starts an attribute with the name `=`, or with an empty one.
    pub fn start_attribute(&mut self, equals: bool)
        requires
            old(self).inv(),
            !(old(self).cur is Spent),
        ensures
            did(
                *old(self),
                *final(self),
                old(self).v().start_attribute(if equals { seq![0x3Du32] } else { Seq::empty() }),
                400,
            ),
            !(final(self).cur is Spent),
            final(self).owed@ >= 9 * final(self).attribute_len(),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        let ghost v = self.v();
        let ghost name0: Seq<u32> = if equals {
            seq![0x3Du32]
        } else {
            Seq::empty()
        };
        let mut name = Vec::new();
        if equals {
            name.push(0x3D);
        }
        assert(name@ =~= name0);
        let duplicate = self.duplicate;
        proof {
            self.cost@ = self.cost@ + 1;
            self.owed@ = 9;
        }
        match &mut self.cur {
            Cur::Tag(t) => {
                let ghost t0 = *t;
                let mut next = Some(AttributeX { name, value: Vec::new() });
                core::mem::swap(&mut t.attribute, &mut next);
                let Ghost(c) = match next {
                    Some(a) => if duplicate {
                        proof {
                            assert(tagc_view(t0).attributes.drop_last() =~= attributes_view(t.attributes@));
                        }
                        Ghost(0)
                    } else {
                        let ghost before = t.attributes@;
                        let r = add_attribute(t, a);
                        proof {
                            assert(attributes_view(t.attributes@) =~= attributes_view(before).push(attribute_view(a)));
                        }
                        r
                    },
                    None => Ghost(0),
                };
                self.duplicate = false;
                proof {
                    self.cost@ = self.cost@ + c;
                    assert(self.cur->Tag_0.attribute->Some_0.value@ =~= Seq::<u32>::empty());
                }
            },
            _ => {
                self.fail();
            },
        }
    }

    #[allow(unused_variables)]
    pub fn append_attribute_name(&mut self, c: u32)
        requires
            old(self).inv(),
            !(old(self).cur is Spent),
            old(self).owed@ >= 9 * old(self).attribute_len(),
        ensures
            did(*old(self), *final(self), old(self).v().append_attribute_name(c), ADD_C + 10),
            !(final(self).cur is Spent),
            final(self).owed@ >= 9 * final(self).attribute_len(),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        proof {
            self.cost@ = self.cost@ + 1;
            self.owed@ = self.owed@ + 9;
        }
        match &mut self.cur {
            Cur::Tag(TagC { attribute: Some(a), attributes, .. }) => {
                let ghost a0 = *a;
                a.name.push(c);
                proof {
                    let s = attributes_view(attributes@);
                    assert(s.push(attribute_view(a0)).drop_last() =~= s);
                }
            },
            _ => {
                self.fail();
            },
        }
    }

    /// Adds `c` to the current attribute's value.
    #[allow(unused_variables)]
    pub fn append_value(&mut self, c: u32)
        requires
            old(self).inv(),
            !(old(self).cur is Spent),
        ensures
            did(*old(self), *final(self), old(self).v().append_attribute_value(seq![c]), 1),
            !(final(self).cur is Spent),
            final(self).return_state == old(self).return_state,
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        proof {
            self.cost@ = self.cost@ + 1;
        }
        match &mut self.cur {
            Cur::Tag(TagC { attribute: Some(a), attributes, .. }) => {
                let ghost a0 = *a;
                a.value.push(c);
                proof {
                    let s = attributes_view(attributes@);
                    assert(s.push(attribute_view(a0)).drop_last() =~= s);
                    assert(a.value@ =~= a0.value@ + seq![c]);
                }
            },
            _ => {
                self.fail();
            },
        }
    }

    pub fn leave_attribute_name(&mut self)
        requires
            old(self).inv(),
            !(old(self).cur is Spent),
            old(self).owed@ >= 9 * old(self).attribute_len(),
        ensures
            did(*old(self), *final(self), old(self).v().leave_attribute_name(), 30),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        let (found, Ghost(c)) = match &self.cur {
            Cur::Tag(TagC { attribute: Some(a), attributes, index, .. }) => {
                let r = match index {
                    Some(x) => x.has(&a.name),
                    None => is_among(attributes, &a.name),
                };
                proof {
                    let t = self.cur->Tag_0;
                    let tag = tagc_view(t);
                    let n = attributes@.len();
                    lemma_has_name(tag, n, a.name@);
                    assert(tag.attributes.last() == attribute_view(*a));
                    assert forall|i: int| 0 <= i < n implies (#[trigger] tag.attributes[i]).name == attributes@[i].name@ by {}
                    if r.0 {
                        let i = choose|i: int| 0 <= i < n && (#[trigger] attributes@[i]).name@ == a.name@;
                        assert(tag.attributes[i].name == a.name@);
                    } else {
                        assert forall|i: int| 0 <= i < n implies (#[trigger] tag.attributes[i]).name != a.name@ by {
                            assert(attributes@[i].name@ != a.name@);
                        }
                    }
                }
                r
            },
            _ => {
                self.fail();
                return ;
            },
        };
        proof {
            self.cost@ = self.cost@ + c;
            self.owed@ = 0;
        }
        if found {
            self.error(Error::DuplicateAttribute);
            self.duplicate = true;
        }
    }

    // Comments and processing instructions.

    /// Creates a comment with the characters `s`.
    pub fn create_comment(&mut self, s: &[u32])
        requires
            old(self).inv(),
            s@.len() <= 7,
        ensures
            did(*old(self), *final(self), old(self).v().create_comment(s@), 14),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        let mut data: Vec<u32> = Vec::new();
        let Ghost(c) = append(&mut data, s);
        assert(data@ =~= s@);
        self.create(Cur::Comment(data));
        proof {
            self.cost@ = self.cost@ + c;
        }
    }

    /// Creates a comment with no characters yet.
    pub fn create_empty_comment(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().create_comment(Seq::empty()), 0),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        let data: Vec<u32> = Vec::new();
        assert(data@ =~= Seq::empty());
        self.create(Cur::Comment(data));
    }

    /// Adds `c` to the current comment.
    pub fn append_comment_char(&mut self, c: u32)
        requires
            old(self).inv(),
            !(old(self).cur is Spent),
        ensures
            did(*old(self), *final(self), old(self).v().append_comment(seq![c]), 1),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        proof {
            self.cost@ = self.cost@ + 1;
        }
        match &mut self.cur {
            Cur::Comment(data) => {
                let ghost d = data@;
                data.push(c);
                assert(data@ =~= d + seq![c]);
            },
            _ => {
                self.fail();
            },
        }
    }

    /// Adds the few characters `s` to the current comment.
    pub fn append_comment(&mut self, s: &[u32])
        requires
            old(self).inv(),
            !(old(self).cur is Spent),
            s@.len() <= 3,
        ensures
            did(*old(self), *final(self), old(self).v().append_comment(s@), 6),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        proof {
            self.cost@ = self.cost@ + 2 * s@.len();
        }
        match &mut self.cur {
            Cur::Comment(data) => {
                append(data, s);
            },
            _ => {
                self.fail();
            },
        }
    }

    pub fn convert_buffer_to_comment(&mut self)
        requires
            old(self).inv(),
            old(self).owed@ >= 2 * old(self).buffer@.len(),
        ensures
            did(*old(self), *final(self), old(self).v().convert_buffer_to_comment(), 1),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        let mut data: Vec<u32> = Vec::new();
        data.push(0x3F);
        let Ghost(c) = append(&mut data, &self.buffer);
        assert(data@ =~= seq![0x3Fu32] + self.buffer@);
        self.create(Cur::Comment(data));
        proof {
            self.cost@ = self.cost@ + 1 + c;
            self.owed@ = (self.owed@ - c) as nat;
        }
    }

    /// "Create a new processing instruction token whose target is the temporary buffer".
    pub fn create_instruction(&mut self)
        requires
            old(self).inv(),
            old(self).owed@ >= 2 * old(self).buffer@.len(),
        ensures
            did(
                *old(self),
                *final(self),
                old(self).v().create(Token::ProcessingInstruction { target: old(self).v().temporary_buffer, data: Seq::empty() }),
                0,
            ),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        let mut target: Vec<u32> = Vec::new();
        let Ghost(c) = append(&mut target, &self.buffer);
        let data: Vec<u32> = Vec::new();
        proof {
            assert(target@ =~= self.buffer@);
            assert(data@ =~= Seq::empty());
        }
        self.create(Cur::Instruction(target, data));
        proof {
            self.cost@ = self.cost@ + c;
            self.owed@ = (self.owed@ - c) as nat;
        }
    }

    pub fn append_instruction(&mut self, c: u32)
        requires
            old(self).inv(),
            !(old(self).cur is Spent),
        ensures
            did(*old(self), *final(self), old(self).v().append_instruction(c), 1),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        proof {
            self.cost@ = self.cost@ + 1;
        }
        match &mut self.cur {
            Cur::Instruction(_, data) => {
                data.push(c);
            },
            _ => {
                self.fail();
            },
        }
    }

    // The temporary buffer, and character references.

    /// "Set the temporary buffer to the empty string".
    pub fn clear_buffer(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().set_buffer(Seq::empty()), 0),
            final(self).cur == old(self).cur,
            final(self).buffer@.len() == 0,
            final(self).done == old(self).done,
            final(self).return_state == old(self).return_state,
            final(self).state == old(self).state,
    {
        self.buffer.clear();
        assert(self.buffer@ =~= Seq::empty());
    }

    /// Sets the temporary buffer to `c`.
    pub fn set_buffer(&mut self, c: u32)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().set_buffer(seq![c]), 3),
            final(self).cur == old(self).cur,
            final(self).buffer@.len() == 1,
            final(self).owed@ >= 2,
            final(self).done == old(self).done,
            final(self).return_state == old(self).return_state,
            final(self).state == old(self).state,
    {
        self.clear_buffer();
        self.append_buffer(c);
        assert(self.buffer@ =~= seq![c]);
    }

    pub fn append_buffer(&mut self, c: u32)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().append_buffer(c), 3),
            final(self).cur == old(self).cur,
            final(self).buffer@.len() == old(self).buffer@.len() + 1,
            final(self).owed@ == old(self).owed@ + 2,
            final(self).done == old(self).done,
            final(self).return_state == old(self).return_state,
            final(self).state == old(self).state,
    {
        self.buffer.push(c);
        proof {
            self.cost@ = self.cost@ + 1;
            self.owed@ = self.owed@ + 2;
        }
    }

    /// The temporary buffer is `s`, a short string.
    pub fn buffer_is(&mut self, s: &[u32]) -> (r: bool)
        requires
            old(self).inv(),
            s@.len() <= 14,
        ensures
            r == (old(self).buffer@ == s@),
            did(*old(self), *final(self), old(self).v(), 15),
            still(*old(self), *final(self)),
            final(self).state == old(self).state,
    {
        let (r, Ghost(c)) = same(&self.buffer, s);
        proof {
            self.cost@ = self.cost@ + c;
        }
        r
    }

    /// The temporary buffer is an ASCII case-insensitive match for `s`, a short string in lower case.
    pub fn buffer_is_ignoring_case(&mut self, s: &[u32]) -> (r: bool)
        requires
            old(self).inv(),
            s@.len() <= 14,
        ensures
            r == matches_ignoring_case(old(self).buffer@, s@),
            did(*old(self), *final(self), old(self).v(), 15),
            still(*old(self), *final(self)),
            final(self).state == old(self).state,
    {
        if self.buffer.len() != s.len() {
            assert(self.buffer@.map_values(|c: u32| pruvo_html_spec::chars::lowercase(c)).len() == self.buffer@.len());
            return false;
        }
        let (r, Ghost(c)) = has_ignoring_case(&self.buffer, 0, s);
        proof {
            assert(self.buffer@.subrange(0, s@.len() as int) =~= self.buffer@);
            self.cost@ = self.cost@ + c;
        }
        r
    }

    /// The input has the short string `s` next.
    pub fn sees(&mut self, x: &[u32], s: &[u32]) -> (r: bool)
        requires
            old(self).inv(),
            old(self).pos <= x@.len(),
            s@.len() <= 14,
        ensures
            r == has_at(x@, old(self).pos as int, s@),
            did(*old(self), *final(self), old(self).v(), 15),
            still(*old(self), *final(self)),
            final(self).state == old(self).state,
    {
        let (r, Ghost(c)) = has(x, self.pos, s);
        proof {
            self.cost@ = self.cost@ + c;
        }
        r
    }

    /// The input from `i` on is an ASCII case-insensitive match for the short string `s`, in lower case.
    pub fn sees_ignoring_case(&mut self, x: &[u32], i: usize, s: &[u32]) -> (r: bool)
        requires
            old(self).inv(),
            i <= x@.len(),
            s@.len() <= 14,
        ensures
            r == (i + s@.len() <= x@.len() && matches_ignoring_case(x@.subrange(i as int, i + s@.len()), s@)),
            did(*old(self), *final(self), old(self).v(), 15),
            still(*old(self), *final(self)),
            final(self).state == old(self).state,
    {
        let (r, Ghost(c)) = has_ignoring_case(x, i, s);
        proof {
            self.cost@ = self.cost@ + c;
        }
        r
    }

    /// The row of the longest name of a character reference that the input has next.
    pub fn find_name(&mut self, x: &[u32]) -> (r: Option<usize>)
        requires
            old(self).inv(),
            old(self).pos <= x@.len(),
        ensures
            match r {
                Some(k) => k < rows() && longest(x@, old(self).pos as int, rows()) == Some(k as int) && old(self).pos + name(k as int).len()
                    <= x@.len(),
                None => longest(x@, old(self).pos as int, rows()) is None,
            },
            did(*old(self), *final(self), old(self).v(), names::FIND_C as int),
            still(*old(self), *final(self)),
            final(self).state == old(self).state,
    {
        let (r, Ghost(c)) = names::find(x, self.pos);
        proof {
            self.cost@ = self.cost@ + c;
        }
        r
    }

    /// Consumes the name in row `r`, into the temporary buffer. Whether it ends with a semicolon.
    pub fn take_name(&mut self, r: usize) -> (semicolon: bool)
        requires
            old(self).inv(),
            r < rows(),
            old(self).pos + name(r as int).len() <= usize::MAX,
            old(self).owed@ >= 2 * old(self).buffer@.len(),
        ensures
            final(self).v() == ({
                let t = old(self).v();
                let n = name(r as int);
                t.skip(n.len() as int).set_buffer(t.temporary_buffer + n)
            }),
            final(self).inv(),
            final(self).psi() <= old(self).psi() + 130,
            final(self).cur == old(self).cur,
            final(self).owed@ >= 2 * final(self).buffer@.len(),
            final(self).done == old(self).done,
            final(self).return_state == old(self).return_state,
            semicolon == (name(r as int).len() > 0 && name(r as int).last() == 0x3B),
    {
        let s = names::letters(r);
        proof {
            lemma_short(r as int);
        }
        let ghost n = name(r as int);
        let ghost o = *self;
        let mut i: usize = 0;
        while i < s.len()
            invariant
                s@.len() == n.len() <= 32,
                forall|j: int| 0 <= j < n.len() ==> #[trigger] s@[j] == n[j],
                i <= n.len(),
                self.inv(),
                self.v() == o.v().set_buffer(o.v().temporary_buffer + n.take(i as int)),
                self.psi() <= o.psi() + 4 * i,
                self.cur == o.cur,
                self.pos == o.pos,
                self.owed@ >= 2 * self.buffer@.len(),
                self.done == o.done,
                self.return_state == o.return_state,
                self.state == o.state,
            decreases s@.len() - i,
        {
            self.append_buffer(s[i] as u32);
            i += 1;
            proof {
                self.cost@ = self.cost@ + 1;
                assert(o.buffer@ + n.take(i as int) =~= (o.buffer@ + n.take(i - 1)).push(n[i - 1]));
            }
        }
        proof {
            assert(n.take(i as int) =~= n);
        }
        self.skip(s.len());
        !s.is_empty() && s[s.len() - 1] == 0x3B
    }

    /// Sets the temporary buffer to what the name in row `r` stands for.
    pub fn set_buffer_to_meaning(&mut self, r: usize)
        requires
            old(self).inv(),
            r < rows(),
        ensures
            did(*old(self), *final(self), old(self).v().set_buffer(stands_for(r as int)), 6),
            final(self).cur == old(self).cur,
            final(self).owed@ >= 2 * final(self).buffer@.len(),
            final(self).done == old(self).done,
            final(self).return_state == old(self).return_state,
            final(self).state == old(self).state,
    {
        let (_, a, b) = row(r);
        self.set_buffer(a);
        if b != 0 {
            self.append_buffer(b);
            assert(self.buffer@ =~= seq![a, b]);
        }
    }

    /// Sets the character reference code to a character, or 0.
    pub fn set_code(&mut self, c: u32)
        requires
            old(self).inv(),
            c <= 0x10FFFF,
        ensures
            did(*old(self), *final(self), old(self).v().set_code(c as nat), 0),
            still(*old(self), *final(self)),
            final(self).state == old(self).state,
    {
        self.code = c;
        proof {
            self.full_code@ = c as nat;
        }
    }

    pub fn add_digit(&mut self, base: u32, value: u32)
        requires
            old(self).inv(),
            base == 10 || base == 16,
            value < 16,
        ensures
            did(*old(self), *final(self), reference::add_digit(old(self).v(), base as nat, value as int), 0),
            still(*old(self), *final(self)),
            final(self).state == old(self).state,
    {
        let n = if base == 10 {
            self.code * 10 + value
        } else {
            self.code * 16 + value
        };
        self.code = if n > 0x110000 {
            0x110000
        } else {
            n
        };
        proof {
            self.full_code@ = self.full_code@ * base as nat + value as nat;
        }
    }

    #[allow(clippy::match_like_matches_macro)]
    pub fn in_attribute(&self) -> (r: bool)
        ensures
            r == self.v().in_attribute(),
            returns_to(self.return_state) ==> r == needs_token(self.return_state),
    {
        match self.return_state {
            State::AttributeValueDoubleQuoted => true,
            State::AttributeValueSingleQuoted => true,
            State::AttributeValueUnquoted => true,
            _ => false,
        }
    }

    #[allow(unused_variables)]
    pub fn flush(&mut self)
        requires
            old(self).inv(),
            !old(self).done,
            old(self).owed@ >= 2 * old(self).buffer@.len(),
            old(self).v().in_attribute() ==> !(old(self).cur is Spent),
        ensures
            did(*old(self), *final(self), old(self).v().flush(), 0),
            final(self).cur is Spent ==> old(self).cur is Spent,
            !final(self).done,
            final(self).return_state == old(self).return_state,
            final(self).state == old(self).state,
    {
        if !self.in_attribute() {
            self.emit_buffer();
            return ;
        }
        proof {
            let c = 2 * self.buffer@.len();
            self.cost@ = self.cost@ + c;
            self.owed@ = (self.owed@ - c) as nat;
        }
        match &mut self.cur {
            Cur::Tag(TagC { attribute: Some(a), attributes, .. }) => {
                let ghost a0 = *a;
                append(&mut a.value, &self.buffer);
                proof {
                    let s = attributes_view(attributes@);
                    assert(s.push(attribute_view(a0)).drop_last() =~= s);
                }
            },
            _ => {
                self.fail();
            },
        }
    }

    // DOCTYPEs.

    pub fn create_doctype(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().create_doctype(), 0),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        self.create(Cur::Doctype(DoctypeX { name: None, public: None, system: None, force_quirks: false }));
    }

    pub fn force_quirks(&mut self)
        requires
            old(self).inv(),
            !(old(self).cur is Spent),
        ensures
            did(*old(self), *final(self), old(self).v().force_quirks(), 0),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        match &mut self.cur {
            Cur::Doctype(d) => {
                d.force_quirks = true;
            },
            _ => {
                self.fail();
            },
        }
    }

    #[allow(clippy::vec_init_then_push)]
    pub fn set_doctype_name(&mut self, c: u32)
        requires
            old(self).inv(),
            !(old(self).cur is Spent),
        ensures
            did(*old(self), *final(self), old(self).v().set_doctype_name(c), 1),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        let mut name: Vec<u32> = Vec::new();
        name.push(c);
        proof {
            assert(name@ =~= seq![c]);
            self.cost@ = self.cost@ + 1;
        }
        match &mut self.cur {
            Cur::Doctype(d) => {
                d.name = Some(name);
            },
            _ => {
                self.fail();
            },
        }
    }

    pub fn append_doctype_name(&mut self, c: u32)
        requires
            old(self).inv(),
            !(old(self).cur is Spent),
        ensures
            did(*old(self), *final(self), old(self).v().append_doctype_name(c), 1),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        proof {
            self.cost@ = self.cost@ + 1;
        }
        match &mut self.cur {
            Cur::Doctype(DoctypeX { name: Some(s), .. }) => {
                s.push(c);
            },
            _ => {
                self.fail();
            },
        }
    }

    pub fn empty_public(&mut self)
        requires
            old(self).inv(),
            !(old(self).cur is Spent),
        ensures
            did(*old(self), *final(self), old(self).v().empty_public(), 0),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        let s: Vec<u32> = Vec::new();
        assert(s@ =~= Seq::empty());
        match &mut self.cur {
            Cur::Doctype(d) => {
                d.public = Some(s);
            },
            _ => {
                self.fail();
            },
        }
    }

    pub fn append_public(&mut self, c: u32)
        requires
            old(self).inv(),
            !(old(self).cur is Spent),
        ensures
            did(*old(self), *final(self), old(self).v().append_public(c), 1),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        proof {
            self.cost@ = self.cost@ + 1;
        }
        match &mut self.cur {
            Cur::Doctype(DoctypeX { public: Some(s), .. }) => {
                s.push(c);
            },
            _ => {
                self.fail();
            },
        }
    }

    pub fn empty_system(&mut self)
        requires
            old(self).inv(),
            !(old(self).cur is Spent),
        ensures
            did(*old(self), *final(self), old(self).v().empty_system(), 0),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        let s: Vec<u32> = Vec::new();
        assert(s@ =~= Seq::empty());
        match &mut self.cur {
            Cur::Doctype(d) => {
                d.system = Some(s);
            },
            _ => {
                self.fail();
            },
        }
    }

    pub fn append_system(&mut self, c: u32)
        requires
            old(self).inv(),
            !(old(self).cur is Spent),
        ensures
            did(*old(self), *final(self), old(self).v().append_system(c), 1),
            !(final(self).cur is Spent),
            final(self).done == old(self).done,
            final(self).state == old(self).state,
    {
        proof {
            self.cost@ = self.cost@ + 1;
        }
        match &mut self.cur {
            Cur::Doctype(DoctypeX { system: Some(s), .. }) => {
                s.push(c);
            },
            _ => {
                self.fail();
            },
        }
    }
}

/// One more token.
proof fn lemma_tokens_push(s: Seq<TokenX>, t: TokenX)
    ensures
        tokens_view(s.push(t)) == tokens_view(s) + token_view(t),
{
    assert(s.push(t).drop_last() =~= s);
}

/// `has_name` as a quantifier.
proof fn lemma_has_name(tag: Tag, n: nat, name: Seq<u32>)
    requires
        n <= tag.attributes.len(),
    ensures
        has_name(tag, n, name) <==> exists|i: int| 0 <= i < n && (#[trigger] tag.attributes[i]).name == name,
    decreases n,
{
    if n > 0 {
        lemma_has_name(tag, (n - 1) as nat, name);
        assert(tag.attributes[n - 1].name == name || tag.attributes[n - 1].name != name);
    }
}

/// Whether one of the few attributes `s` has the name `name`.
fn is_among(s: &[AttributeX], name: &[u32]) -> (r: (bool, Ghost<nat>))
    requires
        s@.len() < MANY,
    ensures
        r.0 <==> exists|i: int| 0 <= i < s@.len() && (#[trigger] s@[i]).name@ == name@,
        r.1@ <= 9 * name@.len() + 20,
{
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    while i < s.len()
        invariant
            i <= s@.len() < MANY,
            forall|j: int| 0 <= j < i ==> (#[trigger] s@[j]).name@ != name@,
            cost <= i * (name@.len() + 2),
        decreases s@.len() - i,
    {
        let (r, Ghost(c)) = same(&s[i].name, name);
        proof {
            cost = cost + c + 1;
            assert((i + 1) * (name@.len() + 2) == i * (name@.len() + 2) + name@.len() + 2) by (nonlinear_arith);
            assert(cost <= 9 * name@.len() + 20) by (nonlinear_arith)
                requires
                    cost <= (i + 1) * (name@.len() + 2),
                    i + 1 < 8,
            ;
        }
        if r {
            return (true, Ghost(cost));
        }
        i += 1;
    }
    proof {
        assert(cost <= 9 * name@.len() + 20) by (nonlinear_arith)
            requires
                cost <= i * (name@.len() + 2),
                i < 8,
        ;
    }
    (false, Ghost(cost))
}

/// Puts `a` with the attributes of `t` that are done, and its name into the index if there is one or
/// there should be. The names were paid for as they were read.
fn add_attribute(t: &mut TagC, a: AttributeX) -> (r: Ghost<nat>)
    requires
        match old(t).index {
            Some(x) => x.wf() && names_of(x@, old(t).attributes@),
            None => old(t).attributes@.len() < MANY,
        },
    ensures
        final(t).attributes@ == old(t).attributes@.push(a),
        *final(t) == (TagC { attributes: final(t).attributes, index: final(t).index, ..*old(t) }),
        match final(t).index {
            Some(x) => x.wf() && names_of(x@, final(t).attributes@),
            None => final(t).attributes@.len() < MANY,
        },
        r@ + (if final(t).index is None { names_weight(final(t).attributes@) } else { 0 }) <= (if old(t).index is None {
            names_weight(old(t).attributes@)
        } else {
            0
        }) + ADD_C as nat * (a.name@.len() + 1) + 60,
{
    let ghost before = t.attributes@;
    proof {
        assert(before.push(a).drop_last() =~= before);
    }
    if let Some(x) = &mut t.index {
        let ghost set = x@;
        let Ghost(c) = x.add(&a.name);
        t.attributes.push(a);
        proof {
            lemma_names_push(set, before, a);
        }
        return Ghost(c + 1);
    }
    t.attributes.push(a);
    if t.attributes.len() < MANY {
        return Ghost(1);
    }
    let (mut x, Ghost(c0)) = Index::new();
    let ghost mut cost: nat = c0 + 1;
    let mut i: usize = 0;
    let ghost s = t.attributes@;
    while i < t.attributes.len()
        invariant
            s == t.attributes@,
            i <= s.len(),
            x.wf(),
            names_of(x@, s.take(i as int)),
            cost <= 41 + i + names_weight(s.take(i as int)),
            s.len() == MANY,
        decreases s.len() - i,
    {
        let ghost set = x@;
        let Ghost(c) = x.add(&t.attributes[i].name);
        proof {
            lemma_names_push(set, s.take(i as int), s[i as int]);
            assert(s.take(i + 1) =~= s.take(i as int).push(s[i as int]));
            assert(s.take(i + 1).drop_last() =~= s.take(i as int));
            cost = cost + c + 1;
        }
        i += 1;
    }
    proof {
        assert(s.take(i as int) =~= s);
    }
    t.index = Some(x);
    Ghost(cost)
}

proof fn lemma_names_push(set: Set<Seq<u32>>, s: Seq<AttributeX>, a: AttributeX)
    requires
        names_of(set, s),
    ensures
        names_of(set.insert(a.name@), s.push(a)),
{
    let t = s.push(a);
    assert forall|n: Seq<u32>| #[trigger] set.insert(a.name@).contains(n) implies exists|i: int| 0 <= i < t.len() && (#[trigger] t[i]).name@ == n by {
        if n == a.name@ {
            assert(t[s.len() as int].name@ == n);
        } else {
            let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).name@ == n;
            assert(t[i].name@ == n);
        }
    }
}

} // verus!
