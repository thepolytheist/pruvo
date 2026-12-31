//! Processing instructions: `pruvo_html_spec::instruction`.
//!
//! Each function is the spec's of the same name, phrase by phrase, on a [`Tok`]. `k` has consumed the next
//! input character, `c`.

use crate::chars::*;
use crate::tok::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use pruvo_html_spec::errors::Error;
#[cfg(verus_only)]
use pruvo_html_spec::instruction as spec;
use pruvo_html_spec::tokenizer::State;
#[cfg(verus_only)]
use pruvo_html_spec::tokenizer::Token;
use vstd::prelude::*;

verus! {

/// §13.2.5.72, "Processing instruction open state".
pub fn processing_instruction_open(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ProcessingInstructionOpen,
    ensures
        stepped(*old(k), *final(k), spec::processing_instruction_open(old(k).v(), c)),
{
    match c {
        // ASCII alpha, U+005F LOW LINE (_)
        Some(c) if is_alpha(c) || c == 0x5F => {
            k.reconsume(State::ProcessingInstructionTarget);
        },
        // EOF
        None => {
            k.error(Error::EofInProcessingInstruction);
            k.emit_eof();
        },
        // Anything else
        _ => {
            k.error(Error::InvalidFirstCharacterOfProcessingInstructionTarget);
            k.convert_buffer_to_comment();
            k.reconsume(State::BogusComment);
        },
    }
}

/// §13.2.5.73, "Processing instruction target state".
pub fn processing_instruction_target(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ProcessingInstructionTarget,
    ensures
        stepped(*old(k), *final(k), spec::processing_instruction_target(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE,
        // U+003F QUESTION MARK (?), U+003E GREATER-THAN SIGN (>)
        Some(c) if is_space(c) || c == 0x3F || c == 0x3E => {
            proof {
                reveal_strlit("xml");
                assert(str("xml") =~= seq![0x78u32, 0x6Du32, 0x6Cu32]);
            }
            proof {
                reveal_strlit("xml-stylesheet");
                assert(str("xml-stylesheet") =~= seq![0x78u32, 0x6Du32, 0x6Cu32, 0x2Du32, 0x73u32, 0x74u32, 0x79u32, 0x6Cu32, 0x65u32, 0x73u32, 0x68u32, 0x65u32, 0x65u32, 0x74u32]);
            }
            if k.buffer_is_ignoring_case(&[0x78, 0x6D, 0x6C]) || k.buffer_is_ignoring_case(
            &[0x78, 0x6D, 0x6C, 0x2D, 0x73, 0x74, 0x79, 0x6C, 0x65, 0x73, 0x68, 0x65, 0x65, 0x74],
        ) {
                k.error(Error::DisallowedProcessingInstructionTarget);
                k.convert_buffer_to_comment();
                k.reconsume(State::BogusComment);
            } else {
                k.create_instruction();
                k.reconsume(State::AfterProcessingInstructionTarget);
            }
        },
        // ASCII alphanumeric, U+002D HYPHEN-MINUS (-), U+005F LOW LINE (_)
        Some(c) if is_alphanumeric(c) || c == 0x2D || c == 0x5F => {
            k.append_buffer(c);
        },
        // EOF
        None => {
            k.error(Error::EofInProcessingInstruction);
            k.emit_eof();
        },
        // Anything else
        _ => {
            k.error(Error::InvalidProcessingInstructionTarget);
            k.convert_buffer_to_comment();
            k.reconsume(State::BogusComment);
        },
    }
}

/// §13.2.5.74, "After processing instruction target state".
pub fn after_processing_instruction_target(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is AfterProcessingInstructionTarget,
    ensures
        stepped(*old(k), *final(k), spec::after_processing_instruction_target(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
        },
        // Anything else
        _ => {
            k.reconsume(State::ProcessingInstructionData);
        },
    }
}

/// §13.2.5.75, "Processing instruction data state".
pub fn processing_instruction_data(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ProcessingInstructionData,
    ensures
        stepped(*old(k), *final(k), spec::processing_instruction_data(old(k).v(), c)),
{
    match c {
        // U+003F QUESTION MARK (?)
        Some(0x3F) => {
            k.switch(State::ProcessingInstructionQuestionable);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.switch(State::Data);
            k.emit_current();
        },
        // EOF
        None => {
            k.error(Error::EofInProcessingInstruction);
            k.emit_eof();
        },
        // Anything else
        Some(c) => {
            k.append_instruction(c);
        },
    }
}

/// §13.2.5.76, "Processing instruction questionable state".
pub fn processing_instruction_questionable(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is ProcessingInstructionQuestionable,
    ensures
        stepped(*old(k), *final(k), spec::processing_instruction_questionable(old(k).v(), c)),
{
    match c {
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.switch(State::Data);
            k.emit_current();
        },
        // EOF
        None => {
            k.error(Error::EofInProcessingInstruction);
            k.emit_eof();
        },
        // Anything else
        _ => {
            k.append_instruction(0x3F);
            k.reconsume(State::ProcessingInstructionData);
        },
    }
}

} // verus!
