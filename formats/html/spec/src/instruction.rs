//! Processing instructions (§13.2.5.72 to §13.2.5.76).
//!
//! In every state, `k` is the tokenizer once it has consumed the next input character, and `c` is that
//! character: "the current input character". Each case is headed by the characters it is for.

#[cfg(verus_only)]
use crate::chars::*;
#[cfg(verus_only)]
use crate::errors::Error;
#[cfg(verus_only)]
use crate::tokenizer::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// §13.2.5.72, "Processing instruction open state".
pub open spec fn processing_instruction_open(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // ASCII alpha, U+005F LOW LINE (_)
        Some(c) if alpha(c) || c == 0x5F => k.reconsume(State::ProcessingInstructionTarget),
        // EOF
        None => k.error(Error::EofInProcessingInstruction).emit_eof(),
        // Anything else
        _ => k.error(
            Error::InvalidFirstCharacterOfProcessingInstructionTarget,
        ).convert_buffer_to_comment().reconsume(State::BogusComment),
    }
}

/// §13.2.5.73, "Processing instruction target state".
pub open spec fn processing_instruction_target(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE,
        // U+003F QUESTION MARK (?), U+003E GREATER-THAN SIGN (>)
        Some(c) if space(c) || c == 0x3F || c == 0x3E => {
            let target = k.temporary_buffer;
            if matches_ignoring_case(target, str("xml")) || matches_ignoring_case(
                target,
                str("xml-stylesheet"),
            ) {
                k.error(
                    Error::DisallowedProcessingInstructionTarget,
                ).convert_buffer_to_comment().reconsume(State::BogusComment)
            } else {
                k.create(Token::ProcessingInstruction { target, data: Seq::empty() }).reconsume(
                    State::AfterProcessingInstructionTarget,
                )
            }
        },
        // ASCII alphanumeric, U+002D HYPHEN-MINUS (-), U+005F LOW LINE (_)
        Some(c) if alphanumeric(c) || c == 0x2D || c == 0x5F => k.append_buffer(c),
        // EOF
        None => k.error(Error::EofInProcessingInstruction).emit_eof(),
        // Anything else
        _ => k.error(
            Error::InvalidProcessingInstructionTarget,
        ).convert_buffer_to_comment().reconsume(State::BogusComment),
    }
}

/// §13.2.5.74, "After processing instruction target state".
pub open spec fn after_processing_instruction_target(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k,
        // Anything else
        _ => k.reconsume(State::ProcessingInstructionData),
    }
}

/// §13.2.5.75, "Processing instruction data state".
pub open spec fn processing_instruction_data(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+003F QUESTION MARK (?)
        Some(0x3F) => k.switch(State::ProcessingInstructionQuestionable),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.switch(State::Data).emit_current(),
        // EOF
        None => k.error(Error::EofInProcessingInstruction).emit_eof(),
        // Anything else
        Some(c) => k.append_instruction(c),
    }
}

/// §13.2.5.76, "Processing instruction questionable state".
pub open spec fn processing_instruction_questionable(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.switch(State::Data).emit_current(),
        // EOF
        None => k.error(Error::EofInProcessingInstruction).emit_eof(),
        // Anything else
        _ => k.append_instruction(0x3F).reconsume(State::ProcessingInstructionData),
    }
}

} // verus!
