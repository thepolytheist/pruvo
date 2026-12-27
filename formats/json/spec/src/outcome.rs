//! What a JSON parser must return, for any bytes and depth limit (`formats/json/docs/0001-scope.md`,
//! section 2).

use crate::rules::{Limit, Rule};
#[cfg(verus_only)]
use crate::syntax::p_json_text;
use crate::value::Value;
#[cfg(verus_only)]
use crate::value::{depth, json_text_of};
#[cfg(verus_only)]
use pruvo_core::utf8::utf8_decode;
use vstd::prelude::*;

verus! {

/// The outcome of an input. A limit is not a rejection: it says nothing about whether the input is
/// JSON.
pub enum Outcome {
    Accepted(Value),
    NotJson(Rule),
    ResourceLimit(Limit),
}

/// The value of the JSON text `s`. `interp::value::lemma_json_text_has_value` proves that every
/// `JSON-text` has one. That none has two is not proven yet; the parser's proof has to show it, since
/// what the parser returns must equal this choice.
pub open spec fn value_of(s: Seq<u32>) -> Value {
    choose|v: Value| #[trigger] json_text_of(v)(s)
}

/// The outcome of the bytes `x` with nesting allowed up to `max_depth`. In order:
///
/// 1. `JSON-ILLEGAL-BYTE-SEQUENCE`: `x` is not well-formed UTF-8, RFC 8259 §8.1;
/// 2. `JSON-BYTE-ORDER-MARK`: its text starts with U+FEFF, §8.1;
/// 3. `JSON-TEXT`: its text is not a `JSON-text`, §2;
/// 4. the limit on nesting, §9, checked last, so a text that is both malformed and too deep is
///    malformed;
/// 5. the value.
pub open spec fn spec_result(x: Seq<u8>, max_depth: nat) -> Outcome {
    let (s, well_formed) = utf8_decode(x);
    if !well_formed {
        Outcome::NotJson(Rule::IllegalByteSequence)
    } else if s.len() > 0 && s[0] == 0xFEFF {
        Outcome::NotJson(Rule::ByteOrderMark)
    } else if !p_json_text()(s) {
        Outcome::NotJson(Rule::Text)
    } else if depth(value_of(s)) > max_depth {
        Outcome::ResourceLimit(Limit::NestingDepth)
    } else {
        Outcome::Accepted(value_of(s))
    }
}

} // verus!
