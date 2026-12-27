//! What a TOML parser must return, for any bytes and depth limit (`formats/toml/docs/0001-scope.md`,
//! section 2).

#[cfg(verus_only)]
use crate::document::Expression;
#[cfg(verus_only)]
use crate::document::{document_all, document_text};
use crate::rules::{Limit, Rule};
#[cfg(verus_only)]
use crate::scalar::Scalar;
#[cfg(verus_only)]
use crate::scalar::date_time_exists;
#[cfg(verus_only)]
use crate::syntax::p_toml;
use crate::table::Value;
#[cfg(verus_only)]
use crate::table::{depth, document_value};
#[cfg(verus_only)]
use pruvo_core::utf8::utf8_decode;
use vstd::prelude::*;

verus! {

/// The outcome of an input. A limit is not a rejection: it says nothing about whether the input is
/// TOML.
pub enum Outcome {
    /// The document, a `Value::Table`.
    Accepted(Value),
    NotToml(Rule),
    ResourceLimit(Limit),
}

/// The document that the text `s` writes. `interp::document::lemma_toml_has_document` proves that
/// every `toml` text has one. That none has two is a statement of the parser's theorems
/// (`formats/toml/docs/0002-theorems.md`), not proven yet.
pub open spec fn document_of(s: Seq<u32>) -> Seq<Expression> {
    choose|es: Seq<Expression>| #[trigger] document_text(es)(s)
}

/// A Unicode scalar value: any code point but a surrogate.
pub open spec fn scalar_value(c: u32) -> bool {
    c <= 0xD7FF || 0xE000 <= c <= 0x10FFFF
}

/// Every code point of every string and key is a Unicode scalar value. Only an escape can write one
/// that is not: "The escape codes must be Unicode scalar values".
pub open spec fn escapes_ok(es: Seq<Expression>) -> bool {
    document_all(
        es,
        |x: Scalar|
            match x {
                Scalar::String(c) => forall|i: int| 0 <= i < c.len() ==> scalar_value(#[trigger] c[i]),
                _ => true,
            },
    )
}

/// Every date, time and offset exists.
pub open spec fn date_times_ok(es: Seq<Expression>) -> bool {
    document_all(
        es,
        |x: Scalar|
            match x {
                Scalar::DateTime(d) => date_time_exists(d),
                _ => true,
            },
    )
}

/// The outcome of the bytes `x` with nesting allowed up to `max_depth`. Each rule covers the whole
/// document before the next is checked, in this order:
///
/// 1. `TOML-ILLEGAL-BYTE-SEQUENCE`: `x` is not well-formed UTF-8;
/// 2. `TOML-BYTE-ORDER-MARK`: its text starts with U+FEFF;
/// 3. `TOML-TEXT`: its text does not match `toml`;
/// 4. `TOML-ESCAPE`: an escape is not a Unicode scalar value;
/// 5. `TOML-DATE-TIME`: a date, a time or an offset does not exist;
/// 6. `TOML-KEY` or `TOML-TABLE`: a line breaks the table rule, and the first that does names it;
/// 7. the limit on nesting, checked last, so a text that is both wrong and too deep is wrong;
/// 8. the value.
pub open spec fn spec_result(x: Seq<u8>, max_depth: nat) -> Outcome {
    let (s, well_formed) = utf8_decode(x);
    let es = document_of(s);
    if !well_formed {
        Outcome::NotToml(Rule::IllegalByteSequence)
    } else if s.len() > 0 && s[0] == 0xFEFF {
        Outcome::NotToml(Rule::ByteOrderMark)
    } else if !p_toml()(s) {
        Outcome::NotToml(Rule::Text)
    } else if !escapes_ok(es) {
        Outcome::NotToml(Rule::Escape)
    } else if !date_times_ok(es) {
        Outcome::NotToml(Rule::DateTime)
    } else {
        match document_value(es) {
            Err(rule) => Outcome::NotToml(rule),
            Ok(v) => if depth(v) > max_depth {
                Outcome::ResourceLimit(Limit::NestingDepth)
            } else {
                Outcome::Accepted(v)
            },
        }
    }
}

} // verus!
