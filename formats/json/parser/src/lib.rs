//! A JSON (RFC 8259) parser proven to give the outcome of its spec, `pruvo-json-spec`, for every input
//! ([`parse::parse`]; the statements are in [`theorems`], `formats/json/docs/0002-theorems.md`). The
//! strict profile, I-JSON (RFC 7493), is a check on the parsed value ([`strict::strict`]), proven to name
//! the first rule the value breaks; [`names`] finds repeated names by sorting.
//!
//! [`pruvo_core::interp::decode`] decodes the bytes; [`string`] and [`number`] read the tokens; [`parse`] is the loop over
//! the characters. The proof is in [`pos`] (the grammar by position), [`cont`] (what is left to read
//! and the value it leads to), [`state`] (the loop's invariant and depth) and [`unique`] (no text has
//! two values).

#![forbid(unsafe_code)]

pub mod cont;
pub mod names;
pub mod number;
pub mod parse;
pub mod pos;
pub mod result;
pub mod state;
pub mod strict;
pub mod string;
pub mod theorems;
pub mod unique;
