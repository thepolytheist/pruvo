//! A TOML 1.1.0 parser proven to give the outcome of its spec, `pruvo-toml-spec`, for every input
//! ([`parse::parse`]; the statements are in [`theorems`], `formats/toml/docs/0002-theorems.md`).
//!
//! It reads the text first, then what the text means:
//!
//! 1. [`read`] turns the characters into a flat list of steps ([`ops`]) and a list of the names in keys.
//!    [`string`], [`number`], [`date`], [`scalar`], [`key`] and [`ws`] read the tokens. [`machine`] and
//!    [`line`] prove that this is the one document the text writes.
//! 2. [`checks`] looks at every escape and every date and time.
//! 3. [`names`] gives equal names equal numbers, by sorting.
//! 4. [`eval`] goes over the steps and applies the table rule ([`insert`]) to a list of tables
//!    ([`store`]), each with a tree that finds a name by its number ([`tree`]). [`build`] and [`values`]
//!    make the value from the tables. [`arena`] and [`moves`] prove that a change to one table in the
//!    list is the spec's change to the document.
//!
//! Nothing recurses, so nesting never uses Rust's call stack.

#![forbid(unsafe_code)]

pub mod arena;
pub mod build;
pub mod checks;
pub mod date;
pub mod eval;
pub mod insert;
pub mod key;
pub mod line;
pub mod machine;
pub mod moves;
pub mod names;
pub mod number;
pub mod ops;
pub mod parse;
pub mod read;
pub mod result;
pub mod scalar;
pub mod store;
pub mod string;
pub mod theorems;
pub mod tree;
pub mod values;
pub mod ws;
