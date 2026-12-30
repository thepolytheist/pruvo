//! HTML's tokenizer, proven to give the outcome of its spec, `pruvo-html-spec`, for every input
//! ([`tokenize::tokenize`]; the statements are in [`theorems`], `formats/html/docs/0002-theorems.md`).
//! There is no tree builder yet.
//!
//! 1. [`input`] turns the bytes into characters and normalizes newlines.
//! 2. [`tokenize`] runs the machine: it calls the function of the current state until the input ends.
//! 3. [`text`], [`script`], [`tag`], [`comment`], [`doctype`], [`instruction`] and [`reference`] have the
//!    states, one function each, in the modules that the spec has them in.
//! 4. [`tok`] is the machine's memory, with a method for each phrase of the standard. It uses [`index`] to
//!    find a repeated attribute, [`names`] to find a character reference's name, and [`chars`].
//!
//! Each state is proven to take the same step as the spec's state, so the run is the spec's run.

#![forbid(unsafe_code)]

pub mod chars;
pub mod comment;
pub mod doctype;
pub mod index;
pub mod input;
pub mod instruction;
pub mod names;
pub mod reference;
pub mod result;
pub mod script;
pub mod tag;
pub mod text;
pub mod theorems;
pub mod tok;
pub mod tokenize;
