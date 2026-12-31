//! HTML's tokenizer, proven to give the outcome of its spec, `pruvo-html-spec`, for every input
//! ([`tokenize::tokenize`]; the statements are in [`theorems`], `formats/html/docs/0002-theorems.md`).
//! The tree builder is the next step: so far it has its result type ([`tree_result`]) and the statements
//! of what it will promise ([`tree_theorems`], `formats/html/docs/0004-tree-theorems.md`).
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

pub mod adjust;
pub mod build;
pub mod chars;
pub mod comment;
pub mod doctype;
pub mod index;
pub mod input;
pub mod instruction;
pub mod modes;
pub mod names;
pub mod nodes;
pub mod parse;
pub mod quirks;
pub mod reference;
pub mod result;
pub mod run;
pub mod script;
pub mod tag;
pub mod text;
pub mod theorems;
pub mod tok;
pub mod token;
pub mod tokenize;
pub mod tree_result;
pub mod tree_theorems;
pub mod words;
