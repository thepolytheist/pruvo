//! HTML's parser, proven to give the outcome of its spec, `pruvo-html-spec`, for every input. [`parse::parse`]
//! gives the tree of a document or a fragment (the statements are in [`tree_theorems`],
//! `formats/html/docs/0004-tree-theorems.md`), and [`tokenize::tokenize`] only the tokens ([`theorems`],
//! `formats/html/docs/0002-theorems.md`).
//!
//! 1. [`input`] turns the bytes into characters and normalizes newlines.
//! 2. [`tokenize`] takes a step of the tokenizer: it calls the function of the current state.
//!    [`text`], [`script`], [`tag`], [`comment`], [`doctype`], [`instruction`] and [`reference`] have the
//!    states, one function each, in the modules that the spec has them in. [`tok`] is its memory, with a
//!    method for each phrase of the standard. It uses [`index`] to find a repeated attribute, [`names`] to
//!    find a character reference's name, and [`chars`].
//! 3. [`run`] gives each token to the tree builder as soon as it is there, because a token can change how the
//!    text after it is read.
//! 4. [`modes`] has the tree builder's insertion modes, one function each. [`build`] is its memory, with a
//!    method for each phrase. It uses [`nodes`], the list of nodes, [`words`] to compare names, [`adjust`] for
//!    the names that change in SVG and MathML, and [`quirks`] for the DOCTYPE.
//!
//! 5. [`tally`] adds up what the run costs, and [`bounds`] has the theorems about the tree. Both are proofs only.
//!
//! Each state and each mode is proven to do what the spec's does, so the run is the spec's run.

#![forbid(unsafe_code)]

pub mod adjust;
pub mod bounds;
pub mod build;
pub mod chars;
pub mod comment;
pub mod cuts;
pub mod doctype;
pub mod index;
pub mod input;
pub mod instruction;
pub mod kin;
pub mod marker;
pub mod modes;
pub mod names;
pub mod nodes;
pub mod parse;
pub mod patch;
pub mod quirks;
pub mod reference;
pub mod result;
pub mod run;
pub mod script;
pub mod select;
pub mod tag;
pub mod tally;
pub mod text;
pub mod theorems;
pub mod tok;
pub mod token;
pub mod tokenize;
pub mod tree_result;
pub mod tree_theorems;
pub mod words;
