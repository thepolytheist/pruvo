//! The specification of HTML, the WHATWG HTML Standard at commit
//! `dfb63a41172a0a91253f9165cf6db69cd6a396ca`, with the choices of `formats/html/docs/0001-scope.md`.
//!
//! So far this is its first milestone, the tokenizer (§13.2.5). **Tokens alone are not a safe way to
//! read a page**: in a real parse the tree builder switches the tokenizer's state, for example after
//! `<script>`, so the tokens of a whole page read here are not the ones a browser sees.
//!
//! **The trusted artifact.** The standard describes a machine, and so does this (decision 0033). A
//! reader who wants to know what Pruvo means by HTML reads these modules, in this order, against the
//! standard's text:
//!
//! 1. [`chars`]: the classes of characters.
//! 2. [`input`]: from bytes to the characters that the tokenizer reads (§13.2.3).
//! 3. [`errors`]: the parse errors (§13.2.2).
//! 4. [`tokenizer`]: the tokens, the tokenizer's memory and each thing a state can do to it.
//! 5. The 84 states, one function each: [`text`], [`script`], [`tag`], [`comment`], [`doctype`],
//!    [`instruction`] and [`reference`], with the 2,231 names of [`entities`].
//! 6. [`outcome`]: which function is which state, and what a tokenizer must return for any input.
//!
//! [`interp`] holds only proofs about these definitions, so changing it cannot change what they say.

#![forbid(unsafe_code)]

/// Strings, running a machine, and UTF-8 (`pruvo-core`).
pub use pruvo_core::{grammar, machine, utf8};

pub mod chars;
pub mod comment;
pub mod doctype;
pub mod entities;
pub mod errors;
pub mod input;
pub mod instruction;
pub mod interp;
pub mod outcome;
pub mod reference;
pub mod script;
pub mod tag;
pub mod text;
pub mod tokenizer;
