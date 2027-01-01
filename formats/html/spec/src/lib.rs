//! The specification of HTML, the WHATWG HTML Standard at commit
//! `dfb63a41172a0a91253f9165cf6db69cd6a396ca`, with the choices of `formats/html/docs/0001-scope.md`.
//!
//! It has two outcomes for a caller: the tree of a document or a fragment ([`document`]), and the tokens
//! of a text ([`outcome`]). **Tokens alone are not a safe way to read a page**: in a real parse the tree
//! builder switches the tokenizer's state, for example after `<script>`, so the tokens of a whole page
//! read alone are not the ones a browser sees.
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
//! 7. [`tree`]: the nodes, and how the tree changes.
//! 8. [`tree_errors`]: the parse errors of the tree builder.
//! 9. [`builder`]: the tree builder's memory, and each thing an insertion mode can do to it, with the
//!    names that change in SVG and MathML ([`foreign_names`]) and the DOCTYPEs that mean quirks mode
//!    ([`quirks`]).
//! 10. Patching, by which a `template` element replaces a part of the tree: [`marker`] finds the part, and
//!     [`patch`] prepares and ends it.
//! 11. [`select`]: which option of a `select` is chosen, and the copies of it that `selectedcontent` elements
//!     are filled with.
//! 12. The 21 insertion modes, one function each: [`head`], [`body`] with [`adoption`], [`table`],
//!     [`template`] and [`after`]; and the rules for [`foreign`] content.
//! 13. [`document`]: the step of the whole parser, and what it must return for any input.
//!
//! [`interp`] holds only proofs about these definitions, so changing it cannot change what they say.

#![forbid(unsafe_code)]

/// Strings, running a machine, and UTF-8 (`pruvo-core`).
pub use pruvo_core::{grammar, machine, utf8};

pub mod adoption;
pub mod after;
pub mod body;
pub mod builder;
pub mod chars;
pub mod comment;
pub mod doctype;
pub mod document;
pub mod entities;
pub mod errors;
pub mod foreign;
pub mod foreign_names;
pub mod head;
pub mod input;
pub mod instruction;
pub mod interp;
pub mod marker;
pub mod outcome;
pub mod patch;
pub mod quirks;
pub mod reference;
pub mod script;
pub mod select;
pub mod table;
pub mod tag;
pub mod template;
pub mod text;
pub mod tokenizer;
pub mod tree;
pub mod tree_errors;
