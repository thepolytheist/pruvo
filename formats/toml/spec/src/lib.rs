//! The specification of TOML 1.1.0, with the choices of `formats/toml/docs/0001-scope.md`.
//!
//! **The trusted artifact.** A reader who wants to know what Pruvo means by TOML reads these
//! modules, in this order, against the standard's text (`toml.md`) and grammar (`toml.abnf`):
//!
//! 1. [`syntax`]: the grammar, one function per ABNF rule.
//! 2. [`scalar`]: what a string, a number, a boolean or a date-time stands for.
//! 3. [`document`]: a document as it is written, line by line, and the texts of each.
//! 4. [`table`]: the tables that those lines define, and which lines may not follow which.
//! 5. [`outcome`]: what a parser must return for any bytes, given a depth limit.
//!
//! [`rules`] names every rejection and limit. [`interp`] holds only proofs about these definitions,
//! so changing it cannot change what they say.

#![forbid(unsafe_code)]

/// The grammar combinators the rules are written with, and UTF-8 decoding (`pruvo-core`).
pub use pruvo_core::{grammar, utf8};

pub mod document;
pub mod interp;
pub mod outcome;
pub mod rules;
pub mod scalar;
pub mod syntax;
pub mod table;
