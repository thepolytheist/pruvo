//! The specification of YAML 1.2.2's syntax, with the choices of `formats/yaml/docs/0001-scope.md`.
//!
//! **The trusted artifact.** A reader who wants to know what Pruvo means by YAML reads these modules, in
//! this order, against the standard's text (`spec.md` of YAML 1.2.2):
//!
//! 1. [`encoding`]: from bytes to characters (§5.2).
//! 2. [`tree`]: what a stream says, as documents and nodes, and how what the productions emit becomes them.
//! 3. [`chars`], [`structures`], [`flow`], [`block`] and [`stream`]: the 211 productions, one module for each
//!    of chapters 5 to 9.
//! 4. [`compose`]: the rules on escapes, directives, tags and aliases that no production states.
//! 5. [`outcome`]: what a parser must return for any bytes, given a depth limit.
//!
//! [`rules`] names every rejection and limit. [`interp`] holds only proofs about these definitions, so
//! changing it cannot change what they say.
//!
//! What a scalar means (`1` as an integer), whether keys are equal, and what an alias copies are the second
//! milestone's.

#![forbid(unsafe_code)]

pub use pruvo_core::{context, grammar, utf8};

pub mod block;
pub mod chars;
pub mod compose;
pub mod encoding;
pub mod flow;
pub mod interp;
pub mod outcome;
pub mod rules;
pub mod stream;
pub mod structures;
pub mod tree;
