//! The specification of YAML 1.2.2, with the choices of `formats/yaml/docs/0001-scope.md` for its syntax and of
//! `formats/yaml/docs/0004-values-scope.md` for its values.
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
//! 6. [`value`]: what a scalar means under the Core schema, and when two values are equal (§10.3, §3.2.1.3).
//! 7. [`load`]: the value of each document, with its aliases copied, and what a loader must return.
//!
//! [`rules`] names every rejection and limit. [`interp`] holds only proofs about these definitions, so
//! changing it cannot change what they say.
//!
//! The first five are the first milestone, whose parser is `pruvo_yaml::parse`. The last two are the second.

#![forbid(unsafe_code)]

pub use pruvo_core::{context, grammar, utf8};

pub mod block;
pub mod chars;
pub mod compose;
pub mod encoding;
pub mod flow;
pub mod interp;
pub mod load;
pub mod outcome;
pub mod rules;
pub mod stream;
pub mod structures;
pub mod tree;
pub mod value;
