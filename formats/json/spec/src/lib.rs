//! The specification of JSON: RFC 8259, with the choices of `formats/json/docs/0001-scope.md`.
//!
//! **The trusted artifact.** A reader who wants to know what Pruvo means by JSON reads these
//! modules, in this order, against the RFC:
//!
//! 1. [`syntax`]: the grammar of §2 to §7, one function per ABNF rule.
//! 2. [`value`]: the values, and the texts that stand for each one.
//! 3. [`outcome`]: what a parser must return for any bytes, given a depth limit.
//! 4. [`strict`]: the strict profile, I-JSON's rules on contents (RFC 7493).
//!
//! [`rules`] names every rejection and limit. [`interp`] holds only proofs about these definitions,
//! so changing it cannot change what they say.

#![forbid(unsafe_code)]

/// The grammar combinators the rules are written with, and UTF-8 decoding (`pruvo-core`).
pub use pruvo_core::{grammar, utf8};

pub mod interp;
pub mod outcome;
pub mod rules;
pub mod strict;
pub mod syntax;
pub mod value;
