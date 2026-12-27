//! What the formats Pruvo specifies have in common (decision 0016): the grammar combinators their
//! productions are written with, and the matcher and lemmas their checkers are built from.
//!
//! - [`grammar`] is **trusted**: spec definitions only, part of every format's spec.
//! - [`utf8`] is **trusted** too: UTF-8 decoding, for the formats read from bytes.
//! - [`interp`] holds executable code and proofs. Changing it cannot change what a spec says.
//!
//! Nothing here may depend on a format. `pruvo-spec` re-exports these modules under its own paths
//! (`pruvo_spec::grammar`, `pruvo_spec::interp::wends`, ...).

#![forbid(unsafe_code)]

pub mod grammar;
pub mod interp;
pub mod utf8;
