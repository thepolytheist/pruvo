//! Executable specification of XML 1.0 (Fifth Edition) and Namespaces in XML 1.0
//! (Third Edition), written in Verus.
//!
//! This is the trusted artifact of the project. Layout:
//!
//! - Modules at the top level (`chars`, `names`, `prolog`, `element`, `encoding`, `model`, `rules`) hold the **spec**:
//!   `spec fn` definitions only, one per production or constraint, each citing the W3C
//!   section it encodes.
//! - [`interp`] holds the **executable reference interpreter**: checkers proven equal to
//!   the spec, and the proof lemmas they need. Changing it cannot change what the spec says.
//!
//! Rules for changing the spec are in `AGENTS.md`.

#![forbid(unsafe_code)]

pub mod chars;
pub mod element;
pub mod encoding;
pub mod interp;
pub mod model;
pub mod names;
pub mod prolog;
pub mod rules;
