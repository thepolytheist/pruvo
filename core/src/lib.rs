//! What the formats Pruvo specifies have in common (decision 0016): the grammar combinators their
//! productions are written with, and the matcher and lemmas their checkers are built from.
//!
//! - [`grammar`] is **trusted**: spec definitions only, part of every format's spec.
//! - [`context`] is **trusted** too: grammars that also see the text around a match.
//! - [`machine`] is **trusted** too: what an algorithm written as a state and a step gives.
//! - [`utf8`] is **trusted** too: UTF-8 decoding, for the formats read from bytes.
//! - [`interp`] holds executable code and proofs. Changing it cannot change what a spec says.
//!
//! Nothing here may depend on a format. `pruvo-xml-spec` re-exports these modules under its own paths
//! (`pruvo_xml_spec::grammar`, `pruvo_xml_spec::interp::wends`, ...).

#![forbid(unsafe_code)]

pub mod context;
pub mod grammar;
pub mod interp;
pub mod machine;
pub mod utf8;
