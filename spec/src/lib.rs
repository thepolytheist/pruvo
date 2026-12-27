//! Executable specification of XML 1.0 (Fifth Edition) and Namespaces in XML 1.0
//! (Third Edition), written in Verus.
//!
//! This is the trusted artifact of the project. Layout:
//!
//! - Modules at the top level (`attlist`, `chars`, `names`, `common`, `chardata`, `comment`, `defaults`, `document`, `dtd`, `pi`, `cdata`, `prolog`, `references`, `element`, `element_decl`,
//!   `encoding`, `entity_decl`, `entities`, `expansion`, `normalize`, `notation`, `grammar`,
//!   `traced`, `tree`, `model`, `rules`) hold the **spec**:
//!   `spec fn` definitions only, one per production or constraint, each citing the W3C
//!   section it encodes.
//! - [`interp`] holds the **executable reference interpreter**: checkers proven equal to
//!   the spec, and the proof lemmas they need. Changing it cannot change what the spec says.
//!
//! Rules for changing the spec are in `AGENTS.md`.

#![forbid(unsafe_code)]

pub mod attlist;
pub mod canonical;
pub mod cdata;
pub mod chardata;
pub mod chars;
pub mod comment;
pub mod common;
pub mod defaults;
pub mod docmodel;
pub mod document;
pub mod dtd;
pub mod element;
pub mod element_decl;
pub mod encoding;
pub mod entities;
pub mod entity_decl;
pub mod expansion;
pub use pruvo_core::grammar;
pub mod interp;
pub mod model;
pub mod names;
pub mod namespaces;
pub mod normalize;
pub mod notation;
pub mod nsnames;
pub mod outcome;
pub mod params;
pub mod pi;
pub mod prolog;
pub mod references;
pub mod rules;
pub mod traced;
pub mod tree;
