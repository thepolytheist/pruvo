//! The safe parts shared by the two C libraries, `libpruvo_xml_ffi` (`pruvo-xml-ffi`, decision 0023)
//! and `libpruvo_preload` (`pruvo-xml-preload`, decision 0024). Nothing here exports a C symbol or
//! touches C memory, so each library exports only the functions it defines itself.
//!
//! - [`entry::parse_checked`]: the gate every entry point goes through, the verified parser's
//!   entry point `pruvo_xml::parse::parse` behind the size checks its precondition asks for
//!   (decision 0022).
//! - [`tree`]: the tree of a document, built in safe Rust from the parser's model.
//! - [`codes`]: the libxml2 error code of each rule, and what each parser option means here.
//! - [`types`]: libxml2 2.15.4's public structs and constants, checked against the pinned headers
//!   by `formats/xml/ffi/tests/layout.rs`.

#![forbid(unsafe_code)]

pub mod codes;
pub mod entry;
pub mod tree;
pub mod types;
