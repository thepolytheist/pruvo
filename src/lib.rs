//! Pruvo is a method for building specifications that people can trust, and parsers proven against
//! them. The method guide is in `docs/method/`, and the formats it has been applied to are in
//! `formats/`.
//!
//! This crate is the repository's facade. It only re-exports the executable specification of XML,
//! the first format ([`spec`]). Every format's specification and parser is a crate of its own, such
//! as `pruvo-json-spec` and `pruvo-json`.

pub use pruvo_xml_spec as spec;
