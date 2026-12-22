//! libxml2-compatible C ABI subset (Phase 4 in `docs/plan.md`, decision 0023).
//!
//! This crate is outside the proofs and part of the trusted computing base, so it must stay
//! small and be fuzzed continuously. Its parts:
//!
//! - [`entry::parse_checked`]: the gate every entry point goes through, the verified parser's
//!   entry point `pruvo_parser::parse::parse` behind the size checks its precondition asks for
//!   (decision 0022).
//! - [`tree`]: the tree the C functions return, built in safe Rust from the parser's model.
//! - [`codes`]: the libxml2 error code of each rule, and what each parser option means here.
//! - [`capi`]: libxml2's structs, the C functions and every raw pointer; the only module allowed
//!   `unsafe` code.
//!
//! The crate builds as `libpruvo_xml` (a C `cdylib` and `staticlib`, and a Rust library).

#![deny(unsafe_code)]

#[allow(unsafe_code)]
pub mod capi;
pub mod codes;
pub mod entry;
pub mod tree;
