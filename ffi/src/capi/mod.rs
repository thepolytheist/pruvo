//! The C side of the shim (decision 0023, item 9): libxml2's public structs, constants and,
//! later, every `extern "C"` function and raw pointer. Nothing outside this module touches C
//! memory.
//!
//! So far it has the structs and constants ([`types`]), checked against the pinned libxml2
//! headers by `ffi/tests/layout.rs`.

pub mod types;
