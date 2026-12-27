//! Proofs about the definitions of this crate. Nothing here can change what they say.
//!
//! TOML has one implementation (decision 0016, section 3.11), the parser in `formats/toml/parser`, so
//! this crate has no checkers of its own.

pub mod document;
pub mod examples;
pub mod table;
