//! The TOML parser. So far only what it has to prove: its result type and the theorem statements
//! ([`theorems`], `formats/toml/docs/0002-theorems.md`), written and reviewed before the parser.

#![forbid(unsafe_code)]

pub mod result;
pub mod theorems;
