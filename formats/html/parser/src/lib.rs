//! The HTML tokenizer to be proven to give the outcome of its spec, `pruvo-html-spec`, for every input.
//! So far it has its result type ([`result`]) and the statements of what it will promise ([`theorems`],
//! `formats/html/docs/0002-theorems.md`). The tokenizer itself is the next pull request.

#![forbid(unsafe_code)]

pub mod result;
pub mod theorems;
