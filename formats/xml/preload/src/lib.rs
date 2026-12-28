//! `libpruvo_preload` (decision 0024): loaded with `LD_PRELOAD` ahead of a shared libxml2, it
//! replaces libxml2's XML parse entry points, so a program built against libxml2, such as lxml,
//! parses XML with the verified parser while every other libxml2 function stays libxml2's.
//!
//! This crate is outside the proofs and part of the trusted computing base. Its parts:
//!
//! - [`encoding`]: in safe Rust, the bytes the verified parser reads for a caller-named
//!   encoding, converted to UTF-8 where decision 0024 says so, or why the name is refused.
//! - [`plan`]: in safe Rust, the SAX2 events an accepted document is replayed as, worked out
//!   from the tree of `pruvo_xml_ffi_core::tree`.
//! - `sys` (Linux only): the exported C functions, libxml2 looked up with `dlsym`, the replay,
//!   the element handlers, the push parser's buffers and the errors; the only module allowed
//!   `unsafe` code.
//!
//! The library exports only its own functions: it depends on `pruvo-xml-ffi-core`, which exports
//! none, and not on `pruvo-xml-ffi`, whose `libpruvo_xml_ffi` functions would replace libxml2's.

#![deny(unsafe_code)]

pub mod encoding;
pub mod plan;
#[cfg(target_os = "linux")]
#[allow(unsafe_code)]
mod sys;
