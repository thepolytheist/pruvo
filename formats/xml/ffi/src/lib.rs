//! libxml2-compatible C ABI subset (Phase 4 in `docs/plan.md`, decision 0023).
//!
//! This crate is outside the proofs and part of the trusted computing base, so it must stay
//! small and be fuzzed continuously. Its parts:
//!
//! - [`entry`], [`tree`], [`codes`] and [`capi::types`]: the safe parts, in `pruvo-xml-ffi-core`, shared
//!   with `libpruvo_preload` (decision 0024) and re-exported here: the size gate in front of the
//!   verified parser (decision 0022), the tree built from its model, libxml2's error codes and
//!   option classes, and libxml2's structs.
//! - [`capi`]: the C functions and every raw pointer; the only module allowed `unsafe` code.
//!
//! The crate builds as `libpruvo_xml_ffi` (a C `cdylib` and `staticlib`, and a Rust library).

#![deny(unsafe_code)]

/// Rust's allocations in this library are mimalloc's (decision 0030), the blocks a C tree lives in
/// among them. What a caller may free with `xmlFree` is `malloc`'s, as decision 0023 item 8
/// requires: `capi` calls `malloc` and `calloc` directly for it.
#[cfg(feature = "mimalloc")]
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

#[allow(unsafe_code)]
pub mod capi;
pub use pruvo_xml_ffi_core::{codes, entry, tree};
