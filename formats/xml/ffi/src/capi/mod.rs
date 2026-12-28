//! The C side of the shim (decision 0023, item 9): libxml2's public structs and constants, every
//! `extern "C"` function and every raw pointer. Nothing outside this module touches C memory,
//! and the rest of the crate denies `unsafe` code.
//!
//! - [`types`]: libxml2 2.15.4's structs and constants (`pruvo_xml_ffi_core::types`, re-exported),
//!   checked against the pinned headers by `formats/xml/ffi/tests/layout.rs`.
//! - [`access`]: `xmlHasProp`, `xmlGetProp`, `xmlGetNsProp`, `xmlNodeGetContent`, `xmlSearchNs`
//!   and `xmlSearchNsByHref`.
//! - [`alloc`]: `xmlMalloc`, `xmlMallocAtomic`, `xmlRealloc`, `xmlFree` and `xmlMemStrdup`.
//! - [`error`]: the thread's last error, `xmlGetLastError` and `xmlResetLastError`.
//! - `build`: the C tree built from the model, in the memory `store` gives.
//! - [`free`]: frees a document (`xmlFreeDoc`).
//! - [`read`]: `xmlReadMemory`, `xmlReadFile`, `xmlParseDoc`, `pruvoReadMemoryBudget` and
//!   `xmlDocGetRootElement`.
//! - `store`: the memory of a document's nodes and strings.

#![deny(unsafe_op_in_unsafe_fn, clippy::undocumented_unsafe_blocks)]

pub mod access;
pub mod alloc;
mod build;
pub mod error;
pub mod free;
mod libc;
pub mod read;
mod store;
pub use pruvo_xml_ffi_core::types;
