//! The C side of the shim (decision 0023, item 9): libxml2's public structs and constants, every
//! `extern "C"` function and every raw pointer. Nothing outside this module touches C memory,
//! and the rest of the crate denies `unsafe` code.
//!
//! - [`types`]: libxml2 2.15.4's structs and constants (`pruvo_ffi_core::types`, re-exported),
//!   checked against the pinned headers by `ffi/tests/layout.rs`.
//! - [`access`]: `xmlHasProp`, `xmlGetProp`, `xmlGetNsProp`, `xmlNodeGetContent`, `xmlSearchNs`
//!   and `xmlSearchNsByHref`.
//! - [`alloc`]: `xmlMalloc`, `xmlMallocAtomic`, `xmlRealloc`, `xmlFree` and `xmlMemStrdup`.
//! - [`error`]: the thread's last error, `xmlGetLastError` and `xmlResetLastError`.
//! - `build`: the safe tree (`crate::tree`) copied into `malloc`ed structs.
//! - [`free`]: frees a document (`xmlFreeDoc`).
//! - [`read`]: `xmlReadMemory`, `xmlReadFile`, `xmlParseDoc`, `pruvoReadMemoryBudget` and
//!   `xmlDocGetRootElement`.

#![deny(unsafe_op_in_unsafe_fn, clippy::undocumented_unsafe_blocks)]

pub mod access;
pub mod alloc;
mod build;
pub mod error;
pub mod free;
mod libc;
mod names;
pub mod read;
pub use pruvo_ffi_core::types;
