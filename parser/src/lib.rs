//! The verified XML parser (Phase 3 in `docs/plan.md`).
//!
//! Planned layers: decoder (bytes to Unicode scalar values), scanner (streaming
//! tokenization with line-end normalization), entity layer (expansion with a
//! proof-carrying budget), and tree builder (namespaces, attribute
//! normalization, well-formedness checks).
//!
//! Theorems T1 to T7 in the plan's verification matrix are proven here against
//! `pruvo-spec`. Nothing is implemented yet.

#![forbid(unsafe_code)]

// Verus requires its builtins in scope in every verified crate, even an empty one.
#[allow(unused_imports)]
use vstd::prelude::*;
