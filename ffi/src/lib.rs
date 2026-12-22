//! libxml2-compatible C ABI subset (Phase 4 in `docs/plan.md`).
//!
//! This crate is outside the proofs and part of the trusted computing base, so it must stay
//! small and be fuzzed continuously. Planned entry points: `xmlReadMemory`, `xmlReadFile`,
//! `xmlParseDoc`, `xmlFreeDoc`, tree traversal accessors and `xmlGetLastError`.
//!
//! So far it has the gate every one of them goes through, [`entry::parse_checked`]: the
//! verified parser's entry point, `pruvo_parser::parse::parse`, behind the size checks its
//! precondition asks for (decision 0022).

#![forbid(unsafe_code)]

pub mod entry;
