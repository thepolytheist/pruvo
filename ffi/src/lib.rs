//! libxml2-compatible C ABI subset (Phase 4 in `docs/plan.md`).
//!
//! This crate is outside the proofs and part of the trusted computing base, so
//! it must stay small and be fuzzed continuously. Planned entry points:
//! `xmlReadMemory`, `xmlReadFile`, `xmlParseDoc`, `xmlFreeDoc`, tree
//! traversal accessors and `xmlGetLastError`. Nothing is implemented yet.
