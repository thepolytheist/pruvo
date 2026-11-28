//! Conformance harness and differential runner (Phase 2 in `docs/plan.md`).
//!
//! Will read the W3C XML Conformance Test Suite catalog (fetched by
//! `scripts/fetch-xmlts.sh`) and run each test through the spec's reference
//! interpreter and the reference parsers in `oracle/docker/`. Nothing is
//! implemented yet.
