//! Conformance harness and differential runner (Phase 2 in `docs/plan.md`).
//!
//! Will read the W3C XML Conformance Test Suite catalog (fetched by
//! `scripts/fetch-xmlts.sh`) and run each test through the spec's reference
//! interpreter and the reference parsers in `formats/xml/oracle/docker/`. Nothing is
//! implemented here yet: a first verdicts-only run of the suite is the spike
//! `formats/xml/oracle/spike/xmlts_run.py` (see `formats/xml/docs/conformance.md`).
