//! The spec's whole-document checker from bytes, `interp::outcome::bytes_result`
//! (`outcome::spec_bytes_result`, decision 0014), and the canonical form of an accepted document
//! (`interp::canonical::canonical_x`, decision 0013), on bytes from libFuzzer.
//!
//! The checkers are proven equal to the spec and free of panics and overflow, so a crash here is
//! a fault outside the proofs: the stack, memory, or the trusted toolchain. A hang is a document
//! the checker takes too long on. The inputs that reach new code form the corpus that
//! `formats/xml/fuzz/grammar/run.py --corpus` replays against the reference parsers.
#![no_main]

use libfuzzer_sys::fuzz_target;
use pruvo_xml_spec::expansion::DEFAULT_BUDGET;
use pruvo_xml_spec::interp::canonical::canonical_x;
use pruvo_xml_spec::interp::outcome::{OutcomeX, bytes_result};

fuzz_target!(|data: &[u8]| {
    if let OutcomeX::Accepted(d) = bytes_result(data, DEFAULT_BUDGET) {
        let _ = canonical_x(&d);
    }
});
