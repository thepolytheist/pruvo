//! The specification of CBOR: RFC 8949, with the choices of `formats/cbor/docs/0001-scope.md`.
//!
//! **The trusted artifact.** A reader who wants to know what Pruvo means by CBOR reads these modules,
//! in this order, against the RFC:
//!
//! 1. [`item`]: data items as they are encoded, and the bytes each one is written as (§3).
//! 2. [`read`]: reading bytes from the left, and the rule that malformed ones break first (Appendix F).
//! 3. [`float`]: the three widths of floating-point numbers, on their bits (§3.3).
//! 4. [`valid`]: text that is UTF-8, and maps without duplicate keys (§5.3.1, §5.6.1).
//! 5. [`deterministic`]: the core deterministic encoding requirements (§4.2.1).
//! 6. [`outcome`]: what a decoder must return for any bytes, at each of the three levels.
//!
//! [`appendix_c`] is the RFC's own pseudocode for well-formedness, proven to accept the same bytes.
//! [`rules`] names every rejection and limit. [`interp`] holds the proofs and the checker, so changing
//! it cannot change what the definitions say.

#![forbid(unsafe_code)]

/// UTF-8 decoding (`pruvo-core`).
pub use pruvo_core::utf8;

pub mod appendix_c;
pub mod deterministic;
pub mod float;
pub mod interp;
pub mod item;
pub mod outcome;
pub mod read;
pub mod rules;
pub mod valid;
