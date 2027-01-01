//! Stable IDs of CBOR's rules and limits.
//!
//! IDs are part of the public contract: never rename, renumber, remove or reuse one. Appending a
//! variant with its ID adds a new spec item (`AGENTS.md`).

use vstd::prelude::*;

verus! {

/// A rule that an input can break, at one of the three levels of `outcome`.
#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum Rule {
    /// The input ends before the data item does, RFC 8949 Appendix F, "too little data".
    Truncated,
    /// Bytes are left after the data item, Appendix F, "too much data".
    TrailingData,
    /// Additional information 28, 29 or 30, which is reserved, §3; Appendix F, subkind 1.
    ReservedInfo,
    /// A simple value below 32 in two bytes, §3.3; Appendix F, subkind 2.
    SimpleValue,
    /// In an indefinite-length string, something other than a definite-length string of the same
    /// type, §3.2.3; Appendix F, subkind 3.
    StringChunk,
    /// A "break" where there is no indefinite-length item to end, or in place of a map's value,
    /// §3.2.1, §3.2.2; Appendix F, subkind 4.
    Break,
    /// Additional information 31 with major type 0, 1 or 6, §3; Appendix F, subkind 5.
    IndefiniteLength,
    /// A text string, or a chunk of one, is not UTF-8, §3.1, §3.2.3, §5.3.1.
    Utf8,
    /// Two keys of a map are equal, §5.3.1, §5.6.1.
    DuplicateKey,
    /// An argument is not as short as possible, §4.2.1.
    DetArgument,
    /// A floating-point number has a shorter encoding, §4.1, §4.2.1.
    DetFloat,
    /// An indefinite-length item, §4.2.1.
    DetLength,
    /// The keys of a map are not in the bytewise order of their encodings, §4.2.1.
    DetKeyOrder,
}

/// A limit the caller sets, RFC 8949 §10. Exceeding one says nothing about whether the input is CBOR.
#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum Limit {
    /// Arrays, maps and tags nested deeper than the caller's limit.
    NestingDepth,
}

} // verus!
impl Rule {
    /// The stable ID.
    pub fn id(self) -> &'static str {
        match self {
            Rule::Truncated => "CBOR-TRUNCATED",
            Rule::TrailingData => "CBOR-TRAILING-DATA",
            Rule::ReservedInfo => "CBOR-RESERVED-INFO",
            Rule::SimpleValue => "CBOR-SIMPLE-VALUE",
            Rule::StringChunk => "CBOR-STRING-CHUNK",
            Rule::Break => "CBOR-BREAK",
            Rule::IndefiniteLength => "CBOR-INDEFINITE-LENGTH",
            Rule::Utf8 => "CBOR-UTF8",
            Rule::DuplicateKey => "CBOR-DUPLICATE-KEY",
            Rule::DetArgument => "CBOR-DET-ARGUMENT",
            Rule::DetFloat => "CBOR-DET-FLOAT",
            Rule::DetLength => "CBOR-DET-LENGTH",
            Rule::DetKeyOrder => "CBOR-DET-KEY-ORDER",
        }
    }
}

impl Limit {
    /// The stable ID.
    pub fn id(self) -> &'static str {
        match self {
            Limit::NestingDepth => "LIMIT-NESTING-DEPTH",
        }
    }
}
