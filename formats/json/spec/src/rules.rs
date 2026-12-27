//! Stable IDs of JSON's rules and limits.
//!
//! IDs are part of the public contract: never rename, renumber, remove or reuse one. Appending a
//! variant with its ID adds a new spec item (`AGENTS.md`).

use vstd::prelude::*;

verus! {

/// A rule whose violation makes the input not JSON, as `outcome::spec_result` reads it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rule {
    /// The bytes are not well-formed UTF-8, RFC 8259 §8.1.
    IllegalByteSequence,
    /// The text starts with a byte order mark (U+FEFF), RFC 8259 §8.1. The RFC lets a parser ignore
    /// one; the grammar has none, and this spec keeps to the grammar.
    ByteOrderMark,
    /// The text does not match `JSON-text`, RFC 8259 §2.
    Text,
}

/// A rule of the strict profile, broken by an accepted value (`strict::strict_violation`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StrictRule {
    /// Two members of one object have the same name, RFC 7493 §2.3.
    UniqueNames,
    /// A name or a string holds a surrogate code point, RFC 7493 §2.1.
    NoSurrogates,
    /// A name or a string holds a noncharacter, RFC 7493 §2.1.
    NoNoncharacters,
}

/// A limit the caller sets, RFC 8259 §9. Exceeding one says nothing about whether the input is JSON.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Limit {
    /// Arrays and objects nested deeper than the caller's limit.
    NestingDepth,
}

} // verus!
impl Rule {
    /// The stable ID.
    pub fn id(self) -> &'static str {
        match self {
            Rule::IllegalByteSequence => "JSON-ILLEGAL-BYTE-SEQUENCE",
            Rule::ByteOrderMark => "JSON-BYTE-ORDER-MARK",
            Rule::Text => "JSON-TEXT",
        }
    }
}

impl StrictRule {
    /// The stable ID.
    pub fn id(self) -> &'static str {
        match self {
            StrictRule::UniqueNames => "IJSON-UNIQUE-NAMES",
            StrictRule::NoSurrogates => "IJSON-NO-SURROGATES",
            StrictRule::NoNoncharacters => "IJSON-NO-NONCHARACTERS",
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
