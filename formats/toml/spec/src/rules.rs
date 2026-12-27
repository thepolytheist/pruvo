//! Stable IDs of TOML's rules and limits.
//!
//! IDs are part of the public contract: never rename, renumber, remove or reuse one. Appending a
//! variant with its ID adds a new spec item (`AGENTS.md`).

use vstd::prelude::*;

verus! {

/// A rule whose violation makes the input not TOML, in the order `outcome::spec_result` checks them.
/// The last two are checked together, line by line.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rule {
    /// The bytes are not well-formed UTF-8, TOML 1.1.0 "Preliminaries".
    IllegalByteSequence,
    /// The text starts with a byte order mark (U+FEFF), which the grammar has no place for.
    ByteOrderMark,
    /// The text does not match `toml`, the grammar's first rule.
    Text,
    /// An escape in a string or a quoted key is not a Unicode scalar value, "String".
    Escape,
    /// A date, a time or an offset does not exist, RFC 3339 §5.7.
    DateTime,
    /// A key/value pair defines a key again, or goes into something that it may not extend, "Keys",
    /// "Table" and "Inline Table".
    Key,
    /// A `[table]` or `[[table]]` header defines a table again, or goes through something that is not
    /// a table, "Table" and "Array of Tables".
    Table,
}

/// A limit the caller sets. Exceeding one says nothing about whether the input is TOML.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Limit {
    /// Arrays and tables nested deeper than the caller's limit.
    NestingDepth,
}

} // verus!
impl Rule {
    /// The stable ID.
    pub fn id(self) -> &'static str {
        match self {
            Rule::IllegalByteSequence => "TOML-ILLEGAL-BYTE-SEQUENCE",
            Rule::ByteOrderMark => "TOML-BYTE-ORDER-MARK",
            Rule::Text => "TOML-TEXT",
            Rule::Escape => "TOML-ESCAPE",
            Rule::DateTime => "TOML-DATE-TIME",
            Rule::Key => "TOML-KEY",
            Rule::Table => "TOML-TABLE",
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
