//! Stable IDs of YAML's rules and limits.
//!
//! IDs are part of the public contract: never rename, renumber, remove or reuse one. Appending a
//! variant with its ID adds a new spec item (`AGENTS.md`).

use vstd::prelude::*;

verus! {

/// A rule whose violation makes the input not YAML, in the order `outcome::spec_result` checks them, and then the
/// rules on values, in the order of `load::load_documents`. Only loading a text can break those.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rule {
    /// The bytes are ill-formed in their encoding, YAML 1.2.2 §5.2.
    IllegalByteSequence,
    /// The text does not match [211] `l-yaml-stream`.
    Stream,
    /// An escape in a double-quoted scalar is not a Unicode scalar value, §5.7.
    Escape,
    /// A document has two `%YAML` directives, two `%TAG` directives for one handle, or a major version
    /// other than 1, §6.8.
    Directive,
    /// A tag has a handle that is not declared, or is neither local nor a URI, §6.9.1.
    Tag,
    /// An alias has no anchor of its name before it in its document, §7.1.
    Alias,
    /// A tag of the Core schema is on a node of another kind, or on a text that it does not allow, §3.3.3.
    TagContent,
    /// An alias is inside the node that it names, so the value has no end. YAML allows it, §3.2.1; Pruvo's values
    /// do not (`formats/yaml/docs/0004-values-scope.md`, section 4).
    Cycle,
    /// A mapping has two equal keys, §3.2.1.3.
    DuplicateKey,
}

/// A limit the caller sets. Exceeding one says nothing about whether the input is YAML.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Limit {
    /// Sequences and mappings nested deeper than the caller's limit.
    NestingDepth,
    /// Aliases that copy more than the caller's limit.
    Expansion,
    /// An integer in a key, written in base 8 or 16, with more digits than the caller's limit.
    IntegerDigits,
}

} // verus!
impl Rule {
    /// The stable ID.
    pub fn id(self) -> &'static str {
        match self {
            Rule::IllegalByteSequence => "YAML-ILLEGAL-BYTE-SEQUENCE",
            Rule::Stream => "YAML-STREAM",
            Rule::Escape => "YAML-ESCAPE",
            Rule::Directive => "YAML-DIRECTIVE",
            Rule::Tag => "YAML-TAG",
            Rule::Alias => "YAML-ALIAS",
            Rule::TagContent => "YAML-TAG-CONTENT",
            Rule::Cycle => "YAML-CYCLE",
            Rule::DuplicateKey => "YAML-DUPLICATE-KEY",
        }
    }
}

impl Limit {
    /// The stable ID.
    pub fn id(self) -> &'static str {
        match self {
            Limit::NestingDepth => "LIMIT-NESTING-DEPTH",
            Limit::Expansion => "LIMIT-EXPANSION",
            Limit::IntegerDigits => "LIMIT-INTEGER-DIGITS",
        }
    }
}
