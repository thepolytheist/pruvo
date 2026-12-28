//! What a YAML parser must return, for any bytes and depth limit (`formats/yaml/docs/0001-scope.md`,
//! section 4).

#[cfg(verus_only)]
use crate::compose::*;
#[cfg(verus_only)]
use crate::encoding::decode;
use crate::rules::{Limit, Rule};
#[cfg(verus_only)]
use crate::stream::writes;
use crate::tree::Document;
use vstd::prelude::*;

verus! {

/// The outcome of an input. A limit is not a rejection: it says nothing about whether the input is
/// YAML.
pub enum Outcome {
    /// The documents of the stream, in order, with their tags resolved.
    Accepted(Seq<Document>),
    NotYaml(Rule),
    ResourceLimit(Limit),
}

/// The documents that the text `t` writes, as it writes them. That no text writes two different streams is a
/// theorem of the parser, `stream_unique` (`formats/yaml/docs/0002-theorems.md`).
pub open spec fn stream_of(t: Seq<u32>) -> Seq<Document> {
    choose|ds: Seq<Document>| writes(t, ds)
}

/// The document `d` with its tags resolved, given that they can be.
pub open spec fn resolved(d: Document) -> Document {
    Document { directives: d.directives, root: resolve(d.directives, d.root).unwrap() }
}

/// The outcome of the bytes `x` with nesting allowed up to `max_depth`. Each rule covers the whole stream
/// before the next is checked, in this order:
///
/// 1. `YAML-ILLEGAL-BYTE-SEQUENCE`: `x` is ill-formed in its encoding;
/// 2. `YAML-STREAM`: its text does not match `l-yaml-stream`;
/// 3. `YAML-ESCAPE`: an escape is not a Unicode scalar value;
/// 4. `YAML-DIRECTIVE`: a document has directives that it may not have;
/// 5. `YAML-TAG`: a tag cannot be resolved, or is not one;
/// 6. `YAML-ALIAS`: an alias has no anchor before it;
/// 7. the limit on nesting, checked last, so a text that is both wrong and too deep is wrong;
/// 8. the documents.
pub open spec fn spec_result(x: Seq<u8>, max_depth: nat) -> Outcome {
    let (t, well_formed) = decode(x);
    let ds = stream_of(t);
    if !well_formed {
        Outcome::NotYaml(Rule::IllegalByteSequence)
    } else if !exists|es: Seq<Document>| writes(t, es) {
        Outcome::NotYaml(Rule::Stream)
    } else if !forall|i: int| 0 <= i < ds.len() ==> escapes_ok((#[trigger] ds[i]).root) {
        Outcome::NotYaml(Rule::Escape)
    } else if !forall|i: int| 0 <= i < ds.len() ==> directives_ok((#[trigger] ds[i]).directives) {
        Outcome::NotYaml(Rule::Directive)
    } else if !forall|i: int|
        0 <= i < ds.len() ==> resolve((#[trigger] ds[i]).directives, ds[i].root) is Some {
        Outcome::NotYaml(Rule::Tag)
    } else if !forall|i: int| 0 <= i < ds.len() ==> aliases_ok((#[trigger] ds[i]).root) {
        Outcome::NotYaml(Rule::Alias)
    } else if !forall|i: int| 0 <= i < ds.len() ==> depth((#[trigger] ds[i]).root) <= max_depth {
        Outcome::ResourceLimit(Limit::NestingDepth)
    } else {
        Outcome::Accepted(ds.map_values(|d: Document| resolved(d)))
    }
}

} // verus!
