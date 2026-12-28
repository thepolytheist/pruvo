//! What the loader returns, and the spec value each result stands for.
//!
//! `value_view`, `loaded_view` and the views they use are trusted with the theorem statements of
//! `load_theorems.rs`: they say what "the same values" means.

use crate::result::TagX;
#[cfg(verus_only)]
use crate::result::tag_view;
#[cfg(verus_only)]
use pruvo_yaml_spec::load::{Limits, Loaded};
use pruvo_yaml_spec::rules::{Limit, Rule};
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::Tag;
#[cfg(verus_only)]
use pruvo_yaml_spec::value::{Pair, Value};
use std::rc::Rc;
use vstd::prelude::*;

verus! {

/// The value of a node. Dropping one recurses as deep as it nests, which is at most the depth limit it was loaded
/// with. A `tag` is one that the Core schema does not define. Copies of a node share it.
pub enum ValueX {
    Null,
    Bool(bool),
    /// An integer as it is written: decimal digits after a sign if any, or `0o` or `0x` and digits.
    Int(Vec<u32>),
    /// A float as it is written: a decimal number, an infinity or not-a-number.
    Float(Vec<u32>),
    Str { tag: Option<Rc<TagX>>, text: Vec<u32> },
    Sequence { tag: Option<Rc<TagX>>, items: Vec<ValueX> },
    /// The entries in order. No two keys are equal.
    Mapping { tag: Option<Rc<TagX>>, entries: Vec<PairX> },
}

/// A key and its value.
pub struct PairX {
    pub key: ValueX,
    pub value: ValueX,
}

/// The limits that the caller sets.
#[derive(Clone, Copy)]
pub struct LimitsX {
    /// How deep sequences and mappings may nest, in the text and in a value.
    pub max_depth: usize,
    /// How much the aliases of a stream may copy: one for each value, and one for each character of its numbers and
    /// texts.
    pub max_copied: usize,
    /// How many digits an integer in a key may have, if it is written in base 8 or 16.
    pub max_key_digits: usize,
}

/// What the loader returns.
pub enum LoadedX {
    /// The value of each document of the stream, in order.
    Accepted(Vec<ValueX>),
    Rejected(Rule),
    ResourceLimit(Limit),
}

/// The spec limits `l` stands for.
pub open spec fn limits_view(l: LimitsX) -> Limits {
    Limits {
        max_depth: l.max_depth as nat,
        max_copied: l.max_copied as nat,
        max_key_digits: l.max_key_digits as nat,
    }
}

/// The characters of the tag that a value keeps. It is never `!`, which says nothing about a value.
pub open spec fn kept_tag_view(x: Option<Rc<TagX>>) -> Option<Seq<u32>> {
    match x {
        None => None,
        Some(t) => match tag_view(*t) {
            Tag::Full(c) => Some(c),
            _ => Some(Seq::empty()),
        },
    }
}

/// The spec value `x` stands for.
pub open spec fn value_view(x: ValueX) -> Value
    decreases x,
{
    match x {
        ValueX::Null => Value::Null,
        ValueX::Bool(b) => Value::Bool(b),
        ValueX::Int(t) => Value::Int(t@),
        ValueX::Float(t) => Value::Float(t@),
        ValueX::Str { tag, text } => Value::Str { tag: kept_tag_view(tag), text: text@ },
        ValueX::Sequence { tag, items } => Value::Sequence {
            tag: kept_tag_view(tag),
            items: value_views(items@),
        },
        ValueX::Mapping { tag, entries } => Value::Mapping {
            tag: kept_tag_view(tag),
            entries: pair_views(entries@),
        },
    }
}

/// The spec values of `xs`, in order.
pub open spec fn value_views(xs: Seq<ValueX>) -> Seq<Value>
    decreases xs,
{
    if xs.len() == 0 {
        Seq::empty()
    } else {
        seq![value_view(xs[0])] + value_views(xs.drop_first())
    }
}

/// The spec entries of `xs`, in order.
pub open spec fn pair_views(xs: Seq<PairX>) -> Seq<Pair>
    decreases xs,
{
    if xs.len() == 0 {
        Seq::empty()
    } else {
        seq![Pair { key: value_view(xs[0].key), value: value_view(xs[0].value) }] + pair_views(
            xs.drop_first(),
        )
    }
}

/// The spec outcome `r` stands for.
pub open spec fn loaded_view(r: LoadedX) -> Loaded {
    match r {
        LoadedX::Accepted(vs) => Loaded::Accepted(value_views(vs@)),
        LoadedX::Rejected(rule) => Loaded::Rejected(rule),
        LoadedX::ResourceLimit(l) => Loaded::ResourceLimit(l),
    }
}

} // verus!
