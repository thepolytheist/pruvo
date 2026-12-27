//! What the parser returns, and the spec value each result stands for.
//!
//! `view`, `views`, `member_views` and `outcome_view` are trusted with the theorem statements: they
//! say what "the same value" means.

#[cfg(verus_only)]
use pruvo_json_spec::outcome::Outcome;
use pruvo_json_spec::rules::{Limit, Rule};
#[cfg(verus_only)]
use pruvo_json_spec::value::{Member, Value};
use vstd::prelude::*;

verus! {

/// A parsed JSON value. Dropping one recurses as deep as the value nests, which is at most the depth
/// limit it was parsed with.
pub enum ValueX {
    Null,
    Bool(bool),
    /// The number's own characters, unrounded.
    Number(Vec<u32>),
    /// The string's code points, escapes decoded. They can include lone surrogates, so this is not a
    /// Rust `String`.
    String(Vec<u32>),
    Array(Vec<ValueX>),
    /// Every member in order, those with equal names included.
    Object(Vec<MemberX>),
}

/// A member of a parsed object.
pub struct MemberX {
    pub name: Vec<u32>,
    pub value: ValueX,
}

/// What the parser returns.
pub enum OutcomeX {
    Accepted(ValueX),
    NotJson(Rule),
    ResourceLimit(Limit),
}

/// The spec value `x` stands for.
pub open spec fn view(x: ValueX) -> Value
    decreases x,
{
    match x {
        ValueX::Null => Value::Null,
        ValueX::Bool(b) => Value::Bool(b),
        ValueX::Number(t) => Value::Number(t@),
        ValueX::String(c) => Value::String(c@),
        ValueX::Array(xs) => Value::Array(views(xs@)),
        ValueX::Object(ms) => Value::Object(member_views(ms@)),
    }
}

/// The spec values of `xs`, in order.
pub open spec fn views(xs: Seq<ValueX>) -> Seq<Value>
    decreases xs,
{
    if xs.len() == 0 {
        Seq::empty()
    } else {
        seq![view(xs[0])] + views(xs.drop_first())
    }
}

/// The spec members of `ms`, in order.
pub open spec fn member_views(ms: Seq<MemberX>) -> Seq<Member>
    decreases ms,
{
    if ms.len() == 0 {
        Seq::empty()
    } else {
        seq![Member { name: ms[0].name@, value: view(ms[0].value) }] + member_views(ms.drop_first())
    }
}

/// The spec outcome `r` stands for.
pub open spec fn outcome_view(r: OutcomeX) -> Outcome {
    match r {
        OutcomeX::Accepted(x) => Outcome::Accepted(view(x)),
        OutcomeX::NotJson(rule) => Outcome::NotJson(rule),
        OutcomeX::ResourceLimit(l) => Outcome::ResourceLimit(l),
    }
}

} // verus!
