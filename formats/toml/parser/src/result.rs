//! What the parser returns, and the spec value each result stands for.
//!
//! `view`, `views`, `member_views`, `scalar_view`, the views of dates and times, and `outcome_view` are
//! trusted with the theorem statements: they say what "the same value" means.

#[cfg(verus_only)]
use pruvo_toml_spec::outcome::Outcome;
use pruvo_toml_spec::rules::{Limit, Rule};
#[cfg(verus_only)]
use pruvo_toml_spec::scalar::{Date, DateTime, Offset, Scalar, Time};
#[cfg(verus_only)]
use pruvo_toml_spec::table::{Member, Value};
use vstd::prelude::*;

verus! {

/// A parsed TOML value. Dropping one recurses as deep as the value nests, which is at most the depth
/// limit it was parsed with.
pub enum ValueX {
    Scalar(ScalarX),
    Array(Vec<ValueX>),
    /// The members, each name once, in the order the names first appear.
    Table(Vec<MemberX>),
}

/// A member of a parsed table.
pub struct MemberX {
    pub name: Vec<u32>,
    pub value: ValueX,
}

/// A value that holds no other value.
pub enum ScalarX {
    /// The string's characters, escapes read.
    String(Vec<u32>),
    /// The integer's own characters, whatever its size.
    Integer(Vec<u32>),
    /// The float's own characters, unrounded.
    Float(Vec<u32>),
    Boolean(bool),
    DateTime(DateTimeX),
}

/// The four kinds of date and time.
pub enum DateTimeX {
    Offset(DateX, TimeX, OffsetX),
    Local(DateX, TimeX),
    Date(DateX),
    Time(TimeX),
}

/// A date.
pub struct DateX {
    pub year: u16,
    pub month: u8,
    pub day: u8,
}

/// A time of day.
pub struct TimeX {
    pub hour: u8,
    pub minute: u8,
    pub second: u8,
    /// The digits after the decimal point, all of them.
    pub fraction: Vec<u32>,
}

/// An offset from UTC.
pub enum OffsetX {
    Z,
    Number { negative: bool, hour: u8, minute: u8 },
}

/// What the parser returns.
pub enum OutcomeX {
    /// The document, a `ValueX::Table`.
    Accepted(ValueX),
    NotToml(Rule),
    ResourceLimit(Limit),
}

/// The spec date `x` stands for.
pub open spec fn date_view(x: DateX) -> Date {
    Date { year: x.year as int, month: x.month as int, day: x.day as int }
}

/// The spec time `x` stands for.
pub open spec fn time_view(x: TimeX) -> Time {
    Time { hour: x.hour as int, minute: x.minute as int, second: x.second as int, fraction: x.fraction@ }
}

/// The spec offset `x` stands for.
pub open spec fn offset_view(x: OffsetX) -> Offset {
    match x {
        OffsetX::Z => Offset::Z,
        OffsetX::Number { negative, hour, minute } => Offset::Number {
            negative,
            hour: hour as int,
            minute: minute as int,
        },
    }
}

/// The spec scalar `x` stands for.
pub open spec fn scalar_view(x: ScalarX) -> Scalar {
    match x {
        ScalarX::String(c) => Scalar::String(c@),
        ScalarX::Integer(t) => Scalar::Integer(t@),
        ScalarX::Float(t) => Scalar::Float(t@),
        ScalarX::Boolean(b) => Scalar::Boolean(b),
        ScalarX::DateTime(d) => Scalar::DateTime(
            match d {
                DateTimeX::Offset(d, t, o) => DateTime::Offset(date_view(d), time_view(t), offset_view(o)),
                DateTimeX::Local(d, t) => DateTime::Local(date_view(d), time_view(t)),
                DateTimeX::Date(d) => DateTime::Date(date_view(d)),
                DateTimeX::Time(t) => DateTime::Time(time_view(t)),
            },
        ),
    }
}

/// The spec value `x` stands for.
pub open spec fn view(x: ValueX) -> Value
    decreases x,
{
    match x {
        ValueX::Scalar(s) => Value::Scalar(scalar_view(s)),
        ValueX::Array(xs) => Value::Array(views(xs@)),
        ValueX::Table(ms) => Value::Table(member_views(ms@)),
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
        OutcomeX::NotToml(rule) => Outcome::NotToml(rule),
        OutcomeX::ResourceLimit(l) => Outcome::ResourceLimit(l),
    }
}

} // verus!
