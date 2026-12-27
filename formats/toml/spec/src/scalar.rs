//! What the text of a string, a number, a boolean or a date-time stands for: TOML 1.1.0, "String" to
//! "Local Time".
//!
//! Each function here reads a text that matches its rule of `syntax`, and means something only for
//! one.

#[cfg(verus_only)]
use crate::syntax::*;
#[cfg(verus_only)]
use pruvo_core::grammar::*;
use vstd::prelude::*;

verus! {

/// A value that holds no other value.
#[verifier::ext_equal]
pub enum Scalar {
    /// The code points of a string, with its escapes read. In an accepted document all are Unicode
    /// scalar values.
    String(Seq<u32>),
    /// The integer's own text. Its exact value is `integer` of it, whatever its size.
    Integer(Seq<u32>),
    /// The float's own text. Its exact value is `float` of it, so nothing is rounded.
    Float(Seq<u32>),
    Boolean(bool),
    DateTime(DateTime),
}

/// The four kinds of date and time.
#[verifier::ext_equal]
pub enum DateTime {
    /// "Offset Date-Time".
    Offset(Date, Time, Offset),
    /// "Local Date-Time".
    Local(Date, Time),
    /// "Local Date".
    Date(Date),
    /// "Local Time".
    Time(Time),
}

/// A date.
#[verifier::ext_equal]
pub struct Date {
    pub year: int,
    pub month: int,
    pub day: int,
}

/// A time of day.
#[verifier::ext_equal]
pub struct Time {
    pub hour: int,
    pub minute: int,
    /// 0 when the text leaves the seconds out.
    pub second: int,
    /// The digits after the decimal point, every one of them, and none if there is no fraction.
    pub fraction: Seq<u32>,
}

/// An offset from UTC.
#[verifier::ext_equal]
pub enum Offset {
    /// `Z` or `z`.
    Z,
    /// `+hour:minute`, or `-hour:minute` if `negative`. `-00:00` is kept apart from `+00:00`, since
    /// RFC 3339 §4.3 gives it a meaning of its own.
    Number { negative: bool, hour: int, minute: int },
}

/// The first position in `s` at or after `i` of a character in `p`, or the length of `s`.
pub open spec fn find(s: Seq<u32>, i: int, p: spec_fn(u32) -> bool) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && !p(s[i]) {
        find(s, i + 1, p)
    } else if 0 <= i <= s.len() {
        i
    } else {
        s.len() as int
    }
}

// --- Strings --------------------------------------------------------------------------------------

/// The value of a digit, in any base up to 16, with letters in either case.
pub open spec fn digit(c: u32) -> int {
    if c <= 0x39 {
        c - 0x30
    } else if c <= 0x46 {
        c - 0x41 + 10
    } else {
        c - 0x61 + 10
    }
}

/// The natural number that digits in base `base` stand for, 0 for none. An underscore between them
/// counts for nothing ("Integer").
pub open spec fn digits(s: Seq<u32>, base: int) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else if s.last() == 0x5F {
        digits(s.drop_last(), base)
    } else {
        digits(s.drop_last(), base) * base + digit(s.last())
    }
}

/// How many hexadecimal digits follow `\c`: 2 for `x`, 4 for `u`, 8 for `U`, none for the others.
pub open spec fn escape_digits(c: u32) -> int {
    if c == 0x78 {
        2
    } else if c == 0x75 {
        4
    } else if c == 0x55 {
        8
    } else {
        0
    }
}

/// The character of a two-character escape, by its second character.
pub open spec fn short_escape(c: u32) -> u32 {
    if c == 0x62 {
        0x08  // \b backspace
    } else if c == 0x74 {
        0x09  // \t tab
    } else if c == 0x6E {
        0x0A  // \n line feed
    } else if c == 0x66 {
        0x0C  // \f form feed
    } else if c == 0x72 {
        0x0D  // \r carriage return
    } else if c == 0x65 {
        0x1B  // \e escape
    } else {
        c  // \" \\
    }
}

/// White space and the characters of newlines.
pub open spec fn blank() -> spec_fn(u32) -> bool {
    |c: u32| c == 0x20 || c == 0x09 || c == 0x0A || c == 0x0D
}

/// The code points that the characters between a basic string's delimiters stand for, read from the
/// left. A backslash with only white space after it on its line, which only a multi-line string can
/// have, is trimmed with all the white space and newlines after it.
///
/// An escape's code may be one that no character has, such as `\uD800`. It is kept here, and rejected
/// by `outcome::escapes_ok`.
pub open spec fn unescaped(s: Seq<u32>) -> Seq<u32>
    decreases s.len(),
{
    let n = s.len() as int;
    if n == 0 {
        Seq::empty()
    } else if s[0] != 0x5C {
        seq![s[0]] + unescaped(s.subrange(1, n))
    } else if n == 1 {
        Seq::empty()
    } else if blank()(s[1]) {
        let i = find(s, 1, |c: u32| !blank()(c));
        if 1 <= i <= n {
            unescaped(s.subrange(i, n))
        } else {
            Seq::empty()
        }
    } else {
        let k = escape_digits(s[1]);
        if k == 0 {
            seq![short_escape(s[1])] + unescaped(s.subrange(2, n))
        } else if 2 + k <= n {
            seq![digits(s.subrange(2, 2 + k), 16) as u32] + unescaped(s.subrange(2 + k, n))
        } else {
            Seq::empty()
        }
    }
}

/// `s` without the newline it starts with, if it starts with one: "A newline immediately following the
/// opening delimiter will be trimmed".
pub open spec fn without_first_newline(s: Seq<u32>) -> Seq<u32> {
    if s.len() >= 1 && s[0] == 0x0A {
        s.subrange(1, s.len() as int)
    } else if s.len() >= 2 && s[0] == 0x0D && s[1] == 0x0A {
        s.subrange(2, s.len() as int)
    } else {
        s
    }
}

/// `s` starts with `c` three times and has room for the closing delimiter.
pub open spec fn multi_line(s: Seq<u32>, c: u32) -> bool {
    s.len() >= 6 && s[0] == c && s[1] == c && s[2] == c
}

/// The code points that a `string`, delimiters included, stands for. Newlines are kept as they are
/// written.
pub open spec fn string(s: Seq<u32>) -> Seq<u32> {
    let n = s.len() as int;
    if multi_line(s, 0x22) {
        unescaped(without_first_newline(s.subrange(3, n - 3)))
    } else if multi_line(s, 0x27) {
        without_first_newline(s.subrange(3, n - 3))
    } else if s.len() >= 2 && s[0] == 0x22 {
        unescaped(s.subrange(1, n - 1))
    } else {
        s.subrange(1, n - 1)
    }
}

// --- Integers and floats --------------------------------------------------------------------------

/// `s` starts with a minus sign.
pub open spec fn negative(s: Seq<u32>) -> bool {
    s.len() > 0 && s[0] == 0x2D
}

/// `s` without the sign it starts with, if any.
pub open spec fn without_sign(s: Seq<u32>) -> Seq<u32> {
    if s.len() > 0 && (s[0] == 0x2D || s[0] == 0x2B) {
        s.subrange(1, s.len() as int)
    } else {
        s
    }
}

/// The integer that decimal digits, with an optional sign in front, stand for.
pub open spec fn signed(s: Seq<u32>) -> int {
    if negative(s) {
        -digits(without_sign(s), 10)
    } else {
        digits(without_sign(s), 10)
    }
}

/// The exact value of the `integer` text `t`, "Integer".
pub open spec fn integer(t: Seq<u32>) -> int {
    let n = t.len() as int;
    if n > 2 && t[1] == 0x78 {
        digits(t.subrange(2, n), 16)
    } else if n > 2 && t[1] == 0x6F {
        digits(t.subrange(2, n), 8)
    } else if n > 2 && t[1] == 0x62 {
        digits(t.subrange(2, n), 2)
    } else {
        signed(t)
    }
}

/// The value of a float. `-0.0` and `+0.0` differ in their sign, as in IEEE 754.
#[verifier::ext_equal]
pub enum Float {
    /// `digits * 10^exponent`, negated if `negative`.
    Finite { negative: bool, digits: int, exponent: int },
    Infinity { negative: bool },
    Nan { negative: bool },
}

/// The exact value of the `float` text `t`, "Float". The exponent part is a power of ten, and each
/// digit after the decimal point takes one from it.
pub open spec fn float(t: Seq<u32>) -> Float {
    let s = without_sign(t).filter(|c: u32| c != 0x5F);
    let n = s.len() as int;
    if n > 0 && s[0] == 0x69 {
        Float::Infinity { negative: negative(t) }
    } else if n > 0 && s[0] == 0x6E {
        Float::Nan { negative: negative(t) }
    } else {
        let x = find(s, 0, |c: u32| c == 0x65 || c == 0x45);
        let p = find(s.subrange(0, x), 0, |c: u32| c == 0x2E);
        let fraction = if p < x {
            s.subrange(p + 1, x)
        } else {
            Seq::empty()
        };
        let exponent = if x < n {
            signed(s.subrange(x + 1, n))
        } else {
            0
        };
        Float::Finite {
            negative: negative(t),
            digits: digits(s.subrange(0, p) + fraction, 10),
            exponent: exponent - fraction.len(),
        }
    }
}

// --- Dates and times ------------------------------------------------------------------------------

/// The number that the decimal digits of `s` from `i` to `j` stand for.
pub open spec fn field(s: Seq<u32>, i: int, j: int) -> int {
    digits(s.subrange(i, j), 10)
}

/// The date of a `full-date` at the start of `s`: `YYYY-MM-DD`.
pub open spec fn date(s: Seq<u32>) -> Date {
    Date { year: field(s, 0, 4), month: field(s, 5, 7), day: field(s, 8, 10) }
}

/// The time of the `partial-time` `s`: `HH:MM`, `HH:MM:SS` or `HH:MM:SS.F`. Seconds left out are 0.
pub open spec fn time(s: Seq<u32>) -> Time {
    Time {
        hour: field(s, 0, 2),
        minute: field(s, 3, 5),
        second: if s.len() > 5 {
            field(s, 6, 8)
        } else {
            0
        },
        fraction: if s.len() > 8 {
            s.subrange(9, s.len() as int)
        } else {
            Seq::empty()
        },
    }
}

/// The offset of the `time-offset` `s`: `Z`, `+HH:MM` or `-HH:MM`.
pub open spec fn offset(s: Seq<u32>) -> Offset {
    if s.len() == 1 {
        Offset::Z
    } else {
        Offset::Number { negative: negative(s), hour: field(s, 1, 3), minute: field(s, 4, 6) }
    }
}

/// The date and time of the `date-time` `s`. A time has a colon third; a date is ten characters; and
/// what follows a date is a delimiter, a time, and the offset if there is one.
pub open spec fn date_time(s: Seq<u32>) -> DateTime {
    let n = s.len() as int;
    if n > 2 && s[2] == 0x3A {
        DateTime::Time(time(s))
    } else if n <= 10 {
        DateTime::Date(date(s))
    } else {
        let t = s.subrange(11, n);
        let z = find(t, 0, |c: u32| c == 0x5A || c == 0x7A || c == 0x2B || c == 0x2D);
        if z < t.len() {
            DateTime::Offset(date(s), time(t.subrange(0, z)), offset(t.subrange(z, t.len() as int)))
        } else {
            DateTime::Local(date(s), time(t))
        }
    }
}

/// Whether `y` is a leap year, RFC 3339 appendix C.
pub open spec fn leap_year(y: int) -> bool {
    y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
}

/// The number of days in a month, RFC 3339 §5.7.
pub open spec fn days_in_month(year: int, month: int) -> int {
    if month == 2 {
        if leap_year(year) {
            29
        } else {
            28
        }
    } else if month == 4 || month == 6 || month == 9 || month == 11 {
        30
    } else {
        31
    }
}

/// The date exists, RFC 3339 §5.7. Every four-digit year does.
pub open spec fn date_exists(d: Date) -> bool {
    1 <= d.month <= 12 && 1 <= d.day <= days_in_month(d.year, d.month)
}

/// The time exists, RFC 3339 §5.7. Second 60 is allowed in any minute: whether one had a leap second
/// takes a table to decide.
pub open spec fn time_exists(t: Time) -> bool {
    0 <= t.hour <= 23 && 0 <= t.minute <= 59 && 0 <= t.second <= 60
}

/// The offset exists: its hour and minute are those of a time, RFC 3339 §5.6 and §5.7.
pub open spec fn offset_exists(o: Offset) -> bool {
    match o {
        Offset::Z => true,
        Offset::Number { negative, hour, minute } => 0 <= hour <= 23 && 0 <= minute <= 59,
    }
}

/// Every part of the date-time exists.
pub open spec fn date_time_exists(d: DateTime) -> bool {
    match d {
        DateTime::Offset(d, t, o) => date_exists(d) && time_exists(t) && offset_exists(o),
        DateTime::Local(d, t) => date_exists(d) && time_exists(t),
        DateTime::Date(d) => date_exists(d),
        DateTime::Time(t) => time_exists(t),
    }
}

// --- The texts of a scalar ------------------------------------------------------------------------

/// The texts that stand for `x`.
pub open spec fn scalar_text(x: Scalar) -> Lang {
    match x {
        Scalar::String(c) => |s: Seq<u32>| p_string()(s) && string(s) == c,
        Scalar::Integer(t) => |s: Seq<u32>| p_integer()(s) && s == t,
        Scalar::Float(t) => |s: Seq<u32>| p_float()(s) && s == t,
        Scalar::Boolean(b) => if b {
            p_true()
        } else {
            p_false()
        },
        Scalar::DateTime(d) => |s: Seq<u32>| p_date_time()(s) && date_time(s) == d,
    }
}

} // verus!
