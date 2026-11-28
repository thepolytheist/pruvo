//! Grammar combinators: the notation of XML 1.0 (Fifth Edition) §6 as spec functions.
//!
//! A production is a [`Lang`], a set of code-point sequences. The combinators mirror the
//! §6 notation one-for-one, so a production reads almost symbol for symbol like the W3C
//! text (decision 0003):
//!
//! | §6 notation | Here |
//! |---|---|
//! | `'string'`, `"string"` | `lit(str("string"))` |
//! | `[a-z]`, `#xN`, `[^a-z]` (a single character) | `class(c)` for a character predicate `c` |
//! | `A B` | `cat(a, b)` |
//! | `A \| B` | `alt(a, b)` |
//! | `A - B` | `minus(a, b)` |
//! | `A?` | `opt(a)` |
//! | `A*` | `star(a)` |
//! | `A+` | `plus(a)` |
//!
//! These definitions are part of the trusted spec: each one is short and should be checked
//! against §6 directly.

use vstd::prelude::*;

verus! {

/// A set of code-point sequences: the strings a production matches.
pub type Lang = spec_fn(Seq<u32>) -> bool;

/// The code points of a string literal, for `lit(str("..."))`.
pub open spec fn str(t: &str) -> Seq<u32> {
    t@.map_values(|c: char| c as u32)
}

/// Exactly the string `t`.
pub open spec fn lit(t: Seq<u32>) -> Lang {
    |s: Seq<u32>| s == t
}

/// One character satisfying `c`. Per §6, a bracket expression such as `[a-z]` or `[^<&]`
/// matches only a `Char` (production [2]), so a predicate for one must require `p_char`.
pub open spec fn class(c: spec_fn(u32) -> bool) -> Lang {
    |s: Seq<u32>| s.len() == 1 && c(s[0])
}

/// `A B`: some split of the input into a string in `a` followed by a string in `b`.
pub open spec fn cat(a: Lang, b: Lang) -> Lang {
    |s: Seq<u32>|
        exists|i: int| 0 <= i <= s.len() && a(s.subrange(0, i)) && b(s.subrange(i, s.len() as int))
}

/// `A | B`.
pub open spec fn alt(a: Lang, b: Lang) -> Lang {
    |s: Seq<u32>| a(s) || b(s)
}

/// `A - B`: matches `A` but not `B`.
pub open spec fn minus(a: Lang, b: Lang) -> Lang {
    |s: Seq<u32>| a(s) && !b(s)
}

/// `A?`.
pub open spec fn opt(a: Lang) -> Lang {
    |s: Seq<u32>| s.len() == 0 || a(s)
}

/// `s` is a concatenation of zero or more strings in `a`. Each piece is non-empty; empty
/// pieces never change what `A*` matches.
pub open spec fn in_star(a: Lang, s: Seq<u32>) -> bool
    decreases s.len(),
{
    if s.len() == 0 {
        true
    } else {
        exists|i: int|
            1 <= i <= s.len() && #[trigger] a(s.subrange(0, i)) && in_star(
                a,
                s.subrange(i, s.len() as int),
            )
    }
}

/// `A*`.
pub open spec fn star(a: Lang) -> Lang {
    |s: Seq<u32>| in_star(a, s)
}

/// `A+`: one or more occurrences of `A`, i.e. `A A*`.
pub open spec fn plus(a: Lang) -> Lang {
    cat(a, star(a))
}

} // verus!
