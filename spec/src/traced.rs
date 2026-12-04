//! Traced grammars: the combinators of `grammar.rs` lifted to relate a string to a trace, the
//! sequence of values its parts emit (decision 0006).
//!
//! A `Traced<A>` relates a string to a `Seq<A>`. Each combinator splits the trace the way its
//! `grammar.rs` counterpart splits the string: `t_cat` gives the first part's trace followed
//! by the second's, `t_star` the pieces' traces in order. A grammar written with them is the
//! grammar of `grammar.rs` (forgetting the trace gives back the same strings), and the trace
//! records what its leaves emit: the names of the entity references in it, or its text with
//! each reference replaced.

#[cfg(verus_only)]
use crate::grammar::*;
use vstd::prelude::*;

verus! {

/// A relation between a string and the trace its parts emit.
pub type Traced<A> = spec_fn(Seq<u32>, Seq<A>) -> bool;

/// A leaf: a string in `l`, emitting `out` of it.
pub open spec fn t_lang<A>(l: Lang, out: spec_fn(Seq<u32>) -> Seq<A>) -> Traced<A> {
    |s: Seq<u32>, o: Seq<A>| l(s) && o == out(s)
}

/// `A B`: some split of the string into a part of `a` and a part of `b`, and of the trace
/// into theirs.
pub open spec fn t_cat<A>(a: Traced<A>, b: Traced<A>) -> Traced<A> {
    |s: Seq<u32>, o: Seq<A>|
        exists|i: int, j: int|
            0 <= i <= s.len() && 0 <= j <= o.len() && a(s.subrange(0, i), o.subrange(0, j)) && b(
                s.subrange(i, s.len() as int),
                o.subrange(j, o.len() as int),
            )
}

/// `A | B`.
pub open spec fn t_alt<A>(a: Traced<A>, b: Traced<A>) -> Traced<A> {
    |s: Seq<u32>, o: Seq<A>| a(s, o) || b(s, o)
}

/// `A?`: the empty string with the empty trace, or `a`.
pub open spec fn t_opt<A>(a: Traced<A>) -> Traced<A> {
    |s: Seq<u32>, o: Seq<A>| (s.len() == 0 && o.len() == 0) || a(s, o)
}

/// The string is a concatenation of zero or more non-empty pieces in `a`, and the trace the
/// concatenation of theirs.
pub open spec fn in_t_star<A>(a: Traced<A>, s: Seq<u32>, o: Seq<A>) -> bool
    decreases s.len(),
{
    if s.len() == 0 {
        o.len() == 0
    } else {
        exists|i: int, j: int|
            1 <= i <= s.len() && 0 <= j <= o.len() && #[trigger] a(s.subrange(0, i), o.subrange(0, j))
                && in_t_star(a, s.subrange(i, s.len() as int), o.subrange(j, o.len() as int))
    }
}

/// `A*`.
pub open spec fn t_star<A>(a: Traced<A>) -> Traced<A> {
    |s: Seq<u32>, o: Seq<A>| in_t_star(a, s, o)
}

/// A node wrapping a part: a string of `a`, whose trace is `inner`, emits the one item `x` that
/// `w` relates it to (decision 0012, point 4): an element of the tree, whose children are the
/// trace of its content.
pub open spec fn t_wrap<A>(a: Traced<A>, w: spec_fn(Seq<u32>, Seq<A>, A) -> bool) -> Traced<A> {
    |s: Seq<u32>, o: Seq<A>| exists|inner: Seq<A>, x: A| #[trigger] a(s, inner) && #[trigger] w(s, inner, x) && o == seq![x]
}

} // verus!
