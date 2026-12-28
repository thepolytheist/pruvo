//! Grammars that can see the text around a match (decision 0032).
//!
//! The combinators of `grammar.rs` are given only the string a production matches. YAML 1.2.2's
//! productions (§4.1, "Production Syntax") also ask what comes before or after it: lookahead,
//! lookbehind, the start of a line, the end of the input. So a [`Part`] is given the whole text and
//! two positions in it, and it also relates that stretch of text to a trace, the values its parts
//! emit in order.
//!
//! | YAML 1.2.2 §4.1 | Here |
//! |---|---|
//! | `"abc"`, `'a'` | `g_lit(str("abc"))` |
//! | `x0A`, `[x20-x7E]` | `g_class(c)`, or `g_emit(c, out)` for a character that is content |
//! | `A B` | `g_cat(a, b)` |
//! | `A \| B` | `g_alt(a, b)` |
//! | `A - B` | `g_minus(a, b)` |
//! | `A?`, `A*`, `A+` | `g_opt(a)`, `g_star(a)`, `g_plus(a)` |
//! | `[ lookahead = A ]`, `[ lookahead ≠ A ]` | `g_ahead(a)`, `g_not_ahead(a)` |
//! | `[ lookbehind = A ]` | `g_behind(a)` |
//! | `<start-of-line>`, `<end-of-input>`, `<empty>` | `g_here(p)`, `g_end()`, `g_empty()` |
//! | `A(m)` for some `m`, as in `s-indent(n+m)` | `g_some(\|m: nat\| a(m))` |
//!
//! Like `grammar.rs`, these say which stretches match, by any split. They are no algorithm: `A | B`
//! does not prefer `A`, and `A*` is not greedy. A format that needs that says so with `g_not_ahead`.
//!
//! These definitions are part of the trusted spec of each format that uses them.
//! `interp::context` proves that they agree with `grammar.rs` where nothing around the match counts.

use vstd::prelude::*;

verus! {

/// `a(t, i, j, o)`: in the text `t`, the characters from `i` up to `j` match, emitting `o`. Every
/// combinator below matches only where `0 <= i <= j <= t.len()`, if its parts do.
pub type Part<A> = spec_fn(Seq<u32>, int, int, Seq<A>) -> bool;

/// `i` is a position in `t`: before one of its characters, or at its end.
pub open spec fn pos_in(t: Seq<u32>, i: int) -> bool {
    0 <= i <= t.len()
}

/// Exactly the string `s`, emitting nothing.
pub open spec fn g_lit<A>(s: Seq<u32>) -> Part<A> {
    |t: Seq<u32>, i: int, j: int, o: Seq<A>|
        0 <= i && j == i + s.len() && j <= t.len() && t.subrange(i, j) == s && o.len() == 0
}

/// One character satisfying `c`, emitting `out` of it.
pub open spec fn g_emit<A>(c: spec_fn(u32) -> bool, out: spec_fn(u32) -> Seq<A>) -> Part<A> {
    |t: Seq<u32>, i: int, j: int, o: Seq<A>|
        0 <= i < t.len() && j == i + 1 && c(t[i]) && o == out(t[i])
}

/// One character satisfying `c`, emitting nothing.
pub open spec fn g_class<A>(c: spec_fn(u32) -> bool) -> Part<A> {
    g_emit(c, |x: u32| Seq::<A>::empty())
}

/// `<empty>`: no characters, emitting nothing.
pub open spec fn g_empty<A>() -> Part<A> {
    g_here(|t: Seq<u32>, i: int| true)
}

/// No characters, at a position where `p` holds, such as the start of a line.
pub open spec fn g_here<A>(p: spec_fn(Seq<u32>, int) -> bool) -> Part<A> {
    |t: Seq<u32>, i: int, j: int, o: Seq<A>| pos_in(t, i) && j == i && p(t, i) && o.len() == 0
}

/// `<end-of-input>`: no characters, at the end of the text.
pub open spec fn g_end<A>() -> Part<A> {
    g_here(|t: Seq<u32>, i: int| i == t.len())
}

/// `A B`: a part in `a`, then a part in `b` from where it ends. The first `n` items are what `a` emits,
/// and the rest what `b` does.
pub open spec fn g_cat<A>(a: Part<A>, b: Part<A>) -> Part<A> {
    |t: Seq<u32>, i: int, j: int, o: Seq<A>|
        exists|k: int, n: int|
            i <= k <= j && 0 <= n <= o.len() && #[trigger] a(t, i, k, o.take(n)) && b(
                t,
                k,
                j,
                o.skip(n),
            )
}

/// `A | B`.
pub open spec fn g_alt<A>(a: Part<A>, b: Part<A>) -> Part<A> {
    |t: Seq<u32>, i: int, j: int, o: Seq<A>| a(t, i, j, o) || b(t, i, j, o)
}

/// `A - B`: matches `A`, and the same characters do not match `B`, whatever `B` would emit.
pub open spec fn g_minus<A>(a: Part<A>, b: Part<A>) -> Part<A> {
    |t: Seq<u32>, i: int, j: int, o: Seq<A>|
        a(t, i, j, o) && !exists|p: Seq<A>| #[trigger] b(t, i, j, p)
}

/// `A?`.
pub open spec fn g_opt<A>(a: Part<A>) -> Part<A> {
    g_alt(g_empty(), a)
}

/// The characters from `i` up to `j` are zero or more parts in `a`, one after the other. Each has at
/// least one character: a part with none, even one that emits something, does not count as a
/// repetition.
pub open spec fn in_g_star<A>(a: Part<A>, t: Seq<u32>, i: int, j: int, o: Seq<A>) -> bool
    decreases j - i,
{
    if i >= j {
        pos_in(t, i) && i == j && o.len() == 0
    } else {
        exists|k: int, n: int|
            i < k <= j && 0 <= n <= o.len() && #[trigger] a(t, i, k, o.take(n)) && in_g_star(
                a,
                t,
                k,
                j,
                o.skip(n),
            )
    }
}

/// `A*`.
pub open spec fn g_star<A>(a: Part<A>) -> Part<A> {
    |t: Seq<u32>, i: int, j: int, o: Seq<A>| in_g_star(a, t, i, j, o)
}

/// `A+`, i.e. `A A*`.
pub open spec fn g_plus<A>(a: Part<A>) -> Part<A> {
    g_cat(a, g_star(a))
}

/// `a` matches some characters from `i` on, perhaps none.
pub open spec fn matches_from<A>(a: Part<A>, t: Seq<u32>, i: int) -> bool {
    exists|k: int, p: Seq<A>| i <= k <= t.len() && #[trigger] a(t, i, k, p)
}

/// `[ lookahead = A ]`: no characters, where `A` would match.
pub open spec fn g_ahead<A>(a: Part<A>) -> Part<A> {
    g_here(|t: Seq<u32>, i: int| matches_from(a, t, i))
}

/// `[ lookahead ≠ A ]`: no characters, where `A` would not match.
pub open spec fn g_not_ahead<A>(a: Part<A>) -> Part<A> {
    g_here(|t: Seq<u32>, i: int| !matches_from(a, t, i))
}

/// `[ lookbehind = A ]`: no characters, where `A` matches some characters that end here. §4.1 looks
/// back on the same line only, so `a` must not match a line break.
pub open spec fn g_behind<A>(a: Part<A>) -> Part<A> {
    g_here(
        |t: Seq<u32>, i: int| exists|k: int, p: Seq<A>| 0 <= k <= i && #[trigger] a(t, k, i, p),
    )
}

/// `f(m)` for some natural number `m`. §4.2 defines a production with a free parameter this way.
pub open spec fn g_some<A>(f: spec_fn(nat) -> Part<A>) -> Part<A> {
    |t: Seq<u32>, i: int, j: int, o: Seq<A>| exists|m: nat| (#[trigger] f(m))(t, i, j, o)
}

/// A part in `a` whose positions satisfy `p`, such as one with at most 1024 characters.
pub open spec fn g_where<A>(a: Part<A>, p: spec_fn(Seq<u32>, int, int) -> bool) -> Part<A> {
    |t: Seq<u32>, i: int, j: int, o: Seq<A>| a(t, i, j, o) && p(t, i, j)
}

/// `e` is the first position from `i` on where `stop` holds, or the end of `t` if there is none.
pub open spec fn first_stop(stop: spec_fn(Seq<u32>, int) -> bool, t: Seq<u32>, i: int, e: int) -> bool {
    &&& i <= e <= t.len()
    &&& forall|k: int| i <= k < e ==> !#[trigger] stop(t, k)
    &&& e == t.len() || stop(t, e)
}

/// A part in `a`, for which the text ends at the first position where `stop` holds. `a` sees nothing
/// after it, not even by lookahead.
pub open spec fn g_until<A>(stop: spec_fn(Seq<u32>, int) -> bool, a: Part<A>) -> Part<A> {
    |t: Seq<u32>, i: int, j: int, o: Seq<A>|
        pos_in(t, i) && exists|e: int| #[trigger] first_stop(stop, t, i, e) && a(t.take(e), i, j, o)
}

/// A node: a part in `a`, whose trace is `inner`, emits the one item `x` that `w` relates to it.
pub open spec fn g_node<A>(a: Part<A>, w: spec_fn(Seq<A>, A) -> bool) -> Part<A> {
    |t: Seq<u32>, i: int, j: int, o: Seq<A>|
        exists|inner: Seq<A>, x: A| #[trigger] a(t, i, j, inner) && #[trigger] w(inner, x) && o == seq![x]
}

} // verus!
