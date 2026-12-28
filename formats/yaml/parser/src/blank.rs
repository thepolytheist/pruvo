//! White space, line breaks, comments and indentation: where each can end, as functions of the position.

#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

// --- Runs of characters ---------------------------------------------------------------------------

/// Where the characters in `c` from `i` on end.
pub open spec fn cend(c: spec_fn(u32) -> bool, t: Seq<u32>, i: int) -> int
    decreases t.len() - i,
{
    if 0 <= i < t.len() && c(t[i]) {
        cend(c, t, i + 1)
    } else {
        i
    }
}

pub proof fn lemma_cend(c: spec_fn(u32) -> bool, t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        i <= cend(c, t, i) <= t.len(),
        forall|k: int| i <= k < cend(c, t, i) ==> c(#[trigger] t[k]),
        cend(c, t, i) < t.len() ==> !c(t[cend(c, t, i)]),
    decreases t.len() - i,
{
    if i < t.len() && c(t[i]) {
        lemma_cend(c, t, i + 1);
    }
}

/// It is the only such position.
pub proof fn lemma_cend_is(c: spec_fn(u32) -> bool, t: Seq<u32>, i: int, j: int)
    requires
        0 <= i <= j <= t.len(),
        forall|k: int| i <= k < j ==> c(#[trigger] t[k]),
        j < t.len() ==> !c(t[j]),
    ensures
        cend(c, t, i) == j,
    decreases j - i,
{
    if i < j {
        assert(c(t[i]));
        lemma_cend_is(c, t, i + 1, j);
    }
}

/// The characters from `i` up to `j`, as items.
pub open spec fn cs(t: Seq<u32>, i: int, j: int) -> Seq<Item> {
    chars(t.subrange(i, j))
}

pub proof fn lemma_cs_add(t: Seq<u32>, i: int, m: int, j: int)
    requires
        0 <= i <= m <= j <= t.len(),
    ensures
        cs(t, i, m) + cs(t, m, j) == cs(t, i, j),
{
    assert(cs(t, i, m) + cs(t, m, j) =~= cs(t, i, j));
}

pub proof fn lemma_cs_one(t: Seq<u32>, i: int)
    requires
        0 <= i < t.len(),
    ensures
        cs(t, i, i + 1) == seq![Item::Char(t[i])],
        cs(t, i, i) == e(),
{
    assert(cs(t, i, i + 1) =~= seq![Item::Char(t[i])]);
    assert(cs(t, i, i) =~= e());
}

pub proof fn run_star_skip(c: spec_fn(u32) -> bool, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        forall|j: int| i <= j < cend(c, t, i) ==> #[trigger] k(j, e()) == none(),
    ensures
        run(g_star(skip(c)), t, i, k) == k(cend(c, t, i), e()),
    decreases t.len() - i,
{
    let a = skip(c);
    run_star(a, t, i, k);
    run_emit(c, |x: u32| Seq::<Item>::empty(), t, i, again(a, t, i, k));
    if i < t.len() && c(t[i]) {
        lemma_cend(c, t, i + 1);
        assert(k(i, e()) == none());
        run_star_skip(c, t, i + 1, k);
        assert(again(a, t, i, k)(i + 1, e()) == run(g_star(a), t, i + 1, pre(e(), k)));
    }
}

pub proof fn run_plus_skip(c: spec_fn(u32) -> bool, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        forall|j: int| i < j < cend(c, t, i) ==> #[trigger] k(j, e()) == none(),
    ensures
        run(g_plus(skip(c)), t, i, k) == when(cend(c, t, i) > i, k(cend(c, t, i), e())),
{
    let a = skip(c);
    run_cat(a, g_star(a), t, i, k);
    run_emit(c, |x: u32| Seq::<Item>::empty(), t, i, then(g_star(a), t, k));
    if i < t.len() && c(t[i]) {
        lemma_cend(c, t, i + 1);
        run_star_skip(c, t, i + 1, k);
        assert(then(g_star(a), t, k)(i + 1, e()) == run(g_star(a), t, i + 1, pre(e(), k)));
    }
}

pub proof fn run_star_emit(c: spec_fn(u32) -> bool, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        forall|j: int| i <= j < cend(c, t, i) ==> #[trigger] k(j, cs(t, i, j)) == none(),
    ensures
        run(g_star(emit(c)), t, i, k) == k(cend(c, t, i), cs(t, i, cend(c, t, i))),
    decreases t.len() - i,
{
    let a = emit(c);
    let f = |x: u32| seq![Item::Char(x)];
    run_star(a, t, i, k);
    run_emit(c, f, t, i, again(a, t, i, k));
    assert(cs(t, i, i) =~= e());
    if i < t.len() && c(t[i]) {
        lemma_cend(c, t, i + 1);
        assert(k(i, cs(t, i, i)) == none());
        let one = seq![Item::Char(t[i])];
        let l = pre(one, k);
        assert forall|j: int| i + 1 <= j < cend(c, t, i + 1) implies #[trigger] l(j, cs(t, i + 1, j))
            == none() by {
            lemma_cs_one(t, i);
            lemma_cs_add(t, i, i + 1, j);
            assert(k(j, cs(t, i, j)) == none());
        }
        run_star_emit(c, t, i + 1, l);
        lemma_cs_one(t, i);
        lemma_cs_add(t, i, i + 1, cend(c, t, i + 1));
        assert(again(a, t, i, k)(i + 1, one) == run(g_star(a), t, i + 1, l));
    }
}

pub proof fn run_plus_emit(c: spec_fn(u32) -> bool, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        forall|j: int| i < j < cend(c, t, i) ==> #[trigger] k(j, cs(t, i, j)) == none(),
    ensures
        run(g_plus(emit(c)), t, i, k) == when(
            cend(c, t, i) > i,
            k(cend(c, t, i), cs(t, i, cend(c, t, i))),
        ),
{
    let a = emit(c);
    let f = |x: u32| seq![Item::Char(x)];
    run_cat(a, g_star(a), t, i, k);
    run_emit(c, f, t, i, then(g_star(a), t, k));
    if i < t.len() && c(t[i]) {
        lemma_cend(c, t, i + 1);
        let one = seq![Item::Char(t[i])];
        let l = pre(one, k);
        assert forall|j: int| i + 1 <= j < cend(c, t, i + 1) implies #[trigger] l(j, cs(t, i + 1, j))
            == none() by {
            lemma_cs_one(t, i);
            lemma_cs_add(t, i, i + 1, j);
            assert(k(j, cs(t, i, j)) == none());
        }
        run_star_emit(c, t, i + 1, l);
        lemma_cs_one(t, i);
        lemma_cs_add(t, i, i + 1, cend(c, t, i + 1));
        assert(then(g_star(a), t, k)(i + 1, one) == run(g_star(a), t, i + 1, l));
    }
}

/// `[ lookahead ≠ ... ]` and `[ lookahead = ... ]` of one character.
pub proof fn run_not_ahead_class(c: spec_fn(u32) -> bool, t: Seq<u32>, i: int, k: K)
    ensures
        run(g_not_ahead(skip(c)), t, i, k) == when(
            0 <= i <= t.len() && !(i < t.len() && c(t[i])),
            k(i, e()),
        ),
        run(g_ahead(skip(c)), t, i, k) == when(0 <= i < t.len() && c(t[i]), k(i, e())),
{
    let a = skip(c);
    run_here(|t: Seq<u32>, i: int| !matches_from(a, t, i), t, i, k);
    run_here(|t: Seq<u32>, i: int| matches_from(a, t, i), t, i, k);
    if 0 <= i < t.len() && c(t[i]) {
        assert(a(t, i, i + 1, e()));
    }
}

/// One character that is skipped.
pub proof fn run_ch(c: char, t: Seq<u32>, i: int, k: K)
    ensures
        run(ch(c), t, i, k) == when(0 <= i < t.len() && t[i] == c as u32, k(i + 1, e())),
{
    run_emit(|x: u32| x == c as u32, |x: u32| Seq::<Item>::empty(), t, i, k);
}

pub proof fn run_emit_ch(c: char, t: Seq<u32>, i: int, k: K)
    ensures
        run(emit_ch(c), t, i, k) == when(
            0 <= i < t.len() && t[i] == c as u32,
            k(i + 1, seq![Item::Char(c as u32)]),
        ),
{
    run_emit(|x: u32| x == c as u32, |x: u32| seq![Item::Char(x)], t, i, k);
}

pub proof fn run_skip(c: spec_fn(u32) -> bool, t: Seq<u32>, i: int, k: K)
    ensures
        run(skip(c), t, i, k) == when(0 <= i < t.len() && c(t[i]), k(i + 1, e())),
{
    run_emit(c, |x: u32| Seq::<Item>::empty(), t, i, k);
}

pub proof fn run_emits(c: spec_fn(u32) -> bool, t: Seq<u32>, i: int, k: K)
    ensures
        run(emit(c), t, i, k) == when(
            0 <= i < t.len() && c(t[i]),
            k(i + 1, seq![Item::Char(t[i])]),
        ),
{
    run_emit(c, |x: u32| seq![Item::Char(x)], t, i, k);
}

// --- Line breaks ----------------------------------------------------------------------------------

/// How many characters the line break at `i` has: 0 if there is none.
pub open spec fn brk(t: Seq<u32>, i: int) -> int {
    if !(0 <= i < t.len()) {
        0
    } else if t[i] == 0x0A {
        1
    } else if t[i] == 0x0D {
        if i + 1 < t.len() && t[i + 1] == 0x0A {
            2
        } else {
            1
        }
    } else {
        0
    }
}

pub proof fn run_b_break(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_b_break(), t, i, k) == when(brk(t, i) > 0, k(i + brk(t, i), e())),
{
    let cr = |c: u32| is_b_carriage_return(c);
    let lf = |c: u32| is_b_line_feed(c);
    let a = g_cat(skip(cr), skip(lf));
    let b = g_cat(skip(cr), g_not_ahead(skip(lf)));
    run_alt(a, g_alt(b, skip(lf)), t, i, k);
    run_alt(b, skip(lf), t, i, k);
    run_skip(lf, t, i, k);
    run_cat(skip(cr), skip(lf), t, i, k);
    run_cat(skip(cr), g_not_ahead(skip(lf)), t, i, k);
    run_skip(cr, t, i, then(skip(lf), t, k));
    run_skip(cr, t, i, then(g_not_ahead(skip(lf)), t, k));
    run_skip(lf, t, i + 1, k);
    run_not_ahead_class(lf, t, i + 1, k);
}

/// `a` emits nothing.
pub open spec fn silent(a: P) -> bool {
    forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] a(t, i, j, o) ==> o.len() == 0
}

pub proof fn lemma_silent_cat(a: P, b: P)
    requires
        silent(a),
        silent(b),
    ensures
        silent(g_cat(a, b)),
{
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
        g_cat(a, b)(t, i, j, o) implies o.len() == 0 by {
        let (k, n) = choose|k: int, n: int|
            i <= k <= j && 0 <= n <= o.len() && #[trigger] a(t, i, k, o.take(n)) && b(
                t,
                k,
                j,
                o.skip(n),
            );
        assert(o.take(n).len() == 0 && o.skip(n).len() == 0);
    }
}

/// A part that emits nothing, standing for a character.
pub proof fn run_standing_for(a: P, c: u32, t: Seq<u32>, i: int, k: K)
    requires
        forall|j: int, o: Seq<Item>| #[trigger] a(t, i, j, o) ==> o.len() == 0,
    ensures
        run(standing_for(a, c), t, i, k) == run(a, t, i, |j: int, o: Seq<Item>| k(j, seq![Item::Char(c)])),
{
    let w = |o: Seq<Item>, x: Item| o.len() == 0 && x == Item::Char(c);
    run_node(a, w, t, i, k);
    let l = |j: int, o: Seq<Item>| k(j, seq![Item::Char(c)]);
    assert forall|j: int, o: Seq<Item>| 0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) implies wrapped(
        w,
        k,
    )(j, o) == l(j, o) by {
        assert forall|out: Seq<Item>| #[trigger] wrapped(w, k)(j, o)(out) == l(j, o)(out) by {
            if l(j, o)(out) {
                assert(w(o, Item::Char(c)));
            }
        }
        assert(wrapped(w, k)(j, o) =~= l(j, o));
    }
    run_same(a, a, t, i, wrapped(w, k), l);
}

pub proof fn lemma_b_break_emits_nothing(t: Seq<u32>, i: int)
    ensures
        forall|j: int, o: Seq<Item>| #[trigger] p_b_break()(t, i, j, o) ==> o.len() == 0,
{
    let cr = |c: u32| is_b_carriage_return(c);
    let lf = |c: u32| is_b_line_feed(c);
    lemma_silent_cat(skip(cr), skip(lf));
    lemma_silent_cat(skip(cr), g_not_ahead(skip(lf)));
    let a = g_cat(skip(cr), skip(lf));
    let b = g_cat(skip(cr), g_not_ahead(skip(lf)));
    assert forall|j: int, o: Seq<Item>| #[trigger] p_b_break()(t, i, j, o) implies o.len() == 0 by {
        assert(a(t, i, j, o) || b(t, i, j, o) || skip(lf)(t, i, j, o));
    }
}

/// [29] and [72]: a line break that stands for the character `c`.
pub proof fn run_break_as(c: u32, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(standing_for(p_b_break(), c), t, i, k) == when(
            brk(t, i) > 0,
            k(i + brk(t, i), seq![Item::Char(c)]),
        ),
{
    lemma_b_break_emits_nothing(t, i);
    run_standing_for(p_b_break(), c, t, i, k);
    run_b_break(t, i, |j: int, o: Seq<Item>| k(j, seq![Item::Char(c)]));
}

/// After a line break, a line starts.
pub proof fn lemma_brk_starts(t: Seq<u32>, i: int)
    requires
        brk(t, i) > 0,
    ensures
        0 <= i < i + brk(t, i) <= t.len(),
        starts_line(t, i + brk(t, i)),
{
}

/// `j` is right after a character of a word, so no line starts there.
pub open spec fn inside(t: Seq<u32>, j: int) -> bool {
    0 < j <= t.len() && is_ns_char(t[j - 1])
}

// --- Indentation ----------------------------------------------------------------------------------

pub proof fn lemma_spaces(t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        i + spaces(t, i) <= t.len(),
        forall|k: int| i <= k < i + spaces(t, i) ==> #[trigger] t[k] == 0x20,
        i + spaces(t, i) < t.len() ==> t[i + spaces(t, i)] != 0x20,
    decreases t.len() - i,
{
    if i < t.len() && t[i] == 0x20 {
        lemma_spaces(t, i + 1);
    }
}

pub proof fn run_s_indent(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_s_indent(n), t, i, k) == when(0 <= n <= spaces(t, i), k(i + n, e())),
    decreases n,
{
    if n < 0 {
        run_none(p_s_indent(n), t, i, k);
    } else if n == 0 {
        run_empty(t, i, k);
    } else {
        let sp = |c: u32| is_s_space(c);
        run_cat(skip(sp), p_s_indent(n - 1), t, i, k);
        run_skip(sp, t, i, then(p_s_indent(n - 1), t, k));
        if i < t.len() && t[i] == 0x20 {
            run_s_indent(n - 1, t, i + 1, k);
            assert(then(p_s_indent(n - 1), t, k)(i + 1, e()) == run(p_s_indent(n - 1), t, i + 1, pre(e(), k)));
        }
    }
}

/// Fewer than `n` spaces, then something that is no space.
pub proof fn run_s_indent_less_than(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        forall|j: int| i <= j < i + spaces(t, i) ==> #[trigger] k(j, e()) == none(),
    ensures
        run(p_s_indent_less_than(n), t, i, k) == when(spaces(t, i) < n, k(i + spaces(t, i), e())),
    decreases n,
{
    let s = spaces(t, i);
    if n < 1 {
        run_none(p_s_indent_less_than(n), t, i, k);
    } else if n == 1 {
        run_empty(t, i, k);
        if s > 0 {
            assert(k(i, e()) == none());
        }
    } else {
        let sp = |c: u32| is_s_space(c);
        let r = p_s_indent_less_than(n - 1);
        run_alt(g_cat(skip(sp), r), g_empty(), t, i, k);
        run_empty(t, i, k);
        run_cat(skip(sp), r, t, i, k);
        run_skip(sp, t, i, then(r, t, k));
        if i < t.len() && t[i] == 0x20 {
            assert(k(i, e()) == none());
            run_s_indent_less_than(n - 1, t, i + 1, k);
            assert(then(r, t, k)(i + 1, e()) == run(r, t, i + 1, pre(e(), k)));
        }
    }
}

pub proof fn run_s_indent_less_or_equal(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        forall|j: int| i <= j < i + spaces(t, i) ==> #[trigger] k(j, e()) == none(),
    ensures
        run(p_s_indent_less_or_equal(n), t, i, k) == when(
            spaces(t, i) <= n,
            k(i + spaces(t, i), e()),
        ),
    decreases n,
{
    let s = spaces(t, i);
    if n < 0 {
        run_none(p_s_indent_less_or_equal(n), t, i, k);
    } else if n == 0 {
        run_empty(t, i, k);
        if s > 0 {
            assert(k(i, e()) == none());
        }
    } else {
        let sp = |c: u32| is_s_space(c);
        let r = p_s_indent_less_or_equal(n - 1);
        run_alt(g_cat(skip(sp), r), g_empty(), t, i, k);
        run_empty(t, i, k);
        run_cat(skip(sp), r, t, i, k);
        run_skip(sp, t, i, then(r, t, k));
        if i < t.len() && t[i] == 0x20 {
            assert(k(i, e()) == none());
            run_s_indent_less_or_equal(n - 1, t, i + 1, k);
            assert(then(r, t, k)(i + 1, e()) == run(r, t, i + 1, pre(e(), k)));
        }
    }
}

} // verus!
