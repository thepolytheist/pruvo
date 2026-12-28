//! The text of folded block scalars: [174] to [182].

#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::content::*;
#[cfg(verus_only)]
use crate::fold::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::lines::*;
#[cfg(verus_only)]
use crate::plain::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::Chomp;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::flow::white_content;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

// --- One line -------------------------------------------------------------------------------------

/// A line of text whose first character after the indentation is white (`w`) or is not.
pub open spec fn line_part(w: bool, n: int) -> P {
    if w {
        p_s_nb_spaced_text(n)
    } else {
        p_s_nb_folded_text(n)
    }
}

/// The empty lines from `p` on and the line of text after them, if that is of the kind `w`.
pub open spec fn line_of(w: bool, n: int, t: Seq<u32>, p: int) -> Option<(nat, int, int)> {
    match text_line(n, t, p) {
        Some((c, s, j)) => if is_s_white(t[s]) == w {
            Some((c, s, j))
        } else {
            None
        },
        None => None,
    }
}

/// Whether there is a line of text of the kind `w` at `p`, with no empty line before it.
pub open spec fn is_line(w: bool, n: int, t: Seq<u32>, p: int) -> bool {
    let s = p + n;
    spaces(t, p) >= n && s < t.len() && is_nb_char(t[s]) && is_s_white(t[s]) == w
}

/// A line of text with no empty line before it.
proof fn run_line(w: bool, n: int, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        n >= 0,
        is_line(w, n, t, p) ==> at_break(t, k),
    ensures
        run(line_part(w, n), t, p, k) == ({
            let s = p + n;
            when(
                is_line(w, n, t, p),
                k(cend(nbs(), t, s), chars(t.subrange(s, cend(nbs(), t, s)))),
            )
        }),
{
    let st = g_star(emit(nbs()));
    let s = p + n;
    lemma_spaces(t, p);
    if is_line(w, n, t, p) {
        lemma_cend(nbs(), t, s);
        lemma_cend(nbs(), t, s + 1);
    }
    let j = cend(nbs(), t, s);
    if w {
        let a = white_content();
        let r = g_cat(a, st);
        run_cat(p_s_indent(n), r, t, p, k);
        run_s_indent(n, t, p, then(r, t, k));
        if spaces(t, p) >= n {
            assert(then(r, t, k)(s, e()) == run(r, t, s, pre(e(), k)));
            run_cat(a, st, t, s, k);
            run_emits(|c: u32| is_s_white(c), t, s, then(st, t, k));
        }
    } else {
        let a = emit(|c: u32| is_ns_char(c));
        let r = g_cat(a, st);
        run_cat(p_s_indent(n), r, t, p, k);
        run_s_indent(n, t, p, then(r, t, k));
        if spaces(t, p) >= n {
            assert(then(r, t, k)(s, e()) == run(r, t, s, pre(e(), k)));
            run_cat(a, st, t, s, k);
            run_emits(|c: u32| is_ns_char(c), t, s, then(st, t, k));
        }
    }
    if is_line(w, n, t, p) {
        let o = seq![Item::Char(t[s])];
        assert forall|v: int| s + 1 <= v < j implies #[trigger] pre(o, k)(v, cs(t, s + 1, v)) == none() by {
            assert(is_nb_char(t[v]));
        }
        run_star_emit(nbs(), t, s + 1, pre(o, k));
        assert(o + cs(t, s + 1, j) =~= chars(t.subrange(s, j)));
    }
}

/// Empty lines and then a line of text.
proof fn run_empties_line(w: bool, n: int, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        starts_line(t, p) || p == t.len(),
        n >= 0,
        line_of(w, n, t, p) is Some ==> at_break(t, k),
    ensures
        run(g_star(p_l_empty(n, Ctx::BlockIn)), t, p, then(line_part(w, n), t, k)) == match line_of(
            w,
            n,
            t,
            p,
        ) {
            Some((c, s, j)) => k(j, chars(lfs(c) + t.subrange(s, j))),
            None => none(),
        },
{
    let l = then(line_part(w, n), t, k);
    assert forall|q: int, o: Seq<Item>|
        0 <= q <= t.len() && empty_line(false, n, t, q) is Some implies #[trigger] l(q, o) == none() by {
        run_line(w, n, t, q, pre(o, k));
        lemma_spaces(t, q);
    }
    run_empties(false, n, t, p, l);
    lemma_after_empties(false, n, t, p);
    let c = empties(false, n, t, p);
    run_line(w, n, t, after_empties(false, n, t, p), pre(chars(lfs(c)), k));
    if text_line(n, t, p) is Some {
        let (c, s, j) = text_line(n, t, p)->0;
        assert(chars(lfs(c)) + chars(t.subrange(s, j)) =~= chars(lfs(c) + t.subrange(s, j)));
    }
}

// --- The next line of the same kind ---------------------------------------------------------------

pub open spec fn next_part(w: bool, n: int) -> P {
    if w {
        next_spaced_line(n)
    } else {
        next_folded_line(n)
    }
}

/// What the break and `c` empty lines stand for between two lines that start with no white space.
pub open spec fn bend(c: nat) -> Seq<u32> {
    if c == 0 {
        seq![0x20u32]
    } else {
        lfs(c)
    }
}

/// The next line, after a line of the kind `w` that ends at `i`, if it is of the same kind.
pub open spec fn next_same(w: bool, n: int, t: Seq<u32>) -> spec_fn(int) -> Read {
    |i: int|
        if brk(t, i) > 0 {
            match line_of(w, n, t, i + brk(t, i)) {
                Some((c, s, j)) => Some(
                    (
                        j,
                        (if w {
                            lfs(1 + c)
                        } else {
                            bend(c)
                        }) + t.subrange(s, j),
                    ),
                ),
                None => None,
            }
        } else {
            None
        }
}

proof fn run_next_spaced(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        next_same(true, n, t)(i) is Some ==> at_break(t, k),
    ensures
        run(next_spaced_line(n), t, i, k) == after(next_same(true, n, t)(i), k),
{
    let z = g_star(p_l_empty(n, Ctx::BlockIn));
    let b = line_part(true, n);
    let lf = seq![Item::Char(0x0A)];
    let l = then(b, t, k);
    run_cat(p_b_l_spaced(n), b, t, i, k);
    run_cat(p_b_as_line_feed(), z, t, i, l);
    run_break_as(0x0A, t, i, then(z, t, l));
    if brk(t, i) > 0 {
        let q = i + brk(t, i);
        lemma_brk_starts(t, i);
        lemma_then_pre(b, t, lf, k);
        run_empties_line(true, n, t, q, pre(lf, k));
        if line_of(true, n, t, q) is Some {
            let (c, s, j) = line_of(true, n, t, q)->0;
            assert(lf + chars(lfs(c) + t.subrange(s, j)) =~= chars(lfs(1 + c) + t.subrange(s, j)));
        }
    }
}

proof fn run_next_folded(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        next_same(false, n, t)(i) is Some ==> at_break(t, k),
    ensures
        run(next_folded_line(n), t, i, k) == after(next_same(false, n, t)(i), k),
{
    let a = p_l_empty(n, Ctx::BlockIn);
    let b = line_part(false, n);
    let l = then(b, t, k);
    run_cat(p_b_l_folded(n, Ctx::BlockIn), b, t, i, k);
    run_alt(p_b_l_trimmed(n, Ctx::BlockIn), p_b_as_space(), t, i, l);
    run_break_as(0x20, t, i, l);
    run_cat(p_b_non_content(), g_plus(a), t, i, l);
    let m = then(g_plus(a), t, l);
    run_b_break(t, i, m);
    if brk(t, i) > 0 {
        let q = i + brk(t, i);
        let sp = seq![Item::Char(0x20)];
        lemma_brk_starts(t, i);
        assert(l(q, sp) == run(b, t, q, pre(sp, k)));
        run_line(false, n, t, q, pre(sp, k));
        assert(m(q, e()) == run(g_plus(a), t, q, pre(e(), l)));
        run_cat(a, g_star(a), t, q, l);
        run_l_empty(false, n, t, q, then(g_star(a), t, l));
        lemma_empty_line(false, n, t, q);
        lemma_after_empties(false, n, t, q);
        lemma_spaces(t, q);
        match empty_line(false, n, t, q) {
            Some(u) => {
                let one = seq![Item::Char(0x0A)];
                lemma_then_pre(b, t, one, k);
                run_empties_line(false, n, t, u, pre(one, k));
                if line_of(false, n, t, u) is Some {
                    let (c, s, j) = line_of(false, n, t, u)->0;
                    assert(one + chars(lfs(c) + t.subrange(s, j)) =~= chars(
                        lfs(1 + c) + t.subrange(s, j),
                    ));
                }
            },
            None => {
                if line_of(false, n, t, q) is Some {
                    let (c, s, j) = line_of(false, n, t, q)->0;
                    assert(sp + chars(t.subrange(s, j)) =~= chars(bend(0) + t.subrange(s, j)));
                }
            },
        }
    }
}

proof fn run_next(w: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        next_same(w, n, t)(i) is Some ==> at_break(t, k),
    ensures
        run(next_part(w, n), t, i, k) == after(next_same(w, n, t)(i), k),
{
    if w {
        run_next_spaced(n, t, i, k);
    } else {
        run_next_folded(n, t, i, k);
    }
}

/// What a kind of line, read again and again, comes to.
proof fn lemma_next_same(w: bool, n: int, t: Seq<u32>)
    requires
        n >= 0,
    ensures
        steps(next_part(w, n), next_same(w, n, t), t),
{
    let a = next_part(w, n);
    let nx = next_same(w, n, t);
    assert forall|v: int, k: K| 0 <= v < t.len() && is_nb_char(t[v]) implies #[trigger] run(a, t, v, k)
        == none() by {
        run_next(w, n, t, v, k);
    }
    assert forall|i: int| outside(t, i) implies #[trigger] reads(a, t, i, nx(i)) by {
        if nx(i) is Some {
            assert forall|k: K| at_break(t, k) implies #[trigger] run(a, t, i, k) == k(
                stop(nx(i)),
                chars(said(nx(i))),
            ) by {
                run_next(w, n, t, i, k);
            }
        } else {
            assert forall|k: K| #[trigger] run(a, t, i, k) == none() by {
                run_next(w, n, t, i, k);
            }
        }
    }
    assert forall|i: int| outside(t, i) && #[trigger] nx(i) is Some implies i < stop(nx(i)) && outside(
        t,
        stop(nx(i)),
    ) by {
        lemma_brk_starts(t, i);
        lemma_text_line(n, t, i + brk(t, i));
    }
}

// --- Lines of the same kind, and then lines of the other --------------------------------------------

pub open spec fn lines_part(w: bool, n: int) -> P {
    if w {
        p_l_nb_spaced_lines(n)
    } else {
        p_l_nb_folded_lines(n)
    }
}

/// [180]: the lines from `p` on up to the first one of the other kind.
pub open spec fn same_lines(n: int, t: Seq<u32>, p: int) -> Read {
    match text_line(n, t, p) {
        Some((c, s, j)) => {
            let m = more(next_same(is_s_white(t[s]), n, t), t, j);
            Some((m.0, lfs(c) + t.subrange(s, j) + m.1))
        },
        None => None,
    }
}

/// `l-empty*` and then the lines of the kind `w`.
proof fn run_lines(w: bool, n: int, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        starts_line(t, p) || p == t.len(),
        n >= 0,
        line_of(w, n, t, p) is Some ==> at_break(t, k),
    ensures
        run(g_star(p_l_empty(n, Ctx::BlockIn)), t, p, then(lines_part(w, n), t, k)) == (if line_of(
            w,
            n,
            t,
            p,
        ) is Some {
            after(same_lines(n, t, p), k)
        } else {
            none()
        }),
{
    let x = next_part(w, n);
    let b = line_part(w, n);
    let g = greedy(x);
    let z = g_star(p_l_empty(n, Ctx::BlockIn));
    let u = then(g, t, k);
    let l1 = then(lines_part(w, n), t, k);
    let l2 = then(b, t, u);
    assert(lines_part(w, n) == g_cat(b, g));
    assert forall|j: int, o: Seq<Item>| 0 <= j <= t.len() implies #[trigger] l1(j, o) == l2(j, o) by {
        run_cat(b, g, t, j, pre(o, k));
        lemma_then_pre(g, t, o, k);
    }
    assert forall|j: int, o: Seq<Item>| 0 <= p <= j <= t.len() && #[trigger] z(t, p, j, o) implies l1(j, o)
        == l2(j, o) by {}
    run_same(z, z, t, p, l1, l2);
    lemma_next_same(w, n, t);
    if line_of(w, n, t, p) is Some {
        lemma_greedy_dead(x, t, k);
        run_empties_line(w, n, t, p, u);
        let (c, s, j) = line_of(w, n, t, p)->0;
        lemma_text_line(n, t, p);
        let y = lfs(c) + t.subrange(s, j);
        let nx = next_same(w, n, t);
        run_greedy(x, nx, t, j, pre(chars(y), k));
        assert(chars(y) + chars(more(nx, t, j).1) =~= chars(y + more(nx, t, j).1));
    } else {
        run_empties_line(w, n, t, p, u);
    }
}

/// [180] `l-nb-same-lines(n)`.
proof fn run_same_lines(n: int, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        starts_line(t, p) || p == t.len(),
        n >= 0,
        text_line(n, t, p) is Some ==> at_break(t, k),
    ensures
        run(p_l_nb_same_lines(n), t, p, k) == after(same_lines(n, t, p), k),
{
    let z = g_star(p_l_empty(n, Ctx::BlockIn));
    let a = lines_part(false, n);
    let b = lines_part(true, n);
    let l = then(g_alt(a, b), t, k);
    let l1 = then(a, t, k);
    let l2 = then(b, t, k);
    run_cat(z, g_alt(a, b), t, p, k);
    run_lines(false, n, t, p, k);
    run_lines(true, n, t, p, k);
    assert forall|j: int, o: Seq<Item>| 0 <= j <= t.len() implies #[trigger] l(j, o) == or(
        l1(j, o),
        l2(j, o),
    ) by {
        run_alt(a, b, t, j, pre(o, k));
    }
    lemma_run_or(z, t, p, l, l1, l2);
}

pub proof fn lemma_run_or(a: P, t: Seq<u32>, i: int, k: K, l1: K, l2: K)
    requires
        forall|j: int, o: Seq<Item>| 0 <= j <= t.len() ==> #[trigger] k(j, o) == or(l1(j, o), l2(j, o)),
    ensures
        run(a, t, i, k) == or(run(a, t, i, l1), run(a, t, i, l2)),
{
    reveal(run);
    assert forall|out: Seq<Item>| #[trigger] run(a, t, i, k)(out) == or(
        run(a, t, i, l1),
        run(a, t, i, l2),
    )(out) by {
        if run(a, t, i, k)(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) && k(j, o)(out);
            assert(or(l1(j, o), l2(j, o))(out));
        }
        if run(a, t, i, l1)(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) && l1(j, o)(out);
            assert(or(l1(j, o), l2(j, o))(out));
            assert(k(j, o)(out));
        }
        if run(a, t, i, l2)(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) && l2(j, o)(out);
            assert(or(l1(j, o), l2(j, o))(out));
            assert(k(j, o)(out));
        }
    }
    assert(run(a, t, i, k) =~= or(run(a, t, i, l1), run(a, t, i, l2)));
}

/// The lines after lines of one kind, of the other kind or not.
pub open spec fn next_diff(n: int, t: Seq<u32>) -> spec_fn(int) -> Read {
    |i: int|
        if brk(t, i) > 0 {
            match same_lines(n, t, i + brk(t, i)) {
                Some((j, x)) => Some((j, seq![0x0Au32] + x)),
                None => None,
            }
        } else {
            None
        }
}

proof fn lemma_same_lines(n: int, t: Seq<u32>, p: int)
    requires
        0 <= p <= t.len(),
        starts_line(t, p) || p == t.len(),
        n >= 0,
    ensures
        same_lines(n, t, p) is Some == text_line(n, t, p) is Some,
        same_lines(n, t, p) is Some ==> p < stop(same_lines(n, t, p)) && outside(
            t,
            stop(same_lines(n, t, p)),
        ),
{
    lemma_text_line(n, t, p);
    if text_line(n, t, p) is Some {
        let (c, s, j) = text_line(n, t, p)->0;
        let w = is_s_white(t[s]);
        lemma_next_same(w, n, t);
        lemma_more(next_part(w, n), next_same(w, n, t), t, j);
    }
}

proof fn run_next_diff(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        next_diff(n, t)(i) is Some ==> at_break(t, k),
    ensures
        run(next_same_lines(n), t, i, k) == after(next_diff(n, t)(i), k),
{
    let b = p_l_nb_same_lines(n);
    let lf = seq![Item::Char(0x0A)];
    run_cat(p_b_as_line_feed(), b, t, i, k);
    run_break_as(0x0A, t, i, then(b, t, k));
    if brk(t, i) > 0 {
        let q = i + brk(t, i);
        lemma_brk_starts(t, i);
        run_same_lines(n, t, q, pre(lf, k));
        if same_lines(n, t, q) is Some {
            let x = said(same_lines(n, t, q));
            assert(lf + chars(x) =~= chars(seq![0x0Au32] + x));
        }
    }
}

proof fn lemma_next_diff(n: int, t: Seq<u32>)
    requires
        n >= 0,
    ensures
        steps(next_same_lines(n), next_diff(n, t), t),
{
    let a = next_same_lines(n);
    let nx = next_diff(n, t);
    assert forall|v: int, k: K| 0 <= v < t.len() && is_nb_char(t[v]) implies #[trigger] run(a, t, v, k)
        == none() by {
        run_next_diff(n, t, v, k);
    }
    assert forall|i: int| outside(t, i) implies #[trigger] reads(a, t, i, nx(i)) by {
        if nx(i) is Some {
            assert forall|k: K| at_break(t, k) implies #[trigger] run(a, t, i, k) == k(
                stop(nx(i)),
                chars(said(nx(i))),
            ) by {
                run_next_diff(n, t, i, k);
            }
        } else {
            assert forall|k: K| #[trigger] run(a, t, i, k) == none() by {
                run_next_diff(n, t, i, k);
            }
        }
    }
    assert forall|i: int| outside(t, i) && #[trigger] nx(i) is Some implies i < stop(nx(i)) && outside(
        t,
        stop(nx(i)),
    ) by {
        lemma_brk_starts(t, i);
        lemma_same_lines(n, t, i + brk(t, i));
    }
}

// --- Line by line ---------------------------------------------------------------------------------

/// The lines after a line of the kind `w` that ends at `i`, and where they end.
pub open spec fn fold_more(w: bool, n: int, t: Seq<u32>, i: int) -> (int, Seq<u32>)
    decreases t.len() - i,
{
    if brk(t, i) > 0 {
        match text_line(n, t, i + brk(t, i)) {
            Some((c, s, j)) => if i < j <= t.len() {
                let v = is_s_white(t[s]);
                let m = fold_more(v, n, t, j);
                let b = if w || v {
                    lfs(1 + c)
                } else {
                    bend(c)
                };
                (m.0, b + t.subrange(s, j) + m.1)
            } else {
                (i, Seq::empty())
            },
            None => (i, Seq::empty()),
        }
    } else {
        (i, Seq::empty())
    }
}

/// The lines of text of a folded scalar.
pub open spec fn folded_lines(n: int, t: Seq<u32>, i: int) -> Read {
    match text_line(n, t, i) {
        Some((c, s, j)) => {
            let m = fold_more(is_s_white(t[s]), n, t, j);
            Some((m.0, lfs(c) + t.subrange(s, j) + m.1))
        },
        None => None,
    }
}

proof fn lemma_more_step(nx: spec_fn(int) -> Read, t: Seq<u32>, i: int)
    ensures
        nx(i) is Some && i < stop(nx(i)) <= t.len() ==> more(nx, t, i) == (
            more(nx, t, stop(nx(i))).0,
            said(nx(i)) + more(nx, t, stop(nx(i))).1,
        ),
        nx(i) is None ==> more(nx, t, i) == (i, Seq::<u32>::empty()),
{
}

/// The three pieces of a line and what follows it, put together in the two ways.
proof fn lemma_pieces(c: nat, x: Seq<u32>, a: Seq<u32>, b: Seq<u32>)
    ensures
        Seq::<u32>::empty() + (seq![0x0Au32] + (lfs(c) + x + a) + b) == lfs(1 + c) + x + (a + b),
        forall|y: Seq<u32>| #[trigger] (y + a) + b == y + (a + b),
{
    assert(Seq::<u32>::empty() + (seq![0x0Au32] + (lfs(c) + x + a) + b) =~= lfs(1 + c) + x + (a + b));
    assert forall|y: Seq<u32>| #[trigger] (y + a) + b == y + (a + b) by {
        assert((y + a) + b =~= y + (a + b));
    }
}

/// Reading lines of the same kind, then of the other, and so on, is reading line by line.
#[verifier::spinoff_prover]
proof fn lemma_fold_more(w: bool, n: int, t: Seq<u32>, i: int)
    requires
        outside(t, i),
        n >= 0,
    ensures
        ({
            let a = more(next_same(w, n, t), t, i);
            let b = more(next_diff(n, t), t, a.0);
            fold_more(w, n, t, i) == (b.0, a.1 + b.1)
        }),
    decreases t.len() - i,
{
    let nx = next_same(w, n, t);
    let nd = next_diff(n, t);
    let q = i + brk(t, i);
    assert(Seq::<u32>::empty() + Seq::<u32>::empty() =~= Seq::<u32>::empty());
    if brk(t, i) > 0 {
        lemma_brk_starts(t, i);
        lemma_text_line(n, t, q);
        if text_line(n, t, q) is Some {
            let (c, s, j) = text_line(n, t, q)->0;
            let v = is_s_white(t[s]);
            let x = t.subrange(s, j);
            lemma_fold_more(v, n, t, j);
            lemma_fold_step(w, n, t, i);
            let a2 = more(next_same(v, n, t), t, j);
            let b2 = more(nd, t, a2.0);
            lemma_pieces(c, x, a2.1, b2.1);
        } else {
            lemma_more_step(nx, t, i);
            lemma_more_step(nd, t, i);
        }
    } else {
        lemma_more_step(nx, t, i);
        lemma_more_step(nd, t, i);
    }
}

/// `more` twice, where there is a next line.
#[verifier::spinoff_prover]
proof fn lemma_fold_step(w: bool, n: int, t: Seq<u32>, i: int)
    requires
        outside(t, i),
        n >= 0,
        brk(t, i) > 0,
        text_line(n, t, i + brk(t, i)) is Some,
    ensures
        ({
            let (c, s, j) = text_line(n, t, i + brk(t, i))->0;
            let v = is_s_white(t[s]);
            let x = t.subrange(s, j);
            let a = more(next_same(w, n, t), t, i);
            let b = more(next_diff(n, t), t, a.0);
            let a2 = more(next_same(v, n, t), t, j);
            let b2 = more(next_diff(n, t), t, a2.0);
            if v == w {
                a == (a2.0, (if w {
                    lfs(1 + c)
                } else {
                    bend(c)
                }) + x + a2.1) && b == b2
            } else {
                a == (i, Seq::<u32>::empty()) && b == (
                    b2.0,
                    seq![0x0Au32] + (lfs(c) + x + a2.1) + b2.1,
                )
            }
        }),
{
    let q = i + brk(t, i);
    let nx = next_same(w, n, t);
    let nd = next_diff(n, t);
    lemma_brk_starts(t, i);
    lemma_text_line(n, t, q);
    lemma_same_lines(n, t, q);
    lemma_more_step(nx, t, i);
    lemma_more_step(nd, t, i);
}

pub proof fn lemma_folded_lines(n: int, t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
        starts_line(t, i) || i == t.len(),
        n >= 0,
    ensures
        folded_lines(n, t, i) is Some ==> outside(t, stop(folded_lines(n, t, i))),
{
    lemma_text_line(n, t, i);
    lemma_same_lines(n, t, i);
    if text_line(n, t, i) is Some {
        let (c, s, j) = text_line(n, t, i)->0;
        let w = is_s_white(t[s]);
        lemma_fold_more(w, n, t, j);
        lemma_next_diff(n, t);
        lemma_more(next_same_lines(n), next_diff(n, t), t, more(next_same(w, n, t), t, j).0);
    }
}

/// [181] `l-nb-diff-lines(n)`.
proof fn run_diff_lines(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        starts_line(t, i) || i == t.len(),
        n >= 0,
        text_line(n, t, i) is Some ==> at_break(t, k),
    ensures
        run(p_l_nb_diff_lines(n), t, i, k) == after(folded_lines(n, t, i), k),
{
    let a = p_l_nb_same_lines(n);
    let x = next_same_lines(n);
    let u = then(greedy(x), t, k);
    run_cat(a, greedy(x), t, i, k);
    lemma_next_diff(n, t);
    lemma_same_lines(n, t, i);
    if text_line(n, t, i) is Some {
        lemma_greedy_dead(x, t, k);
        run_same_lines(n, t, i, u);
        let (c, s, j) = text_line(n, t, i)->0;
        lemma_text_line(n, t, i);
        let w = is_s_white(t[s]);
        lemma_fold_more(w, n, t, j);
        let y = said(same_lines(n, t, i));
        let q = stop(same_lines(n, t, i));
        run_greedy(x, next_diff(n, t), t, q, pre(chars(y), k));
        let z = more(next_diff(n, t), t, q).1;
        assert(chars(y) + chars(z) =~= chars(said(folded_lines(n, t, i))));
    } else {
        run_same_lines(n, t, i, u);
    }
}

/// [182] `l-folded-content(n,t)`.
pub proof fn run_folded_content(n: int, c: Chomp, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        starts_line(t, i) || i == t.len(),
        n >= 0,
        absorbs_all(t, k),
    ensures
        run(p_l_folded_content(n, c), t, i, k) == after(
            with_end(folded_lines(n, t, i), n, c, t, i),
            k,
        ),
{
    let a = p_l_nb_diff_lines(n);
    let r = folded_lines(n, t, i);
    lemma_folded_lines(n, t, i);
    if r is Some {
        assert forall|l: K| at_break(t, l) implies #[trigger] run(a, t, i, l) == l(
            stop(r),
            chars(said(r)),
        ) by {
            run_diff_lines(n, t, i, l);
        }
    } else {
        assert forall|l: K| #[trigger] run(a, t, i, l) == none() by {
            run_diff_lines(n, t, i, l);
        }
    }
    run_content(a, r, n, c, t, i, k);
}

} // verus!
