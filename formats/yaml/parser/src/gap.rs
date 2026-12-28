//! Comments and the separation between tokens: [66] to [69] and [75] to [81].
//!
//! `s-l-comments` can end after any of the lines it reads, but what follows in the grammar either does not care
//! ([`absorbs`]) or can only start where the text does ([`refuses`]).

#[cfg(verus_only)]
use crate::blank::*;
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

pub open spec fn whites() -> spec_fn(u32) -> bool {
    |c: u32| is_s_white(c)
}

pub open spec fn nbs() -> spec_fn(u32) -> bool {
    |c: u32| is_nb_char(c)
}

/// The first position from `i` on that has no white space.
pub open spec fn wend(t: Seq<u32>, i: int) -> int {
    cend(whites(), t, i)
}

/// White space ends at `w`, and a comment can start there.
pub open spec fn hash_at(t: Seq<u32>, i: int, w: int) -> bool {
    w < t.len() && t[w] == 0x23 && (w > i || starts_line(t, i))
}

/// Where the line's white space and comment, if any, end.
pub open spec fn before_break(t: Seq<u32>, i: int) -> int {
    let w = wend(t, i);
    if hash_at(t, i, w) {
        cend(nbs(), t, w + 1)
    } else {
        w
    }
}

/// The line break at `q`, or the end of the text: [76] `b-comment`.
pub open spec fn comment_break(t: Seq<u32>, q: int) -> Option<int> {
    if q == t.len() {
        Some(q)
    } else if brk(t, q) > 0 {
        Some(q + brk(t, q))
    } else {
        None
    }
}

/// Where the rest of a line ends if it has only white space and a comment, with its line break.
pub open spec fn rest_of_line(t: Seq<u32>, i: int) -> Option<int> {
    comment_break(t, before_break(t, i))
}

/// The start of the first line from the line start `i` on that has more than white space and a comment.
pub open spec fn skip_lines(t: Seq<u32>, i: int) -> int
    decreases t.len() - i,
{
    match rest_of_line(t, i) {
        Some(q) => if 0 <= i < q <= t.len() {
            skip_lines(t, q)
        } else {
            i
        },
        None => i,
    }
}

/// Where `s-l-comments` ends at the latest.
pub open spec fn after_comments(t: Seq<u32>, i: int) -> Option<int> {
    if starts_line(t, i) {
        Some(skip_lines(t, i))
    } else {
        match rest_of_line(t, i) {
            Some(q) => Some(skip_lines(t, q)),
            None => None,
        }
    }
}

/// Whatever can follow a line with only a comment read as such can follow the next line too.
pub open spec fn absorbs(t: Seq<u32>, k: K) -> bool {
    forall|i: int|
        0 <= i <= t.len() && (starts_line(t, i) || i == t.len()) && #[trigger] rest_of_line(t, i)
            is Some ==> or(k(i, e()), k(rest_of_line(t, i)->0, e())) == k(rest_of_line(t, i)->0, e())
}

/// What follows does not care whether lines with only comments were read before it or not.
pub open spec fn ignores(t: Seq<u32>, k: K) -> bool {
    forall|i: int|
        0 <= i <= t.len() && (starts_line(t, i) || i == t.len()) && #[trigger] rest_of_line(t, i)
            is Some ==> k(i, e()) == k(rest_of_line(t, i)->0, e())
}

pub proof fn lemma_ignores(t: Seq<u32>, k: K)
    requires
        ignores(t, k),
    ensures
        absorbs(t, k),
{
}

pub proof fn lemma_skip_lines(t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
        starts_line(t, i) || i == t.len(),
    ensures
        i <= skip_lines(t, i) <= t.len(),
        starts_line(t, skip_lines(t, i)) || skip_lines(t, i) == t.len(),
        rest_of_line(t, skip_lines(t, i)) is None || skip_lines(t, i) == t.len(),
        forall|k: K| #[trigger] ignores(t, k) ==> k(skip_lines(t, i), e()) == k(i, e()),
    decreases t.len() - i,
{
    lemma_before_break(t, i);
    if rest_of_line(t, i) is Some && i < t.len() {
        lemma_skip_lines(t, rest_of_line(t, i)->0);
    }
}

/// What follows starts with a character that no blank or comment does.
pub open spec fn solid(t: Seq<u32>, j: int) -> bool {
    0 <= j < t.len() && is_ns_char(t[j]) && t[j] != 0x23
}

pub open spec fn refuses(t: Seq<u32>, k: K) -> bool {
    forall|j: int, o: Seq<Item>| !solid(t, j) ==> #[trigger] k(j, o) == none()
}

pub proof fn lemma_before_break(t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        i <= wend(t, i) <= before_break(t, i) <= t.len(),
        rest_of_line(t, i) is Some ==> before_break(t, i) <= rest_of_line(t, i)->0 <= t.len() && (
        rest_of_line(t, i)->0 < t.len() ==> starts_line(t, rest_of_line(t, i)->0)),
        rest_of_line(t, i) is Some && i < t.len() ==> i < rest_of_line(t, i)->0,
{
    let w = wend(t, i);
    lemma_cend(whites(), t, i);
    if hash_at(t, i, w) {
        lemma_cend(nbs(), t, w + 1);
    }
    let q = before_break(t, i);
    if brk(t, q) > 0 {
        lemma_brk_starts(t, q);
    }
}

// --- One line -------------------------------------------------------------------------------------

/// [66] `s-separate-in-line`, before something that is no white space.
pub proof fn run_separate_in_line(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        forall|j: int| i <= j < wend(t, i) ==> #[trigger] k(j, e()) == none(),
    ensures
        run(p_s_separate_in_line(), t, i, k) == when(
            wend(t, i) > i || starts_line(t, i),
            k(wend(t, i), e()),
        ),
{
    let c = whites();
    assert(p_s_separate_in_line() == g_alt(g_plus(skip(c)), start_of_line()));
    lemma_cend(c, t, i);
    run_alt(g_plus(skip(c)), start_of_line(), t, i, k);
    run_plus_skip(c, t, i, k);
    run_here(|t: Seq<u32>, i: int| starts_line(t, i), t, i, k);
}

/// [75] `c-nb-comment-text`, before a line break or the end.
pub proof fn run_comment_text(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        i < t.len() && t[i] == 0x23 ==> forall|j: int|
            i < j < cend(nbs(), t, i + 1) ==> #[trigger] k(j, e()) == none(),
    ensures
        run(p_c_nb_comment_text(), t, i, k) == when(
            i < t.len() && t[i] == 0x23,
            k(cend(nbs(), t, i + 1), e()),
        ),
{
    let a = g_star(skip(nbs()));
    assert(p_c_nb_comment_text() == g_cat(ch('#'), a));
    run_cat(ch('#'), a, t, i, k);
    run_ch('#', t, i, then(a, t, k));
    if i < t.len() && t[i] == 0x23 {
        lemma_cend(nbs(), t, i + 1);
        run_star_skip(nbs(), t, i + 1, k);
        assert(then(a, t, k)(i + 1, e()) == run(a, t, i + 1, pre(e(), k)));
    }
}

/// [76] `b-comment`.
pub proof fn run_b_comment(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_b_comment(), t, i, k) == match comment_break(t, i) {
            Some(q) => k(q, e()),
            None => none(),
        },
{
    run_alt(p_b_non_content(), g_end(), t, i, k);
    run_b_break(t, i, k);
    run_end(t, i, k);
}

/// `c-nb-comment-text? b-comment` at `w`.
pub proof fn run_opt_comment(t: Seq<u32>, w: int, k: K)
    requires
        0 <= w <= t.len(),
    ensures
        run(g_cat(g_opt(p_c_nb_comment_text()), p_b_comment()), t, w, k) == match comment_break(
            t,
            if w < t.len() && t[w] == 0x23 {
                cend(nbs(), t, w + 1)
            } else {
                w
            },
        ) {
            Some(q) => k(q, e()),
            None => none(),
        },
{
    let b = p_b_comment();
    let l = then(b, t, k);
    run_cat(g_opt(p_c_nb_comment_text()), b, t, w, k);
    run_opt(p_c_nb_comment_text(), t, w, l);
    assert forall|j: int| 0 <= j <= t.len() implies #[trigger] l(j, e()) == match comment_break(t, j) {
        Some(q) => k(q, e()),
        None => none(),
    } by {
        run_b_comment(t, j, k);
        assert(l(j, e()) == run(b, t, j, pre(e(), k)));
    }
    if w < t.len() && t[w] == 0x23 {
        lemma_cend(nbs(), t, w + 1);
        assert forall|j: int| w < j < cend(nbs(), t, w + 1) implies #[trigger] l(j, e()) == none() by {
            assert(is_nb_char(t[j]));
        }
    }
    run_comment_text(t, w, l);
}

/// [77] `s-b-comment`: the rest of a line that has no more than a comment.
pub proof fn run_s_b_comment(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_s_b_comment(), t, i, k) == match rest_of_line(t, i) {
            Some(q) => k(q, e()),
            None => none(),
        },
{
    let x = g_opt(p_c_nb_comment_text());
    let a = g_cat(p_s_separate_in_line(), x);
    let b = p_b_comment();
    let l = then(b, t, k);
    let w = wend(t, i);
    lemma_cend(whites(), t, i);
    run_cat(g_opt(a), b, t, i, k);
    run_opt(a, t, i, l);
    run_b_comment(t, i, k);
    assert(l(i, e()) == run(b, t, i, pre(e(), k)));
    run_cat(p_s_separate_in_line(), x, t, i, l);
    let m = then(x, t, l);
    assert forall|j: int| 0 <= j <= t.len() implies #[trigger] m(j, e()) == match comment_break(
        t,
        if j < t.len() && t[j] == 0x23 {
            cend(nbs(), t, j + 1)
        } else {
            j
        },
    ) {
        Some(q) => k(q, e()),
        None => none(),
    } by {
        assert(m(j, e()) == run(x, t, j, pre(e(), l)));
        run_cat(x, b, t, j, k);
        run_opt_comment(t, j, k);
    }
    assert forall|j: int| i <= j < w implies #[trigger] m(j, e()) == none() by {
        assert(is_s_white(t[j]));
    }
    run_separate_in_line(t, i, m);
    if i < w {
        assert(is_s_white(t[i]));
    }
}

/// [78] `l-comment`: the same, but it needs white space or the start of a line first.
pub proof fn run_l_comment(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_l_comment(), t, i, k) == match rest_of_line(t, i) {
            Some(q) => when(wend(t, i) > i || starts_line(t, i), k(q, e())),
            None => none(),
        },
{
    let x = g_opt(p_c_nb_comment_text());
    let b = p_b_comment();
    let w = wend(t, i);
    lemma_cend(whites(), t, i);
    let m = then(g_cat(x, b), t, k);
    run_cat(p_s_separate_in_line(), g_cat(x, b), t, i, k);
    assert forall|j: int| 0 <= j <= t.len() implies #[trigger] m(j, e()) == match comment_break(
        t,
        if j < t.len() && t[j] == 0x23 {
            cend(nbs(), t, j + 1)
        } else {
            j
        },
    ) {
        Some(q) => k(q, e()),
        None => none(),
    } by {
        assert(m(j, e()) == run(g_cat(x, b), t, j, pre(e(), k)));
        run_opt_comment(t, j, k);
    }
    assert forall|j: int| i <= j < w implies #[trigger] m(j, e()) == none() by {
        assert(is_s_white(t[j]));
    }
    run_separate_in_line(t, i, m);
}

// --- Many lines -----------------------------------------------------------------------------------

/// The start of any of the lines skipped adds nothing.
pub proof fn absorbed(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        starts_line(t, i) || i == t.len(),
        absorbs(t, k),
    ensures
        or(k(i, e()), k(skip_lines(t, i), e())) == k(skip_lines(t, i), e()),
    decreases t.len() - i,
{
    lemma_before_break(t, i);
    if rest_of_line(t, i) is Some && i < t.len() {
        let q = rest_of_line(t, i)->0;
        absorbed(t, q, k);
        or_assoc(k(i, e()), k(q, e()), k(skip_lines(t, q), e()));
    }
}

/// `l-comment*` at the start of a line.
pub proof fn run_star_l_comment(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        starts_line(t, i) || i == t.len(),
        absorbs(t, k),
    ensures
        run(g_star(p_l_comment()), t, i, k) == k(skip_lines(t, i), e()),
        i <= skip_lines(t, i) <= t.len(),
        starts_line(t, skip_lines(t, i)) || skip_lines(t, i) == t.len(),
    decreases t.len() - i,
{
    let a = p_l_comment();
    run_star(a, t, i, k);
    let l = again(a, t, i, k);
    run_l_comment(t, i, l);
    lemma_before_break(t, i);
    lemma_cend(whites(), t, i);
    match rest_of_line(t, i) {
        Some(q) => {
            if i < q {
                run_star_l_comment(t, q, k);
                absorbed(t, i, k);
                assert(l(q, e()) == run(g_star(a), t, q, pre(e(), k)));
            } else {
                assert(l(q, e()) == none());
            }
        },
        None => {},
    }
}

/// [79] `s-l-comments`.
pub proof fn run_s_l_comments(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        absorbs(t, k),
    ensures
        run(p_s_l_comments(), t, i, k) == match after_comments(t, i) {
            Some(p) => k(p, e()),
            None => none(),
        },
        after_comments(t, i) is Some ==> i <= after_comments(t, i)->0 <= t.len() && (starts_line(
            t,
            after_comments(t, i)->0,
        ) || after_comments(t, i)->0 == t.len()),
{
    let s = g_star(p_l_comment());
    let l = then(s, t, k);
    run_cat(g_alt(p_s_b_comment(), start_of_line()), s, t, i, k);
    run_alt(p_s_b_comment(), start_of_line(), t, i, l);
    run_s_b_comment(t, i, l);
    run_here(|t: Seq<u32>, i: int| starts_line(t, i), t, i, l);
    lemma_before_break(t, i);
    if starts_line(t, i) {
        run_star_l_comment(t, i, k);
        assert(l(i, e()) == run(s, t, i, pre(e(), k)));
    }
    if rest_of_line(t, i) is Some {
        let q = rest_of_line(t, i)->0;
        run_star_l_comment(t, q, k);
        assert(l(q, e()) == run(s, t, q, pre(e(), k)));
        if starts_line(t, i) && i == q {
            assert(skip_lines(t, i) == i);
        }
    }
}

/// [69] `s-flow-line-prefix(n)`, before something that is no white space.
pub proof fn run_flow_line_prefix(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        starts_line(t, i) || i == t.len(),
        forall|j: int| i <= j < wend(t, i) ==> #[trigger] k(j, e()) == none(),
    ensures
        run(p_s_flow_line_prefix(n), t, i, k) == when(0 <= n <= spaces(t, i), k(wend(t, i), e())),
{
    let x = p_s_separate_in_line();
    let l = then(g_opt(x), t, k);
    run_cat(p_s_indent(n), g_opt(x), t, i, k);
    run_s_indent(n, t, i, l);
    lemma_spaces(t, i);
    if 0 <= n <= spaces(t, i) {
        let m = i + n;
        assert(l(m, e()) == run(g_opt(x), t, m, pre(e(), k)));
        run_opt(x, t, m, k);
        lemma_wend_from(t, i, m);
        run_separate_in_line(t, m, k);
        lemma_cend(whites(), t, m);
    }
}

/// Past some of the white space, it still ends at the same place.
pub proof fn lemma_wend_from(t: Seq<u32>, i: int, m: int)
    requires
        0 <= i <= m <= t.len(),
        forall|k: int| i <= k < m ==> #[trigger] t[k] == 0x20,
    ensures
        wend(t, m) == wend(t, i),
    decreases m - i,
{
    if i < m {
        assert(t[i] == 0x20);
        lemma_wend_from(t, i + 1, m);
    }
}

/// Where [81] `s-separate-lines(n)` ends, before something that no blank or comment starts with.
pub open spec fn separated(n: int, t: Seq<u32>, i: int) -> Option<int> {
    if rest_of_line(t, i) is None {
        if wend(t, i) > i || starts_line(t, i) {
            Some(wend(t, i))
        } else {
            None
        }
    } else {
        let p = after_comments(t, i)->0;
        if spaces(t, p) >= n {
            Some(wend(t, p))
        } else {
            None
        }
    }
}

/// A line with only a comment has nothing solid after its white space.
pub proof fn lemma_line_solid(t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        rest_of_line(t, i) is Some ==> !solid(t, wend(t, i)),
{
    lemma_cend(whites(), t, i);
}

/// `s-flow-line-prefix(n)` and then something solid.
proof fn lemma_prefix_solid(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        starts_line(t, i) || i == t.len(),
        refuses(t, k),
        n >= 0,
    ensures
        then(p_s_flow_line_prefix(n), t, k)(i, e()) == when(spaces(t, i) >= n, k(wend(t, i), e())),
{
    lemma_cend(whites(), t, i);
    assert forall|j: int| i <= j < wend(t, i) implies #[trigger] k(j, e()) == none() by {
        assert(is_s_white(t[j]));
    }
    run_flow_line_prefix(n, t, i, k);
    assert(then(p_s_flow_line_prefix(n), t, k)(i, e()) == run(
        p_s_flow_line_prefix(n),
        t,
        i,
        pre(e(), k),
    ));
}

/// [81] `s-separate-lines(n)`.
pub proof fn run_separate_lines(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        refuses(t, k),
        n >= 0,
    ensures
        run(p_s_separate_lines(n), t, i, k) == match separated(n, t, i) {
            Some(j) => k(j, e()),
            None => none(),
        },
{
    let f = p_s_flow_line_prefix(n);
    let l = then(f, t, k);
    run_alt(g_cat(p_s_l_comments(), f), p_s_separate_in_line(), t, i, k);
    run_cat(p_s_l_comments(), f, t, i, k);
    lemma_cend(whites(), t, i);
    assert forall|j: int| i <= j < wend(t, i) implies #[trigger] k(j, e()) == none() by {
        assert(is_s_white(t[j]));
    }
    run_separate_in_line(t, i, k);
    lemma_line_solid(t, i);
    assert(absorbs(t, l)) by {
        assert forall|m: int|
            0 <= m <= t.len() && (starts_line(t, m) || m == t.len()) && #[trigger] rest_of_line(t, m)
                is Some implies or(l(m, e()), l(rest_of_line(t, m)->0, e())) == l(
            rest_of_line(t, m)->0,
            e(),
        ) by {
            lemma_prefix_solid(n, t, m, k);
            lemma_line_solid(t, m);
        }
    }
    run_s_l_comments(t, i, l);
    if after_comments(t, i) is Some {
        lemma_prefix_solid(n, t, after_comments(t, i)->0, k);
    }
}

} // verus!
