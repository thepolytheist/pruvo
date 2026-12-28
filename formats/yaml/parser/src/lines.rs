//! What block scalars share: the header, the content's indentation, the lines and the end ([162] to [172]).

#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::fold::*;
#[cfg(verus_only)]
use crate::gap::*;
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
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

// --- Whether a part matches -----------------------------------------------------------------------

/// Every reading.
pub open spec fn all() -> Goal {
    |out: Seq<Item>| true
}

pub open spec fn any() -> K {
    |j: int, o: Seq<Item>| all()
}

pub proof fn lemma_matches(a: P, t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        run(a, t, i, any()) == when(matches_from(a, t, i), all()),
{
    if matches_from(a, t, i) {
        let (j, o) = choose|j: int, o: Seq<Item>| i <= j <= t.len() && #[trigger] a(t, i, j, o);
        assert forall|out: Seq<Item>| #[trigger] run(a, t, i, any())(out) == all()(out) by {
            assert(any()(j, o)(out));
            run_has(a, t, i, any(), j, o, out);
        }
        assert(run(a, t, i, any()) =~= all());
    } else {
        run_none(a, t, i, any());
    }
}

/// `any`, but not inside a line.
pub open spec fn any_at_break(t: Seq<u32>) -> K {
    |j: int, o: Seq<Item>| when(!(0 <= j < t.len() && is_nb_char(t[j])), all())
}

/// If `a` matches up to the end of a line, it matches.
pub proof fn lemma_matches_line(a: P, t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
        run(a, t, i, any_at_break(t)) == all(),
    ensures
        matches_from(a, t, i),
{
    reveal(run);
    assert(all()(e()));
    assert(run(a, t, i, any_at_break(t))(e()));
}

/// `[ lookahead ≠ A ]`.
pub proof fn run_not_ahead(a: P, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(g_not_ahead(a), t, i, k) == when(!matches_from(a, t, i), k(i, e())),
{
    run_here(|t: Seq<u32>, i: int| !matches_from(a, t, i), t, i, k);
}

// --- What follows ---------------------------------------------------------------------------------

/// What follows does not start inside a line.
pub open spec fn at_break(t: Seq<u32>, k: K) -> bool {
    forall|j: int, o: Seq<Item>| 0 <= j < t.len() && is_nb_char(t[j]) ==> #[trigger] k(j, o) == none()
}

/// Whatever can follow a line with only a comment can follow the next line too, whatever was emitted.
pub open spec fn absorbs_all(t: Seq<u32>, k: K) -> bool {
    forall|i: int, o: Seq<Item>|
        0 <= i <= t.len() && (starts_line(t, i) || i == t.len()) && rest_of_line(t, i) is Some
            ==> or(#[trigger] k(i, o), k(rest_of_line(t, i)->0, o)) == k(rest_of_line(t, i)->0, o)
}

pub proof fn lemma_absorbs_pre(t: Seq<u32>, k: K, o: Seq<Item>)
    requires
        absorbs_all(t, k),
    ensures
        absorbs_all(t, pre(o, k)),
        absorbs(t, pre(o, k)),
{
    assert forall|i: int|
        0 <= i <= t.len() && (starts_line(t, i) || i == t.len()) && #[trigger] rest_of_line(t, i)
            is Some implies or(pre(o, k)(i, e()), pre(o, k)(rest_of_line(t, i)->0, e())) == pre(o, k)(
        rest_of_line(t, i)->0,
        e(),
    ) by {
        assert(or(k(i, o + e()), k(rest_of_line(t, i)->0, o + e())) == k(
            rest_of_line(t, i)->0,
            o + e(),
        ));
    }
}

// --- The header -----------------------------------------------------------------------------------

pub open spec fn chomp_at(t: Seq<u32>, i: int) -> Option<Chomp> {
    if !(0 <= i < t.len()) {
        None
    } else if t[i] == 0x2D {
        Some(Chomp::Strip)
    } else if t[i] == 0x2B {
        Some(Chomp::Keep)
    } else {
        None
    }
}

pub open spec fn width_at(t: Seq<u32>, i: int) -> Option<nat> {
    if 0 <= i < t.len() && 0x31 <= t[i] <= 0x39 {
        Some((t[i] - 0x30) as nat)
    } else {
        None
    }
}

/// What the header at `i` says, after the `|` or `>`, and where its indicators end.
pub open spec fn header(t: Seq<u32>, i: int) -> (nat, Chomp, int) {
    match (width_at(t, i), chomp_at(t, i)) {
        (Some(k), _) => match chomp_at(t, i + 1) {
            Some(c) => (k, c, i + 2),
            None => (k, Chomp::Clip, i + 1),
        },
        (None, Some(c)) => match width_at(t, i + 1) {
            Some(k) => (k, c, i + 2),
            None => (0, c, i + 1),
        },
        (None, None) => (0, Chomp::Clip, i),
    }
}

proof fn run_width(k: nat, t: Seq<u32>, i: int, l: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_c_indentation_indicator(k), t, i, l) == (if k == 0 {
            l(i, e())
        } else {
            when(width_at(t, i) == Some(k), l(i + 1, e()))
        }),
{
    if k == 0 {
        run_empty(t, i, l);
    } else {
        run_skip(|c: u32| 0x31 <= c <= 0x39 && c == 0x30 + k, t, i, l);
    }
}

proof fn run_chomp(c: Chomp, t: Seq<u32>, i: int, l: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_c_chomping_indicator(c), t, i, l) == (if c is Clip {
            l(i, e())
        } else {
            when(chomp_at(t, i) == Some(c), l(i + 1, e()))
        }),
{
    match c {
        Chomp::Strip => run_ch('-', t, i, l),
        Chomp::Keep => run_ch('+', t, i, l),
        Chomp::Clip => run_empty(t, i, l),
    }
}

/// [162] `c-b-block-header(t)`.
pub proof fn run_header(k: nat, c: Chomp, t: Seq<u32>, i: int, l: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_c_b_block_header(k, c), t, i, l) == ({
            let (k0, c0, j) = header(t, i);
            match rest_of_line(t, j) {
                Some(q) => when(k == k0 && c == c0, l(q, e())),
                None => none(),
            }
        }),
{
    let a = p_c_indentation_indicator(k);
    let b = p_c_chomping_indicator(c);
    let s = p_s_b_comment();
    let m = then(s, t, l);
    run_cat(g_alt(g_cat(a, b), g_cat(b, a)), s, t, i, l);
    run_alt(g_cat(a, b), g_cat(b, a), t, i, m);
    run_cat(a, b, t, i, m);
    run_cat(b, a, t, i, m);
    let mb = then(b, t, m);
    let ma = then(a, t, m);
    run_width(k, t, i, mb);
    run_chomp(c, t, i, ma);
    assert forall|j: int| 0 <= j <= t.len() implies #[trigger] m(j, e()) == match rest_of_line(t, j) {
        Some(q) => l(q, e()),
        None => none(),
    } by {
        assert(m(j, e()) == run(s, t, j, pre(e(), l)));
        run_s_b_comment(t, j, l);
    }
    assert forall|j: int|
        0 <= j <= t.len() && (width_at(t, j) is Some || chomp_at(t, j) is Some) implies #[trigger] m(j, e())
        == none() by {
        lemma_cend(whites(), t, j);
        assert(!is_s_white(t[j]));
        assert(wend(t, j) == j);
    }
    assert(mb(i, e()) == run(b, t, i, pre(e(), m)));
    assert(ma(i, e()) == run(a, t, i, pre(e(), m)));
    run_chomp(c, t, i, m);
    run_width(k, t, i, m);
    if i < t.len() {
        assert(mb(i + 1, e()) == run(b, t, i + 1, pre(e(), m)));
        assert(ma(i + 1, e()) == run(a, t, i + 1, pre(e(), m)));
        run_chomp(c, t, i + 1, m);
        run_width(k, t, i + 1, m);
    }
}

// --- The content's indentation --------------------------------------------------------------------

pub proof fn lemma_detected(t: Seq<u32>, i: int, n: int, most: int)
    ensures
        detected_indent(t, i, n, most) is Some ==> detected_indent(t, i, n, most)->0 >= n + 1,
    decreases t.len() - i,
{
    let s = spaces(t, i);
    let e = i + s;
    if i < 0 || i >= t.len() || e >= t.len() {
    } else if is_b_char(t[e]) {
        let next = if is_b_carriage_return(t[e]) && e + 1 < t.len() && is_b_line_feed(t[e + 1]) {
            e + 2
        } else {
            e + 1
        };
        lemma_detected(
            t,
            next,
            n,
            if s > most {
                s as int
            } else {
                most
            },
        );
    }
}

/// How a block scalar in a node at the indentation `n` starts, after the `|` or `>` before `i`: how it ends, where
/// its content starts, and at which indentation.
pub open spec fn scalar_start(n: int, t: Seq<u32>, i: int) -> Option<(Chomp, int, int)> {
    let (k, c, j) = header(t, i);
    match rest_of_line(t, j) {
        Some(q) => if k > 0 {
            Some((c, q, n + k))
        } else {
            match detected_indent(t, q, n, 0) {
                Some(w) => Some((c, q, w)),
                None => None,
            }
        },
        None => None,
    }
}

proof fn run_rest(content: spec_fn(int, Chomp) -> P, n: int, c: Chomp, t: Seq<u32>, i: int, l: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(block_scalar_rest(content, n, c), t, i, l) == match scalar_start(n, t, i) {
            Some((c0, q, w)) => when(c == c0, run(content(w, c), t, q, l)),
            None => none(),
        },
{
    let inner = |k: nat| |m: nat| g_cat(content_indent(k, n, m), content(n + m, c));
    let f = |k: nat|
        g_cat(
            p_c_b_block_header(k, c),
            g_some(|m: nat| g_cat(content_indent(k, n, m), content(n + m, c))),
        );
    let (k0, c0, j) = header(t, i);
    assert forall|k: nat| #[trigger]
        run(f(k), t, i, l) == match rest_of_line(t, j) {
            Some(q) => when(k == k0 && c == c0, run(g_some(inner(k)), t, q, l)),
            None => none(),
        } by {
        let g = g_some(inner(k));
        run_cat(p_c_b_block_header(k, c), g, t, i, l);
        run_header(k, c, t, i, then(g, t, l));
        if rest_of_line(t, j) is Some {
            assert(then(g, t, l)(rest_of_line(t, j)->0, e()) == run(
                g,
                t,
                rest_of_line(t, j)->0,
                pre(e(), l),
            ));
        }
    }
    run_some(f, t, i, l, k0);
    assert(i <= j <= t.len());
    lemma_before_break(t, j);
    if rest_of_line(t, j) is Some {
        let q = rest_of_line(t, j)->0;
        let g = inner(k0);
        let d = if k0 > 0 {
            Some(n + k0)
        } else {
            detected_indent(t, q, n, 0)
        };
        lemma_detected(t, q, n, 0);
        assert forall|m: nat| #[trigger] run(g(m), t, q, l) == when(
            d == Some(n + m),
            run(content(n + m, c), t, q, l),
        ) by {
            let r = content(n + m, c);
            run_cat(content_indent(k0, n, m), r, t, q, l);
            run_here(
                |t: Seq<u32>, i: int|
                    if k0 > 0 {
                        m == k0
                    } else {
                        detected_indent(t, i, n, 0) == Some(n + m)
                    },
                t,
                q,
                then(r, t, l),
            );
            assert(then(r, t, l)(q, e()) == run(r, t, q, pre(e(), l)));
        }
        match d {
            Some(w) => {
                let m = (w - n) as nat;
                run_some(g, t, q, l, m);
            },
            None => {
                run_some_none(g, t, q, l);
            },
        }
    }
}

/// What makes a scalar that is not plain of its characters.
pub open spec fn as_scalar(plain: bool) -> spec_fn(Seq<Item>, Item) -> bool {
    |o: Seq<Item>, x: Item|
        exists|c: Seq<u32>|
            o == #[trigger] chars(c) && x == Item::Node(
                Node::Scalar { props: no_props(), text: joined(c), plain },
            )
}

/// Everything after the `|` or `>`.
pub proof fn run_block_scalar(content: spec_fn(int, Chomp) -> P, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(block_scalar(content, n), t, i, k) == match scalar_start(n, t, i) {
            Some((c, q, w)) => run(content(w, c), t, q, wrapped(as_scalar(false), k)),
            None => none(),
        },
        scalar_start(n, t, i) is Some ==> {
            let (c, q, w) = scalar_start(n, t, i)->0;
            i <= q <= t.len() && (starts_line(t, q) || q == t.len()) && w >= n + 1
        },
{
    let w = as_scalar(false);
    let l = wrapped(w, k);
    let a = block_scalar_rest(content, n, Chomp::Strip);
    let b = block_scalar_rest(content, n, Chomp::Clip);
    let c = block_scalar_rest(content, n, Chomp::Keep);
    run_node(g_alt(a, g_alt(b, c)), w, t, i, k);
    run_alt(a, g_alt(b, c), t, i, l);
    run_alt(b, c, t, i, l);
    run_rest(content, n, Chomp::Strip, t, i, l);
    run_rest(content, n, Chomp::Clip, t, i, l);
    run_rest(content, n, Chomp::Keep, t, i, l);
    let (k0, c0, j) = header(t, i);
    assert(i <= j <= t.len());
    lemma_before_break(t, j);
    if rest_of_line(t, j) is Some {
        lemma_detected(t, rest_of_line(t, j)->0, n, 0);
        lemma_before_break(t, j);
        if rest_of_line(t, j)->0 < t.len() {
            assert(starts_line(t, rest_of_line(t, j)->0));
        }
    }
}

// --- A line of text -------------------------------------------------------------------------------

/// The empty lines from `p` on, and the line of text after them: how many there are, and where the text starts
/// and ends, after its indentation `n`.
pub open spec fn text_line(n: int, t: Seq<u32>, p: int) -> Option<(nat, int, int)> {
    let m = after_empties(false, n, t, p);
    let s = m + n;
    if spaces(t, m) >= n && s < t.len() && is_nb_char(t[s]) {
        Some((empties(false, n, t, p), s, cend(nbs(), t, s)))
    } else {
        None
    }
}

pub proof fn lemma_text_line(n: int, t: Seq<u32>, p: int)
    requires
        0 <= p <= t.len(),
        starts_line(t, p) || p == t.len(),
        n >= 0,
    ensures
        text_line(n, t, p) is Some ==> {
            let (c, s, j) = text_line(n, t, p)->0;
            p + c <= s < j <= t.len() && !(j < t.len() && is_nb_char(t[j]))
        },
{
    lemma_after_empties(false, n, t, p);
    let m = after_empties(false, n, t, p);
    lemma_spaces(t, m);
    if text_line(n, t, p) is Some {
        lemma_cend(nbs(), t, m + n);
        lemma_cend(nbs(), t, m + n + 1);
    }
}

/// `l-empty* s-indent(n) a`, where `a` does not match at a line break.
pub proof fn run_empties_indent(n: int, a: P, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        starts_line(t, p) || p == t.len(),
        n >= 0,
        forall|j: int, l: K| 0 <= j < t.len() && is_b_char(t[j]) ==> #[trigger] run(a, t, j, l) == none(),
    ensures
        run(g_cat(g_star(p_l_empty(n, Ctx::BlockIn)), g_cat(p_s_indent(n), a)), t, p, k) == ({
            let m = after_empties(false, n, t, p);
            when(
                spaces(t, m) >= n,
                run(a, t, m + n, pre(chars(lfs(empties(false, n, t, p))), k)),
            )
        }),
{
    let z = g_star(p_l_empty(n, Ctx::BlockIn));
    let b = g_cat(p_s_indent(n), a);
    let l = then(b, t, k);
    run_cat(z, b, t, p, k);
    assert forall|q: int, o: Seq<Item>| 0 <= q <= t.len() implies #[trigger] l(q, o) == when(
        spaces(t, q) >= n,
        run(a, t, q + n, pre(o, k)),
    ) by {
        let u = pre(o, k);
        run_cat(p_s_indent(n), a, t, q, u);
        run_s_indent(n, t, q, then(a, t, u));
        assert(then(a, t, u)(q + n, e()) == run(a, t, q + n, pre(e(), u)));
    }
    assert forall|q: int, o: Seq<Item>|
        0 <= q <= t.len() && empty_line(false, n, t, q) is Some implies #[trigger] l(q, o) == none() by {
        lemma_spaces(t, q);
        if spaces(t, q) >= n {
            assert(is_b_char(t[q + n]));
        }
    }
    run_empties(false, n, t, p, l);
    lemma_after_empties(false, n, t, p);
}

/// [171] `l-nb-literal-text(n)`.
pub proof fn run_text_line(n: int, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        starts_line(t, p) || p == t.len(),
        n >= 0,
        text_line(n, t, p) is Some ==> at_break(t, k),
    ensures
        run(p_l_nb_literal_text(n), t, p, k) == match text_line(n, t, p) {
            Some((c, s, j)) => k(j, chars(lfs(c) + t.subrange(s, j))),
            None => none(),
        },
{
    let a = g_plus(emit(nbs()));
    assert forall|j: int, l: K| 0 <= j < t.len() && is_b_char(t[j]) implies #[trigger] run(a, t, j, l)
        == none() by {
        run_cat(emit(nbs()), g_star(emit(nbs())), t, j, l);
        run_emits(nbs(), t, j, then(g_star(emit(nbs())), t, l));
    }
    run_empties_indent(n, a, t, p, k);
    let m = after_empties(false, n, t, p);
    lemma_after_empties(false, n, t, p);
    lemma_spaces(t, m);
    let o = chars(lfs(empties(false, n, t, p)));
    let s = m + n;
    if spaces(t, m) >= n {
        let u = pre(o, k);
        lemma_cend(nbs(), t, s);
        if text_line(n, t, p) is Some {
            let j = cend(nbs(), t, s);
            assert forall|v: int| s < v < j implies #[trigger] u(v, cs(t, s, v)) == none() by {
                assert(is_nb_char(t[v]));
            }
            run_plus_emit(nbs(), t, s, u);
            lemma_cend(nbs(), t, s + 1);
            assert(o + cs(t, s, j) =~= chars(lfs(empties(false, n, t, p)) + t.subrange(s, j)));
        } else {
            run_cat(emit(nbs()), g_star(emit(nbs())), t, s, u);
            run_emits(nbs(), t, s, then(g_star(emit(nbs())), t, u));
        }
    }
}

pub proof fn lemma_matches_text(n: int, t: Seq<u32>, p: int)
    requires
        0 <= p <= t.len(),
        starts_line(t, p) || p == t.len(),
        n >= 0,
    ensures
        matches_from(p_l_nb_literal_text(n), t, p) == text_line(n, t, p) is Some,
{
    let a = p_l_nb_literal_text(n);
    lemma_text_line(n, t, p);
    if text_line(n, t, p) is Some {
        run_text_line(n, t, p, any_at_break(t));
        lemma_matches_line(a, t, p);
    } else {
        run_text_line(n, t, p, any());
        lemma_matches(a, t, p);
        if matches_from(a, t, p) {
            assert(all()(e()));
            assert(none()(e()));
        }
    }
}

// --- The end --------------------------------------------------------------------------------------

/// [165] `b-chomped-last(t)`.
pub proof fn run_chomped_last(c: Chomp, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_b_chomped_last(c), t, i, k) == (if i == t.len() {
            k(i, e())
        } else {
            when(
                brk(t, i) > 0,
                k(
                    i + brk(t, i),
                    chars(
                        if c is Strip {
                            Seq::empty()
                        } else {
                            lfs(1)
                        },
                    ),
                ),
            )
        }),
{
    run_end(t, i, k);
    run_b_break(t, i, k);
    run_break_as(0x0A, t, i, k);
    run_alt(p_b_non_content(), g_end(), t, i, k);
    run_alt(p_b_as_line_feed(), g_end(), t, i, k);
    assert(chars(lfs(1)) =~= seq![Item::Char(0x0A)]);
    assert(chars(Seq::empty()) =~= e());
}

/// Where the comments after a block scalar at the indentation `n` end, if the first is less indented.
pub open spec fn trail_end(n: int, t: Seq<u32>, i: int) -> int {
    let s = i + spaces(t, i);
    if spaces(t, i) < n && s < t.len() && t[s] == 0x23 && rest_of_line(t, i) is Some {
        skip_lines(t, i)
    } else {
        i
    }
}

pub proof fn lemma_trail_end(n: int, t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
        starts_line(t, i) || i == t.len(),
    ensures
        i <= trail_end(n, t, i) <= t.len(),
        starts_line(t, trail_end(n, t, i)) || trail_end(n, t, i) == t.len(),
{
    lemma_skip_lines(t, i);
}

/// `l-trail-comments(n)?`, [169].
proof fn run_trail_comments(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        starts_line(t, i) || i == t.len(),
        absorbs(t, k),
    ensures
        run(g_opt(p_l_trail_comments(n)), t, i, k) == k(trail_end(n, t, i), e()),
{
    let z = g_star(p_l_comment());
    let y = g_cat(p_b_comment(), z);
    let x = g_cat(p_c_nb_comment_text(), y);
    let l = then(x, t, k);
    let s = i + spaces(t, i);
    run_opt(p_l_trail_comments(n), t, i, k);
    lemma_spaces(t, i);
    run_cat(p_s_indent_less_than(n), x, t, i, k);
    assert forall|j: int| 0 <= j <= t.len() && !(j < t.len() && t[j] == 0x23) implies #[trigger] l(j, e())
        == none() by {
        run_cat(p_c_nb_comment_text(), y, t, j, k);
        run_comment_text(t, j, then(y, t, k));
    }
    assert forall|j: int| i <= j < i + spaces(t, i) implies #[trigger] l(j, e()) == none() by {
        assert(t[j] == 0x20);
    }
    run_s_indent_less_than(n, t, i, l);
    if s < t.len() && t[s] == 0x23 {
        let h = then(y, t, k);
        assert(l(s, e()) == run(x, t, s, pre(e(), k)));
        run_cat(p_c_nb_comment_text(), y, t, s, k);
        let q = cend(nbs(), t, s + 1);
        lemma_cend(nbs(), t, s + 1);
        assert forall|j: int| 0 <= j <= t.len() implies #[trigger] h(j, e()) == match comment_break(t, j) {
            Some(v) => run(z, t, v, k),
            None => none(),
        } by {
            assert(h(j, e()) == run(y, t, j, pre(e(), k)));
            run_cat(p_b_comment(), z, t, j, k);
            run_b_comment(t, j, then(z, t, k));
            if comment_break(t, j) is Some {
                let v = comment_break(t, j)->0;
                assert(then(z, t, k)(v, e()) == run(z, t, v, pre(e(), k)));
            }
        }
        assert forall|j: int| s < j < q implies #[trigger] h(j, e()) == none() by {
            assert(is_nb_char(t[j]));
        }
        run_comment_text(t, s, h);
        lemma_wend_from(t, i, s);
        lemma_cend(whites(), t, s);
        assert(wend(t, s) == s);
        assert(before_break(t, i) == q);
        lemma_before_break(t, i);
        if comment_break(t, q) is Some {
            let v = comment_break(t, q)->0;
            run_star_l_comment(t, v, k);
            absorbed(t, i, k);
        }
    }
}

/// [167] `l-strip-empty(n)`.
proof fn run_strip_empty(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        starts_line(t, i) || i == t.len(),
        n >= 0,
        absorbs(t, k),
    ensures
        run(p_l_strip_empty(n), t, i, k) == k(trail_end(n, t, after_empties(false, n, t, i)), e()),
{
    let a = g_cat(p_s_indent_less_or_equal(n), p_b_non_content());
    let z = g_opt(p_l_trail_comments(n));
    run_cat(g_star(a), z, t, i, k);
    run_strip_star(n, t, i, k);
}

/// The end of the comments absorbs any earlier place.
proof fn lemma_trail_absorbs(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        starts_line(t, i) || i == t.len(),
        absorbs(t, k),
    ensures
        ({
            let m = trail_end(n, t, after_empties(false, n, t, i));
            or(k(i, e()), k(m, e())) == k(m, e())
        }),
    decreases t.len() - i,
{
    lemma_empty_line(false, n, t, i);
    if empty_line(false, n, t, i) is Some {
        let q = empty_line(false, n, t, i)->0;
        let m = trail_end(n, t, after_empties(false, n, t, i));
        lemma_trail_absorbs(n, t, q, k);
        lemma_empty_rest(n, t, i);
        or_assoc(k(i, e()), k(q, e()), k(m, e()));
    } else {
        absorbed(t, i, k);
    }
}

/// An empty line is one with only a comment too.
proof fn lemma_empty_rest(n: int, t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
        empty_line(false, n, t, i) is Some,
    ensures
        rest_of_line(t, i) == empty_line(false, n, t, i),
{
    let s = i + spaces(t, i);
    lemma_spaces(t, i);
    lemma_wend_from(t, i, s);
    lemma_cend(whites(), t, s);
    assert(wend(t, s) == s);
}

proof fn run_strip_star(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        starts_line(t, i) || i == t.len(),
        n >= 0,
        absorbs(t, k),
    ensures
        run(
            g_star(g_cat(p_s_indent_less_or_equal(n), p_b_non_content())),
            t,
            i,
            then(g_opt(p_l_trail_comments(n)), t, k),
        ) == k(trail_end(n, t, after_empties(false, n, t, i)), e()),
    decreases t.len() - i,
{
    let a = g_cat(p_s_indent_less_or_equal(n), p_b_non_content());
    let z = g_opt(p_l_trail_comments(n));
    let l = then(z, t, k);
    run_star(a, t, i, l);
    assert(l(i, e()) == run(z, t, i, pre(e(), k)));
    run_trail_comments(n, t, i, k);
    let g = again(a, t, i, l);
    let b = p_b_non_content();
    let h = then(b, t, g);
    run_cat(p_s_indent_less_or_equal(n), b, t, i, g);
    assert forall|j: int| 0 <= j <= t.len() implies #[trigger] h(j, e()) == when(
        brk(t, j) > 0,
        g(j + brk(t, j), e()),
    ) by {
        assert(h(j, e()) == run(b, t, j, pre(e(), g)));
        run_b_break(t, j, g);
    }
    let s = i + spaces(t, i);
    lemma_spaces(t, i);
    assert forall|j: int| i <= j < i + spaces(t, i) implies #[trigger] h(j, e()) == none() by {
        assert(t[j] == 0x20);
    }
    run_s_indent_less_or_equal(n, t, i, h);
    lemma_empty_line(false, n, t, i);
    if empty_line(false, n, t, i) is Some {
        let q = s + brk(t, s);
        run_strip_star(n, t, q, k);
        assert(g(q, e()) == run(g_star(a), t, q, pre(e(), l)));
        assert(trail_end(n, t, i) == i);
        lemma_trail_absorbs(n, t, i, k);
    }
}

/// Whether [70] `l-empty(n,BLOCK-IN)` matches.
proof fn lemma_matches_empty(n: int, t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
        starts_line(t, i) || i == t.len(),
        n >= 0,
    ensures
        matches_from(p_l_empty(n, Ctx::BlockIn), t, i) == empty_line(false, n, t, i) is Some,
{
    lemma_matches(p_l_empty(n, Ctx::BlockIn), t, i);
    run_l_empty(false, n, t, i, any());
    assert(all()(e()) && !none()(e()));
}

/// [166] `l-chomped-empty(n,t)`.
pub proof fn run_chomped_empty(n: int, c: Chomp, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        starts_line(t, i) || i == t.len(),
        n >= 0,
        absorbs_all(t, k),
    ensures
        run(p_l_chomped_empty(n, c), t, i, k) == k(
            trail_end(n, t, after_empties(false, n, t, i)),
            chars(
                if c is Keep {
                    lfs(empties(false, n, t, i))
                } else {
                    Seq::empty()
                },
            ),
        ),
{
    lemma_absorbs_pre(t, k, e());
    if c is Keep {
        let a = p_l_empty(n, Ctx::BlockIn);
        let z = g_opt(p_l_trail_comments(n));
        let x = g_cat(g_not_ahead(a), z);
        let l = then(x, t, k);
        run_cat(g_star(a), x, t, i, k);
        assert forall|q: int, o: Seq<Item>|
            0 <= q <= t.len() && empty_line(false, n, t, q) is Some implies #[trigger] l(q, o) == none() by {
            run_cat(g_not_ahead(a), z, t, q, pre(o, k));
            run_not_ahead(a, t, q, then(z, t, pre(o, k)));
            assert(matches_from(a, t, q)) by {
                lemma_matches(a, t, q);
                run_l_empty_any(n, t, q, any());
                assert(all()(e()) && !none()(e()));
            }
        }
        run_empties(false, n, t, i, l);
        lemma_after_empties(false, n, t, i);
        let m = after_empties(false, n, t, i);
        let o = chars(lfs(empties(false, n, t, i)));
        let u = pre(o, k);
        lemma_absorbs_pre(t, k, o);
        run_cat(g_not_ahead(a), z, t, m, u);
        run_not_ahead(a, t, m, then(z, t, u));
        lemma_matches_empty(n, t, m);
        assert(then(z, t, u)(m, e()) == run(z, t, m, pre(e(), u)));
        run_trail_comments(n, t, m, u);
        assert(o + e() =~= o);
    } else {
        run_strip_empty(n, t, i, k);
        assert(chars(Seq::empty()) =~= e());
    }
}

/// `run_l_empty` for `BLOCK-IN`, which does not ask that a line starts there.
proof fn run_l_empty_any(n: int, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        n >= 0,
    ensures
        run(p_l_empty(n, Ctx::BlockIn), t, p, k) == match empty_line(false, n, t, p) {
            Some(q) => k(q, seq![Item::Char(0x0A)]),
            None => none(),
        },
{
    let c = Ctx::BlockIn;
    let b = p_b_as_line_feed();
    let l = then(b, t, k);
    let s = spaces(t, p);
    run_cat(g_alt(p_s_line_prefix(n, c), p_s_indent_less_than(n)), b, t, p, k);
    run_alt(p_s_line_prefix(n, c), p_s_indent_less_than(n), t, p, l);
    lemma_spaces(t, p);
    assert forall|j: int| 0 <= j <= t.len() implies #[trigger] l(j, e()) == when(
        brk(t, j) > 0,
        k(j + brk(t, j), seq![Item::Char(0x0A)]),
    ) by {
        assert(l(j, e()) == run(b, t, j, pre(e(), k)));
        run_break_as(0x0A, t, j, k);
    }
    assert forall|j: int| p <= j < p + s implies #[trigger] l(j, e()) == none() by {
        assert(t[j] == 0x20);
    }
    run_s_indent_less_than(n, t, p, l);
    run_s_indent(n, t, p, l);
}

/// The end of a block scalar's text, at the end of a line.
pub open spec fn scalar_end(n: int, c: Chomp, t: Seq<u32>, i: int) -> Option<(int, Seq<u32>)> {
    if i == t.len() || brk(t, i) > 0 {
        let q = i + brk(t, i);
        let last = if i == t.len() || c is Strip {
            Seq::empty()
        } else {
            lfs(1)
        };
        Some((trail_end(n, t, after_empties(false, n, t, q)), last + kept(n, c, t, q)))
    } else {
        None
    }
}

/// The line breaks of the empty lines after the text, if they are kept.
pub open spec fn kept(n: int, c: Chomp, t: Seq<u32>, q: int) -> Seq<u32> {
    if c is Keep {
        lfs(empties(false, n, t, q))
    } else {
        Seq::empty()
    }
}

/// `b-chomped-last(t)`, then `l-chomped-empty(n,t)`.
pub proof fn run_scalar_end(n: int, c: Chomp, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        absorbs_all(t, k),
    ensures
        run(p_b_chomped_last(c), t, i, then(p_l_chomped_empty(n, c), t, k)) == match scalar_end(n, c, t, i) {
            Some((j, x)) => k(j, chars(x)),
            None => none(),
        },
{
    let l = then(p_l_chomped_empty(n, c), t, k);
    run_chomped_last(c, t, i, l);
    if i == t.len() || brk(t, i) > 0 {
        if brk(t, i) > 0 {
            lemma_brk_starts(t, i);
        }
        let q = i + brk(t, i);
        let last = if i == t.len() || c is Strip {
            Seq::empty()
        } else {
            lfs(1)
        };
        let o = chars(last);
        assert(i == t.len() ==> o =~= e());
        lemma_absorbs_pre(t, k, o);
        run_chomped_empty(n, c, t, q, pre(o, k));
        let z = kept(n, c, t, q);
        assert(o + chars(z) =~= chars(last + z));
    }
}

} // verus!
