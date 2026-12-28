//! Empty lines and the folding of line breaks: [70] to [74].

#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::gap::*;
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

/// `n` line feeds.
pub open spec fn lfs(n: nat) -> Seq<u32> {
    Seq::new(n, |i: int| 0x0Au32)
}

/// What follows starts with no white space and no line break.
pub open spec fn tight(t: Seq<u32>, k: K) -> bool {
    forall|j: int, o: Seq<Item>|
        !(0 <= j < t.len()) || is_s_white(t[j]) || is_b_char(t[j]) ==> #[trigger] k(j, o) == none()
}

/// The end of the line at `p` if it is empty, [70], in a scalar at the indentation `n`: `flow` is whether it
/// is in the context `FLOW-IN`, and not `BLOCK-IN`.
pub open spec fn empty_line(flow: bool, n: int, t: Seq<u32>, p: int) -> Option<int> {
    let q = p + spaces(t, p);
    let w = if flow && spaces(t, p) >= n {
        wend(t, p)
    } else {
        q
    };
    if brk(t, w) > 0 && (flow || spaces(t, p) <= n) {
        Some(w + brk(t, w))
    } else {
        None
    }
}

/// How many empty lines there are from `p` on.
pub open spec fn empties(flow: bool, n: int, t: Seq<u32>, p: int) -> nat
    decreases t.len() - p,
{
    match empty_line(flow, n, t, p) {
        Some(q) => if 0 <= p < q <= t.len() {
            1 + empties(flow, n, t, q)
        } else {
            0
        },
        None => 0,
    }
}

/// Where they end.
pub open spec fn after_empties(flow: bool, n: int, t: Seq<u32>, p: int) -> int
    decreases t.len() - p,
{
    match empty_line(flow, n, t, p) {
        Some(q) => if 0 <= p < q <= t.len() {
            after_empties(flow, n, t, q)
        } else {
            p
        },
        None => p,
    }
}

pub open spec fn line_ctx(flow: bool) -> Ctx {
    if flow {
        Ctx::FlowIn
    } else {
        Ctx::BlockIn
    }
}

pub proof fn lemma_empty_line(flow: bool, n: int, t: Seq<u32>, p: int)
    requires
        0 <= p <= t.len(),
    ensures
        empty_line(flow, n, t, p) is Some ==> p < empty_line(flow, n, t, p)->0 <= t.len() && starts_line(
            t,
            empty_line(flow, n, t, p)->0,
        ),
{
    lemma_spaces(t, p);
    lemma_cend(whites(), t, p);
    let w = if flow && spaces(t, p) >= n {
        wend(t, p)
    } else {
        p + spaces(t, p)
    };
    if brk(t, w) > 0 {
        lemma_brk_starts(t, w);
    }
}

pub proof fn lemma_after_empties(flow: bool, n: int, t: Seq<u32>, p: int)
    requires
        0 <= p <= t.len(),
        starts_line(t, p) || p == t.len(),
    ensures
        p <= after_empties(flow, n, t, p) <= t.len(),
        starts_line(t, after_empties(flow, n, t, p)) || after_empties(flow, n, t, p) == t.len(),
        empty_line(flow, n, t, after_empties(flow, n, t, p)) is None,
        empties(flow, n, t, p) <= after_empties(flow, n, t, p) - p,
        empties(flow, n, t, p) == 0 ==> after_empties(flow, n, t, p) == p,
        empties(flow, n, t, p) > 0 ==> empty_line(flow, n, t, p) is Some,
    decreases t.len() - p,
{
    lemma_empty_line(flow, n, t, p);
    if empty_line(flow, n, t, p) is Some {
        lemma_after_empties(flow, n, t, empty_line(flow, n, t, p)->0);
    }
}

/// [70] `l-empty`.
pub proof fn run_l_empty(flow: bool, n: int, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        starts_line(t, p) || p == t.len(),
        n >= 0,
    ensures
        run(p_l_empty(n, line_ctx(flow)), t, p, k) == match empty_line(flow, n, t, p) {
            Some(q) => k(q, seq![Item::Char(0x0A)]),
            None => none(),
        },
{
    let c = line_ctx(flow);
    let b = p_b_as_line_feed();
    let l = then(b, t, k);
    let s = spaces(t, p);
    run_cat(g_alt(p_s_line_prefix(n, c), p_s_indent_less_than(n)), b, t, p, k);
    run_alt(p_s_line_prefix(n, c), p_s_indent_less_than(n), t, p, l);
    lemma_spaces(t, p);
    lemma_cend(whites(), t, p);
    lemma_wend_from(t, p, p + s);
    lemma_cend(whites(), t, p + s);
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
    if flow {
        assert forall|j: int| p <= j < wend(t, p) implies #[trigger] l(j, e()) == none() by {
            assert(is_s_white(t[j]));
        }
        run_flow_line_prefix(n, t, p, l);
    } else {
        run_s_indent(n, t, p, l);
    }
}

/// `l-empty*`, before something that is no empty line.
pub proof fn run_empties(flow: bool, n: int, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        starts_line(t, p) || p == t.len(),
        n >= 0,
        forall|q: int, o: Seq<Item>|
            0 <= q <= t.len() && empty_line(flow, n, t, q) is Some ==> #[trigger] k(q, o) == none(),
    ensures
        run(g_star(p_l_empty(n, line_ctx(flow))), t, p, k) == k(
            after_empties(flow, n, t, p),
            chars(lfs(empties(flow, n, t, p))),
        ),
    decreases t.len() - p,
{
    let a = p_l_empty(n, line_ctx(flow));
    let one = seq![Item::Char(0x0A)];
    run_star(a, t, p, k);
    run_l_empty(flow, n, t, p, again(a, t, p, k));
    lemma_empty_line(flow, n, t, p);
    match empty_line(flow, n, t, p) {
        Some(q) => {
            run_empties(flow, n, t, q, pre(one, k));
            assert(again(a, t, p, k)(q, one) == run(g_star(a), t, q, pre(one, k)));
            let m = empties(flow, n, t, q);
            assert(one + chars(lfs(m)) =~= chars(lfs(m + 1)));
        },
        None => {
            assert(chars(lfs(0)) =~= e());
        },
    }
}

/// Where [74] `s-flow-folded(n)` ends, and what it stands for.
pub open spec fn folded(n: int, t: Seq<u32>, i: int) -> Option<(int, Seq<u32>)> {
    let w = wend(t, i);
    let q = w + brk(t, w);
    let p = after_empties(true, n, t, q);
    if brk(t, w) > 0 && spaces(t, p) >= n {
        Some(
            (
                wend(t, p),
                if empties(true, n, t, q) == 0 {
                    seq![0x20u32]
                } else {
                    lfs(empties(true, n, t, q))
                },
            ),
        )
    } else {
        None
    }
}

/// `s-flow-line-prefix(n)`, before something tight.
pub proof fn run_prefix_tight(n: int, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        starts_line(t, p) || p == t.len(),
        n >= 0,
        tight(t, k),
    ensures
        run(p_s_flow_line_prefix(n), t, p, k) == when(spaces(t, p) >= n, k(wend(t, p), e())),
        empty_line(true, n, t, p) is Some ==> run(p_s_flow_line_prefix(n), t, p, k) == none(),
{
    lemma_cend(whites(), t, p);
    assert forall|j: int| p <= j < wend(t, p) implies #[trigger] k(j, e()) == none() by {
        assert(is_s_white(t[j]));
    }
    run_flow_line_prefix(n, t, p, k);
}

pub proof fn lemma_tight_pre(t: Seq<u32>, k: K, o: Seq<Item>)
    requires
        tight(t, k),
    ensures
        tight(t, pre(o, k)),
{
}

/// `l-empty* s-flow-line-prefix(n)`, before something tight.
pub proof fn run_empties_prefix(n: int, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        starts_line(t, p) || p == t.len(),
        n >= 0,
        tight(t, k),
    ensures
        run(g_cat(g_star(p_l_empty(n, Ctx::FlowIn)), p_s_flow_line_prefix(n)), t, p, k) == when(
            spaces(t, after_empties(true, n, t, p)) >= n,
            k(wend(t, after_empties(true, n, t, p)), chars(lfs(empties(true, n, t, p)))),
        ),
{
    let f = p_s_flow_line_prefix(n);
    let l = then(f, t, k);
    run_cat(g_star(p_l_empty(n, Ctx::FlowIn)), f, t, p, k);
    lemma_prefix_after(n, t, k);
    run_empties(true, n, t, p, l);
    lemma_after_empties(true, n, t, p);
    let o = chars(lfs(empties(true, n, t, p)));
    lemma_tight_pre(t, k, o);
    run_prefix_tight(n, t, after_empties(true, n, t, p), pre(o, k));
    assert(o + e() =~= o);
}

/// After an empty line, or at one, the prefix does not match before something tight.
proof fn lemma_prefix_after(n: int, t: Seq<u32>, k: K)
    requires
        n >= 0,
        tight(t, k),
    ensures
        forall|q: int, o: Seq<Item>|
            0 <= q <= t.len() && empty_line(true, n, t, q) is Some ==> #[trigger] then(
                p_s_flow_line_prefix(n),
                t,
                k,
            )(q, o) == none(),
{
    assert forall|q: int, o: Seq<Item>|
        0 <= q <= t.len() && empty_line(true, n, t, q) is Some implies #[trigger] then(
        p_s_flow_line_prefix(n),
        t,
        k,
    )(q, o) == none() by {
        lemma_tight_pre(t, k, o);
        run_prefix_any(n, t, q, pre(o, k));
    }
}

/// `run_prefix_tight` at an empty line, wherever that is.
proof fn run_prefix_any(n: int, t: Seq<u32>, q: int, k: K)
    requires
        0 <= q <= t.len(),
        n >= 0,
        tight(t, k),
        empty_line(true, n, t, q) is Some,
    ensures
        run(p_s_flow_line_prefix(n), t, q, k) == none(),
{
    let x = p_s_separate_in_line();
    let l = then(g_opt(x), t, k);
    run_cat(p_s_indent(n), g_opt(x), t, q, k);
    run_s_indent(n, t, q, l);
    lemma_spaces(t, q);
    if n <= spaces(t, q) {
        let m = q + n;
        assert(l(m, e()) == run(g_opt(x), t, m, pre(e(), k)));
        run_opt(x, t, m, k);
        lemma_wend_from(t, q, m);
        lemma_cend(whites(), t, m);
        assert forall|j: int| m <= j < wend(t, m) implies #[trigger] k(j, e()) == none() by {
            assert(is_s_white(t[j]));
        }
        run_separate_in_line(t, m, k);
        if m < wend(t, m) {
            assert(is_s_white(t[m]));
        }
    }
}

/// [74] `s-flow-folded(n)`, before something tight.
pub proof fn run_folded(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        tight(t, k),
    ensures
        run(p_s_flow_folded(n), t, i, k) == match folded(n, t, i) {
            Some((j, x)) => k(j, chars(x)),
            None => none(),
        },
{
    let f = p_s_flow_line_prefix(n);
    let a = p_l_empty(n, Ctx::FlowIn);
    let b = p_b_l_folded(n, Ctx::FlowIn);
    let w = wend(t, i);
    lemma_cend(whites(), t, i);
    let l = then(g_cat(b, f), t, k);
    run_cat(g_opt(p_s_separate_in_line()), g_cat(b, f), t, i, k);
    run_opt(p_s_separate_in_line(), t, i, l);
    assert forall|j: int| 0 <= j <= t.len() implies #[trigger] l(j, e()) == (if brk(t, j) > 0 {
        let q = j + brk(t, j);
        let m = after_empties(true, n, t, q);
        let c = empties(true, n, t, q);
        when(
            spaces(t, m) >= n,
            k(
                wend(t, m),
                chars(
                    if c == 0 {
                        seq![0x20u32]
                    } else {
                        lfs(c)
                    },
                ),
            ),
        )
    } else {
        none()
    }) by {
        assert(l(j, e()) == run(g_cat(b, f), t, j, pre(e(), k)));
        run_b_folded(n, t, j, k);
    }
    assert forall|j: int| i <= j < w implies #[trigger] l(j, e()) == none() by {
        assert(is_s_white(t[j]));
    }
    run_separate_in_line(t, i, l);
}

/// `b-l-folded(n,FLOW-IN) s-flow-line-prefix(n)`.
proof fn run_b_folded(n: int, t: Seq<u32>, j: int, k: K)
    requires
        0 <= j <= t.len(),
        n >= 0,
        tight(t, k),
    ensures
        run(g_cat(p_b_l_folded(n, Ctx::FlowIn), p_s_flow_line_prefix(n)), t, j, k) == (if brk(t, j) > 0 {
            let q = j + brk(t, j);
            let m = after_empties(true, n, t, q);
            let c = empties(true, n, t, q);
            when(
                spaces(t, m) >= n,
                k(
                    wend(t, m),
                    chars(
                        if c == 0 {
                            seq![0x20u32]
                        } else {
                            lfs(c)
                        },
                    ),
                ),
            )
        } else {
            none()
        }),
{
    let f = p_s_flow_line_prefix(n);
    let a = p_l_empty(n, Ctx::FlowIn);
    let b = p_b_l_folded(n, Ctx::FlowIn);
    let l = then(f, t, k);
    run_cat(b, f, t, j, k);
    run_alt(p_b_l_trimmed(n, Ctx::FlowIn), p_b_as_space(), t, j, l);
    run_break_as(0x20, t, j, l);
    run_cat(p_b_non_content(), g_plus(a), t, j, l);
    let m = then(g_plus(a), t, l);
    run_b_break(t, j, m);
    if brk(t, j) > 0 {
        lemma_brk_starts(t, j);
        let q = j + brk(t, j);
        let sp = seq![Item::Char(0x20)];
        assert(chars(seq![0x20u32]) =~= sp);
        assert(sp + e() =~= sp);
        lemma_tight_pre(t, k, sp);
        run_prefix_tight(n, t, q, pre(sp, k));
        assert(l(q, sp) == run(f, t, q, pre(sp, k)));
        assert(m(q, e()) == run(g_plus(a), t, q, pre(e(), l)));
        run_cat(a, g_star(a), t, q, l);
        run_l_empty(true, n, t, q, then(g_star(a), t, l));
        lemma_empty_line(true, n, t, q);
        lemma_after_empties(true, n, t, q);
        match empty_line(true, n, t, q) {
            Some(u) => {
                let one = seq![Item::Char(0x0A)];
                let g = pre(one, l);
                lemma_prefix_after(n, t, k);
                assert forall|v: int, o: Seq<Item>|
                    0 <= v <= t.len() && empty_line(true, n, t, v) is Some implies #[trigger] g(v, o)
                    == none() by {
                    assert(g(v, o) == l(v, one + o));
                }
                run_empties(true, n, t, u, g);
                let c = empties(true, n, t, u);
                let z = chars(lfs(c));
                assert(one + z =~= chars(lfs(c + 1)));
                let v = after_empties(true, n, t, u);
                lemma_after_empties(true, n, t, u);
                lemma_tight_pre(t, k, one + z);
                run_prefix_tight(n, t, v, pre(one + z, k));
                assert((one + z) + e() =~= one + z);
            },
            None => {},
        }
    }
}

} // verus!
