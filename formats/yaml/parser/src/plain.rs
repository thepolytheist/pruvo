//! Plain scalars: [126] to [135].

#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::fold::*;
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
use pruvo_yaml_spec::flow::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

/// A character that a plain scalar can have, `inner` in a flow collection: `ns-plain-safe(c)`.
pub open spec fn safe(inner: bool, x: u32) -> bool {
    is_ns_char(x) && !(inner && is_c_flow_indicator(x))
}

/// The context: `FLOW-IN` in a flow collection, or else `FLOW-OUT`.
pub open spec fn node_ctx(inner: bool) -> Ctx {
    if inner {
        Ctx::FlowIn
    } else {
        Ctx::FlowOut
    }
}

/// [130] `ns-plain-char(c)` matches at `w`.
pub open spec fn plain_at(inner: bool, t: Seq<u32>, w: int) -> bool {
    0 <= w < t.len() && if t[w] == 0x3A {
        w + 1 < t.len() && safe(inner, t[w + 1])
    } else if t[w] == 0x23 {
        w > 0 && is_ns_char(t[w - 1])
    } else {
        safe(inner, t[w])
    }
}

/// [126] `ns-plain-first(c)` matches at `i`.
pub open spec fn plain_first(inner: bool, t: Seq<u32>, i: int) -> bool {
    0 <= i < t.len() && is_ns_char(t[i]) && if t[i] == 0x3F || t[i] == 0x3A || t[i] == 0x2D {
        i + 1 < t.len() && safe(inner, t[i + 1])
    } else {
        !is_c_indicator(t[i])
    }
}

/// Where the plain scalar's next character is, after one that ends at `i`, and the text up to it: on the same
/// line, or on a later one.
pub open spec fn plain_next(inner: bool, n: int, t: Seq<u32>, i: int) -> Option<(int, Seq<u32>)> {
    let w = wend(t, i);
    if plain_at(inner, t, w) {
        Some((w, t.subrange(i, w)))
    } else {
        match folded(n, t, i) {
            Some((j, x)) => if plain_at(inner, t, j) {
                Some((j, x))
            } else {
                None
            },
            None => None,
        }
    }
}

/// What follows cannot start where the scalar could go on.
pub open spec fn plain_over(inner: bool, n: int, t: Seq<u32>, k: K) -> bool {
    forall|j: int, o: Seq<Item>|
        inside(t, j) && plain_next(inner, n, t, j) is Some ==> #[trigger] k(j, o) == none()
}

pub proof fn lemma_safe(inner: bool, x: u32)
    ensures
        is_ns_plain_safe(x, node_ctx(inner)) == safe(inner, x),
{
}

pub proof fn run_plain_first(inner: bool, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_ns_plain_first(node_ctx(inner)), t, i, k) == when(
            plain_first(inner, t, i),
            k(i + 1, seq![Item::Char(t[i])]),
        ),
{
    let c = node_ctx(inner);
    let s = |x: u32| is_ns_plain_safe(x, c);
    let a = |x: u32| is_ns_char(x) && !is_c_indicator(x);
    let q = g_alt(emit_ch('?'), g_alt(emit_ch(':'), emit_ch('-')));
    let g = g_ahead(skip(s));
    let l = then(g, t, k);
    run_alt(emit(a), g_cat(q, g), t, i, k);
    run_emits(a, t, i, k);
    run_cat(q, g, t, i, k);
    run_alt(emit_ch('?'), g_alt(emit_ch(':'), emit_ch('-')), t, i, l);
    run_alt(emit_ch(':'), emit_ch('-'), t, i, l);
    run_emit_ch('?', t, i, l);
    run_emit_ch(':', t, i, l);
    run_emit_ch('-', t, i, l);
    if i < t.len() {
        let one = seq![Item::Char(t[i])];
        assert(l(i + 1, one) == run(g, t, i + 1, pre(one, k)));
        run_not_ahead_class(s, t, i + 1, pre(one, k));
        assert(one + e() =~= one);
    }
}

pub proof fn run_plain_char(inner: bool, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_ns_plain_char(node_ctx(inner)), t, i, k) == when(
            plain_at(inner, t, i),
            k(i + 1, seq![Item::Char(t[i])]),
        ),
{
    let c = node_ctx(inner);
    let s = |x: u32| is_ns_plain_safe(x, c);
    let a = |x: u32| is_ns_plain_safe(x, c) && x != ':' as u32 && x != '#' as u32;
    let ns = |x: u32| is_ns_char(x);
    let h = g_cat(g_behind(skip(ns)), emit_ch('#'));
    let v = g_cat(emit_ch(':'), g_ahead(skip(s)));
    run_alt(emit(a), g_alt(h, v), t, i, k);
    run_alt(h, v, t, i, k);
    run_emits(a, t, i, k);
    run_cat(g_behind(skip(ns)), emit_ch('#'), t, i, k);
    run_cat(emit_ch(':'), g_ahead(skip(s)), t, i, k);
    let l = then(emit_ch('#'), t, k);
    run_behind(ns, t, i, l);
    assert(l(i, e()) == run(emit_ch('#'), t, i, pre(e(), k)));
    run_emit_ch('#', t, i, k);
    let m = then(g_ahead(skip(s)), t, k);
    run_emit_ch(':', t, i, m);
    if i < t.len() {
        let one = seq![Item::Char(t[i])];
        assert(m(i + 1, one) == run(g_ahead(skip(s)), t, i + 1, pre(one, k)));
        run_not_ahead_class(s, t, i + 1, pre(one, k));
        assert(one + e() =~= one);
    }
}

/// `[ lookbehind = ... ]` of one character.
pub proof fn run_behind(c: spec_fn(u32) -> bool, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(g_behind(skip(c)), t, i, k) == when(i > 0 && c(t[i - 1]), k(i, e())),
{
    let a = skip(c);
    let p = |t: Seq<u32>, i: int| exists|k: int, p: Seq<Item>| 0 <= k <= i && #[trigger] a(t, k, i, p);
    run_here(p, t, i, k);
    if i > 0 && c(t[i - 1]) {
        assert(a(t, i - 1, i, e()));
    }
}

/// The rest of a plain scalar, after a character that ends at `i`.
pub open spec fn plain_rest(inner: bool, n: int) -> P {
    let c = node_ctx(inner);
    g_cat(p_nb_ns_plain_in_line(c), g_star(p_s_ns_plain_next_line(n, c)))
}

/// White space and then a character of the scalar.
proof fn run_plain_word(inner: bool, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(g_cat(g_star(white_content()), p_ns_plain_char(node_ctx(inner))), t, i, k) == when(
            plain_at(inner, t, wend(t, i)),
            k(wend(t, i) + 1, cs(t, i, wend(t, i) + 1)),
        ),
{
    let a = p_ns_plain_char(node_ctx(inner));
    let l = then(a, t, k);
    let w = wend(t, i);
    assert(white_content() == emit(whites()));
    run_cat(g_star(white_content()), a, t, i, k);
    lemma_cend(whites(), t, i);
    assert forall|j: int| i <= j < w implies #[trigger] l(j, cs(t, i, j)) == none() by {
        assert(is_s_white(t[j]));
        run_plain_char(inner, t, j, pre(cs(t, i, j), k));
    }
    run_star_emit(whites(), t, i, l);
    run_plain_char(inner, t, w, pre(cs(t, i, w), k));
    if w < t.len() {
        lemma_cs_one(t, w);
        lemma_cs_add(t, i, w, w + 1);
    }
}

/// One step: the scalar goes on with its next character, or it is over.
pub proof fn run_plain_step(inner: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        inside(t, i),
        n >= 0,
        plain_over(inner, n, t, k),
    ensures
        run(plain_rest(inner, n), t, i, k) == match plain_next(inner, n, t, i) {
            Some((j, x)) => run(plain_rest(inner, n), t, j + 1, pre(chars(x.push(t[j])), k)),
            None => k(i, e()),
        },
        plain_next(inner, n, t, i) is Some ==> i <= (plain_next(inner, n, t, i)->0).0 < t.len(),
{
    let c = node_ctx(inner);
    let word = g_cat(g_star(white_content()), p_ns_plain_char(c));
    let line = g_star(word);
    let nl = p_s_ns_plain_next_line(n, c);
    let more = g_star(nl);
    let rest = plain_rest(inner, n);
    let w = wend(t, i);
    lemma_cend(whites(), t, i);
    let l = then(more, t, k);
    run_cat(line, more, t, i, k);
    run_star(word, t, i, l);
    run_plain_word(inner, t, i, again(word, t, i, l));
    assert(l(i, e()) == run(more, t, i, pre(e(), k)));
    // The next line.
    run_star(nl, t, i, k);
    let g = again(nl, t, i, k);
    let tail = g_cat(p_ns_plain_char(c), line);
    run_cat(p_s_flow_folded(n), tail, t, i, g);
    let m = then(tail, t, g);
    assert(tight(t, m)) by {
        assert forall|j: int, o: Seq<Item>|
            !(0 <= j < t.len()) || is_s_white(t[j]) || is_b_char(t[j]) implies #[trigger] m(j, o)
            == none() by {
            run_cat(p_ns_plain_char(c), line, t, j, pre(o, g));
            if 0 <= j <= t.len() {
                run_plain_char(inner, t, j, then(line, t, pre(o, g)));
            } else {
                run_none(p_ns_plain_char(c), t, j, then(line, t, pre(o, g)));
            }
        }
    }
    run_folded(n, t, i, m);
    lemma_folded(n, t, i);
    if plain_at(inner, t, w) {
        assert(plain_next(inner, n, t, i) is Some);
        assert(k(i, e()) == none());
        // No line break at `w`, so no next line.
        assert(folded(n, t, i) is None);
        let o = cs(t, i, w + 1);
        run_cat(line, more, t, w + 1, pre(o, k));
        lemma_then_pre(more, t, o, k);
        assert(t.subrange(i, w).push(t[w]) =~= t.subrange(i, w + 1));
    } else {
        match folded(n, t, i) {
            Some((j, x)) => {
                let o = chars(x);
                run_cat(p_ns_plain_char(c), line, t, j, pre(o, g));
                let h = then(line, t, pre(o, g));
                run_plain_char(inner, t, j, h);
                if plain_at(inner, t, j) {
                    assert(k(i, e()) == none());
                    let one = seq![Item::Char(t[j])];
                    let z = chars(x.push(t[j]));
                    assert(o + one =~= z);
                    pre_pre(o, one, g);
                    assert(h(j + 1, one) == run(line, t, j + 1, pre(z, g)));
                    run_cat(line, more, t, j + 1, pre(z, k));
                    lemma_then_pre(more, t, z, k);
                    let u = pre(z, g);
                    let v = pre(z, l);
                    assert forall|q: int, p: Seq<Item>|
                        0 <= j + 1 <= q <= t.len() && #[trigger] line(t, j + 1, q, p) implies u(q, p)
                        == v(q, p) by {}
                    run_same(line, line, t, j + 1, u, v);
                }
            },
            None => {},
        }
    }
}

pub proof fn lemma_then_pre(b: P, t: Seq<u32>, o: Seq<Item>, k: K)
    ensures
        then(b, t, pre(o, k)) == pre(o, then(b, t, k)),
{
    assert forall|j: int, p: Seq<Item>| #[trigger]
        then(b, t, pre(o, k))(j, p) == pre(o, then(b, t, k))(j, p) by {
        pre_pre(o, p, k);
    }
    assert(then(b, t, pre(o, k)) =~= pre(o, then(b, t, k)));
}

pub proof fn lemma_folded(n: int, t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        folded(n, t, i) is Some ==> i < (folded(n, t, i)->0).0 <= t.len() && brk(t, wend(t, i)) > 0,
{
    let w = wend(t, i);
    lemma_cend(whites(), t, i);
    if brk(t, w) > 0 {
        lemma_brk_starts(t, w);
        lemma_after_empties(true, n, t, w + brk(t, w));
        lemma_cend(whites(), t, after_empties(true, n, t, w + brk(t, w)));
    }
}

/// `ns-plain(n,c)`, before it is made a scalar.
pub proof fn run_plain(inner: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_ns_plain_multi_line(n, node_ctx(inner)), t, i, k) == when(
            plain_first(inner, t, i),
            run(plain_rest(inner, n), t, i + 1, pre(seq![Item::Char(t[i])], k)),
        ),
{
    let c = node_ctx(inner);
    let line = p_nb_ns_plain_in_line(c);
    let more = g_star(p_s_ns_plain_next_line(n, c));
    let l = then(more, t, k);
    run_cat(p_ns_plain_one_line(c), more, t, i, k);
    run_cat(p_ns_plain_first(c), line, t, i, l);
    run_plain_first(inner, t, i, then(line, t, l));
    if i < t.len() {
        let one = seq![Item::Char(t[i])];
        lemma_then_pre(more, t, one, k);
        run_cat(line, more, t, i + 1, pre(one, k));
    }
}

} // verus!
