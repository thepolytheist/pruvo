//! Block sequences and mappings, entry by entry: [183] to [195].

#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::block::*;
#[cfg(verus_only)]
use crate::entry::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::lines::*;
#[cfg(verus_only)]
use crate::node::*;
#[cfg(verus_only)]
use crate::oneline::*;
#[cfg(verus_only)]
use crate::plain::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use crate::split::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::flow::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::interp::recursion::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

/// A mark at the column `w` of the line at `p`.
pub open spec fn mark_at(c: u32, w: int, t: Seq<u32>, p: int) -> bool {
    spaces(t, p) == w && mark(c, t, p + w)
}

pub proof fn lemma_mark_text(c: u32, w: int, t: Seq<u32>, p: int)
    requires
        line_or_end(t, p),
        mark_at(c, w, t, p),
        c == 0x2D || c == 0x3A || c == 0x3F,
    ensures
        has_text(t, p),
{
    lemma_spaces(t, p);
    lemma_wend_from(t, p, p + w);
    assert(wend(t, p + w) == p + w);
}

proof fn run_mark(c: char, b: P, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(cat3(ch(c), g_not_ahead(skip(|c: u32| is_ns_char(c))), b), t, i, k) == when(
            mark(c as u32, t, i),
            run(b, t, i + 1, k),
        ),
{
    let ns = |c: u32| is_ns_char(c);
    let na = g_not_ahead::<Item>(skip(ns));
    let l = then(g_cat(na, b), t, k);
    run_cat(ch(c), g_cat(na, b), t, i, k);
    run_ch(c, t, i, l);
    if i < t.len() {
        assert(l(i + 1, e()) == run(g_cat(na, b), t, i + 1, pre(e(), k)));
        run_cat(na, b, t, i + 1, k);
        run_not_ahead_class(ns, t, i + 1, then(b, t, k));
        assert(then(b, t, k)(i + 1, e()) == run(b, t, i + 1, pre(e(), k)));
    }
}

/// Repetition, when each one moves on.
proof fn run_star_on(a: P, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        forall|o: Seq<Item>| !#[trigger] a(t, i, i, o),
    ensures
        run(g_star(a), t, i, k) == or(k(i, e()), run(a, t, i, then(g_star(a), t, k))),
{
    run_star(a, t, i, k);
    run_same(a, a, t, i, again(a, t, i, k), then(g_star(a), t, k));
}

pub proof fn lemma_level_pre(n: int, out: bool, t: Seq<u32>, k: K, o: Seq<Item>)
    requires
        level(n, out, t, k),
    ensures
        level(n, out, t, pre(o, k)),
{
    lemma_absorbs_pre(t, k, o);
}

pub proof fn lemma_below_pre(w: int, seq: bool, t: Seq<u32>, k: K, o: Seq<Item>)
    requires
        below(w, seq, t, k),
    ensures
        below(w, seq, t, pre(o, k)),
{
    lemma_absorbs_pre(t, k, o);
}

// --- Sequences ------------------------------------------------------------------------------------

pub open spec fn seq_line(w: int) -> P {
    g_cat(p_s_indent(w), c_l_block_seq_entry_with(p_s_l_block_indented(), w))
}

/// After an entry of a sequence at the column `w`: another entry, or the end and `u`.
pub open spec fn seq_more(w: int, t: Seq<u32>, u: K) -> K {
    then(g_star(seq_line(w)), t, u)
}

proof fn run_seq_line(w: int, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        w >= 0,
    ensures
        run(seq_line(w), t, p, k) == when(
            mark_at(0x2D, w, t, p),
            run(indented_part(w, Ctx::BlockIn), t, p + w + 1, k),
        ),
{
    let b = c_l_block_seq_entry_with(p_s_l_block_indented(), w);
    lemma_spaces(t, p);
    run_cat(p_s_indent(w), b, t, p, k);
    run_s_indent(w, t, p, then(b, t, k));
    if w <= spaces(t, p) {
        assert(then(b, t, k)(p + w, e()) == run(b, t, p + w, pre(e(), k)));
        run_mark('-', indented_part(w, Ctx::BlockIn), t, p + w, k);
    }
}

proof fn lemma_moves(a: P, b: P, c: char, w: int, t: Seq<u32>, p: int, o: Seq<Item>)
    ensures
        !g_cat(p_s_indent(w), g_cat(ch(c), b))(t, p, p, o),
{
}

pub proof fn lemma_seq_more(w: int, t: Seq<u32>, u: K, p: int, o: Seq<Item>)
    requires
        line_or_end(t, p),
        w >= 0,
        below(w, true, t, u),
    ensures
        seq_more(w, t, u)(p, o) == if mark_at(0x2D, w, t, p) {
            run(indented_part(w, Ctx::BlockIn), t, p + w + 1, pre(o, seq_more(w, t, u)))
        } else {
            u(p, o)
        },
{
    let a = seq_line(w);
    let b = g_cat(
        g_not_ahead(skip(|c: u32| is_ns_char(c))),
        indented_part(w, Ctx::BlockIn),
    );
    assert forall|x: Seq<Item>| !#[trigger] a(t, p, p, x) by {
        lemma_moves(a, b, '-', w, t, p, x);
    }
    run_star_on(a, t, p, pre(o, u));
    lemma_then_pre(g_star(a), t, o, u);
    run_seq_line(w, t, p, pre(o, seq_more(w, t, u)));
    assert(o + e() =~= o);
    if mark_at(0x2D, w, t, p) {
        lemma_mark_text(0x2D, w, t, p);
    }
}

pub proof fn lemma_seq_level(w: int, t: Seq<u32>, u: K)
    requires
        w >= 0,
        below(w, true, t, u),
    ensures
        level(w, false, t, seq_more(w, t, u)),
{
    let m = seq_more(w, t, u);
    assert forall|i: int, o: Seq<Item>|
        0 <= i <= t.len() && (starts_line(t, i) || i == t.len()) && rest_of_line(t, i) is Some implies or(
        #[trigger] m(i, o),
        m(rest_of_line(t, i)->0, o),
    ) == m(rest_of_line(t, i)->0, o) by {
        let q = rest_of_line(t, i)->0;
        lemma_before_break(t, i);
        lemma_blank_line(t, i);
        lemma_seq_more(w, t, u, i, o);
        lemma_seq_more(w, t, u, q, o);
        if mark_at(0x2D, w, t, i) {
            lemma_mark_text(0x2D, w, t, i);
        }
        assert(or(u(i, o), u(q, o)) == u(q, o));
        if mark_at(0x2D, w, t, q) {
            lemma_mark_text(0x2D, w, t, q);
            or_is_none(u(i, o), u(q, o));
        }
    }
    assert forall|p: int, o: Seq<Item>| has_text(t, p) && spaces(t, p) > w implies #[trigger] m(p, o)
        == none() by {
        lemma_seq_more(w, t, u, p, o);
    }
}

/// A line that ends with no more than a comment has no text.
pub proof fn lemma_blank_line(t: Seq<u32>, i: int)
    requires
        line_or_end(t, i),
        rest_of_line(t, i) is Some,
    ensures
        !has_text(t, i),
{
    lemma_cend(whites(), t, i);
    lemma_line_solid(t, i);
}

/// A sequence whose first entry is at `x`, the column `w`.
pub open spec fn seq_at(w: int, t: Seq<u32>, x: int, k: K) -> Goal {
    when(
        mark(0x2D, t, x),
        run(
            indented_part(w, Ctx::BlockIn),
            t,
            x + 1,
            seq_more(w, t, wrapped(nodes_as_sequence(), k)),
        ),
    )
}

/// [183] `l+block-sequence(n)`.
pub proof fn run_block_sequence(n: int, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        n >= -1,
    ensures
        run(l_block_sequence_with(p_s_l_block_indented(), n), t, p, k) == when(
            spaces(t, p) > n,
            seq_at(spaces(t, p) as int, t, p + spaces(t, p), k),
        ),
{
    let u = wrapped(nodes_as_sequence(), k);
    let f = |m: nat|
        g_plus(
            g_cat(
                p_s_indent(n + 1 + m),
                c_l_block_seq_entry_with(p_s_l_block_indented(), n + 1 + m),
            ),
        );
    run_node(g_some(f), nodes_as_sequence(), t, p, k);
    let s = spaces(t, p) as int;
    assert forall|m: nat| run(#[trigger] f(m), t, p, u) == when(n + 1 + m == s, seq_at(s, t, p + s, k)) by {
        let w = n + 1 + m;
        assert(f(m) == g_cat(seq_line(w), g_star(seq_line(w))));
        run_cat(seq_line(w), g_star(seq_line(w)), t, p, u);
        run_seq_line(w, t, p, seq_more(w, t, u));
    }
    if s > n {
        run_some(f, t, p, u, (s - n - 1) as nat);
    } else {
        run_some_none(f, t, p, u);
    }
}

/// [186] `ns-l-compact-sequence(n)`.
pub proof fn run_compact_sequence(w: int, t: Seq<u32>, x: int, k: K)
    requires
        0 <= x <= t.len(),
        w >= 0,
    ensures
        run(ns_l_compact_sequence_with(p_s_l_block_indented(), w), t, x, k) == seq_at(w, t, x, k),
{
    let u = wrapped(nodes_as_sequence(), k);
    let a = c_l_block_seq_entry_with(p_s_l_block_indented(), w);
    run_node(g_cat(a, g_star(seq_line(w))), nodes_as_sequence(), t, x, k);
    run_cat(a, g_star(seq_line(w)), t, x, u);
    run_mark('-', indented_part(w, Ctx::BlockIn), t, x, seq_more(w, t, u));
}


// --- Mappings -------------------------------------------------------------------------------------

pub open spec fn map_entry_part(w: int) -> P {
    ns_l_block_map_entry_with(p_s_l_block_node(), p_s_l_block_indented(), w)
}

pub open spec fn map_line(w: int) -> P {
    g_cat(p_s_indent(w), map_entry_part(w))
}

/// After an entry of a mapping at the column `w`: another entry, or the end and `u`.
pub open spec fn map_more(w: int, t: Seq<u32>, u: K) -> K {
    then(g_star(map_line(w)), t, u)
}

/// A value after its `:`: a node or nothing.
pub open spec fn value_goal(w: int, t: Seq<u32>, i: int, k: K) -> Goal {
    run(g_alt(block_part(w, Ctx::BlockOut), e_node_comments()), t, i, k)
}

/// After an explicit key: a `:` at the column `w` and a value, or no value.
pub open spec fn explicit_value(w: int, t: Seq<u32>, k: K) -> K {
    |p: int, o: Seq<Item>|
        if mark_at(0x3A, w, t, p) {
            run(indented_part(w, Ctx::BlockOut), t, p + w + 1, pre(o, k))
        } else {
            k(p, o + seq![empty_item()])
        }
}

/// After a node that started at `q`: a `:` and a value, if the node is a key.
pub open spec fn block_key(w: int, t: Seq<u32>, q: int, k: K) -> K {
    |j: int, o: Seq<Item>|
        when(
            one_line(t, q, j) && wend(t, j) - q <= 1024 && wend(t, j) < t.len() && t[wend(t, j)]
                == 0x3A,
            value_goal(w, t, wend(t, j) + 1, pre(o, k)),
        )
}

/// An entry of a mapping at the column `w`, whose first character is at `x`.
pub open spec fn map_entry_at(w: int, n: int, t: Seq<u32>, x: int, k: K) -> Goal {
    if mark(0x3F, t, x) {
        run(indented_part(w, Ctx::BlockOut), t, x + 1, explicit_value(w, t, k))
    } else if mark(0x3A, t, x) {
        value_goal(w, t, x + 1, pre(seq![empty_item()], k))
    } else {
        run(node_part(false, n), t, x, block_key(w, t, x, k))
    }
}

/// Nothing separates what is before `i` from what is after.
pub open spec fn no_gap(t: Seq<u32>, i: int) -> bool {
    0 <= i <= t.len() && !starts_line(t, i) && wend(t, i) == i && after_comments(t, i) is None
}

/// A node cannot start where nothing separates it from what is before.
pub proof fn lemma_node_gap(w: int, c: Ctx, t: Seq<u32>, i: int, k: K)
    requires
        w >= -1,
        c is BlockIn || c is BlockOut,
        no_gap(t, i),
    ensures
        run(block_part(w, c), t, i, k) == none(),
        run(e_node_comments(), t, i, k) == none(),
{
    let s = p_s_separate_lines(w + 1);
    let cm = p_s_l_comments();
    let b = p_s_l_block_node();
    let d = p_s_l_block_indented();
    let x = s_l_block_node_with(b, d, w, c);
    let sc = p_s_l_block_scalar(w, c);
    let co = s_l_block_collection_with(b, d, w, c);
    let pr = p_c_ns_properties(w + 1, c);
    let wk = wrapped(props_and_node(), k);
    assert forall|j: int, o: Seq<Item>| 0 <= i <= j <= t.len() implies #[trigger] block_part(w, c)(
        t,
        i,
        j,
        o,
    ) == x(t, i, j, o) by {
        lemma_block_node(w, c, t, i, j, o);
    }
    run_same(block_part(w, c), x, t, i, k, k);
    run_alt(g_alt(sc, co), p_s_l_flow_in_block(w), t, i, k);
    run_alt(sc, co, t, i, k);
    let sb = g_cat(g_opt(g_cat(pr, s)), scalars_part(w));
    run_node(g_cat(s, sb), props_and_node(), t, i, k);
    run_cat(s, sb, t, i, wk);
    lemma_separate_none(w + 1, t, i, then(sb, t, wk));
    let r = g_cat(cm, collection_part(w, c));
    run_node(g_cat(g_opt(g_cat(s, pr)), r), props_and_node(), t, i, k);
    run_cat(g_opt(g_cat(s, pr)), r, t, i, wk);
    let l = then(r, t, wk);
    run_opt(g_cat(s, pr), t, i, l);
    run_cat(s, pr, t, i, l);
    lemma_separate_none(w + 1, t, i, then(pr, t, l));
    assert(l(i, e()) == run(r, t, i, pre(e(), wk)));
    run_cat(cm, collection_part(w, c), t, i, wk);
    lemma_comments_none(t, i, then(collection_part(w, c), t, wk));
    let nc = g_cat(node_part(false, w + 1), cm);
    run_cat(s, nc, t, i, k);
    lemma_separate_none(w + 1, t, i, then(nc, t, k));
    run_cat(p_e_node(), cm, t, i, k);
    run_e_node(t, i, then(cm, t, k));
    lemma_comments_none(t, i, pre(seq![empty_item()], k));
}

pub proof fn lemma_separate_none(n: int, t: Seq<u32>, i: int, k: K)
    requires
        n >= 0,
        no_gap(t, i),
    ensures
        run(p_s_separate_lines(n), t, i, k) == none(),
{
    let c = p_s_l_comments();
    let f = p_s_flow_line_prefix(n);
    lemma_cend(whites(), t, i);
    run_alt(g_cat(c, f), p_s_separate_in_line(), t, i, k);
    run_cat(c, f, t, i, k);
    lemma_comments_none(t, i, then(f, t, k));
    run_separate_in_line(t, i, k);
}

/// A value cannot start right after its `:`.
pub proof fn lemma_value_gap(w: int, t: Seq<u32>, i: int, k: K)
    requires
        w >= -1,
        inside(t, i),
        i < t.len(),
        is_ns_char(t[i]),
    ensures
        value_goal(w, t, i, k) == none(),
{
    lemma_word_no_break(t, i);
    lemma_no_gap(0, t, i);
    lemma_cend(whites(), t, i);
    run_alt(block_part(w, Ctx::BlockOut), e_node_comments(), t, i, k);
    lemma_node_gap(w, Ctx::BlockOut, t, i, k);
}

pub proof fn lemma_word_no_break(t: Seq<u32>, i: int)
    requires
        inside(t, i),
        i < t.len(),
        is_ns_char(t[i]),
    ensures
        rest_of_line(t, i) is None,
        after_comments(t, i) is None,
{
    lemma_no_gap(0, t, i);
    lemma_cend(whites(), t, i);
    assert(wend(t, i) == i);
}

/// No comments and line ends start where there is no line end.
pub proof fn lemma_comments_none(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        after_comments(t, i) is None,
    ensures
        run(p_s_l_comments(), t, i, k) == none(),
{
    lemma_comments_ends(t, i);
    run_none(p_s_l_comments(), t, i, k);
}

proof fn run_explicit_value(w: int, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        w >= 0,
    ensures
        run(
            g_alt(
                l_block_map_explicit_value_with(p_s_l_block_indented(), w),
                g_cat(g_not_ahead(explicit_value_mark(w)), p_e_node()),
            ),
            t,
            p,
            k,
        ) == explicit_value(w, t, k)(p, e()),
{
    let ns = skip(|c: u32| is_ns_char(c));
    let m = explicit_value_mark(w);
    let ind = indented_part(w, Ctx::BlockOut);
    let c2 = g_cat(ch(':'), g_not_ahead(ns));
    let na = g_not_ahead::<Item>(m);
    lemma_spaces(t, p);
    run_alt(g_cat(m, ind), g_cat(na, p_e_node()), t, p, k);
    assert forall|l: K| #[trigger] run(m, t, p, l) == when(mark_at(0x3A, w, t, p), l(p + w + 1, e())) by {
        run_cat(p_s_indent(w), c2, t, p, l);
        run_s_indent(w, t, p, then(c2, t, l));
        if w <= spaces(t, p) {
            assert(then(c2, t, l)(p + w, e()) == run(c2, t, p + w, pre(e(), l)));
            run_cat(ch(':'), g_not_ahead(ns), t, p + w, l);
            run_ch(':', t, p + w, then(g_not_ahead(ns), t, l));
            if p + w < t.len() {
                assert(then(g_not_ahead(ns), t, l)(p + w + 1, e()) == run(
                    g_not_ahead(ns),
                    t,
                    p + w + 1,
                    pre(e(), l),
                ));
                run_not_ahead_class(|c: u32| is_ns_char(c), t, p + w + 1, l);
            }
        }
    }
    let l = then(ind, t, k);
    run_cat(m, ind, t, p, k);
    assert(run(m, t, p, l) == when(mark_at(0x3A, w, t, p), l(p + w + 1, e())));
    assert(l(p + w + 1, e()) == run(ind, t, p + w + 1, pre(e(), k)));
    run_cat(na, p_e_node(), t, p, k);
    let u = then(p_e_node(), t, k);
    assert(matches_from(m, t, p) == mark_at(0x3A, w, t, p)) by {
        let all = |j: int, o: Seq<Item>| |out: Seq<Item>| true;
        assert(run(m, t, p, all) == when(mark_at(0x3A, w, t, p), all(p + w + 1, e())));
        reveal(run);
        if mark_at(0x3A, w, t, p) {
            assert(all(p + w + 1, e())(e()));
            assert(run(m, t, p, all)(e()));
        }
        if matches_from(m, t, p) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                p <= j <= t.len() && #[trigger] m(t, p, j, o);
            assert(all(j, o)(e()));
            assert(run(m, t, p, all)(e()));
            assert(!none()(e()));
        }
    }
    run_here(|t: Seq<u32>, i: int| !matches_from(m, t, i), t, p, u);
    assert(u(p, e()) == run(p_e_node(), t, p, pre(e(), k)));
    run_e_node(t, p, k);
    assert(e() + seq![empty_item()] =~= seq![empty_item()]);
}

/// [192] `ns-l-block-map-implicit-entry(n)`.
proof fn run_implicit_entry(w: int, n: int, t: Seq<u32>, x: int, k: K)
    requires
        0 <= x <= t.len(),
        w >= 0,
        n >= 0,
    ensures
        run(ns_l_block_map_implicit_entry_with(p_s_l_block_node(), w), t, x, k) == or(
            run(node_part(false, n), t, x, block_key(w, t, x, k)),
            when(
                x < t.len() && t[x] == 0x3A,
                value_goal(w, t, x + 1, pre(seq![empty_item()], k)),
            ),
        ),
{
    let body = g_alt(block_part(w, Ctx::BlockOut), e_node_comments());
    let va = g_cat(ch(':'), body);
    let v = then(va, t, k);
    let jk = at_most_1024(
        g_cat(kind_part(true, 0, Ctx::BlockKey), g_opt(p_s_separate_in_line())),
    );
    let yk = at_most_1024(
        g_cat(kind_part(false, 0, Ctx::BlockKey), g_opt(p_s_separate_in_line())),
    );
    let key = g_alt(jk, yk);
    assert(jk == c_s_implicit_json_key_with(p_c_flow_json_content(), Ctx::BlockKey));
    assert forall|r: int, o: Seq<Item>| 0 <= r <= t.len() implies #[trigger] v(r, o) == when(
        r < t.len() && t[r] == 0x3A,
        value_goal(w, t, r + 1, pre(o, k)),
    ) by {
        let u = pre(o, k);
        run_cat(ch(':'), body, t, r, u);
        run_ch(':', t, r, then(body, t, u));
        assert(then(body, t, u)(r + 1, e()) == run(body, t, r + 1, pre(e(), u)));
    }
    assert(at_colon(t, v)) by {
        assert forall|j: int, o: Seq<Item>| !(0 <= j < t.len() && t[j] == 0x3A) implies #[trigger] v(
            j,
            o,
        ) == none() by {
            if !(0 <= j <= t.len()) {
                run_none(va, t, j, pre(o, k));
            }
        }
    }
    run_cat(g_alt(key, p_e_node()), va, t, x, k);
    run_alt(key, p_e_node(), t, x, v);
    run_alt(jk, yk, t, x, v);
    run_e_node(t, x, v);
    run_key(true, false, n, t, x, v);
    run_key(false, false, n, t, x, v);
    let kt = key_then(t, x, v);
    let nd = node_part(false, n);
    run_by_kind(n, Ctx::FlowOut, t, x, kt, kt);
    or_comm(run(jk, t, x, v), run(yk, t, x, v));
    let bk = by_kind(kt, kt);
    let pk = block_key(w, t, x, k);
    assert forall|j: int, o: Seq<Item>| 0 <= x <= j <= t.len() && #[trigger] nd(t, x, j, o) implies bk(j, o)
        == pk(j, o) by {
        lemma_cend(whites(), t, j);
    }
    run_same(nd, nd, t, x, bk, pk);
}

/// [188] `ns-l-block-map-entry(n)`.
pub proof fn run_map_entry_at(w: int, n: int, t: Seq<u32>, x: int, k: K)
    requires
        0 <= x <= t.len(),
        w >= 0,
        n >= 0,
    ensures
        run(map_entry_part(w), t, x, k) == map_entry_at(w, n, t, x, k),
{
    let ind = indented_part(w, Ctx::BlockOut);
    let ek = c_l_block_map_explicit_key_with(p_s_l_block_indented(), w);
    let ev = g_alt(
        l_block_map_explicit_value_with(p_s_l_block_indented(), w),
        g_cat(g_not_ahead(explicit_value_mark(w)), p_e_node()),
    );
    let l = then(ev, t, k);
    let ex = c_l_block_map_explicit_entry_with(p_s_l_block_indented(), w);
    let im = ns_l_block_map_implicit_entry_with(p_s_l_block_node(), w);
    run_alt(ex, im, t, x, k);
    run_cat(ek, ev, t, x, k);
    run_mark('?', ind, t, x, l);
    assert forall|p: int, o: Seq<Item>| 0 <= p <= t.len() implies #[trigger] l(p, o)
        == explicit_value(w, t, k)(p, o) by {
        run_explicit_value(w, t, p, pre(o, k));
        lemma_pre_twice(k, o);
        assert(e() + seq![empty_item()] =~= seq![empty_item()]);
        assert(pre(e(), pre(o, k)) == pre(o, k));
    }
    run_same(ind, ind, t, x + 1, l, explicit_value(w, t, k));
    run_implicit_entry(w, n, t, x, k);
    if mark(0x3F, t, x) || mark(0x3A, t, x) {
        lemma_node_refuses_mark(n, t, x, block_key(w, t, x, k));
    } else if x < t.len() && t[x] == 0x3A {
        lemma_value_gap(w, t, x + 1, pre(seq![empty_item()], k));
    }
}

proof fn lemma_pre_twice(k: K, o: Seq<Item>)
    ensures
        forall|p: int, x: Seq<Item>| #[trigger] pre(o, k)(p, x) == k(p, o + x),
{
}

pub proof fn lemma_node_refuses_mark(n: int, t: Seq<u32>, x: int, k: K)
    requires
        n >= 0,
        mark(0x3F, t, x) || mark(0x3A, t, x) || mark(0x2D, t, x) || !solid(t, x),
    ensures
        run(node_part(false, n), t, x, k) == none(),
{
    crate::flow::lemma_node_refuses(false, n, t, x, k);
}

proof fn run_map_line(w: int, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        w >= 0,
    ensures
        run(map_line(w), t, p, k) == when(
            spaces(t, p) == w && solid(t, p + w),
            run(map_entry_part(w), t, p + w, k),
        ),
{
    let b = map_entry_part(w);
    lemma_spaces(t, p);
    run_cat(p_s_indent(w), b, t, p, k);
    run_s_indent(w, t, p, then(b, t, k));
    if w <= spaces(t, p) {
        assert(then(b, t, k)(p + w, e()) == run(b, t, p + w, pre(e(), k)));
        if !solid(t, p + w) {
            run_map_entry_at(w, 0, t, p + w, k);
            lemma_node_refuses_mark(0, t, p + w, block_key(w, t, p + w, k));
        }
    }
}

proof fn lemma_solid_text(w: int, t: Seq<u32>, p: int)
    requires
        line_or_end(t, p),
        spaces(t, p) == w,
        solid(t, p + w),
    ensures
        has_text(t, p),
{
    lemma_spaces(t, p);
    lemma_wend_from(t, p, p + w);
    assert(wend(t, p + w) == p + w);
}

pub proof fn lemma_map_more(w: int, t: Seq<u32>, u: K, p: int, o: Seq<Item>)
    requires
        line_or_end(t, p),
        w >= 0,
        below(w, false, t, u),
    ensures
        map_more(w, t, u)(p, o) == if spaces(t, p) == w && solid(t, p + w) {
            run(map_entry_part(w), t, p + w, pre(o, map_more(w, t, u)))
        } else {
            u(p, o)
        },
{
    let a = map_line(w);
    let b = map_entry_part(w);
    assert forall|x: Seq<Item>| !#[trigger] a(t, p, p, x) by {
        if a(t, p, p, x) {
            lemma_map_line_moves(w, t, p, x);
        }
    }
    run_star_on(a, t, p, pre(o, u));
    lemma_then_pre(g_star(a), t, o, u);
    run_map_line(w, t, p, pre(o, map_more(w, t, u)));
    assert(o + e() =~= o);
    if spaces(t, p) == w && solid(t, p + w) {
        lemma_solid_text(w, t, p);
    }
}

/// An entry has a `?` or a `:`.
proof fn lemma_map_line_moves(w: int, t: Seq<u32>, p: int, o: Seq<Item>)
    ensures
        !map_line(w)(t, p, p, o),
{
}

pub proof fn lemma_map_level(w: int, t: Seq<u32>, u: K)
    requires
        w >= 0,
        below(w, false, t, u),
    ensures
        level(w, true, t, map_more(w, t, u)),
{
    let m = map_more(w, t, u);
    assert forall|i: int, o: Seq<Item>|
        0 <= i <= t.len() && (starts_line(t, i) || i == t.len()) && rest_of_line(t, i) is Some implies or(
        #[trigger] m(i, o),
        m(rest_of_line(t, i)->0, o),
    ) == m(rest_of_line(t, i)->0, o) by {
        let q = rest_of_line(t, i)->0;
        lemma_before_break(t, i);
        lemma_blank_line(t, i);
        lemma_map_more(w, t, u, i, o);
        lemma_map_more(w, t, u, q, o);
        if spaces(t, i) == w && solid(t, i + w) {
            lemma_solid_text(w, t, i);
        }
        assert(or(u(i, o), u(q, o)) == u(q, o));
        if spaces(t, q) == w && solid(t, q + w) {
            lemma_solid_text(w, t, q);
            or_is_none(u(i, o), u(q, o));
        }
    }
    assert forall|p: int, o: Seq<Item>|
        has_text(t, p) && (spaces(t, p) > w || (spaces(t, p) == w && mark(0x2D, t, p + w))) implies #[trigger] m(
        p,
        o,
    ) == none() by {
        lemma_spaces(t, p);
        lemma_map_more(w, t, u, p, o);
        if spaces(t, p) == w {
            run_map_entry_at(w, 0, t, p + w, pre(o, m));
            lemma_node_refuses_mark(0, t, p + w, block_key(w, t, p + w, pre(o, m)));
        }
    }
}

/// After the value of `?`, a `:` at its column is its value.
pub proof fn lemma_explicit_level(w: int, t: Seq<u32>, u: K, o: Seq<Item>)
    requires
        w >= 0,
        below(w, false, t, u),
    ensures
        level(w, true, t, explicit_value(w, t, pre(o, map_more(w, t, u)))),
{
    let p0 = o;
    let k = pre(o, map_more(w, t, u));
    let m = explicit_value(w, t, k);
    lemma_map_level(w, t, u);
    lemma_level_pre(w, true, t, map_more(w, t, u), o);
    assert forall|i: int, o: Seq<Item>|
        0 <= i <= t.len() && (starts_line(t, i) || i == t.len()) && rest_of_line(t, i) is Some implies or(
        #[trigger] m(i, o),
        m(rest_of_line(t, i)->0, o),
    ) == m(rest_of_line(t, i)->0, o) by {
        let q = rest_of_line(t, i)->0;
        let x = o + seq![empty_item()];
        lemma_before_break(t, i);
        lemma_blank_line(t, i);
        if mark_at(0x3A, w, t, i) {
            lemma_mark_text(0x3A, w, t, i);
        }
        assert(or(k(i, x), k(q, x)) == k(q, x));
        if mark_at(0x3A, w, t, q) {
            lemma_mark_text(0x3A, w, t, q);
            lemma_spaces(t, q);
            let y = p0 + x;
            lemma_map_more(w, t, u, i, y);
            if spaces(t, i) == w && solid(t, i + w) {
                lemma_solid_text(w, t, i);
            }
            assert(or(u(i, y), u(q, y)) == u(q, y));
            or_is_none(u(i, y), u(q, y));
        }
    }
}

/// A mapping whose first entry is at `x`, the column `w`.
pub open spec fn map_at(w: int, t: Seq<u32>, x: int, k: K) -> Goal {
    run(map_entry_part(w), t, x, map_more(w, t, wrapped(nodes_as_mapping(), k)))
}

/// [187] `l+block-mapping(n)`.
pub proof fn run_block_mapping(n: int, t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        n >= -1,
    ensures
        run(l_block_mapping_with(p_s_l_block_node(), p_s_l_block_indented(), n), t, p, k) == when(
            spaces(t, p) > n,
            map_at(spaces(t, p) as int, t, p + spaces(t, p), k),
        ),
{
    let u = wrapped(nodes_as_mapping(), k);
    let f = |m: nat|
        g_plus(
            g_cat(
                p_s_indent(n + 1 + m),
                ns_l_block_map_entry_with(p_s_l_block_node(), p_s_l_block_indented(), n + 1 + m),
            ),
        );
    run_node(g_some(f), nodes_as_mapping(), t, p, k);
    let s = spaces(t, p) as int;
    lemma_spaces(t, p);
    assert forall|m: nat| run(#[trigger] f(m), t, p, u) == when(n + 1 + m == s, map_at(s, t, p + s, k)) by {
        let w = n + 1 + m;
        let l = map_more(w, t, u);
        assert(f(m) == g_cat(map_line(w), g_star(map_line(w))));
        run_cat(map_line(w), g_star(map_line(w)), t, p, u);
        run_map_line(w, t, p, l);
        if w == s && !solid(t, p + w) {
            run_map_entry_at(w, 0, t, p + w, l);
            lemma_node_refuses_mark(0, t, p + w, block_key(w, t, p + w, l));
        }
    }
    if s > n {
        run_some(f, t, p, u, (s - n - 1) as nat);
    } else {
        run_some_none(f, t, p, u);
    }
}

/// [195] `ns-l-compact-mapping(n)`.
pub proof fn run_compact_mapping(w: int, t: Seq<u32>, x: int, k: K)
    ensures
        run(ns_l_compact_mapping_with(p_s_l_block_node(), p_s_l_block_indented(), w), t, x, k)
            == map_at(w, t, x, k),
{
    let u = wrapped(nodes_as_mapping(), k);
    let a = map_entry_part(w);
    run_node(g_cat(a, g_star(map_line(w))), nodes_as_mapping(), t, x, k);
    run_cat(a, g_star(map_line(w)), t, x, u);
}

} // verus!
