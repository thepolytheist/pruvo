//! Documents, taken apart: [202] to [210].

#[cfg(verus_only)]
use crate::after::*;
#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::block::*;
#[cfg(verus_only)]
use crate::coll::lemma_blank_line;
#[cfg(verus_only)]
use crate::directive::*;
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
use crate::props::*;
#[cfg(verus_only)]
use crate::quoted::wrapped_one;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use crate::split::*;
#[cfg(verus_only)]
use crate::word::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::flow::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::interp::recursion::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::stream::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

// --- The end of a document's text -----------------------------------------------------------------

pub open spec fn dashes() -> Seq<u32> {
    seq![0x2D, 0x2D, 0x2D]
}

pub open spec fn dots() -> Seq<u32> {
    seq![0x2E, 0x2E, 0x2E]
}

pub proof fn lemma_markers()
    ensures
        str("---") == dashes(),
        str("...") == dots(),
{
    reveal_strlit("---");
    reveal_strlit("...");
    assert(str("---") =~= dashes());
    assert(str("...") =~= dots());
}

/// The marker `s` at `i`, as a word of its own.
pub open spec fn marker(s: Seq<u32>, t: Seq<u32>, i: int) -> bool {
    lit_at(t, i, s) && (i + 3 == t.len() || is_b_char(t[i + 3]) || is_s_white(t[i + 3]))
}

/// [206] `c-forbidden` matches at `i`.
pub open spec fn forbidden(t: Seq<u32>, i: int) -> bool {
    starts_line(t, i) && (marker(dashes(), t, i) || marker(dots(), t, i))
}

pub proof fn lemma_forbidden(t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        matches_from(p_c_forbidden(), t, i) == forbidden(t, i),
{
    let all = |j: int, o: Seq<Item>| |out: Seq<Item>| true;
    let ls = g_alt(p_c_directives_end(), p_c_document_end());
    let bc = |c: u32| is_b_char(c);
    let wc = |c: u32| is_s_white(c);
    let en = g_end::<Item>();
    let z = g_alt(skip(bc), g_alt(skip(wc), en));
    let r = g_cat(ls, z);
    let l = then(z, t, all);
    lemma_markers();
    run_cat(start_of_line(), r, t, i, all);
    run_here(|t: Seq<u32>, i: int| starts_line(t, i), t, i, then(r, t, all));
    assert(then(r, t, all)(i, e()) == run(r, t, i, pre(e(), all)));
    run_cat(ls, z, t, i, all);
    run_alt(p_c_directives_end(), p_c_document_end(), t, i, l);
    run_lit(dashes(), t, i, l);
    run_lit(dots(), t, i, l);
    let m = i + 3;
    assert(l(m, e()) == run(z, t, m, pre(e(), all)));
    run_alt(skip(bc), g_alt(skip(wc), en), t, m, all);
    run_alt(skip(wc), en, t, m, all);
    run_skip(bc, t, m, all);
    run_skip(wc, t, m, all);
    run_end(t, m, all);
    let g = run(p_c_forbidden(), t, i, all);
    assert(all(m + 1, e())(e()) && all(m, e())(e()) && !none()(e()));
    assert(g(e()) == forbidden(t, i));
    reveal(run);
    if matches_from(p_c_forbidden(), t, i) {
        let (j, o) = choose|j: int, o: Seq<Item>|
            i <= j <= t.len() && #[trigger] p_c_forbidden()(t, i, j, o);
        assert(all(j, o)(e()));
    }
}

/// Where the text that a document at `i` can see ends.
pub open spec fn limit(t: Seq<u32>, i: int) -> int
    decreases t.len() - i,
{
    if i >= t.len() || forbidden(t, i) {
        i
    } else {
        limit(t, i + 1)
    }
}

pub proof fn lemma_limit(t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        i <= limit(t, i) <= t.len(),
        forall|k: int| i <= k < limit(t, i) ==> !#[trigger] forbidden(t, k),
        limit(t, i) < t.len() ==> forbidden(t, limit(t, i)),
    decreases t.len() - i,
{
    if i < t.len() && !forbidden(t, i) {
        lemma_limit(t, i + 1);
    }
}

pub open spec fn within(a: P) -> bool {
    forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] a(t, i, j, o) ==> j <= t.len()
}

proof fn lemma_star_within(a: P)
    ensures
        within(g_star(a)),
{
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] g_star(a)(t, i, j, o) implies j
        <= t.len() by {
        lemma_star_ends(a, t, i, j, o);
    }
}

proof fn lemma_star_ends(a: P, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        in_g_star(a, t, i, j, o),
    ensures
        j <= t.len(),
    decreases j - i,
{
    if i < j {
        let (k, n) = choose|k: int, n: int|
            i < k <= j && 0 <= n <= o.len() && #[trigger] a(t, i, k, o.take(n)) && in_g_star(
                a,
                t,
                k,
                j,
                o.skip(n),
            );
        lemma_star_ends(a, t, k, j, o.skip(n));
    }
}

proof fn lemma_cat_within(a: P, b: P)
    requires
        within(b),
    ensures
        within(g_cat(a, b)),
{
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] g_cat(a, b)(t, i, j, o) implies j
        <= t.len() by {
        let (k, n) = choose|k: int, n: int|
            i <= k <= j && 0 <= n <= o.len() && #[trigger] a(t, i, k, o.take(n)) && b(
                t,
                k,
                j,
                o.skip(n),
            );
    }
}

proof fn lemma_alt_within(a: P, b: P)
    requires
        within(a),
        within(b),
    ensures
        within(g_alt(a, b)),
{
}

proof fn lemma_node_within(a: P, w: spec_fn(Seq<Item>, Item) -> bool)
    requires
        within(a),
    ensures
        within(g_node(a, w)),
{
}

proof fn lemma_some_within(f: spec_fn(nat) -> P)
    requires
        forall|m: nat| within(#[trigger] f(m)),
    ensures
        within(g_some(f)),
{
}

proof fn lemma_comments_within()
    ensures
        within(p_s_l_comments()),
        forall|n: int| within(#[trigger] p_l_trail_comments(n)),
        forall|n: int, c: Chomp| within(#[trigger] p_l_chomped_empty(n, c)),
{
    let s = g_star(p_l_comment());
    lemma_star_within(p_l_comment());
    lemma_cat_within(g_alt(p_s_b_comment(), start_of_line()), s);
    assert forall|n: int| within(#[trigger] p_l_trail_comments(n)) by {
        lemma_cat_within(p_b_comment(), s);
        lemma_cat_within(p_c_nb_comment_text(), g_cat(p_b_comment(), s));
        lemma_cat_within(p_s_indent_less_than(n), g_cat(p_c_nb_comment_text(), g_cat(p_b_comment(), s)));
    }
    assert forall|n: int, c: Chomp| within(#[trigger] p_l_chomped_empty(n, c)) by {
        let x = g_opt(p_l_trail_comments(n));
        assert(within(p_l_trail_comments(n)));
        lemma_alt_within(g_empty(), p_l_trail_comments(n));
        lemma_cat_within(g_star(g_cat(p_s_indent_less_or_equal(n), p_b_non_content())), x);
        let em = p_l_empty(n, Ctx::BlockIn);
        lemma_cat_within(g_not_ahead(em), x);
        lemma_cat_within(g_star(em), g_cat(g_not_ahead(em), x));
    }
}

proof fn lemma_scalar_within(content: spec_fn(int, Chomp) -> P, n: int)
    requires
        forall|w: int, c: Chomp| within(#[trigger] content(w, c)),
    ensures
        within(block_scalar(content, n)),
{
    assert forall|c: Chomp| within(#[trigger] block_scalar_rest(content, n, c)) by {
        let f = |k: nat|
            g_cat(
                p_c_b_block_header(k, c),
                g_some(|m: nat| g_cat(content_indent(k, n, m), content(n + m, c))),
            );
        assert forall|k: nat| within(#[trigger] f(k)) by {
            let g = |m: nat| g_cat(content_indent(k, n, m), content(n + m, c));
            assert forall|m: nat| within(#[trigger] g(m)) by {
                lemma_cat_within(content_indent(k, n, m), content(n + m, c));
            }
            lemma_some_within(g);
            lemma_cat_within(p_c_b_block_header(k, c), g_some(g));
        }
        lemma_some_within(f);
    }
    assert(within(block_scalar_rest(content, n, Chomp::Strip)));
    assert(within(block_scalar_rest(content, n, Chomp::Clip)));
    assert(within(block_scalar_rest(content, n, Chomp::Keep)));
    lemma_node_within(
        alt3(
            block_scalar_rest(content, n, Chomp::Strip),
            block_scalar_rest(content, n, Chomp::Clip),
            block_scalar_rest(content, n, Chomp::Keep),
        ),
        crate::lines::as_scalar(false),
    );
}

/// A block node ends in the text.
proof fn lemma_block_within(n: int, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        block_part(n, Ctx::BlockIn)(t, i, j, o),
    ensures
        j <= t.len(),
{
    let c = Ctx::BlockIn;
    let b = p_s_l_block_node();
    let d = p_s_l_block_indented();
    lemma_block_node(n, c, t, i, j, o);
    lemma_comments_within();
    let li = |w: int, t: Chomp| p_l_literal_content(w, t);
    let fo = |w: int, t: Chomp| p_l_folded_content(w, t);
    assert forall|w: int, c: Chomp| within(#[trigger] li(w, c)) by {
        assert(within(p_l_chomped_empty(w, c)));
        lemma_cat_within(
            g_alt(
                cat4(
                    p_l_nb_literal_text(w),
                    g_star(p_b_nb_literal_next(w)),
                    g_not_ahead(p_b_nb_literal_next(w)),
                    p_b_chomped_last(c),
                ),
                g_not_ahead(p_l_nb_literal_text(w)),
            ),
            p_l_chomped_empty(w, c),
        );
    }
    assert forall|w: int, c: Chomp| within(#[trigger] fo(w, c)) by {
        assert(within(p_l_chomped_empty(w, c)));
        lemma_cat_within(
            g_alt(
                g_cat(p_l_nb_diff_lines(w), p_b_chomped_last(c)),
                g_not_ahead(p_l_nb_diff_lines(w)),
            ),
            p_l_chomped_empty(w, c),
        );
    }
    lemma_scalar_within(li, n);
    lemma_scalar_within(fo, n);
    lemma_cat_within(ch('|'), block_scalar(li, n));
    lemma_cat_within(ch('>'), block_scalar(fo, n));
    let sc = scalars_part(n);
    assert(within(sc));
    let s = p_s_separate(n + 1, c);
    let pr = p_c_ns_properties(n + 1, c);
    let sb = g_cat(g_opt(g_cat(pr, s)), sc);
    lemma_cat_within(g_opt(g_cat(pr, s)), sc);
    lemma_cat_within(s, sb);
    lemma_node_within(g_cat(s, sb), props_and_node());
    assert(within(p_s_l_block_scalar(n, c)));
    let f = |m: nat| g_plus(g_cat(p_s_indent(n + 1 + m), c_l_block_seq_entry_with(d, n + 1 + m)));
    assert forall|m: nat| within(#[trigger] f(m)) by {
        let a = g_cat(p_s_indent(n + 1 + m), c_l_block_seq_entry_with(d, n + 1 + m));
        lemma_star_within(a);
        lemma_cat_within(a, g_star(a));
    }
    lemma_some_within(f);
    lemma_node_within(g_some(f), nodes_as_sequence());
    let g = |m: nat|
        g_plus(g_cat(p_s_indent(n + 1 + m), ns_l_block_map_entry_with(b, d, n + 1 + m)));
    assert forall|m: nat| within(#[trigger] g(m)) by {
        let a = g_cat(p_s_indent(n + 1 + m), ns_l_block_map_entry_with(b, d, n + 1 + m));
        lemma_star_within(a);
        lemma_cat_within(a, g_star(a));
    }
    lemma_some_within(g);
    lemma_node_within(g_some(g), nodes_as_mapping());
    let co = collection_part(n, c);
    assert(within(co));
    let cm = p_s_l_comments();
    lemma_cat_within(cm, co);
    lemma_cat_within(g_opt(g_cat(s, pr)), g_cat(cm, co));
    lemma_node_within(g_cat(g_opt(g_cat(s, pr)), g_cat(cm, co)), props_and_node());
    assert(within(s_l_block_collection_with(b, d, n, c)));
    let nd = p_ns_flow_node(n + 1, Ctx::FlowOut);
    lemma_cat_within(nd, cm);
    lemma_cat_within(p_s_separate(n + 1, Ctx::FlowOut), g_cat(nd, cm));
    assert(within(p_s_l_flow_in_block(n)));
    assert(within(s_l_block_node_with(b, d, n, c)));
}

/// [207] `l-bare-document`, in the text it sees.
pub proof fn run_bare_document(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_l_bare_document(), t, i, k) == run(
            block_part(-1, Ctx::BlockIn),
            t.take(limit(t, i)),
            i,
            k,
        ),
{
    let stop = |t: Seq<u32>, i: int| matches_from(p_c_forbidden(), t, i);
    let b = block_part(-1, Ctx::BlockIn);
    let m = limit(t, i);
    let s = t.take(m);
    lemma_limit(t, i);
    assert forall|x: int| i <= x <= t.len() implies #[trigger] stop(t, x) == forbidden(t, x) by {
        lemma_forbidden(t, x);
    }
    assert forall|x: int| #[trigger] first_stop(stop, t, i, x) implies x == m by {
        if x < m {
            assert(stop(t, x));
        }
        if m < x {
            assert(!stop(t, m));
        }
    }
    assert(first_stop(stop, t, i, m));
    let l = run(p_l_bare_document(), t, i, k);
    let r = run(b, s, i, k);
    reveal(run);
    assert forall|out: Seq<Item>| #[trigger] l(out) == r(out) by {
        if l(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= t.len() && #[trigger] p_l_bare_document()(t, i, j, o) && k(j, o)(out);
            assert(b(s, i, j, o));
            lemma_block_within(-1, s, i, j, o);
        }
        if r(out) {
            let (j, o) = choose|j: int, o: Seq<Item>|
                0 <= i <= j <= s.len() && #[trigger] b(s, i, j, o) && k(j, o)(out);
            assert(p_l_bare_document()(t, i, j, o));
        }
    }
    assert(l =~= r);
}

} // verus!
