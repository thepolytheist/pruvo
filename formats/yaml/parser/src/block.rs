//! Block nodes and block collections, taken apart: [183] to [201].

#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::content::run_assoc;
#[cfg(verus_only)]
use crate::entry::*;
#[cfg(verus_only)]
use crate::flow::lemma_node_refuses;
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
use crate::run::*;
#[cfg(verus_only)]
use crate::scalars::*;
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
use pruvo_yaml_spec::structures::Ctx;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

// --- What can follow a block node -----------------------------------------------------------------

/// The character `c` at `e`, not followed by one of a word: `-`, `?` or `:` as a mark.
pub open spec fn mark(c: u32, t: Seq<u32>, e: int) -> bool {
    0 <= e < t.len() && t[e] == c && !(e + 1 < t.len() && is_ns_char(t[e + 1]))
}

/// The line at `p` has more than blanks and a comment.
pub open spec fn has_text(t: Seq<u32>, p: int) -> bool {
    line_or_end(t, p) && solid(t, wend(t, p))
}

/// What follows a node in a collection at the column `n`, or, for `out`, in a mapping there: no line that belongs
/// to the node.
pub open spec fn level(n: int, out: bool, t: Seq<u32>, k: K) -> bool {
    &&& absorbs_all(t, k)
    &&& forall|p: int, o: Seq<Item>|
        has_text(t, p) && (spaces(t, p) > n || (out && spaces(t, p) == n && mark(0x2D, t, p + n)))
            ==> #[trigger] k(p, o) == none()
}

/// What follows a collection at the column `w`: no line that belongs to it.
pub open spec fn below(w: int, seq: bool, t: Seq<u32>, k: K) -> bool {
    &&& absorbs_all(t, k)
    &&& forall|p: int, o: Seq<Item>|
        has_text(t, p) && (spaces(t, p) > w || (spaces(t, p) == w && (!seq || mark(0x2D, t, p + w))))
            ==> #[trigger] k(p, o) == none()
}

/// The first column where a sequence, or a mapping, can start in a node at (`n`, `c`).
pub open spec fn first_column(seq: bool, n: int, c: Ctx) -> int {
    if seq && c is BlockOut {
        n
    } else {
        n + 1
    }
}

pub proof fn lemma_below(seq: bool, n: int, c: Ctx, w: int, t: Seq<u32>, k: K, h: spec_fn(
    Seq<Item>,
    Item,
) -> bool)
    requires
        level(n, c is BlockOut, t, k),
        w >= first_column(seq, n, c),
    ensures
        below(w, seq, t, k),
        below(w, seq, t, wrapped(h, k)),
{
    lemma_absorbs_wrapped(h, t, k);
    let m = wrapped(h, k);
    assert forall|p: int, o: Seq<Item>|
        has_text(t, p) && (spaces(t, p) > w || (spaces(t, p) == w && (!seq || mark(0x2D, t, p
            + w)))) implies #[trigger] m(p, o) == none() by {
        lemma_none_wrapped(h, k, p, o);
    }
}

pub proof fn lemma_none_wrapped(h: spec_fn(Seq<Item>, Item) -> bool, k: K, p: int, o: Seq<Item>)
    requires
        forall|x: Seq<Item>| #[trigger] k(p, x) == none(),
    ensures
        wrapped(h, k)(p, o) == none(),
{
    assert(wrapped(h, k)(p, o) =~= none());
}

/// `s-l-comments`, then `k`.
pub open spec fn comments_k(t: Seq<u32>, k: K) -> K {
    |j: int, o: Seq<Item>|
        match after_comments(t, j) {
            Some(p) => k(p, o),
            None => none(),
        }
}

pub proof fn lemma_comments_k(t: Seq<u32>, k: K)
    requires
        absorbs_all(t, k),
    ensures
        forall|j: int, o: Seq<Item>|
            0 <= j <= t.len() ==> #[trigger] then(p_s_l_comments(), t, k)(j, o) == comments_k(t, k)(j, o),
{
    assert forall|j: int, o: Seq<Item>| 0 <= j <= t.len() implies #[trigger] then(
        p_s_l_comments(),
        t,
        k,
    )(j, o) == comments_k(t, k)(j, o) by {
        lemma_absorbs_pre(t, k, o);
        run_s_l_comments(t, j, pre(o, k));
        assert(o + e() =~= o);
    }
}

/// `e-node s-l-comments`.
pub proof fn run_e_node_comments(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        absorbs_all(t, k),
    ensures
        run(e_node_comments(), t, i, k) == comments_k(t, k)(i, seq![empty_item()]),
{
    run_cat(p_e_node(), p_s_l_comments(), t, i, k);
    run_e_node(t, i, then(p_s_l_comments(), t, k));
    lemma_comments_k(t, k);
}

// --- Nodes ----------------------------------------------------------------------------------------

pub open spec fn block_part(n: int, c: Ctx) -> P {
    p_s_l_block_node()(n, c)
}

pub open spec fn indented_part(n: int, c: Ctx) -> P {
    p_s_l_block_indented()(n, c)
}

pub open spec fn scalars_part(n: int) -> P {
    g_alt(p_c_l_literal(n), p_c_l_folded(n))
}

pub open spec fn collection_part(n: int, c: Ctx) -> P {
    g_alt(
        seq_space_with(p_s_l_block_indented(), n, c),
        l_block_mapping_with(p_s_l_block_node(), p_s_l_block_indented(), n),
    )
}

/// An alias or content, with no properties.
pub open spec fn bare_part(n: int) -> P {
    g_alt(p_c_ns_alias_node(), content_part(false, n + 1))
}

/// A block scalar after the properties `po` that end at `j`.
pub open spec fn rest_scalar(n: int, t: Seq<u32>, j: int, po: Seq<Item>, k: K) -> Goal {
    run(g_cat(p_s_separate_lines(n + 1), scalars_part(n)), t, j, with_items(po, k))
}

/// A block collection after them.
pub open spec fn rest_collection(n: int, c: Ctx, t: Seq<u32>, j: int, po: Seq<Item>, k: K) -> Goal {
    run(g_cat(p_s_l_comments(), collection_part(n, c)), t, j, with_items(po, k))
}

/// A flow node after them, or nothing.
pub open spec fn rest_flow(n: int, t: Seq<u32>, j: int, po: Seq<Item>, k: K) -> Goal {
    if po.len() == 0 {
        run(g_cat(p_s_separate_lines(n + 1), bare_part(n)), t, j, comments_k(t, k))
    } else {
        run(props_rest(false, n + 1), t, j, with_items(po, comments_k(t, k)))
    }
}

/// The rest of a block node after the properties `po`, given that no other property follows.
pub open spec fn rest(n: int, c: Ctx, t: Seq<u32>, j: int, po: Seq<Item>, k: K) -> Goal {
    or(rest_scalar(n, t, j, po, k), or(rest_collection(n, c, t, j, po, k), rest_flow(n, t, j, po, k)))
}

/// Like `rest`, or with a property at `q`.
pub open spec fn rest_or_props(n: int, c: Ctx, t: Seq<u32>, i: int, k: K) -> Goal {
    or(
        rest(n, c, t, i, e(), k),
        match separated(n + 1, t, i) {
            Some(q) => match prop_at(t, q) {
                Some((j, x)) => or(
                    rest(n, c, t, j, seq![x], k),
                    match second_prop(n + 1, t, q, j) {
                        Some((j2, x2)) => rest(n, c, t, j2, seq![x, x2], k),
                        None => none(),
                    },
                ),
                None => none(),
            },
            None => none(),
        },
    )
}

/// A flow node in a block cannot be read further where what follows the block node starts.
pub proof fn lemma_comments_over(n: int, out: bool, t: Seq<u32>, k: K)
    requires
        n >= -1,
        level(n, out, t, k),
    ensures
        over(false, n + 1, t, comments_k(t, k)),
{
    let m = comments_k(t, k);
    assert forall|j: int, x: Node|
        inside(t, j) && (glued(t, j) || (is_yaml(x) && goes_on(false, n + 1, t, j))) implies #[trigger] m(
        j,
        seq![Item::Node(x)],
    ) == none() by {
        lemma_goes_on_text(n, t, j);
    }
}

proof fn lemma_goes_on_text(n: int, t: Seq<u32>, j: int)
    requires
        n >= -1,
        inside(t, j),
        glued(t, j) || goes_on(false, n + 1, t, j),
    ensures
        after_comments(t, j) is Some ==> has_text(t, after_comments(t, j)->0) && spaces(
            t,
            after_comments(t, j)->0,
        ) > n,
{
    lemma_cend(whites(), t, j);
    if j < t.len() && is_ns_char(t[j]) {
        lemma_no_gap(n + 1, t, j);
    } else {
        if plain_next(false, n + 1, t, j) is Some {
            lemma_plain_next_separated(false, n + 1, t, j);
        }
        lemma_line_solid(t, j);
        lemma_before_break(t, j);
        if rest_of_line(t, j) is Some {
            assert(!starts_line(t, j)) by {
                assert(is_ns_char(t[j - 1]));
            }
            lemma_skip_lines(t, rest_of_line(t, j)->0);
        }
    }
}

pub proof fn lemma_scalars_refuse(n: int, t: Seq<u32>, k: K)
    requires
        n >= -1,
        absorbs_all(t, k),
    ensures
        refuses(t, then(scalars_part(n), t, k)),
{
    let v = then(scalars_part(n), t, k);
    assert forall|q: int, p: Seq<Item>| !solid(t, q) implies #[trigger] v(q, p) == none() by {
        if 0 <= q <= t.len() {
            lemma_absorbs_pre(t, k, p);
            run_block_scalars(n, t, q, pre(p, k));
        } else {
            run_none(scalars_part(n), t, q, pre(p, k));
        }
    }
}

/// Properties, with no other restriction than what they are followed by.
proof fn run_props_then(n: int, c: Ctx, t: Seq<u32>, q: int, r: P, w: K)
    requires
        0 <= q <= t.len(),
        n >= 0,
        c is BlockIn || c is BlockOut || c is FlowOut,
        apart(t, then(r, t, w)),
    ensures
        run(g_cat(p_c_ns_properties(n, c), r), t, q, w) == match prop_at(t, q) {
            Some((j, x)) => or(
                run(r, t, j, pre(seq![x], w)),
                match second_prop(n, t, q, j) {
                    Some((j2, x2)) => run(r, t, j2, pre(seq![x, x2], w)),
                    None => none(),
                },
            ),
            None => none(),
        },
{
    run_cat(p_c_ns_properties(n, c), r, t, q, w);
    run_props(c, n, t, q, then(r, t, w));
}

pub open spec fn or_props(n: int, t: Seq<u32>, q: int, r: P, w: K) -> Goal {
    match prop_at(t, q) {
        Some((j, x)) => or(
            run(r, t, j, pre(seq![x], w)),
            match second_prop(n, t, q, j) {
                Some((j2, x2)) => run(r, t, j2, pre(seq![x, x2], w)),
                None => none(),
            },
        ),
        None => none(),
    }
}

/// [199], for a node with or without properties.
proof fn run_scalar_node(n: int, c: Ctx, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= -1,
        c is BlockIn || c is BlockOut,
        absorbs_all(t, k),
    ensures
        run(p_s_l_block_scalar(n, c), t, i, k) == or(
            rest_scalar(n, t, i, e(), k),
            match separated(n + 1, t, i) {
                Some(q) => or_props(
                    n + 1,
                    t,
                    q,
                    g_cat(p_s_separate_lines(n + 1), scalars_part(n)),
                    wrapped(props_and_node(), k),
                ),
                None => none(),
            },
        ),
{
    let s = p_s_separate_lines(n + 1);
    let sc = scalars_part(n);
    let pr = p_c_ns_properties(n + 1, c);
    let w = wrapped(props_and_node(), k);
    let r = g_cat(s, sc);
    let body = g_cat(g_opt(g_cat(pr, s)), sc);
    lemma_absorbs_wrapped(props_and_node(), t, k);
    run_node(cat3(s, g_opt(g_cat(pr, s)), sc), props_and_node(), t, i, k);
    run_cat(s, body, t, i, w);
    run_cat(s, sc, t, i, w);
    let v = then(body, t, w);
    let vs = then(sc, t, w);
    lemma_scalars_refuse(n, t, w);
    assert forall|q: int, p: Seq<Item>| 0 <= q <= t.len() implies #[trigger] v(q, p) == or(
        vs(q, p),
        or_props(n + 1, t, q, r, pre(p, w)),
    ) by {
        let u = pre(p, w);
        let l = then(sc, t, u);
        lemma_absorbs_pre(t, w, p);
        run_cat(g_opt(g_cat(pr, s)), sc, t, q, u);
        run_opt(g_cat(pr, s), t, q, l);
        assert(l(q, e()) == run(sc, t, q, pre(e(), u)));
        run_cat(g_cat(pr, s), sc, t, q, u);
        run_assoc(pr, s, sc, t, q, u);
        assert forall|o: Seq<Item>| refuses(t, #[trigger] then(sc, t, pre(o, u))) by {
            lemma_absorbs_pre(t, u, o);
            lemma_scalars_refuse(n, t, pre(o, u));
        }
        lemma_scalars_refuse(n, t, u);
        lemma_sep_apart(n + 1, sc, t, u);
        run_props_then(n + 1, c, t, q, r, u);
    }
    assert(refuses(t, v)) by {
        assert forall|q: int, p: Seq<Item>| !solid(t, q) implies #[trigger] v(q, p) == none() by {
            if !(0 <= q <= t.len()) {
                run_none(body, t, q, pre(p, w));
            }
        }
    }
    run_separate_lines(n + 1, t, i, v);
    run_separate_lines(n + 1, t, i, vs);
    lemma_separated(n + 1, t, i);
}

/// Separation does not match right after a word, before one.
proof fn lemma_sep_apart(n: int, b: P, t: Seq<u32>, u: K)
    requires
        n >= 0,
        refuses(t, then(b, t, u)),
        forall|p: Seq<Item>| refuses(t, #[trigger] then(b, t, pre(p, u))),
    ensures
        apart(t, then(g_cat(p_s_separate_lines(n), b), t, u)),
{
    let s = p_s_separate_lines(n);
    let m = then(g_cat(s, b), t, u);
    assert forall|j: int, o: Seq<Item>| inside(t, j) && glued(t, j) implies #[trigger] m(j, o) == none() by {
        run_cat(s, b, t, j, pre(o, u));
        run_separate_lines(n, t, j, then(b, t, pre(o, u)));
        lemma_no_gap(n, t, j);
    }
}


/// [200], for a node with or without properties.
proof fn run_collection_node(n: int, c: Ctx, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= -1,
        c is BlockIn || c is BlockOut,
    ensures
        run(
            s_l_block_collection_with(p_s_l_block_node(), p_s_l_block_indented(), n, c),
            t,
            i,
            k,
        ) == or(
            rest_collection(n, c, t, i, e(), k),
            match separated(n + 1, t, i) {
                Some(q) => or_props(
                    n + 1,
                    t,
                    q,
                    g_cat(p_s_l_comments(), collection_part(n, c)),
                    wrapped(props_and_node(), k),
                ),
                None => none(),
            },
        ),
{
    let s = p_s_separate_lines(n + 1);
    let pr = p_c_ns_properties(n + 1, c);
    let r = g_cat(p_s_l_comments(), collection_part(n, c));
    let w = wrapped(props_and_node(), k);
    let l = then(r, t, w);
    run_node(g_cat(g_opt(g_cat(s, pr)), r), props_and_node(), t, i, k);
    run_cat(g_opt(g_cat(s, pr)), r, t, i, w);
    run_opt(g_cat(s, pr), t, i, l);
    assert(l(i, e()) == run(r, t, i, pre(e(), w)));
    run_cat(s, pr, t, i, l);
    let v = then(pr, t, l);
    assert forall|q: int, p: Seq<Item>| 0 <= q <= t.len() implies #[trigger] v(q, p) == or_props(
        n + 1,
        t,
        q,
        r,
        pre(p, w),
    ) by {
        lemma_then_pre(r, t, p, w);
        lemma_comments_apart(collection_part(n, c), t, pre(p, w));
        run_cat(pr, r, t, q, pre(p, w));
        run_props_then(n + 1, c, t, q, r, pre(p, w));
    }
    assert(refuses(t, v)) by {
        assert forall|q: int, p: Seq<Item>| !solid(t, q) implies #[trigger] v(q, p) == none() by {
            if !(0 <= q <= t.len()) {
                run_none(pr, t, q, pre(p, l));
            }
        }
    }
    run_separate_lines(n + 1, t, i, v);
    lemma_separated(n + 1, t, i);
}

proof fn lemma_comments_apart(b: P, t: Seq<u32>, u: K)
    ensures
        apart(t, then(g_cat(p_s_l_comments(), b), t, u)),
{
    let m = then(g_cat(p_s_l_comments(), b), t, u);
    assert forall|j: int, o: Seq<Item>| inside(t, j) && glued(t, j) implies #[trigger] m(j, o) == none() by {
        let v = pre(o, u);
        run_cat(p_s_l_comments(), b, t, j, v);
        lemma_comments_ends(t, j);
        lemma_no_gap(0, t, j);
        lemma_cend(whites(), t, j);
        run_none(p_s_l_comments(), t, j, then(b, t, v));
    }
}

pub proof fn run_bare(n: int, t: Seq<u32>, q: int, k: K)
    requires
        0 <= q <= t.len(),
    ensures
        run(bare_part(n), t, q, k) == (if q < t.len() && (t[q] == 0x21 || t[q] == 0x26) {
            none()
        } else {
            node_rest(false, n + 1, t, q, k)
        }),
{
    run_alt(p_c_ns_alias_node(), content_part(false, n + 1), t, q, k);
    run_alias(t, q, k);
    run_content_part(false, n + 1, t, q, k);
}

pub proof fn lemma_bare_refuses(n: int, t: Seq<u32>, k: K)
    ensures
        refuses(t, then(bare_part(n), t, k)),
{
    let v = then(bare_part(n), t, k);
    assert forall|q: int, p: Seq<Item>| !solid(t, q) implies #[trigger] v(q, p) == none() by {
        if 0 <= q <= t.len() {
            run_bare(n, t, q, pre(p, k));
        } else {
            run_none(bare_part(n), t, q, pre(p, k));
        }
    }
}

/// [197].
proof fn run_flow_in_block(n: int, out: bool, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= -1,
        level(n, out, t, k),
    ensures
        run(p_s_l_flow_in_block(n), t, i, k) == or(
            rest_flow(n, t, i, e(), k),
            match separated(n + 1, t, i) {
                Some(q) => or_props(
                    n + 1,
                    t,
                    q,
                    props_rest(false, n + 1),
                    wrapped(props_and_node(), comments_k(t, k)),
                ),
                None => none(),
            },
        ),
{
    let s = p_s_separate_lines(n + 1);
    let nd = node_part(false, n + 1);
    let cm = p_s_l_comments();
    let kc = comments_k(t, k);
    let kt = then(cm, t, k);
    let b = bare_part(n);
    let pr = p_c_ns_properties(n + 1, Ctx::FlowOut);
    let r = props_rest(false, n + 1);
    let w = wrapped(props_and_node(), kc);
    let l = then(g_cat(nd, cm), t, k);
    let vb = then(b, t, kc);
    run_cat(s, g_cat(nd, cm), t, i, k);
    run_cat(s, b, t, i, kc);
    lemma_comments_over(n, out, t, k);
    lemma_props_apart(false, n + 1, t, kc);
    lemma_comments_k(t, k);
    assert forall|q: int| 0 <= q <= t.len() implies #[trigger] l(q, e()) == or(
        vb(q, e()),
        or_props(n + 1, t, q, r, w),
    ) by {
        assert(l(q, e()) == run(g_cat(nd, cm), t, q, pre(e(), k)));
        assert(vb(q, e()) == run(b, t, q, pre(e(), kc)));
        run_cat(nd, cm, t, q, k);
        run_same(nd, nd, t, q, kt, kc);
        lemma_node_bare_or_props(n, t, q, kc);
        run_props_then(n + 1, Ctx::FlowOut, t, q, r, w);
    }
    lemma_bare_refuses(n, t, kc);
    lemma_flow_refuses(n, t, k);
    run_separate_lines(n + 1, t, i, l);
    run_separate_lines(n + 1, t, i, vb);
    lemma_separated(n + 1, t, i);
}

proof fn lemma_flow_refuses(n: int, t: Seq<u32>, k: K)
    requires
        n >= -1,
    ensures
        refuses(t, then(g_cat(node_part(false, n + 1), p_s_l_comments()), t, k)),
{
    let nd = node_part(false, n + 1);
    let a = g_cat(nd, p_s_l_comments());
    let v = then(a, t, k);
    assert forall|q: int, p: Seq<Item>| !solid(t, q) implies #[trigger] v(q, p) == none() by {
        if 0 <= q <= t.len() {
            run_cat(nd, p_s_l_comments(), t, q, pre(p, k));
            lemma_node_refuses(false, n + 1, t, q, then(p_s_l_comments(), t, pre(p, k)));
        } else {
            run_none(a, t, q, pre(p, k));
        }
    }
}

/// [161], as a node with no properties or one with some.
proof fn lemma_node_bare_or_props(n: int, t: Seq<u32>, q: int, k: K)
    requires
        0 <= q <= t.len(),
    ensures
        run(node_part(false, n + 1), t, q, k) == or(
            run(bare_part(n), t, q, k),
            run(
                g_cat(p_c_ns_properties(n + 1, Ctx::FlowOut), props_rest(false, n + 1)),
                t,
                q,
                wrapped(props_and_node(), k),
            ),
        ),
{
    let al = p_c_ns_alias_node();
    let co = content_part(false, n + 1);
    let a = g_cat(p_c_ns_properties(n + 1, Ctx::FlowOut), props_rest(false, n + 1));
    assert(node_part(false, n + 1) == g_alt(al, g_alt(co, node(a))));
    run_alt(al, g_alt(co, node(a)), t, q, k);
    run_alt(co, node(a), t, q, k);
    run_alt(al, co, t, q, k);
    run_node(a, props_and_node(), t, q, k);
    or_assoc(run(al, t, q, k), run(co, t, q, k), run(node(a), t, q, k));
}

proof fn lemma_or_props3(n: int, c: Ctx, t: Seq<u32>, q: int, k: K)
    ensures
        or(
            or_props(
                n + 1,
                t,
                q,
                g_cat(p_s_separate_lines(n + 1), scalars_part(n)),
                wrapped(props_and_node(), k),
            ),
            or(
                or_props(
                    n + 1,
                    t,
                    q,
                    g_cat(p_s_l_comments(), collection_part(n, c)),
                    wrapped(props_and_node(), k),
                ),
                or_props(
                    n + 1,
                    t,
                    q,
                    props_rest(false, n + 1),
                    wrapped(props_and_node(), comments_k(t, k)),
                ),
            ),
        ) == match prop_at(t, q) {
            Some((j, x)) => or(
                rest(n, c, t, j, seq![x], k),
                match second_prop(n + 1, t, q, j) {
                    Some((j2, x2)) => rest(n, c, t, j2, seq![x, x2], k),
                    None => none(),
                },
            ),
            None => none(),
        },
{
    if prop_at(t, q) is Some {
        let (j, x) = prop_at(t, q)->0;
        let a1 = rest_scalar(n, t, j, seq![x], k);
        let b1 = rest_collection(n, c, t, j, seq![x], k);
        let c1 = rest_flow(n, t, j, seq![x], k);
        if second_prop(n + 1, t, q, j) is Some {
            let (j2, x2) = second_prop(n + 1, t, q, j)->0;
            let a2 = rest_scalar(n, t, j2, seq![x, x2], k);
            let b2 = rest_collection(n, c, t, j2, seq![x, x2], k);
            let c2 = rest_flow(n, t, j2, seq![x, x2], k);
            assert(or(or(a1, a2), or(or(b1, b2), or(c1, c2))) =~= or(or(a1, or(b1, c1)), or(a2, or(b2, c2))));
        }
    }
}

/// [196] `s-l+block-node(n,c)`.
pub proof fn run_block_node(n: int, c: Ctx, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= -1,
        c is BlockIn || c is BlockOut,
        level(n, c is BlockOut, t, k),
    ensures
        run(block_part(n, c), t, i, k) == rest_or_props(n, c, t, i, k),
{
    let b = p_s_l_block_node();
    let d = p_s_l_block_indented();
    let x = s_l_block_node_with(b, d, n, c);
    let sc = p_s_l_block_scalar(n, c);
    let co = s_l_block_collection_with(b, d, n, c);
    let fl = p_s_l_flow_in_block(n);
    assert forall|j: int, o: Seq<Item>| 0 <= i <= j <= t.len() implies #[trigger] block_part(n, c)(
        t,
        i,
        j,
        o,
    ) == x(t, i, j, o) by {
        lemma_block_node(n, c, t, i, j, o);
    }
    run_same(block_part(n, c), x, t, i, k, k);
    run_alt(g_alt(sc, co), fl, t, i, k);
    run_alt(sc, co, t, i, k);
    run_scalar_node(n, c, t, i, k);
    run_collection_node(n, c, t, i, k);
    run_flow_in_block(n, c is BlockOut, t, i, k);
    let a1 = rest_scalar(n, t, i, e(), k);
    let b1 = rest_collection(n, c, t, i, e(), k);
    let c1 = rest_flow(n, t, i, e(), k);
    if separated(n + 1, t, i) is Some {
        let q = separated(n + 1, t, i)->0;
        lemma_or_props3(n, c, t, q, k);
        let w = wrapped(props_and_node(), k);
        let a2 = or_props(n + 1, t, q, g_cat(p_s_separate_lines(n + 1), scalars_part(n)), w);
        let b2 = or_props(n + 1, t, q, g_cat(p_s_l_comments(), collection_part(n, c)), w);
        let c2 = or_props(
            n + 1,
            t,
            q,
            props_rest(false, n + 1),
            wrapped(props_and_node(), comments_k(t, k)),
        );
        assert(or(or(or(a1, a2), or(b1, b2)), or(c1, c2)) =~= or(or(a1, or(b1, c1)), or(a2, or(b2, c2))));
    } else {
        assert(or(or(a1, b1), c1) =~= or(a1, or(b1, c1)));
    }
}

} // verus!
