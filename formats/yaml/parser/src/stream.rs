//! The stream, line by line: [202] to [211].

#[cfg(verus_only)]
use crate::after::*;
#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::block::*;
#[cfg(verus_only)]
use crate::coll::*;
#[cfg(verus_only)]
use crate::content::run_assoc;
#[cfg(verus_only)]
use crate::directive::*;
#[cfg(verus_only)]
use crate::document::*;
#[cfg(verus_only)]
use crate::entry::empty_item;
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
use crate::rest::lemma_after_comments;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use crate::scalars::lemma_absorbs_wrapped;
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

// --- States ---------------------------------------------------------------------------------------

/// The end: `out` is what was read.
pub open spec fn fin(t: Seq<u32>) -> K {
    |j: int, o: Seq<Item>| |out: Seq<Item>| j == t.len() && out == o
}

pub open spec fn more_part() -> P {
    cat3(g_plus(p_l_document_suffix()), g_star(p_l_document_prefix()), g_opt(p_l_any_document()))
}

pub open spec fn tail_item() -> P {
    alt4(
        more_part(),
        skip(|c: u32| is_c_byte_order_mark(c)),
        p_l_comment(),
        document(p_l_explicit_document()),
    )
}

pub open spec fn tail_part() -> P {
    g_star(tail_item())
}

pub open spec fn head_part() -> P {
    g_cat(g_star(p_l_document_prefix()), g_cat(g_opt(p_l_any_document()), tail_part()))
}

/// After a document.
pub open spec fn tail_k(t: Seq<u32>) -> K {
    then(tail_part(), t, fin(t))
}

/// Before a document, where directives can come.
pub open spec fn head_k(t: Seq<u32>) -> K {
    then(head_part(), t, fin(t))
}

/// After the root of the document that follows the documents `o`: its directives are among the items given.
pub open spec fn doc_k(t: Seq<u32>, o: Seq<Item>) -> K {
    wrapped(directives_and_node(), pre(o, tail_k(t)))
}

/// After one directive or more.
pub open spec fn dirs_k(t: Seq<u32>, o: Seq<Item>) -> K {
    then(g_cat(g_star(p_l_directive()), p_l_explicit_document()), t, doc_k(t, o))
}

// --- Order ----------------------------------------------------------------------------------------

pub open spec fn le(a: Goal, b: Goal) -> bool {
    forall|out: Seq<Item>| #[trigger] a(out) ==> b(out)
}

proof fn lemma_le(a: Goal, b: Goal)
    requires
        le(a, b),
    ensures
        or(a, b) == b,
        or(b, a) == b,
{
    assert(or(a, b) =~= b);
    assert(or(b, a) =~= b);
}

proof fn lemma_le_trans(a: Goal, b: Goal, c: Goal)
    requires
        le(a, b),
        le(b, c),
    ensures
        le(a, c),
{
    assert forall|out: Seq<Item>| #[trigger] a(out) implies c(out) by {
        assert(b(out));
    }
}

proof fn lemma_le_both(a: Goal, b: Goal)
    requires
        le(a, b),
        le(b, a),
    ensures
        a == b,
{
    assert forall|out: Seq<Item>| #[trigger] a(out) == b(out) by {}
    assert(a =~= b);
}

proof fn lemma_le_or(a: Goal, b: Goal)
    ensures
        le(a, or(a, b)),
        le(b, or(a, b)),
{
}

/// One more of a repetition, before the rest of it, adds nothing.
proof fn lemma_star_takes(a: P, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        forall|x: Seq<Item>| #[trigger] a(t, i, i, x) ==> x == e(),
    ensures
        le(run(a, t, i, then(g_star(a), t, k)), run(g_star(a), t, i, k)),
{
    run_star(a, t, i, k);
    let l = run(a, t, i, then(g_star(a), t, k));
    let r = run(g_star(a), t, i, k);
    reveal(run);
    assert forall|out: Seq<Item>| #[trigger] l(out) implies r(out) by {
        let (j, o) = choose|j: int, o: Seq<Item>|
            0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) && then(g_star(a), t, k)(j, o)(out);
        if j > i {
            assert(again(a, t, i, k)(j, o)(out));
            assert(run(a, t, i, again(a, t, i, k))(out));
        } else {
            assert(pre(e(), k) == k);
        }
    }
}

proof fn lemma_comment_silent()
    ensures
        silent(p_l_document_prefix()),
        silent(p_l_comment()),
{
    let bom = skip(|c: u32| is_c_byte_order_mark(c));
    let c = p_l_comment();
    let tx = p_c_nb_comment_text();
    lemma_silent_star(skip(nbs()));
    assert(tx == g_cat(ch('#'), g_star(skip(nbs()))));
    lemma_silent_cat(ch('#'), g_star(skip(nbs())));
    let sp = p_s_separate_in_line();
    let ws = |c: u32| is_s_white(c);
    lemma_silent_star(skip(ws));
    lemma_silent_cat(skip(ws), g_star(skip(ws)));
    assert(silent(sp));
    assert(silent(p_b_break())) by {
        assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] p_b_break()(t, i, j, o) implies o.len()
            == 0 by {
            lemma_b_break_emits_nothing(t, i);
        }
    }
    assert(silent(p_b_comment()));
    lemma_silent_cat(g_opt(tx), p_b_comment());
    lemma_silent_cat(sp, g_cat(g_opt(tx), p_b_comment()));
    assert(silent(c));
    lemma_silent_star(c);
    lemma_silent_cat(g_opt(bom), g_star(c));
}

proof fn lemma_silent_star(a: P)
    requires
        silent(a),
    ensures
        silent(g_star(a)),
{
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] g_star(a)(t, i, j, o) implies o.len()
        == 0 by {
        lemma_silent_reps(a, t, i, j, o);
    }
}

proof fn lemma_silent_reps(a: P, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        silent(a),
        in_g_star(a, t, i, j, o),
    ensures
        o.len() == 0,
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
        lemma_silent_reps(a, t, k, j, o.skip(n));
    }
}

// --- After a document -----------------------------------------------------------------------------

/// The end of a document at `i`, and where the next line with text is.
pub open spec fn suffix_at(t: Seq<u32>, i: int) -> Option<int> {
    if lit_at(t, i, dots()) {
        after_comments(t, i + 3)
    } else {
        None
    }
}

proof fn run_suffix(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        absorbs(t, k),
    ensures
        run(p_l_document_suffix(), t, i, k) == match suffix_at(t, i) {
            Some(q) => k(q, e()),
            None => none(),
        },
{
    let l = then(p_s_l_comments(), t, k);
    lemma_markers();
    run_cat(p_c_document_end(), p_s_l_comments(), t, i, k);
    run_lit(dots(), t, i, l);
    if lit_at(t, i, dots()) {
        run_s_l_comments(t, i + 3, k);
        assert(l(i + 3, e()) == run(p_s_l_comments(), t, i + 3, pre(e(), k)));
    }
}

proof fn run_no_suffix(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        !lit_at(t, i, dots()),
    ensures
        run(p_l_document_suffix(), t, i, k) == none(),
{
    lemma_markers();
    run_cat(p_c_document_end(), p_s_l_comments(), t, i, k);
    run_lit(dots(), t, i, then(p_s_l_comments(), t, k));
}

proof fn run_no_explicit(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        !lit_at(t, i, dashes()),
    ensures
        run(p_l_explicit_document(), t, i, k) == none(),
{
    let r = g_alt(p_l_bare_document(), e_node_comments());
    lemma_markers();
    run_cat(p_c_directives_end(), r, t, i, k);
    run_lit(dashes(), t, i, then(r, t, k));
}

/// A line that has no more than a comment.
proof fn lemma_blank_starts(t: Seq<u32>, p: int)
    requires
        0 <= p < t.len(),
        rest_of_line(t, p) is Some,
    ensures
        !lit_at(t, p, dots()),
        !lit_at(t, p, dashes()),
        !is_c_byte_order_mark(t[p]),
        t[p] != 0x25,
{
    lemma_cend(whites(), t, p);
    if lit_at(t, p, dots()) {
        assert(dots()[0] == t[p + 0]);
    }
    if lit_at(t, p, dashes()) {
        assert(dashes()[0] == t[p + 0]);
    }
    assert(is_s_white(t[p]) || t[p] == 0x23 || is_b_char(t[p]));
}

/// The first step of `tail_k`.
proof fn lemma_tail_step(t: Seq<u32>, p: int, o: Seq<Item>)
    requires
        line_or_end(t, p),
    ensures
        tail_k(t)(p, o) == or(
            fin(t)(p, o),
            or(
                run(g_plus(p_l_document_suffix()), t, p, pre(o, head_k(t))),
                or(
                    when(
                        p < t.len() && is_c_byte_order_mark(t[p]),
                        tail_k(t)(p + 1, o),
                    ),
                    or(
                        match rest_of_line(t, p) {
                            Some(q) => when(q > p, tail_k(t)(q, o)),
                            None => none(),
                        },
                        run(p_l_explicit_document(), t, p, doc_k(t, o)),
                    ),
                ),
            ),
        ),
{
    let f = pre(o, fin(t));
    let a = tail_item();
    let g = again(a, t, p, f);
    let tk = pre(o, tail_k(t));
    let bc = |c: u32| is_c_byte_order_mark(c);
    let ex = p_l_explicit_document();
    let mo = more_part();
    assert(o + e() =~= o);
    assert forall|j: int, x: Seq<Item>| #[trigger] g(j, x) == when(j > p, tk(j, x)) by {
        pre_pre(o, x, fin(t));
    }
    run_star(a, t, p, f);
    run_alt(mo, g_alt(skip(bc), g_alt(p_l_comment(), document(ex))), t, p, g);
    run_alt(skip(bc), g_alt(p_l_comment(), document(ex)), t, p, g);
    run_alt(p_l_comment(), document(ex), t, p, g);
    run_skip(bc, t, p, g);
    run_l_comment(t, p, g);
    lemma_markers();
    let dn = directives_and_node();
    assert forall|x: Seq<Item>| !#[trigger] document(ex)(t, p, p, x) by {
        lemma_explicit_moves(t, p);
    }
    run_same(document(ex), document(ex), t, p, g, tk);
    run_node(ex, dn, t, p, tk);
    assert forall|x: Seq<Item>| !#[trigger] mo(t, p, p, x) by {
        lemma_more_moves(t, p, x);
    }
    run_same(mo, mo, t, p, g, tk);
    let sp = g_star(p_l_document_prefix());
    let oa = g_opt(p_l_any_document());
    let su = g_plus(p_l_document_suffix());
    let r = g_cat(sp, oa);
    run_cat(su, r, t, p, tk);
    let x1 = then(r, t, tk);
    let x2 = pre(o, head_k(t));
    assert forall|j: int, x: Seq<Item>| 0 <= j <= t.len() implies #[trigger] x1(j, x) == x2(j, x) by {
        // Both read a prefix, a document or none, and the rest.
        let y = pre(x, f);
        pre_pre(o, x, fin(t));
        pre_pre(o, x, tail_k(t));
        lemma_then_pre(tail_part(), t, o + x, fin(t));
        run_cat(r, tail_part(), t, j, y);
        run_assoc(sp, oa, tail_part(), t, j, y);
    }
    run_same(su, su, t, p, x1, x2);
    if rest_of_line(t, p) is Some {
        assert(o + e() =~= o);
    }
}

proof fn lemma_explicit_moves(t: Seq<u32>, p: int)
    ensures
        forall|x: Seq<Item>| !#[trigger] document(p_l_explicit_document())(t, p, p, x),
{
    lemma_markers();
    let r = g_alt(p_l_bare_document(), e_node_comments());
    let l = g_lit::<Item>(dashes());
    assert forall|x: Seq<Item>| !#[trigger] g_cat(l, r)(t, p, p, x) by {}
}

proof fn lemma_more_moves(t: Seq<u32>, p: int, x: Seq<Item>)
    ensures
        !more_part()(t, p, p, x),
{
    lemma_markers();
    let l = g_lit::<Item>(dots());
    let s = p_l_document_suffix();
    assert forall|x: Seq<Item>| !#[trigger] s(t, p, p, x) by {}
    assert forall|x: Seq<Item>| !#[trigger] g_plus(s)(t, p, p, x) by {}
}

/// Comments and blank lines after a document are passed over.
pub proof fn lemma_tail_blank(t: Seq<u32>, p: int, o: Seq<Item>)
    requires
        line_or_end(t, p),
        rest_of_line(t, p) is Some,
    ensures
        tail_k(t)(p, o) == tail_k(t)(rest_of_line(t, p)->0, o),
{
    lemma_before_break(t, p);
    if p < t.len() {
        let s = p_l_document_suffix();
        let h = pre(o, head_k(t));
        lemma_tail_step(t, p, o);
        lemma_blank_starts(t, p);
        run_cat(s, g_star(s), t, p, h);
        run_no_suffix(t, p, then(g_star(s), t, h));
        run_no_explicit(t, p, doc_k(t, o));
        assert(fin(t)(p, o) =~= none());
    }
}

/// The end of the text after a document.
pub proof fn lemma_tail_end(t: Seq<u32>, o: Seq<Item>)
    ensures
        tail_k(t)(t.len() as int, o) == fin(t)(t.len() as int, o),
{
    let p = t.len() as int;
    let s = p_l_document_suffix();
    let h = pre(o, head_k(t));
    lemma_tail_step(t, p, o);
    lemma_before_break(t, p);
    run_cat(s, g_star(s), t, p, h);
    run_no_suffix(t, p, then(g_star(s), t, h));
    run_no_explicit(t, p, doc_k(t, o));
}


// --- The text of a document -----------------------------------------------------------------------

/// `t` can be cut at `x`: at its end, or before a line that starts with a marker.
pub open spec fn cut_at(t: Seq<u32>, x: int) -> bool {
    x == t.len() || (0 <= x < t.len() && starts_line(t, x) && (t[x] == 0x2D || t[x] == 0x2E))
}

pub proof fn lemma_limit_cut(t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        i <= limit(t, i),
        cut_at(t, limit(t, i)),
{
    lemma_limit(t, i);
    let x = limit(t, i);
    if x < t.len() {
        assert(dashes()[0] == 0x2D && dots()[0] == 0x2E);
        assert(t[x] == t[x + 0]);
    }
}

pub proof fn lemma_take_starts(t: Seq<u32>, x: int, i: int)
    requires
        cut_at(t, x),
        0 <= i <= x,
    ensures
        starts_line(t.take(x), i) == starts_line(t, i),
    decreases i,
{
    if i > 0 {
        lemma_take_starts(t, x, i - 1);
    }
}

pub proof fn lemma_take_cend(c: spec_fn(u32) -> bool, t: Seq<u32>, x: int, i: int)
    requires
        0 <= i <= x <= t.len(),
        cend(c, t, i) <= x,
    ensures
        cend(c, t.take(x), i) == cend(c, t, i),
    decreases x - i,
{
    lemma_cend(c, t, i);
    if i < x && c(t[i]) {
        lemma_take_cend(c, t, x, i + 1);
    }
}

pub proof fn lemma_take_spaces(t: Seq<u32>, x: int, i: int)
    requires
        cut_at(t, x),
        0 <= i <= x,
    ensures
        spaces(t.take(x), i) == spaces(t, i),
    decreases x - i,
{
    if i < x {
        lemma_take_spaces(t, x, i + 1);
    }
}

/// The lines before a cut are the same.
pub proof fn lemma_take_line(t: Seq<u32>, x: int, i: int)
    requires
        cut_at(t, x),
        0 <= i <= x,
    ensures
        starts_line(t.take(x), i) == starts_line(t, i),
        spaces(t.take(x), i) == spaces(t, i),
        wend(t.take(x), i) == wend(t, i) <= x,
        i < x ==> rest_of_line(t.take(x), i) == rest_of_line(t, i) && (rest_of_line(t, i) is Some
            ==> rest_of_line(t, i)->0 <= x),
        i == x < t.len() ==> rest_of_line(t, i) is None,
{
    let s = t.take(x);
    let w = wend(t, i);
    lemma_take_starts(t, x, i);
    lemma_take_spaces(t, x, i);
    lemma_cend(whites(), t, i);
    lemma_take_cend(whites(), t, x, i);
    lemma_before_break(t, i);
    if i < x && hash_at(t, i, w) {
        lemma_cend(nbs(), t, w + 1);
        if x < t.len() {
            assert(!nbs()(t[x - 1]));
        }
        lemma_take_cend(nbs(), t, x, w + 1);
    }
}

pub proof fn lemma_take_skip(t: Seq<u32>, x: int, i: int)
    requires
        cut_at(t, x),
        0 <= i <= x,
    ensures
        skip_lines(t.take(x), i) == skip_lines(t, i) <= x,
        i < x ==> after_comments(t.take(x), i) == after_comments(t, i),
    decreases x - i,
{
    lemma_take_line(t, x, i);
    if i < x && rest_of_line(t, i) is Some {
        lemma_before_break(t, i);
        lemma_take_skip(t, x, rest_of_line(t, i)->0);
    }
    if i == x {
        assert(skip_lines(t.take(x), i) == i);
    }
}

/// `k`, from `i` on.
pub open spec fn from(i: int, k: K) -> K {
    |j: int, o: Seq<Item>| when(j >= i, k(j, o))
}

/// What can follow a document: no line of its text.
pub open spec fn after_doc(t: Seq<u32>, k: K) -> bool {
    &&& absorbs_all(t, k)
    &&& forall|p: int, o: Seq<Item>|
        line_or_end(t, p) && p < t.len() && rest_of_line(t, p) is None && !is_c_byte_order_mark(t[p])
            && !forbidden(t, p) ==> #[trigger] k(p, o) == none()
}

pub proof fn lemma_doc_level(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        after_doc(t, k),
    ensures
        level(-1, false, t.take(limit(t, i)), from(i, k)),
{
    let x = limit(t, i);
    let s = t.take(x);
    let m = from(i, k);
    lemma_limit_cut(t, i);
    lemma_limit(t, i);
    assert forall|p: int, o: Seq<Item>|
        0 <= p <= s.len() && (starts_line(s, p) || p == s.len()) && rest_of_line(s, p) is Some implies or(
        #[trigger] m(p, o),
        m(rest_of_line(s, p)->0, o),
    ) == m(rest_of_line(s, p)->0, o) by {
        lemma_take_line(t, x, p);
        lemma_before_break(s, p);
        if p < x {
            assert(or(k(p, o), k(rest_of_line(t, p)->0, o)) == k(rest_of_line(t, p)->0, o));
        }
    }
    assert forall|p: int, o: Seq<Item>| has_text(s, p) && spaces(s, p) > -1 implies #[trigger] m(p, o)
        == none() by {
        lemma_cend(whites(), s, p);
        lemma_line_solid(s, p);
        lemma_take_line(t, x, p);
    }
}

proof fn lemma_marker_gap(s: Seq<u32>, t: Seq<u32>, p: int)
    requires
        s == dashes() || s == dots(),
        lit_at(t, p, s),
    ensures
        p + 3 <= t.len(),
        !starts_line(t, p + 3),
        after_comments(t, p + 3) is Some ==> marker(s, t, p),
        !marker(s, t, p) ==> no_gap(t, p + 3),
        !solid(t, p + 3) || !marker(s, t, p),
{
    assert(s[2] == t[p + 2]);
    lemma_cend(whites(), t, p + 3);
}

/// `---` and the root of its document.
pub open spec fn explicit_goal(t: Seq<u32>, p: int, k: K) -> Goal {
    let j = p + 3;
    let s = t.take(limit(t, j));
    when(
        lit_at(t, p, dashes()),
        node_goal(-1, Ctx::BlockIn, s, j, e(), true, false, from(j, k)),
    )
}

/// The root of a document that starts at `p` with no `---`.
pub open spec fn bare_goal(t: Seq<u32>, p: int, k: K) -> Goal {
    node_goal(-1, Ctx::BlockIn, t.take(limit(t, p)), p, e(), false, false, from(p, k))
}

proof fn run_bare(t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        after_doc(t, k),
    ensures
        run(p_l_bare_document(), t, p, k) == bare_goal(t, p, k),
{
    let s = t.take(limit(t, p));
    let b = block_part(-1, Ctx::BlockIn);
    lemma_limit(t, p);
    run_bare_document(t, p, k);
    run_same(b, b, s, p, k, from(p, k));
    lemma_doc_level(t, p, k);
    run_node_after(-1, Ctx::BlockIn, s, p, from(p, k));
}

pub proof fn run_explicit(t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        after_doc(t, k),
    ensures
        run(p_l_explicit_document(), t, p, k) == explicit_goal(t, p, k),
{
    let r = g_alt(p_l_bare_document(), e_node_comments());
    lemma_markers();
    run_cat(p_c_directives_end(), r, t, p, k);
    run_lit(dashes(), t, p, then(r, t, k));
    if lit_at(t, p, dashes()) {
        let j = p + 3;
        let x = limit(t, j);
        let s = t.take(x);
        assert(then(r, t, k)(j, e()) == run(r, t, j, pre(e(), k)));
        run_alt(p_l_bare_document(), e_node_comments(), t, j, k);
        run_bare(t, j, k);
        run_e_node_comments(t, j, k);
        lemma_limit(t, j);
        lemma_limit_cut(t, j);
        lemma_marker_gap(dashes(), t, p);
        lemma_after_comments(t, j);
        if j < x {
            lemma_take_skip(t, x, j);
        } else {
            assert(j == t.len());
            assert(s =~= t);
        }
        let a = after(-1, Ctx::BlockIn, s, j, e(), from(j, k));
        let c = comments_k(t, k)(j, seq![empty_item()]);
        assert(comments_k(s, from(j, k))(j, seq![empty_item()]) == c);
    }
}

proof fn run_explicit_gap(t: Seq<u32>, p: int, k: K)
    requires
        0 <= p <= t.len(),
        !marker(dashes(), t, p),
    ensures
        run(p_l_explicit_document(), t, p, k) == none(),
{
    if !lit_at(t, p, dashes()) {
        run_no_explicit(t, p, k);
        return;
    }
    let r = g_alt(p_l_bare_document(), e_node_comments());
    let j = p + 3;
    let x = limit(t, j);
    let s = t.take(x);
    lemma_markers();
    lemma_marker_gap(dashes(), t, p);
    run_cat(p_c_directives_end(), r, t, p, k);
    run_lit(dashes(), t, p, then(r, t, k));
    assert(then(r, t, k)(j, e()) == run(r, t, j, pre(e(), k)));
    run_alt(p_l_bare_document(), e_node_comments(), t, j, k);
    lemma_node_gap(-1, Ctx::BlockIn, t, j, k);
    run_bare_document(t, j, k);
    lemma_limit(t, j);
    lemma_limit_cut(t, j);
    assert(j < x);
    lemma_take_skip(t, x, j);
    lemma_take_line(t, x, j);
    lemma_node_gap(-1, Ctx::BlockIn, s, j, k);
}

/// Text after a document, with no `---` or `...` before it.
pub proof fn lemma_tail_text(t: Seq<u32>, p: int, o: Seq<Item>)
    requires
        line_or_end(t, p),
        p < t.len(),
        rest_of_line(t, p) is None,
        !is_c_byte_order_mark(t[p]),
        !forbidden(t, p),
    ensures
        tail_k(t)(p, o) == none(),
{
    let s = p_l_document_suffix();
    let h = pre(o, head_k(t));
    let l = then(g_star(s), t, h);
    lemma_tail_step(t, p, o);
    run_cat(s, g_star(s), t, p, h);
    if lit_at(t, p, dots()) {
        lemma_marker_gap(dots(), t, p);
        lemma_markers();
        run_cat(p_c_document_end(), p_s_l_comments(), t, p, l);
        run_lit(dots(), t, p, then(p_s_l_comments(), t, l));
        lemma_comments_none(t, p + 3, pre(e(), l));
    } else {
        run_no_suffix(t, p, l);
    }
    run_explicit_gap(t, p, doc_k(t, o));
    assert(fin(t)(p, o) =~= none());
}

pub proof fn lemma_doc_k(t: Seq<u32>, ds: Seq<Item>, o: Seq<Item>)
    ensures
        after_doc(t, pre(ds, doc_k(t, o))),
        after_doc(t, doc_k(t, o)),
{
    let k = tail_k(t);
    let w = directives_and_node();
    assert forall|i: int, x: Seq<Item>|
        0 <= i <= t.len() && (starts_line(t, i) || i == t.len()) && rest_of_line(t, i) is Some implies or(
        #[trigger] k(i, x),
        k(rest_of_line(t, i)->0, x),
    ) == k(rest_of_line(t, i)->0, x) by {
        lemma_tail_blank(t, i, x);
    }
    lemma_absorbs_pre(t, k, o);
    lemma_absorbs_wrapped(w, t, pre(o, k));
    lemma_absorbs_pre(t, doc_k(t, o), ds);
    assert forall|p: int, x: Seq<Item>|
        line_or_end(t, p) && p < t.len() && rest_of_line(t, p) is None && !is_c_byte_order_mark(t[p])
            && !forbidden(t, p) implies #[trigger] doc_k(t, o)(p, x) == none() by {
        assert forall|y: Item| #[trigger] pre(o, k)(p, seq![y]) == none() by {
            lemma_tail_text(t, p, o + seq![y]);
        }
        lemma_none_wrapped_one(w, pre(o, k), p, x);
    }
}


// --- Before a document ----------------------------------------------------------------------------

/// A document or none, and the rest of the stream.
pub open spec fn any_goal(t: Seq<u32>, p: int, o: Seq<Item>) -> Goal {
    or(tail_k(t)(p, o), run(p_l_any_document(), t, p, pre(o, tail_k(t))))
}

/// What a prefix is followed by.
pub open spec fn prefix_k(t: Seq<u32>, o: Seq<Item>) -> K {
    then(g_cat(g_opt(p_l_any_document()), tail_part()), t, pre(o, fin(t)))
}

proof fn lemma_head_is(t: Seq<u32>, p: int, o: Seq<Item>)
    requires
        0 <= p <= t.len(),
    ensures
        head_k(t)(p, o) == run(g_star(p_l_document_prefix()), t, p, prefix_k(t, o)),
        prefix_k(t, o)(p, e()) == any_goal(t, p, o),
        le(any_goal(t, p, o), head_k(t)(p, o)),
{
    let f = pre(o, fin(t));
    let oa = g_opt(p_l_any_document());
    run_cat(g_star(p_l_document_prefix()), g_cat(oa, tail_part()), t, p, f);
    assert(prefix_k(t, o)(p, e()) == run(g_cat(oa, tail_part()), t, p, pre(e(), f)));
    run_cat(oa, tail_part(), t, p, f);
    lemma_then_pre(tail_part(), t, o, fin(t));
    run_opt(p_l_any_document(), t, p, pre(o, tail_k(t)));
    assert(o + e() =~= o);
    run_star(p_l_document_prefix(), t, p, prefix_k(t, o));
}

/// Comments, and then more prefixes, are as many prefixes.
proof fn lemma_comments_prefix(t: Seq<u32>, q: int, u: K)
    requires
        0 <= q <= t.len(),
    ensures
        run(g_star(p_l_comment()), t, q, then(g_star(p_l_document_prefix()), t, u)) == run(
            g_star(p_l_document_prefix()),
            t,
            q,
            u,
        ),
{
    let pf = p_l_document_prefix();
    let sc = g_star(p_l_comment());
    let bom = skip(|c: u32| is_c_byte_order_mark(c));
    let h = then(g_star(pf), t, u);
    let a = run(sc, t, q, h);
    let b = run(g_star(pf), t, q, u);
    lemma_comment_silent();
    assert forall|x: Seq<Item>| #[trigger] pf(t, q, q, x) implies x == e() by {
        assert(x =~= e());
    }
    lemma_star_takes(pf, t, q, u);
    run_cat(g_opt(bom), sc, t, q, h);
    run_opt(bom, t, q, then(sc, t, h));
    assert(then(sc, t, h)(q, e()) == run(sc, t, q, pre(e(), h)));
    assert(run(pf, t, q, h) == or(a, run(bom, t, q, then(sc, t, h))));
    lemma_le_or(a, run(bom, t, q, then(sc, t, h)));
    lemma_le_trans(a, run(pf, t, q, h), b);
    run_star(p_l_comment(), t, q, h);
    assert(h(q, e()) == run(g_star(pf), t, q, pre(e(), u)));
    lemma_le_or(b, run(p_l_comment(), t, q, again(p_l_comment(), t, q, h)));
    lemma_le_both(a, b);
}

/// The first step of `head_k`.
proof fn lemma_head_step(t: Seq<u32>, p: int, o: Seq<Item>)
    requires
        line_or_end(t, p),
    ensures
        head_k(t)(p, o) == or(
            any_goal(t, p, o),
            or(
                match rest_of_line(t, p) {
                    Some(q) => when(q > p, head_k(t)(q, o)),
                    None => none(),
                },
                when(p < t.len() && is_c_byte_order_mark(t[p]), head_k(t)(p + 1, o)),
            ),
        ),
{
    let pf = p_l_document_prefix();
    let co = p_l_comment();
    let sc = g_star(co);
    let bc = |c: u32| is_c_byte_order_mark(c);
    let u = prefix_k(t, o);
    let g = again(pf, t, p, u);
    let h = then(g_star(pf), t, u);
    let c = then(sc, t, g);
    lemma_head_is(t, p, o);
    lemma_before_break(t, p);
    run_star(pf, t, p, u);
    run_cat(g_opt(skip(bc)), sc, t, p, g);
    run_opt(skip(bc), t, p, c);
    run_skip(bc, t, p, c);
    assert(c(p, e()) == run(sc, t, p, pre(e(), g)));
    run_star(co, t, p, g);
    let a = again(co, t, p, g);
    run_l_comment(t, p, a);
    if rest_of_line(t, p) is Some && rest_of_line(t, p)->0 > p {
        let q = rest_of_line(t, p)->0;
        assert(a(q, e()) == run(sc, t, q, pre(e(), g)));
        run_same(sc, sc, t, q, g, h);
        lemma_comments_prefix(t, q, u);
        lemma_head_is(t, q, o);
    }
    if p < t.len() && bc(t[p]) {
        assert(c(p + 1, e()) == run(sc, t, p + 1, pre(e(), g)));
        run_same(sc, sc, t, p + 1, g, h);
        lemma_comments_prefix(t, p + 1, u);
        lemma_head_is(t, p + 1, o);
    }
}

proof fn run_no_directive(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        !(i < t.len() && t[i] == 0x25),
    ensures
        run(p_l_directive(), t, i, k) == none(),
{
    let r = g_cat(
        g_alt(p_ns_yaml_directive(), g_alt(p_ns_tag_directive(), p_ns_reserved_directive())),
        p_s_l_comments(),
    );
    run_cat(ch('%'), r, t, i, k);
    run_ch('%', t, i, then(r, t, k));
}

proof fn run_any(t: Seq<u32>, p: int, o: Seq<Item>)
    requires
        0 <= p <= t.len(),
    ensures
        run(p_l_any_document(), t, p, pre(o, tail_k(t))) == or(
            run(p_l_directive(), t, p, dirs_k(t, o)),
            or(explicit_goal(t, p, doc_k(t, o)), bare_goal(t, p, doc_k(t, o))),
        ),
{
    let d = p_l_directive();
    let ex = p_l_explicit_document();
    let ba = p_l_bare_document();
    let k = doc_k(t, o);
    let dd = p_l_directive_document();
    run_node(g_alt(dd, g_alt(ex, ba)), directives_and_node(), t, p, pre(o, tail_k(t)));
    run_alt(dd, g_alt(ex, ba), t, p, k);
    run_alt(ex, ba, t, p, k);
    lemma_doc_k(t, e(), o);
    run_explicit(t, p, k);
    run_bare(t, p, k);
    run_assoc(d, g_star(d), ex, t, p, k);
    run_cat(d, g_cat(g_star(d), ex), t, p, k);
}

/// A document cannot start on a line with no text, or at a marker.
proof fn lemma_bare_none(t: Seq<u32>, p: int, k: K)
    requires
        line_or_end(t, p),
        after_doc(t, k),
        p == t.len() || is_c_byte_order_mark(t[p]) || forbidden(t, p) || t[p] == 0x25,
    ensures
        bare_goal(t, p, k) == none(),
{
    let x = limit(t, p);
    let s = t.take(x);
    let m = from(p, k);
    let c = Ctx::BlockIn;
    lemma_limit(t, p);
    lemma_limit_cut(t, p);
    lemma_doc_level(t, p, k);
    lemma_node_next(-1, c, s, p, e(), false, false, m);
    lemma_take_line(t, x, p);
    if p < x {
        assert(s[p] == t[p]);
        lemma_cend(whites(), s, p);
        assert(rest_of_line(s, p) is None);
        assert(skip_lines(s, p) == p);
        if t[p] == 0x25 {
            assert(solid(s, p));
            assert(spaces(s, p) == 0);
            assert(wend(s, p) == p);
            assert(content_rest(
                false,
                0,
                s,
                p,
                node_or_key(s, Some(e()), e(), key_if(Some(0int), s, p, with_items(e(), m)), m),
            ) == none());
        } else {
            assert(!solid(s, p));
        }
    } else {
        assert(rest_of_line(s, p) == Some(p));
        assert(skip_lines(s, p) == p);
        assert(!solid(s, wend(s, p)));
    }
}

proof fn lemma_bare_blank(t: Seq<u32>, p: int, k: K)
    requires
        line_or_end(t, p),
        p < t.len(),
        after_doc(t, k),
        rest_of_line(t, p) is Some,
    ensures
        bare_goal(t, p, k) == bare_goal(t, rest_of_line(t, p)->0, k),
{
    let q = rest_of_line(t, p)->0;
    let x = limit(t, p);
    let s = t.take(x);
    let m = from(p, k);
    let c = Ctx::BlockIn;
    let b = block_part(-1, c);
    lemma_before_break(t, p);
    lemma_limit(t, p);
    lemma_limit_cut(t, p);
    lemma_same_limit(t, p);
    lemma_take_line(t, x, p);
    run_bare(t, q, k);
    run_bare_document(t, q, k);
    run_same(b, b, s, q, k, m);
    lemma_doc_level(t, p, k);
    run_node_after(-1, c, s, q, m);
    lemma_node_next(-1, c, s, q, e(), false, false, m);
    lemma_node_next(-1, c, s, p, e(), false, false, m);
    lemma_before_break(s, p);
    lemma_after_comments(s, q);
    lemma_after_comments(s, p);
    assert(after_comments(s, p) == after_comments(s, q)) by {
        if !starts_line(s, q) {
            assert(q == s.len());
            assert(rest_of_line(s, q) == Some(q)) by {
                lemma_cend(whites(), s, q);
            }
        }
    }
}

/// A line with no more than a comment has no marker.
proof fn lemma_same_limit(t: Seq<u32>, p: int)
    requires
        line_or_end(t, p),
        p < t.len(),
        rest_of_line(t, p) is Some,
    ensures
        limit(t, p) == limit(t, rest_of_line(t, p)->0),
{
    let q = rest_of_line(t, p)->0;
    let b = before_break(t, p);
    let w = wend(t, p);
    lemma_before_break(t, p);
    lemma_cend(whites(), t, p);
    if hash_at(t, p, w) {
        lemma_cend(nbs(), t, w + 1);
    }
    lemma_blank_starts(t, p);
    assert forall|k: int| p <= k < q implies !#[trigger] forbidden(t, k) by {
        if k == p {
            if forbidden(t, p) {
                assert(lit_at(t, p, dashes()) || lit_at(t, p, dots()));
            }
        } else if starts_line(t, k) {
            let y = t[k - 1];
            if k - 1 < w {
                assert(whites()(t[k - 1]));
            } else if k - 1 < b {
                assert(k - 1 == w || nbs()(t[k - 1]));
            } else {
                assert(k - 1 == b && q == b + 2);
            }
        }
    }
    lemma_limit_moves(t, p, q);
}

proof fn lemma_limit_moves(t: Seq<u32>, p: int, q: int)
    requires
        0 <= p <= q <= t.len(),
        forall|k: int| p <= k < q ==> !#[trigger] forbidden(t, k),
    ensures
        limit(t, p) == limit(t, q),
    decreases q - p,
{
    if p < q {
        assert(!forbidden(t, p));
        lemma_limit_moves(t, p + 1, q);
    }
}

pub proof fn lemma_head_blank(t: Seq<u32>, p: int, o: Seq<Item>)
    requires
        line_or_end(t, p),
        rest_of_line(t, p) is Some,
    ensures
        head_k(t)(p, o) == head_k(t)(rest_of_line(t, p)->0, o),
{
    let q = rest_of_line(t, p)->0;
    lemma_before_break(t, p);
    if p < t.len() {
        let k = doc_k(t, o);
        lemma_head_step(t, p, o);
        lemma_blank_starts(t, p);
        lemma_tail_blank(t, p, o);
        run_any(t, p, o);
        run_any(t, q, o);
        run_no_directive(t, p, dirs_k(t, o));
        lemma_doc_k(t, e(), o);
        lemma_bare_blank(t, p, k);
        lemma_head_is(t, q, o);
        assert(le(any_goal(t, p, o), any_goal(t, q, o)));
        lemma_le(any_goal(t, p, o), head_k(t)(q, o));
    }
}


// --- The lines of a stream ------------------------------------------------------------------------

/// The state on a line that is not blank, given whether directives can come.
pub open spec fn line_goal(head: bool, t: Seq<u32>, p: int, o: Seq<Item>) -> Goal {
    if head {
        head_k(t)(p, o)
    } else {
        tail_k(t)(p, o)
    }
}

/// The same, from what is there.
pub open spec fn line_next(head: bool, t: Seq<u32>, p: int, o: Seq<Item>) -> Goal {
    if p >= t.len() {
        fin(t)(p, o)
    } else if is_c_byte_order_mark(t[p]) {
        line_goal(head, t, p + 1, o)
    } else if marker(dots(), t, p) {
        match after_comments(t, p + 3) {
            Some(q) => head_k(t)(q, o),
            None => none(),
        }
    } else if marker(dashes(), t, p) {
        explicit_goal(t, p, doc_k(t, o))
    } else if !head {
        none()
    } else if t[p] == 0x25 {
        match directive_at(t, p + 1) {
            Some((j, d)) => comments_k(t, dirs_k(t, o))(j, seq![Item::Directive(d)]),
            None => none(),
        }
    } else {
        bare_goal(t, p, doc_k(t, o))
    }
}

proof fn lemma_head_absorbs(t: Seq<u32>, o: Seq<Item>)
    ensures
        absorbs_all(t, head_k(t)),
        absorbs_all(t, pre(o, head_k(t))),
{
    let k = head_k(t);
    assert forall|i: int, x: Seq<Item>|
        0 <= i <= t.len() && (starts_line(t, i) || i == t.len()) && rest_of_line(t, i) is Some implies or(
        #[trigger] k(i, x),
        k(rest_of_line(t, i)->0, x),
    ) == k(rest_of_line(t, i)->0, x) by {
        lemma_head_blank(t, i, x);
    }
    lemma_absorbs_pre(t, k, o);
}

/// After one `...`, more of them are more of the same.
proof fn run_suffixes(t: Seq<u32>, p: int, o: Seq<Item>)
    requires
        line_or_end(t, p),
    ensures
        run(g_plus(p_l_document_suffix()), t, p, pre(o, head_k(t))) == when(
            marker(dots(), t, p),
            match after_comments(t, p + 3) {
                Some(q) => head_k(t)(q, o),
                None => none(),
            },
        ),
{
    let s = p_l_document_suffix();
    let h = pre(o, head_k(t));
    let l = then(g_star(s), t, h);
    run_cat(s, g_star(s), t, p, h);
    if !lit_at(t, p, dots()) {
        run_no_suffix(t, p, l);
        return;
    }
    lemma_marker_gap(dots(), t, p);
    lemma_head_absorbs(t, o);
    assert(o + e() =~= o);
    if after_comments(t, p + 3) is None {
        lemma_markers();
        run_cat(p_c_document_end(), p_s_l_comments(), t, p, l);
        run_lit(dots(), t, p, then(p_s_l_comments(), t, l));
        lemma_comments_none(t, p + 3, pre(e(), l));
        return;
    }
    assert forall|i: int| 0 <= i <= t.len() implies #[trigger] l(i, e()) == run(g_star(s), t, i, h) by {
        assert(l(i, e()) == run(g_star(s), t, i, pre(e(), h)));
    }
    assert(absorbs(t, l)) by {
        assert forall|i: int|
            0 <= i <= t.len() && (starts_line(t, i) || i == t.len()) && #[trigger] rest_of_line(t, i)
                is Some implies or(l(i, e()), l(rest_of_line(t, i)->0, e())) == l(
            rest_of_line(t, i)->0,
            e(),
        ) by {
            let q = rest_of_line(t, i)->0;
            lemma_before_break(t, i);
            if i < t.len() {
                lemma_blank_starts(t, i);
                run_star(s, t, i, h);
                run_no_suffix(t, i, again(s, t, i, h));
                run_star(s, t, q, h);
                lemma_head_blank(t, i, o);
                lemma_le(l(i, e()), l(q, e()));
            }
        }
    }
    run_suffix(t, p, l);
    let q = after_comments(t, p + 3)->0;
    lemma_after_comments(t, p + 3);
    run_star(s, t, q, h);
    let g = again(s, t, q, h);
    lemma_markers();
    assert forall|x: Seq<Item>| !#[trigger] s(t, q, q, x) by {}
    run_same(s, s, t, q, g, l);
    run_cat(s, g_star(s), t, q, h);
    lemma_tail_step(t, q, o);
    lemma_head_is(t, q, o);
    let m = run(g_plus(s), t, q, h);
    let z = or(
        when(q < t.len() && is_c_byte_order_mark(t[q]), tail_k(t)(q + 1, o)),
        or(
            match rest_of_line(t, q) {
                Some(r) => when(r > q, tail_k(t)(r, o)),
                None => none(),
            },
            run(p_l_explicit_document(), t, q, doc_k(t, o)),
        ),
    );
    lemma_le_or(m, z);
    lemma_le_or(fin(t)(q, o), or(m, z));
    lemma_le_trans(m, or(m, z), tail_k(t)(q, o));
    lemma_le_or(tail_k(t)(q, o), run(p_l_any_document(), t, q, pre(o, tail_k(t))));
    lemma_le_trans(tail_k(t)(q, o), any_goal(t, q, o), head_k(t)(q, o));
    lemma_le_trans(m, tail_k(t)(q, o), h(q, e()));
    lemma_le(run(g_plus(s), t, q, h), h(q, e()));
}


/// The stream at a line that is not blank.
pub proof fn lemma_line(head: bool, t: Seq<u32>, p: int, o: Seq<Item>)
    requires
        line_or_end(t, p),
        p == t.len() || rest_of_line(t, p) is None,
    ensures
        line_goal(head, t, p, o) == line_next(head, t, p, o),
{
    let k = doc_k(t, o);
    lemma_tail_step(t, p, o);
    run_suffixes(t, p, o);
    lemma_doc_k(t, e(), o);
    lemma_before_break(t, p);
    assert(dots()[0] == 0x2E && dashes()[0] == 0x2D);
    if p < t.len() {
        assert(fin(t)(p, o) =~= none());
        assert(t[p] == t[p + 0]);
    } else {
        lemma_tail_end(t, o);
    }
    if marker(dashes(), t, p) {
        run_explicit(t, p, k);
    } else {
        run_explicit_gap(t, p, k);
    }
    if head {
        lemma_head_step(t, p, o);
        run_any(t, p, o);
        run_explicit(t, p, k);
        if !(p < t.len() && t[p] == 0x25) {
            run_no_directive(t, p, dirs_k(t, o));
        } else {
            lemma_dirs_absorbs(t, o);
            run_directive(t, p, dirs_k(t, o));
        }
        if p == t.len() || is_c_byte_order_mark(t[p]) || forbidden(t, p) || t[p] == 0x25 {
            lemma_bare_none(t, p, k);
        }
        if p < t.len() && is_c_byte_order_mark(t[p]) {
            lemma_head_is(t, p + 1, o);
            lemma_le_or(tail_k(t)(p + 1, o), run(p_l_any_document(), t, p + 1, pre(o, tail_k(t))));
            lemma_le_trans(tail_k(t)(p + 1, o), any_goal(t, p + 1, o), head_k(t)(p + 1, o));
            lemma_le(tail_k(t)(p + 1, o), head_k(t)(p + 1, o));
        }
    }
}

/// After a directive: another, or the document.
pub open spec fn dirs_next(t: Seq<u32>, p: int, ds: Seq<Item>, o: Seq<Item>) -> Goal {
    if p < t.len() && t[p] == 0x25 {
        match directive_at(t, p + 1) {
            Some((j, d)) => comments_k(t, dirs_k(t, o))(j, ds + seq![Item::Directive(d)]),
            None => none(),
        }
    } else {
        explicit_goal(t, p, pre(ds, doc_k(t, o)))
    }
}

/// The first step after a directive.
proof fn lemma_dirs_step(t: Seq<u32>, p: int, ds: Seq<Item>, o: Seq<Item>)
    requires
        0 <= p <= t.len(),
    ensures
        dirs_k(t, o)(p, ds) == or(
            explicit_goal(t, p, pre(ds, doc_k(t, o))),
            run(p_l_directive(), t, p, pre(ds, dirs_k(t, o))),
        ),
{
    let d = p_l_directive();
    let ex = p_l_explicit_document();
    let k = pre(ds, doc_k(t, o));
    let l = then(ex, t, k);
    lemma_doc_k(t, ds, o);
    run_cat(g_star(d), ex, t, p, k);
    run_star(d, t, p, l);
    assert(l(p, e()) == run(ex, t, p, pre(e(), k)));
    run_explicit(t, p, k);
    let g = again(d, t, p, l);
    let h = pre(ds, dirs_k(t, o));
    assert forall|x: Seq<Item>| !#[trigger] d(t, p, p, x) by {}
    assert forall|j: int, x: Seq<Item>| p < j <= t.len() implies #[trigger] g(j, x) == h(j, x) by {
        pre_pre(ds, x, doc_k(t, o));
        run_cat(g_star(d), ex, t, j, pre(x, k));
        lemma_then_pre(ex, t, x, k);
    }
    run_same(d, d, t, p, g, h);
}

pub proof fn lemma_dirs_absorbs(t: Seq<u32>, o: Seq<Item>)
    ensures
        absorbs_all(t, dirs_k(t, o)),
{
    let k = dirs_k(t, o);
    assert forall|i: int, x: Seq<Item>|
        0 <= i <= t.len() && (starts_line(t, i) || i == t.len()) && rest_of_line(t, i) is Some implies or(
        #[trigger] k(i, x),
        k(rest_of_line(t, i)->0, x),
    ) == k(rest_of_line(t, i)->0, x) by {
        lemma_before_break(t, i);
        if i < t.len() {
            lemma_dirs_step(t, i, x, o);
            lemma_blank_starts(t, i);
            run_no_directive(t, i, pre(x, k));
        }
    }
}

/// The lines after a directive.
pub proof fn lemma_dirs(t: Seq<u32>, p: int, ds: Seq<Item>, o: Seq<Item>)
    requires
        0 <= p <= t.len(),
    ensures
        dirs_k(t, o)(p, ds) == dirs_next(t, p, ds, o),
{
    let k = dirs_k(t, o);
    lemma_dirs_step(t, p, ds, o);
    if p < t.len() && t[p] == 0x25 {
        assert(dashes()[0] == 0x2D);
        if lit_at(t, p, dashes()) {
            assert(t[p + 0] == 0x2D);
        }
        lemma_dirs_absorbs(t, o);
        lemma_absorbs_pre(t, k, ds);
        run_directive(t, p, pre(ds, k));
    } else {
        run_no_directive(t, p, pre(ds, k));
    }
}

/// [211] `l-yaml-stream`, from the start of a text.
pub proof fn lemma_stream(t: Seq<u32>, out: Seq<Item>)
    ensures
        p_l_yaml_stream()(t, 0, t.len() as int, out) == head_k(t)(0, e())(out),
{
    let y = p_l_yaml_stream();
    let f = fin(t);
    assert(y == head_part());
    assert(head_k(t)(0, e()) == run(y, t, 0, pre(e(), f)));
    reveal(run);
    if y(t, 0, t.len() as int, out) {
        assert(f(t.len() as int, out)(out));
    }
}

} // verus!
