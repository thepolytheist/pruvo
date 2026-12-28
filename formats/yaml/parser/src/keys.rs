//! A key is a node on one line.
//!
//! Before `: ` the standard reads a node in the context `BLOCK-KEY` or `FLOW-KEY`, and otherwise in `FLOW-OUT` or
//! `FLOW-IN`. Which it is shows only after the node. `lemma_node` proves that the first is the second without a
//! line break, at any indentation. So the parser reads a node once, and then looks whether it is a key.

#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::oneline::*;
#[cfg(verus_only)]
use crate::quotes1::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::flow::Nested;
#[cfg(verus_only)]
use pruvo_yaml_spec::flow::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::P;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use flats;

/// The context of a key where `c` is that of a node.
pub open spec fn key(c: Ctx) -> Ctx {
    match c {
        Ctx::FlowOut => Ctx::BlockKey,
        Ctx::FlowIn => Ctx::FlowKey,
        _ => c,
    }
}

/// A context of flow nodes.
pub open spec fn is_flow(c: Ctx) -> bool {
    c is FlowOut || c is FlowIn || c is BlockKey || c is FlowKey
}

// --- White space and comments ---------------------------------------------------------------------

/// `a` matches only up to the end of a line or of the text.
spec fn ends_line(a: P) -> bool {
    forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
        a(t, i, j, o) && 0 <= i <= j <= t.len() ==> j == t.len() || !one_line(t, i, j)
}

proof fn ends_cat(a: P, b: P)
    requires
        ends_line(b),
    ensures
        ends_line(g_cat(a, b)),
{
    let x = g_cat(a, b);
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
        x(t, i, j, o) && 0 <= i <= j <= t.len() implies j == t.len() || !one_line(t, i, j) by {
        let (k, n) = choose|k: int, n: int|
            i <= k <= j && 0 <= n <= o.len() && #[trigger] a(t, i, k, o.take(n)) && b(t, k, j, o.skip(n));
        if one_line(t, i, j) {
            assert(one_line(t, k, j));
        }
    }
}

proof fn lemma_comment_ends()
    ensures
        ends_line(p_s_b_comment()),
        ends_line(p_l_comment()),
{
    breaks_b_break();
    assert(ends_line(p_b_comment())) by {
        assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
            p_b_comment()(t, i, j, o) && 0 <= i <= j <= t.len() implies j == t.len() || !one_line(t, i, j) by {
            assert(p_b_break()(t, i, j, o) || j == t.len());
        }
    }
    ends_cat(g_opt(g_cat(p_s_separate_in_line(), g_opt(p_c_nb_comment_text()))), p_b_comment());
    ends_cat(g_opt(p_c_nb_comment_text()), p_b_comment());
    ends_cat(p_s_separate_in_line(), g_cat(g_opt(p_c_nb_comment_text()), p_b_comment()));
}

/// Within a line, `s-l-comments` is only the start of a line.
proof fn lemma_comments_one_line(t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        p_s_l_comments()(t, i, j, o),
        one_line(t, i, j),
        0 <= i <= j < t.len(),
    ensures
        i == j,
        starts_line(t, i),
        o.len() == 0,
{
    lemma_comment_ends();
    let a = g_alt(p_s_b_comment(), start_of_line());
    let b = g_star(p_l_comment());
    let (k, n) = choose|k: int, n: int|
        i <= k <= j && 0 <= n <= o.len() && #[trigger] a(t, i, k, o.take(n)) && b(t, k, j, o.skip(n));
    assert(one_line(t, i, k));
    if p_s_b_comment()(t, i, k, o.take(n)) {
        assert(k == t.len() || !one_line(t, i, k));
        assert(false);
    }
    assert(start_of_line()(t, i, k, o.take(n)));
    if k < j {
        let p = o.skip(n);
        let (m, l) = choose|m: int, l: int|
            k < m <= j && 0 <= l <= p.len() && #[trigger] p_l_comment()(t, k, m, p.take(l)) && in_g_star(
                p_l_comment(),
                t,
                m,
                j,
                p.skip(l),
            );
        assert(one_line(t, k, m));
        assert(false);
    }
    assert(o.take(n).len() == 0 && o.skip(n).len() == 0);
}

/// Only white space from `i` up to `j`.
spec fn blank(t: Seq<u32>, i: int, j: int) -> bool {
    forall|k: int| i <= k < j ==> is_s_white(#[trigger] t[k])
}

proof fn lemma_star_white(t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        0 <= i <= j <= t.len(),
    ensures
        in_g_star(skip(|c: u32| is_s_white(c)), t, i, j, o) <==> blank(t, i, j) && o.len() == 0,
    decreases j - i,
{
    let a = skip(|c: u32| is_s_white(c));
    if i < j {
        if in_g_star(a, t, i, j, o) {
            let (k, n) = choose|k: int, n: int|
                i < k <= j && 0 <= n <= o.len() && #[trigger] a(t, i, k, o.take(n)) && in_g_star(
                    a,
                    t,
                    k,
                    j,
                    o.skip(n),
                );
            lemma_star_white(t, k, j, o.skip(n));
            assert(o.take(n).len() == 0 && o.skip(n).len() == 0);
        }
        if blank(t, i, j) && o.len() == 0 {
            lemma_star_white(t, i + 1, j, o.skip(0));
            assert(is_s_white(t[i]));
            assert(o.take(0) =~= e());
            assert(a(t, i, i + 1, o.take(0)));
        }
    }
}

pub proof fn lemma_separate_in_line_is(t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        0 <= i <= j <= t.len(),
    ensures
        p_s_separate_in_line()(t, i, j, o) <==> o.len() == 0 && (if i == j {
            starts_line(t, i)
        } else {
            forall|k: int| i <= k < j ==> is_s_white(#[trigger] t[k])
        }),
{
    let a = skip(|c: u32| is_s_white(c));
    if i < j {
        lemma_star_white(t, i + 1, j, o.skip(0));
        if g_plus(a)(t, i, j, o) {
            let (k, n) = choose|k: int, n: int|
                i <= k <= j && 0 <= n <= o.len() && #[trigger] a(t, i, k, o.take(n)) && g_star(a)(
                    t,
                    k,
                    j,
                    o.skip(n),
                );
            lemma_star_white(t, k, j, o.skip(n));
            assert(o.take(n).len() == 0 && o.skip(n).len() == 0);
        }
        if blank(t, i, j) && o.len() == 0 {
            assert(is_s_white(t[i]));
            assert(o.take(0) =~= e());
            assert(a(t, i, i + 1, o.take(0)));
            assert(g_star(a)(t, i + 1, j, o.skip(0)));
            assert(g_plus(a)(t, i, j, o));
        }
    } else {
        if g_plus(a)(t, i, j, o) {
            let (k, n) = choose|k: int, n: int|
                i <= k <= j && 0 <= n <= o.len() && #[trigger] a(t, i, k, o.take(n)) && g_star(a)(
                    t,
                    k,
                    j,
                    o.skip(n),
                );
            assert(false);
        }
    }
}

proof fn lemma_indent_is(n: int, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        p_s_indent(n)(t, i, j, o),
        0 <= i <= j <= t.len(),
    ensures
        n >= 0,
        j == i + n,
        o.len() == 0,
        blank(t, i, j),
    decreases n,
{
    if n > 0 {
        let a = skip(|c: u32| is_s_space(c));
        let (k, m) = choose|k: int, m: int|
            i <= k <= j && 0 <= m <= o.len() && #[trigger] a(t, i, k, o.take(m)) && p_s_indent(n - 1)(
                t,
                k,
                j,
                o.skip(m),
            );
        lemma_indent_is(n - 1, t, k, j, o.skip(m));
        assert(o.take(m).len() == 0 && o.skip(m).len() == 0);
    }
}

proof fn lemma_prefix_is(n: int, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        p_s_flow_line_prefix(n)(t, i, j, o),
        0 <= i <= j <= t.len(),
    ensures
        o.len() == 0,
        blank(t, i, j),
{
    let b = g_opt(p_s_separate_in_line());
    let (k, m) = choose|k: int, m: int|
        i <= k <= j && 0 <= m <= o.len() && #[trigger] p_s_indent(n)(t, i, k, o.take(m)) && b(
            t,
            k,
            j,
            o.skip(m),
        );
    lemma_indent_is(n, t, i, k, o.take(m));
    if k < j {
        lemma_separate_in_line_is(t, k, j, o.skip(m));
    }
    assert(o.take(m).len() == 0 && o.skip(m).len() == 0);
}

/// [80] `s-separate`.
pub proof fn flat_separate(n: int, c: Ctx)
    requires
        n >= 0,
        is_flow(c),
    ensures
        flat(p_s_separate(0, key(c)), p_s_separate(n, c)),
{
    let x = p_s_separate_in_line();
    let y = p_s_separate_lines(n);
    let z = g_cat(p_s_l_comments(), p_s_flow_line_prefix(n));
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        0 <= i <= j < t.len() && #[trigger] x(t, i, j, o) implies y(t, i, j, o) && one_line(t, i, j) by {
        lemma_separate_in_line_is(t, i, j, o);
        assert forall|k: int| i <= k < j implies !is_b_char(#[trigger] t[k]) by {
            assert(is_s_white(t[k]));
        }
    }
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        0 <= i <= j < t.len() && #[trigger] y(t, i, j, o) && one_line(t, i, j) implies x(t, i, j, o) by {
        if z(t, i, j, o) {
            let (k, m) = choose|k: int, m: int|
                i <= k <= j && 0 <= m <= o.len() && #[trigger] p_s_l_comments()(t, i, k, o.take(m))
                    && p_s_flow_line_prefix(n)(t, k, j, o.skip(m));
            assert(one_line(t, i, k));
            lemma_comments_one_line(t, i, k, o.take(m));
            lemma_prefix_is(n, t, k, j, o.skip(m));
            assert(o.take(m).len() == 0 && o.skip(m).len() == 0);
            lemma_separate_in_line_is(t, i, j, o);
        }
    }
    flat_by(x, y);
    flat_same(x, y);
}

/// What a flat part matches has no line break itself.
pub proof fn flat_same(a: P, b: P)
    requires
        flat(a, b),
    ensures
        flat(a, a),
{
    reveal(flat);
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        0 <= i <= j < t.len() && #[trigger] a(t, i, j, o) implies one_line(t, i, j) by {
        if b(t, i, j, o) {
        } else {
        }
    }
}

// --- Characters -----------------------------------------------------------------------------------

pub proof fn flat_uri_char()
    ensures
        flat(p_ns_uri_char(), p_ns_uri_char()),
        flat(p_ns_tag_char(), p_ns_tag_char()),
{
    flat_ch('%');
    flat_class(|c: u32| is_ns_hex_digit(c));
    flat_class(|c: u32| is_uri_single(c));
}

pub proof fn flat_props(n: int, c: Ctx)
    requires
        n >= 0,
        is_flow(c),
    ensures
        flat(p_c_ns_properties(0, key(c)), p_c_ns_properties(n, c)),
{
    flat_separate(n, c);
    flat_uri_char();
    flat_ch('!');
    flat_ch('>');
    flat_ch('&');
    flat_class(|c: u32| is_ns_word_char(c));
    flat_class(|c: u32| is_ns_anchor_char(c));
    assert(flat(g_lit(str("!<")), g_lit(str("!<")))) by {
        reveal_strlit("!<");
        flat_lit(str("!<"));
    }
    assert(flat(p_c_ns_anchor_property(), p_c_ns_anchor_property()));
    assert(flat(p_c_tag_handle(), p_c_tag_handle()));
    assert(flat(p_c_ns_shorthand_tag(), p_c_ns_shorthand_tag()));
    assert(flat(p_c_verbatim_tag(), p_c_verbatim_tag()));
    assert(flat(p_c_non_specific_tag(), p_c_non_specific_tag()));
    assert(flat(p_c_ns_tag_property(), p_c_ns_tag_property()));
}

pub proof fn flat_alias()
    ensures
        flat(p_c_ns_alias_node(), p_c_ns_alias_node()),
{
    flat_ch('*');
    flat_class(|c: u32| is_ns_anchor_char(c));
}

// --- Scalars --------------------------------------------------------------------------------------

proof fn flat_plain_line(c: Ctx)
    requires
        is_flow(c),
    ensures
        p_ns_plain_one_line(key(c)) == p_ns_plain_one_line(c),
        flat(p_ns_plain_one_line(c), p_ns_plain_one_line(c)),
{
    let d = key(c);
    let safe = |x: u32| is_ns_plain_safe(x, c);
    let safe2 = |x: u32| is_ns_plain_safe(x, d);
    assert(safe =~= safe2);
    let most = |x: u32| is_ns_plain_safe(x, c) && x != ':' as u32 && x != '#' as u32;
    let most2 = |x: u32| is_ns_plain_safe(x, d) && x != ':' as u32 && x != '#' as u32;
    assert(most =~= most2);
    assert(p_ns_plain_first(c) == p_ns_plain_first(d));
    assert(p_ns_plain_char(c) == p_ns_plain_char(d));
    flat_class(|x: u32| is_ns_char(x) && !is_c_indicator(x));
    flat_ch('?');
    flat_ch(':');
    flat_ch('-');
    flat_ch('#');
    flat_class(most);
    flat_class(|c: u32| is_s_white(c));
    assert(flat(p_ns_plain_first(c), p_ns_plain_first(c)));
    assert(flat(p_ns_plain_char(c), p_ns_plain_char(c)));
}

pub proof fn breaks_folded(n: int)
    ensures
        breaks(p_s_flow_folded(n)),
{
    breaks_b_break();
    breaks_cat(p_b_non_content(), g_plus(p_l_empty(n, Ctx::FlowIn)));
    breaks_alt(p_b_l_trimmed(n, Ctx::FlowIn), p_b_as_space());
    breaks_cat(p_b_l_folded(n, Ctx::FlowIn), p_s_flow_line_prefix(n));
    breaks_cat(
        g_opt(p_s_separate_in_line()),
        g_cat(p_b_l_folded(n, Ctx::FlowIn), p_s_flow_line_prefix(n)),
    );
}

pub proof fn flat_plain(n: int, c: Ctx)
    requires
        n >= 0,
        is_flow(c),
    ensures
        flat(p_ns_plain(0, key(c)), p_ns_plain(n, c)),
{
    flat_plain_line(c);
    breaks_folded(n);
    breaks_cat(p_s_flow_folded(n), g_cat(p_ns_plain_char(c), p_nb_ns_plain_in_line(c)));
    flat_then_breaks(p_ns_plain_one_line(c), p_ns_plain_one_line(c), p_s_ns_plain_next_line(n, c));
}

pub proof fn double_whites()
    ensures
        whites_plain(p_nb_double_char()),
        flat(p_nb_double_char(), p_nb_double_char()),
{
    let hx = |c: u32| is_ns_hex_digit(c);
    let sh = |c: u32| short_escape(c) is Some;
    flat_class(hx);
    flat_emit(sh, |c: u32| seq![Item::Char(short_escape(c)->0)]);
    flat_ch('\\');
    flat_ch('x');
    flat_ch('u');
    flat_ch('U');
    flat_class(|c: u32| is_nb_json(c) && c != '\\' as u32 && c != '"' as u32);
    assert(flat(p_ns_esc_8_bit(), p_ns_esc_8_bit()));
    assert(flat(p_ns_esc_16_bit(), p_ns_esc_16_bit()));
    assert(flat(p_ns_esc_32_bit(), p_ns_esc_32_bit()));
    assert(flat(p_c_ns_esc_char(), p_c_ns_esc_char()));
    let a = p_nb_double_char();
    let esc = p_c_ns_esc_char();
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] esc(t, i, j, o) implies 0 <= i < j
        <= t.len() && t[i] == 0x5C by {
        within_esc(t, i, j, o);
    }
}

proof fn within_esc(t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        p_c_ns_esc_char()(t, i, j, o),
    ensures
        0 <= i < j <= t.len(),
        t[i] == 0x5C,
{
    let em = g_emit(
        |c: u32| short_escape(c) is Some,
        |c: u32| seq![Item::Char(short_escape(c)->0)],
    );
    let b = alt4(em, p_ns_esc_8_bit(), p_ns_esc_16_bit(), p_ns_esc_32_bit());
    let (k, n) = choose|k: int, n: int|
        i <= k <= j && 0 <= n <= o.len() && #[trigger] ch('\\')(t, i, k, o.take(n)) && b(t, k, j, o.skip(n));
    let p = o.skip(n);
    within_hex();
    within_cat(ch('x'), hex_char(hex2()));
    within_cat(ch('u'), hex_char(hex4()));
    within_cat(ch('U'), hex_char(hex8()));
    assert(within(em));
    assert(within(b));
}

/// `a` ends in the text.
pub open spec fn within(a: P) -> bool {
    forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] a(t, i, j, o) ==> i <= j <= t.len()
}

pub proof fn within_cat(a: P, b: P)
    requires
        within(b),
    ensures
        within(g_cat(a, b)),
{
}

proof fn within_hex()
    ensures
        within(hex_char(hex2())),
        within(hex_char(hex4())),
        within(hex_char(hex8())),
{
    let hx = emit(|c: u32| is_ns_hex_digit(c));
    assert(within(hx));
    within_cat(hx, hx);
    within_cat(hex2(), hex2());
    within_cat(hex4(), hex4());
}

pub proof fn single_whites()
    ensures
        whites_plain(p_nb_single_char()),
        flat(p_nb_single_char(), p_nb_single_char()),
{
    flat_ch('\'');
    flat_class(|c: u32| is_nb_json(c) && c != '\'' as u32);
    let q = p_c_quoted_quote();
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] q(t, i, j, o) implies 0 <= i < j
        <= t.len() && t[i] == 0x27 by {
        let (k, n) = choose|k: int, n: int|
            i <= k <= j && 0 <= n <= o.len() && #[trigger] ch('\'')(t, i, k, o.take(n)) && emit_ch('\'')(
                t,
                k,
                j,
                o.skip(n),
            );
    }
}

proof fn breaks_double_next(k: nat, n: int)
    ensures
        breaks(s_double_next_line_at(k, n)),
{
    if k > 0 {
        breaks_folded(n);
        breaks_b_break();
        let rest = g_cat(g_star(p_l_empty(n, Ctx::FlowIn)), p_s_flow_line_prefix(n));
        breaks_cat(p_b_non_content(), rest);
        breaks_cat(ch('\\'), g_cat(p_b_non_content(), rest));
        breaks_cat(g_star(white_content()), g_cat(ch('\\'), g_cat(p_b_non_content(), rest)));
        breaks_alt(p_s_double_escaped(n), p_s_flow_folded(n));
        let next = s_double_next_line_at((k - 1) as nat, n);
        breaks_cat(
            p_s_double_break(n),
            g_opt(
                cat3(
                    p_ns_double_char(),
                    p_nb_ns_double_in_line(),
                    g_alt(next, g_star(white_content())),
                ),
            ),
        );
    }
}

proof fn breaks_single_next(k: nat, n: int)
    ensures
        breaks(s_single_next_line_at(k, n)),
{
    if k > 0 {
        breaks_folded(n);
        let next = s_single_next_line_at((k - 1) as nat, n);
        breaks_cat(
            p_s_flow_folded(n),
            g_opt(
                cat3(
                    p_ns_single_char(),
                    p_nb_ns_single_in_line(),
                    g_alt(next, g_star(white_content())),
                ),
            ),
        );
    }
}

pub proof fn flat_double(n: int, c: Ctx)
    requires
        is_flow(c),
    ensures
        flat(p_c_double_quoted(0, key(c)), p_c_double_quoted(n, c)),
{
    double_whites();
    flat_ch('"');
    let next = p_s_double_next_line(n);
    assert(breaks(next)) by {
        assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
            next(t, i, j, o) && 0 <= i <= j <= t.len() implies !one_line(t, i, j) by {
            let k = choose|k: nat| (#[trigger] s_double_next_line_at(k, n))(t, i, j, o);
            breaks_double_next(k, n);
        }
    }
    flat_words(p_nb_double_char(), next);
    assert(p_nb_double_multi_line(n) == g_cat(
        words(p_nb_double_char()),
        g_alt(next, g_star(white_content())),
    ));
    assert(flat(p_nb_double_text(0, key(c)), p_nb_double_text(n, c)));
}

pub proof fn flat_single(n: int, c: Ctx)
    requires
        is_flow(c),
    ensures
        flat(p_c_single_quoted(0, key(c)), p_c_single_quoted(n, c)),
{
    single_whites();
    flat_ch('\'');
    let next = p_s_single_next_line(n);
    assert(breaks(next)) by {
        assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
            next(t, i, j, o) && 0 <= i <= j <= t.len() implies !one_line(t, i, j) by {
            let k = choose|k: nat| (#[trigger] s_single_next_line_at(k, n))(t, i, j, o);
            breaks_single_next(k, n);
        }
    }
    flat_words(p_nb_single_char(), next);
    assert(p_nb_single_multi_line(n) == g_cat(
        words(p_nb_single_char()),
        g_alt(next, g_star(white_content())),
    ));
    assert(flat(p_nb_single_text(0, key(c)), p_nb_single_text(n, c)));
}

// --- Nodes ----------------------------------------------------------------------------------------

/// `json` in the context of a key is `json` on one line.
pub open spec fn flat_json(json: Nested) -> bool {
    forall|n: int, c: Ctx| n >= 0 && is_flow(c) ==> flat(json(0, key(c)), #[trigger] json(n, c))
}

pub proof fn flat_yaml_node(n: int, c: Ctx)
    requires
        n >= 0,
        is_flow(c),
    ensures
        flat(p_ns_flow_yaml_node(0, key(c)), p_ns_flow_yaml_node(n, c)),
{
    flat_alias();
    flat_plain(n, c);
    flat_props(n, c);
    flat_separate(n, c);
}

pub proof fn flat_json_node(json: Nested, n: int, c: Ctx)
    requires
        n >= 0,
        is_flow(c),
        flat_json(json),
    ensures
        flat(c_flow_json_node_with(json, 0, key(c)), c_flow_json_node_with(json, n, c)),
{
    flat_props(n, c);
    flat_separate(n, c);
    assert(flat(json(0, key(c)), json(n, c)));
}

pub proof fn flat_node_with(json: Nested, n: int, c: Ctx)
    requires
        n >= 0,
        is_flow(c),
        flat_json(json),
    ensures
        flat(ns_flow_node_with(json, 0, key(c)), ns_flow_node_with(json, n, c)),
{
    flat_alias();
    flat_plain(n, c);
    flat_props(n, c);
    flat_separate(n, c);
    assert(flat(json(0, key(c)), json(n, c)));
    assert(flat(ns_flow_content_with(json, 0, key(c)), ns_flow_content_with(json, n, c)));
}

proof fn flat_values(json: Nested, n: int, c: Ctx)
    requires
        n >= 0,
        is_flow(c),
        flat_json(json),
    ensures
        flat(c_ns_flow_map_separate_value_with(json, 0, key(c)), c_ns_flow_map_separate_value_with(json, n, c)),
        flat(c_ns_flow_map_adjacent_value_with(json, 0, key(c)), c_ns_flow_map_adjacent_value_with(json, n, c)),
{
    flat_node_with(json, n, c);
    flat_separate(n, c);
    flat_ch(':');
    let safe = |x: u32| is_ns_plain_safe(x, c);
    let safe2 = |x: u32| is_ns_plain_safe(x, key(c));
    assert(safe =~= safe2);
}

proof fn flat_implicit_entry(json: Nested, n: int, c: Ctx)
    requires
        n >= 0,
        is_flow(c),
        flat_json(json),
    ensures
        flat(ns_flow_map_implicit_entry_with(json, 0, key(c)), ns_flow_map_implicit_entry_with(json, n, c)),
        flat(ns_flow_map_explicit_entry_with(json, 0, key(c)), ns_flow_map_explicit_entry_with(json, n, c)),
        flat(ns_flow_map_entry_with(json, 0, key(c)), ns_flow_map_entry_with(json, n, c)),
{
    flat_values(json, n, c);
    flat_separate(n, c);
    flat_yaml_node(n, c);
    flat_json_node(json, n, c);
    flat_ch('?');
    assert(flat(ns_flow_map_yaml_key_entry_with(json, 0, key(c)), ns_flow_map_yaml_key_entry_with(json, n, c)));
    assert(flat(c_ns_flow_map_empty_key_entry_with(json, 0, key(c)), c_ns_flow_map_empty_key_entry_with(json, n, c)));
    assert(flat(c_ns_flow_map_json_key_entry_with(json, 0, key(c)), c_ns_flow_map_json_key_entry_with(json, n, c)));
    assert(flat(ns_flow_map_implicit_entry_with(json, 0, key(c)), ns_flow_map_implicit_entry_with(json, n, c)));
    assert(flat(ns_flow_map_explicit_entry_with(json, 0, key(c)), ns_flow_map_explicit_entry_with(json, n, c)));
}

proof fn flat_pair(json: Nested, n: int, c: Ctx)
    requires
        n >= 0,
        is_flow(c),
        flat_json(json),
    ensures
        flat(ns_flow_pair_with(json, 0, key(c)), ns_flow_pair_with(json, n, c)),
{
    flat_values(json, n, c);
    flat_implicit_entry(json, n, c);
    flat_separate(n, c);
    flat_separate(0, Ctx::FlowKey);
    flat_yaml_node(0, Ctx::FlowKey);
    flat_json_node(json, 0, Ctx::FlowKey);
    flat_ch('?');
    assert(flat(p_ns_s_implicit_yaml_key(Ctx::FlowKey), p_ns_s_implicit_yaml_key(Ctx::FlowKey)));
    assert(flat(c_s_implicit_json_key_with(json, Ctx::FlowKey), c_s_implicit_json_key_with(json, Ctx::FlowKey)));
    assert(flat(ns_flow_pair_yaml_key_entry_with(json, 0, key(c)), ns_flow_pair_yaml_key_entry_with(json, n, c)));
    assert(flat(c_ns_flow_pair_json_key_entry_with(json, 0, key(c)), c_ns_flow_pair_json_key_entry_with(json, n, c)));
    assert(flat(c_ns_flow_map_empty_key_entry_with(json, 0, key(c)), c_ns_flow_map_empty_key_entry_with(json, n, c)));
    assert(flat(ns_flow_pair_entry_with(json, 0, key(c)), ns_flow_pair_entry_with(json, n, c)));
}

proof fn flat_entries_at(k: nat, a: P, b: P, n: int, c: Ctx)
    requires
        n >= 0,
        is_flow(c),
        flat(a, b),
    ensures
        flat(flow_entries_at(k, a, 0, key(c)), flow_entries_at(k, b, n, c)),
    decreases k,
{
    if k == 0 {
        reveal(flat);
    } else {
        flat_entries_at((k - 1) as nat, a, b, n, c);
        flat_separate(n, c);
        flat_ch(',');
    }
}

proof fn flat_entries(a: P, b: P, n: int, c: Ctx)
    requires
        n >= 0,
        is_flow(c),
        flat(a, b),
    ensures
        flat(
            g_some(|k: nat| flow_entries_at(k, a, 0, key(c))),
            g_some(|k: nat| flow_entries_at(k, b, n, c)),
        ),
{
    let f = |k: nat| flow_entries_at(k, a, 0, key(c));
    let g = |k: nat| flow_entries_at(k, b, n, c);
    assert forall|k: nat| flat(#[trigger] f(k), g(k)) by {
        flat_entries_at(k, a, b, n, c);
    }
    flat_some(f, g);
}

proof fn flat_content(json: Nested, n: int, c: Ctx)
    requires
        n >= 0,
        is_flow(c),
        flat_json(json),
    ensures
        flat(c_flow_json_content_with(json, 0, key(c)), c_flow_json_content_with(json, n, c)),
{
    let d = in_flow(c);
    assert(key(d) == in_flow(key(c)));
    flat_separate(n, c);
    flat_ch('[');
    flat_ch(']');
    flat_ch('{');
    flat_ch('}');
    flat_pair(json, n, d);
    flat_node_with(json, n, d);
    flat_entries(ns_flow_seq_entry_with(json, 0, key(d)), ns_flow_seq_entry_with(json, n, d), n, d);
    flat_implicit_entry(json, n, d);
    flat_entries(ns_flow_map_entry_with(json, 0, key(d)), ns_flow_map_entry_with(json, n, d), n, d);
    assert(flat(c_flow_sequence_with(json, 0, key(c)), c_flow_sequence_with(json, n, c)));
    assert(flat(c_flow_mapping_with(json, 0, key(c)), c_flow_mapping_with(json, n, c)));
    flat_single(n, c);
    flat_double(n, c);
}

proof fn flat_json_at(d: nat)
    ensures
        flat_json(json_content_at(d)),
    decreases d,
{
    let f = json_content_at(d);
    assert forall|n: int, c: Ctx| n >= 0 && is_flow(c) implies flat(f(0, key(c)), #[trigger] f(n, c)) by {
        if d == 0 {
            reveal(flat);
        } else {
            flat_json_at((d - 1) as nat);
            flat_content(json_content_at((d - 1) as nat), n, c);
        }
    }
}

pub proof fn lemma_json()
    ensures
        flat_json(p_c_flow_json_content()),
{
    let f = p_c_flow_json_content();
    assert forall|n: int, c: Ctx| n >= 0 && is_flow(c) implies flat(f(0, key(c)), #[trigger] f(n, c)) by {
        let x = |d: nat| json_content_at(d)(0, key(c));
        let y = |d: nat| json_content_at(d)(n, c);
        assert forall|d: nat| flat(#[trigger] x(d), y(d)) by {
            flat_json_at(d);
        }
        flat_some(x, y);
    }
}

/// The nodes that a key can be are the nodes without a line break.
pub proof fn lemma_node(n: int, c: Ctx)
    requires
        n >= 0,
        is_flow(c),
    ensures
        flat(p_ns_flow_node(0, key(c)), p_ns_flow_node(n, c)),
        flat(p_ns_flow_yaml_node(0, key(c)), p_ns_flow_yaml_node(n, c)),
        flat(
            c_flow_json_node_with(p_c_flow_json_content(), 0, key(c)),
            c_flow_json_node_with(p_c_flow_json_content(), n, c),
        ),
{
    lemma_json();
    flat_node_with(p_c_flow_json_content(), n, c);
    flat_yaml_node(n, c);
    flat_json_node(p_c_flow_json_content(), n, c);
}

} // verus!
