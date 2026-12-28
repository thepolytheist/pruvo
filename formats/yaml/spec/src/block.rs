//! YAML 1.2.2 chapter 8, Block Style Productions: [162] to [201].
//!
//! Block nodes contain each other in two ways: through [196] `s-l+block-node` and through [185]
//! `s-l+block-indented`, which can be one of the compact collections on the same line. So a production that
//! contains one of them takes it as a parameter, `block` or `indented` (decision 0004). `block_node_at(d)`
//! and `block_indented_at(d)` are the two nested at most `d` deep, and `p_s_l_block_node` and
//! `p_s_l_block_indented` their unions. `interp::recursion` proves that these satisfy the productions as the
//! standard writes them.

#[cfg(verus_only)]
use crate::chars::*;
#[cfg(verus_only)]
use crate::flow::*;
#[cfg(verus_only)]
use crate::structures::*;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
use vstd::prelude::*;

verus! {

/// How a block scalar ends, §8.1.1.2.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Chomp {
    /// `-`: without the final line break and the empty lines after it.
    Strip,
    /// No indicator: with the final line break only.
    Clip,
    /// `+`: with all of them.
    Keep,
}

// --- §8.1.1 Block Scalar Headers ------------------------------------------------------------------

/// [162] `c-b-block-header(t)`: `( ( c-indentation-indicator c-chomping-indicator(t) ) | (
/// c-chomping-indicator(t) c-indentation-indicator ) ) s-b-comment`. `k` is what the indentation indicator
/// says, 0 if there is none.
///
/// The standard prints the indentation indicator as required, but its text and examples leave it out
/// (ledger 0001).
pub open spec fn p_c_b_block_header(k: nat, t: Chomp) -> P {
    g_cat(
        g_alt(
            g_cat(p_c_indentation_indicator(k), p_c_chomping_indicator(t)),
            g_cat(p_c_chomping_indicator(t), p_c_indentation_indicator(k)),
        ),
        p_s_b_comment(),
    )
}

/// [163] `c-indentation-indicator`: `[x31-x39]`, the digit `k`, or nothing for 0.
pub open spec fn p_c_indentation_indicator(k: nat) -> P {
    if k == 0 {
        g_empty()
    } else {
        skip(|c: u32| 0x31 <= c <= 0x39 && c == 0x30 + k)
    }
}

/// [164] `c-chomping-indicator(t)`: `'-'` for `STRIP`, `'+'` for `KEEP`, `""` for `CLIP`.
pub open spec fn p_c_chomping_indicator(t: Chomp) -> P {
    match t {
        Chomp::Strip => ch('-'),
        Chomp::Keep => ch('+'),
        Chomp::Clip => g_empty(),
    }
}

/// How many spaces there are from `i` on.
pub open spec fn spaces(t: Seq<u32>, i: int) -> nat
    decreases t.len() - i,
{
    if 0 <= i < t.len() && is_s_space(t[i]) {
        1 + spaces(t, i + 1)
    } else {
        0
    }
}

/// The content indentation level of a block scalar without an indentation indicator, §8.1.1.1, in a node at
/// the indentation level `n`. Its content starts at the line `i`, and `most` is the most spaces on an empty
/// line read so far.
///
/// It is "the number of leading spaces on the first non-empty line", a line indented more than the parent
/// node. If there is none, it is "the number of spaces on the longest line", and no less than `n + 1`.
/// `None` is the error the section names, for "any of the leading empty lines to contain more spaces than
/// the first non-empty line".
pub open spec fn detected_indent(t: Seq<u32>, i: int, n: int, most: int) -> Option<int>
    decreases t.len() - i,
{
    let s = spaces(t, i);
    let e = i + s;
    let longest = if s > most {
        s as int
    } else {
        most
    };
    let none = if longest > n + 1 {
        longest
    } else {
        n + 1
    };
    if i < 0 || i >= t.len() || e >= t.len() {
        Some(none)
    } else if is_b_char(t[e]) {
        // An empty line, with its line break.
        let next = if is_b_carriage_return(t[e]) && e + 1 < t.len() && is_b_line_feed(t[e + 1]) {
            e + 2
        } else {
            e + 1
        };
        detected_indent(t, next, n, longest)
    } else if s <= n {
        // A line that is not in this node.
        Some(
            if most > n + 1 {
                most
            } else {
                n + 1
            },
        )
    } else if most <= s {
        Some(s as int)
    } else {
        None
    }
}

/// The content that starts at `i` is indented by `n + m`: `m` is the indentation indicator `k`, or
/// detected if that is 0.
pub open spec fn content_indent(k: nat, n: int, m: nat) -> P {
    g_here(
        |t: Seq<u32>, i: int|
            if k > 0 {
                m == k
            } else {
                detected_indent(t, i, n, 0) == Some(n + m)
            },
    )
}

/// `c-b-block-header(t)`, then the content at the level that it gives: what follows the `|` or `>` in [170]
/// and [174].
pub open spec fn block_scalar_rest(content: spec_fn(int, Chomp) -> P, n: int, t: Chomp) -> P {
    g_some(
        |k: nat|
            g_cat(
                p_c_b_block_header(k, t),
                g_some(|m: nat| g_cat(content_indent(k, n, m), content(n + m, t))),
            ),
    )
}

/// `block_scalar_rest` for any chomping.
pub open spec fn block_scalar(content: spec_fn(int, Chomp) -> P, n: int) -> P {
    scalar(
        alt3(
            block_scalar_rest(content, n, Chomp::Strip),
            block_scalar_rest(content, n, Chomp::Clip),
            block_scalar_rest(content, n, Chomp::Keep),
        ),
        false,
    )
}

// --- §8.1.1.2 Block Chomping Indicator ------------------------------------------------------------

/// [165] `b-chomped-last(t)`: `b-non-content | <end-of-input>` for `STRIP`, `b-as-line-feed |
/// <end-of-input>` for `CLIP` and `KEEP`.
pub open spec fn p_b_chomped_last(t: Chomp) -> P {
    match t {
        Chomp::Strip => g_alt(p_b_non_content(), g_end()),
        Chomp::Clip => g_alt(p_b_as_line_feed(), g_end()),
        Chomp::Keep => g_alt(p_b_as_line_feed(), g_end()),
    }
}

/// [166] `l-chomped-empty(n,t)`: `l-strip-empty(n)` for `STRIP` and `CLIP`, `l-keep-empty(n)` for `KEEP`.
pub open spec fn p_l_chomped_empty(n: int, t: Chomp) -> P {
    match t {
        Chomp::Strip => p_l_strip_empty(n),
        Chomp::Clip => p_l_strip_empty(n),
        Chomp::Keep => p_l_keep_empty(n),
    }
}

/// [167] `l-strip-empty(n)`: `( s-indent-less-or-equal(n) b-non-content )* l-trail-comments(n)?`.
pub open spec fn p_l_strip_empty(n: int) -> P {
    g_cat(
        g_star(g_cat(p_s_indent_less_or_equal(n), p_b_non_content())),
        g_opt(p_l_trail_comments(n)),
    )
}

/// [168] `l-keep-empty(n)`: `l-empty(n,BLOCK-IN)* l-trail-comments(n)?`.
///
/// Added (scope record, section 3): it takes every empty line it can.
pub open spec fn p_l_keep_empty(n: int) -> P {
    cat3(
        g_star(p_l_empty(n, Ctx::BlockIn)),
        g_not_ahead(p_l_empty(n, Ctx::BlockIn)),
        g_opt(p_l_trail_comments(n)),
    )
}

/// [169] `l-trail-comments(n)`: `s-indent-less-than(n) c-nb-comment-text b-comment l-comment*`.
pub open spec fn p_l_trail_comments(n: int) -> P {
    cat4(p_s_indent_less_than(n), p_c_nb_comment_text(), p_b_comment(), g_star(p_l_comment()))
}

// --- §8.1.2 Literal Style -------------------------------------------------------------------------

/// [170] `c-l+literal(n)`: `c-literal c-b-block-header(t) l-literal-content(n+m,t)`, where [16]
/// `c-literal` is `'|'`.
pub open spec fn p_c_l_literal(n: int) -> P {
    g_cat(ch('|'), block_scalar(|w: int, t: Chomp| p_l_literal_content(w, t), n))
}

/// [171] `l-nb-literal-text(n)`: `l-empty(n,BLOCK-IN)* s-indent(n) nb-char+`.
pub open spec fn p_l_nb_literal_text(n: int) -> P {
    cat3(
        g_star(p_l_empty(n, Ctx::BlockIn)),
        p_s_indent(n),
        g_plus(emit(|c: u32| is_nb_char(c))),
    )
}

/// [172] `b-nb-literal-next(n)`: `b-as-line-feed l-nb-literal-text(n)`.
pub open spec fn p_b_nb_literal_next(n: int) -> P {
    g_cat(p_b_as_line_feed(), p_l_nb_literal_text(n))
}

/// [173] `l-literal-content(n,t)`: `( l-nb-literal-text(n) b-nb-literal-next(n)* b-chomped-last(t) )?
/// l-chomped-empty(n,t)`.
///
/// Added (scope record, section 3): there is text if there can be, and it takes every line it can.
pub open spec fn p_l_literal_content(n: int, t: Chomp) -> P {
    g_cat(
        g_alt(
            cat4(
                p_l_nb_literal_text(n),
                g_star(p_b_nb_literal_next(n)),
                g_not_ahead(p_b_nb_literal_next(n)),
                p_b_chomped_last(t),
            ),
            g_not_ahead(p_l_nb_literal_text(n)),
        ),
        p_l_chomped_empty(n, t),
    )
}

// --- §8.1.3 Folded Style --------------------------------------------------------------------------

/// [174] `c-l+folded(n)`: `c-folded c-b-block-header(t) l-folded-content(n+m,t)`, where [17] `c-folded` is
/// `'>'`.
pub open spec fn p_c_l_folded(n: int) -> P {
    g_cat(ch('>'), block_scalar(|w: int, t: Chomp| p_l_folded_content(w, t), n))
}

/// [175] `s-nb-folded-text(n)`: `s-indent(n) ns-char nb-char*`.
pub open spec fn p_s_nb_folded_text(n: int) -> P {
    cat3(p_s_indent(n), emit(|c: u32| is_ns_char(c)), g_star(emit(|c: u32| is_nb_char(c))))
}

/// `b-l-folded(n,BLOCK-IN) s-nb-folded-text(n)`, one more line of [176].
pub open spec fn next_folded_line(n: int) -> P {
    g_cat(p_b_l_folded(n, Ctx::BlockIn), p_s_nb_folded_text(n))
}

/// [176] `l-nb-folded-lines(n)`: `s-nb-folded-text(n) ( b-l-folded(n,BLOCK-IN) s-nb-folded-text(n) )*`.
///
/// Added (scope record, section 3): it takes every line it can.
pub open spec fn p_l_nb_folded_lines(n: int) -> P {
    cat3(p_s_nb_folded_text(n), g_star(next_folded_line(n)), g_not_ahead(next_folded_line(n)))
}

/// [177] `s-nb-spaced-text(n)`: `s-indent(n) s-white nb-char*`.
pub open spec fn p_s_nb_spaced_text(n: int) -> P {
    cat3(p_s_indent(n), white_content(), g_star(emit(|c: u32| is_nb_char(c))))
}

/// [178] `b-l-spaced(n)`: `b-as-line-feed l-empty(n,BLOCK-IN)*`.
pub open spec fn p_b_l_spaced(n: int) -> P {
    g_cat(p_b_as_line_feed(), g_star(p_l_empty(n, Ctx::BlockIn)))
}

/// `b-l-spaced(n) s-nb-spaced-text(n)`, one more line of [179].
pub open spec fn next_spaced_line(n: int) -> P {
    g_cat(p_b_l_spaced(n), p_s_nb_spaced_text(n))
}

/// [179] `l-nb-spaced-lines(n)`: `s-nb-spaced-text(n) ( b-l-spaced(n) s-nb-spaced-text(n) )*`.
///
/// Added (scope record, section 3): it takes every line it can.
pub open spec fn p_l_nb_spaced_lines(n: int) -> P {
    cat3(p_s_nb_spaced_text(n), g_star(next_spaced_line(n)), g_not_ahead(next_spaced_line(n)))
}

/// [180] `l-nb-same-lines(n)`: `l-empty(n,BLOCK-IN)* ( l-nb-folded-lines(n) | l-nb-spaced-lines(n) )`.
pub open spec fn p_l_nb_same_lines(n: int) -> P {
    g_cat(
        g_star(p_l_empty(n, Ctx::BlockIn)),
        g_alt(p_l_nb_folded_lines(n), p_l_nb_spaced_lines(n)),
    )
}

/// `b-as-line-feed l-nb-same-lines(n)`, the next lines of [181].
pub open spec fn next_same_lines(n: int) -> P {
    g_cat(p_b_as_line_feed(), p_l_nb_same_lines(n))
}

/// [181] `l-nb-diff-lines(n)`: `l-nb-same-lines(n) ( b-as-line-feed l-nb-same-lines(n) )*`.
///
/// Added (scope record, section 3): it takes every line it can.
pub open spec fn p_l_nb_diff_lines(n: int) -> P {
    cat3(p_l_nb_same_lines(n), g_star(next_same_lines(n)), g_not_ahead(next_same_lines(n)))
}

/// [182] `l-folded-content(n,t)`: `( l-nb-diff-lines(n) b-chomped-last(t) )? l-chomped-empty(n,t)`.
///
/// Added (scope record, section 3): there is text if there can be.
pub open spec fn p_l_folded_content(n: int, t: Chomp) -> P {
    g_cat(
        g_alt(
            g_cat(p_l_nb_diff_lines(n), p_b_chomped_last(t)),
            g_not_ahead(p_l_nb_diff_lines(n)),
        ),
        p_l_chomped_empty(n, t),
    )
}

// --- §8.2.1 Block Sequences -----------------------------------------------------------------------

/// [183] `l+block-sequence(n)`: `( s-indent(n+1+m) c-l-block-seq-entry(n+1+m) )+`, for one `m`.
pub open spec fn l_block_sequence_with(indented: Nested, n: int) -> P {
    sequence(
        g_some(
            |m: nat|
                g_plus(g_cat(p_s_indent(n + 1 + m), c_l_block_seq_entry_with(indented, n + 1 + m))),
        ),
    )
}

/// [184] `c-l-block-seq-entry(n)`: `c-sequence-entry [ lookahead ≠ ns-char ]
/// s-l+block-indented(n,BLOCK-IN)`, where [4] `c-sequence-entry` is `'-'`.
pub open spec fn c_l_block_seq_entry_with(indented: Nested, n: int) -> P {
    cat3(ch('-'), g_not_ahead(skip(|c: u32| is_ns_char(c))), indented(n, Ctx::BlockIn))
}

/// `e-node s-l-comments`: nothing, up to the end of the line and the comments after it.
pub open spec fn e_node_comments() -> P {
    g_cat(p_e_node(), p_s_l_comments())
}

/// [185] `s-l+block-indented(n,c)`: `( s-indent(m) ( ns-l-compact-sequence(n+1+m) |
/// ns-l-compact-mapping(n+1+m) ) ) | s-l+block-node(n,c) | ( e-node s-l-comments )`, for any `m`.
pub open spec fn s_l_block_indented_with(block: Nested, indented: Nested, n: int, c: Ctx) -> P {
    alt3(
        g_some(
            |m: nat|
                g_cat(
                    p_s_indent(m as int),
                    g_alt(
                        ns_l_compact_sequence_with(indented, n + 1 + m),
                        ns_l_compact_mapping_with(block, indented, n + 1 + m),
                    ),
                ),
        ),
        block(n, c),
        e_node_comments(),
    )
}

/// [186] `ns-l-compact-sequence(n)`: `c-l-block-seq-entry(n) ( s-indent(n) c-l-block-seq-entry(n) )*`.
pub open spec fn ns_l_compact_sequence_with(indented: Nested, n: int) -> P {
    sequence(
        g_cat(
            c_l_block_seq_entry_with(indented, n),
            g_star(g_cat(p_s_indent(n), c_l_block_seq_entry_with(indented, n))),
        ),
    )
}

// --- §8.2.2 Block Mappings ------------------------------------------------------------------------

/// [187] `l+block-mapping(n)`: `( s-indent(n+1+m) ns-l-block-map-entry(n+1+m) )+`, for one `m`.
pub open spec fn l_block_mapping_with(block: Nested, indented: Nested, n: int) -> P {
    mapping(
        g_some(
            |m: nat|
                g_plus(
                    g_cat(
                        p_s_indent(n + 1 + m),
                        ns_l_block_map_entry_with(block, indented, n + 1 + m),
                    ),
                ),
        ),
    )
}

/// [188] `ns-l-block-map-entry(n)`: `c-l-block-map-explicit-entry(n) | ns-l-block-map-implicit-entry(n)`.
pub open spec fn ns_l_block_map_entry_with(block: Nested, indented: Nested, n: int) -> P {
    g_alt(
        c_l_block_map_explicit_entry_with(indented, n),
        ns_l_block_map_implicit_entry_with(block, n),
    )
}

/// [189] `c-l-block-map-explicit-entry(n)`: `c-l-block-map-explicit-key(n) ( l-block-map-explicit-value(n)
/// | e-node )`.
///
/// Added (scope record, section 3): the value is left out only if there is none, that is, if the `:` of one
/// does not follow.
pub open spec fn c_l_block_map_explicit_entry_with(indented: Nested, n: int) -> P {
    g_cat(
        c_l_block_map_explicit_key_with(indented, n),
        g_alt(
            l_block_map_explicit_value_with(indented, n),
            g_cat(g_not_ahead(explicit_value_mark(n)), p_e_node()),
        ),
    )
}

/// [190] `c-l-block-map-explicit-key(n)`: `c-mapping-key s-l+block-indented(n,BLOCK-OUT)`, where [5]
/// `c-mapping-key` is `'?'`.
///
/// Added (scope record, section 3): the comment in the standard, "not followed by non-ws char".
pub open spec fn c_l_block_map_explicit_key_with(indented: Nested, n: int) -> P {
    cat3(ch('?'), g_not_ahead(skip(|c: u32| is_ns_char(c))), indented(n, Ctx::BlockOut))
}

/// `s-indent(n) c-mapping-value`, not followed by a character other than white space: how [191] starts.
pub open spec fn explicit_value_mark(n: int) -> P {
    cat3(p_s_indent(n), ch(':'), g_not_ahead(skip(|c: u32| is_ns_char(c))))
}

/// [191] `l-block-map-explicit-value(n)`: `s-indent(n) c-mapping-value s-l+block-indented(n,BLOCK-OUT)`,
/// where [6] `c-mapping-value` is `':'`.
///
/// Added (scope record, section 3): the comment in the standard, "not followed by non-ws char".
pub open spec fn l_block_map_explicit_value_with(indented: Nested, n: int) -> P {
    g_cat(explicit_value_mark(n), indented(n, Ctx::BlockOut))
}

/// [192] `ns-l-block-map-implicit-entry(n)`: `( ns-s-block-map-implicit-key | e-node )
/// c-l-block-map-implicit-value(n)`.
pub open spec fn ns_l_block_map_implicit_entry_with(block: Nested, n: int) -> P {
    g_cat(
        g_alt(p_ns_s_block_map_implicit_key(), p_e_node()),
        c_l_block_map_implicit_value_with(block, n),
    )
}

/// [193] `ns-s-block-map-implicit-key`: `c-s-implicit-json-key(BLOCK-KEY) |
/// ns-s-implicit-yaml-key(BLOCK-KEY)`.
pub open spec fn p_ns_s_block_map_implicit_key() -> P {
    g_alt(
        c_s_implicit_json_key_with(p_c_flow_json_content(), Ctx::BlockKey),
        p_ns_s_implicit_yaml_key(Ctx::BlockKey),
    )
}

/// [194] `c-l-block-map-implicit-value(n)`: `c-mapping-value ( s-l+block-node(n,BLOCK-OUT) | ( e-node
/// s-l-comments ) )`.
pub open spec fn c_l_block_map_implicit_value_with(block: Nested, n: int) -> P {
    g_cat(ch(':'), g_alt(block(n, Ctx::BlockOut), e_node_comments()))
}

/// [195] `ns-l-compact-mapping(n)`: `ns-l-block-map-entry(n) ( s-indent(n) ns-l-block-map-entry(n) )*`.
pub open spec fn ns_l_compact_mapping_with(block: Nested, indented: Nested, n: int) -> P {
    mapping(
        g_cat(
            ns_l_block_map_entry_with(block, indented, n),
            g_star(g_cat(p_s_indent(n), ns_l_block_map_entry_with(block, indented, n))),
        ),
    )
}

// --- §8.2.3 Block Nodes ---------------------------------------------------------------------------

/// [196] `s-l+block-node(n,c)`: `s-l+block-in-block(n,c) | s-l+flow-in-block(n)`.
pub open spec fn s_l_block_node_with(block: Nested, indented: Nested, n: int, c: Ctx) -> P {
    g_alt(s_l_block_in_block_with(block, indented, n, c), p_s_l_flow_in_block(n))
}

/// [197] `s-l+flow-in-block(n)`: `s-separate(n+1,FLOW-OUT) ns-flow-node(n+1,FLOW-OUT) s-l-comments`.
pub open spec fn p_s_l_flow_in_block(n: int) -> P {
    cat3(p_s_separate(n + 1, Ctx::FlowOut), p_ns_flow_node(n + 1, Ctx::FlowOut), p_s_l_comments())
}

/// [198] `s-l+block-in-block(n,c)`: `s-l+block-scalar(n,c) | s-l+block-collection(n,c)`.
pub open spec fn s_l_block_in_block_with(block: Nested, indented: Nested, n: int, c: Ctx) -> P {
    g_alt(p_s_l_block_scalar(n, c), s_l_block_collection_with(block, indented, n, c))
}

/// [199] `s-l+block-scalar(n,c)`: `s-separate(n+1,c) ( c-ns-properties(n+1,c) s-separate(n+1,c) )? (
/// c-l+literal(n) | c-l+folded(n) )`.
pub open spec fn p_s_l_block_scalar(n: int, c: Ctx) -> P {
    node(
        cat3(
            p_s_separate(n + 1, c),
            g_opt(g_cat(p_c_ns_properties(n + 1, c), p_s_separate(n + 1, c))),
            g_alt(p_c_l_literal(n), p_c_l_folded(n)),
        ),
    )
}

/// [200] `s-l+block-collection(n,c)`: `( s-separate(n+1,c) c-ns-properties(n+1,c) )? s-l-comments (
/// seq-space(n,c) | l+block-mapping(n) )`.
pub open spec fn s_l_block_collection_with(block: Nested, indented: Nested, n: int, c: Ctx) -> P {
    node(
        cat3(
            g_opt(g_cat(p_s_separate(n + 1, c), p_c_ns_properties(n + 1, c))),
            p_s_l_comments(),
            g_alt(seq_space_with(indented, n, c), l_block_mapping_with(block, indented, n)),
        ),
    )
}

/// [201] `seq-space(n,c)`: `l+block-sequence(n-1)` for `BLOCK-OUT`, `l+block-sequence(n)` for `BLOCK-IN`.
pub open spec fn seq_space_with(indented: Nested, n: int, c: Ctx) -> P {
    match c {
        Ctx::BlockOut => l_block_sequence_with(indented, n - 1),
        Ctx::BlockIn => l_block_sequence_with(indented, n),
        Ctx::BlockKey => undefined(),
        Ctx::FlowIn => undefined(),
        Ctx::FlowOut => undefined(),
        Ctx::FlowKey => undefined(),
    }
}

/// `s-l+block-node` nested at most `d` deep: none at depth 0.
pub open spec fn block_node_at(d: nat) -> Nested
    decreases d,
{
    if d == 0 {
        |n: int, c: Ctx| undefined()
    } else {
        |n: int, c: Ctx|
            s_l_block_node_with(
                block_node_at((d - 1) as nat),
                block_indented_at((d - 1) as nat),
                n,
                c,
            )
    }
}

/// `s-l+block-indented` nested at most `d` deep: none at depth 0.
pub open spec fn block_indented_at(d: nat) -> Nested
    decreases d,
{
    if d == 0 {
        |n: int, c: Ctx| undefined()
    } else {
        |n: int, c: Ctx|
            s_l_block_indented_with(
                block_node_at((d - 1) as nat),
                block_indented_at((d - 1) as nat),
                n,
                c,
            )
    }
}

/// [196] `s-l+block-node(n,c)`, nested to any depth.
pub open spec fn p_s_l_block_node() -> Nested {
    |n: int, c: Ctx| g_some(|d: nat| block_node_at(d)(n, c))
}

/// [185] `s-l+block-indented(n,c)`, nested to any depth.
pub open spec fn p_s_l_block_indented() -> Nested {
    |n: int, c: Ctx| g_some(|d: nat| block_indented_at(d)(n, c))
}

} // verus!
