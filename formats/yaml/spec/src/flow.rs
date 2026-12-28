//! YAML 1.2.2 chapter 7, Flow Style Productions: [104] to [161].
//!
//! A flow collection contains nodes, which can be flow collections. As in the other formats (decision
//! 0004), each production that contains one takes [140] `c-flow-json-content` as a parameter, `json`;
//! `json_content_at(d)` is it nested at most `d` deep; and `p_c_flow_json_content` is their union. The
//! productions that contain themselves once more per entry or per line, [115], [124], [138] and [141], are
//! written the same way, by the number of entries or lines.
//! `interp::recursion` proves that each satisfies the production as the standard writes it.

#[cfg(verus_only)]
use crate::chars::*;
use crate::structures::Ctx;
#[cfg(verus_only)]
use crate::structures::*;
use crate::tree::P;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
use vstd::prelude::*;

verus! {

/// A production with the parameters `n` and `c`.
pub type Nested = spec_fn(int, Ctx) -> P;

// --- §7.1 Alias Nodes -----------------------------------------------------------------------------

/// [104] `c-ns-alias-node`: `c-alias ns-anchor-name`, where [14] `c-alias` is `'*'`.
pub open spec fn p_c_ns_alias_node() -> P {
    alias(g_cat(ch('*'), p_ns_anchor_name()))
}

// --- §7.2 Empty Nodes -----------------------------------------------------------------------------

/// [105] `e-scalar`: `""`.
pub open spec fn p_e_scalar() -> P {
    scalar(g_empty(), true)
}

/// [106] `e-node`: `e-scalar`.
pub open spec fn p_e_node() -> P {
    p_e_scalar()
}

// --- §7.3.1 Double-Quoted Style -------------------------------------------------------------------

/// [107] `nb-double-char`: `c-ns-esc-char | ( nb-json - c-escape - c-double-quote )`, where [41]
/// `c-escape` is `'\'` and [19] `c-double-quote` is `'"'`.
pub open spec fn p_nb_double_char() -> P {
    g_alt(
        p_c_ns_esc_char(),
        emit(|c: u32| is_nb_json(c) && c != '\\' as u32 && c != '"' as u32),
    )
}

/// [108] `ns-double-char`: `nb-double-char - s-white`.
pub open spec fn p_ns_double_char() -> P {
    g_minus(p_nb_double_char(), skip(|c: u32| is_s_white(c)))
}

/// [109] `c-double-quoted(n,c)`: `c-double-quote nb-double-text(n,c) c-double-quote`.
pub open spec fn p_c_double_quoted(n: int, c: Ctx) -> P {
    scalar(cat3(ch('"'), p_nb_double_text(n, c), ch('"')), false)
}

/// [110] `nb-double-text(n,c)`: `nb-double-multi-line(n)` for `FLOW-OUT` and `FLOW-IN`,
/// `nb-double-one-line` for `BLOCK-KEY` and `FLOW-KEY`.
pub open spec fn p_nb_double_text(n: int, c: Ctx) -> P {
    match c {
        Ctx::FlowOut => p_nb_double_multi_line(n),
        Ctx::FlowIn => p_nb_double_multi_line(n),
        Ctx::BlockKey => p_nb_double_one_line(),
        Ctx::FlowKey => p_nb_double_one_line(),
        Ctx::BlockOut => undefined(),
        Ctx::BlockIn => undefined(),
    }
}

/// [111] `nb-double-one-line`: `nb-double-char*`.
pub open spec fn p_nb_double_one_line() -> P {
    g_star(p_nb_double_char())
}

/// `s-white`, as content.
pub open spec fn white_content() -> P {
    emit(|c: u32| is_s_white(c))
}

/// [112] `s-double-escaped(n)`: `s-white* c-escape b-non-content l-empty(n,FLOW-IN)*
/// s-flow-line-prefix(n)`. The white space before the `\` is content.
pub open spec fn p_s_double_escaped(n: int) -> P {
    cat5(
        g_star(white_content()),
        ch('\\'),
        p_b_non_content(),
        g_star(p_l_empty(n, Ctx::FlowIn)),
        p_s_flow_line_prefix(n),
    )
}

/// [113] `s-double-break(n)`: `s-double-escaped(n) | s-flow-folded(n)`.
pub open spec fn p_s_double_break(n: int) -> P {
    g_alt(p_s_double_escaped(n), p_s_flow_folded(n))
}

/// [114] `nb-ns-double-in-line`: `( s-white* ns-double-char )*`.
pub open spec fn p_nb_ns_double_in_line() -> P {
    g_star(g_cat(g_star(white_content()), p_ns_double_char()))
}

/// [115] `s-double-next-line(n)`, with itself as the parameter `next`: `s-double-break(n) (
/// ns-double-char nb-ns-double-in-line ( s-double-next-line(n) | s-white* ) )?`.
pub open spec fn s_double_next_line_with(next: P, n: int) -> P {
    g_cat(
        p_s_double_break(n),
        g_opt(
            cat3(p_ns_double_char(), p_nb_ns_double_in_line(), g_alt(next, g_star(white_content()))),
        ),
    )
}

/// `s-double-next-line(n)` with at most `k` line breaks.
pub open spec fn s_double_next_line_at(k: nat, n: int) -> P
    decreases k,
{
    if k == 0 {
        undefined()
    } else {
        s_double_next_line_with(s_double_next_line_at((k - 1) as nat, n), n)
    }
}

/// [115] `s-double-next-line(n)`.
pub open spec fn p_s_double_next_line(n: int) -> P {
    g_some(|k: nat| s_double_next_line_at(k, n))
}

/// [116] `nb-double-multi-line(n)`: `nb-ns-double-in-line ( s-double-next-line(n) | s-white* )`.
pub open spec fn p_nb_double_multi_line(n: int) -> P {
    g_cat(p_nb_ns_double_in_line(), g_alt(p_s_double_next_line(n), g_star(white_content())))
}

// --- §7.3.2 Single-Quoted Style -------------------------------------------------------------------

/// [117] `c-quoted-quote`: `"''"`. It emits one `'`.
pub open spec fn p_c_quoted_quote() -> P {
    g_cat(ch('\''), emit_ch('\''))
}

/// [118] `nb-single-char`: `c-quoted-quote | ( nb-json - c-single-quote )`, where [18]
/// `c-single-quote` is `"'"`.
pub open spec fn p_nb_single_char() -> P {
    g_alt(p_c_quoted_quote(), emit(|c: u32| is_nb_json(c) && c != '\'' as u32))
}

/// [119] `ns-single-char`: `nb-single-char - s-white`.
pub open spec fn p_ns_single_char() -> P {
    g_minus(p_nb_single_char(), skip(|c: u32| is_s_white(c)))
}

/// [120] `c-single-quoted(n,c)`: `c-single-quote nb-single-text(n,c) c-single-quote`.
pub open spec fn p_c_single_quoted(n: int, c: Ctx) -> P {
    scalar(cat3(ch('\''), p_nb_single_text(n, c), ch('\'')), false)
}

/// [121] `nb-single-text(n,c)`: `nb-single-multi-line(n)` for `FLOW-OUT` and `FLOW-IN`,
/// `nb-single-one-line` for `BLOCK-KEY` and `FLOW-KEY`. The standard prints it without its parameter `n`
/// (ledger 0002).
pub open spec fn p_nb_single_text(n: int, c: Ctx) -> P {
    match c {
        Ctx::FlowOut => p_nb_single_multi_line(n),
        Ctx::FlowIn => p_nb_single_multi_line(n),
        Ctx::BlockKey => p_nb_single_one_line(),
        Ctx::FlowKey => p_nb_single_one_line(),
        Ctx::BlockOut => undefined(),
        Ctx::BlockIn => undefined(),
    }
}

/// [122] `nb-single-one-line`: `nb-single-char*`.
pub open spec fn p_nb_single_one_line() -> P {
    g_star(p_nb_single_char())
}

/// [123] `nb-ns-single-in-line`: `( s-white* ns-single-char )*`.
pub open spec fn p_nb_ns_single_in_line() -> P {
    g_star(g_cat(g_star(white_content()), p_ns_single_char()))
}

/// [124] `s-single-next-line(n)`, with itself as the parameter `next`: `s-flow-folded(n) (
/// ns-single-char nb-ns-single-in-line ( s-single-next-line(n) | s-white* ) )?`.
pub open spec fn s_single_next_line_with(next: P, n: int) -> P {
    g_cat(
        p_s_flow_folded(n),
        g_opt(
            cat3(p_ns_single_char(), p_nb_ns_single_in_line(), g_alt(next, g_star(white_content()))),
        ),
    )
}

/// `s-single-next-line(n)` with at most `k` line breaks.
pub open spec fn s_single_next_line_at(k: nat, n: int) -> P
    decreases k,
{
    if k == 0 {
        undefined()
    } else {
        s_single_next_line_with(s_single_next_line_at((k - 1) as nat, n), n)
    }
}

/// [124] `s-single-next-line(n)`.
pub open spec fn p_s_single_next_line(n: int) -> P {
    g_some(|k: nat| s_single_next_line_at(k, n))
}

/// [125] `nb-single-multi-line(n)`: `nb-ns-single-in-line ( s-single-next-line(n) | s-white* )`.
pub open spec fn p_nb_single_multi_line(n: int) -> P {
    g_cat(p_nb_ns_single_in_line(), g_alt(p_s_single_next_line(n), g_star(white_content())))
}

// --- §7.3.3 Plain Style ---------------------------------------------------------------------------

/// [126] `ns-plain-first(c)`: `( ns-char - c-indicator ) | ( ( c-mapping-key | c-mapping-value |
/// c-sequence-entry ) [ lookahead = ns-plain-safe(c) ] )`, the three being `'?'`, `':'` and `'-'`.
pub open spec fn p_ns_plain_first(c: Ctx) -> P {
    g_alt(
        emit(|x: u32| is_ns_char(x) && !is_c_indicator(x)),
        g_cat(
            alt3(emit_ch('?'), emit_ch(':'), emit_ch('-')),
            g_ahead(skip(|x: u32| is_ns_plain_safe(x, c))),
        ),
    )
}

/// [127] `ns-plain-safe(c)`: `ns-plain-safe-out` for `FLOW-OUT` and `BLOCK-KEY`, `ns-plain-safe-in` for
/// `FLOW-IN` and `FLOW-KEY`.
pub open spec fn is_ns_plain_safe(x: u32, c: Ctx) -> bool {
    match c {
        Ctx::FlowOut => is_ns_plain_safe_out(x),
        Ctx::FlowIn => is_ns_plain_safe_in(x),
        Ctx::BlockKey => is_ns_plain_safe_out(x),
        Ctx::FlowKey => is_ns_plain_safe_in(x),
        Ctx::BlockOut => false,
        Ctx::BlockIn => false,
    }
}

/// [128] `ns-plain-safe-out`: `ns-char`.
pub open spec fn is_ns_plain_safe_out(x: u32) -> bool {
    is_ns_char(x)
}

/// [129] `ns-plain-safe-in`: `ns-char - c-flow-indicator`.
pub open spec fn is_ns_plain_safe_in(x: u32) -> bool {
    is_ns_char(x) && !is_c_flow_indicator(x)
}

/// [130] `ns-plain-char(c)`: `( ns-plain-safe(c) - c-mapping-value - c-comment ) | ( [ lookbehind =
/// ns-char ] c-comment ) | ( c-mapping-value [ lookahead = ns-plain-safe(c) ] )`.
pub open spec fn p_ns_plain_char(c: Ctx) -> P {
    alt3(
        emit(|x: u32| is_ns_plain_safe(x, c) && x != ':' as u32 && x != '#' as u32),
        g_cat(g_behind(skip(|x: u32| is_ns_char(x))), emit_ch('#')),
        g_cat(emit_ch(':'), g_ahead(skip(|x: u32| is_ns_plain_safe(x, c)))),
    )
}

/// [131] `ns-plain(n,c)`: `ns-plain-multi-line(n,c)` for `FLOW-OUT` and `FLOW-IN`,
/// `ns-plain-one-line(c)` for `BLOCK-KEY` and `FLOW-KEY`.
pub open spec fn p_ns_plain(n: int, c: Ctx) -> P {
    scalar(
        match c {
            Ctx::FlowOut => p_ns_plain_multi_line(n, c),
            Ctx::FlowIn => p_ns_plain_multi_line(n, c),
            Ctx::BlockKey => p_ns_plain_one_line(c),
            Ctx::FlowKey => p_ns_plain_one_line(c),
            Ctx::BlockOut => undefined(),
            Ctx::BlockIn => undefined(),
        },
        true,
    )
}

/// [132] `nb-ns-plain-in-line(c)`: `( s-white* ns-plain-char(c) )*`.
pub open spec fn p_nb_ns_plain_in_line(c: Ctx) -> P {
    g_star(g_cat(g_star(white_content()), p_ns_plain_char(c)))
}

/// [133] `ns-plain-one-line(c)`: `ns-plain-first(c) nb-ns-plain-in-line(c)`.
pub open spec fn p_ns_plain_one_line(c: Ctx) -> P {
    g_cat(p_ns_plain_first(c), p_nb_ns_plain_in_line(c))
}

/// [134] `s-ns-plain-next-line(n,c)`: `s-flow-folded(n) ns-plain-char(c) nb-ns-plain-in-line(c)`.
pub open spec fn p_s_ns_plain_next_line(n: int, c: Ctx) -> P {
    cat3(p_s_flow_folded(n), p_ns_plain_char(c), p_nb_ns_plain_in_line(c))
}

/// [135] `ns-plain-multi-line(n,c)`: `ns-plain-one-line(c) s-ns-plain-next-line(n,c)*`.
pub open spec fn p_ns_plain_multi_line(n: int, c: Ctx) -> P {
    g_cat(p_ns_plain_one_line(c), g_star(p_s_ns_plain_next_line(n, c)))
}

// --- §7.4 Flow Collection Styles ------------------------------------------------------------------

/// The context inside a flow collection in the context `c`, which [136] and [140] use: `FLOW-IN` in
/// `FLOW-OUT` and `FLOW-IN`, `FLOW-KEY` in `BLOCK-KEY` and `FLOW-KEY`. The standard gives it only as
/// part of [136] (ledger 0003).
pub open spec fn in_flow(c: Ctx) -> Ctx {
    match c {
        Ctx::FlowOut => Ctx::FlowIn,
        Ctx::FlowIn => Ctx::FlowIn,
        Ctx::BlockKey => Ctx::FlowKey,
        Ctx::FlowKey => Ctx::FlowKey,
        Ctx::BlockOut => c,
        Ctx::BlockIn => c,
    }
}

/// [136] `in-flow(n,c)`: `ns-s-flow-seq-entries(n,FLOW-IN)` for `FLOW-OUT` and `FLOW-IN`,
/// `ns-s-flow-seq-entries(n,FLOW-KEY)` for `BLOCK-KEY` and `FLOW-KEY`.
pub open spec fn in_flow_with(json: Nested, n: int, c: Ctx) -> P {
    ns_s_flow_seq_entries_with(json, n, in_flow(c))
}

/// [137] `c-flow-sequence(n,c)`: `c-sequence-start s-separate(n,c)? in-flow(n,c)? c-sequence-end`, where
/// [8] `c-sequence-start` is `'['` and [9] `c-sequence-end` is `']'`.
pub open spec fn c_flow_sequence_with(json: Nested, n: int, c: Ctx) -> P {
    sequence(cat4(ch('['), g_opt(p_s_separate(n, c)), g_opt(in_flow_with(json, n, c)), ch(']')))
}

/// [138] `ns-s-flow-seq-entries(n,c)`, with itself as the parameter `more`: `ns-flow-seq-entry(n,c)
/// s-separate(n,c)? ( c-collect-entry s-separate(n,c)? ns-s-flow-seq-entries(n,c)? )?`, where [7]
/// `c-collect-entry` is `','`.
pub open spec fn flow_entries_with(entry: P, more: P, n: int, c: Ctx) -> P {
    cat3(
        entry,
        g_opt(p_s_separate(n, c)),
        g_opt(cat3(ch(','), g_opt(p_s_separate(n, c)), g_opt(more))),
    )
}

/// At most `k` entries, each in `entry`, separated as [138] and [141] say.
pub open spec fn flow_entries_at(k: nat, entry: P, n: int, c: Ctx) -> P
    decreases k,
{
    if k == 0 {
        undefined()
    } else {
        flow_entries_with(entry, flow_entries_at((k - 1) as nat, entry, n, c), n, c)
    }
}

/// [138] `ns-s-flow-seq-entries(n,c)`.
pub open spec fn ns_s_flow_seq_entries_with(json: Nested, n: int, c: Ctx) -> P {
    g_some(|k: nat| flow_entries_at(k, ns_flow_seq_entry_with(json, n, c), n, c))
}

/// [139] `ns-flow-seq-entry(n,c)`: `ns-flow-pair(n,c) | ns-flow-node(n,c)`.
pub open spec fn ns_flow_seq_entry_with(json: Nested, n: int, c: Ctx) -> P {
    g_alt(ns_flow_pair_with(json, n, c), ns_flow_node_with(json, n, c))
}

/// [140] `c-flow-mapping(n,c)`: `c-mapping-start s-separate(n,c)? ns-s-flow-map-entries(n,in-flow(c))?
/// c-mapping-end`, where [10] `c-mapping-start` is `'{'` and [11] `c-mapping-end` is `'}'`.
pub open spec fn c_flow_mapping_with(json: Nested, n: int, c: Ctx) -> P {
    mapping(
        cat4(
            ch('{'),
            g_opt(p_s_separate(n, c)),
            g_opt(ns_s_flow_map_entries_with(json, n, in_flow(c))),
            ch('}'),
        ),
    )
}

/// [141] `ns-s-flow-map-entries(n,c)`: `ns-flow-map-entry(n,c) s-separate(n,c)? ( c-collect-entry
/// s-separate(n,c)? ns-s-flow-map-entries(n,c)? )?`.
pub open spec fn ns_s_flow_map_entries_with(json: Nested, n: int, c: Ctx) -> P {
    g_some(|k: nat| flow_entries_at(k, ns_flow_map_entry_with(json, n, c), n, c))
}

/// [142] `ns-flow-map-entry(n,c)`: `( c-mapping-key s-separate(n,c) ns-flow-map-explicit-entry(n,c) ) |
/// ns-flow-map-implicit-entry(n,c)`, where [5] `c-mapping-key` is `'?'`.
pub open spec fn ns_flow_map_entry_with(json: Nested, n: int, c: Ctx) -> P {
    g_alt(
        cat3(ch('?'), p_s_separate(n, c), ns_flow_map_explicit_entry_with(json, n, c)),
        ns_flow_map_implicit_entry_with(json, n, c),
    )
}

/// [143] `ns-flow-map-explicit-entry(n,c)`: `ns-flow-map-implicit-entry(n,c) | ( e-node e-node )`.
pub open spec fn ns_flow_map_explicit_entry_with(json: Nested, n: int, c: Ctx) -> P {
    g_alt(ns_flow_map_implicit_entry_with(json, n, c), g_cat(p_e_node(), p_e_node()))
}

/// [144] `ns-flow-map-implicit-entry(n,c)`: `ns-flow-map-yaml-key-entry(n,c) |
/// c-ns-flow-map-empty-key-entry(n,c) | c-ns-flow-map-json-key-entry(n,c)`.
pub open spec fn ns_flow_map_implicit_entry_with(json: Nested, n: int, c: Ctx) -> P {
    alt3(
        ns_flow_map_yaml_key_entry_with(json, n, c),
        c_ns_flow_map_empty_key_entry_with(json, n, c),
        c_ns_flow_map_json_key_entry_with(json, n, c),
    )
}

/// [145] `ns-flow-map-yaml-key-entry(n,c)`: `ns-flow-yaml-node(n,c) ( ( s-separate(n,c)?
/// c-ns-flow-map-separate-value(n,c) ) | e-node )`.
pub open spec fn ns_flow_map_yaml_key_entry_with(json: Nested, n: int, c: Ctx) -> P {
    g_cat(
        p_ns_flow_yaml_node(n, c),
        g_alt(
            g_cat(g_opt(p_s_separate(n, c)), c_ns_flow_map_separate_value_with(json, n, c)),
            p_e_node(),
        ),
    )
}

/// [146] `c-ns-flow-map-empty-key-entry(n,c)`: `e-node c-ns-flow-map-separate-value(n,c)`.
pub open spec fn c_ns_flow_map_empty_key_entry_with(json: Nested, n: int, c: Ctx) -> P {
    g_cat(p_e_node(), c_ns_flow_map_separate_value_with(json, n, c))
}

/// [147] `c-ns-flow-map-separate-value(n,c)`: `c-mapping-value [ lookahead ≠ ns-plain-safe(c) ] (
/// ( s-separate(n,c) ns-flow-node(n,c) ) | e-node )`, where [6] `c-mapping-value` is `':'`.
pub open spec fn c_ns_flow_map_separate_value_with(json: Nested, n: int, c: Ctx) -> P {
    cat3(
        ch(':'),
        g_not_ahead(skip(|x: u32| is_ns_plain_safe(x, c))),
        g_alt(g_cat(p_s_separate(n, c), ns_flow_node_with(json, n, c)), p_e_node()),
    )
}

/// [148] `c-ns-flow-map-json-key-entry(n,c)`: `c-flow-json-node(n,c) ( ( s-separate(n,c)?
/// c-ns-flow-map-adjacent-value(n,c) ) | e-node )`.
pub open spec fn c_ns_flow_map_json_key_entry_with(json: Nested, n: int, c: Ctx) -> P {
    g_cat(
        c_flow_json_node_with(json, n, c),
        g_alt(
            g_cat(g_opt(p_s_separate(n, c)), c_ns_flow_map_adjacent_value_with(json, n, c)),
            p_e_node(),
        ),
    )
}

/// [149] `c-ns-flow-map-adjacent-value(n,c)`: `c-mapping-value ( ( s-separate(n,c)? ns-flow-node(n,c) ) |
/// e-node )`.
pub open spec fn c_ns_flow_map_adjacent_value_with(json: Nested, n: int, c: Ctx) -> P {
    g_cat(
        ch(':'),
        g_alt(g_cat(g_opt(p_s_separate(n, c)), ns_flow_node_with(json, n, c)), p_e_node()),
    )
}

/// [150] `ns-flow-pair(n,c)`: `( c-mapping-key s-separate(n,c) ns-flow-map-explicit-entry(n,c) ) |
/// ns-flow-pair-entry(n,c)`. It is a mapping with one entry.
pub open spec fn ns_flow_pair_with(json: Nested, n: int, c: Ctx) -> P {
    mapping(
        g_alt(
            cat3(ch('?'), p_s_separate(n, c), ns_flow_map_explicit_entry_with(json, n, c)),
            ns_flow_pair_entry_with(json, n, c),
        ),
    )
}

/// [151] `ns-flow-pair-entry(n,c)`: `ns-flow-pair-yaml-key-entry(n,c) |
/// c-ns-flow-map-empty-key-entry(n,c) | c-ns-flow-pair-json-key-entry(n,c)`.
pub open spec fn ns_flow_pair_entry_with(json: Nested, n: int, c: Ctx) -> P {
    alt3(
        ns_flow_pair_yaml_key_entry_with(json, n, c),
        c_ns_flow_map_empty_key_entry_with(json, n, c),
        c_ns_flow_pair_json_key_entry_with(json, n, c),
    )
}

/// [152] `ns-flow-pair-yaml-key-entry(n,c)`: `ns-s-implicit-yaml-key(FLOW-KEY)
/// c-ns-flow-map-separate-value(n,c)`.
pub open spec fn ns_flow_pair_yaml_key_entry_with(json: Nested, n: int, c: Ctx) -> P {
    g_cat(p_ns_s_implicit_yaml_key(Ctx::FlowKey), c_ns_flow_map_separate_value_with(json, n, c))
}

/// [153] `c-ns-flow-pair-json-key-entry(n,c)`: `c-s-implicit-json-key(FLOW-KEY)
/// c-ns-flow-map-adjacent-value(n,c)`.
pub open spec fn c_ns_flow_pair_json_key_entry_with(json: Nested, n: int, c: Ctx) -> P {
    g_cat(
        c_s_implicit_json_key_with(json, Ctx::FlowKey),
        c_ns_flow_map_adjacent_value_with(json, n, c),
    )
}

/// "At most 1024 characters altogether", the comment in [154] and [155].
pub open spec fn at_most_1024(a: P) -> P {
    g_where(a, |t: Seq<u32>, i: int, j: int| j - i <= 1024)
}

/// [154] `ns-s-implicit-yaml-key(c)`: `ns-flow-yaml-node(0,c) s-separate-in-line?`, at most 1024
/// characters.
pub open spec fn p_ns_s_implicit_yaml_key(c: Ctx) -> P {
    at_most_1024(g_cat(p_ns_flow_yaml_node(0, c), g_opt(p_s_separate_in_line())))
}

/// [155] `c-s-implicit-json-key(c)`: `c-flow-json-node(0,c) s-separate-in-line?`, at most 1024 characters.
pub open spec fn c_s_implicit_json_key_with(json: Nested, c: Ctx) -> P {
    at_most_1024(g_cat(c_flow_json_node_with(json, 0, c), g_opt(p_s_separate_in_line())))
}

// --- §7.5 Flow Nodes ------------------------------------------------------------------------------

/// [156] `ns-flow-yaml-content(n,c)`: `ns-plain(n,c)`.
pub open spec fn p_ns_flow_yaml_content(n: int, c: Ctx) -> P {
    p_ns_plain(n, c)
}

/// [157] `c-flow-json-content(n,c)`: `c-flow-sequence(n,c) | c-flow-mapping(n,c) | c-single-quoted(n,c) |
/// c-double-quoted(n,c)`.
pub open spec fn c_flow_json_content_with(json: Nested, n: int, c: Ctx) -> P {
    alt4(
        c_flow_sequence_with(json, n, c),
        c_flow_mapping_with(json, n, c),
        p_c_single_quoted(n, c),
        p_c_double_quoted(n, c),
    )
}

/// `c-flow-json-content` nested at most `d` deep: none at depth 0.
pub open spec fn json_content_at(d: nat) -> Nested
    decreases d,
{
    if d == 0 {
        |n: int, c: Ctx| undefined()
    } else {
        |n: int, c: Ctx| c_flow_json_content_with(json_content_at((d - 1) as nat), n, c)
    }
}

/// [157] `c-flow-json-content(n,c)`, nested to any depth.
pub open spec fn p_c_flow_json_content() -> Nested {
    |n: int, c: Ctx| g_some(|d: nat| json_content_at(d)(n, c))
}

/// [158] `ns-flow-content(n,c)`: `ns-flow-yaml-content(n,c) | c-flow-json-content(n,c)`.
pub open spec fn ns_flow_content_with(json: Nested, n: int, c: Ctx) -> P {
    g_alt(p_ns_flow_yaml_content(n, c), json(n, c))
}

/// [159] `ns-flow-yaml-node(n,c)`: `c-ns-alias-node | ns-flow-yaml-content(n,c) | ( c-ns-properties(n,c) (
/// ( s-separate(n,c) ns-flow-yaml-content(n,c) ) | e-scalar ) )`.
pub open spec fn p_ns_flow_yaml_node(n: int, c: Ctx) -> P {
    alt3(
        p_c_ns_alias_node(),
        p_ns_flow_yaml_content(n, c),
        node(
            g_cat(
                p_c_ns_properties(n, c),
                g_alt(g_cat(p_s_separate(n, c), p_ns_flow_yaml_content(n, c)), p_e_scalar()),
            ),
        ),
    )
}

/// [160] `c-flow-json-node(n,c)`: `( c-ns-properties(n,c) s-separate(n,c) )? c-flow-json-content(n,c)`.
pub open spec fn c_flow_json_node_with(json: Nested, n: int, c: Ctx) -> P {
    node(g_cat(g_opt(g_cat(p_c_ns_properties(n, c), p_s_separate(n, c))), json(n, c)))
}

/// [161] `ns-flow-node(n,c)`: `c-ns-alias-node | ns-flow-content(n,c) | ( c-ns-properties(n,c) (
/// ( s-separate(n,c) ns-flow-content(n,c) ) | e-scalar ) )`.
pub open spec fn ns_flow_node_with(json: Nested, n: int, c: Ctx) -> P {
    alt3(
        p_c_ns_alias_node(),
        ns_flow_content_with(json, n, c),
        node(
            g_cat(
                p_c_ns_properties(n, c),
                g_alt(g_cat(p_s_separate(n, c), ns_flow_content_with(json, n, c)), p_e_scalar()),
            ),
        ),
    )
}

/// [161] `ns-flow-node(n,c)`, nested to any depth.
pub open spec fn p_ns_flow_node(n: int, c: Ctx) -> P {
    ns_flow_node_with(p_c_flow_json_content(), n, c)
}

} // verus!
