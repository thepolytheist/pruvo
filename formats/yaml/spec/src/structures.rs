//! YAML 1.2.2 chapter 6, Structural Productions: [63] to [103].

#[cfg(verus_only)]
use crate::chars::*;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// The context `c` of a production, §4.2.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ctx {
    /// Inside a block sequence.
    BlockIn,
    /// Inside a block mapping.
    BlockOut,
    /// Inside a block key.
    BlockKey,
    /// Inside a flow collection.
    FlowIn,
    /// Outside a flow collection.
    FlowOut,
    /// Inside a flow key.
    FlowKey,
}

// --- §6.1 Indentation Spaces ----------------------------------------------------------------------

/// [63] `s-indent(n)`: `s-indent(0)` is `<empty>`, `s-indent(n+1)` is `s-space s-indent(n)`.
pub open spec fn p_s_indent(n: int) -> P
    decreases n,
{
    if n < 0 {
        undefined()
    } else if n == 0 {
        g_empty()
    } else {
        g_cat(skip(|c: u32| is_s_space(c)), p_s_indent(n - 1))
    }
}

/// [64] `s-indent-less-than(n)`: `s-indent-less-than(1)` is `<empty>`, `s-indent-less-than(n+1)` is
/// `s-space s-indent-less-than(n) | <empty>`.
pub open spec fn p_s_indent_less_than(n: int) -> P
    decreases n,
{
    if n < 1 {
        undefined()
    } else if n == 1 {
        g_empty()
    } else {
        g_alt(g_cat(skip(|c: u32| is_s_space(c)), p_s_indent_less_than(n - 1)), g_empty())
    }
}

/// [65] `s-indent-less-or-equal(n)`: `s-indent-less-or-equal(0)` is `<empty>`,
/// `s-indent-less-or-equal(n+1)` is `s-space s-indent-less-or-equal(n) | <empty>`.
pub open spec fn p_s_indent_less_or_equal(n: int) -> P
    decreases n,
{
    if n < 0 {
        undefined()
    } else if n == 0 {
        g_empty()
    } else {
        g_alt(g_cat(skip(|c: u32| is_s_space(c)), p_s_indent_less_or_equal(n - 1)), g_empty())
    }
}

// --- §6.2 Separation Spaces -----------------------------------------------------------------------

/// [66] `s-separate-in-line`: `s-white+ | <start-of-line>`.
pub open spec fn p_s_separate_in_line() -> P {
    g_alt(g_plus(skip(|c: u32| is_s_white(c))), start_of_line())
}

// --- §6.3 Line Prefixes ---------------------------------------------------------------------------

/// [67] `s-line-prefix(n,c)`: `s-block-line-prefix(n)` for `BLOCK-OUT` and `BLOCK-IN`,
/// `s-flow-line-prefix(n)` for `FLOW-OUT` and `FLOW-IN`.
pub open spec fn p_s_line_prefix(n: int, c: Ctx) -> P {
    match c {
        Ctx::BlockOut => p_s_block_line_prefix(n),
        Ctx::BlockIn => p_s_block_line_prefix(n),
        Ctx::FlowOut => p_s_flow_line_prefix(n),
        Ctx::FlowIn => p_s_flow_line_prefix(n),
        Ctx::BlockKey => undefined(),
        Ctx::FlowKey => undefined(),
    }
}

/// [68] `s-block-line-prefix(n)`: `s-indent(n)`.
pub open spec fn p_s_block_line_prefix(n: int) -> P {
    p_s_indent(n)
}

/// [69] `s-flow-line-prefix(n)`: `s-indent(n) s-separate-in-line?`.
pub open spec fn p_s_flow_line_prefix(n: int) -> P {
    g_cat(p_s_indent(n), g_opt(p_s_separate_in_line()))
}

// --- §6.4 Empty Lines -----------------------------------------------------------------------------

/// [70] `l-empty(n,c)`: `( s-line-prefix(n,c) | s-indent-less-than(n) ) b-as-line-feed`.
pub open spec fn p_l_empty(n: int, c: Ctx) -> P {
    g_cat(g_alt(p_s_line_prefix(n, c), p_s_indent_less_than(n)), p_b_as_line_feed())
}

// --- §6.5 Line Folding ----------------------------------------------------------------------------

/// [71] `b-l-trimmed(n,c)`: `b-non-content l-empty(n,c)+`.
pub open spec fn p_b_l_trimmed(n: int, c: Ctx) -> P {
    g_cat(p_b_non_content(), g_plus(p_l_empty(n, c)))
}

/// [72] `b-as-space`: `b-break`. It emits a space.
pub open spec fn p_b_as_space() -> P {
    standing_for(p_b_break(), 0x20)
}

/// [73] `b-l-folded(n,c)`: `b-l-trimmed(n,c) | b-as-space`.
pub open spec fn p_b_l_folded(n: int, c: Ctx) -> P {
    g_alt(p_b_l_trimmed(n, c), p_b_as_space())
}

/// [74] `s-flow-folded(n)`: `s-separate-in-line? b-l-folded(n,FLOW-IN) s-flow-line-prefix(n)`.
pub open spec fn p_s_flow_folded(n: int) -> P {
    cat3(g_opt(p_s_separate_in_line()), p_b_l_folded(n, Ctx::FlowIn), p_s_flow_line_prefix(n))
}

// --- §6.6 Comments --------------------------------------------------------------------------------

/// [75] `c-nb-comment-text`: `c-comment nb-char*`, where [12] `c-comment` is `'#'`.
pub open spec fn p_c_nb_comment_text() -> P {
    g_cat(ch('#'), g_star(skip(|c: u32| is_nb_char(c))))
}

/// [76] `b-comment`: `b-non-content | <end-of-input>`.
pub open spec fn p_b_comment() -> P {
    g_alt(p_b_non_content(), g_end())
}

/// [77] `s-b-comment`: `( s-separate-in-line c-nb-comment-text? )? b-comment`.
pub open spec fn p_s_b_comment() -> P {
    g_cat(g_opt(g_cat(p_s_separate_in_line(), g_opt(p_c_nb_comment_text()))), p_b_comment())
}

/// [78] `l-comment`: `s-separate-in-line c-nb-comment-text? b-comment`.
pub open spec fn p_l_comment() -> P {
    cat3(p_s_separate_in_line(), g_opt(p_c_nb_comment_text()), p_b_comment())
}

/// [79] `s-l-comments`: `( s-b-comment | <start-of-line> ) l-comment*`.
pub open spec fn p_s_l_comments() -> P {
    g_cat(g_alt(p_s_b_comment(), start_of_line()), g_star(p_l_comment()))
}

// --- §6.7 Separation Lines ------------------------------------------------------------------------

/// [80] `s-separate(n,c)`: `s-separate-in-line` for `BLOCK-KEY` and `FLOW-KEY`, `s-separate-lines(n)` for
/// the others.
pub open spec fn p_s_separate(n: int, c: Ctx) -> P {
    match c {
        Ctx::BlockOut => p_s_separate_lines(n),
        Ctx::BlockIn => p_s_separate_lines(n),
        Ctx::FlowOut => p_s_separate_lines(n),
        Ctx::FlowIn => p_s_separate_lines(n),
        Ctx::BlockKey => p_s_separate_in_line(),
        Ctx::FlowKey => p_s_separate_in_line(),
    }
}

/// [81] `s-separate-lines(n)`: `( s-l-comments s-flow-line-prefix(n) ) | s-separate-in-line`.
pub open spec fn p_s_separate_lines(n: int) -> P {
    g_alt(g_cat(p_s_l_comments(), p_s_flow_line_prefix(n)), p_s_separate_in_line())
}

// --- §6.8 Directives ------------------------------------------------------------------------------

/// [82] `l-directive`: `c-directive ( ns-yaml-directive | ns-tag-directive | ns-reserved-directive )
/// s-l-comments`, where [20] `c-directive` is `'%'`.
pub open spec fn p_l_directive() -> P {
    cat3(
        ch('%'),
        alt3(p_ns_yaml_directive(), p_ns_tag_directive(), p_ns_reserved_directive()),
        p_s_l_comments(),
    )
}

/// `YAML` or `TAG`, as a whole name.
pub open spec fn yaml_or_tag() -> P {
    g_cat(g_alt(g_lit(str("YAML")), g_lit(str("TAG"))), g_not_ahead(skip(|c: u32| is_ns_char(c))))
}

/// [83] `ns-reserved-directive`: `ns-directive-name ( s-separate-in-line ns-directive-parameter )*`.
///
/// Added (scope record, section 3): the name is not `YAML` or `TAG`.
pub open spec fn p_ns_reserved_directive() -> P {
    reserved_directive(
        cat3(
            g_not_ahead(yaml_or_tag()),
            p_ns_directive_name(),
            g_star(g_cat(p_s_separate_in_line(), p_ns_directive_parameter())),
        ),
    )
}

/// [84] `ns-directive-name`: `ns-char+`.
pub open spec fn p_ns_directive_name() -> P {
    text(g_plus(emit(|c: u32| is_ns_char(c))))
}

/// [85] `ns-directive-parameter`: `ns-char+`.
///
/// Added (record 0002, section 2): it does not start with `#`, which starts a comment there.
pub open spec fn p_ns_directive_parameter() -> P {
    text(g_cat(g_not_ahead(ch('#')), g_plus(emit(|c: u32| is_ns_char(c)))))
}

/// [86] `ns-yaml-directive`: `"YAML" s-separate-in-line ns-yaml-version`.
pub open spec fn p_ns_yaml_directive() -> P {
    yaml_directive(cat3(g_lit(str("YAML")), p_s_separate_in_line(), p_ns_yaml_version()))
}

/// [87] `ns-yaml-version`: `ns-dec-digit+ '.' ns-dec-digit+`.
pub open spec fn p_ns_yaml_version() -> P {
    cat3(
        text(g_plus(emit(|c: u32| is_ns_dec_digit(c)))),
        ch('.'),
        text(g_plus(emit(|c: u32| is_ns_dec_digit(c)))),
    )
}

/// [88] `ns-tag-directive`: `"TAG" s-separate-in-line c-tag-handle s-separate-in-line ns-tag-prefix`.
pub open spec fn p_ns_tag_directive() -> P {
    tag_directive(
        cat5(
            g_lit(str("TAG")),
            p_s_separate_in_line(),
            p_c_tag_handle(),
            p_s_separate_in_line(),
            p_ns_tag_prefix(),
        ),
    )
}

/// [89] `c-tag-handle`: `c-named-tag-handle | c-secondary-tag-handle | c-primary-tag-handle`.
pub open spec fn p_c_tag_handle() -> P {
    text(alt3(p_c_named_tag_handle(), p_c_secondary_tag_handle(), p_c_primary_tag_handle()))
}

/// [90] `c-primary-tag-handle`: `'!'`.
pub open spec fn p_c_primary_tag_handle() -> P {
    emit_ch('!')
}

/// [91] `c-secondary-tag-handle`: `"!!"`.
pub open spec fn p_c_secondary_tag_handle() -> P {
    g_cat(emit_ch('!'), emit_ch('!'))
}

/// [92] `c-named-tag-handle`: `c-tag ns-word-char+ c-tag`, where [15] `c-tag` is `'!'`.
pub open spec fn p_c_named_tag_handle() -> P {
    cat3(emit_ch('!'), g_plus(emit(|c: u32| is_ns_word_char(c))), emit_ch('!'))
}

/// [93] `ns-tag-prefix`: `c-ns-local-tag-prefix | ns-global-tag-prefix`.
pub open spec fn p_ns_tag_prefix() -> P {
    text(g_alt(p_c_ns_local_tag_prefix(), p_ns_global_tag_prefix()))
}

/// [94] `c-ns-local-tag-prefix`: `c-tag ns-uri-char*`.
pub open spec fn p_c_ns_local_tag_prefix() -> P {
    g_cat(emit_ch('!'), g_star(p_ns_uri_char()))
}

/// [95] `ns-global-tag-prefix`: `ns-tag-char ns-uri-char*`.
pub open spec fn p_ns_global_tag_prefix() -> P {
    g_cat(p_ns_tag_char(), g_star(p_ns_uri_char()))
}

// --- §6.9 Node Properties -------------------------------------------------------------------------

/// [96] `c-ns-properties(n,c)`: `( c-ns-tag-property ( s-separate(n,c) c-ns-anchor-property )? ) |
/// ( c-ns-anchor-property ( s-separate(n,c) c-ns-tag-property )? )`.
pub open spec fn p_c_ns_properties(n: int, c: Ctx) -> P {
    g_alt(
        g_cat(p_c_ns_tag_property(), g_opt(g_cat(p_s_separate(n, c), p_c_ns_anchor_property()))),
        g_cat(p_c_ns_anchor_property(), g_opt(g_cat(p_s_separate(n, c), p_c_ns_tag_property()))),
    )
}

/// [97] `c-ns-tag-property`: `c-verbatim-tag | c-ns-shorthand-tag | c-non-specific-tag`.
pub open spec fn p_c_ns_tag_property() -> P {
    alt3(p_c_verbatim_tag(), p_c_ns_shorthand_tag(), p_c_non_specific_tag())
}

/// [98] `c-verbatim-tag`: `"!<" ns-uri-char+ '>'`.
pub open spec fn p_c_verbatim_tag() -> P {
    verbatim_tag(cat3(g_lit(str("!<")), g_plus(p_ns_uri_char()), ch('>')))
}

/// [99] `c-ns-shorthand-tag`: `c-tag-handle ns-tag-char+`.
///
/// Added (scope record, section 3): it takes every `ns-tag-char` it can.
pub open spec fn p_c_ns_shorthand_tag() -> P {
    shorthand_tag(
        cat3(p_c_tag_handle(), text(g_plus(p_ns_tag_char())), g_not_ahead(p_ns_tag_char())),
    )
}

/// [100] `c-non-specific-tag`: `'!'`.
///
/// Added (scope record, section 3): no `ns-tag-char` follows.
pub open spec fn p_c_non_specific_tag() -> P {
    non_specific_tag(g_cat(ch('!'), g_not_ahead(p_ns_tag_char())))
}

/// [101] `c-ns-anchor-property`: `c-anchor ns-anchor-name`, where [13] `c-anchor` is `'&'`.
pub open spec fn p_c_ns_anchor_property() -> P {
    anchor(g_cat(ch('&'), p_ns_anchor_name()))
}

/// [102] `ns-anchor-char`: `ns-char - c-flow-indicator`.
pub open spec fn is_ns_anchor_char(c: u32) -> bool {
    is_ns_char(c) && !is_c_flow_indicator(c)
}

/// [103] `ns-anchor-name`: `ns-anchor-char+`.
///
/// Added (scope record, section 3): it takes every `ns-anchor-char` it can.
pub open spec fn p_ns_anchor_name() -> P {
    g_cat(
        g_plus(emit(|c: u32| is_ns_anchor_char(c))),
        g_not_ahead(skip(|c: u32| is_ns_anchor_char(c))),
    )
}

} // verus!
