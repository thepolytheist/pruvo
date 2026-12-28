//! Worked examples: what the definitions say about particular inputs, each checked by Verus. They guard
//! against a definition that is consistent but wrong. The grammar as a whole was also run on the YAML test
//! suite, outside Verus (`formats/yaml/docs/0002-theorems.md`, section 5).

#[cfg(verus_only)]
use crate::block::*;
#[cfg(verus_only)]
use crate::chars::*;
#[cfg(verus_only)]
use crate::compose::*;
#[cfg(verus_only)]
use crate::encoding::*;
#[cfg(verus_only)]
use crate::flow::*;
#[cfg(verus_only)]
use crate::stream::*;
#[cfg(verus_only)]
use crate::structures::*;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

// --- Encodings (§5.2) -----------------------------------------------------------------------------

/// One row of the table each, with `-` as the ASCII character, and the default.
proof fn example_detect()
    ensures
        detect(seq![0x00, 0x00, 0xFE, 0xFF]) == Encoding::Utf32Be,
        detect(seq![0x00, 0x00, 0x00, 0x2D]) == Encoding::Utf32Be,
        detect(seq![0xFF, 0xFE, 0x00, 0x00]) == Encoding::Utf32Le,
        detect(seq![0x2D, 0x00, 0x00, 0x00]) == Encoding::Utf32Le,
        detect(seq![0xFE, 0xFF]) == Encoding::Utf16Be,
        detect(seq![0x00, 0x2D]) == Encoding::Utf16Be,
        detect(seq![0xFF, 0xFE]) == Encoding::Utf16Le,
        detect(seq![0x2D, 0x00]) == Encoding::Utf16Le,
        detect(seq![0xEF, 0xBB, 0xBF]) == Encoding::Utf8,
        detect(seq![0x2D]) == Encoding::Utf8,
        detect(Seq::empty()) == Encoding::Utf8,
{
}

/// U+1F600 in UTF-16 is a pair, a surrogate alone is ill-formed, and the byte order mark stays.
proof fn example_utf16()
    ensures
        utf16_first(seq![0xD8, 0x3D, 0xDE, 0x00], true) == Some((0x1F600u32, 4int)),
        utf16_first(seq![0x3D, 0xD8, 0x00, 0xDE], false) == Some((0x1F600u32, 4int)),
        utf16_first(seq![0xD8, 0x3D], true) is None,
        utf16_first(seq![0xDE, 0x00], true) is None,
        utf16_first(seq![0xFE, 0xFF], true) == Some((0xFEFFu32, 2int)),
        utf16_first(seq![0x00], true) is None,
{
}

/// UTF-32 has each scalar value as it is, and no surrogate or code above U+10FFFF.
proof fn example_utf32()
    ensures
        utf32_first(seq![0x00, 0x01, 0xF6, 0x00], true) == Some((0x1F600u32, 4int)),
        utf32_first(seq![0x00, 0xF6, 0x01, 0x00], false) == Some((0x1F600u32, 4int)),
        utf32_first(seq![0x00, 0x00, 0xD8, 0x00], true) is None,
        utf32_first(seq![0x00, 0x11, 0x00, 0x00], true) is None,
        utf32_first(seq![0x00, 0x00, 0x00], true) is None,
{
}

// --- Lines and characters -------------------------------------------------------------------------

/// The start of a line is after LF, CR or CR LF, but not between the CR and the LF. It is also after a byte
/// order mark that is itself at the start of a line, and not after one in the middle.
proof fn example_starts_line()
    ensures
        starts_line(Seq::empty(), 0),
        starts_line(seq![0x61, 0x0A], 2),
        !starts_line(seq![0x61, 0x0A], 1),
        starts_line(seq![0x0D, 0x61], 1),
        !starts_line(seq![0x0D, 0x0A], 1),
        starts_line(seq![0x0D, 0x0A], 2),
        starts_line(seq![0xFEFF, 0x61], 1),
        !starts_line(seq![0x61, 0xFEFF], 2),
{
    reveal_with_fuel(starts_line, 3);
}

/// `\uD83D\uDE00` is one character, in that order only.
proof fn example_joined()
    ensures
        joined(seq![0xD83D, 0xDE00, 0x61]) == seq![0x1F600u32, 0x61],
        joined(seq![0xDE00, 0xD83D]) == seq![0xDE00u32, 0xD83D],
        hex_value(seq![0x44, 0x38, 0x33, 0x64]) == 0xD83D,
{
    assert(joined(seq![0xD83D, 0xDE00, 0x61]) =~= seq![0x1F600u32, 0x61]) by (compute);
    assert(joined(seq![0xDE00, 0xD83D]) =~= seq![0xDE00u32, 0xD83D]) by (compute);
    assert(hex_value(seq![0x44, 0x38, 0x33, 0x64]) == 0xD83D) by (compute);
}

// --- Block scalars without an indentation indicator (§8.1.1.1) -------------------------------------

/// In a node at level 0, unless said otherwise: the first non-empty line decides; an empty line before it
/// may not have more spaces than it; without one, the longest empty line does; and a line that is not
/// indented enough ends the scalar.
proof fn example_detected_indent()
    ensures
// LF, two spaces, a
        detected_indent(seq![0x0A, 0x20, 0x20, 0x61], 0, 0, 0) == Some(2int),
// two spaces LF, one space, a
        detected_indent(seq![0x20, 0x20, 0x0A, 0x20, 0x61], 0, 0, 0) is None,
// three spaces LF, then the end, or a line `a`
        detected_indent(seq![0x20, 0x20, 0x20, 0x0A], 0, 0, 0) == Some(3int),
        detected_indent(seq![0x20, 0x20, 0x20, 0x0A, 0x61], 0, 0, 0) == Some(3int),
// nothing at all, which leaves the least level
        detected_indent(Seq::empty(), 0, 0, 0) == Some(1int),
// at the top level, -1, a line needs no indentation
        detected_indent(seq![0x61], 0, -1, 0) == Some(0int),
{
    reveal_with_fuel(detected_indent, 3);
    reveal_with_fuel(spaces, 4);
}

// --- Directives and tags (§6.8, §6.9.1) -----------------------------------------------------------

/// `%YAML 1.3` is allowed and `%YAML 2.0` is not, and neither are two directives that clash.
proof fn example_directives()
    ensures
        ({
            let one = Directive::Yaml { major: seq![0x31], minor: seq![0x33] };
            let two = Directive::Yaml { major: seq![0x32], minor: seq![0x30] };
            let a = Directive::Tag { handle: seq![0x21], prefix: seq![0x21, 0x61] };
            let b = Directive::Tag { handle: seq![0x21], prefix: seq![0x21, 0x62] };
            &&& directives_ok(Seq::empty())
            &&& directives_ok(seq![one, a])
            &&& !directives_ok(seq![two])
            &&& !directives_ok(seq![one, one])
            &&& !directives_ok(seq![a, one, b])
        }),
{
    let one = Directive::Yaml { major: seq![0x31], minor: seq![0x33] };
    let two = Directive::Yaml { major: seq![0x32], minor: seq![0x30] };
    let a = Directive::Tag { handle: seq![0x21], prefix: seq![0x21, 0x61] };
    let b = Directive::Tag { handle: seq![0x21], prefix: seq![0x21, 0x62] };
    assert(dec_value(seq![0x31u32]) == 1) by (compute);
    assert(dec_value(seq![0x32u32]) == 2) by (compute);
    assert(seq![two][0] == two);
    assert(directives_clash(seq![one, one][0], seq![one, one][1]));
    assert(directives_clash(seq![a, one, b][0], seq![a, one, b][2]));
}

/// The standard's Example 6.26: `!e!tag%21` with `%TAG !e! x:` is `x:tag!`. Without the directive the
/// handle stands for nothing, and with a prefix that makes no tag it is not one.
proof fn example_resolve_tag()
    ensures
        ({
            let e = seq![0x21u32, 0x65, 0x21];
            let t = Tag::Shorthand { handle: e, suffix: seq![0x74, 0x25, 0x32, 0x31] };
            let to = |p: Seq<u32>| seq![Directive::Tag { handle: e, prefix: p }];
            &&& resolve_tag(to(seq![0x78, 0x3A]), t) == Some(Tag::Full(seq![0x78, 0x3A, 0x74, 0x21]))
            &&& resolve_tag(to(seq![0x21]), t) == Some(Tag::Full(seq![0x21, 0x74, 0x21]))
            &&& resolve_tag(to(seq![0x78]), t) is None
            &&& resolve_tag(Seq::empty(), t) is None
        }),
{
    let e = seq![0x21u32, 0x65, 0x21];
    let t = Tag::Shorthand { handle: e, suffix: seq![0x74, 0x25, 0x32, 0x31] };
    let to = |p: Seq<u32>| seq![Directive::Tag { handle: e, prefix: p }];
    let (s, w) = pruvo_core::utf8::utf8_decode(uri_bytes(seq![0x74, 0x25, 0x32, 0x31]));
    assert(uri_bytes(seq![0x74, 0x25, 0x32, 0x31]) =~= seq![0x74u8, 0x21]) by {
        reveal_with_fuel(uri_bytes, 3);
    }
    assert(pruvo_core::utf8::utf8_decode(seq![0x74u8, 0x21]).0 =~= seq![0x74u32, 0x21]) by (compute);
    assert(pruvo_core::utf8::utf8_decode(seq![0x74u8, 0x21]).1) by (compute);
    assert(w && s =~= seq![0x74u32, 0x21]);
    let p = seq![0x78u32, 0x3A];
    assert(to(p)[0] == Directive::Tag { handle: e, prefix: p });
    assert(p + s =~= seq![0x78, 0x3A, 0x74, 0x21]);
    assert((p + s)[1] == ':' as u32);
    let q = seq![0x21u32];
    assert(to(q)[0] == Directive::Tag { handle: e, prefix: q });
    assert(q + s =~= seq![0x21, 0x74, 0x21]);
    let r = seq![0x78u32];
    assert(to(r)[0] == Directive::Tag { handle: e, prefix: r });
    assert(r + s =~= seq![0x78, 0x74, 0x21]);
    assert(!is_tag(r + s));
    assert(e.len() == 3);
}

/// `!!str` has a default prefix, `!` alone stays as it is, and `!<$:?>`, which the standard's Example 6.25
/// calls invalid, is no tag.
proof fn example_default_tags()
    ensures
        tag_prefix(Seq::empty(), seq![0x21, 0x21]) == Some(str("tag:yaml.org,2002:")),
        tag_prefix(Seq::empty(), seq![0x21]) == Some(seq![0x21u32]),
        resolve_tag(Seq::empty(), Tag::NonSpecific) == Some(Tag::NonSpecific),
        resolve_tag(Seq::empty(), Tag::Full(seq![0x24, 0x3A, 0x3F])) is None,
        resolve_tag(Seq::empty(), Tag::Full(seq![0x21])) is None,
{
    assert(seq![0x21u32, 0x21] =~= seq!['!' as u32, '!' as u32]);
    assert(seq![0x21u32, 0x21].len() == 2);
    assert(seq!['!' as u32].len() == 1);
    assert(seq![0x21u32] =~= seq!['!' as u32]);
}

// --- A whole stream -------------------------------------------------------------------------------

/// `p` from `i` to `k` and `q` from there to `j` are `p + q` from `i` to `j`.
proof fn lemma_by_cat(a: P, b: P, t: Seq<u32>, i: int, k: int, j: int, p: Seq<Item>, q: Seq<Item>)
    requires
        i <= k <= j,
        a(t, i, k, p),
        b(t, k, j, q),
    ensures
        g_cat(a, b)(t, i, j, p + q),
{
    assert((p + q).take(p.len() as int) =~= p);
    assert((p + q).skip(p.len() as int) =~= q);
}

/// The text `[]` writes one document, an empty sequence, all the way through the productions.
proof fn example_stream()
    ensures
        writes(
            seq![0x5B, 0x5D],
            seq![
                Document {
                    directives: Seq::empty(),
                    root: Node::Sequence { props: no_props(), nodes: Seq::empty() },
                },
            ],
        ),
{
    let t = seq![0x5Bu32, 0x5D];
    let none = Seq::<Item>::empty();
    let root = Node::Sequence { props: no_props(), nodes: Seq::empty() };
    let doc = Document { directives: Seq::empty(), root };
    let out = seq![Item::Node(root)];
    let c = Ctx::FlowOut;
    assert(none + none =~= none);
    assert(none + out =~= out);
    assert(out + none =~= out);
    // [137] c-flow-sequence, in [157] c-flow-json-content one deep.
    let json = json_content_at(0);
    let sep = g_opt(p_s_separate(0, c));
    let entries = g_opt(in_flow_with(json, 0, c));
    lemma_by_cat(entries, ch(']'), t, 1, 1, 2, none, none);
    lemma_by_cat(sep, g_cat(entries, ch(']')), t, 1, 1, 2, none, none);
    lemma_by_cat(ch('['), cat3(sep, entries, ch(']')), t, 0, 1, 2, none, none);
    assert(nodes(Seq::empty()) =~= none);
    assert(nodes_as_sequence()(none, Item::Node(root)));
    assert(c_flow_sequence_with(json, 0, c)(t, 0, 2, out));
    let g = |d: nat| json_content_at(d)(0, c);
    assert(g(1)(t, 0, 2, out));
    assert(p_c_flow_json_content()(0, c)(t, 0, 2, out));
    // [197] s-l+flow-in-block, in [196] s-l+block-node one deep.
    assert(p_ns_flow_node(0, c)(t, 0, 2, out));
    assert(p_s_separate(0, c)(t, 0, 0, none)) by {
        assert(starts_line(t, 0));
        assert(start_of_line()(t, 0, 0, none));
    }
    lemma_by_cat(
        g_opt(g_cat(p_s_separate_in_line(), g_opt(p_c_nb_comment_text()))),
        p_b_comment(),
        t,
        2,
        2,
        2,
        none,
        none,
    );
    lemma_by_cat(g_alt(p_s_b_comment(), start_of_line()), g_star(p_l_comment()), t, 2, 2, 2, none, none);
    lemma_by_cat(p_ns_flow_node(0, c), p_s_l_comments(), t, 0, 2, 2, out, none);
    lemma_by_cat(p_s_separate(0, c), g_cat(p_ns_flow_node(0, c), p_s_l_comments()), t, 0, 0, 2, none, out);
    assert(p_s_l_flow_in_block(-1)(t, 0, 2, out));
    let h = |d: nat| block_node_at(d)(-1, Ctx::BlockIn);
    assert(h(1)(t, 0, 2, out));
    assert(p_s_l_block_node()(-1, Ctx::BlockIn)(t, 0, 2, out));
    // [207] l-bare-document: no line of the text is c-forbidden.
    let stop = |t: Seq<u32>, i: int| matches_from(p_c_forbidden(), t, i);
    assert forall|k: int| 0 <= k < 2 implies !#[trigger] stop(t, k) by {
        reveal_strlit("---");
        reveal_strlit("...");
        assert(str("---").len() == 3 && str("...").len() == 3);
    }
    assert(first_stop(stop, t, 0, 2));
    assert(t.take(2) =~= t);
    assert(p_l_bare_document()(t, 0, 2, out));
    // [211] l-yaml-stream.
    assert(directives(Seq::empty()).push(Item::Node(root)) =~= out);
    assert(directives_and_node()(out, Item::Document(doc)));
    let any = alt3(p_l_directive_document(), p_l_explicit_document(), p_l_bare_document());
    assert(any(t, 0, 2, out));
    assert(document(any)(t, 0, 2, seq![Item::Document(doc)]));
    let docs = seq![Item::Document(doc)];
    let more = g_star(
        alt4(
            cat3(
                g_plus(p_l_document_suffix()),
                g_star(p_l_document_prefix()),
                g_opt(p_l_any_document()),
            ),
            skip(|c: u32| is_c_byte_order_mark(c)),
            p_l_comment(),
            document(p_l_explicit_document()),
        ),
    );
    lemma_by_cat(g_opt(p_l_any_document()), more, t, 0, 2, 2, docs, none);
    lemma_by_cat(g_star(p_l_document_prefix()), g_cat(g_opt(p_l_any_document()), more), t, 0, 0, 2, none, docs);
    assert(none + (docs + none) =~= docs);
    assert(docs + none =~= docs);
    assert(documents(seq![doc]) =~= docs);
}

// --- Aliases and nesting (§7.1) -------------------------------------------------------------------

/// The scalar `a` with the anchor `x`, if `anchored`.
spec fn leaf(anchored: bool) -> Node {
    Node::Scalar {
        props: Props {
            tag: None,
            anchor: if anchored {
                Some(seq![0x78])
            } else {
                None
            },
        },
        text: seq![0x61],
        plain: true,
    }
}

/// `[&x a, *x]` is allowed and `[*x, &x a]` is not. `&x [*x]`, a node in itself, is.
proof fn example_aliases()
    ensures
        ({
            let x = Node::Alias(seq![0x78]);
            let p = Props { tag: None, anchor: Some(seq![0x78]) };
            &&& aliases_ok(Node::Sequence { props: no_props(), nodes: seq![leaf(true), x] })
            &&& !aliases_ok(Node::Sequence { props: no_props(), nodes: seq![x, leaf(true)] })
            &&& !aliases_ok(Node::Sequence { props: no_props(), nodes: seq![leaf(false), x] })
            &&& aliases_ok(Node::Sequence { props: p, nodes: seq![x] })
            &&& !aliases_ok(
                Node::Mapping { props: no_props(), entries: seq![Entry { key: x, value: leaf(true) }] },
            )
            &&& aliases_ok(
                Node::Mapping { props: no_props(), entries: seq![Entry { key: leaf(true), value: x }] },
            )
        }),
{
    reveal_with_fuel(anchors_after, 4);
    reveal_with_fuel(anchors_after_all, 4);
    reveal_with_fuel(anchors_after_entries, 4);
    let x = Node::Alias(seq![0x78]);
    assert(seq![leaf(true), x].drop_first() =~= seq![x]);
    assert(seq![x, leaf(true)].drop_first() =~= seq![leaf(true)]);
    assert(seq![leaf(false), x].drop_first() =~= seq![x]);
}

/// `a` is 0 deep, `[]` 1, `[[]]` 2, and `{[]: a}` 2, since a key counts.
proof fn example_depth()
    ensures
        ({
            let e = Node::Sequence { props: no_props(), nodes: Seq::empty() };
            &&& depth(leaf(false)) == 0
            &&& depth(e) == 1
            &&& depth(Node::Sequence { props: no_props(), nodes: seq![e] }) == 2
            &&& depth(
                Node::Mapping { props: no_props(), entries: seq![Entry { key: e, value: leaf(false) }] },
            ) == 2
        }),
{
    reveal_with_fuel(depth, 3);
    reveal_with_fuel(nodes_depth, 3);
    reveal_with_fuel(entries_depth, 3);
}

} // verus!
