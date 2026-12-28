//! What a document must meet beyond its syntax: escapes, directives, tags, aliases and nesting. These are
//! rules that YAML 1.2.2 states in its text and not in a production.

#[cfg(verus_only)]
use crate::chars::*;
#[cfg(verus_only)]
use crate::encoding::scalar_value;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_core::utf8::utf8_decode;
use vstd::prelude::*;

verus! {

// --- Escapes (§5.7) -------------------------------------------------------------------------------

/// Every character of every scalar in `n` is a Unicode scalar value. Only an escape can write one that is
/// not, and `tree::joined` has already read surrogates in pairs.
pub open spec fn escapes_ok(n: Node) -> bool
    decreases n,
{
    match n {
        Node::Alias(_) => true,
        Node::Scalar { props: _, text, plain: _ } => forall|i: int|
            0 <= i < text.len() ==> scalar_value(#[trigger] text[i] as int),
        Node::Sequence { props: _, nodes } => all_escapes_ok(nodes),
        Node::Mapping { props: _, entries } => entries_escapes_ok(entries),
    }
}

/// `escapes_ok` of each node.
pub open spec fn all_escapes_ok(ns: Seq<Node>) -> bool
    decreases ns,
{
    ns.len() > 0 ==> escapes_ok(ns[0]) && all_escapes_ok(ns.drop_first())
}

/// `escapes_ok` of each key and value.
pub open spec fn entries_escapes_ok(es: Seq<Entry>) -> bool
    decreases es,
{
    es.len() > 0 ==> escapes_ok(es[0].key) && escapes_ok(es[0].value) && entries_escapes_ok(
        es.drop_first(),
    )
}

// --- Directives (§6.8) ----------------------------------------------------------------------------

/// The number that decimal digits stand for.
pub open spec fn dec_value(c: Seq<u32>) -> int
    decreases c.len(),
{
    if c.len() == 0 {
        0
    } else {
        dec_value(c.drop_last()) * 10 + (c.last() - 0x30)
    }
}

/// `a` and `b` may not both be in one document: two `%YAML` directives (§6.8.1), or two `%TAG` directives for
/// the same handle (§6.8.2).
pub open spec fn directives_clash(a: Directive, b: Directive) -> bool {
    match (a, b) {
        (Directive::Yaml { .. }, Directive::Yaml { .. }) => true,
        (Directive::Tag { handle: h, prefix: _ }, Directive::Tag { handle: k, prefix: _ }) => h == k,
        _ => false,
    }
}

/// The directives of a document are ones it may have. A `%YAML` with "a higher major version" is rejected,
/// §6.8.1, and so is a lower one, which no version of YAML has.
pub open spec fn directives_ok(ds: Seq<Directive>) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < j < ds.len() ==> !directives_clash(#[trigger] ds[i], #[trigger] ds[j])
    &&& forall|i: int|
        0 <= i < ds.len() ==> match #[trigger] ds[i] {
            Directive::Yaml { major, minor: _ } => dec_value(major) == 1,
            _ => true,
        }
}

// --- Tags (§6.8.2, §6.9.1) ------------------------------------------------------------------------

/// The prefix that the handle `h` stands for: the one a `%TAG` directive gives it, or the default of `!`
/// and `!!`, §6.8.2.1. A named handle has no default.
pub open spec fn tag_prefix(ds: Seq<Directive>, h: Seq<u32>) -> Option<Seq<u32>>
    decreases ds.len(),
{
    if ds.len() == 0 {
        if h == seq!['!' as u32] {
            Some(seq!['!' as u32])
        } else if h == seq!['!' as u32, '!' as u32] {
            Some(str("tag:yaml.org,2002:"))
        } else {
            None
        }
    } else {
        match ds[0] {
            Directive::Tag { handle, prefix } if handle == h => Some(prefix),
            _ => tag_prefix(ds.drop_first(), h),
        }
    }
}

/// The bytes of the `ns-tag-char`s `s`: those that `%` escapes, and each other character, all of them ASCII,
/// as itself.
pub open spec fn uri_bytes(s: Seq<u32>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s[0] == '%' as u32 && s.len() >= 3 {
        seq![(hex_digit(s[1]) * 16 + hex_digit(s[2])) as u8] + uri_bytes(s.subrange(3, s.len() as int))
    } else {
        seq![s[0] as u8] + uri_bytes(s.subrange(1, s.len() as int))
    }
}

/// The characters `c` are a tag: "a local tag", `!` and more, or a "valid URI", of which only the scheme is
/// checked: a letter, then letters, digits, `+`, `-` and `.`, then `:` (RFC 3986 §3.1).
pub open spec fn is_tag(c: Seq<u32>) -> bool {
    ||| c.len() >= 2 && c[0] == '!' as u32
    ||| exists|k: int|
        0 < k < c.len() && #[trigger] c[k] == ':' as u32 && is_ns_ascii_letter(c[0]) && forall|i: int|
            0 < i < k ==> is_ns_word_char(#[trigger] c[i]) || c[i] == '+' as u32 || c[i] == '.' as u32
}

/// `t` in a document with the directives `ds`, §6.9.1: a shorthand is the prefix of its handle and then its
/// suffix, with escapes read as UTF-8. `None` if its handle has no prefix, the suffix is not UTF-8, or the
/// result is not a tag. A verbatim tag stays as it is.
pub open spec fn resolve_tag(ds: Seq<Directive>, t: Tag) -> Option<Tag> {
    match t {
        Tag::NonSpecific => Some(t),
        Tag::Full(c) => if is_tag(c) {
            Some(t)
        } else {
            None
        },
        Tag::Shorthand { handle, suffix } => {
            let (s, well_formed) = utf8_decode(uri_bytes(suffix));
            match tag_prefix(ds, handle) {
                Some(p) => if well_formed && is_tag(p + s) {
                    Some(Tag::Full(p + s))
                } else {
                    None
                },
                None => None,
            }
        },
    }
}

/// `p` with its tag, if any, resolved.
pub open spec fn resolve_props(ds: Seq<Directive>, p: Props) -> Option<Props> {
    match p.tag {
        None => Some(p),
        Some(t) => match resolve_tag(ds, t) {
            Some(u) => Some(Props { tag: Some(u), anchor: p.anchor }),
            None => None,
        },
    }
}

/// `n` with every tag in it resolved, or `None` if one cannot be.
pub open spec fn resolve(ds: Seq<Directive>, n: Node) -> Option<Node>
    decreases n,
{
    match n {
        Node::Alias(a) => Some(n),
        Node::Scalar { props, text, plain } => match resolve_props(ds, props) {
            Some(p) => Some(Node::Scalar { props: p, text, plain }),
            None => None,
        },
        Node::Sequence { props, nodes } => match (resolve_props(ds, props), resolve_all(ds, nodes)) {
            (Some(p), Some(ns)) => Some(Node::Sequence { props: p, nodes: ns }),
            _ => None,
        },
        Node::Mapping { props, entries } => match (
            resolve_props(ds, props),
            resolve_entries(ds, entries),
        ) {
            (Some(p), Some(es)) => Some(Node::Mapping { props: p, entries: es }),
            _ => None,
        },
    }
}

/// Each node resolved, or `None` if one cannot be.
pub open spec fn resolve_all(ds: Seq<Directive>, ns: Seq<Node>) -> Option<Seq<Node>>
    decreases ns,
{
    if ns.len() == 0 {
        Some(Seq::empty())
    } else {
        match (resolve(ds, ns[0]), resolve_all(ds, ns.drop_first())) {
            (Some(x), Some(xs)) => Some(seq![x] + xs),
            _ => None,
        }
    }
}

/// Each key and value resolved, or `None` if one cannot be.
pub open spec fn resolve_entries(ds: Seq<Directive>, es: Seq<Entry>) -> Option<Seq<Entry>>
    decreases es,
{
    if es.len() == 0 {
        Some(Seq::empty())
    } else {
        match (resolve(ds, es[0].key), resolve(ds, es[0].value), resolve_entries(ds, es.drop_first())) {
            (Some(key), Some(value), Some(xs)) => Some(seq![Entry { key, value }] + xs),
            _ => None,
        }
    }
}

// --- Aliases (§7.1) -------------------------------------------------------------------------------

/// The anchors that a node with the properties `p` adds to `seen`.
pub open spec fn with_anchor(seen: Set<Seq<u32>>, p: Props) -> Set<Seq<u32>> {
    match p.anchor {
        Some(a) => seen.insert(a),
        None => seen,
    }
}

/// The anchors seen after `n`, in the order of the text, if those in `seen` come before it, or `None` if an
/// alias in `n` has no anchor before it: "it is an error for an alias node to use an anchor that does not
/// previously occur in the document". A collection's anchor comes before what is in it.
pub open spec fn anchors_after(n: Node, seen: Set<Seq<u32>>) -> Option<Set<Seq<u32>>>
    decreases n,
{
    match n {
        Node::Alias(a) => if seen.contains(a) {
            Some(seen)
        } else {
            None
        },
        Node::Scalar { props, text: _, plain: _ } => Some(with_anchor(seen, props)),
        Node::Sequence { props, nodes } => anchors_after_all(nodes, with_anchor(seen, props)),
        Node::Mapping { props, entries } => anchors_after_entries(entries, with_anchor(seen, props)),
    }
}

/// `anchors_after` of each node in turn.
pub open spec fn anchors_after_all(ns: Seq<Node>, seen: Set<Seq<u32>>) -> Option<Set<Seq<u32>>>
    decreases ns,
{
    if ns.len() == 0 {
        Some(seen)
    } else {
        match anchors_after(ns[0], seen) {
            Some(s) => anchors_after_all(ns.drop_first(), s),
            None => None,
        }
    }
}

/// `anchors_after` of each key and then its value.
pub open spec fn anchors_after_entries(es: Seq<Entry>, seen: Set<Seq<u32>>) -> Option<Set<Seq<u32>>>
    decreases es,
{
    if es.len() == 0 {
        Some(seen)
    } else {
        match anchors_after(es[0].key, seen) {
            Some(s) => match anchors_after(es[0].value, s) {
                Some(r) => anchors_after_entries(es.drop_first(), r),
                None => None,
            },
            None => None,
        }
    }
}

/// Every alias in the document's node `n` has an anchor before it.
pub open spec fn aliases_ok(n: Node) -> bool {
    anchors_after(n, Set::empty()) is Some
}

// --- Nesting --------------------------------------------------------------------------------------

/// The greater of two numbers.
pub open spec fn larger(a: nat, b: nat) -> nat {
    if a >= b {
        a
    } else {
        b
    }
}

/// How deep sequences and mappings nest in `n`: 0 for an alias or a scalar, 1 for `[]` and `[a]`, 2 for
/// `[[]]`. A key nests as a value does.
pub open spec fn depth(n: Node) -> nat
    decreases n,
{
    match n {
        Node::Alias(_) => 0,
        Node::Scalar { .. } => 0,
        Node::Sequence { props: _, nodes } => 1 + nodes_depth(nodes),
        Node::Mapping { props: _, entries } => 1 + entries_depth(entries),
    }
}

/// The greatest depth of the nodes, 0 if there are none.
pub open spec fn nodes_depth(ns: Seq<Node>) -> nat
    decreases ns,
{
    if ns.len() == 0 {
        0
    } else {
        larger(depth(ns[0]), nodes_depth(ns.drop_first()))
    }
}

/// The greatest depth of the keys and values, 0 if there are none.
pub open spec fn entries_depth(es: Seq<Entry>) -> nat
    decreases es,
{
    if es.len() == 0 {
        0
    } else {
        larger(larger(depth(es[0].key), depth(es[0].value)), entries_depth(es.drop_first()))
    }
}

} // verus!
