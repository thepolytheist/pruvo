//! The markers of patching: the processing instructions `<?marker name="…">`, `<?start name="…">` and
//! `<?end>`, and how a `template` element finds one.
//!
//! The name of a marker is an attribute of a processing instruction. The DOM Standard (§4.13, "update
//! attributes from data") reads these attributes with the "rules for parsing pseudo-attributes from a
//! string" of "Associating Style Sheets with XML documents 1.0 (Second Edition)", §3, which takes its
//! names, references and characters from XML 1.0 (Fifth Edition):
//!
//! ```text
//! [1a] PseudoAtts     ::= PseudoAtt? (S PseudoAtt)* S?
//! [2] PseudoAtt       ::= Name S? "=" S? PseudoAttValue
//! [3] PseudoAttValue  ::= '"' ([^"<&] | CharRef | PredefEntityRef)* '"'
//!                       | "'" ([^'<&] | CharRef | PredefEntityRef)* "'"
//! [4] PredefEntityRef ::= "&amp;" | "&lt;" | "&gt;" | "&quot;" | "&apos;"
//! ```
//!
//! The text is an error, and then has no attributes, if it is not a `PseudoAtts`, if two of its names are
//! the same, or if a `CharRef` is not for a `Char`. Each function here reads from left to right, and there
//! is only one way to read a text.

#[cfg(verus_only)]
use crate::tree::NodeData;
use crate::tree::Nodes;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

// XML's classes of characters.

/// XML 1.0 §2.3, production [3] `S`: one of its characters. U+000C is none.
pub open spec fn xml_space(c: u32) -> bool {
    c == 0x20 || c == 0x9 || c == 0xD || c == 0xA
}

/// XML 1.0 §2.2, production [2] `Char`.
pub open spec fn xml_char(c: int) -> bool {
    c == 0x9 || c == 0xA || c == 0xD || 0x20 <= c <= 0xD7FF || 0xE000 <= c <= 0xFFFD
        || 0x10000 <= c <= 0x10FFFF
}

/// XML 1.0 §2.3, production [4] `NameStartChar`.
pub open spec fn name_start(c: u32) -> bool {
    c == 0x3A || c == 0x5F
        || 0x41 <= c <= 0x5A || 0x61 <= c <= 0x7A
        || 0xC0 <= c <= 0xD6 || 0xD8 <= c <= 0xF6 || 0xF8 <= c <= 0x2FF
        || 0x370 <= c <= 0x37D || 0x37F <= c <= 0x1FFF
        || 0x200C <= c <= 0x200D || 0x2070 <= c <= 0x218F || 0x2C00 <= c <= 0x2FEF
        || 0x3001 <= c <= 0xD7FF || 0xF900 <= c <= 0xFDCF || 0xFDF0 <= c <= 0xFFFD
        || 0x10000 <= c <= 0xEFFFF
}

/// XML 1.0 §2.3, production [4a] `NameChar`.
pub open spec fn name_char(c: u32) -> bool {
    name_start(c)
        || c == 0x2D || c == 0x2E || 0x30 <= c <= 0x39 || c == 0xB7
        || 0x300 <= c <= 0x36F || 0x203F <= c <= 0x2040
}

// Pseudo-attributes.

/// A pseudo-attribute, with the references in its value replaced.
pub struct PseudoAttribute {
    pub name: Seq<u32>,
    pub value: Seq<u32>,
}

/// The first place from `i` on that has no `S`.
pub open spec fn skip_space(d: Seq<u32>, i: nat) -> nat
    decreases d.len() - i,
{
    if i < d.len() && xml_space(d[i as int]) {
        skip_space(d, i + 1)
    } else {
        i
    }
}

/// The first place from `i` on that has no `NameChar`.
pub open spec fn name_end(d: Seq<u32>, i: nat) -> nat
    decreases d.len() - i,
{
    if i < d.len() && name_char(d[i as int]) {
        name_end(d, i + 1)
    } else {
        i
    }
}

/// The first place from `i` on that has `c`.
pub open spec fn find(d: Seq<u32>, i: nat, c: u32) -> Option<nat>
    decreases d.len() - i,
{
    if i >= d.len() {
        None
    } else if d[i as int] == c {
        Some(i)
    } else {
        find(d, i + 1, c)
    }
}

/// The value of the digit `c` in the base `base`, which is 10 or 16.
pub open spec fn digit_value(c: u32, base: int) -> Option<int> {
    if 0x30 <= c <= 0x39 {
        Some((c - 0x30) as int)
    } else if base == 16 && 0x41 <= c <= 0x46 {
        Some((c - 0x41 + 10) as int)
    } else if base == 16 && 0x61 <= c <= 0x66 {
        Some((c - 0x61 + 10) as int)
    } else {
        None
    }
}

/// The number that the first `n` characters of `s` write in the base `base`.
pub open spec fn number(s: Seq<u32>, n: nat, base: int) -> Option<int>
    decreases n,
{
    if n == 0 || n > s.len() {
        Some(0)
    } else {
        match (number(s, (n - 1) as nat, base), digit_value(s[n - 1], base)) {
            (Some(v), Some(x)) => Some(v * base + x),
            _ => None,
        }
    }
}

/// The character with the number that `s` writes: "characters referred to using character references must
/// match the production for Char" (XML 1.0 §4.1, "WFC: Legal Character").
pub open spec fn character(s: Seq<u32>, base: int) -> Option<u32> {
    match number(s, s.len(), base) {
        Some(v) if s.len() > 0 && xml_char(v) => Some(v as u32),
        _ => None,
    }
}

/// What `&`, `s` and `;` stand for: a `PredefEntityRef`, or a `CharRef` (XML 1.0 §4.1, production [66]).
pub open spec fn reference(s: Seq<u32>) -> Option<u32> {
    if s == str("amp") {
        Some(0x26)
    } else if s == str("lt") {
        Some(0x3C)
    } else if s == str("gt") {
        Some(0x3E)
    } else if s == str("quot") {
        Some(0x22)
    } else if s == str("apos") {
        Some(0x27)
    } else if s.len() >= 2 && s[0] == 0x23 && s[1] == 0x78 {
        character(s.subrange(2, s.len() as int), 16)
    } else if s.len() >= 1 && s[0] == 0x23 {
        character(s.subrange(1, s.len() as int), 10)
    } else {
        None
    }
}

/// `out`, and then what `v` stands for from the place `i` on.
pub open spec fn replaced(v: Seq<u32>, i: nat, out: Seq<u32>) -> Option<Seq<u32>>
    decreases v.len() - i,
{
    if i >= v.len() {
        Some(out)
    } else if v[i as int] == 0x26 {
        match find(v, i, 0x3B) {
            Some(j) if i < j < v.len() => match reference(v.subrange(i as int + 1, j as int)) {
                Some(c) => replaced(v, j + 1, out.push(c)),
                None => None,
            },
            _ => None,
        }
    } else if v[i as int] == 0x3C || !xml_char(v[i as int] as int) {
        None
    } else {
        replaced(v, i + 1, out.push(v[i as int]))
    }
}

/// The value of the pseudo-attribute `name` among the first `n` of `a`.
pub open spec fn value_among(a: Seq<PseudoAttribute>, n: nat, name: Seq<u32>) -> Option<Seq<u32>>
    decreases n,
{
    if n == 0 || n > a.len() {
        None
    } else if a[n - 1].name == name {
        Some(a[n - 1].value)
    } else {
        value_among(a, (n - 1) as nat, name)
    }
}

/// The `PseudoAtt` at the place `i`, and the place after it.
pub open spec fn pseudo_attribute(d: Seq<u32>, i: nat) -> Option<(PseudoAttribute, nat)> {
    let e = name_end(d, i);
    let equals = skip_space(d, e);
    let open = skip_space(d, equals + 1);
    if i < d.len() && name_start(d[i as int]) && equals < d.len() && d[equals as int] == 0x3D && open
        < d.len() && (d[open as int] == 0x22 || d[open as int] == 0x27) {
        match find(d, open + 1, d[open as int]) {
            Some(close) if open < close => match replaced(
                d.subrange(open as int + 1, close as int),
                0,
                Seq::empty(),
            ) {
                Some(value) => Some(
                    (PseudoAttribute { name: d.subrange(i as int, e as int), value }, close + 1),
                ),
                None => None,
            },
            _ => None,
        }
    } else {
        None
    }
}

/// `a`, and then the pseudo-attributes of `d` from the place `i` on. Before each but the first of a text
/// there is an `S`. `None` is an error. (`end > i` always holds. It shows that the function ends.)
pub open spec fn pseudo_attributes_from(d: Seq<u32>, i: nat, a: Seq<PseudoAttribute>) -> Option<
    Seq<PseudoAttribute>,
>
    decreases
            if i < d.len() {
                d.len() - i
            } else {
                0
            },
{
    let start = skip_space(d, i);
    if start >= d.len() {
        Some(a)
    } else if start == i && i > 0 {
        None
    } else {
        match pseudo_attribute(d, start) {
            Some((x, end)) if end > i && value_among(a, a.len(), x.name) is None
                => pseudo_attributes_from(d, end, a.push(x)),
            _ => None,
        }
    }
}

/// "Get a processing instruction attribute", with the name "name", for the data `d` (DOM Standard, §4.13).
pub open spec fn marker_name(d: Seq<u32>) -> Option<Seq<u32>> {
    match pseudo_attributes_from(d, 0, Seq::empty()) {
        Some(a) => value_among(a, a.len(), str("name")),
        None => None,
    }
}

// Finding a marker.

impl Nodes {
    /// The target of the processing instruction `id`, if it is one.
    pub open spec fn instruction(self, id: nat) -> Option<Seq<u32>> {
        if id < self.at.len() {
            match self.at[id as int].data {
                NodeData::ProcessingInstruction { target, .. } => Some(target),
                _ => None,
            }
        } else {
            None
        }
    }

    /// `id` is a `<?marker>` or a `<?start>` with the name `name`.
    pub open spec fn is_marker(self, id: nat, name: Seq<u32>) -> bool {
        id < self.at.len() && match self.at[id as int].data {
            NodeData::ProcessingInstruction { target, data } => (target == str("marker") || target == str(
                "start",
            )) && marker_name(data) == Some(name),
            _ => false,
        }
    }

    /// The first marker with the name `name` among the nodes `todo` and their descendants, in tree order
    /// (§4.12.3, "find markers"). `n` bounds how many nodes are looked at: each is there once, so with the
    /// number of all nodes it is no bound. What is in a template's contents is no descendant of it.
    pub open spec fn first_marker(self, todo: Seq<nat>, n: nat, name: Seq<u32>) -> Option<nat>
        decreases n,
    {
        if n == 0 || todo.len() == 0 {
            None
        } else if self.is_marker(todo[0], name) {
            Some(todo[0])
        } else {
            self.first_marker(
                self.children(todo[0]) + todo.subrange(1, todo.len() as int),
                (n - 1) as nat,
                name,
            )
        }
    }

    /// Where the `<?end>` is, among the siblings `s` from the place `i` on, that goes with a `<?start>`
    /// before them, where `level` more were started since.
    pub open spec fn matching_end(self, s: Seq<nat>, i: nat, level: nat) -> Option<nat>
        decreases s.len() - i,
    {
        if i >= s.len() {
            None
        } else if self.instruction(s[i as int]) == Some(str("start")) {
            self.matching_end(s, i + 1, level + 1)
        } else if self.instruction(s[i as int]) == Some(str("end")) {
            if level == 0 {
                Some(i)
            } else {
                self.matching_end(s, i + 1, (level - 1) as nat)
            }
        } else {
            self.matching_end(s, i + 1, level)
        }
    }

    /// None of the first `n` nodes of `s` has a parent any more.
    pub open spec fn clear_parents(self, s: Seq<nat>, n: nat) -> Nodes
        decreases n,
    {
        if n == 0 || n > s.len() {
            self
        } else {
            self.clear_parents(s, (n - 1) as nat).set_parent(s[n - 1], None)
        }
    }

    /// "Remove" the children of `p` from the place `i` on, before the place `j`.
    pub open spec fn remove_between(self, p: nat, i: nat, j: nat) -> Nodes {
        let s = self.children(p);
        if i <= j <= s.len() {
            let gone = s.subrange(i as int, j as int);
            self.clear_parents(gone, gone.len()).set_children(
                p,
                s.subrange(0, i as int) + s.subrange(j as int, s.len() as int),
            )
        } else {
            self
        }
    }
}

} // verus!
