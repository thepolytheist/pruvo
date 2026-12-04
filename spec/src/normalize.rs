//! Normalization: XML 1.0 (Fifth Edition) §2.11 End-of-Line Handling and §3.3.3
//! Attribute-Value Normalization (decision 0012, points 1 and 2).
//!
//! `le_norm` gives the text the document tree is built from. `att_norm` gives the value of an
//! attribute: its [10] `AttValue` with each reference replaced and white space made spaces, then,
//! for a declared type other than `CDATA`, trimmed and collapsed. Which type an attribute has, and
//! which declarations bind its references, is up to the caller (decision 0012, point 2).

#[cfg(verus_only)]
use crate::common::p_att_value;
#[cfg(verus_only)]
use crate::entities::{ge_declared_in, predefined_entity};
#[cfg(verus_only)]
use crate::expansion::{att_text_t, char_of_ref, predefined_char, ref_name, rt_of};
#[cfg(verus_only)]
use crate::grammar::str;
#[cfg(verus_only)]
use crate::references::p_entity_ref;
#[cfg(verus_only)]
use crate::traced::Traced;
use vstd::prelude::*;

verus! {

// --- Line ends, §2.11 --------------------------------------------------------------------------

/// The text `s` with its line ends normalized, XML 1.0 (Fifth Edition) §2.11: each `#xD #xA` pair,
/// and each `#xD` not followed by `#xA`, becomes one `#xA`.
pub open spec fn le_norm(s: Seq<u32>) -> Seq<u32>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s[0] == 0x0D && s.len() >= 2 && s[1] == 0x0A {
        seq![0x0Au32] + le_norm(s.subrange(2, s.len() as int))
    } else if s[0] == 0x0D {
        seq![0x0Au32] + le_norm(s.subrange(1, s.len() as int))
    } else {
        seq![s[0]] + le_norm(s.subrange(1, s.len() as int))
    }
}

// --- Attribute values, §3.3.3 ------------------------------------------------------------------

/// A white-space character of §3.3.3, step 3: `#x20`, `#xD`, `#xA` or `#x9`.
pub open spec fn att_ws(c: u32) -> bool {
    c == 0x20 || c == 0x0D || c == 0x0A || c == 0x09
}

/// Emits a character of an attribute value as §3.3.3, step 3, appends it: a white-space
/// character as a space (`#x20`), any other character as itself.
pub open spec fn att_char() -> spec_fn(Seq<u32>) -> Seq<u32> {
    |s: Seq<u32>|
        seq![
            if att_ws(s[0]) {
                0x20u32
            } else {
                s[0]
            },
        ]
}

/// Emits the normalized replacement text of a [68] `EntityRef`, given the normalized
/// replacement texts `inner` of names.
pub open spec fn norm_leaf(inner: spec_fn(Seq<u32>, Seq<u32>) -> bool) -> Traced<u32> {
    |s: Seq<u32>, o: Seq<u32>| p_entity_ref()(s) && inner(ref_name(s), o)
}

/// One level of §3.3.3, step 3, for an entity reference: the text `t` a reference to `n`
/// appends, given the texts `inner` of the references in replacement texts. An internal entity
/// appends its replacement text, normalized in turn ("recursively apply step 3"); a predefined
/// entity the declarations `x` do not declare, its character (§4.6). Any other reference has no
/// text: an external entity is not read, and an undeclared name has no replacement text
/// (decision 0012, point 5).
pub open spec fn norm_with(x: Seq<u32>, inner: spec_fn(Seq<u32>, Seq<u32>) -> bool) -> spec_fn(Seq<u32>, Seq<u32>) -> bool {
    |n: Seq<u32>, t: Seq<u32>|
        if exists|r: Seq<u32>| rt_of(x, n, r) {
            exists|r: Seq<u32>| rt_of(x, n, r) && att_text_t(att_char(), char_of_ref(), norm_leaf(inner))(r, t)
        } else {
            predefined_entity(n) && !ge_declared_in(x, n) && t == seq![predefined_char(n)]
        }
}

/// The texts of references nested at most `f` deep.
pub open spec fn norm_at(x: Seq<u32>, f: nat) -> spec_fn(Seq<u32>, Seq<u32>) -> bool
    decreases f,
{
    if f == 0 {
        |n: Seq<u32>, t: Seq<u32>| false
    } else {
        norm_with(x, norm_at(x, (f - 1) as nat))
    }
}

/// §3.3.3, steps 1 to 4: the [10] `AttValue` `v`, read with the declarations `x`, gives `o`. Each
/// character between the quotes is appended as `att_char` appends it, each [66] `CharRef` as its
/// character (`char_of_ref`), each [68] `EntityRef` as its normalized replacement text
/// (`norm_with`), at some depth. Between its quotes `v` is in the grammar of `att_text_t`, which
/// allows what [10] does there.
pub open spec fn att_value_norm(x: Seq<u32>, v: Seq<u32>, o: Seq<u32>) -> bool {
    &&& p_att_value()(v)
    &&& v.len() >= 2
    &&& exists|f: nat|
        #![trigger norm_at(x, f)]
        att_text_t(att_char(), char_of_ref(), norm_leaf(norm_at(x, f)))(v.subrange(1, v.len() - 1), o)
}

/// The rest of `o` with spaces trimmed and collapsed, after `started` (a non-space has been
/// kept) and `gap` (a space is owed before the next non-space).
pub open spec fn collapse_from(o: Seq<u32>, started: bool, gap: bool) -> Seq<u32>
    decreases o.len(),
{
    if o.len() == 0 {
        Seq::empty()
    } else if o[0] == 0x20 {
        collapse_from(o.subrange(1, o.len() as int), started, started)
    } else {
        (if gap {
            seq![0x20u32]
        } else {
            Seq::empty()
        }) + seq![o[0]] + collapse_from(o.subrange(1, o.len() as int), true, false)
    }
}

/// The last paragraph of §3.3.3, for a declared type other than `CDATA`: leading and trailing
/// spaces (`#x20`) removed, and each run of spaces replaced by one.
pub open spec fn att_collapse(o: Seq<u32>) -> Seq<u32> {
    collapse_from(o, false, false)
}

/// The normalized value `o` of the [10] `AttValue` `v` of an attribute whose declared [54]
/// `AttType` is `ty`, read with the declarations `x`: XML 1.0 (Fifth Edition) §3.3.3. An
/// attribute that is not declared is passed as `CDATA` (decision 0012, point 2).
pub open spec fn att_norm(x: Seq<u32>, ty: Seq<u32>, v: Seq<u32>, o: Seq<u32>) -> bool {
    exists|u: Seq<u32>|
        #[trigger] att_value_norm(x, v, u) && o == if ty == str("CDATA") {
            u
        } else {
            att_collapse(u)
        }
}

} // verus!
