//! The skeleton of a document for the recognize stage (decision 0018, section 1, step 3d): the
//! spans the recognizer records in its one pass over the text, which the later stages read instead
//! of recognizing the text again.
//!
//! Outside the document element, the skeleton is a list of items: in the prolog and after the
//! document element, the white space, comments and PIs of [27] `Misc`; in the internal subset,
//! the white space, parameter-entity references and declarations of [28b] `intSubset`. Inside it,
//! it is the document element's events (`element::Event`). The declarations are recorded by span
//! and parsed when a later stage reads them.

use crate::atts::Att;
use crate::element::Event;
#[cfg(verus_only)]
use crate::element::{tags_atts, tiles};
#[cfg(verus_only)]
use pruvo_xml_spec::comment::p_comment;
#[cfg(verus_only)]
use pruvo_xml_spec::common::p_s;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::{p_int_subset, p_markupdecl, wfc_pes_in_internal_subset};
#[cfg(verus_only)]
use pruvo_xml_spec::element::p_element;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::doctypedecl_with;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::outcome::split_at;
#[cfg(verus_only)]
use pruvo_xml_spec::pi::p_pi;
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::{p_misc, p_xml_decl};
#[cfg(verus_only)]
use pruvo_xml_spec::references::p_pe_reference;
use vstd::prelude::*;

verus! {

// --- Items --------------------------------------------------------------------------------------

/// What an item outside the document element is: white space, a comment, a PI, a parameter-entity
/// reference or a markup declaration (which includes the comments and PIs of the internal subset).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Part {
    S,
    Comment,
    PI,
    PERef,
    Decl,
}

/// One item: its kind and its span `[start, end)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Item {
    pub kind: Part,
    pub start: usize,
    pub end: usize,
}

/// The production an item of kind `k` matches: [3] `S`, [15] `Comment`, [16] `PI`, [69]
/// `PEReference` or [29] `markupdecl`.
pub open spec fn part_lang(k: Part) -> Lang {
    match k {
        Part::S => p_s(),
        Part::Comment => p_comment(),
        Part::PI => p_pi(),
        Part::PERef => p_pe_reference(),
        Part::Decl => p_markupdecl(),
    }
}

/// An item is non-empty and matches its production.
pub open spec fn item_ok(t: Seq<u32>, it: Item) -> bool {
    &&& it.start < it.end <= t.len()
    &&& part_lang(it.kind)(t.subrange(it.start as int, it.end as int))
}

/// The items cover `[i, j)` end to end, in order, each one matching its production, and each of a
/// kind that `ks` allows.
pub open spec fn items_tile(t: Seq<u32>, v: Seq<Item>, i: int, j: int, ks: spec_fn(Part) -> bool) -> bool {
    &&& v.len() == 0 ==> i == j
    &&& v.len() > 0 ==> v[0].start == i && v.last().end == j
    &&& forall|q: int| 0 <= q < v.len() ==> item_ok(t, #[trigger] v[q]) && ks(v[q].kind)
    &&& forall|q: int| 0 <= q < v.len() - 1 ==> #[trigger] v[q].end == v[q + 1].start
}

/// The kinds of [27] `Misc`.
pub open spec fn misc_kind() -> spec_fn(Part) -> bool {
    |k: Part| k == Part::S || k == Part::Comment || k == Part::PI
}

/// The kinds of the pieces of [28b] `intSubset`.
pub open spec fn subset_kind() -> spec_fn(Part) -> bool {
    |k: Part| k == Part::S || k == Part::PERef || k == Part::Decl
}

/// No items cover the empty span.
pub proof fn lemma_items_empty(t: Seq<u32>, i: int, ks: spec_fn(Part) -> bool)
    ensures
        items_tile(t, Seq::<Item>::empty(), i, i, ks),
{
}

/// One more item, from where the others end.
pub proof fn lemma_items_push(t: Seq<u32>, v: Seq<Item>, i: int, k: int, it: Item, ks: spec_fn(Part) -> bool)
    requires
        items_tile(t, v, i, k, ks),
        item_ok(t, it),
        ks(it.kind),
        it.start == k,
    ensures
        items_tile(t, v.push(it), i, it.end as int, ks),
{
    let s2 = v.push(it);
    assert forall|q: int| 0 <= q < s2.len() implies item_ok(t, #[trigger] s2[q]) && ks(s2[q].kind) by {
        if q < v.len() {
            assert(s2[q] == v[q]);
        }
    }
    assert forall|q: int| 0 <= q < s2.len() - 1 implies #[trigger] s2[q].end == s2[q + 1].start by {
        assert(s2[q] == v[q]);
    }
}

// --- The internal subset and the document type declaration ---------------------------------------

/// The internal subset: its span `[start, end)`, between `[` and `]`, its items, and whether it
/// meets WFC PEs in Internal Subset (`dtd::wfc_pes_in_internal_subset`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Subset {
    pub start: usize,
    pub end: usize,
    pub items: Vec<Item>,
    pub pes_ok: bool,
}

/// The text of the internal subset `o`, empty when there is none.
pub open spec fn sub_x(t: Seq<u32>, o: Option<Subset>) -> Seq<u32> {
    match o {
        Some(s) => t.subrange(s.start as int, s.end as int),
        None => Seq::empty(),
    }
}

/// The internal subset `o`, if any, lies in `[i, j)`, its items cover it, it is a [28b]
/// `intSubset`, and `pes_ok` says whether it meets WFC PEs in Internal Subset.
pub open spec fn subset_ok(t: Seq<u32>, o: Option<Subset>, i: int, j: int) -> bool {
    match o {
        Some(s) => {
            &&& i <= s.start <= s.end < j
            &&& items_tile(t, s.items@, s.start as int, s.end as int, subset_kind())
            &&& p_int_subset()(t.subrange(s.start as int, s.end as int))
            &&& s.pes_ok == wfc_pes_in_internal_subset()(t.subrange(s.start as int, s.end as int))
        },
        None => true,
    }
}

/// The document type declaration: its span `[start, end)`, the span of its name, and its internal
/// subset, if any.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Doctype {
    pub start: usize,
    pub name_start: usize,
    pub name_end: usize,
    pub end: usize,
    pub subset: Option<Subset>,
}

/// The declaration matches [28] `doctypedecl` with its internal subset (`entities::doctypedecl_with`),
/// and its name is the [5] `Name` after `<!DOCTYPE` and white space.
pub open spec fn doctype_ok(t: Seq<u32>, d: Doctype) -> bool {
    &&& d.start + 9 < d.name_start < d.name_end <= d.end <= t.len()
    &&& p_name_grammar()(t.subrange(d.name_start as int, d.name_end as int))
    &&& doctypedecl_with(sub_x(t, d.subset))(t.subrange(d.start as int, d.end as int))
    &&& subset_ok(t, d.subset, d.name_end as int, d.end as int)
}

// --- The whole document -------------------------------------------------------------------------

/// `element Misc*`: the document element's span, its events and its tags' attributes, and the
/// items after it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Body {
    pub el_start: usize,
    pub el_end: usize,
    pub events: Vec<Event>,
    pub atts: Vec<Att>,
    pub misc: Vec<Item>,
}

/// The document element is `t[el_start..el_end]`, its events cover it, and a run of `Misc`, which
/// the items cover, follows it to the end of the text.
pub open spec fn body_ok(t: Seq<u32>, b: Body) -> bool {
    &&& b.el_start <= b.el_end <= t.len()
    &&& p_element()(t.subrange(b.el_start as int, b.el_end as int))
    &&& tiles(t, b.events@, b.el_start as int, b.el_end as int)
    &&& tags_atts(t, b.events@, b.atts@)
    &&& star(p_misc())(t.subrange(b.el_end as int, t.len() as int))
    &&& items_tile(t, b.misc@, b.el_end as int, t.len() as int, misc_kind())
}

/// The skeleton of a document: where its XML declaration ends (0 when it has none), the `Misc`
/// before the document type declaration, the declaration, the `Misc` after it, and the body.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Skeleton {
    pub xml_end: usize,
    pub misc1: Vec<Item>,
    pub doctype: Option<Doctype>,
    pub misc2: Vec<Item>,
    pub body: Body,
}

/// The internal subset of the skeleton `s`, if any.
pub open spec fn skel_subset(s: Skeleton) -> Option<Subset> {
    match s.doctype {
        Some(d) => d.subset,
        None => None,
    }
}

/// The skeleton `s` describes the text `t`: its parts follow each other from the start of the text
/// to its end, each matches its production, and the text splits as the spec splits a document
/// (`outcome::split_at`), at the document element and with the internal subset the skeleton
/// records.
pub open spec fn skeleton_ok(t: Seq<u32>, s: Skeleton) -> bool {
    &&& s.xml_end <= s.body.el_start
    &&& s.xml_end > 0 ==> p_xml_decl()(t.subrange(0, s.xml_end as int))
    &&& match s.doctype {
        Some(d) => {
            &&& s.xml_end <= d.start
            &&& d.end <= s.body.el_start
            &&& items_tile(t, s.misc1@, s.xml_end as int, d.start as int, misc_kind())
            &&& doctype_ok(t, d)
            &&& items_tile(t, s.misc2@, d.end as int, s.body.el_start as int, misc_kind())
        },
        None => {
            &&& items_tile(t, s.misc1@, s.xml_end as int, s.body.el_start as int, misc_kind())
            &&& s.misc2@.len() == 0
        },
    }
    &&& body_ok(t, s.body)
    &&& split_at(t, sub_x(t, skel_subset(s)), s.body.el_start as int, s.body.el_end as int)
}

} // verus!
