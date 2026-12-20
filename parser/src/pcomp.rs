//! The tree walk's completeness (decision 0018, step 6: the tree): when the document element
//! reads as a tree, the walk finds one. A trace of the tree (`interp::build`'s grammar, `_l`)
//! is followed item by item: each frame's content from where the walk is reads as items and
//! text (`interp::build::star_has`) up to its end tag, and the item there starts at the event
//! there and ends where the event does.

use crate::element::Event;
#[cfg(verus_only)]
use crate::element::{Kind, event_ok, kind_lang};
#[cfg(verus_only)]
use crate::pframe::*;
#[cfg(verus_only)]
use pruvo_spec::cdata::p_cd_sect;
#[cfg(verus_only)]
use pruvo_spec::chardata::{not_lt_amp, p_char_data};
#[cfg(verus_only)]
use pruvo_spec::comment::p_comment;
#[cfg(verus_only)]
use pruvo_spec::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use pruvo_spec::expansion::ref_name;
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_spec::interp::attrs::tag_attributes_l;
#[cfg(verus_only)]
use pruvo_spec::interp::build::elf;
#[cfg(verus_only)]
use pruvo_spec::interp::build::{content_has, full_ok, item_hyp, star_has};
#[cfg(verus_only)]
use pruvo_spec::interp::content::lemma_item_starts;
#[cfg(verus_only)]
use pruvo_spec::interp::treel::nodes_at_l;
#[cfg(verus_only)]
use pruvo_spec::names::{p_name_grammar, p_name_start_char};
#[cfg(verus_only)]
use pruvo_spec::pi::p_pi;
#[cfg(verus_only)]
use pruvo_spec::references::{p_char_ref, p_entity_ref, p_reference};
#[cfg(verus_only)]
use pruvo_spec::tree::{RawAttribute, RawNode, TreeCtx, pi_leaf};
use vstd::prelude::*;

verus! {

// --- The first characters of an event ------------------------------------------------------------

/// A name starts with a name start character.
proof fn lemma_name_first(nm: Seq<u32>)
    requires
        p_name_grammar()(nm),
    ensures
        nm.len() >= 1,
        p_name_start_char(nm[0]),
{
    pruvo_spec::interp::names::lemma_name_grammar(nm);
}

/// **What an event's first characters are, by its kind.**
pub proof fn lemma_ev_first(t: Seq<u32>, ev: Event)
    requires
        event_ok(t, ev),
    ensures
        ev.kind == Kind::Ref ==> t[ev.start as int] == 0x26,
        ev.kind == Kind::CharData ==> not_lt_amp()(t[ev.start as int]),
        ev.kind != Kind::Ref && ev.kind != Kind::CharData ==> ev.start + 1 < t.len() && t[ev.start as int] == 0x3C,
        ev.kind == Kind::CData ==> ev.start + 2 < t.len() && t[ev.start + 1] == 0x21 && t[ev.start + 2] == 0x5B,
        ev.kind == Kind::Comment ==> ev.start + 2 < t.len() && t[ev.start + 1] == 0x21 && t[ev.start + 2] == 0x2D,
        ev.kind == Kind::PI ==> t[ev.start + 1] == 0x3F,
        ev.kind == Kind::STag || ev.kind == Kind::EmptyTag ==> p_name_start_char(t[ev.start + 1]),
        ev.kind == Kind::ETag ==> t[ev.start + 1] == 0x2F,
{
    let s = ev.start as int;
    let e = ev.end as int;
    let w = t.subrange(s, e);
    lemma_item_starts(w);
    assert(w[0] == t[s]);
    if w.len() > 1 {
        assert(w[1] == t[s + 1]);
    }
    if w.len() > 2 {
        assert(w[2] == t[s + 2]);
    }
    reveal_strlit("<");
    reveal_strlit("</");
    assert(str("<") =~= seq![0x3Cu32]);
    assert(str("</") =~= seq![0x3Cu32, 0x2F]);
    match ev.kind {
        Kind::CharData => {
            assert(crate::lex::longest_run(not_lt_amp(), t, s, e));
            assert(not_lt_amp()(t[s]));
        },
        Kind::STag => {
            assert(kind_lang(ev.kind) == p_stag());
            pruvo_spec::interp::grammar::lemma_cat_lit_left(
                str("<"),
                cat(p_name_grammar(), cat(star(cat(pruvo_spec::common::p_s(), pruvo_spec::element::p_attribute())), cat(opt(pruvo_spec::common::p_s()), lit(str(">"))))),
                w,
            );
            assert(w.subrange(0, 1)[0] == w[0]);
            lemma_name_first(t.subrange(s + 1, ev.name_end as int));
            assert(t.subrange(s + 1, ev.name_end as int)[0] == t[s + 1]);
        },
        Kind::EmptyTag => {
            assert(kind_lang(ev.kind) == p_empty_elem_tag());
            pruvo_spec::interp::grammar::lemma_cat_lit_left(
                str("<"),
                cat(p_name_grammar(), cat(star(cat(pruvo_spec::common::p_s(), pruvo_spec::element::p_attribute())), cat(opt(pruvo_spec::common::p_s()), lit(str("/>"))))),
                w,
            );
            assert(w.subrange(0, 1)[0] == w[0]);
            lemma_name_first(t.subrange(s + 1, ev.name_end as int));
            assert(t.subrange(s + 1, ev.name_end as int)[0] == t[s + 1]);
        },
        Kind::ETag => {
            assert(kind_lang(ev.kind) == p_etag());
            pruvo_spec::interp::grammar::lemma_cat_lit_left(
                str("</"),
                cat(p_name_grammar(), cat(opt(pruvo_spec::common::p_s()), lit(str(">")))),
                w,
            );
            assert(w.subrange(0, 2)[0] == w[0] && w.subrange(0, 2)[1] == w[1]);
        },
        _ => {},
    }
}

// --- The next item and the event there -----------------------------------------------------------

/// An element of the tree from `lo`: its start tag to `m`, its content to `e` and its end tag
/// to `hi` (`interp::build::full_ok` with where the start tag ends).
pub open spec fn full_at(ctx: TreeCtx, fa: nat, f: nat, s: Seq<u32>, lo: int, m: int, e: int, hi: int) -> bool {
    &&& lo < m <= e < hi <= s.len()
    &&& p_stag()(s.subrange(lo, m))
    &&& p_etag()(s.subrange(e, hi))
    &&& content_has(ctx, fa, f, s, m, e)
    &&& exists|n: Seq<u32>, a: Seq<RawAttribute>| #[trigger] tag_attributes_l(ctx, fa, s.subrange(lo, m), n, a)
}

/// `/` starts no name.
proof fn lemma_slash_no_name()
    ensures
        !p_name_start_char(0x2F),
{
}

/// **The item of a trace at `s[i..k2]` and the event that starts at `i`**: the event is no
/// character data and no end tag; a reference, CDATA section, comment, PI or empty-element tag
/// ends where the item does; and the item reads as the event's kind needs. `r` is where an
/// element's content ends, for a start tag.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_align(ctx: TreeCtx, fa: nat, f: nat, s: Seq<u32>, ev: Event, hi: int, k2: int, d: nat, o: Seq<RawNode>) -> (r: int)
    requires
        event_ok(s, ev),
        item_hyp(ctx, fa, f, s, ev.start as int, hi, k2, d, o),
        hi <= s.len(),
    ensures
        ev.kind != Kind::CharData && ev.kind != Kind::ETag,
        ev.kind != Kind::STag ==> ev.end == k2,
        ev.kind == Kind::Ref ==> (p_char_ref()(s.subrange(ev.start as int, k2)) && pruvo_spec::references::wfc_legal_character(
            s.subrange(ev.start as int, k2),
        )) || (p_entity_ref()(s.subrange(ev.start as int, k2)) && nodes_at_l(ctx, fa, f)(ref_name(s.subrange(ev.start as int, k2)), o)),
        ev.kind == Kind::EmptyTag ==> exists|n: Seq<u32>, a: Seq<RawAttribute>|
            #[trigger] tag_attributes_l(ctx, fa, s.subrange(ev.start as int, k2), n, a),
        ev.kind == Kind::STag ==> full_at(ctx, fa, f, s, ev.start as int, ev.end as int, r, k2),
{
    hide(nodes_at_l);
    hide(content_has);
    hide(tag_attributes_l);
    let i = ev.start as int;
    lemma_ev_first(s, ev);
    pruvo_spec::interp::build::lemma_item_hyp(ctx, fa, f, s, i, hi, k2, d, o);
    let w = s.subrange(i, k2);
    match ev.kind {
        Kind::CharData => {
            assert(false);
            0
        },
        Kind::Ref => {
            assert(p_reference()(w));
            assert(kind_lang(ev.kind) == p_reference());
            0
        },
        Kind::CData => {
            assert(p_cd_sect()(w));
            assert(kind_lang(ev.kind) == p_cd_sect());
            0
        },
        Kind::Comment => {
            if !(k2 > i + 2) {
                assert(p_cd_sect()(w));
                lemma_item_starts(w);
                assert(false);
            }
            assert(p_comment()(w));
            assert(kind_lang(ev.kind) == p_comment());
            0
        },
        Kind::PI => {
            assert(pi_leaf()(w, o));
            assert(p_pi()(w));
            assert(kind_lang(ev.kind) == p_pi());
            0
        },
        _ => {
            // A tag: the item is an element.
            assert(s[i + 1] != 0x21 && s[i + 1] != 0x3F) by {
                lemma_slash_no_name();
                if ev.kind == Kind::ETag {
                    assert(s[i + 1] == 0x2F);
                }
            }
            let el = elf(ctx, fa, f, d);
            assert(el(w, o));
            pruvo_spec::interp::build::lemma_l_langs(ctx, fa, f, d);
            assert(pruvo_spec::element::element_at(d)(w));
            assert(pruvo_spec::element::p_element()(w));
            crate::document::lemma_element_head(w);
            assert(w[1] == s[i + 1]);
            if ev.kind == Kind::ETag {
                lemma_slash_no_name();
                assert(false);
            }
            pruvo_spec::interp::build::lemma_elf_one(ctx, fa, f, d, w, o);
            pruvo_spec::interp::build::lemma_element_cases(ctx, fa, f, d, s, i, k2, o[0]);
            if p_empty_elem_tag()(w) {
                if ev.kind == Kind::STag {
                    assert(!p_empty_elem_tag()(s.subrange(i, k2)));
                }
                assert(kind_lang(ev.kind) == p_empty_elem_tag());
                0
            } else {
                assert(full_ok(ctx, fa, f, s, i, k2));
                let (m, e) = choose|m: int, e: int|
                    #![trigger s.subrange(i, m), s.subrange(e, k2)]
                    i < m <= e < k2 && p_stag()(s.subrange(i, m)) && p_etag()(s.subrange(e, k2)) && content_has(ctx, fa, f, s, m, e) && exists|
                        n: Seq<u32>,
                        a: Seq<RawAttribute>,
                    | #[trigger] tag_attributes_l(ctx, fa, s.subrange(i, m), n, a);
                if ev.kind == Kind::EmptyTag {
                    assert(!p_stag()(s.subrange(i, m)));
                }
                assert(kind_lang(ev.kind) == p_stag());
                assert(m == ev.end);
                e
            }
        },
    }
}

/// **Character data from `k` to `qq`, then `<` or `&` (or the end tag at `hi`)**: the event at
/// `k` is character data ending at `qq` when there is any, and no character data when there is
/// none.
#[verifier::spinoff_prover]
pub proof fn lemma_cd_align(t: Seq<u32>, evs: Seq<Event>, b: int, e: int, q: int, qq: int, hi: int)
    requires
        crate::element::tiles(t, evs, b, e),
        0 <= q < evs.len(),
        ps(evs, q, e) <= qq <= hi < t.len(),
        opt(p_char_data())(t.subrange(ps(evs, q, e), qq)),
        qq == hi || t[qq] == 0x3C || t[qq] == 0x26,
        t[hi] == 0x3C,
    ensures
        evs[q].kind == Kind::CharData ==> evs[q].end == qq && qq > ps(evs, q, e),
        evs[q].kind != Kind::CharData ==> qq == ps(evs, q, e),
{
    let ev = evs[q];
    let k = ev.start as int;
    assert(event_ok(t, ev));
    lemma_ev_first(t, ev);
    pruvo_spec::interp::content::lemma_char_data_run();
    let w = t.subrange(k, qq);
    assert forall|x: int| k <= x < qq implies not_lt_amp()(#[trigger] t[x]) by {
        assert(w[x - k] == t[x]);
    }
    assert(!not_lt_amp()(t[qq]));
    if ev.kind == Kind::CharData {
        assert(crate::lex::longest_run(not_lt_amp(), t, k, ev.end as int));
        if (ev.end as int) < qq {
            assert(not_lt_amp()(t[ev.end as int]));
        }
        if (ev.end as int) > qq {
            assert(not_lt_amp()(t[qq]));
        }
    } else if qq > k {
        assert(not_lt_amp()(t[k]));
    }
}

} // verus!
