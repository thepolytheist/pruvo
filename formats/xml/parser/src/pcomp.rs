//! The tree walk's completeness (decision 0018, step 6: the tree): when the document element
//! reads as a tree, the walk finds one. A trace of the tree (`interp::build`'s grammar, `_l`)
//! is followed item by item: each frame's content from where the walk is reads as items and
//! text (`interp::build::star_has`) up to its end tag, and the item there starts at the event
//! there and ends where the event does.

#[cfg(verus_only)]
use crate::element::Event;
#[cfg(verus_only)]
use crate::element::{Kind, event_ok, kind_lang};
#[cfg(verus_only)]
use crate::pframe::*;
#[cfg(verus_only)]
use pruvo_xml_spec::cdata::p_cd_sect;
#[cfg(verus_only)]
use pruvo_xml_spec::chardata::{not_lt_amp, p_char_data};
#[cfg(verus_only)]
use pruvo_xml_spec::comment::p_comment;
#[cfg(verus_only)]
use pruvo_xml_spec::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{ref_name, rt_of};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::attrs::tag_attributes_l;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::build::EventX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::build::{content_has, full_ok, item_hyp, star_has};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::build::{ecf, elf};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::lemma_item_starts;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treel::content_l;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treel::nodes_at_l;
#[cfg(verus_only)]
use pruvo_xml_spec::names::{p_name_grammar, p_name_start_char};
#[cfg(verus_only)]
use pruvo_xml_spec::pi::p_pi;
#[cfg(verus_only)]
use pruvo_xml_spec::references::{p_char_ref, p_entity_ref, p_reference};
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{RawAttribute, RawNode, TreeCtx, pi_leaf};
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
    pruvo_xml_spec::interp::names::lemma_name_grammar(nm);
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
            pruvo_xml_spec::interp::grammar::lemma_cat_lit_left(
                str("<"),
                cat(p_name_grammar(), cat(star(cat(pruvo_xml_spec::common::p_s(), pruvo_xml_spec::element::p_attribute())), cat(opt(pruvo_xml_spec::common::p_s()), lit(str(">"))))),
                w,
            );
            assert(w.subrange(0, 1)[0] == w[0]);
            lemma_name_first(t.subrange(s + 1, ev.name_end as int));
            assert(t.subrange(s + 1, ev.name_end as int)[0] == t[s + 1]);
        },
        Kind::EmptyTag => {
            assert(kind_lang(ev.kind) == p_empty_elem_tag());
            pruvo_xml_spec::interp::grammar::lemma_cat_lit_left(
                str("<"),
                cat(p_name_grammar(), cat(star(cat(pruvo_xml_spec::common::p_s(), pruvo_xml_spec::element::p_attribute())), cat(opt(pruvo_xml_spec::common::p_s()), lit(str("/>"))))),
                w,
            );
            assert(w.subrange(0, 1)[0] == w[0]);
            lemma_name_first(t.subrange(s + 1, ev.name_end as int));
            assert(t.subrange(s + 1, ev.name_end as int)[0] == t[s + 1]);
        },
        Kind::ETag => {
            assert(kind_lang(ev.kind) == p_etag());
            pruvo_xml_spec::interp::grammar::lemma_cat_lit_left(
                str("</"),
                cat(p_name_grammar(), cat(opt(pruvo_xml_spec::common::p_s()), lit(str(">")))),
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
        ev.kind == Kind::Ref ==> (p_char_ref()(s.subrange(ev.start as int, k2)) && pruvo_xml_spec::references::wfc_legal_character(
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
    pruvo_xml_spec::interp::build::lemma_item_hyp(ctx, fa, f, s, i, hi, k2, d, o);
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
            pruvo_xml_spec::interp::build::lemma_l_langs(ctx, fa, f, d);
            assert(pruvo_xml_spec::element::element_at(d)(w));
            assert(pruvo_xml_spec::element::p_element()(w));
            crate::document::lemma_element_head(w);
            assert(w[1] == s[i + 1]);
            if ev.kind == Kind::ETag {
                lemma_slash_no_name();
                assert(false);
            }
            pruvo_xml_spec::interp::build::lemma_elf_one(ctx, fa, f, d, w, o);
            pruvo_xml_spec::interp::build::lemma_element_cases(ctx, fa, f, d, s, i, k2, o[0]);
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
    pruvo_xml_spec::interp::content::lemma_char_data_run();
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

// --- What a trace says of the walk's frames ------------------------------------------------------

/// From `p`, the frame's content reads as items and text up to `hi`, then its end tag to `ke`.
pub open spec fn rest_ok(g: G, fr: Fr, p: int) -> bool {
    let w = tx(g, fr.ti);
    &&& 0 <= p <= fr.hi < fr.ke <= te(g, fr.ti)
    &&& star_has(g.ctx, g.fa, fr.f, w, p, fr.hi)
    &&& (p == fr.hi || w[p] == 0x3C || w[p] == 0x26)
    &&& p_etag()(w.subrange(fr.hi, fr.ke))
    &&& fr.rf ==> fr.ke == te(g, fr.ti)
}

/// After an item that ends at `k`: character data, then the rest of the content.
pub open spec fn after_ok(g: G, fr: Fr, k: int) -> bool {
    exists|qq: int| #[trigger] rest_ok(g, fr, qq) && k <= qq && opt(p_char_data())(tx(g, fr.ti).subrange(k, qq))
}

/// The content of the frame from where it begins: [43] `content` to `hi`, then its end tag.
pub open spec fn content_ok(g: G, fr: Fr) -> bool {
    let w = tx(g, fr.ti);
    &&& 0 <= fr.lo <= fr.hi < fr.ke <= te(g, fr.ti)
    &&& content_has(g.ctx, g.fa, fr.f, w, fr.lo, fr.hi)
    &&& p_etag()(w.subrange(fr.hi, fr.ke))
    &&& fr.rf ==> fr.ke == te(g, fr.ti)
}

/// Where the item frame `lo` waits on ends: the reference's end, or the element's end tag's.
pub open spec fn item_end(g: G, lo: Fr, xl: XF, up: Fr) -> int {
    if up.rf {
        tev(g, lo.ti)[xl.q as int].end as int
    } else {
        up.ke
    }
}

/// Every frame below the top reads on after the item it waits on; the document element ends
/// where its events do.
pub open spec fn hframes(g: G, st: Seq<XF>, fr: Seq<Fr>) -> bool {
    &&& forall|k: int| 0 <= k < fr.len() - 1 ==> after_ok(g, #[trigger] fr[k], item_end(g, fr[k], st[k], fr[k + 1]))
    &&& fr[0].ke == g.e0
}

/// **The trace, at the walk's state**: the top frame reads on from event `q`.
pub open spec fn hinv(g: G, st: Seq<XF>, fr: Seq<Fr>, q: int) -> bool {
    &&& hframes(g, st, fr)
    &&& rest_ok(g, fr.last(), pos(g, fr.last().ti, q))
}

/// The trace, in the middle of an item: the top frame reads on after the item that ends at event
/// `q`.
pub open spec fn hmid(g: G, st: Seq<XF>, fr: Seq<Fr>, q: int) -> bool {
    &&& hframes(g, st, fr)
    &&& after_ok(g, fr.last(), pos(g, fr.last().ti, q))
}

/// The trace, after a frame is pushed: its content from where it begins.
pub open spec fn hbeg(g: G, st: Seq<XF>, fr: Seq<Fr>) -> bool {
    &&& hframes(g, st, fr)
    &&& content_ok(g, fr.last())
}

/// An end tag starts with `<`.
pub proof fn lemma_etag_first(w: Seq<u32>)
    requires
        p_etag()(w),
    ensures
        w.len() >= 1 && w[0] == 0x3C,
{
    pruvo_xml_spec::interp::build::lemma_etag_lt(w);
}

/// **The character data after an item, as `take_cd` takes it**: the frame then reads on from
/// where `take_cd` stops.
#[verifier::spinoff_prover]
pub proof fn lemma_take_ok(g: G, fr: Fr, q: int, q2: int)
    requires
        g_ok(g),
        tv(g, fr.ti),
        after_ok(g, fr, pos(g, fr.ti, q)),
        0 <= q <= tev(g, fr.ti).len(),
        q <= q2 <= q + 1,
        q2 == q + 1 ==> tev(g, fr.ti)[q].kind == Kind::CharData,
        q2 == q && q < tev(g, fr.ti).len() ==> tev(g, fr.ti)[q].kind != Kind::CharData,
    ensures
        rest_ok(g, fr, pos(g, fr.ti, q2)),
{
    let w = tx(g, fr.ti);
    let evs = tev(g, fr.ti);
    let b = tbeg(g, fr.ti);
    let e = te(g, fr.ti);
    let k = pos(g, fr.ti, q);
    let qq = choose|qq: int| #[trigger] rest_ok(g, fr, qq) && k <= qq && opt(p_char_data())(w.subrange(k, qq));
    lemma_text(g, fr.ti);
    lemma_etag_first(w.subrange(fr.hi, fr.ke));
    assert(w.subrange(fr.hi, fr.ke)[0] == w[fr.hi]);
    if q == evs.len() {
        assert(k == e);
        assert(false);
    }
    lemma_cd_align(w, evs, b, e, q, qq, fr.hi);
    if q2 == q + 1 {
        lemma_ps_next(w, evs, b, e, q);
    }
}

/// The first `<` or `&` from `lo`, or `hi`.
pub proof fn lemma_first_lt(s: Seq<u32>, lo: int, hi: int) -> (j0: int)
    requires
        0 <= lo <= hi <= s.len(),
    ensures
        lo <= j0 <= hi,
        forall|x: int| lo <= x < j0 ==> s[x] != 0x3C && s[x] != 0x26,
        j0 == hi || s[j0] == 0x3C || s[j0] == 0x26,
    decreases hi - lo,
{
    if lo == hi || s[lo] == 0x3C || s[lo] == 0x26 {
        lo
    } else {
        lemma_first_lt(s, lo + 1, hi)
    }
}

/// A frame's content from where it begins: the text before its first item, then the rest.
#[verifier::spinoff_prover]
pub proof fn lemma_begin_ok(g: G, fr: Fr)
    requires
        content_ok(g, fr),
        tv(g, fr.ti),
        g_ok(g),
    ensures
        after_ok(g, fr, fr.lo),
{
    let w = tx(g, fr.ti);
    lemma_text(g, fr.ti);
    let j0 = lemma_first_lt(w, fr.lo, fr.hi);
    pruvo_xml_spec::interp::build::lemma_content_start(g.ctx, g.fa, fr.f, w, fr.lo, fr.hi, j0);
    assert(rest_ok(g, fr, j0));
}

// --- Replacement texts, end tags, the next item ---------------------------------------------------

/// **A replacement text with a trace as content**: wrapped, it is an element, and its content
/// reads between the wrapper's tags.
#[verifier::spinoff_prover]
pub proof fn lemma_rt_elem(ctx: TreeCtx, fa: nat, f: nat, d: nat, r: Seq<u32>, o: Seq<RawNode>)
    requires
        content_l(ecf(ctx, fa, f), elf(ctx, fa, f, d))(r, o),
    ensures
        pruvo_xml_spec::element::p_element()(crate::rtrefs::wrap(r)),
        content_has(ctx, fa, f, crate::rtrefs::wrap(r), 3, crate::rtrefs::wrap(r).len() - 4),
{
    let w = crate::rtrefs::wrap(r);
    let n = w.len() as int;
    let ec = ecf(ctx, fa, f);
    let el = elf(ctx, fa, f, d);
    let e = pruvo_xml_spec::element::element_at(d);
    pruvo_xml_spec::interp::build::lemma_l_langs(ctx, fa, f, d);
    assert(pruvo_xml_spec::interp::content::tl(ec, p_entity_ref())) by {
        assert forall|x: Seq<u32>, y: Seq<RawNode>| #[trigger] ec(x, y) implies p_entity_ref()(x) by {}
    }
    pruvo_xml_spec::interp::treetags::lemma_tl_tree_content(ec, el, e);
    crate::ptrace::lemma_content_is(ec, el);
    assert(pruvo_xml_spec::element::content_with(e)(r));
    crate::rtrefs::lemma_open_a();
    crate::rtrefs::lemma_close_a();
    assert(w.subrange(0, 3) =~= crate::rtrefs::open_a());
    let w2 = w.subrange(3, n);
    assert(w2.subrange(0, r.len() as int) =~= r);
    assert(w2.subrange(r.len() as int, w2.len() as int) =~= crate::rtrefs::close_a());
    assert(cat(pruvo_xml_spec::element::content_with(e), p_etag())(w2));
    assert(w.subrange(3, n) =~= w2);
    assert(cat(p_stag(), cat(pruvo_xml_spec::element::content_with(e), p_etag()))(w));
    assert(pruvo_xml_spec::element::element_at(d + 1) == pruvo_xml_spec::element::element_with(e));
    assert(pruvo_xml_spec::element::element_at(d + 1)(w));
    assert(w.subrange(3, n - 4) =~= r);
    assert(content_l(ecf(ctx, fa, f), elf(ctx, fa, f, d))(w.subrange(3, n - 4), o));
}

/// **At the end of a frame's content**: the event there is its end tag, which ends where the
/// trace's does.
#[verifier::spinoff_prover]
pub proof fn lemma_at_end(g: G, out: Seq<EventX>, st: Seq<XF>, fr: Seq<Fr>, q: int)
    requires
        winv(g, out, st, fr, q),
        hinv(g, st, fr, q),
        fr.last().i == fr.last().hi,
    ensures
        q < tev(g, fr.last().ti).len(),
        tev(g, fr.last().ti)[q].kind == Kind::ETag,
        tev(g, fr.last().ti)[q].end == fr.last().ke,
{
    hide(star_has);
    hide(wbase);
    hide(g_ok);
    hide(crate::element::tags_atts);
    hide(crate::element::tiles);
    hide(pruvo_xml_spec::tree::tag_attributes);
    hide(crate::ptree::run_ok);
    hide(hframes);
    let top = fr.last();
    let w = tx(g, top.ti);
    lemma_winv(g, out, st, fr, q);
    lemma_top_self(g, st, fr);
    lemma_text(g, top.ti);
    let evs = tev(g, top.ti);
    if q == evs.len() {
        assert(pos(g, top.ti, q) == te(g, top.ti));
        assert(false);
    }
    let ev = evs[q];
    assert(event_ok(w, ev)) by {
        reveal(crate::element::tiles);
    }
    lemma_ev_first(w, ev);
    let x = w.subrange(top.hi, top.ke);
    reveal_strlit("</");
    assert(str("</") =~= seq![0x3Cu32, 0x2F]);
    pruvo_xml_spec::interp::grammar::lemma_cat_lit_left(str("</"), cat(p_name_grammar(), cat(opt(pruvo_xml_spec::common::p_s()), lit(str(">")))), x);
    assert(x.subrange(0, 2)[0] == w[top.hi] && x.subrange(0, 2)[1] == w[top.hi + 1]);
    lemma_slash_no_name();
    assert(ev.kind == Kind::ETag);
    assert(kind_lang(ev.kind) == p_etag());
}

/// **The next item of the top frame's content**, and the event that starts it (`lemma_align`).
#[verifier::spinoff_prover]
pub proof fn lemma_next_item(g: G, out: Seq<EventX>, st: Seq<XF>, fr: Seq<Fr>, q: int) -> (r: (int, nat, Seq<RawNode>, int))
    requires
        winv(g, out, st, fr, q),
        hinv(g, st, fr, q),
        fr.last().i < fr.last().hi,
    ensures
        ({
            let (k2, d, o, e) = r;
            let top = fr.last();
            let w = tx(g, top.ti);
            let ev = tev(g, top.ti)[q];
            &&& q < tev(g, top.ti).len()
            &&& ev.start == top.i
            &&& top.i < k2 <= top.hi
            &&& item_hyp(g.ctx, g.fa, top.f, w, top.i, top.hi, k2, d, o)
            &&& after_ok(g, top, k2)
            &&& ev.kind != Kind::CharData && ev.kind != Kind::ETag
            &&& ev.kind != Kind::STag ==> ev.end == k2
            &&& ev.kind == Kind::Ref ==> (p_char_ref()(w.subrange(top.i, k2)) && pruvo_xml_spec::references::wfc_legal_character(
                w.subrange(top.i, k2),
            )) || (p_entity_ref()(w.subrange(top.i, k2)) && nodes_at_l(g.ctx, g.fa, top.f)(ref_name(w.subrange(top.i, k2)), o))
            &&& ev.kind == Kind::EmptyTag ==> exists|n: Seq<u32>, a: Seq<RawAttribute>|
                #[trigger] tag_attributes_l(g.ctx, g.fa, w.subrange(top.i, k2), n, a)
            &&& ev.kind == Kind::STag ==> full_at(g.ctx, g.fa, top.f, w, top.i, ev.end as int, e, k2)
        }),
{
    let top = fr.last();
    let w = tx(g, top.ti);
    lemma_winv(g, out, st, fr, q);
    lemma_top_self(g, st, fr);
    lemma_text(g, top.ti);
    let evs = tev(g, top.ti);
    if q == evs.len() {
        assert(pos(g, top.ti, q) == te(g, top.ti));
        assert(false);
    }
    let (k2, qq, d, o) = pruvo_xml_spec::interp::build::lemma_content_next(g.ctx, g.fa, top.f, w, top.i, top.hi);
    assert(rest_ok(g, top, qq));
    let ev = evs[q];
    assert(event_ok(w, ev));
    let e = lemma_align(g.ctx, g.fa, top.f, w, ev, top.hi, k2, d, o);
    (k2, d, o, e)
}

// --- The frames, kept --------------------------------------------------------------------------------

/// A new top frame of the same kind and place keeps what the trace says of the frames.
pub proof fn lemma_hf_update(g: G, st: Seq<XF>, fr: Seq<Fr>, nt: Fr)
    requires
        hframes(g, st, fr),
        fr.len() >= 1,
        st.len() == fr.len(),
        same_but_content(fr.last(), nt),
    ensures
        hframes(g, st, fr.update(fr.len() - 1, nt)),
{
    hide(after_ok);
    let f2 = fr.update(fr.len() - 1, nt);
    let l = fr.len() - 1;
    assert forall|k: int| 0 <= k < f2.len() - 1 implies after_ok(g, #[trigger] f2[k], item_end(g, f2[k], st[k], f2[k + 1])) by {
        assert(f2[k] == fr[k]);
        if k + 1 < l {
            assert(f2[k + 1] == fr[k + 1]);
        } else {
            assert(item_end(g, fr[k], st[k], f2[k + 1]) == item_end(g, fr[k], st[k], fr[k + 1]));
        }
    }
    if l == 0 {
        assert(f2[0] == nt);
    } else {
        assert(f2[0] == fr[0]);
    }
}

/// One more frame, the top's exec `q` set to the item it waits on.
pub proof fn lemma_hf_push(g: G, st: Seq<XF>, fr: Seq<Fr>, q: usize, x: XF, nf: Fr)
    requires
        hframes(g, st, fr),
        fr.len() >= 1,
        st.len() == fr.len(),
        after_ok(g, fr.last(), item_end(g, fr.last(), XF { q, ..st.last() }, nf)),
    ensures
        hframes(g, st.update(st.len() - 1, XF { q, ..st.last() }).push(x), fr.push(nf)),
{
    hide(after_ok);
    let l = fr.len() - 1;
    let s2 = st.update(st.len() - 1, XF { q, ..st.last() }).push(x);
    let f2 = fr.push(nf);
    assert forall|k: int| 0 <= k < f2.len() - 1 implies after_ok(g, #[trigger] f2[k], item_end(g, f2[k], s2[k], f2[k + 1])) by {
        if k < l {
            assert(f2[k] == fr[k] && s2[k] == st[k] && f2[k + 1] == fr[k + 1]);
        } else {
            assert(f2[k] == fr.last() && s2[k] == XF { q, ..st.last() } && f2[k + 1] == nf);
        }
    }
    assert(f2[0] == fr[0]);
}

/// One frame less: the frame below reads on after the item the popped frame read.
pub proof fn lemma_hf_pop(g: G, st: Seq<XF>, fr: Seq<Fr>)
    requires
        hframes(g, st, fr),
        fr.len() >= 2,
        st.len() == fr.len(),
    ensures
        hframes(g, st.drop_last(), fr.drop_last()),
        after_ok(g, fr[fr.len() - 2], item_end(g, fr[fr.len() - 2], st[st.len() - 2], fr.last())),
{
    hide(after_ok);
    let s2 = st.drop_last();
    let f2 = fr.drop_last();
    assert forall|k: int| 0 <= k < f2.len() - 1 implies after_ok(g, #[trigger] f2[k], item_end(g, f2[k], s2[k], f2[k + 1])) by {
        assert(f2[k] == fr[k] && s2[k] == st[k] && f2[k + 1] == fr[k + 1]);
    }
    assert(f2[0] == fr[0]);
    assert(after_ok(g, fr[fr.len() - 2], item_end(g, fr[fr.len() - 2], st[fr.len() - 2], fr[fr.len() - 2 + 1])));
}

/// **After `take_cd` at the top frame**: the trace reads on from where it stopped.
#[verifier::spinoff_prover]
pub proof fn lemma_h_take(g: G, st: Seq<XF>, fr: Seq<Fr>, q: int, q2: int, nt: Fr)
    requires
        wbase(g, st, fr),
        hframes(g, st, fr),
        after_ok(g, fr.last(), pos(g, fr.last().ti, q)),
        0 <= q <= tev(g, fr.last().ti).len(),
        q <= q2 <= q + 1,
        q2 == q + 1 ==> tev(g, fr.last().ti)[q].kind == Kind::CharData,
        q2 == q && q < tev(g, fr.last().ti).len() ==> tev(g, fr.last().ti)[q].kind != Kind::CharData,
        same_but_content(fr.last(), nt),
    ensures
        hinv(g, st, fr.update(fr.len() - 1, nt), q2),
{
    hide(after_ok);
    hide(rest_ok);
    lemma_top_self(g, st, fr);
    lemma_top_x(g, st, fr);
    lemma_take_ok(g, fr.last(), q, q2);
    lemma_hf_update(g, st, fr, nt);
    let f2 = fr.update(fr.len() - 1, nt);
    assert(f2.last() == nt);
    assert(rest_ok(g, nt, pos(g, nt.ti, q2))) by {
        reveal(rest_ok);
    }
}

/// A frame's content from where it begins is what follows the empty item before it.
#[verifier::spinoff_prover]
pub proof fn lemma_h_begin(g: G, st: Seq<XF>, fr: Seq<Fr>, q: int)
    requires
        wbase(g, st, fr),
        hbeg(g, st, fr),
        fr.last().lo == pos(g, fr.last().ti, q),
    ensures
        hframes(g, st, fr),
        after_ok(g, fr.last(), pos(g, fr.last().ti, q)),
{
    lemma_top_self(g, st, fr);
    lemma_begin_ok(g, fr.last());
}

/// **A start tag's frame pushed**: the trace's element from the tag gives the new frame its
/// content, and the frame below reads on after the element.
#[verifier::spinoff_prover]
pub proof fn lemma_h_push_elem(g: G, st: Seq<XF>, fr: Seq<Fr>, q: usize, x: XF, nf: Fr)
    requires
        wbase(g, st, fr),
        hinv(g, st, fr, q as int),
        nf.ti == fr.last().ti && nf.f == fr.last().f && !nf.rf,
        full_at(g.ctx, g.fa, nf.f, tx(g, nf.ti), fr.last().i, nf.lo, nf.hi, nf.ke),
        nf.ke <= fr.last().hi,
        after_ok(g, fr.last(), nf.ke),
    ensures
        hbeg(g, st.update(st.len() - 1, XF { q, ..st.last() }).push(x), fr.push(nf)),
{
    hide(after_ok);
    hide(content_has);
    lemma_top_x(g, st, fr);
    assert(item_end(g, fr.last(), XF { q, ..st.last() }, nf) == nf.ke);
    lemma_hf_push(g, st, fr, q, x, nf);
    assert(fr.push(nf).last() == nf);
    assert(content_ok(g, nf));
}

/// **An end tag closing the top frame's element**: the frame below reads on after it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_h_pop_elem(g: G, st: Seq<XF>, fr: Seq<Fr>, q: int)
    requires
        wbase(g, st, fr),
        hinv(g, st, fr, q),
        fr.len() >= 2,
        !fr.last().rf,
        0 <= q < tev(g, fr.last().ti).len(),
        tev(g, fr.last().ti)[q].end == fr.last().ke,
    ensures
        hmid(g, st.drop_last(), fr.drop_last(), q + 1),
{
    hide(after_ok);
    lemma_top_x(g, st, fr);
    lemma_hf_pop(g, st, fr);
    lemma_pop(g, st, fr);
    let lo = fr[fr.len() - 2];
    let top = fr.last();
    assert(item_end(g, lo, st[st.len() - 2], top) == top.ke);
    assert(lo.ti == top.ti);
    lemma_top_self(g, st, fr);
    lemma_text(g, top.ti);
    lemma_ps_next(tx(g, top.ti), tev(g, top.ti), tbeg(g, top.ti), te(g, top.ti), q);
    assert(fr.drop_last().last() == lo);
}

// --- References ------------------------------------------------------------------------------------

/// **What a reference's nodes in a trace say**: references are read at least one deep, and an
/// entity with a replacement text reads it as content one less deep.
pub proof fn lemma_nodes_rt(ctx: TreeCtx, fa: nat, f: nat, n: Seq<u32>, o: Seq<RawNode>, r: Seq<u32>)
    requires
        nodes_at_l(ctx, fa, f)(n, o),
        rt_of(ctx.x, n, r),
    ensures
        f >= 1,
        exists|d: nat, o2: Seq<RawNode>| #[trigger] content_l(ecf(ctx, fa, (f - 1) as nat), elf(ctx, fa, (f - 1) as nat, d))(r, o2),
{
    assert(f >= 1);
    let inner = nodes_at_l(ctx, fa, (f - 1) as nat);
    assert(nodes_at_l(ctx, fa, f) == pruvo_xml_spec::interp::treel::nodes_with_l(ctx, fa, inner));
    let r2 = choose|r2: Seq<u32>|
        rt_of(ctx.x, n, r2) && pruvo_xml_spec::interp::treel::content_t_l(ctx, fa, pruvo_xml_spec::tree::ref_nodes(inner))(r2, o);
    pruvo_xml_spec::interp::entities::lemma_rt_of_unique(ctx.x, n, r, r2);
    let d = choose|d: nat|
        #[trigger] content_l(
            pruvo_xml_spec::tree::ref_nodes(inner),
            pruvo_xml_spec::interp::treel::element_at_l(ctx, fa, pruvo_xml_spec::tree::ref_nodes(inner), d),
        )(r, o);
    assert(content_l(ecf(ctx, fa, (f - 1) as nat), elf(ctx, fa, (f - 1) as nat, d))(r, o));
}

/// The last event is the one that ends where the events do.
pub proof fn lemma_last_ev(t: Seq<u32>, evs: Seq<Event>, b: int, e: int, q: int)
    requires
        crate::element::tiles(t, evs, b, e),
        0 <= q < evs.len(),
        evs[q].end == e,
    ensures
        q + 1 == evs.len(),
{
    if q + 1 < evs.len() {
        lemma_ps_next(t, evs, b, e, q + 1);
        lemma_ps_next(t, evs, b, e, q);
        lemma_ps_mono(t, evs, b, e, q + 2, evs.len() as int);
    }
}

/// **A reference's frame pushed**: the replacement text's trace gives the new frame its content,
/// and the frame below reads on after the reference.
#[verifier::spinoff_prover]
pub proof fn lemma_h_push_ref(g: G, st: Seq<XF>, fr: Seq<Fr>, q: usize, x: XF, nf: Fr, d: nat, o: Seq<RawNode>)
    requires
        wbase(g, st, fr),
        hinv(g, st, fr, q as int),
        (q as int) < tev(g, fr.last().ti).len(),
        after_ok(g, fr.last(), tev(g, fr.last().ti)[q as int].end as int),
        nf.rf && nf.ti >= 1 && tv(g, nf.ti),
        tx(g, nf.ti) == crate::rtrefs::wrap(nf.r),
        nf.lo == 3 && nf.hi == tx(g, nf.ti).len() - 4 && nf.ke == tx(g, nf.ti).len(),
        content_l(ecf(g.ctx, g.fa, nf.f), elf(g.ctx, g.fa, nf.f, d))(nf.r, o),
    ensures
        hbeg(g, st.update(st.len() - 1, XF { q, ..st.last() }).push(x), fr.push(nf)),
{
    hide(after_ok);
    hide(content_has);
    hide(g_ok);
    hide(crate::element::tags_atts);
    hide(crate::element::tiles);
    hide(pruvo_xml_spec::tree::tag_attributes);
    hide(star_has);
    hide(wbase);
    lemma_top_x(g, st, fr);
    assert(item_end(g, fr.last(), XF { q, ..st.last() }, nf) == tev(g, fr.last().ti)[q as int].end);
    lemma_hf_push(g, st, fr, q, x, nf);
    assert(fr.push(nf).last() == nf);
    lemma_rt_elem(g.ctx, g.fa, nf.f, d, nf.r, o);
    let w = tx(g, nf.ti);
    crate::rtrefs::lemma_close_a();
    assert(w.subrange(w.len() - 4, w.len() as int) =~= crate::rtrefs::close_a());
    assert(g_ok(g)) by {
        reveal(wbase);
    }
    lemma_text(g, nf.ti);
    assert(content_ok(g, nf));
}

/// **The end of a replacement text**: the frame below reads on after the reference.
#[verifier::spinoff_prover]
pub proof fn lemma_h_pop_ref(g: G, st: Seq<XF>, fr: Seq<Fr>)
    requires
        wbase(g, st, fr),
        hframes(g, st, fr),
        fr.len() >= 2,
        fr.last().rf,
    ensures
        hmid(g, st.drop_last(), fr.drop_last(), st[st.len() - 2].q + 1),
{
    hide(after_ok);
    hide(g_ok);
    hide(crate::element::tags_atts);
    hide(crate::element::tiles);
    hide(pruvo_xml_spec::tree::tag_attributes);
    hide(star_has);
    hide(wbase);
    lemma_top_x(g, st, fr);
    lemma_hf_pop(g, st, fr);
    lemma_pop(g, st, fr);
    let lo = fr[fr.len() - 2];
    let xl = st[st.len() - 2];
    assert(g_ok(g)) by {
        reveal(wbase);
    }
    assert(fr_link(g, lo, xl, fr.last()));
    assert(fr_self(g, lo, xl));
    lemma_text(g, lo.ti);
    lemma_ps_next(tx(g, lo.ti), tev(g, lo.ti), tbeg(g, lo.ti), te(g, lo.ti), xl.q as int);
    assert(fr.drop_last().last() == lo);
    assert(fr.drop_last().len() >= 1);
}

// --- The document element ----------------------------------------------------------------------------

/// **The trace the walk follows**: the document element reads as an element node.
pub open spec fn tree_hyp(g: G) -> bool {
    exists|d: nat, x: RawNode| #[trigger] elf(g.ctx, g.fa, g.f0, d)(g.t.subrange(g.i0, g.e0), seq![x])
}

/// **The document element's first event under the trace**: an empty-element tag that is the
/// only event, with attributes; or a start tag whose element's content ends at `r`.
#[verifier::spinoff_prover]
pub proof fn lemma_root_ok(g: G) -> (r: int)
    requires
        g_ok(g),
        tree_hyp(g),
    ensures
        g.evs0[0].kind == Kind::STag || g.evs0[0].kind == Kind::EmptyTag,
        g.evs0[0].kind == Kind::EmptyTag ==> g.evs0.len() == 1 && exists|n: Seq<u32>, a: Seq<RawAttribute>|
            #[trigger] tag_attributes_l(g.ctx, g.fa, g.t.subrange(g.i0, g.e0), n, a),
        g.evs0[0].kind == Kind::STag ==> full_at(g.ctx, g.fa, g.f0, g.t, g.i0, g.evs0[0].end as int, r, g.e0),
{
    hide(content_has);
    hide(tag_attributes_l);
    hide(crate::element::tags_atts);
    hide(crate::element::tiles);
    hide(nodes_at_l);
    hide(pruvo_xml_spec::interp::treel::element_at_l);
    let (d, x) = choose|d: nat, x: RawNode| #[trigger] elf(g.ctx, g.fa, g.f0, d)(g.t.subrange(g.i0, g.e0), seq![x]);
    lemma_text(g, 0);
    let ev = g.evs0[0];
    assert(event_ok(g.t, ev) && ev.start == g.i0) by {
        reveal(crate::element::tiles);
    }
    lemma_ev_first(g.t, ev);
    let w = g.t.subrange(g.i0, g.e0);
    pruvo_xml_spec::interp::build::lemma_l_langs(g.ctx, g.fa, g.f0, d);
    assert(pruvo_xml_spec::element::p_element()(w));
    crate::document::lemma_element_head(w);
    assert(w[0] == g.t[g.i0] && w[1] == g.t[g.i0 + 1]);
    lemma_slash_no_name();
    assert(ev.kind == Kind::STag || ev.kind == Kind::EmptyTag);
    pruvo_xml_spec::interp::build::lemma_element_cases(g.ctx, g.fa, g.f0, d, g.t, g.i0, g.e0, x);
    if p_empty_elem_tag()(w) {
        if ev.kind == Kind::STag {
            assert(!p_empty_elem_tag()(g.t.subrange(g.i0, g.e0)));
        }
        assert(kind_lang(ev.kind) == p_empty_elem_tag());
        assert(ev.end == g.e0);
        assert(crate::element::tiles(g.t, g.evs0, g.i0, g.e0));
        lemma_last_ev(g.t, g.evs0, g.i0, g.e0, 0);
        0
    } else {
        let (m, e) = choose|m: int, e: int|
            #![trigger g.t.subrange(g.i0, m), g.t.subrange(e, g.e0)]
            g.i0 < m <= e < g.e0 && p_stag()(g.t.subrange(g.i0, m)) && p_etag()(g.t.subrange(e, g.e0)) && content_has(
                g.ctx,
                g.fa,
                g.f0,
                g.t,
                m,
                e,
            ) && exists|n: Seq<u32>, a: Seq<RawAttribute>| #[trigger] tag_attributes_l(g.ctx, g.fa, g.t.subrange(g.i0, m), n, a);
        if ev.kind == Kind::EmptyTag {
            assert(!p_stag()(g.t.subrange(g.i0, m)));
        }
        assert(kind_lang(ev.kind) == p_stag());
        assert(m == ev.end);
        e
    }
}

/// The document element's frame from the trace: its content from where its start tag ends.
pub proof fn lemma_h_root(g: G, st: Seq<XF>, b: Fr)
    requires
        g_ok(g),
        st.len() == 1,
        b.ti == 0 && !b.rf && b.f == g.f0 && b.ke == g.e0,
        full_at(g.ctx, g.fa, g.f0, g.t, g.i0, b.lo, b.hi, b.ke),
    ensures
        hbeg(g, st, seq![b]),
{
    hide(content_has);
    lemma_text(g, 0);
    let f = seq![b];
    assert(f[0] == b && f.last() == b);
    assert(content_ok(g, b));
}

} // verus!
