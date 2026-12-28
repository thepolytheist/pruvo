//! The references of a replacement text (decision 0018, step 5d, for expansion): whether the
//! replacement text of an entity is, in the context where it is read, [43] `content` or text that
//! [10] `AttValue` allows, and the references it holds there (`expansion::rt_refs`,
//! `rt_char_refs`). Content is decided by the element recognizer on the text wrapped in `<a>` and
//! `</a>` (`lemma_wrap`); the references are found by the scanning machine of
//! `interp::refscan`, run here with a cost and emitting spans.

use crate::element::{Event, Kind};
use crate::lex::value_body_c;
use crate::pframe::RtW;
#[cfg(verus_only)]
use crate::pframe::rtw_at;
#[cfg(verus_only)]
use pruvo_xml_spec::chardata::not_lt_amp;
#[cfg(verus_only)]
use pruvo_xml_spec::common::p_s;
#[cfg(verus_only)]
use pruvo_xml_spec::element::{
    element_with, p_content, p_element, p_empty_elem_tag, p_etag, p_stag,
};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{att_text_char, rt_char_refs, rt_refs};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::common::{value_char, value_piece};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::{lemma_empty_vs_stag, lemma_tags_det};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::element::lemma_element_fixpoint;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::{
    RefT, Sc, att_text, lemma_char_refs_scan, lemma_refs_scan, ret_state, ret_view, sc_ok, sc_view,
    scan, step,
};
use pruvo_xml_spec::interp::refscan::{RetX, ScX};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::{anything, lemma_det2, lemma_excl_use, starts};
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_grammar;
use vstd::prelude::*;

verus! {

// --- Content, wrapped in an element -----------------------------------------------------------------

/// `<a>`.
pub open spec fn open_a() -> Seq<u32> {
    seq![0x3Cu32, 0x61, 0x3E]
}

/// `</a>`.
pub open spec fn close_a() -> Seq<u32> {
    seq![0x3Cu32, 0x2F, 0x61, 0x3E]
}

/// `r` wrapped in `<a>` and `</a>`.
pub open spec fn wrap(r: Seq<u32>) -> Seq<u32> {
    open_a() + r + close_a()
}

/// `a` is a [5] `Name`.
proof fn lemma_name_a()
    ensures
        p_name_grammar()(seq![0x61u32]),
{
    pruvo_xml_spec::interp::names::lemma_name_grammar(seq![0x61u32]);
}

/// `<a>` is a [40] `STag`.
pub proof fn lemma_open_a()
    ensures
        p_stag()(open_a()),
{
    reveal_strlit("<");
    reveal_strlit(">");
    lemma_name_a();
    let w = open_a();
    let e = Seq::<u32>::empty();
    let rest = cat(star(cat(p_s(), pruvo_xml_spec::element::p_attribute())), cat(opt(p_s()), lit(str(">"))));
    assert(str("<") =~= seq![0x3Cu32]);
    assert(str(">") =~= seq![0x3Eu32]);
    assert(w.subrange(2, 3) =~= str(">"));
    assert(w.subrange(2, 2) =~= e);
    assert(cat(opt(p_s()), lit(str(">")))(w.subrange(2, 3))) by {
        assert(w.subrange(2, 3).subrange(0, 0) =~= e);
        assert(w.subrange(2, 3).subrange(0, 1) =~= str(">"));
    }
    assert(rest(w.subrange(2, 3))) by {
        assert(w.subrange(2, 3).subrange(0, 0) =~= e);
        assert(w.subrange(2, 3).subrange(0, 3 - 2) =~= w.subrange(2, 3));
    }
    assert(cat(p_name_grammar(), rest)(w.subrange(1, 3))) by {
        assert(w.subrange(1, 3).subrange(0, 1) =~= seq![0x61u32]);
        assert(w.subrange(1, 3).subrange(1, 2) =~= w.subrange(2, 3));
    }
    assert(w.subrange(0, 1) =~= str("<"));
    assert(w.subrange(1, 3) =~= w.subrange(1, w.len() as int));
}

/// `</a>` is a [42] `ETag`.
pub proof fn lemma_close_a()
    ensures
        p_etag()(close_a()),
{
    reveal_strlit("</");
    reveal_strlit(">");
    lemma_name_a();
    let w = close_a();
    let e = Seq::<u32>::empty();
    assert(str("</") =~= seq![0x3Cu32, 0x2F]);
    assert(str(">") =~= seq![0x3Eu32]);
    assert(cat(opt(p_s()), lit(str(">")))(w.subrange(3, 4))) by {
        assert(w.subrange(3, 4).subrange(0, 0) =~= e);
        assert(w.subrange(3, 4).subrange(0, 1) =~= str(">"));
    }
    assert(cat(p_name_grammar(), cat(opt(p_s()), lit(str(">"))))(w.subrange(2, 4))) by {
        assert(w.subrange(2, 4).subrange(0, 1) =~= seq![0x61u32]);
        assert(w.subrange(2, 4).subrange(1, 2) =~= w.subrange(3, 4));
    }
    assert(w.subrange(0, 2) =~= str("</"));
    assert(w.subrange(2, 4) =~= w.subrange(2, w.len() as int));
}

/// A string is [43] `content` exactly when it wrapped in `<a>` and `</a>` is a [39] `element`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_wrap(r: Seq<u32>)
    ensures
        p_element()(wrap(r)) == p_content()(r),
{
    let w = wrap(r);
    let n = w.len() as int;
    let m = r.len() as int;
    lemma_open_a();
    lemma_close_a();
    lemma_element_fixpoint(w);
    assert(w.subrange(0, 3) =~= open_a());
    assert(w.subrange(3, 3 + m) =~= r);
    assert(w.subrange(3 + m, n) =~= close_a());
    let body = cat(pruvo_xml_spec::element::content_with(p_element()), p_etag());
    if p_content()(r) {
        assert(body(w.subrange(3, n))) by {
            let u = w.subrange(3, n);
            assert(u.subrange(0, m) =~= r);
            assert(u.subrange(m, u.len() as int) =~= close_a());
        }
        assert(cat(p_stag(), body)(w)) by {
            assert(w.subrange(3, n) =~= w.subrange(3, w.len() as int));
        }
    }
    if p_element()(w) {
        assert(element_with(p_element())(w));
        assert(starts(anything(), w, 3)) by {
            assert(anything()(w.subrange(3, 3)));
        }
        if p_empty_elem_tag()(w) {
            lemma_empty_vs_stag(anything());
            assert(cat(p_stag(), anything())(w.subrange(0, n))) by {
                assert(w.subrange(0, n) =~= w);
                assert(w.subrange(0, n).subrange(0, 3) =~= open_a());
                assert(anything()(w.subrange(0, n).subrange(3, n)));
            }
            assert(w.subrange(0, n) =~= w);
            lemma_excl_use(p_empty_elem_tag(), cat(p_stag(), anything()), w, 0, n, n);
        }
        assert(cat(p_stag(), body)(w));
        assert(w.subrange(0, n) =~= w);
        let i = lemma_mid(p_stag(), body, w, 0, n);
        lemma_tags_det(anything());
        assert(starts(anything(), w, i)) by {
            assert(anything()(w.subrange(i, i)));
        }
        lemma_det2(p_stag(), p_stag(), anything(), w, 0, i, 3);
        let j = lemma_mid(pruvo_xml_spec::element::content_with(p_element()), p_etag(), w, 3, n);
        let et = w.subrange(j, n);
        pruvo_xml_spec::interp::build::lemma_etag_lt(et);
        if j < 3 + m {
            assert(et[3 + m - j] == w[3 + m]);
            assert(w[3 + m] == 0x3C);
        }
        if j > 3 + m {
            assert(et[0] == w[j]);
            assert(w[j] == close_a()[j - 3 - m]);
        }
        assert(j == 3 + m);
    }
}

// --- The scanning machine, emitting spans ----------------------------------------------------------

/// The references found, as spans of `s`: each `(att, a, e)` stands for `(att, s[a..e])`.
pub open spec fn spans_view(s: Seq<u32>, v: Seq<(bool, usize, usize)>) -> Seq<RefT> {
    v.map_values(|p: (bool, usize, usize)| (p.0, s.subrange(p.1 as int, p.2 as int)))
}

/// `v` is what `scan_p` returns for the document element `s` (from `Content`, character
/// references not read as references): the spans whose view is the scan's references, each within
/// `s`, at most one per character and no longer in all than `s`.
pub open spec fn el_spans(s: Seq<u32>, v: Seq<(bool, usize, usize)>) -> bool {
    &&& spans_view(s, v) == scan(false, sc_view(ScX::Content, s, 0), s).1
    &&& forall|k: int| 0 <= k < v.len() ==> (#[trigger] v[k]).1 <= v[k].2 <= s.len()
    &&& v.len() <= s.len()
    &&& 0 <= ssum(v) <= s.len()
}

/// The machine's state `q` at `i` in `s` is one `step_p` reads: its counts are small, and a
/// reference being read follows its `&`.
pub open spec fn sc_okp(q: ScX, s: Seq<u32>, i: int) -> bool {
    &&& sc_ok(q, i)
    &&& match q {
        ScX::Rf(_, start) => 1 <= start && s[start - 1] == 0x26,
        _ => true,
    }
}

/// The state a reference returns to.
fn ret_state_p(r: RetX) -> (q: ScX)
    ensures
        forall|s: Seq<u32>, i: int| sc_view(q, s, i) == ret_state(ret_view(r)),
        !(q is Rf),
{
    match r {
        RetX::Content => ScX::Content,
        RetX::Adq => ScX::Adq,
        RetX::Asq => ScX::Asq,
        RetX::Atx => ScX::Atx,
    }
}

/// One step of the machine at position `i` of `s`, as `interp::refscan::step`; a reference it
/// emits is a span of `s`. No loop: one step.
#[verifier::rlimit(40)]
fn step_p(q: ScX, s: &[u32], i: usize, cr: bool) -> (res: (ScX, Option<(bool, usize, usize)>))
    requires
        i < s@.len(),
        sc_okp(q, s@, i as int),
    ensures
        sc_okp(res.0, s@, i + 1),
        sc_view(res.0, s@, i + 1) == step(cr, sc_view(q, s@, i as int), s@[i as int]).0,
        step(cr, sc_view(q, s@, i as int), s@[i as int]).1 == match res.1 {
            Some(x) => seq![(x.0, s@.subrange(x.1 as int, x.2 as int))],
            None => Seq::<RefT>::empty(),
        },
        match res.1 {
            Some(x) => x.1 <= x.2 <= i + 1 && !(res.0 is Rf) && (q matches ScX::Rf(_, st) && x.1 + 1 >= st && x.2 - x.1 <= i
                + 2 - st) && (!cr ==> (q matches ScX::Rf(_, st) && x.1 == st && x.2 == i)),
            None => true,
        },
        res.0 matches ScX::Rf(_, st2) ==> (st2 == i + 1 || (q matches ScX::Rf(_, st) && st2 == st)),
{
    let c = s[i];
    match q {
        ScX::Content => (if c == 0x3C {
            ScX::Lt
        } else if c == 0x26 {
            proof {
                assert(s@.subrange(i + 1, i + 1) =~= Seq::<u32>::empty());
            }
            ScX::Rf(RetX::Content, i + 1)
        } else {
            ScX::Content
        }, None),
        ScX::Lt => (if c == 0x21 {
            ScX::Bang
        } else if c == 0x3F {
            ScX::Pi(0)
        } else if c == 0x2F {
            ScX::ETag
        } else {
            ScX::Tag
        }, None),
        ScX::Bang => (if c == 0x2D {
            ScX::BangDash
        } else if c == 0x5B {
            ScX::Cdo(0)
        } else {
            ScX::Content
        }, None),
        ScX::BangDash => (ScX::Com(0), None),
        ScX::Com(k) => (if c == 0x2D {
            ScX::Com(if k >= 2 {
                2
            } else {
                k + 1
            })
        } else if c == 0x3E && k >= 2 {
            ScX::Content
        } else {
            ScX::Com(0)
        }, None),
        ScX::Cdo(k) => (if k >= 5 {
            ScX::Cd(0)
        } else {
            ScX::Cdo(k + 1)
        }, None),
        ScX::Cd(k) => (if c == 0x5D {
            ScX::Cd(if k >= 2 {
                2
            } else {
                k + 1
            })
        } else if c == 0x3E && k >= 2 {
            ScX::Content
        } else {
            ScX::Cd(0)
        }, None),
        ScX::Pi(k) => (if c == 0x3F {
            ScX::Pi(1)
        } else if c == 0x3E && k >= 1 {
            ScX::Content
        } else {
            ScX::Pi(0)
        }, None),
        ScX::ETag => (if c == 0x3E {
            ScX::Content
        } else {
            ScX::ETag
        }, None),
        ScX::Tag => (if c == 0x22 {
            ScX::Adq
        } else if c == 0x27 {
            ScX::Asq
        } else if c == 0x3E {
            ScX::Content
        } else {
            ScX::Tag
        }, None),
        ScX::Adq => (if c == 0x22 {
            ScX::Tag
        } else if c == 0x26 {
            proof {
                assert(s@.subrange(i + 1, i + 1) =~= Seq::<u32>::empty());
            }
            ScX::Rf(RetX::Adq, i + 1)
        } else {
            ScX::Adq
        }, None),
        ScX::Asq => (if c == 0x27 {
            ScX::Tag
        } else if c == 0x26 {
            proof {
                assert(s@.subrange(i + 1, i + 1) =~= Seq::<u32>::empty());
            }
            ScX::Rf(RetX::Asq, i + 1)
        } else {
            ScX::Asq
        }, None),
        ScX::Atx => (if c == 0x26 {
            proof {
                assert(s@.subrange(i + 1, i + 1) =~= Seq::<u32>::empty());
            }
            ScX::Rf(RetX::Atx, i + 1)
        } else {
            ScX::Atx
        }, None),
        ScX::Rf(r, start) => {
            if c == 0x3B {
                let q2 = ret_state_p(r);
                let att = !matches!(r, RetX::Content);
                if i > start && (s[start] == 0x23) == cr {
                    proof {
                        assert(s@.subrange(start as int, i as int)[0] == s@[start as int]);
                        if cr {
                            assert(s@.subrange(start - 1, i + 1) =~= seq![0x26u32] + s@.subrange(start as int, i as int) + seq![
                                0x3Bu32,
                            ]);
                        }
                    }
                    if cr {
                        (q2, Some((false, start - 1, i + 1)))
                    } else {
                        (q2, Some((att, start, i)))
                    }
                } else {
                    proof {
                        if i > start {
                            assert(s@.subrange(start as int, i as int)[0] == s@[start as int]);
                        }
                    }
                    (q2, None)
                }
            } else {
                proof {
                    assert(s@.subrange(start as int, i as int).push(c) =~= s@.subrange(start as int, i + 1));
                }
                (ScX::Rf(r, start), None)
            }
        },
    }
}

/// The total length of the spans `v`.
pub open spec fn ssum(v: Seq<(bool, usize, usize)>) -> int
    decreases v.len(),
{
    if v.len() == 0 {
        0
    } else {
        ssum(v.drop_last()) + (v.last().2 - v.last().1)
    }
}

/// A character the state `q` stays in, emitting nothing: one that is not markup or a reference
/// there. Only the states of content, of tags and of attribute values have such characters.
pub open spec fn quiet(q: ScX, c: u32) -> bool {
    match q {
        ScX::Content => c != 0x3C && c != 0x26,
        ScX::ETag => c != 0x3E,
        ScX::Tag => c != 0x22 && c != 0x27 && c != 0x3E,
        ScX::Adq => c != 0x22 && c != 0x26,
        ScX::Asq => c != 0x27 && c != 0x26,
        ScX::Atx => c != 0x26,
        _ => false,
    }
}

/// Over a run of characters quiet in `q`, the scan stays in `q` and finds nothing.
proof fn lemma_quiet_run(cr: bool, q: ScX, s: Seq<u32>, i: int, r: Seq<u32>)
    requires
        forall|k: int| 0 <= k < r.len() ==> quiet(q, #[trigger] r[k]),
    ensures
        scan(cr, sc_view(q, s, i), r) == (sc_view(q, s, i), Seq::<RefT>::empty()),
    decreases r.len(),
{
    if r.len() > 0 {
        let p = r.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies quiet(q, #[trigger] p[k]) by {
            assert(p[k] == r[k]);
        }
        lemma_quiet_run(cr, q, s, i, p);
        assert(quiet(q, r[r.len() - 1]));
        assert(Seq::<RefT>::empty() + Seq::<RefT>::empty() =~= Seq::<RefT>::empty());
    }
}

/// The end of the run of characters of `s` from `i` that are quiet in `q` (`r.0`): no step of the
/// scan's state machine is taken over them. One step per character skipped (`r.1`).
fn skip_quiet(q: ScX, s: &[u32], i: usize) -> (r: (usize, Ghost<nat>))
    requires
        i <= s@.len(),
    ensures
        i <= r.0 <= s@.len(),
        forall|k: int| i <= k < r.0 ==> quiet(q, #[trigger] s@[k]),
        r.0 < s@.len() ==> !quiet(q, s@[r.0 as int]),
        r.1@ == r.0 - i,
{
    let mut j = i;
    match q {
        ScX::Content => {
            let (j0, Ghost(c)) = crate::bulk::skip_no_markup(s, i);
            return (j0, Ghost(c));
        },
        ScX::ETag => {
            while j < s.len() && s[j] != 0x3E
                invariant
                    q == ScX::ETag,
                    i <= j <= s@.len(),
                    forall|k: int| i <= k < j ==> quiet(q, #[trigger] s@[k]),
                decreases s@.len() - j,
            {
                j += 1;
            }
        },
        ScX::Tag => {
            while j < s.len() && s[j] != 0x22 && s[j] != 0x27 && s[j] != 0x3E
                invariant
                    q == ScX::Tag,
                    i <= j <= s@.len(),
                    forall|k: int| i <= k < j ==> quiet(q, #[trigger] s@[k]),
                decreases s@.len() - j,
            {
                j += 1;
            }
        },
        ScX::Adq => {
            while j < s.len() && s[j] != 0x22 && s[j] != 0x26
                invariant
                    q == ScX::Adq,
                    i <= j <= s@.len(),
                    forall|k: int| i <= k < j ==> quiet(q, #[trigger] s@[k]),
                decreases s@.len() - j,
            {
                j += 1;
            }
        },
        ScX::Asq => {
            while j < s.len() && s[j] != 0x27 && s[j] != 0x26
                invariant
                    q == ScX::Asq,
                    i <= j <= s@.len(),
                    forall|k: int| i <= k < j ==> quiet(q, #[trigger] s@[k]),
                decreases s@.len() - j,
            {
                j += 1;
            }
        },
        ScX::Atx => {
            while j < s.len() && s[j] != 0x26
                invariant
                    q == ScX::Atx,
                    i <= j <= s@.len(),
                    forall|k: int| i <= k < j ==> quiet(q, #[trigger] s@[k]),
                decreases s@.len() - j,
            {
                j += 1;
            }
        },
        _ => {},
    }
    (j, Ghost((j - i) as nat))
}

/// The character data among `evs`, the events of the text that `s` is from place `base` on, holds no
/// `&` and no `<` within `s`.
pub open spec fn cd_quiet(s: Seq<u32>, evs: Seq<Event>, base: int) -> bool {
    forall|q: int|
        0 <= q < evs.len() && (#[trigger] evs[q]).kind == Kind::CharData ==> evs[q].start <= evs[q].end && forall|k: int|
            0 <= k < s.len() && evs[q].start - base <= k < evs[q].end - base ==> quiet(ScX::Content, #[trigger] s[k])
}

/// The events of `t[i..j]` have quiet character data (`cd_quiet`): it is a run of `[^<&]`.
pub proof fn lemma_cd_quiet(t: Seq<u32>, evs: Seq<Event>, i: int, j: int)
    requires
        0 <= i <= j <= t.len(),
        crate::element::tiles(t, evs, i, j),
    ensures
        cd_quiet(t.subrange(i, j), evs, i),
        evs.len() <= j - i,
{
    let s = t.subrange(i, j);
    lemma_ev_places(t, evs, i, j, 0);
    assert forall|q: int| 0 <= q < evs.len() && (#[trigger] evs[q]).kind == Kind::CharData implies evs[q].start <= evs[q].end && forall|k: int|
        0 <= k < s.len() && evs[q].start - i <= k < evs[q].end - i ==> quiet(ScX::Content, #[trigger] s[k]) by {
        lemma_ev_places(t, evs, i, j, q);
        assert(crate::element::event_ok(t, evs[q]));
        assert forall|k: int| 0 <= k < s.len() && evs[q].start - i <= k < evs[q].end - i implies quiet(ScX::Content, #[trigger] s[k]) by {
            assert(s[k] == t[i + k]);
            assert(not_lt_amp()(t[i + k]));
        }
    }
}

/// The events of a wrapped text have quiet character data within the text, which starts after `<a>`.
#[verifier::spinoff_prover]
proof fn lemma_cd_quiet_wrap(r: Seq<u32>, evs: Seq<Event>)
    requires
        crate::element::tiles(wrap(r), evs, 0, wrap(r).len() as int),
    ensures
        cd_quiet(r, evs, 3),
        evs.len() <= r.len() + 7,
{
    let w = wrap(r);
    assert(w.len() == r.len() + 7);
    assert(w.subrange(0, w.len() as int) =~= w);
    lemma_cd_quiet(w, evs, 0, w.len() as int);
    assert forall|q: int| 0 <= q < evs.len() && (#[trigger] evs[q]).kind == Kind::CharData implies evs[q].start <= evs[q].end && forall|k: int|
        0 <= k < r.len() && evs[q].start - 3 <= k < evs[q].end - 3 ==> quiet(ScX::Content, #[trigger] r[k]) by {
        assert forall|k: int| 0 <= k < r.len() && evs[q].start - 3 <= k < evs[q].end - 3 implies quiet(ScX::Content, #[trigger] r[k]) by {
            assert(w[k + 3] == r[k]);
        }
    }
}

/// Event `q` starts at least `q` places after the first, and ends at least as many before the end
/// as there are events after it: each has a character.
pub proof fn lemma_ev_places(t: Seq<u32>, evs: Seq<Event>, i: int, j: int, q: int)
    requires
        crate::element::tiles(t, evs, i, j),
        0 <= q < evs.len() || q == 0,
    ensures
        q < evs.len() ==> i + q <= evs[q].start < evs[q].end <= j - (evs.len() - 1 - q),
        evs.len() <= j - i || evs.len() == 0,
{
    if evs.len() > 0 {
        lemma_ev_from(t, evs, i, j, q);
        lemma_ev_to(t, evs, i, j, q);
    }
}

proof fn lemma_ev_from(t: Seq<u32>, evs: Seq<Event>, i: int, j: int, q: int)
    requires
        crate::element::tiles(t, evs, i, j),
        0 <= q < evs.len(),
    ensures
        i + q <= evs[q].start < evs[q].end,
    decreases q,
{
    assert(crate::element::event_ok(t, evs[q]));
    if q > 0 {
        lemma_ev_from(t, evs, i, j, q - 1);
        assert(evs[q - 1].end == evs[q - 1 + 1].start);
    }
}

proof fn lemma_ev_to(t: Seq<u32>, evs: Seq<Event>, i: int, j: int, q: int)
    requires
        crate::element::tiles(t, evs, i, j),
        0 <= q < evs.len(),
    ensures
        evs[q].end <= j - (evs.len() - 1 - q),
    decreases evs.len() - q,
{
    if q < evs.len() - 1 {
        lemma_ev_to(t, evs, i, j, q + 1);
        assert(crate::element::event_ok(t, evs[q + 1]));
        assert(evs[q].end == evs[q + 1].start);
    }
}

/// The machine run over `s` from `q0` (`scan_ev`), with no events to read ahead by.
pub fn scan_p(s: &[u32], q0: ScX, cr: bool) -> (out: (Vec<(bool, usize, usize)>, Ghost<nat>))
    requires
        q0 is Content || q0 is Atx || q0 is Tag,
    ensures
        spans_view(s@, out.0@) == scan(cr, sc_view(q0, s@, 0), s@).1,
        forall|k: int| 0 <= k < out.0@.len() ==> (#[trigger] out.0@[k]).1 <= out.0@[k].2 <= s@.len(),
        out.0@.len() <= s@.len(),
        0 <= ssum(out.0@) <= s@.len(),
        !cr ==> ssum(out.0@) + out.0@.len() <= s@.len(),
        out.1@ <= 3 * s@.len() + 1,
{
    let _n = s.len();
    let (out, _chr, Ghost(c)) = scan_ev(s, q0, cr, &[], 0);
    (out, Ghost(c))
}

/// The machine that emits character references, run over the first `i` characters of `s` from `q0`,
/// is in `q`, and has emitted none unless `chr`.
#[verifier::opaque]
spec fn chr_ok(q0: Sc, s: Seq<u32>, i: int, q: Sc, chr: bool) -> bool {
    let r = scan(true, q0, s.subrange(0, i));
    r.0 == q && (!chr ==> r.1 == Seq::<RefT>::empty())
}

/// `chr_ok` over a run the machine stays in.
proof fn lemma_chr_run(q0: Sc, s: Seq<u32>, i: int, j: int, q: ScX, chr: bool)
    requires
        0 <= i <= j <= s.len(),
        chr_ok(q0, s, i, sc_view(q, s, i), chr),
        sc_view(q, s, j) == sc_view(q, s, i),
        forall|k: int| 0 <= k < j - i ==> quiet(q, #[trigger] s.subrange(i, j)[k]),
    ensures
        chr_ok(q0, s, j, sc_view(q, s, j), chr),
{
    reveal(chr_ok);
    let a = s.subrange(0, i);
    let r = s.subrange(i, j);
    lemma_quiet_run(true, q, s, i, r);
    pruvo_xml_spec::interp::refscan::lemma_scan_concat(true, q0, a, r);
    assert(a + r =~= s.subrange(0, j));
    assert(Seq::<RefT>::empty() + Seq::<RefT>::empty() =~= Seq::<RefT>::empty());
}

/// `chr_ok` over one step: both machines take the same one, and a reference that ends is emitted by
/// one of them.
proof fn lemma_chr_step(q0: Sc, s: Seq<u32>, i: int, q: Sc, chr: bool, chr2: bool)
    requires
        0 <= i < s.len(),
        chr_ok(q0, s, i, q, chr),
        chr ==> chr2,
        q is Rf && s[i] == 0x3B && step(false, q, s[i]).1 == Seq::<RefT>::empty() ==> chr2,
    ensures
        chr_ok(q0, s, i + 1, step(false, q, s[i]).0, chr2),
{
    reveal(chr_ok);
    let p = s.subrange(0, i + 1);
    assert(p.drop_last() =~= s.subrange(0, i));
    assert(p.last() == s[i]);
    assert(Seq::<RefT>::empty() + Seq::<RefT>::empty() =~= Seq::<RefT>::empty());
}

/// The machine run over `s` from `q0`: the references it emits, as spans. Per character, the
/// iteration and its step, and one more when a span is pushed; one per event of `evs`; and one.
///
/// `evs` are the events of the text that holds `s` from place `base` on, or none: in content, the
/// character data that starts where the machine is has no reference and is passed over unread.
///
/// Without `cr`, `out.1` says whether `s` may have a character reference, that is, whether a
/// reference ended that is not emitted.
pub fn scan_ev(s: &[u32], q0: ScX, cr: bool, evs: &[Event], base: usize) -> (out: (Vec<(bool, usize, usize)>, bool, Ghost<nat>))
    requires
        q0 is Content || q0 is Atx || q0 is Tag,
        cd_quiet(s@, evs@, base as int),
        base + s@.len() <= usize::MAX,
    ensures
        spans_view(s@, out.0@) == scan(cr, sc_view(q0, s@, 0), s@).1,
        forall|k: int| 0 <= k < out.0@.len() ==> (#[trigger] out.0@[k]).1 <= out.0@[k].2 <= s@.len(),
        out.0@.len() <= s@.len(),
        0 <= ssum(out.0@) <= s@.len(),
        !cr ==> ssum(out.0@) + out.0@.len() <= s@.len(),
        !cr && !out.1 ==> scan(true, sc_view(q0, s@, 0), s@).1 == Seq::<RefT>::empty(),
        out.2@ <= 3 * s@.len() + evs@.len() + 1,
{
    let mut q = q0;
    let mut c: usize = 0;
    let mut out: Vec<(bool, usize, usize)> = Vec::new();
    let mut i: usize = 0;
    let mut chr = false;
    let ghost mut cost: nat = 0;
    let ghost mut last: int = 0;
    proof {
        reveal(chr_ok);
        assert(s@.subrange(0, 0) =~= Seq::<u32>::empty());
        assert(spans_view(s@, out@) =~= Seq::<RefT>::empty());
    }
    while i < s.len()
        invariant
            q0 is Content || q0 is Atx || q0 is Tag,
            i <= s@.len(),
            sc_okp(q, s@, i as int),
            sc_view(q, s@, i as int) == scan(cr, sc_view(q0, s@, 0), s@.subrange(0, i as int)).0,
            spans_view(s@, out@) == scan(cr, sc_view(q0, s@, 0), s@.subrange(0, i as int)).1,
            forall|k: int| 0 <= k < out@.len() ==> (#[trigger] out@[k]).1 <= out@[k].2 <= i,
            out@.len() <= i,
            cd_quiet(s@, evs@, base as int),
            base + s@.len() <= usize::MAX,
            c <= evs@.len(),
            cost <= 3 * i + c,
            0 <= ssum(out@) <= last <= i,
            !cr ==> ssum(out@) + out@.len() <= last,
            q matches ScX::Rf(_, st) ==> st >= last + 1,
            !cr ==> chr_ok(sc_view(q0, s@, 0), s@, i as int, sc_view(q, s@, i as int), chr),
        ensures
            i == s@.len(),
            sc_view(q, s@, i as int) == scan(cr, sc_view(q0, s@, 0), s@.subrange(0, i as int)).0,
            spans_view(s@, out@) == scan(cr, sc_view(q0, s@, 0), s@.subrange(0, i as int)).1,
            out@.len() <= i,
            c <= evs@.len(),
            cost <= 3 * i + c,
            0 <= ssum(out@) <= i,
            !cr ==> ssum(out@) + out@.len() <= i,
            forall|k: int| 0 <= k < out@.len() ==> (#[trigger] out@[k]).1 <= out@[k].2 <= i,
            !cr ==> chr_ok(sc_view(q0, s@, 0), s@, i as int, sc_view(q, s@, i as int), chr),
        decreases s@.len() - i,
    {
        // A run the state stays in is skipped without a step of the state machine.
        let ghost c0 = c;
        let mut cd = false;
        if matches!(q, ScX::Content) {
            while c < evs.len() && evs[c].start < base + i
                invariant
                    c0 <= c <= evs@.len(),
                    i <= s@.len(),
                    base + s@.len() <= usize::MAX,
                decreases evs@.len() - c,
            {
                c += 1;
            }
            cd = c < evs.len() && evs[c].start == base + i && matches!(evs[c].kind, Kind::CharData) && evs[c].end <= base + s.len();
        }
        let (j, Ghost(cq)) = if cd {
            let e = evs[c].end - base;
            proof {
                assert(evs@[c as int].kind == Kind::CharData);
            }
            (e, Ghost(0nat))
        } else {
            skip_quiet(q, s, i)
        };
        proof {
            let a = s@.subrange(0, i as int);
            let r = s@.subrange(i as int, j as int);
            assert forall|k: int| 0 <= k < r.len() implies quiet(q, #[trigger] r[k]) by {
                assert(r[k] == s@[i + k]);
            }
            lemma_quiet_run(cr, q, s@, i as int, r);
            pruvo_xml_spec::interp::refscan::lemma_scan_concat(cr, sc_view(q0, s@, 0), a, r);
            assert(a + r =~= s@.subrange(0, j as int));
            if !(q is Content || q is ETag || q is Tag || q is Adq || q is Asq || q is Atx) {
                assert(j == i);
            }
            assert(sc_view(q, s@, j as int) == sc_view(q, s@, i as int));
            assert(Seq::<RefT>::empty() + Seq::<RefT>::empty() =~= Seq::<RefT>::empty());
            assert(spans_view(s@, out@) + Seq::<RefT>::empty() =~= spans_view(s@, out@));
            if !cr {
                lemma_chr_run(sc_view(q0, s@, 0), s@, i as int, j as int, q, chr);
            }
            cost = cost + cq + (c - c0) as nat;
        }
        i = j;
        if i == s.len() {
            break;
        }
        let ghost out0 = out@;
        let (q2, e) = step_p(q, s, i, cr);
        proof {
            let p = s@.subrange(0, i + 1);
            assert(p.drop_last() =~= s@.subrange(0, i as int));
            assert(p.last() == s@[i as int]);
        }
        let ghost chr0 = chr;
        if matches!(q, ScX::Rf(_, _)) && s[i] == 0x3B && e.is_none() {
            chr = true;
        }
        proof {
            if !cr {
                lemma_chr_step(sc_view(q0, s@, 0), s@, i as int, sc_view(q, s@, i as int), chr0, chr);
            }
        }
        if let Some(x) = e {
            out.push(x);
            proof {
                assert(spans_view(s@, out@) =~= spans_view(s@, out0) + seq![(x.0, s@.subrange(x.1 as int, x.2 as int))]);
                assert(out@.drop_last() =~= out0);
                cost = cost + 3;
                last = x.2 as int;
            }
        } else {
            proof {
                assert(spans_view(s@, out@) =~= spans_view(s@, out0) + Seq::<RefT>::empty());
                cost = cost + 2;
            }
        }
        q = q2;
        i += 1;
    }
    proof {
        reveal(chr_ok);
        assert(s@.subrange(0, s@.len() as int) =~= s@);
    }
    (out, chr, Ghost(cost + 1))
}

// --- The references of a replacement text -----------------------------------------------------------

/// `att_text` is the run of [10] `AttValue` pieces whose characters exclude a quote that is no
/// `Char`, U+0000: `lex::value_body_c` with `q == 0` decides it.
proof fn lemma_att_text_value()
    ensures
        forall|r: Seq<u32>| #[trigger] att_text()(r) == in_star(value_piece(false, value_char(false, 0)), r),
{
    assert(value_char(false, 0) =~= att_text_char());
    assert(value_piece(false, value_char(false, 0)) =~= alt(class(att_text_char()), pruvo_xml_spec::references::p_reference()));
}

/// `r` wrapped in `<a>` and `</a>`: two steps per character, a copy and its growth, and the seven
/// pushes of the tags and one more.
pub fn wrap_x(r: &[u32]) -> (w: (Vec<u32>, Ghost<nat>))
    ensures
        w.0@ == wrap(r@),
        w.1@ <= 2 * r@.len() + 8,
{
    let mut w: Vec<u32> = Vec::with_capacity(if r.len() <= usize::MAX - 7 {
        r.len() + 7
    } else {
        r.len()
    });
    w.push(0x3C);
    w.push(0x61);
    w.push(0x3E);
    crate::bulk::push_all(&mut w, r);
    w.push(0x3C);
    w.push(0x2F);
    w.push(0x61);
    w.push(0x3E);
    proof {
        assert(w@ =~= wrap(r@));
    }
    // A copy and its room per character, and the seven places of the tags.
    (w, Ghost(2 * r@.len() + 8))
}

/// References as spans: `(att, a, e)` for `(att, r[a..e])`.
pub type Spans = Vec<(bool, usize, usize)>;

/// The references of the replacement text `r` read in an attribute value (`in_att`) or in
/// content, as spans of `r`, when it is in that context's grammar: its entity references
/// (`rt_refs`), or with `cr` its character references (`rt_char_refs`). `x` is `r` wrapped and read
/// as an element, made once (`pframe::rt_one`), which decides `content` and passes over character
/// data. At most `10 * r.len() + 20` steps.
pub fn refs_of(in_att: bool, cr: bool, r: &[u32], x: &RtW) -> (res: (Option<Spans>, Ghost<nat>))
    requires
        rtw_at(*x, r@),
    ensures
        forall|ns: Seq<RefT>|
            #[trigger] rt_refs(in_att, r@, ns) == (!cr && res.0 is Some && spans_view(r@, res.0->Some_0@) == ns) || cr,
        forall|ns: Seq<RefT>|
            #[trigger] rt_char_refs(in_att, r@, ns) == (cr && res.0 is Some && spans_view(r@, res.0->Some_0@) == ns) || !cr,
        res.0 matches Some(v) ==> v@.len() <= r@.len() && ssum(v@) <= r@.len() && forall|k: int|
            0 <= k < v@.len() ==> (#[trigger] v@[k]).1 <= v@[k].2 <= r@.len(),
        res.1@ <= 10 * r@.len() + 20,
{
    proof {
        lemma_refs_scan();
        lemma_char_refs_scan();
    }
    if in_att {
        let (ok, Ghost(c0)) = value_body_c(r, false, 0);
        proof {
            lemma_att_text_value();
        }
        if !ok {
            return (None, Ghost(c0 + 1));
        }
        let (v, Ghost(c1)) = scan_p(r, ScX::Atx, cr);
        (Some(v), Ghost(c0 + c1 + 1))
    } else {
        proof {
            lemma_wrap(r@);
            assert(x.ok == p_content()(r@));
        }
        if !x.ok {
            return (None, Ghost(1));
        }
        let _w = x.w.len();
        proof {
            lemma_cd_quiet_wrap(r@, x.evs@);
        }
        let (v, _chr, Ghost(c2)) = scan_ev(r, ScX::Content, cr, x.evs.as_slice(), 3);
        (Some(v), Ghost(c2 + 1))
    }
}

} // verus!
