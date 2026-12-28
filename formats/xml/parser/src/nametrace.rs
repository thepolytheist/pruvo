//! The names trace of an element, from its events (decision 0018, step 6: the tree side of the
//! namespace name rules).
//!
//! `interp::treeitems` reduces a property of every start tag (or PI) of the tree to the own start
//! tags and PIs of the document element and of each replacement text it reaches in content, read
//! as a **names trace** (`treeitems::g_names`): the start tags and PIs whole, and the names of the
//! entity references in content, in document order. Here the skeleton's events give that trace:
//! `ev_seg` concatenates what each event contributes (`ev_item`), and `lemma_events_names` shows
//! it is a names trace of the element.
//!
//! The proof walks the events as the recognizer does (`element::at_depth`, which says how deep the
//! walk is), and keeps what is left to read as a traced grammar (`st`): inside `n` open elements,
//! the rest of the innermost content, its end tag, and so on out. Each event's contribution, put in
//! front of a trace of what is left after it, gives a trace of what was left before it (`lemma_*_in`).

#[cfg(verus_only)]
use crate::element::{Event, Kind};
#[cfg(verus_only)]
use crate::element::{
    at_depth, event_ok, item_kind, kind_lang, lemma_depth_start, lemma_depth_step,
    lemma_etag_starts, lemma_item_is, lemma_step_cd, lemma_step_element, lemma_step_etag,
    lemma_step_item, rem, tiles,
};
#[cfg(verus_only)]
use crate::lex::{longest_run, one_end};
#[cfg(verus_only)]
use crate::tags::tag_found;
#[cfg(verus_only)]
use crate::uniqueatt::next_n;
#[cfg(verus_only)]
use pruvo_xml_spec::cdata::p_cd_sect;
#[cfg(verus_only)]
use pruvo_xml_spec::chardata::{not_lt_amp, p_char_data};
#[cfg(verus_only)]
use pruvo_xml_spec::comment::p_comment;
#[cfg(verus_only)]
use pruvo_xml_spec::defaults::whole;
#[cfg(verus_only)]
use pruvo_xml_spec::element::{p_element, p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{nothing, ref_name, reference_t};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::tracerel::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treeitems::*;
#[cfg(verus_only)]
use pruvo_xml_spec::pi::p_pi;
#[cfg(verus_only)]
use pruvo_xml_spec::references::{p_char_ref, p_entity_ref, p_reference};
#[cfg(verus_only)]
use pruvo_xml_spec::traced::*;
use vstd::prelude::*;

verus! {

// --- What is left inside open elements, traced -----------------------------------------------------

/// The empty string, with the empty trace.
pub open spec fn emp() -> Traced<Seq<u32>> {
    |s: Seq<u32>, o: Seq<Seq<u32>>| s.len() == 0 && o.len() == 0
}

/// Optional character data.
pub open spec fn cdo() -> Traced<Seq<u32>> {
    t_opt(t_lang(p_char_data(), nothing()))
}

/// An end tag.
pub open spec fn etg() -> Traced<Seq<u32>> {
    t_lang(p_etag(), nothing())
}

/// An item of content with elements nested at most `dd` deep, then optional character data.
pub open spec fn icd(dd: nat) -> Traced<Seq<u32>> {
    t_cat(g_item(g_names(), g_at(g_names(), dd)), cdo())
}

/// Inside `n` open elements, at most `dm` deep in all: optional character data, the rest of the
/// innermost content, its end tag, and what is left one element further out.
pub open spec fn sb(dm: nat, n: nat) -> Traced<Seq<u32>>
    decreases n,
{
    if n == 0 {
        emp()
    } else {
        t_cat(cdo(), t_cat(t_star(icd((dm - n) as nat)), t_cat(etg(), sb(dm, (n - 1) as nat))))
    }
}

/// `sb` after character data: the rest starts with an item or the end tag.
pub open spec fn sa(dm: nat, n: nat) -> Traced<Seq<u32>> {
    if n == 0 {
        emp()
    } else {
        t_cat(t_star(icd((dm - n) as nat)), t_cat(etg(), sb(dm, (n - 1) as nat)))
    }
}

/// What is left, after character data (`!b`) or not.
pub open spec fn st(dm: nat, n: nat, b: bool) -> Traced<Seq<u32>> {
    if b {
        sb(dm, n)
    } else {
        sa(dm, n)
    }
}

// --- What an event contributes ---------------------------------------------------------------------

/// The items of the names trace an event contributes: a tag or a PI whole, the name of an entity
/// reference, nothing otherwise.
pub open spec fn ev_item(t: Seq<u32>, ev: Event) -> Seq<Seq<u32>> {
    match ev.kind {
        Kind::STag | Kind::EmptyTag | Kind::PI => seq![t.subrange(ev.start as int, ev.end as int)],
        Kind::Ref => if t[ev.start + 1] == 0x23 {
            Seq::empty()
        } else {
            seq![t.subrange(ev.start + 1, ev.end - 1)]
        },
        _ => Seq::empty(),
    }
}

/// What the events `evs[q0..q]` contribute.
pub open spec fn ev_seg(t: Seq<u32>, evs: Seq<Event>, q0: int, q: int) -> Seq<Seq<u32>>
    decreases q - q0,
{
    if q <= q0 {
        Seq::empty()
    } else {
        ev_seg(t, evs, q0, q - 1) + ev_item(t, evs[q - 1])
    }
}

// --- Building traces -----------------------------------------------------------------------------------

pub proof fn lemma_cat_in(a: Traced<Seq<u32>>, b: Traced<Seq<u32>>, s1: Seq<u32>, o1: Seq<Seq<u32>>, s2: Seq<u32>, o2: Seq<Seq<u32>>)
    requires
        a(s1, o1),
        b(s2, o2),
    ensures
        t_cat(a, b)(s1 + s2, o1 + o2),
{
    let s = s1 + s2;
    let o = o1 + o2;
    assert(s.subrange(0, s1.len() as int) =~= s1);
    assert(s.subrange(s1.len() as int, s.len() as int) =~= s2);
    assert(o.subrange(0, o1.len() as int) =~= o1);
    assert(o.subrange(o1.len() as int, o.len() as int) =~= o2);
}

pub proof fn lemma_star_in(a: Traced<Seq<u32>>, s1: Seq<u32>, o1: Seq<Seq<u32>>, s2: Seq<u32>, o2: Seq<Seq<u32>>)
    requires
        s1.len() >= 1,
        a(s1, o1),
        in_t_star(a, s2, o2),
    ensures
        in_t_star(a, s1 + s2, o1 + o2),
{
    let s = s1 + s2;
    let o = o1 + o2;
    assert(s.subrange(0, s1.len() as int) =~= s1);
    assert(s.subrange(s1.len() as int, s.len() as int) =~= s2);
    assert(o.subrange(0, o1.len() as int) =~= o1);
    assert(o.subrange(o1.len() as int, o.len() as int) =~= o2);
}

/// The parts of a trace of `t_cat(a, b)`.
pub proof fn lemma_cat_out(a: Traced<Seq<u32>>, b: Traced<Seq<u32>>, s: Seq<u32>, o: Seq<Seq<u32>>) -> (r: (int, int))
    requires
        t_cat(a, b)(s, o),
    ensures
        0 <= r.0 <= s.len(),
        0 <= r.1 <= o.len(),
        a(s.subrange(0, r.0), o.subrange(0, r.1)),
        b(s.subrange(r.0, s.len() as int), o.subrange(r.1, o.len() as int)),
        s == s.subrange(0, r.0) + s.subrange(r.0, s.len() as int),
        o == o.subrange(0, r.1) + o.subrange(r.1, o.len() as int),
{
    let (i, j) = choose|i: int, j: int|
        0 <= i <= s.len() && 0 <= j <= o.len() && a(s.subrange(0, i), o.subrange(0, j)) && b(
            s.subrange(i, s.len() as int),
            o.subrange(j, o.len() as int),
        );
    assert(s == s.subrange(0, i) + s.subrange(i, s.len() as int));
    assert(o == o.subrange(0, j) + o.subrange(j, o.len() as int));
    (i, j)
}

/// `sb` and `g_content` written out.
pub proof fn lemma_unfold(dm: nat, n: nat)
    requires
        n > 0,
    ensures
        sb(dm, n) == t_cat(cdo(), t_cat(t_star(icd((dm - n) as nat)), t_cat(etg(), sb(dm, (n - 1) as nat)))),
        g_content(g_names(), g_at(g_names(), (dm - n) as nat)) == t_cat(cdo(), t_star(icd((dm - n) as nat))),
{
}

// --- Steps ------------------------------------------------------------------------------------------------

/// `sb` from `sa`: no character data first.
pub proof fn lemma_ab(dm: nat, n: nat, s: Seq<u32>, o: Seq<Seq<u32>>)
    requires
        sa(dm, n)(s, o),
    ensures
        sb(dm, n)(s, o),
{
    if n > 0 {
        assert(cdo()(Seq::empty(), Seq::empty()));
        lemma_cat_in(cdo(), sa(dm, n), Seq::empty(), Seq::empty(), s, o);
        assert(Seq::<u32>::empty() + s =~= s);
        assert(Seq::<Seq<u32>>::empty() + o =~= o);
    }
}

/// Character data, then what is left after it.
pub proof fn lemma_cd_in(dm: nat, n: nat, s1: Seq<u32>, s2: Seq<u32>, o: Seq<Seq<u32>>)
    requires
        n > 0,
        p_char_data()(s1),
        sa(dm, n)(s2, o),
    ensures
        sb(dm, n)(s1 + s2, o),
{
    assert(nothing::<Seq<u32>>()(s1) =~= Seq::<Seq<u32>>::empty());
    assert(cdo()(s1, Seq::empty()));
    lemma_cat_in(cdo(), sa(dm, n), s1, Seq::empty(), s2, o);
    assert(Seq::<Seq<u32>>::empty() + o =~= o);
}

/// An item of content inside `n` open elements, then what is left after it.
#[verifier::rlimit(40)]
pub proof fn lemma_item_in(dm: nat, n: nat, s1: Seq<u32>, c: Seq<Seq<u32>>, s2: Seq<u32>, o: Seq<Seq<u32>>)
    requires
        n > 0,
        s1.len() >= 1,
        g_item(g_names(), g_at(g_names(), (dm - n) as nat))(s1, c),
        sb(dm, n)(s2, o),
    ensures
        sa(dm, n)(s1 + s2, c + o),
{
    let it = g_item(g_names(), g_at(g_names(), (dm - n) as nat));
    let ic = icd((dm - n) as nat);
    let rest = t_cat(etg(), sb(dm, (n - 1) as nat));
    let (i1, j1) = lemma_cat_out(cdo(), t_cat(t_star(ic), rest), s2, o);
    let a1 = s2.subrange(0, i1);
    let p1 = o.subrange(0, j1);
    let s3 = s2.subrange(i1, s2.len() as int);
    let o3 = o.subrange(j1, o.len() as int);
    let (i2, j2) = lemma_cat_out(t_star(ic), rest, s3, o3);
    let a2 = s3.subrange(0, i2);
    let p2 = o3.subrange(0, j2);
    let a3 = s3.subrange(i2, s3.len() as int);
    let p3 = o3.subrange(j2, o3.len() as int);
    lemma_cat_in(it, cdo(), s1, c, a1, p1);
    lemma_star_in(ic, s1 + a1, c + p1, a2, p2);
    lemma_cat_in(t_star(ic), rest, (s1 + a1) + a2, (c + p1) + p2, a3, p3);
    assert(((s1 + a1) + a2) + a3 =~= s1 + s2);
    assert(((c + p1) + p2) + p3 =~= c + o);
}

/// An end tag inside `n` open elements, then what is left one element further out.
pub proof fn lemma_etag_in(dm: nat, n: nat, s1: Seq<u32>, s2: Seq<u32>, o: Seq<Seq<u32>>)
    requires
        n > 0,
        p_etag()(s1),
        sb(dm, (n - 1) as nat)(s2, o),
    ensures
        sa(dm, n)(s1 + s2, o),
{
    let ic = icd((dm - n) as nat);
    assert(nothing::<Seq<u32>>()(s1) =~= Seq::<Seq<u32>>::empty());
    assert(etg()(s1, Seq::empty()));
    lemma_cat_in(etg(), sb(dm, (n - 1) as nat), s1, Seq::empty(), s2, o);
    assert(t_star(ic)(Seq::empty(), Seq::empty()));
    lemma_cat_in(t_star(ic), t_cat(etg(), sb(dm, (n - 1) as nat)), Seq::empty(), Seq::empty(), s1 + s2, Seq::empty() + o);
    assert(Seq::<u32>::empty() + (s1 + s2) =~= s1 + s2);
    assert(Seq::<Seq<u32>>::empty() + (Seq::<Seq<u32>>::empty() + o) =~= o);
}

/// The content and end tag of an element nested at most `dd + 1` deep, and what is left after it:
/// from what is left one element further in.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_close_out(dm: nat, n: nat, s2: Seq<u32>, o: Seq<Seq<u32>>) -> (r: (int, int))
    requires
        n > 0,
        sb(dm, n)(s2, o),
    ensures
        0 <= r.0 <= s2.len(),
        0 <= r.1 <= o.len(),
        t_cat(g_content(g_names(), g_at(g_names(), (dm - n) as nat)), etg())(s2.subrange(0, r.0), o.subrange(0, r.1)),
        sb(dm, (n - 1) as nat)(s2.subrange(r.0, s2.len() as int), o.subrange(r.1, o.len() as int)),
{
    hide(sb);
    hide(g_content);
    let ic = icd((dm - n) as nat);
    let ct = g_content(g_names(), g_at(g_names(), (dm - n) as nat));
    lemma_unfold(dm, n);
    let (i1, j1) = lemma_cat_out(cdo(), t_cat(t_star(ic), t_cat(etg(), sb(dm, (n - 1) as nat))), s2, o);
    let a1 = s2.subrange(0, i1);
    let p1 = o.subrange(0, j1);
    let s3 = s2.subrange(i1, s2.len() as int);
    let o3 = o.subrange(j1, o.len() as int);
    let (i2, j2) = lemma_cat_out(t_star(ic), t_cat(etg(), sb(dm, (n - 1) as nat)), s3, o3);
    let a2 = s3.subrange(0, i2);
    let p2 = o3.subrange(0, j2);
    let s4 = s3.subrange(i2, s3.len() as int);
    let o4 = o3.subrange(j2, o3.len() as int);
    let (i3, j3) = lemma_cat_out(etg(), sb(dm, (n - 1) as nat), s4, o4);
    let a3 = s4.subrange(0, i3);
    let p3 = o4.subrange(0, j3);
    lemma_cat_in(cdo(), t_star(ic), a1, p1, a2, p2);
    lemma_cat_in(ct, etg(), a1 + a2, p1 + p2, a3, p3);
    let e = i1 + i2 + i3;
    let f = j1 + j2 + j3;
    assert(s2.subrange(0, e) =~= (a1 + a2) + a3);
    assert(o.subrange(0, f) =~= (p1 + p2) + p3);
    assert(s2.subrange(e, s2.len() as int) =~= s4.subrange(i3, s4.len() as int));
    assert(o.subrange(f, o.len() as int) =~= o4.subrange(j3, o4.len() as int));
    (e, f)
}

/// A start tag inside `n` open elements, then what is left one element further in: its element is
/// an item.
#[verifier::rlimit(40)]
pub proof fn lemma_stag_in(dm: nat, n: nat, s1: Seq<u32>, s2: Seq<u32>, o: Seq<Seq<u32>>)
    requires
        n > 0,
        n < dm,
        p_stag()(s1),
        sb(dm, n + 1)(s2, o),
    ensures
        sa(dm, n)(s1 + s2, seq![s1] + o),
{
    let g = g_names();
    let dd = (dm - n - 1) as nat;
    let (e, f) = lemma_close_out(dm, n + 1, s2, o);
    assert((dm - (n + 1)) as nat == dd);
    let ct = g_content(g, g_at(g, dd));
    let b1 = s2.subrange(0, e);
    let q1 = o.subrange(0, f);
    let b2 = s2.subrange(e, s2.len() as int);
    let q2 = o.subrange(f, o.len() as int);
    assert(g.1 == t_lang(p_stag(), whole()));
    assert(t_lang(p_stag(), whole())(s1, seq![s1]));
    lemma_cat_in(g.1, t_cat(ct, etg()), s1, seq![s1], b1, q1);
    assert(etg() == t_lang(p_etag(), g.2));
    assert(g_with(g, g_at(g, dd))(s1 + b1, seq![s1] + q1));
    assert(g_at(g, (dm - n) as nat) == g_with(g, g_at(g, dd)));
    assert(g_item(g, g_at(g, (dm - n) as nat))(s1 + b1, seq![s1] + q1));
    lemma_item_in(dm, n, s1 + b1, seq![s1] + q1, b2, q2);
    assert((s1 + b1) + b2 =~= s1 + s2);
    assert((seq![s1] + q1) + q2 =~= seq![s1] + o);
}

/// The document element from its first tag, and what is left after it.
pub proof fn lemma_root_in(dm: nat, s1: Seq<u32>, empty: bool, s2: Seq<u32>, o: Seq<Seq<u32>>)
    requires
        dm > 0,
        empty ==> p_empty_elem_tag()(s1),
        !empty ==> p_stag()(s1),
        sb(dm, if empty { 0 } else { 1 })(s2, o),
    ensures
        g_at(g_names(), dm)(s1 + s2, seq![s1] + o),
{
    let g = g_names();
    let dd = (dm - 1) as nat;
    assert(g_at(g, dm) == g_with(g, g_at(g, dd)));
    if empty {
        assert(s1 + s2 =~= s1);
        assert(seq![s1] + o =~= seq![s1]);
        assert(g.0 == t_lang(p_empty_elem_tag(), whole()));
    } else {
        let (e, f) = lemma_close_out(dm, 1, s2, o);
        assert(sb(dm, 0)(s2.subrange(e, s2.len() as int), o.subrange(f, o.len() as int)));
        assert(s2.subrange(0, e) =~= s2);
        assert(o.subrange(0, f) =~= o);
        let ct = g_content(g, g_at(g, dd));
        assert(g.1 == t_lang(p_stag(), whole()));
        assert(t_lang(p_stag(), whole())(s1, seq![s1]));
        lemma_cat_in(g.1, t_cat(ct, etg()), s1, seq![s1], s2, o);
        assert(etg() == t_lang(p_etag(), g.2));
    }
}

/// After an event other than character data, what is left may start with character data.
pub open spec fn not_cd(ev: Event) -> bool {
    ev.kind != Kind::CharData
}

// --- Events ------------------------------------------------------------------------------------------------

/// A reference's second character tells a character reference from an entity reference.
pub proof fn lemma_ref_kind(s: Seq<u32>)
    requires
        p_reference()(s),
    ensures
        s.len() >= 3,
        s[1] == 0x23 ==> p_char_ref()(s),
        s[1] != 0x23 ==> p_entity_ref()(s),
{
    reveal_strlit("&#");
    reveal_strlit("&#x");
    reveal_strlit(";");
    reveal_strlit("&");
    pruvo_xml_spec::interp::references::lemma_reference_shape(s);
    if p_char_ref()(s) {
        pruvo_xml_spec::interp::grammar::lemma_delimited(str("&#"), plus(class(pruvo_xml_spec::prolog::digit())), str(";"), s);
        pruvo_xml_spec::interp::grammar::lemma_delimited(str("&#x"), plus(class(pruvo_xml_spec::references::hex_digit())), str(";"), s);
        assert(s[1] == 0x23) by {
            if s.len() >= 3 && s.subrange(0, 3) == str("&#x") {
                assert(s.subrange(0, 3)[1] == s[1]);
            } else {
                assert(s.subrange(0, 2)[1] == s[1]);
            }
        }
    }
    if p_entity_ref()(s) {
        lemma_ref_item(s);
        assert(ref_name(s)[0] == s[1]);
        assert(!pruvo_xml_spec::names::name_start_char()(0x23));
    }
}

/// The trace an item event reads in content, as an item of a names trace.
pub proof fn lemma_leaf_item(dm: nat, n: nat, t: Seq<u32>, ev: Event)
    requires
        event_ok(t, ev),
        n < dm,
        ev.kind == Kind::Ref || ev.kind == Kind::PI || ev.kind == Kind::Comment || ev.kind == Kind::CData || ev.kind == Kind::EmptyTag,
    ensures
        g_item(g_names(), g_at(g_names(), (dm - n) as nat))(t.subrange(ev.start as int, ev.end as int), ev_item(t, ev)),
{
    let g = g_names();
    let s1 = t.subrange(ev.start as int, ev.end as int);
    let c = ev_item(t, ev);
    let el = g_at(g, (dm - n) as nat);
    match ev.kind {
        Kind::Ref => {
            lemma_ref_kind(s1);
            assert(s1[1] == t[ev.start + 1]);
            if s1[1] == 0x23 {
                assert(c =~= nothing::<Seq<u32>>()(s1));
            } else {
                assert(ref_name(s1) =~= t.subrange(ev.start + 1, ev.end - 1));
                assert(g.5(s1, c));
            }
            assert(reference_t(g.4, g.5)(s1, c));
        },
        Kind::PI => {
            assert(t_lang(p_pi(), g.3)(s1, c));
        },
        Kind::Comment => {
            assert(c =~= nothing::<Seq<u32>>()(s1));
        },
        Kind::CData => {
            assert(c =~= nothing::<Seq<u32>>()(s1));
        },
        _ => {
            assert(el == g_with(g, g_at(g, (dm - n - 1) as nat)));
            assert(g.0(s1, c));
        },
    }
}

/// What is left after an event, with what the event contributes in front, gives what was left
/// before it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_ev_trace(dm: nat, n: nat, b: bool, t: Seq<u32>, ev: Event)
    requires
        event_ok(t, ev),
        0 < n < dm,
        !b ==> ev.kind != Kind::CharData,
        ev.kind == Kind::CharData ==> p_char_data()(t.subrange(ev.start as int, ev.end as int)),
    ensures
        forall|e: int, o: Seq<Seq<u32>>|
            ev.end <= e <= t.len() && #[trigger] st(dm, next_n(ev, n), not_cd(ev))(t.subrange(ev.end as int, e), o) ==> st(
                dm,
                n,
                b,
            )(t.subrange(ev.start as int, e), ev_item(t, ev) + o),
{
    let k = ev.start as int;
    let p = ev.end as int;
    let s1 = t.subrange(k, p);
    let c = ev_item(t, ev);
    assert forall|e: int, o: Seq<Seq<u32>>|
        p <= e <= t.len() && #[trigger] st(dm, next_n(ev, n), not_cd(ev))(t.subrange(p, e), o) implies st(dm, n, b)(
        t.subrange(k, e),
        c + o,
    ) by {
        let s2 = t.subrange(p, e);
        assert(t.subrange(k, e) =~= s1 + s2);
        match ev.kind {
            Kind::CharData => {
                assert(c =~= Seq::<Seq<u32>>::empty());
                assert(c + o =~= o);
                lemma_cd_in(dm, n, s1, s2, o);
            },
            Kind::ETag => {
                assert(c =~= Seq::<Seq<u32>>::empty());
                assert(c + o =~= o);
                lemma_etag_in(dm, n, s1, s2, o);
                if b {
                    lemma_ab(dm, n, s1 + s2, o);
                }
            },
            Kind::STag => {
                lemma_stag_in(dm, n, s1, s2, o);
                if b {
                    lemma_ab(dm, n, s1 + s2, c + o);
                }
            },
            _ => {
                lemma_leaf_item(dm, n, t, ev);
                lemma_item_in(dm, n, s1, c, s2, o);
                if b {
                    lemma_ab(dm, n, s1 + s2, c + o);
                }
            },
        }
    }
}

/// How deep the walk is, after an event.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_ev_depth(t: Seq<u32>, i: int, ev: Event, n: nat)
    requires
        event_ok(t, ev),
        0 <= i <= ev.start,
        n > 0,
        at_depth(t, i, ev.start as int, n),
    ensures
        at_depth(t, i, ev.end as int, next_n(ev, n)),
{
    let k = ev.start as int;
    let p = ev.end as int;
    let s1 = t.subrange(k, p);
    pruvo_xml_spec::interp::content::lemma_item_starts(s1);
    assert(s1[0] == t[k]);
    if s1.len() >= 2 {
        assert(s1[1] == t[k + 1]);
    }
    if s1.len() >= 3 {
        assert(s1[2] == t[k + 2]);
    }
    match ev.kind {
        Kind::CharData => {
            lemma_step_cd(t, k, p, n);
        },
        Kind::ETag => {
            lemma_etag_starts(s1);
            lemma_step_etag(t, k, n, Some(ev.end));
        },
        Kind::STag | Kind::EmptyTag => {
            lemma_tag_starts(s1);
            assert(tag_found(t, k, Some((ev.end, ev.kind == Kind::EmptyTag))));
            lemma_step_element(t, k, n, Some((ev.end, ev.kind == Kind::EmptyTag)));
        },
        Kind::Ref => {
            lemma_item_is(t, k, 0);
            lemma_step_item(t, k, n, item_kind(0), Some(ev.end));
        },
        Kind::Comment => {
            lemma_item_is(t, k, 1);
            lemma_step_item(t, k, n, item_kind(1), Some(ev.end));
        },
        Kind::CData => {
            lemma_item_is(t, k, 2);
            lemma_step_item(t, k, n, item_kind(2), Some(ev.end));
        },
        Kind::PI => {
            lemma_item_is(t, k, 3);
            lemma_step_item(t, k, n, item_kind(3), Some(ev.end));
        },
    }
    lemma_depth_step(t, i, k, n, p, next_n(ev, n));
}

// --- The walk ---------------------------------------------------------------------------------------------

/// From `k`, in state `b` inside `n` open elements, with `acc` read since `g0`: every trace `o` of
/// what is left up to `e` gives the trace `acc + o` of `gl` from `g0` to `e`.
pub open spec fn winv(t: Seq<u32>, g0: int, gl: Traced<Seq<u32>>, dm: nat, k: int, b: bool, n: nat, acc: Seq<Seq<u32>>) -> bool {
    forall|e: int, o: Seq<Seq<u32>>| k <= e <= t.len() && #[trigger] st(dm, n, b)(t.subrange(k, e), o) ==> gl(t.subrange(g0, e), acc + o)
}

/// One step of the walk: what is left after `p` gives what was left at `k`.
pub proof fn lemma_wstep(
    t: Seq<u32>,
    g0: int,
    gl: Traced<Seq<u32>>,
    dm: nat,
    k: int,
    b: bool,
    n: nat,
    acc: Seq<Seq<u32>>,
    p: int,
    b2: bool,
    n2: nat,
    c: Seq<Seq<u32>>,
)
    requires
        winv(t, g0, gl, dm, k, b, n, acc),
        k <= p,
        forall|e: int, o: Seq<Seq<u32>>| p <= e <= t.len() && #[trigger] st(dm, n2, b2)(t.subrange(p, e), o) ==> st(dm, n, b)(t.subrange(k, e), c + o),
    ensures
        winv(t, g0, gl, dm, p, b2, n2, acc + c),
{
    assert forall|e: int, o: Seq<Seq<u32>>| p <= e <= t.len() && #[trigger] st(dm, n2, b2)(t.subrange(p, e), o) implies gl(
        t.subrange(g0, e),
        (acc + c) + o,
    ) by {
        assert(st(dm, n, b)(t.subrange(k, e), c + o));
        assert((acc + c) + o =~= acc + (c + o));
    }
}

/// The walk over `evs[q..]`, from the state after `evs[q - 1]`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_walk(t: Seq<u32>, i: int, j: int, evs: Seq<Event>, g0: int, gl: Traced<Seq<u32>>, q0: int, q: int, b: bool, n: nat)
    requires
        0 <= i <= j <= t.len(),
        tiles(t, evs, i, j),
        p_element()(t.subrange(i, j)),
        0 <= q0 <= q,
        1 <= q <= evs.len(),
        n <= q,
        at_depth(t, i, evs[q - 1].end as int, n),
        winv(t, g0, gl, (evs.len() + 1) as nat, evs[q - 1].end as int, b, n, ev_seg(t, evs, q0, q)),
        !b ==> evs[q - 1].kind == Kind::CharData,
        g0 <= evs[q - 1].end,
    ensures
        gl(t.subrange(g0, j), ev_seg(t, evs, q0, evs.len() as int)),
    decreases evs.len() - q,
{
    hide(winv);
    hide(st);
    hide(tiles);
    let dm = (evs.len() + 1) as nat;
    let acc = ev_seg(t, evs, q0, q);
    crate::typematch::lemma_ev_at(t, evs, i, j, q - 1);
    let k = evs[q - 1].end as int;
    if q == evs.len() {
        assert(k == j);
        assert(i <= j);
        assert(p_element()(t.subrange(i, j)));
        assert(rem(n)(t.subrange(k, j)));
        if n > 0 {
            crate::element::lemma_rem_nonempty(n, t.subrange(k, j));
        }
        reveal(st);
        reveal(winv);
        assert(st(dm, n, b)(t.subrange(k, j), Seq::empty()));
        assert(acc + Seq::<Seq<u32>>::empty() =~= acc);
    } else {
        crate::typematch::lemma_ev_at(t, evs, i, j, q);
        let ev = evs[q];
        let p = ev.end as int;
        assert(ev.start == k);
        if n == 0 {
            assert(rem(0)(t.subrange(k, j)));
            assert(false);
        }
        crate::element::lemma_content_facts();
        if ev.kind == Kind::CharData {
            let s1 = t.subrange(k, p);
            assert(p_char_data()(s1));
            assert(not_lt_amp()(s1[0]));
            assert(s1[0] == t[k]);
            if !b {
                assert(longest_run(not_lt_amp(), t, evs[q - 1].start as int, k));
            }
        }
        lemma_ev_depth(t, i, ev, n);
        lemma_ev_trace(dm, n, b, t, ev);
        let b2 = not_cd(ev);
        let n2 = next_n(ev, n);
        let c = ev_item(t, ev);
        assert(ev_seg(t, evs, q0, q + 1) == acc + c);
        lemma_wstep(t, g0, gl, dm, k, b, n, acc, p, b2, n2, c);
        lemma_walk(t, i, j, evs, g0, gl, q0, q + 1, b2, n2);
    }
}

/// **The events of an element give a names trace of it**: what they contribute, in order.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_events_names(t: Seq<u32>, i: int, j: int, evs: Seq<Event>)
    requires
        0 <= i <= j <= t.len(),
        tiles(t, evs, i, j),
        p_element()(t.subrange(i, j)),
    ensures
        g_at(g_names(), (evs.len() + 1) as nat)(t.subrange(i, j), ev_seg(t, evs, 0, evs.len() as int)),
{
    hide(at_depth);
    hide(tiles);
    hide(event_ok);
    let dm = (evs.len() + 1) as nat;
    let gl = g_at(g_names(), dm);
    crate::document::lemma_element_head(t.subrange(i, j));
    crate::typematch::lemma_tiles_nonempty(t, evs, i, j);
    crate::typematch::lemma_ev_at(t, evs, i, j, 0);
    let e0 = evs[0];
    crate::typematch::lemma_first_tag(t, e0, j);
    reveal(event_ok);
    let p = e0.end as int;
    let empty = e0.kind == Kind::EmptyTag;
    let n0: nat = if empty { 0 } else { 1 };
    let s1 = t.subrange(i, p);
    assert(tag_found(t, i, Some((e0.end, empty))));
    lemma_depth_start(t, i, Some((e0.end, empty)));
    reveal_with_fuel(ev_seg, 2);
    assert(ev_seg(t, evs, 0, 0) =~= Seq::<Seq<u32>>::empty());
    assert(ev_item(t, e0) == seq![s1]);
    assert(ev_seg(t, evs, 0, 1) =~= seq![s1]);
    assert forall|e: int, o: Seq<Seq<u32>>| p <= e <= t.len() && #[trigger] st(dm, n0, true)(t.subrange(p, e), o) implies gl(
        t.subrange(i, e),
        seq![s1] + o,
    ) by {
        lemma_root_in(dm, s1, empty, t.subrange(p, e), o);
        assert(s1 + t.subrange(p, e) =~= t.subrange(i, e));
    }
    lemma_walk(t, i, j, evs, i, gl, 0, 1, true, n0);
}

// --- A replacement text, wrapped ----------------------------------------------------------------------------

/// An end tag that ends where `</a>` does is `</a>`: a `<` inside it is not allowed.
pub proof fn lemma_etag_suffix(w: Seq<u32>, m: int)
    requires
        w.len() >= 4,
        w.subrange(w.len() - 4, w.len() as int) == crate::rtrefs::close_a(),
        0 <= m <= w.len(),
        p_etag()(w.subrange(m, w.len() as int)),
    ensures
        m == w.len() - 4,
{
    use pruvo_xml_spec::common::{p_s, space};
    reveal_strlit("</");
    reveal_strlit(">");
    assert(str("</") =~= seq![0x3Cu32, 0x2F]);
    assert(str(">") =~= seq![0x3Eu32]);
    let s = w.subrange(m, w.len() as int);
    let n = s.len() as int;
    let l = w.len() as int;
    let rest2 = cat(opt(p_s()), lit(str(">")));
    let rest1 = cat(pruvo_xml_spec::names::p_name_grammar(), rest2);
    assert(s.subrange(0, n) =~= s);
    crate::seq::lemma_cat_lit(str("</"), rest1, s, 0, n);
    let q = pruvo_xml_spec::interp::entities::lemma_mid(pruvo_xml_spec::names::p_name_grammar(), rest2, s, 2, n);
    let q2 = pruvo_xml_spec::interp::entities::lemma_mid(opt(p_s()), lit(str(">")), s, q, n);
    assert(q2 == n - 1);
    let nm = s.subrange(2, q);
    pruvo_xml_spec::interp::names::lemma_name_grammar(nm);
    assert(q > 2);
    assert(w.subrange(l - 4, l)[0] == w[l - 4]);
    assert(w[l - 4] == 0x3C);
    if m < l - 4 {
        let idx = l - 4 - m;
        assert(s[idx] == w[l - 4]);
        assert(s.subrange(0, 2)[1] == s[1]);
        if idx >= 2 {
            if idx < q {
                assert(nm[idx - 2] == s[idx]);
                assert(!pruvo_xml_spec::names::name_char()(0x3C)) by {
                    reveal(pruvo_xml_spec::names::p_name_char);
                }
            } else if idx < n - 1 {
                if q < q2 {
                    pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), s.subrange(q, q2));
                    assert(s.subrange(q, q2)[idx - q] == s[idx]);
                }
            } else {
                assert(s.subrange(n - 1, n)[0] == s[n - 1]);
            }
        }
    }
}

/// **A replacement text's names trace, from the events of it wrapped in `<a>` and `</a>`**: what
/// the events after the first contribute.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_rt_names(r: Seq<u32>, evs: Seq<Event>)
    requires
        tiles(crate::rtrefs::wrap(r), evs, 0, crate::rtrefs::wrap(r).len() as int),
        p_element()(crate::rtrefs::wrap(r)),
    ensures
        evs.len() >= 1,
        g_content(g_names(), g_at(g_names(), evs.len() as nat))(r, ev_seg(crate::rtrefs::wrap(r), evs, 1, evs.len() as int)),
{
    let w = crate::rtrefs::wrap(r);
    let len = w.len() as int;
    let dm = (evs.len() + 1) as nat;
    assert(w.subrange(0, len) =~= w);
    crate::typematch::lemma_tiles_nonempty(w, evs, 0, len);
    crate::typematch::lemma_ev_at(w, evs, 0, len, 0);
    let e0 = evs[0];
    crate::typematch::lemma_first_tag(w, e0, len);
    crate::typematch::lemma_event_tag(w, e0);
    crate::rtrefs::lemma_open_a();
    assert(w.subrange(0, 3) =~= crate::rtrefs::open_a());
    // The first event is `<a>`.
    assert(e0.kind == Kind::STag && e0.end == 3) by {
        if e0.kind == Kind::EmptyTag {
            assert(!p_stag()(w.subrange(0, 3)));
        }
        assert(p_stag()(w.subrange(0, e0.end as int)));
    }
    assert(tag_found(w, 0, Some((3usize, false))));
    lemma_depth_start(w, 0, Some((3usize, false)));
    let gl = sb(dm, 1);
    reveal_with_fuel(ev_seg, 2);
    assert(ev_seg(w, evs, 1, 1) =~= Seq::<Seq<u32>>::empty());
    assert forall|e: int, o: Seq<Seq<u32>>| 3 <= e <= w.len() && #[trigger] st(dm, 1, true)(w.subrange(3, e), o) implies gl(
        w.subrange(3, e),
        Seq::<Seq<u32>>::empty() + o,
    ) by {
        assert(Seq::<Seq<u32>>::empty() + o =~= o);
    }
    lemma_walk(w, 0, len, evs, 3, gl, 1, 1, true, 1);
    let u = ev_seg(w, evs, 1, evs.len() as int);
    let s3 = w.subrange(3, len);
    let (e, f) = lemma_close_out(dm, 1, s3, u);
    assert(sb(dm, 0)(s3.subrange(e, s3.len() as int), u.subrange(f, u.len() as int)));
    assert(s3.subrange(0, e) =~= s3);
    assert(u.subrange(0, f) =~= u);
    let ct = g_content(g_names(), g_at(g_names(), (dm - 1) as nat));
    let (m, fm) = lemma_cat_out(ct, etg(), s3, u);
    assert(w.subrange(3 + m, len) =~= s3.subrange(m, s3.len() as int));
    assert(w.subrange(len - 4, len) =~= crate::rtrefs::close_a());
    lemma_etag_suffix(w, 3 + m);
    assert(s3.subrange(0, m) =~= r);
    assert(u.subrange(fm, u.len() as int).len() == 0);
    assert(u.subrange(0, fm) =~= u);
}

} // verus!
