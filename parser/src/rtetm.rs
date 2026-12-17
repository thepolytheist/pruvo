//! WFC Element Type Match in the replacement texts read in content (`tree::entities_element_type_match`,
//! ledger 0042): one replacement text is `content` whose elements match the constraint
//! (`typematch::cm`) exactly when it, wrapped in `<a>` and `</a>`, is an element of the constraint,
//! which `typematch::type_match` reads off the wrapped text's events.

#[cfg(verus_only)]
use crate::element::Event;
#[cfg(verus_only)]
use crate::element::event_ok;
use crate::element::rec_element;
use crate::rtrefs::wrap_x;
#[cfg(verus_only)]
use crate::rtrefs::{close_a, open_a, wrap};
use crate::skeleton::Body;
use crate::typematch::type_match;
#[cfg(verus_only)]
use crate::typematch::{cm, etm, remm};
#[cfg(verus_only)]
use pruvo_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_spec::element::{etag_named, p_element};
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_spec::interp::grammar::lemma_plus_class;
use vstd::prelude::*;

verus! {

// --- The end tag `</a>` ------------------------------------------------------------------------------

/// The name `a`.
pub open spec fn name_a() -> Seq<u32> {
    seq![0x61u32]
}

/// An end tag named `a` is `</a`, white space, then `>`.
pub proof fn lemma_et_a(s: Seq<u32>)
    requires
        etag_named(name_a())(s),
    ensures
        s.len() >= 4,
        s[0] == 0x3C && s[1] == 0x2F && s[2] == 0x61,
        s[s.len() - 1] == 0x3E,
        forall|k: int| 3 <= k < s.len() - 1 ==> space()(#[trigger] s[k]),
{
    reveal_strlit("</");
    reveal_strlit(">");
    assert(str("</") =~= seq![0x3Cu32, 0x2F]);
    assert(str(">") =~= seq![0x3Eu32]);
    let n = s.len() as int;
    let rest2 = cat(opt(p_s()), lit(str(">")));
    let rest1 = cat(lit(name_a()), rest2);
    assert(s.subrange(0, n) =~= s);
    crate::seq::lemma_cat_lit(str("</"), rest1, s, 0, n);
    assert(s.subrange(0, 2)[0] == s[0] && s.subrange(0, 2)[1] == s[1]);
    crate::seq::lemma_cat_lit(name_a(), rest2, s, 2, n);
    assert(s.subrange(2, 3)[0] == s[2]);
    let q = lemma_mid(opt(p_s()), lit(str(">")), s, 3, n);
    assert(s.subrange(q, n) == str(">"));
    assert(q == n - 1);
    assert(s.subrange(q, n)[0] == s[n - 1]);
    let x = s.subrange(3, q);
    if x.len() > 0 {
        lemma_plus_class(space(), x);
        assert forall|k: int| 3 <= k < n - 1 implies space()(#[trigger] s[k]) by {
            assert(x[k - 3] == s[k]);
        }
    }
}

/// `</a>` is an end tag named `a`.
pub proof fn lemma_close_named()
    ensures
        etag_named(name_a())(close_a()),
{
    reveal_strlit("</");
    reveal_strlit(">");
    assert(str("</") =~= seq![0x3Cu32, 0x2F]);
    assert(str(">") =~= seq![0x3Eu32]);
    let c = close_a();
    let e = Seq::<u32>::empty();
    let rest2 = cat(opt(p_s()), lit(str(">")));
    let rest1 = cat(lit(name_a()), rest2);
    assert(rest2(c.subrange(3, 4))) by {
        assert(c.subrange(3, 4).subrange(0, 0) =~= e);
        assert(c.subrange(3, 4).subrange(0, 1) =~= str(">"));
    }
    crate::seq::lemma_cat_lit(name_a(), rest2, c, 2, 4);
    assert(c.subrange(2, 3) =~= name_a());
    crate::seq::lemma_cat_lit(str("</"), rest1, c, 0, 4);
    assert(c.subrange(0, 2) =~= str("</"));
    assert(c.subrange(0, 4) =~= c);
}

/// What is left inside `<a>`, read on `r` and `</a>`: exactly `r` in `cm`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cm_close(r: Seq<u32>)
    ensures
        remm(seq![name_a()])(r + close_a()) == cm()(r),
{
    let a = name_a();
    let et = etag_named(a);
    let r0 = remm(Seq::<Seq<u32>>::empty());
    crate::typematch::lemma_remm_push(Seq::<Seq<u32>>::empty(), a);
    assert(Seq::<Seq<u32>>::empty().push(a) =~= seq![a]);
    let u = r + close_a();
    let m = r.len() as int;
    let l = u.len() as int;
    assert(u.subrange(0, m) =~= r);
    assert(u.subrange(m, l) =~= close_a());
    assert(u.subrange(0, l) =~= u);
    if cm()(r) {
        lemma_close_named();
        let c = close_a();
        assert(r0(c.subrange(4, 4)));
        assert(c.subrange(0, 4) =~= c);
        assert(cat(et, r0)(c));
        assert(cat(cm(), cat(et, r0))(u));
    }
    if remm(seq![a])(u) {
        let q = lemma_mid(cm(), cat(et, r0), u, 0, l);
        let q2 = lemma_mid(et, r0, u, q, l);
        assert(q2 == l);
        let s = u.subrange(q, l);
        lemma_et_a(s);
        if q < m {
            let p = m - q;
            assert(s[p] == u[m]);
            assert(u[m] == 0x3C);
            if p >= 3 {
                assert(space()(s[p]));
            } else if p == 1 {
                assert(s[1] == 0x2F);
            } else {
                assert(s[2] == 0x61);
            }
            assert(false);
        }
        assert(q == m);
    }
}

/// **A text is `content` of the constraint exactly when it wrapped in `<a>` and `</a>` is an
/// element of the constraint**, read from the wrapped text's first event.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_wrap_etm(r: Seq<u32>, ev: Event)
    requires
        event_ok(wrap(r), ev),
        ev.start == 0,
        p_element()(wrap(r)),
    ensures
        etm()(wrap(r)) == cm()(r),
{
    let w = wrap(r);
    let l = w.len() as int;
    let m = r.len() as int;
    assert(w.subrange(0, l) =~= w);
    crate::typematch::lemma_first_tag(w, ev, l);
    crate::typematch::lemma_event_tag(w, ev);
    crate::rtrefs::lemma_open_a();
    assert(w.subrange(0, 3) =~= open_a());
    let empty = ev.kind == crate::element::Kind::EmptyTag;
    let j = ev.end as int;
    let ne = ev.name_end as int;
    assert(!empty);
    assert(j == 3);
    assert(w[2] == 0x3E);
    assert(!pruvo_spec::names::name_char()(0x3E)) by {
        reveal(pruvo_spec::names::p_name_char);
    }
    assert(ne == 2);
    assert(w.subrange(1, 2) =~= name_a());
    crate::typematch::lemma_m_root(w, 0, 3, 2, false);
    assert(w.subrange(0, l) =~= w);
    assert(w.subrange(3, l) =~= r + close_a());
    lemma_cm_close(r);
}

// --- One replacement text ------------------------------------------------------------------------------

/// **WFC Element Type Match on a replacement text read in content**: whether `r` is `content` whose
/// elements match the constraint (`cm`). The text wrapped in `<a>` and `</a>` (`rtrefs::wrap_x`),
/// its events (`element::rec_element`), and the walk of `typematch::type_match`. At most
/// `51 * r.len() + 450` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn content_etm(r: &[u32]) -> (res: (bool, Ghost<nat>))
    ensures
        res.0 == cm()(r@),
        res.1@ <= 51 * r@.len() + 450,
{
    let (w, Ghost(c0)) = wrap_x(r);
    let (e, evs, atts, Ghost(c1)) = rec_element(w.as_slice(), 0);
    let len = w.len();
    let ok = match e {
        Some(j) => j == len,
        None => false,
    };
    proof {
        crate::rtrefs::lemma_wrap(r@);
        assert(w@.subrange(0, w@.len() as int) =~= w@);
        assert(ok == p_element()(w@));
    }
    if !ok {
        proof {
            crate::typematch::lemma_etm_sub();
            crate::seq::lemma_content_with_sub(etm(), p_element());
            assert(pruvo_spec::element::p_content() == pruvo_spec::element::content_with(p_element()));
        }
        return (false, Ghost(c0 + c1 + 1));
    }
    let b = Body { el_start: 0, el_end: len, events: evs, atts, misc: Vec::new() };
    proof {
        assert(w@.subrange(len as int, len as int) =~= Seq::<u32>::empty());
        assert(star(pruvo_spec::prolog::p_misc())(w@.subrange(len as int, len as int)));
        assert(crate::skeleton::body_ok(w@, b));
    }
    let (tm, Ghost(c2)) = type_match(w.as_slice(), &b);
    proof {
        crate::typematch::lemma_tiles_nonempty(w@, b.events@, 0, len as int);
        lemma_wrap_etm(r@, b.events@[0]);
    }
    (tm, Ghost(c0 + c1 + c2 + 1))
}

} // verus!
