//! **The four namespace constraints over the tree's events** (NS §3, §5, §6.3; decision 0018,
//! section 4): the table of the prefixes the tree declares and the table of the namespace names it
//! binds, the scope with `xml` bound, then one pass over the events with the scope as a stack
//! (`nsenv`), each start tag checked by `nsstart::start_tag` and each end tag undoing its
//! declarations. Proven to be `interp::namespaces::ev_ok` of each constraint, the spec's verdict
//! over a tree's events, and so `namespaces::nsc_holds` of the tree whose events they are.

use crate::badnames::Names;
#[cfg(verus_only)]
use crate::entdecl::in_list;
use crate::nscheck::*;
use crate::nsenv::*;
#[cfg(verus_only)]
use crate::nsptab::{dn, esz, vsz, xp};
#[cfg(verus_only)]
use crate::nstag::{tab_ok, uids_ok};
#[cfg(verus_only)]
use crate::nsuniq::UMAX;
#[cfg(verus_only)]
use crate::sortnames::nm;
use pruvo_spec::interp::build::EventX;
#[cfg(verus_only)]
use pruvo_spec::interp::build::evs as evv;
#[cfg(verus_only)]
use pruvo_spec::interp::content::Event as TEvent;
#[cfg(verus_only)]
use pruvo_spec::namespaces::root_env;
use vstd::prelude::*;

verus! {

/// The tables and the scope the pass starts from.
pub struct NsSetup {
    pub tb: Names,
    pub ut: Names,
    pub k: NsK,
    pub env: Vec<Bx>,
    pub cur: Vec<usize>,
}

/// Every prefix and every namespace name a start tag among the events `e` declares is in its
/// table.
pub open spec fn tabs_have(tb: &Names, ut: &Names, e: Seq<TEvent>) -> bool {
    forall|j: int, a: int|
        0 <= j < e.len() && #[trigger] e[j] is Start && 0 <= a < e[j]->Start_1.len() ==> (xp(#[trigger] e[j]->Start_1[a].name)
            ==> in_list(tb.u@, tb.v@, e[j]->Start_1[a].name.subrange(6, e[j]->Start_1[a].name.len() as int))) && (dn(
            e[j]->Start_1[a].name,
        ) ==> in_list(ut.u@, ut.v@, e[j]->Start_1[a].value))
}

/// What the setup may cost on events that weigh `w` with their values.
pub open spec fn setup_cost(w: nat) -> nat {
    let n = w + 40;
    2 * crate::sortnames::sort_bound(3 * n, n) + 80 * n + 500
}

/// The setup is what the pass starts from.
pub open spec fn setup_ok(s: &NsSetup, e: Seq<TEvent>) -> bool {
    &&& tab_ok(&s.tb)
    &&& tab_ok(&s.ut)
    &&& s.ut.v@.len() < UMAX
    &&& k_ok(&s.k)
    &&& env_ok(s.env@, s.cur@, s.tb.v@.len())
    &&& uids_ok(&s.ut, s.env@)
    &&& envv(s.tb.u@, s.tb.v@, s.env@) == root_env()
    &&& s.env@.len() == 1
    &&& tabs_have(&s.tb, &s.ut, e)
}

/// The merge sort's depth is no more than the count.
proof fn lemma_clog_le(m: nat)
    ensures
        crate::sortnames::clog(m) <= m,
    decreases m,
{
    if m > 1 {
        lemma_clog_le(((m + 1) / 2) as nat);
    }
}

/// The events weigh no less with their values.
proof fn lemma_esz_vsz(e: Seq<TEvent>, i: int)
    ensures
        esz(e, i) <= vsz(e, i),
    decreases i,
{
    if i > 0 {
        lemma_esz_vsz(e, i - 1);
        if let TEvent::Start(_, a) = e[i - 1] {
            lemma_asz_avsz(a, a.len() as int);
        }
    }
}

/// The attributes weigh no less with their values.
proof fn lemma_asz_avsz(a: Seq<pruvo_spec::tree::RawAttribute>, k: int)
    ensures
        crate::nsptab::asz(a, k) <= crate::nsptab::avsz(a, k),
    decreases k,
{
    if k > 0 {
        lemma_asz_avsz(a, k - 1);
    }
}

/// What a table built from `sp` may cost, its text at most `3 n` long with at most `n` spans.
proof fn lemma_dt_cost(sp: Seq<crate::atts::Att>, ul: nat, n: nat)
    requires
        crate::sortnames::wrange(sp, 0, sp.len() as int) == ul + 2 * sp.len(),
        ul <= n,
        sp.len() <= n,
    ensures
        crate::nsptab::dt_cost(sp) <= crate::sortnames::sort_bound(3 * n, n) + 3 * n + 5 * n + 4,
{
    crate::nsstart::lemma_sort_mono(crate::sortnames::wrange(sp, 0, sp.len() as int), sp.len(), 3 * n, n);
}

/// **The tables and the scope the pass starts from**: the declared prefixes and `xml`, the
/// namespace names bound and `xml`'s, the reserved names, and `xml` bound.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub fn ns_setup(v: &[EventX]) -> (r: (NsSetup, Ghost<nat>))
    requires
        vsz(evv(v@), v@.len() as int) + 64 < UMAX,
    ensures
        setup_ok(&r.0, evv(v@)),
        r.0.tb.v@.len() <= vsz(evv(v@), v@.len() as int) + 1,
        r.0.ut.v@.len() <= vsz(evv(v@), v@.len() as int) + 1,
        r.1@ <= setup_cost(vsz(evv(v@), v@.len() as int)),
{
    let ghost e = evv(v@);
    let ghost w = vsz(e, v@.len() as int);
    let ghost n = w + 40;
    proof {
        lemma_esz_vsz(e, v@.len() as int);
    }
    let (k, Ghost(c0)) = ns_consts();
    // The prefixes, and `xml`.
    let (mut u, mut sp, Ghost(c1)) = crate::nsptab::prefix_spans(v);
    let ghost u0 = u@;
    let ghost sp0 = sp@;
    let Ghost(c2) = crate::nsptab::add_tail(&mut u, &mut sp, k.xml.as_slice(), 0);
    proof {
        reveal_strlit("xml");
        assert(k.xml@.subrange(0, 3) =~= k.xml@);
        assert(sp@.subrange(0, sp0.len() as int) =~= sp0);
        lemma_dt_cost(sp@, u@.len() as nat, n);
    }
    let ghost u1 = u@;
    let ghost sp1 = sp@;
    let (tb, Ghost(c3)) = crate::nsptab::dedup_table(u, sp.as_slice());
    // The namespace names, and `xml`'s.
    let (mut uu, mut usp, Ghost(c4)) = crate::nsptab::value_spans(v);
    let ghost uu0 = uu@;
    let ghost usp0 = usp@;
    let Ghost(c5) = crate::nsptab::add_tail(&mut uu, &mut usp, k.xml_ns.as_slice(), 0);
    proof {
        reveal_strlit("http://www.w3.org/XML/1998/namespace");
        assert(k.xml_ns@.subrange(0, 36) =~= k.xml_ns@);
        assert(usp@.subrange(0, usp0.len() as int) =~= usp0);
        lemma_dt_cost(usp@, uu@.len() as nat, n);
    }
    let ghost uu1 = uu@;
    let ghost usp1 = usp@;
    let (ut, Ghost(c6)) = crate::nsptab::dedup_table(uu, usp.as_slice());
    proof {
        // What the events declare is in the tables.
        assert forall|j: int, a: int|
            0 <= j < e.len() && #[trigger] e[j] is Start && 0 <= a < e[j]->Start_1.len() implies (xp(#[trigger] e[j]->Start_1[a].name)
            ==> in_list(tb.u@, tb.v@, e[j]->Start_1[a].name.subrange(6, e[j]->Start_1[a].name.len() as int))) && (dn(
            e[j]->Start_1[a].name,
        ) ==> in_list(ut.u@, ut.v@, e[j]->Start_1[a].value)) by {
            let nm0 = e[j]->Start_1[a].name;
            if xp(nm0) {
                crate::nsptab::lemma_grow(u0, u1, sp0, sp1, nm0.subrange(6, nm0.len() as int));
            }
            if dn(nm0) {
                crate::nsptab::lemma_grow(uu0, uu1, usp0, usp1, e[j]->Start_1[a].value);
            }
        }
        assert(in_list(u1, sp1, k.xml@)) by {
            assert(crate::atts::att_name(u1, sp1[sp1.len() - 1]) == k.xml@);
        }
        assert(in_list(uu1, usp1, k.xml_ns@)) by {
            assert(crate::atts::att_name(uu1, usp1[usp1.len() - 1]) == k.xml_ns@);
        }
    }
    // `xml` bound at the root.
    let (fx, Ghost(c7)) = crate::entdecl::find_pos(tb.u.as_slice(), tb.v.as_slice(), tb.s.as_slice(), k.xml.as_slice(), 0, 3);
    let (fu, Ghost(c8)) = crate::entdecl::find_pos(ut.u.as_slice(), ut.v.as_slice(), ut.s.as_slice(), k.xml_ns.as_slice(), 0, 36);
    let (xid, uid) = match (fx, fu) {
        (Some(a), Some(b)) => (a, b),
        _ => {
            proof {
                assert(false);
            }
            (0, 0)
        },
    };
    let m = tb.v.len();
    let mut cur: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i <= m
        invariant
            m == tb.v@.len(),
            m < UMAX,
            i <= m + 1,
            cur@.len() == i,
            forall|q: int| 0 <= q < i ==> cur@[q] == NONE,
        decreases m + 1 - i,
    {
        cur.push(NONE);
        i += 1;
    }
    let mut env: Vec<Bx> = Vec::new();
    proof {
        assert(env_ok(env@, cur@, m as nat));
    }
    let (copy, Ghost(c9)) = crate::rtext::copy_span(k.xml_ns.as_slice(), 0, 36);
    let Ghost(c10) = bind(&mut env, &mut cur, xid, copy, uid, Ghost(m as nat));
    proof {
        assert(env@.len() == 1);
        assert(nm(tb.u@, tb.v@, xid as int) == pruvo_spec::grammar::str("xml"));
        assert(envv(tb.u@, tb.v@, env@) =~= root_env());
        assert(uids_ok(&ut, env@)) by {
            assert(nm(ut.u@, ut.v@, uid as int) == env@[0].uri@);
        }
        crate::sortnames::lemma_clog_mono(tb.v@.len() as nat, n);
        crate::sortnames::lemma_clog_mono(ut.v@.len() as nat, n);
        assert(c7 <= (crate::sortnames::clog(n) + 1) * 7 + 1) by (nonlinear_arith)
            requires
                c7 <= (crate::sortnames::clog(tb.v@.len() as nat) + 1) * (3 - 0 + 4) + 1,
                crate::sortnames::clog(tb.v@.len() as nat) <= crate::sortnames::clog(n),
        ;
        assert(c8 <= (crate::sortnames::clog(n) + 1) * 40 + 1) by (nonlinear_arith)
            requires
                c8 <= (crate::sortnames::clog(ut.v@.len() as nat) + 1) * (36 - 0 + 4) + 1,
                crate::sortnames::clog(ut.v@.len() as nat) <= crate::sortnames::clog(n),
        ;
        assert(crate::sortnames::clog(n) <= n) by {
            lemma_clog_le(n);
        }
    }
    (NsSetup { tb, ut, k, env, cur }, Ghost((c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + m + 2) as nat))
}

} // verus!
