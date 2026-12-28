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
use pruvo_xml_spec::interp::build::EventX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::build::evs as evv;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::Event as TEvent;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::namespaces::ev_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::{Binding, ElemCheck, decls_of, nsc_check, qnames_check, root_env};
use pruvo_xml_spec::rules::Rule;
use vstd::prelude::*;

verus! {

/// **The tables both namespace passes read**, built once for a document: the declared prefixes
/// and `xml`, the namespace names bound and `xml`'s, the reserved names, and the indices of `xml`
/// and of its namespace name. Only Attributes Unique reads the namespace names, so their table `ut`
/// is left empty when no start tag's names could break it (`nsapart`).
pub struct NsTabs {
    pub tb: Names,
    pub ut: Names,
    pub k: NsK,
    pub xid: usize,
    pub uid: usize,
}

/// The tables are those of the events `e`, and the indices `xml`'s.
pub open spec fn tabs_ok(t: &NsTabs, e: Seq<TEvent>) -> bool {
    &&& tab_ok(&t.tb)
    &&& tab_ok(&t.ut)
    &&& t.tb.v@.len() < UMAX
    &&& t.ut.v@.len() < UMAX
    &&& k_ok(&t.k)
    &&& tabs_have(&t.tb, &t.ut, e)
    &&& t.xid < t.tb.v@.len()
    &&& nm(t.tb.u@, t.tb.v@, t.xid as int) == pruvo_xml_spec::grammar::str("xml")
    &&& t.ut.v@.len() > 0 ==> t.uid < t.ut.v@.len() && nm(t.ut.u@, t.ut.v@, t.uid as int) == t.k.xml_ns@
}

/// What starting a pass's scope from the tables may cost, on events that weigh `w`.
pub open spec fn state_cost(w: nat) -> nat {
    2 * w + 170
}

/// Every prefix and every namespace name a start tag among the events `e` declares is in its
/// table, or the table of namespace names is empty and no start tag needs it.
pub open spec fn tabs_have(tb: &Names, ut: &Names, e: Seq<TEvent>) -> bool {
    &&& ut.v@.len() == 0 ==> crate::nsapart::evs_free(e, e.len() as int)
    &&& forall|j: int, a: int|
        0 <= j < e.len() && #[trigger] e[j] is Start && 0 <= a < e[j]->Start_1.len() ==> (xp(#[trigger] e[j]->Start_1[a].name)
            ==> in_list(tb.u@, tb.v@, e[j]->Start_1[a].name.subrange(6, e[j]->Start_1[a].name.len() as int))) && (dn(
            e[j]->Start_1[a].name,
        ) && ut.v@.len() > 0 ==> in_list(ut.u@, ut.v@, e[j]->Start_1[a].value))
}

/// What the setup may cost on events that weigh `w` with their values.
pub open spec fn setup_cost(w: nat) -> nat {
    let n = w + 40;
    2 * crate::sortnames::sort_bound(3 * n, n) + 140 * n + 500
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
proof fn lemma_asz_avsz(a: Seq<pruvo_xml_spec::tree::RawAttribute>, k: int)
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

/// **The table of the namespace names bound and `xml`'s**, and where `xml`'s is, or an empty table when
/// every start tag's names are sure to pass Attributes Unique (`nsapart::all_apart`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
fn uri_table(v: &[EventX], k: &NsK) -> (r: (Names, usize, Ghost<nat>))
    requires
        k_ok(k),
        vsz(evv(v@), v@.len() as int) + 64 < UMAX,
    ensures
        tab_ok(&r.0),
        r.0.v@.len() == 0 ==> crate::nsapart::evs_free(evv(v@), v@.len() as int),
        r.0.v@.len() > 0 ==> r.1 < r.0.v@.len() && nm(r.0.u@, r.0.v@, r.1 as int) == k.xml_ns@ && crate::nsptab::vt_has(
            r.0.u@,
            r.0.v@,
            evv(v@),
            v@.len() as int,
        ),
        r.0.v@.len() <= vsz(evv(v@), v@.len() as int) + 1,
        ({
            let n = (vsz(evv(v@), v@.len() as int) + 40) as nat;
            r.2@ <= crate::sortnames::sort_bound(3 * n, n) + 101 * n + 82
        }),
{
    let ghost e = evv(v@);
    let ghost n = (vsz(e, v@.len() as int) + 40) as nat;
    proof {
        lemma_esz_vsz(e, v@.len() as int);
    }
    let (free, Ghost(c9)) = crate::nsapart::all_apart(v);
    if free {
        return (Names { u: Vec::new(), v: Vec::new(), s: Vec::new(), h: Vec::new() }, 0, Ghost(c9));
    }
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
        assert forall|j: int, a: int|
            0 <= j < e.len() && #[trigger] e[j] is Start && 0 <= a < e[j]->Start_1.len() && dn(#[trigger] e[j]->Start_1[a].name) implies in_list(
            ut.u@,
            ut.v@,
            e[j]->Start_1[a].value,
        ) by {
            crate::nsptab::lemma_grow(uu0, uu1, usp0, usp1, e[j]->Start_1[a].value);
        }
        assert(in_list(uu1, usp1, k.xml_ns@)) by {
            assert(crate::atts::att_name(uu1, usp1[usp1.len() - 1]) == k.xml_ns@);
        }
    }
    let (fu, Ghost(c8)) = crate::entdecl::find_pos(ut.u.as_slice(), ut.v.as_slice(), ut.s.as_slice(), k.xml_ns.as_slice(), 0, 36);
    let uid = match fu {
        Some(b) => b,
        None => {
            proof {
                assert(false);
            }
            0
        },
    };
    proof {
        crate::sortnames::lemma_clog_mono(ut.v@.len() as nat, n);
        assert(c8 <= (crate::sortnames::clog(n) + 1) * 40 + 1) by (nonlinear_arith)
            requires
                c8 <= (crate::sortnames::clog(ut.v@.len() as nat) + 1) * (36 - 0 + 4) + 1,
                crate::sortnames::clog(ut.v@.len() as nat) <= crate::sortnames::clog(n),
        ;
        lemma_clog_le(n);
    }
    (ut, uid, Ghost((c9 + c4 + c5 + c6 + c8) as nat))
}

/// **The tables both passes read** (`NsTabs`): the declared prefixes and `xml`, the namespace
/// names bound and `xml`'s (`uri_table`), the reserved names, and where `xml` and its name are. Built
/// once for a document; each pass then starts its scope from them with `ns_state`.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub fn ns_tables(v: &[EventX]) -> (r: (NsTabs, Ghost<nat>))
    requires
        vsz(evv(v@), v@.len() as int) + 64 < UMAX,
    ensures
        tabs_ok(&r.0, evv(v@)),
        r.0.tb.v@.len() <= vsz(evv(v@), v@.len() as int) + 1,
        r.0.ut.v@.len() <= vsz(evv(v@), v@.len() as int) + 1,
        r.1@ + state_cost(vsz(evv(v@), v@.len() as int)) <= setup_cost(vsz(evv(v@), v@.len() as int)),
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
    // The namespace names, and `xml`'s, when Attributes Unique needs them.
    let (ut, uid, Ghost(c4)) = uri_table(v, &k);
    proof {
        // What the events declare is in the tables.
        assert forall|j: int, a: int|
            0 <= j < e.len() && #[trigger] e[j] is Start && 0 <= a < e[j]->Start_1.len() implies (xp(#[trigger] e[j]->Start_1[a].name)
            ==> in_list(tb.u@, tb.v@, e[j]->Start_1[a].name.subrange(6, e[j]->Start_1[a].name.len() as int))) && (dn(
            e[j]->Start_1[a].name,
        ) && ut.v@.len() > 0 ==> in_list(ut.u@, ut.v@, e[j]->Start_1[a].value)) by {
            let nm0 = e[j]->Start_1[a].name;
            if xp(nm0) {
                crate::nsptab::lemma_grow(u0, u1, sp0, sp1, nm0.subrange(6, nm0.len() as int));
            }
        }
        assert(in_list(u1, sp1, k.xml@)) by {
            assert(crate::atts::att_name(u1, sp1[sp1.len() - 1]) == k.xml@);
        }
    }
    // `xml` bound at the root.
    let (fx, Ghost(c7)) = crate::entdecl::find_pos(tb.u.as_slice(), tb.v.as_slice(), tb.s.as_slice(), k.xml.as_slice(), 0, 3);
    let xid = match fx {
        Some(a) => a,
        None => {
            proof {
                assert(false);
            }
            0
        },
    };
    proof {
        reveal_strlit("xml");
        assert(nm(tb.u@, tb.v@, xid as int) == pruvo_xml_spec::grammar::str("xml"));
        crate::sortnames::lemma_clog_mono(tb.v@.len() as nat, n);
        assert(c7 <= (crate::sortnames::clog(n) + 1) * 7 + 1) by (nonlinear_arith)
            requires
                c7 <= (crate::sortnames::clog(tb.v@.len() as nat) + 1) * (3 - 0 + 4) + 1,
                crate::sortnames::clog(tb.v@.len() as nat) <= crate::sortnames::clog(n),
        ;
        assert(crate::sortnames::clog(n) <= n) by {
            lemma_clog_le(n);
        }
    }
    (NsTabs { tb, ut, k, xid, uid }, Ghost((c0 + c1 + c2 + c3 + c4 + c7) as nat))
}

/// **The scope a pass starts from**: `xml` bound at the root, every other prefix unbound.
pub fn ns_state(t: &NsTabs, Ghost(e): Ghost<Seq<pruvo_xml_spec::interp::content::Event>>) -> (r: (Vec<Bx>, Vec<usize>, Ghost<nat>))
    requires
        tabs_ok(t, e),
    ensures
        env_ok(r.0@, r.1@, t.tb.v@.len()),
        uids_ok(&t.ut, r.0@),
        envv(t.tb.u@, t.tb.v@, r.0@) == root_env(),
        r.0@.len() == 1,
        r.2@ <= 2 * t.tb.v@.len() + 168,
{
    let m = t.tb.v.len();
    let mut cur: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i <= m
        invariant
            m == t.tb.v@.len(),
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
        reveal_strlit("http://www.w3.org/XML/1998/namespace");
    }
    let (copy, Ghost(c9)) = crate::rtext::copy_span(t.k.xml_ns.as_slice(), 0, 36);
    let Ghost(c10) = bind(&mut env, &mut cur, t.xid, std::rc::Rc::new(copy), t.uid, Ghost(m as nat));
    proof {
        assert(env@.len() == 1);
        assert(t.k.xml_ns@.subrange(0, 36) =~= t.k.xml_ns@);
        assert(envv(t.tb.u@, t.tb.v@, env@) =~= root_env());
        assert(uids_ok(&t.ut, env@)) by {
            assert(t.ut.v@.len() > 0 ==> nm(t.ut.u@, t.ut.v@, t.uid as int) == env@[0].uri@);
        }
    }
    (env, cur, Ghost((c9 + c10 + 2 * m + 4) as nat))
}

/// `ev_ok` at a start tag: the check of the tag in its scope, then the rest in that scope.
pub proof fn lemma_ev_start(c: ElemCheck, e: Seq<Binding>, mk: Seq<nat>, s: Seq<TEvent>, n: Seq<u32>, a: Seq<pruvo_xml_spec::tree::RawAttribute>)
    requires
        s.len() > 0,
        s[0] == TEvent::Start(n, a),
    ensures
        ev_ok(c, e, mk, s) == (c(e + decls_of(a), n, a) && ev_ok(c, e + decls_of(a), mk.push(e.len()), s.subrange(1, s.len() as int))),
{
}

/// `ev_ok` at an end tag: the scope as it was before the last open tag, then the rest.
pub proof fn lemma_ev_end(c: ElemCheck, e: Seq<Binding>, mk: Seq<nat>, s: Seq<TEvent>)
    requires
        s.len() > 0,
        s[0] == TEvent::End,
    ensures
        ev_ok(c, e, mk, s) == (mk.len() > 0 && ev_ok(c, e.subrange(0, mk.last() as int), mk.drop_last(), s.subrange(1, s.len() as int))),
{
}

/// `ev_ok` at any other event: the rest.
pub proof fn lemma_ev_other(c: ElemCheck, e: Seq<Binding>, mk: Seq<nat>, s: Seq<TEvent>)
    requires
        s.len() > 0,
        !(s[0] is Start),
        !(s[0] is End),
    ensures
        ev_ok(c, e, mk, s) == ev_ok(c, e, mk, s.subrange(1, s.len() as int)),
{
}

/// The marks the stack keeps, as the spec keeps them.
pub open spec fn mv(marks: Seq<usize>) -> Seq<nat> {
    marks.map_values(|x: usize| x as nat)
}

/// What the pass may cost on the events `e[..i]`, with `m` prefixes and `mu` namespace names: each
/// start tag's checks and its bindings, and a few steps an event.
pub open spec fn wk(m: nat, mu: nat, e: Seq<TEvent>, i: int) -> nat
    decreases i,
{
    if i <= 0 {
        0
    } else {
        wk(m, mu, e, i - 1) + 8 + match e[i - 1] {
            TEvent::Start(n, a) => crate::nsstart::tag_cost(m, mu, n, a) + a.len(),
            _ => 0,
        }
    }
}

/// The verdicts so far: each constraint holds over all the events exactly when it has held so far
/// and holds over the rest, from the scope `e` with the marks `mk`.
pub open spec fn verdicts(f: (bool, bool, bool, bool), all: Seq<TEvent>, i: int, e: Seq<Binding>, mk: Seq<nat>) -> bool {
    let rest = all.subrange(i, all.len() as int);
    &&& ev_ok(nsc_check(0), root_env(), Seq::empty(), all) == (f.0 && ev_ok(nsc_check(0), e, mk, rest))
    &&& ev_ok(nsc_check(1), root_env(), Seq::empty(), all) == (f.1 && ev_ok(nsc_check(1), e, mk, rest))
    &&& ev_ok(nsc_check(2), root_env(), Seq::empty(), all) == (f.2 && ev_ok(nsc_check(2), e, mk, rest))
    &&& ev_ok(nsc_check(3), root_env(), Seq::empty(), all) == (f.3 && ev_ok(nsc_check(3), e, mk, rest))
}

/// An attribute list is no longer than it weighs.
pub proof fn lemma_alen(a: Seq<pruvo_xml_spec::tree::RawAttribute>, k: int)
    requires
        0 <= k <= a.len(),
    ensures
        k <= crate::nsptab::avsz(a, k),
    decreases k,
{
    if k > 0 {
        lemma_alen(a, k - 1);
    }
}

/// The stack cut back to its first `k` bindings stands for the first `k` bindings.
pub proof fn lemma_envv_prefix(u: Seq<u32>, v: Seq<crate::atts::Att>, env: Seq<Bx>, k: int)
    requires
        0 <= k <= env.len(),
    ensures
        envv(u, v, env.subrange(0, k)) == envv(u, v, env).subrange(0, k),
{
    assert(envv(u, v, env.subrange(0, k)) =~= envv(u, v, env).subrange(0, k));
}

/// What the pass returns: whether each constraint holds, the cost, and the tables' sizes.
pub type NscOut = ((bool, bool, bool, bool), Ghost<nat>, Ghost<nat>, Ghost<nat>);

/// **The four namespace constraints over the events `v`** of a tree whose names are `QName`s:
/// `r.0` holds `interp::namespaces::ev_ok` of each, the spec's verdict over a tree's events.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
#[allow(non_shorthand_field_patterns)]
pub fn nsc_pass(v: &[EventX], t: &NsTabs) -> (r: NscOut)
    requires
        vsz(evv(v@), v@.len() as int) + 64 < UMAX,
        ev_ok(qnames_check(), root_env(), Seq::empty(), evv(v@)),
        tabs_ok(t, evv(v@)),
        t.tb.v@.len() <= vsz(evv(v@), v@.len() as int) + 1,
        t.ut.v@.len() <= vsz(evv(v@), v@.len() as int) + 1,
    ensures
        r.0.0 == ev_ok(nsc_check(0), root_env(), Seq::empty(), evv(v@)),
        r.0.1 == ev_ok(nsc_check(1), root_env(), Seq::empty(), evv(v@)),
        r.0.2 == ev_ok(nsc_check(2), root_env(), Seq::empty(), evv(v@)),
        r.0.3 == ev_ok(nsc_check(3), root_env(), Seq::empty(), evv(v@)),
        r.2@ <= vsz(evv(v@), v@.len() as int) + 1,
        r.3@ <= vsz(evv(v@), v@.len() as int) + 1,
        r.1@ <= state_cost(vsz(evv(v@), v@.len() as int)) + wk(r.2@, r.3@, evv(v@), v@.len() as int) + 1,
{
    hide(env_ok);
    hide(tab_ok);
    hide(uids_ok);
    hide(k_ok);
    hide(tabs_have);
    hide(envv);
    hide(crate::nsstart::tag_cost);
    hide(crate::nsapart::tag_free);
    hide(ev_ok);
    let ghost all = evv(v@);
    let ghost len = v@.len() as int;
    let ghost w = vsz(all, len);
    let tb = &t.tb;
    let ut = &t.ut;
    let k = &t.k;
    let (mut env, mut cur, Ghost(c0)) = ns_state(t, Ghost(evv(v@)));
    let ghost m = tb.v@.len() as nat;
    let ghost mu = ut.v@.len() as nat;
    let mut f: (bool, bool, bool, bool) = (true, true, true, true);
    let mut marks: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = c0;
    proof {
        assert(all.subrange(0, len) =~= all);
        assert(mv(marks@) =~= Seq::<nat>::empty());
    }
    while i < v.len()
        invariant
            all == evv(v@),
            len == v@.len(),
            all.len() == len,
            w == vsz(all, len),
            w + 64 < UMAX,
            m == tb.v@.len(),
            mu == ut.v@.len(),
            m <= w + 1,
            mu <= w + 1,
            tab_ok(tb),
            tab_ok(ut),
            ut.v@.len() < UMAX,
            k_ok(k),
            tabs_have(tb, ut, all),
            i <= len,
            env_ok(env@, cur@, m),
            uids_ok(ut, env@),
            env@.len() <= vsz(all, i as int) + 1,
            forall|q: int| 0 <= q < marks@.len() ==> #[trigger] marks@[q] <= env@.len(),
            forall|q1: int, q2: int| 0 <= q1 < q2 < marks@.len() ==> #[trigger] marks@[q1] <= #[trigger] marks@[q2],
            verdicts(f, all, i as int, envv(tb.u@, tb.v@, env@), mv(marks@)),
            ev_ok(qnames_check(), envv(tb.u@, tb.v@, env@), mv(marks@), all.subrange(i as int, len)),
            cost + env@.len() <= c0 + 1 + wk(m, mu, all, i as int),
        decreases len - i,
    {
        let ghost e = envv(tb.u@, tb.v@, env@);
        let ghost mk = mv(marks@);
        let ghost s = all.subrange(i as int, len);
        let ghost s1 = all.subrange(i + 1, len);
        proof {
            assert(s.subrange(1, s.len() as int) =~= s1);
            assert(s[0] == all[i as int]);
            assert(all[i as int] == pruvo_xml_spec::interp::build::ev_view(v@[i as int]));
            assert(vsz(all, i + 1) >= vsz(all, i as int) + 1);
            assert(vsz(all, i + 1) <= w) by {
                lemma_vsz_mono(all, i + 1, len);
            }
        }
        match &v[i] {
            EventX::Start(n, a) => {
                let ghost ra = pruvo_xml_spec::interp::attrs::attxs(a@);
                let ghost e2 = e + decls_of(ra);
                proof {
                    assert(s[0] == TEvent::Start(n@, ra));
                    lemma_ev_start(qnames_check(), e, mk, s, n@, ra);
                    lemma_ev_start(nsc_check(0), e, mk, s, n@, ra);
                    lemma_ev_start(nsc_check(1), e, mk, s, n@, ra);
                    lemma_ev_start(nsc_check(2), e, mk, s, n@, ra);
                    lemma_ev_start(nsc_check(3), e, mk, s, n@, ra);
                    assert(pruvo_xml_spec::namespaces::qnames_at(e2, n@, ra));
                    assert(crate::nstag::atts_ok(tb, ra)) by {
                        reveal(tabs_have);
                        assert(all[i as int] is Start && all[i as int]->Start_1 == ra);
                    }
                    assert(crate::nstag::vals_ok(ut, ra)) by {
                        reveal(tabs_have);
                        assert(all[i as int] is Start && all[i as int]->Start_1 == ra);
                    }
                    assert(ut.v@.len() == 0 ==> crate::nsapart::tag_free(ra)) by {
                        reveal(tabs_have);
                        assert(all[i as int] is Start && all[i as int]->Start_1 == ra);
                    }
                    assert(vsz(all, i + 1) == vsz(all, i as int) + 1 + crate::nsptab::avsz(ra, ra.len() as int));
                    lemma_alen(ra, ra.len() as int);
                    assert(wk(m, mu, all, i + 1) == wk(m, mu, all, i as int) + 8 + crate::nsstart::tag_cost(m, mu, n@, ra) + ra.len());
                }
                let mark = env.len();
                let (g, Ghost(c1)) = crate::nsstart::start_tag(tb, ut, k, &mut env, &mut cur, n.as_slice(), a.as_slice(), Ghost(e));
                f = (f.0 && g.0, f.1 && g.1, f.2 && g.2, f.3 && g.3);
                marks.push(mark);
                proof {
                    assert(mark as nat == e.len()) by {
                        reveal(envv);
                    }
                    assert(mv(marks@) =~= mk.push(e.len()));
                    cost = cost + c1 + 3;
                }
            },
            EventX::End => {
                proof {
                    assert(s[0] == TEvent::End);
                    lemma_ev_end(qnames_check(), e, mk, s);
                    lemma_ev_end(nsc_check(0), e, mk, s);
                    lemma_ev_end(nsc_check(1), e, mk, s);
                    lemma_ev_end(nsc_check(2), e, mk, s);
                    lemma_ev_end(nsc_check(3), e, mk, s);
                    assert(mk.len() > 0);
                    assert(wk(m, mu, all, i + 1) == wk(m, mu, all, i as int) + 8);
                }
                let ghost mk0 = marks@;
                let top = match marks.pop() {
                    Some(t) => t,
                    None => {
                        proof {
                            assert(false);
                        }
                        0
                    },
                };
                let ghost env0 = env@;
                let Ghost(c1) = unbind_to(&mut env, &mut cur, top, Ghost(m));
                proof {
                    assert(env@ == env0.subrange(0, top as int));
                    assert(uids_ok(ut, env@)) by {
                        reveal(uids_ok);
                        assert forall|q: int| 0 <= q < env@.len() implies env@[q] == env0[q] by {}
                    }
                    assert(forall|q: int| 0 <= q < mk0.len() - 1 ==> #[trigger] mk0[q] <= mk0[mk0.len() - 1]);
                    assert(e.len() == env0.len()) by {
                        reveal(envv);
                    }
                    assert(marks@ =~= mk0.drop_last());
                    assert forall|q: int| 0 <= q < marks@.len() implies #[trigger] marks@[q] <= env@.len() by {
                        assert(marks@[q] == mk0[q]);
                    }
                    assert(mv(marks@) =~= mk.drop_last());
                    assert(mk.last() == top as nat);
                    lemma_envv_prefix(tb.u@, tb.v@, env0, top as int);
                    assert(envv(tb.u@, tb.v@, env@) == e.subrange(0, top as int));
                    cost = cost + c1 + 2;
                }
            },
            _ => {
                proof {
                    assert(!(s[0] is Start) && !(s[0] is End));
                    lemma_ev_other(qnames_check(), e, mk, s);
                    lemma_ev_other(nsc_check(0), e, mk, s);
                    lemma_ev_other(nsc_check(1), e, mk, s);
                    lemma_ev_other(nsc_check(2), e, mk, s);
                    lemma_ev_other(nsc_check(3), e, mk, s);
                    assert(wk(m, mu, all, i + 1) == wk(m, mu, all, i as int) + 8);
                    cost = cost + 1;
                }
            },
        }
        i += 1;
    }
    proof {
        assert(all.subrange(len, len) =~= Seq::<TEvent>::empty());
        reveal(ev_ok);
    }
    (f, Ghost(cost), Ghost(m), Ghost(mu))
}

/// The events weigh more the more there are.
pub proof fn lemma_vsz_mono(e: Seq<TEvent>, i: int, j: int)
    requires
        0 <= i <= j,
    ensures
        vsz(e, i) <= vsz(e, j),
    decreases j - i,
{
    if i < j {
        lemma_vsz_mono(e, i, j - 1);
    }
}

/// The verdict over a tree's events is the tree's (`interp::namespaces::lemma_ev_elem`).
pub proof fn lemma_ev_tree(c: ElemCheck, all: Seq<TEvent>, e: pruvo_xml_spec::tree::RawElement)
    requires
        all == pruvo_xml_spec::interp::content::ser_node(pruvo_xml_spec::tree::RawNode::Element(e)),
    ensures
        ev_ok(c, root_env(), Seq::empty(), all) == pruvo_xml_spec::namespaces::elem_all(c, root_env(), e),
{
    pruvo_xml_spec::interp::namespaces::lemma_ev_elem(c, root_env(), Seq::empty(), e, Seq::empty());
    assert(all + Seq::<TEvent>::empty() =~= all);
    reveal_with_fuel(ev_ok, 1);
}

/// **The first namespace constraint the tree `e` breaks** (`namespaces::nsc_violation`), from its
/// events `v`, when its names are `QName`s (`namespaces::tree_qnames`).
pub fn nsc_violation_of(v: &[EventX], t: &NsTabs, Ghost(e): Ghost<pruvo_xml_spec::tree::RawElement>) -> (r: (Option<Rule>, Ghost<nat>, Ghost<nat>, Ghost<nat>))
    requires
        evv(v@) == pruvo_xml_spec::interp::content::ser_node(pruvo_xml_spec::tree::RawNode::Element(e)),
        pruvo_xml_spec::namespaces::tree_qnames(e),
        vsz(evv(v@), v@.len() as int) + 64 < UMAX,
        tabs_ok(t, evv(v@)),
        t.tb.v@.len() <= vsz(evv(v@), v@.len() as int) + 1,
        t.ut.v@.len() <= vsz(evv(v@), v@.len() as int) + 1,
    ensures
        r.0 == pruvo_xml_spec::namespaces::nsc_violation(e),
        r.2@ <= vsz(evv(v@), v@.len() as int) + 1,
        r.3@ <= vsz(evv(v@), v@.len() as int) + 1,
        r.1@ <= state_cost(vsz(evv(v@), v@.len() as int)) + wk(r.2@, r.3@, evv(v@), v@.len() as int) + 1,
{
    proof {
        lemma_ev_tree(qnames_check(), evv(v@), e);
        lemma_ev_tree(nsc_check(0), evv(v@), e);
        lemma_ev_tree(nsc_check(1), evv(v@), e);
        lemma_ev_tree(nsc_check(2), evv(v@), e);
        lemma_ev_tree(nsc_check(3), evv(v@), e);
    }
    let (f, c, m, mu) = nsc_pass(v, t);
    let r = if !f.0 {
        Some(Rule::NscReservedPrefixesAndNamespaceNames)
    } else if !f.1 {
        Some(Rule::NscPrefixDeclared)
    } else if !f.2 {
        Some(Rule::NscNoPrefixUndeclaring)
    } else if !f.3 {
        Some(Rule::NscAttributesUnique)
    } else {
        None
    };
    (r, c, m, mu)
}

} // verus!
