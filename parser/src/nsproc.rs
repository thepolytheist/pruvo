//! **Namespace processing over the tree's events** (NS §6; decision 0012, point 6; decision 0018,
//! section 4): each start tag's name and attributes as model names, its namespace declarations as
//! model attributes and the bindings in scope at it, with the scope as a stack (`nsenv`), so a
//! prefix's binding is one search and one look. Proven to be `interp::namespaces::ns_out`, and so
//! the events of `namespaces::ns_root` of the tree whose events they are.

use crate::badnames::Names;
#[cfg(verus_only)]
use crate::entdecl::in_list;
use crate::nscheck::NsK;
#[cfg(verus_only)]
use crate::nscheck::k_ok;
use crate::nsenv::*;
#[cfg(verus_only)]
use crate::nsptab::{avsz, strict, vsz, xp};
#[cfg(verus_only)]
use crate::nstag::{tab_ok, uids_ok};
#[cfg(verus_only)]
use crate::nsuniq::UMAX;
use crate::nsx::NsSetup;
use crate::nsx::ns_setup;
#[cfg(verus_only)]
use crate::nsx::{
    lemma_alen, lemma_envv_prefix, lemma_ev_end, lemma_ev_other, lemma_ev_start, lemma_ev_tree,
    lemma_vsz_mono, mv, setup_cost, tabs_have,
};
#[cfg(verus_only)]
use crate::sortnames::{clog, nm};
#[cfg(verus_only)]
use pruvo_spec::grammar::str;
use pruvo_spec::interp::attrs::AttX;
#[cfg(verus_only)]
use pruvo_spec::interp::attrs::attxs;
use pruvo_spec::interp::build::EventX;
#[cfg(verus_only)]
use pruvo_spec::interp::build::evs as evv;
#[cfg(verus_only)]
use pruvo_spec::interp::content::Event as TEvent;
use pruvo_spec::interp::namespaces::MEventX;
use pruvo_spec::interp::namespaces::{AttributeX, BX, NameX};
#[cfg(verus_only)]
use pruvo_spec::interp::namespaces::{MEvent, ev_ok, mev_v, mevs, ns_out, ser_mnode};
#[cfg(verus_only)]
use pruvo_spec::interp::namespaces::{att_v, atts_v, name_v, nbs_v, ov};
#[cfg(verus_only)]
use pruvo_spec::model::{Name, NamespaceBinding};
#[cfg(verus_only)]
use pruvo_spec::namespaces::{
    Binding, decl_name, decls_of, in_scope, lookup, ns_attribute, ns_attributes, ns_decl,
    ns_decl_attributes, ns_name, ns_p_qname, qname_parts, qnames_check, root_env,
};
#[cfg(verus_only)]
use pruvo_spec::tree::RawAttribute;
use vstd::prelude::*;

verus! {

// --- What the bindings weigh -------------------------------------------------------------------------

/// A prefix's length, none's 0.
pub open spec fn plen(p: Option<Seq<u32>>) -> nat {
    match p {
        Some(x) => x.len(),
        None => 0,
    }
}

/// One binding's weight: one step, its prefix's length and its namespace name's.
pub open spec fn bw(b: Binding) -> nat {
    1 + plen(b.0) + b.1.len()
}

/// What the bindings `e` weigh.
pub open spec fn bsz(e: Seq<Binding>) -> nat
    decreases e.len(),
{
    if e.len() == 0 {
        0
    } else {
        bsz(e.drop_last()) + bw(e.last())
    }
}

/// Two lists of bindings weigh what each does.
pub proof fn lemma_bsz_cat(a: Seq<Binding>, b: Seq<Binding>)
    ensures
        bsz(a + b) == bsz(a) + bsz(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_bsz_cat(a, b.drop_last());
    }
}

/// The first `k` bindings weigh what the first `k - 1` do and the `k`-th.
pub proof fn lemma_bsz_step(e: Seq<Binding>, k: int)
    requires
        0 <= k < e.len(),
    ensures
        bsz(e.subrange(0, k + 1)) == bsz(e.subrange(0, k)) + bw(e[k]),
{
    assert(e.subrange(0, k + 1).drop_last() =~= e.subrange(0, k));
}

/// A prefix of the bindings weighs no more than they do.
pub proof fn lemma_bsz_prefix(e: Seq<Binding>, k: int)
    requires
        0 <= k <= e.len(),
    ensures
        bsz(e.subrange(0, k)) <= bsz(e),
    decreases e.len(),
{
    if k == e.len() {
        assert(e.subrange(0, k) =~= e);
    } else {
        assert(e.drop_last().subrange(0, k) =~= e.subrange(0, k));
        lemma_bsz_prefix(e.drop_last(), k);
    }
}

/// One binding weighs no more than all of them.
pub proof fn lemma_bsz_at(e: Seq<Binding>, i: int)
    requires
        0 <= i < e.len(),
    ensures
        bw(e[i]) <= bsz(e),
    decreases e.len(),
{
    if i < e.len() - 1 {
        assert(e.drop_last()[i] == e[i]);
        lemma_bsz_at(e.drop_last(), i);
    }
}

/// The bindings no more than they weigh.
pub proof fn lemma_bsz_len(e: Seq<Binding>)
    ensures
        e.len() <= bsz(e),
    decreases e.len(),
{
    if e.len() > 0 {
        lemma_bsz_len(e.drop_last());
    }
}

/// The bindings the attributes `a[..k]` declare weigh no more than the attributes with their values.
pub proof fn lemma_bsz_decls(a: Seq<RawAttribute>, k: int)
    requires
        0 <= k <= a.len(),
        forall|i: int| 0 <= i < a.len() ==> ns_p_qname()(#[trigger] a[i].name),
    ensures
        bsz(decls_of(a.subrange(0, k))) <= avsz(a, k),
    decreases k,
{
    if k == 0 {
        assert(a.subrange(0, 0) =~= Seq::<RawAttribute>::empty());
    } else {
        lemma_bsz_decls(a, k - 1);
        crate::nstag::lemma_decls_step(a, k - 1);
        crate::nsq::lemma_ns_decl(a[k - 1].name);
        let d0 = decls_of(a.subrange(0, k - 1));
        match ns_decl(a[k - 1].name) {
            Some(p) => {
                assert(d0.push((p, a[k - 1].value)).drop_last() =~= d0);
                assert(plen(p) <= a[k - 1].name.len());
            },
            None => {},
        }
    }
}

/// `xml`'s binding weighs 40.
pub proof fn lemma_bsz_root()
    ensures
        bsz(root_env()) == 40,
{
    reveal_strlit("xml");
    reveal_strlit("http://www.w3.org/XML/1998/namespace");
    let e = root_env();
    assert(e.drop_last() =~= Seq::<Binding>::empty());
    assert(bsz(Seq::<Binding>::empty()) == 0);
}

// --- The bindings in scope ----------------------------------------------------------------------------

/// Two bindings on the stack with the same prefix have the same index.
proof fn lemma_pfx_inj(u: Seq<u32>, v: Seq<crate::atts::Att>, b1: Bx, b2: Bx)
    requires
        strict(u, v),
        b1.pid <= v.len(),
        b2.pid <= v.len(),
        bview(u, v, b1).0 == bview(u, v, b2).0,
    ensures
        b1.pid == b2.pid,
{
    if b1.pid != b2.pid && b1.pid < v.len() && b2.pid < v.len() {
        if b1.pid < b2.pid {
            assert(nm(u, v, b1.pid as int) != nm(u, v, b2.pid as int));
        } else {
            assert(nm(u, v, b2.pid as int) != nm(u, v, b1.pid as int));
        }
    }
}

/// The prefix of index `pid`, as the model writes it: none for the default namespace.
fn prefix_of(tb: &Names, pid: usize) -> (r: (Option<Vec<u32>>, Ghost<nat>))
    requires
        tab_ok(tb),
        pid <= tb.v@.len(),
    ensures
        ov(r.0) == (if pid as int == tb.v@.len() {
            None
        } else {
            Some(nm(tb.u@, tb.v@, pid as int))
        }),
        r.1@ <= 4 * plen(ov(r.0)) + 17,
{
    if pid == tb.v.len() {
        (None, Ghost(1))
    } else {
        let a = tb.v[pid].start;
        let b = tb.v[pid].name_end;
        let (p, Ghost(c)) = crate::rtext::copy_span(tb.u.as_slice(), a, b);
        (Some(p), Ghost(c + 1))
    }
}

/// **The bindings in scope** (`namespaces::in_scope`): those of the stack that are their index's
/// innermost, in order, the default namespace's only when its name is not empty. One look a
/// binding, and a copy of each kept.
#[verifier::rlimit(100)]
pub fn scope_model(tb: &Names, env: &[Bx], cur: &[usize]) -> (r: (Vec<BX>, Ghost<nat>))
    requires
        tab_ok(tb),
        env_ok(env@, cur@, tb.v@.len()),
    ensures
        nbs_v(r.0@) == in_scope(envv(tb.u@, tb.v@, env@)),
        r.1@ <= 4 * bsz(envv(tb.u@, tb.v@, env@)) + 40 * env@.len() + 1,
{
    let ghost u = tb.u@;
    let ghost v = tb.v@;
    let ghost e = envv(u, v, env@);
    let ghost n = env@.len() as int;
    let m = tb.v.len();
    let mut out: Vec<BX> = Vec::new();
    let mut k: usize = 0;
    let ghost mut cost: nat = 1;
    proof {
        assert(e.subrange(0, n) =~= e);
        assert(nbs_v(out@) =~= Seq::<NamespaceBinding>::empty());
        assert(e.subrange(0, 0) =~= Seq::<Binding>::empty());
        assert(nbs_v(out@) + in_scope(e.subrange(0, n)) =~= in_scope(e));
    }
    while k < env.len()
        invariant
            u == tb.u@,
            v == tb.v@,
            m == v.len(),
            e == envv(u, v, env@),
            n == env@.len(),
            e.len() == n,
            tab_ok(tb),
            env_ok(env@, cur@, m as nat),
            k <= n,
            in_scope(e) == nbs_v(out@) + in_scope(e.subrange(k as int, n)),
            cost <= 4 * bsz(e.subrange(0, k as int)) + 40 * k + 1,
        decreases n - k,
    {
        let ghost s = e.subrange(k as int, n);
        let ghost o0 = out@;
        let pid = env[k].pid;
        proof {
            assert(env@[k as int].pid <= m);
            assert(s[0] == e[k as int]);
            assert(e[k as int] == bview(u, v, env@[k as int]));
            assert(s.drop_first() =~= e.subrange(k + 1, n));
            lemma_bsz_step(e, k as int);
            let last = last_of(env@, pid, n);
            lemma_last_of(env@, pid, n);
            assert(cur@[pid as int] == at(last));
            assert(last >= k as int);
            let later = exists|j: int| 0 <= j < s.len() - 1 && #[trigger] s.drop_first()[j].0 == s[0].0;
            if last > k as int {
                let j = last - k - 1;
                assert(s.drop_first()[j] == e[last]);
                assert(s.drop_first()[j].0 == s[0].0);
                assert(later);
            } else {
                assert forall|j: int| 0 <= j < s.len() - 1 implies #[trigger] s.drop_first()[j].0 != s[0].0 by {
                    let q = j + k + 1;
                    assert(s.drop_first()[j] == e[q]);
                    assert(e[q] == bview(u, v, env@[q]));
                    assert(env@[q].pid != pid);
                    if s.drop_first()[j].0 == s[0].0 {
                        lemma_pfx_inj(u, v, env@[q], env@[k as int]);
                    }
                }
                assert(!later);
            }
            assert(later == (cur@[pid as int] != k));
            assert((s[0].0 is None && s[0].1.len() == 0) == (pid == m && env@[k as int].uri@.len() == 0));
        }
        let keep = cur[pid] == k && !(pid == m && env[k].uri.is_empty());
        if keep {
            let (p, Ghost(c1)) = prefix_of(tb, pid);
            let (w, Ghost(c2)) = crate::rtext::copy_span(env[k].uri.as_slice(), 0, env[k].uri.len());
            proof {
                assert(w@ =~= env@[k as int].uri@);
            }
            out.push((p, w));
            proof {
                let nb = NamespaceBinding { prefix: s[0].0, namespace: s[0].1 };
                assert(nbs_v(out@) =~= nbs_v(o0).push(nb));
                assert(in_scope(s) == seq![nb] + in_scope(s.drop_first()));
                assert(nbs_v(out@) + in_scope(e.subrange(k + 1, n)) =~= nbs_v(o0) + in_scope(s));
                assert(plen(ov(p)) == plen(s[0].0));
                cost = cost + c1 + c2 + 2;
            }
        } else {
            proof {
                assert(in_scope(s) == in_scope(s.drop_first()));
                cost = cost + 1;
            }
        }
        k += 1;
    }
    (out, Ghost(cost))
}

// --- Names ------------------------------------------------------------------------------------------

/// What reading a `QName` `q` as a model name may cost, with `m` prefixes and a scope weighing `b`.
pub open spec fn qn_cost(m: nat, b: nat, q: Seq<u32>) -> nat {
    (clog(m) + 1) * (q.len() + 4) + 9 * q.len() + 4 * b + 80
}

/// The namespace name of the binding at `x` on the stack, if there is one.
fn uri_at(env: &[Bx], x: usize) -> (r: (Option<Vec<u32>>, Ghost<nat>))
    ensures
        x < env@.len() ==> ov(r.0) == Some(env@[x as int].uri@),
        x >= env@.len() ==> r.0 is None,
        r.1@ <= 4 * (if x < env@.len() {
            env@[x as int].uri@.len()
        } else {
            0
        }) + 17,
{
    if x < env.len() {
        let (w, Ghost(c)) = crate::rtext::copy_span(env[x].uri.as_slice(), 0, env[x].uri.len());
        proof {
            assert(w@ =~= env@[x as int].uri@);
        }
        (Some(w), Ghost(c + 1))
    } else {
        (None, Ghost(1))
    }
}

/// **The model name of the `QName` `q`** (`namespaces::ns_name`): split at its first colon, a
/// prefix's binding found in the table and looked up on the stack, an unprefixed element name's the
/// default namespace's.
#[verifier::rlimit(100)]
pub fn qname_model(tb: &Names, env: &[Bx], cur: &[usize], q: &[u32], elem: bool) -> (r: (NameX, Ghost<nat>))
    requires
        tab_ok(tb),
        env_ok(env@, cur@, tb.v@.len()),
        ns_p_qname()(q@),
    ensures
        name_v(r.0) == ns_name(envv(tb.u@, tb.v@, env@), q@, elem),
        r.1@ <= qn_cost(tb.v@.len() as nat, bsz(envv(tb.u@, tb.v@, env@)), q@),
{
    let ghost u = tb.u@;
    let ghost v = tb.v@;
    let ghost e = envv(u, v, env@);
    let ghost n = env@.len() as int;
    let m = tb.v.len();
    let (c, Ghost(c0)) = crate::nsname::colon_from(q, 0, q.len());
    proof {
        assert(crate::nsq::first_colon_at(q@, c as int));
        crate::nsq::lemma_split(q@, c as int);
        assert(env@.subrange(0, n) =~= env@);
        lemma_lookup(u, v, env@, n);
        crate::sortnames::lemma_clog_mono(0, 0);
    }
    if c == q.len() {
        proof {
            assert forall|p: Seq<u32>, l: Seq<u32>| !#[trigger] qname_parts(q@, Some(p), l) by {
                if qname_parts(q@, Some(p), l) {
                    pruvo_spec::interp::namespaces::lemma_qname_parts_unique(q@, Some(p), l, None, q@);
                }
            }
        }
        let (local, Ghost(c1)) = crate::rtext::copy_span(q, 0, q.len());
        let (ns, Ghost(c2)) = if elem {
            let d = cur[m];
            proof {
                assert(d == at(last_of(env@, m, n)));
                lemma_last_of(env@, m, n);
                if d < env@.len() {
                    assert(e[d as int] == bview(u, v, env@[d as int]));
                    lemma_bsz_at(e, d as int);
                }
            }
            if d < env.len() && !env[d].uri.is_empty() {
                uri_at(env, d)
            } else {
                (None, Ghost(1nat))
            }
        } else {
            (None, Ghost(1nat))
        };
        proof {
            assert(local@ =~= q@);
            assert(c2 <= 4 * bsz(e) + 17);
        }
        return (NameX { namespace: ns, local, prefix: None }, Ghost(c0 + c1 + c2 + 1));
    }
    let ghost p = q@.subrange(0, c as int);
    let ghost l = q@.subrange(c + 1, q@.len() as int);
    proof {
        assert forall|p2: Seq<u32>, l2: Seq<u32>| #[trigger] qname_parts(q@, Some(p2), l2) implies p2 == p && l2 == l by {
            pruvo_spec::interp::namespaces::lemma_qname_parts_unique(q@, Some(p2), l2, Some(p), l);
        }
        assert(qname_parts(q@, Some(p), l));
    }
    let (fp, Ghost(c3)) = crate::entdecl::find_pos(tb.u.as_slice(), tb.v.as_slice(), tb.s.as_slice(), q, 0, c);
    let (ns, Ghost(c4)) = match fp {
        Some(x) => {
            let d = cur[x];
            proof {
                assert(nm(u, v, x as int) == p);
                assert(d == at(last_of(env@, x, n)));
                lemma_last_of(env@, x, n);
                if d < env@.len() {
                    assert(e[d as int] == bview(u, v, env@[d as int]));
                    lemma_bsz_at(e, d as int);
                }
            }
            uri_at(env, d)
        },
        None => (None, Ghost(1nat)),
    };
    let (pre, Ghost(c5)) = crate::rtext::copy_span(q, 0, c);
    let (local, Ghost(c6)) = crate::rtext::copy_span(q, c + 1, q.len());
    proof {
        assert(ov(ns) == lookup(e, Some(p)));
        assert(c3 <= (clog(m as nat) + 1) * (q@.len() + 4) + 1) by (nonlinear_arith)
            requires
                c3 <= (clog(m as nat) + 1) * (c - 0 + 4) + 1,
                c <= q@.len(),
        ;
        assert(c4 <= 4 * bsz(e) + 17);
    }
    (NameX { namespace: ns, local, prefix: Some(pre) }, Ghost(c0 + c3 + c4 + c5 + c6 + 1))
}

// --- Attributes ----------------------------------------------------------------------------------------

/// What reading the attributes `a[..k]` as model attributes may cost, with `m` prefixes and a scope
/// weighing `b`: each name and the copy of each value.
pub open spec fn acost(m: nat, b: nat, a: Seq<RawAttribute>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        acost(m, b, a, k - 1) + qn_cost(m, b, a[k - 1].name) + 4 * a[k - 1].value.len() + 240
    }
}

/// `acost` grows with the scope's weight.
pub proof fn lemma_acost_mono(m: nat, b1: nat, b2: nat, a: Seq<RawAttribute>, k: int)
    requires
        b1 <= b2,
    ensures
        acost(m, b1, a, k) <= acost(m, b2, a, k),
    decreases k,
{
    if k > 0 {
        lemma_acost_mono(m, b1, b2, a, k - 1);
    }
}

/// The model attributes of `a[..k+1]` are those of `a[..k]` and, by its kind, `a[k]`'s.
proof fn lemma_atts_step(e: Seq<Binding>, a: Seq<RawAttribute>, k: int)
    requires
        0 <= k < a.len(),
    ensures
        ns_attributes(e, a.subrange(0, k + 1)) == if ns_decl(a[k].name) is None {
            ns_attributes(e, a.subrange(0, k)).push(ns_attribute(e, a[k]))
        } else {
            ns_attributes(e, a.subrange(0, k))
        },
        ns_decl_attributes(e, a.subrange(0, k + 1)) == if ns_decl(a[k].name) is Some {
            ns_decl_attributes(e, a.subrange(0, k)).push(ns_attribute(e, a[k]))
        } else {
            ns_decl_attributes(e, a.subrange(0, k))
        },
{
    assert(a.subrange(0, k + 1).drop_last() =~= a.subrange(0, k));
    assert(a.subrange(0, k + 1).last() == a[k]);
}

/// The model name of a namespace declaration (`namespaces::decl_name`): `xmlns` in its namespace,
/// with the prefix it declares, if any, as its local part.
fn decl_model(k: &NsK, n: &[u32], is_default: bool) -> (r: (NameX, Ghost<nat>))
    requires
        k_ok(k),
        is_default ==> n@ == str("xmlns"),
        !is_default ==> xp(n@),
    ensures
        name_v(r.0) == decl_name(if is_default {
            None
        } else {
            Some(n@.subrange(6, n@.len() as int))
        }),
        r.1@ <= 4 * n@.len() + 200,
{
    proof {
        reveal_strlit("xmlns");
        reveal_strlit("http://www.w3.org/2000/xmlns/");
    }
    let (ns, Ghost(c1)) = crate::rtext::copy_span(k.xmlns_ns.as_slice(), 0, k.xmlns_ns.len());
    let (x, Ghost(c2)) = crate::rtext::copy_span(k.xmlns.as_slice(), 0, k.xmlns.len());
    proof {
        assert(ns@ =~= k.xmlns_ns@);
        assert(x@ =~= k.xmlns@);
    }
    if is_default {
        (NameX { namespace: Some(ns), local: x, prefix: None }, Ghost(c1 + c2 + 1))
    } else {
        let (p, Ghost(c3)) = crate::rtext::copy_span(n, 6, n.len());
        (NameX { namespace: Some(ns), local: p, prefix: Some(x) }, Ghost(c1 + c2 + c3 + 1))
    }
}

/// **The model attributes of a start tag's attributes `atts`** (`namespaces::ns_attributes`), and its
/// namespace declarations as model attributes (`ns_decl_attributes`), in order, with the scope that
/// already holds its declarations.
#[verifier::rlimit(100)]
pub fn att_models(tb: &Names, k: &NsK, env: &[Bx], cur: &[usize], atts: &[AttX]) -> (r: (Vec<AttributeX>, Vec<AttributeX>, Ghost<nat>))
    requires
        tab_ok(tb),
        k_ok(k),
        env_ok(env@, cur@, tb.v@.len()),
        forall|i: int| 0 <= i < atts@.len() ==> ns_p_qname()(#[trigger] attxs(atts@)[i].name),
    ensures
        atts_v(r.0@) == ns_attributes(envv(tb.u@, tb.v@, env@), attxs(atts@)),
        atts_v(r.1@) == ns_decl_attributes(envv(tb.u@, tb.v@, env@), attxs(atts@)),
        r.2@ <= acost(tb.v@.len() as nat, bsz(envv(tb.u@, tb.v@, env@)), attxs(atts@), atts@.len() as int) + 1,
{
    let ghost e = envv(tb.u@, tb.v@, env@);
    let ghost a = attxs(atts@);
    let ghost m = tb.v@.len() as nat;
    let ghost b = bsz(e);
    let mut pa: Vec<AttributeX> = Vec::new();
    let mut da: Vec<AttributeX> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = 1;
    proof {
        assert(a.subrange(0, 0) =~= Seq::<RawAttribute>::empty());
        assert(atts_v(pa@) =~= Seq::<pruvo_spec::model::Attribute>::empty());
        assert(atts_v(da@) =~= Seq::<pruvo_spec::model::Attribute>::empty());
    }
    while i < atts.len()
        invariant
            e == envv(tb.u@, tb.v@, env@),
            a == attxs(atts@),
            a.len() == atts@.len(),
            m == tb.v@.len(),
            b == bsz(e),
            tab_ok(tb),
            k_ok(k),
            env_ok(env@, cur@, m),
            forall|j: int| 0 <= j < atts@.len() ==> ns_p_qname()(#[trigger] attxs(atts@)[j].name),
            i <= atts@.len(),
            atts_v(pa@) == ns_attributes(e, a.subrange(0, i as int)),
            atts_v(da@) == ns_decl_attributes(e, a.subrange(0, i as int)),
            cost <= acost(m, b, a, i as int) + 1,
        decreases atts@.len() - i,
    {
        let n = &atts[i].0;
        let val = &atts[i].1;
        let sp = atts[i].2;
        let ghost p0 = pa@;
        let ghost d0 = da@;
        proof {
            assert(a[i as int] == pruvo_spec::interp::attrs::attx(atts@[i as int]));
            assert(a[i as int].name == n@ && a[i as int].value == val@ && a[i as int].specified == sp);
            assert(ns_p_qname()(a[i as int].name));
            lemma_atts_step(e, a, i as int);
            crate::nsq::lemma_ns_decl(n@);
            reveal_strlit("xmlns");
        }
        let is_default = n.len() == 5 && n[0] == 0x78 && n[1] == 0x6D && n[2] == 0x6C && n[3] == 0x6E && n[4] == 0x73;
        let is_pref = n.len() >= 6 && n[0] == 0x78 && n[1] == 0x6D && n[2] == 0x6C && n[3] == 0x6E && n[4] == 0x73 && n[5]
            == 0x3A;
        proof {
            assert(is_default == (n@ == str("xmlns"))) by {
                if is_default {
                    assert(n@ =~= str("xmlns"));
                }
            }
            assert(is_pref == xp(n@));
        }
        let (value, Ghost(c1)) = crate::rtext::copy_span(val.as_slice(), 0, val.len());
        proof {
            assert(value@ =~= val@);
        }
        if is_default || is_pref {
            let (name, Ghost(c2)) = decl_model(k, n.as_slice(), is_default);
            da.push(AttributeX { name, value, specified: sp });
            proof {
                assert(atts_v(da@) =~= atts_v(d0).push(ns_attribute(e, a[i as int])));
                assert(c2 <= qn_cost(m, b, n@) + 200);
                cost = cost + c1 + c2 + 2;
            }
        } else {
            let (name, Ghost(c2)) = qname_model(tb, env, cur, n.as_slice(), false);
            pa.push(AttributeX { name, value, specified: sp });
            proof {
                assert(atts_v(pa@) =~= atts_v(p0).push(ns_attribute(e, a[i as int])));
                cost = cost + c1 + c2 + 2;
            }
        }
        i += 1;
    }
    proof {
        assert(a.subrange(0, a.len() as int) =~= a);
    }
    (pa, da, Ghost(cost))
}

// --- The pass ------------------------------------------------------------------------------------------

/// What the pass may cost on the events `e[..i]`, with `m` prefixes, `mu` namespace names and scopes
/// that weigh no more than `b`: each start tag's declarations, names and bindings in scope, the copy
/// of each text, comment and processing instruction, and a few steps an event.
pub open spec fn pk(m: nat, mu: nat, b: nat, e: Seq<TEvent>, i: int) -> nat
    decreases i,
{
    if i <= 0 {
        0
    } else {
        pk(m, mu, b, e, i - 1) + 8 + match e[i - 1] {
            TEvent::Start(n, a) => crate::nstag::decl_cost(m, mu, a, a.len() as int) + qn_cost(m, b, n) + acost(m, b, a, a.len() as int)
                + 44 * b + a.len() + 8,
            TEvent::Text(t) => 4 * t.len() + 20,
            TEvent::Comment(c) => 4 * c.len() + 20,
            TEvent::Pi(t, d) => 4 * t.len() + 4 * d.len() + 40,
            TEvent::End => 0,
        }
    }
}

/// The model events `out` with one more.
proof fn lemma_mevs_push(out: Seq<MEventX>, x: MEventX)
    ensures
        mevs(out.push(x)) == mevs(out).push(mev_v(x)),
{
    assert(mevs(out.push(x)) =~= mevs(out).push(mev_v(x)));
}

/// What the pass returns: the model events, the cost, and the tables' sizes.
pub type NsOut = (Vec<MEventX>, Ghost<nat>, Ghost<nat>, Ghost<nat>);

/// **Namespace processing over the events `v`** of a tree whose names are `QName`s: `r.0` stands for
/// `interp::namespaces::ns_out` of them from `xml`'s binding, the spec's model events of the tree.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
#[allow(non_shorthand_field_patterns)]
pub fn ns_pass(v: &[EventX]) -> (r: NsOut)
    requires
        vsz(evv(v@), v@.len() as int) + 64 < UMAX,
        ev_ok(qnames_check(), root_env(), Seq::empty(), evv(v@)),
    ensures
        mevs(r.0@) == ns_out(root_env(), Seq::empty(), evv(v@)),
        r.2@ <= vsz(evv(v@), v@.len() as int) + 1,
        r.3@ <= vsz(evv(v@), v@.len() as int) + 1,
        r.1@ <= setup_cost(vsz(evv(v@), v@.len() as int)) + pk(r.2@, r.3@, vsz(evv(v@), v@.len() as int) + 40, evv(v@), v@.len() as int)
            + 1,
{
    hide(env_ok);
    hide(tab_ok);
    hide(uids_ok);
    hide(k_ok);
    hide(tabs_have);
    hide(envv);
    hide(ev_ok);
    hide(ns_out);
    hide(acost);
    hide(qn_cost);
    hide(crate::nstag::decl_cost);
    let ghost all = evv(v@);
    let ghost len = v@.len() as int;
    let ghost w = vsz(all, len);
    let ghost bb = w + 40;
    let (st, Ghost(c0)) = ns_setup(v);
    let NsSetup { tb, ut, k, mut env, mut cur } = st;
    let ghost m = tb.v@.len() as nat;
    let ghost mu = ut.v@.len() as nat;
    let mut out: Vec<MEventX> = Vec::new();
    let mut marks: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = c0;
    proof {
        assert(all.subrange(0, len) =~= all);
        assert(mv(marks@) =~= Seq::<nat>::empty());
        assert(mevs(out@) =~= Seq::<MEvent>::empty());
        lemma_bsz_root();
        assert(ns_out(root_env(), Seq::empty(), all) == mevs(out@) + ns_out(envv(tb.u@, tb.v@, env@), mv(marks@), all.subrange(0, len)));
    }
    while i < v.len()
        invariant
            all == evv(v@),
            len == v@.len(),
            all.len() == len,
            w == vsz(all, len),
            bb == w + 40,
            w + 64 < UMAX,
            m == tb.v@.len(),
            mu == ut.v@.len(),
            m <= w + 1,
            mu <= w + 1,
            tab_ok(&tb),
            tab_ok(&ut),
            ut.v@.len() < UMAX,
            k_ok(&k),
            tabs_have(&tb, &ut, all),
            i <= len,
            env_ok(env@, cur@, m),
            uids_ok(&ut, env@),
            env@.len() <= vsz(all, i as int) + 1,
            bsz(envv(tb.u@, tb.v@, env@)) <= vsz(all, i as int) + 40,
            forall|q: int| 0 <= q < marks@.len() ==> #[trigger] marks@[q] <= env@.len(),
            forall|q1: int, q2: int| 0 <= q1 < q2 < marks@.len() ==> #[trigger] marks@[q1] <= #[trigger] marks@[q2],
            ns_out(root_env(), Seq::empty(), all) == mevs(out@) + ns_out(envv(tb.u@, tb.v@, env@), mv(marks@), all.subrange(i as int, len)),
            ev_ok(qnames_check(), envv(tb.u@, tb.v@, env@), mv(marks@), all.subrange(i as int, len)),
            cost + env@.len() <= c0 + 1 + pk(m, mu, bb, all, i as int),
        decreases len - i,
    {
        let ghost e = envv(tb.u@, tb.v@, env@);
        let ghost mk = mv(marks@);
        let ghost s = all.subrange(i as int, len);
        let ghost s1 = all.subrange(i + 1, len);
        let ghost o0 = out@;
        proof {
            assert(s.subrange(1, s.len() as int) =~= s1);
            assert(s[0] == all[i as int]);
            assert(all[i as int] == pruvo_spec::interp::build::ev_view(v@[i as int]));
            assert(vsz(all, i + 1) >= vsz(all, i as int) + 1);
            assert(vsz(all, i + 1) <= w) by {
                lemma_vsz_mono(all, i + 1, len);
            }
            reveal_with_fuel(ns_out, 1);
        }
        match &v[i] {
            EventX::Start(n, a) => {
                let ghost ra = attxs(a@);
                let ghost e2 = e + decls_of(ra);
                proof {
                    assert(s[0] == TEvent::Start(n@, ra));
                    lemma_ev_start(qnames_check(), e, mk, s, n@, ra);
                    assert(pruvo_spec::namespaces::qnames_at(e2, n@, ra));
                    assert(crate::nstag::atts_ok(&tb, ra)) by {
                        reveal(tabs_have);
                        assert(all[i as int] is Start && all[i as int]->Start_1 == ra);
                    }
                    assert(crate::nstag::vals_ok(&ut, ra)) by {
                        reveal(tabs_have);
                        assert(all[i as int] is Start && all[i as int]->Start_1 == ra);
                    }
                    assert(vsz(all, i + 1) == vsz(all, i as int) + 1 + avsz(ra, ra.len() as int));
                    lemma_alen(ra, ra.len() as int);
                    assert(pk(m, mu, bb, all, i + 1) == pk(m, mu, bb, all, i as int) + 8 + crate::nstag::decl_cost(m, mu, ra, ra.len() as int)
                        + qn_cost(m, bb, n@) + acost(m, bb, ra, ra.len() as int) + 44 * bb + ra.len() + 8);
                }
                let mark = env.len();
                let Ghost(c1) = crate::nstag::declare(&tb, &ut, &mut env, &mut cur, a.as_slice());
                proof {
                    assert(envv(tb.u@, tb.v@, env@) == e2);
                    assert(ra.subrange(0, ra.len() as int) =~= ra);
                    lemma_bsz_decls(ra, ra.len() as int);
                    lemma_bsz_cat(e, decls_of(ra));
                    assert(bsz(e2) <= vsz(all, i + 1) + 40);
                    assert(bsz(e2) <= bb);
                    lemma_bsz_len(e2);
                    assert(e2.len() == env@.len()) by {
                        reveal(envv);
                    }
                    assert forall|j: int| 0 <= j < ra.len() implies ns_p_qname()(#[trigger] attxs(a@)[j].name) by {
                        assert(ra[j].name == attxs(a@)[j].name);
                    }
                }
                let (name, Ghost(c2)) = qname_model(&tb, env.as_slice(), cur.as_slice(), n.as_slice(), true);
                let (pa, da, Ghost(c3)) = att_models(&tb, &k, env.as_slice(), cur.as_slice(), a.as_slice());
                let (sc, Ghost(c4)) = scope_model(&tb, env.as_slice(), cur.as_slice());
                out.push(MEventX::Start(name, pa, da, sc));
                marks.push(mark);
                proof {
                    assert(mark as nat == e.len()) by {
                        reveal(envv);
                    }
                    assert(mv(marks@) =~= mk.push(e.len()));
                    lemma_mevs_push(o0, out@.last());
                    assert(out@ =~= o0.push(out@.last()));
                    assert(ns_out(e, mk, s) == seq![
                        MEvent::Start(ns_name(e2, n@, true), ns_attributes(e2, ra), ns_decl_attributes(e2, ra), in_scope(e2)),
                    ] + ns_out(e2, mk.push(e.len()), s1));
                    assert(mevs(out@) + ns_out(e2, mv(marks@), s1) =~= mevs(o0) + ns_out(e, mk, s));
                    reveal(qn_cost);
                    assert(qn_cost(m, bsz(e2), n@) <= qn_cost(m, bb, n@));
                    lemma_acost_mono(m, bsz(e2), bb, ra, ra.len() as int);
                    assert(c4 <= 44 * bb + 1);
                    assert(env@.len() <= mark + ra.len());
                    assert(env@.len() <= vsz(all, i + 1) + 1);
                    cost = cost + c1 + c2 + c3 + c4 + 3;
                }
            },
            EventX::End => {
                proof {
                    assert(s[0] == TEvent::End);
                    lemma_ev_end(qnames_check(), e, mk, s);
                    assert(pk(m, mu, bb, all, i + 1) == pk(m, mu, bb, all, i as int) + 8);
                }
                out.push(MEventX::End);
                proof {
                    lemma_mevs_push(o0, MEventX::End);
                }
                let ghost mk0 = marks@;
                if let Some(top) = marks.pop() {
                    let ghost env0 = env@;
                    proof {
                        assert(forall|q: int| 0 <= q < mk0.len() - 1 ==> #[trigger] mk0[q] <= mk0[mk0.len() - 1]);
                    }
                    let Ghost(c1) = unbind_to(&mut env, &mut cur, top, Ghost(m));
                    proof {
                        assert(env@ == env0.subrange(0, top as int));
                        assert(uids_ok(&ut, env@)) by {
                            reveal(uids_ok);
                            assert forall|q: int| 0 <= q < env@.len() implies env@[q] == env0[q] by {}
                        }
                        assert(e.len() == env0.len()) by {
                            reveal(envv);
                        }
                        assert(marks@ =~= mk0.drop_last());
                        assert forall|q: int| 0 <= q < marks@.len() implies #[trigger] marks@[q] <= env@.len() by {
                            assert(marks@[q] == mk0[q]);
                        }
                        assert forall|q1: int, q2: int| 0 <= q1 < q2 < marks@.len() implies #[trigger] marks@[q1] <= #[trigger] marks@[q2] by {
                            assert(marks@[q1] == mk0[q1] && marks@[q2] == mk0[q2]);
                        }
                        assert(mv(marks@) =~= mk.drop_last());
                        assert(mk.last() == top as nat);
                        lemma_envv_prefix(tb.u@, tb.v@, env0, top as int);
                        assert(envv(tb.u@, tb.v@, env@) == e.subrange(0, top as int));
                        lemma_bsz_prefix(e, top as int);
                        assert(ns_out(e, mk, s) == seq![MEvent::End] + ns_out(e.subrange(0, top as int), mk.drop_last(), s1));
                        assert(mevs(out@) + ns_out(envv(tb.u@, tb.v@, env@), mv(marks@), s1) =~= mevs(o0) + ns_out(e, mk, s));
                        cost = cost + c1 + 2;
                    }
                } else {
                    proof {
                        assert(mk.len() == 0);
                        assert(ns_out(e, mk, s) == seq![MEvent::End] + ns_out(e, mk, s1));
                        assert(mevs(out@) + ns_out(e, mk, s1) =~= mevs(o0) + ns_out(e, mk, s));
                        cost = cost + 2;
                    }
                }
            },
            EventX::Text(t) => {
                proof {
                    assert(s[0] == TEvent::Text(t@));
                    lemma_ev_other(qnames_check(), e, mk, s);
                    assert(pk(m, mu, bb, all, i + 1) == pk(m, mu, bb, all, i as int) + 8 + 4 * t@.len() + 20);
                }
                if !t.is_empty() {
                    let (c, Ghost(c1)) = crate::rtext::copy_span(t.as_slice(), 0, t.len());
                    proof {
                        assert(c@ =~= t@);
                    }
                    out.push(MEventX::Text(c));
                    proof {
                        lemma_mevs_push(o0, out@.last());
                        assert(mevs(out@) + ns_out(e, mk, s1) =~= mevs(o0) + ns_out(e, mk, s));
                        cost = cost + c1 + 2;
                    }
                } else {
                    proof {
                        cost = cost + 1;
                    }
                }
            },
            EventX::Comment(c) => {
                proof {
                    assert(s[0] == TEvent::Comment(c@));
                    lemma_ev_other(qnames_check(), e, mk, s);
                    assert(pk(m, mu, bb, all, i + 1) == pk(m, mu, bb, all, i as int) + 8 + 4 * c@.len() + 20);
                }
                let (x, Ghost(c1)) = crate::rtext::copy_span(c.as_slice(), 0, c.len());
                proof {
                    assert(x@ =~= c@);
                }
                out.push(MEventX::Comment(x));
                proof {
                    lemma_mevs_push(o0, out@.last());
                    assert(mevs(out@) + ns_out(e, mk, s1) =~= mevs(o0) + ns_out(e, mk, s));
                    cost = cost + c1 + 2;
                }
            },
            EventX::Pi(t, d) => {
                proof {
                    assert(s[0] == TEvent::Pi(t@, d@));
                    lemma_ev_other(qnames_check(), e, mk, s);
                    assert(pk(m, mu, bb, all, i + 1) == pk(m, mu, bb, all, i as int) + 8 + 4 * t@.len() + 4 * d@.len() + 40);
                }
                let (x, Ghost(c1)) = crate::rtext::copy_span(t.as_slice(), 0, t.len());
                let (y, Ghost(c2)) = crate::rtext::copy_span(d.as_slice(), 0, d.len());
                proof {
                    assert(x@ =~= t@);
                    assert(y@ =~= d@);
                }
                out.push(MEventX::Pi(x, y));
                proof {
                    lemma_mevs_push(o0, out@.last());
                    assert(mevs(out@) + ns_out(e, mk, s1) =~= mevs(o0) + ns_out(e, mk, s));
                    cost = cost + c1 + c2 + 2;
                }
            },
        }
        i += 1;
    }
    proof {
        assert(all.subrange(len, len) =~= Seq::<TEvent>::empty());
        reveal_with_fuel(ns_out, 1);
        assert(mevs(out@) + Seq::<MEvent>::empty() =~= mevs(out@));
    }
    (out, Ghost(cost), Ghost(m), Ghost(mu))
}

/// **The model element of the tree `e`, as events** (`namespaces::ns_root`), from its events `v`,
/// when its names are `QName`s (`namespaces::tree_qnames`).
pub fn ns_root_of(v: &[EventX], Ghost(e): Ghost<pruvo_spec::tree::RawElement>) -> (r: NsOut)
    requires
        evv(v@) == pruvo_spec::interp::content::ser_node(pruvo_spec::tree::RawNode::Element(e)),
        pruvo_spec::namespaces::tree_qnames(e),
        vsz(evv(v@), v@.len() as int) + 64 < UMAX,
    ensures
        mevs(r.0@) == ser_mnode(pruvo_spec::model::Node::Element(pruvo_spec::namespaces::ns_root(e))),
        r.2@ <= vsz(evv(v@), v@.len() as int) + 1,
        r.3@ <= vsz(evv(v@), v@.len() as int) + 1,
        r.1@ <= setup_cost(vsz(evv(v@), v@.len() as int)) + pk(r.2@, r.3@, vsz(evv(v@), v@.len() as int) + 40, evv(v@), v@.len() as int)
            + 1,
{
    proof {
        lemma_ev_tree(qnames_check(), evv(v@), e);
        let n = pruvo_spec::tree::RawNode::Element(e);
        pruvo_spec::interp::namespaces::lemma_ns_out_elem(root_env(), Seq::empty(), e, Seq::empty());
        assert(pruvo_spec::interp::content::ser_node(n) + Seq::<TEvent>::empty() =~= pruvo_spec::interp::content::ser_node(n));
        reveal_with_fuel(ns_out, 1);
        let me = ser_mnode(pruvo_spec::model::Node::Element(pruvo_spec::namespaces::ns_root(e)));
        assert(me + Seq::<MEvent>::empty() =~= me);
    }
    ns_pass(v)
}

} // verus!
