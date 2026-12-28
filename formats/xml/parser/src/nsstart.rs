//! **A start tag, for the four namespace constraints** (NS §3, §5, §6.3): its declarations bound
//! innermost (`nstag::declare`), then each constraint at the tag, with the scope it and its content
//! see: Reserved Prefixes and No Prefix Undeclaring on its declarations (`nscheck::decl_checks`),
//! Prefix Declared on its name and its attributes' (`nscheck::declared`), and Attributes Unique by
//! sorted keys (`nsuniq`).

use crate::badnames::Names;
use crate::nscheck::*;
use crate::nsenv::*;
#[cfg(verus_only)]
use crate::nstag::{atts_ok, decl_cost, tab_ok, uids_ok, vals_ok};
#[cfg(verus_only)]
use crate::nsuniq::{UMAX, key_cost, ksz};
#[cfg(verus_only)]
use crate::sortnames::{clog, sort_bound, wrange};
use pruvo_xml_spec::interp::attrs::AttX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::attrs::attxs;
use pruvo_xml_spec::namespaces::Binding;
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::{decls_of, ns_p_qname, nsc_check, prefix_declared};
#[cfg(verus_only)]
use pruvo_xml_spec::tree::RawAttribute;
use vstd::prelude::*;

verus! {

/// What Prefix Declared may cost on the name `q`, with `m` prefixes.
pub open spec fn dcl(m: nat, q: Seq<u32>) -> nat {
    (clog(m) + 1) * (q.len() + 4) + q.len() + 20
}

/// What Prefix Declared may cost on the names of the attributes `a[..k]`.
pub open spec fn dsum(m: nat, a: Seq<RawAttribute>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        dsum(m, a, k - 1) + dcl(m, a[k - 1].name) + 1
    }
}

/// What a start tag with the name `n` and the attributes `a` may cost, with `m` prefixes and `mu`
/// namespace names in the tables.
pub open spec fn tag_cost(m: nat, mu: nat, n: Seq<u32>, a: Seq<RawAttribute>) -> nat {
    let l = a.len() as int;
    decl_cost(m, mu, a, l) + 90 * a.len() + dcl(m, n) + dsum(m, a, l) + key_cost(m, a, l) + sort_bound(
        (ksz(a, l) + 2 * a.len()) as nat,
        a.len(),
    ) + ksz(a, l) + 4 * a.len() + 12
}

/// Sorting fewer or shorter names costs no more.
pub proof fn lemma_sort_mono(w1: nat, m1: nat, w2: nat, m2: nat)
    requires
        w1 <= w2,
        m1 <= m2,
    ensures
        sort_bound(w1, m1) <= sort_bound(w2, m2),
{
    crate::sortnames::lemma_clog_mono(m1, m2);
    let c1 = clog(m1) + 1;
    let c2 = clog(m2) + 1;
    assert(20 * (w1 + m1) * c1 <= 20 * (w2 + m2) * c2) by (nonlinear_arith)
        requires
            w1 + m1 <= w2 + m2,
            0 <= c1 <= c2,
    ;
}

/// **Attributes Unique at a tag** (NS §6.3) with the attributes `atts`, in the scope `(env, cur)`
/// that stands for `e`: no two keys of expanded names are the same (`nsuniq`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
fn unique_at(tb: &Names, ut: &Names, env: &[Bx], cur: &[usize], atts: &[AttX], Ghost(n): Ghost<Seq<u32>>, Ghost(e): Ghost<Seq<Binding>>) -> (r: (
    bool,
    Ghost<nat>,
))
    requires
        tab_ok(tb),
        tab_ok(ut),
        0 < ut.v@.len() < UMAX,
        env_ok(env@, cur@, tb.v@.len()),
        uids_ok(ut, env@),
        e == envv(tb.u@, tb.v@, env@),
        atts_ok(tb, attxs(atts@)),
    ensures
        r.0 == pruvo_xml_spec::namespaces::nsc_attributes_unique_at(e, n, attxs(atts@)),
        r.1@ <= key_cost(tb.v@.len() as nat, attxs(atts@), atts@.len() as int) + sort_bound(
            (ksz(attxs(atts@), atts@.len() as int) + 2 * atts@.len()) as nat,
            atts@.len(),
        ) + ksz(attxs(atts@), atts@.len() as int) + 4 * atts@.len() + 3,
{
    hide(env_ok);
    hide(tab_ok);
    hide(atts_ok);
    hide(uids_ok);
    hide(crate::nsuniq::keys_ok);
    hide(crate::atts::names_distinct);
    hide(pruvo_xml_spec::namespaces::nsc_attributes_unique_at);
    hide(key_cost);
    hide(ksz);
    hide(sort_bound);
    hide(wrange);
    hide(envv);
    let ghost a = attxs(atts@);
    let ghost l = atts@.len() as int;
    let (kt, ks, Ghost(idx), Ghost(c3)) = crate::nsuniq::att_keys(tb, ut, env, cur, atts, Ghost(e));
    proof {
        assert(crate::sortnames::spans_ok(kt@, ks@, 0, ks@.len() as int)) by {
            reveal(crate::nsuniq::keys_ok);
        }
        assert(crate::nsptab::strict(ut.u@, ut.v@)) by {
            reveal(tab_ok);
        }
    }
    let (ok, Ghost(c4)) = crate::sortnames::distinct_names(kt.as_slice(), ks.as_slice(), 0, ks.len());
    proof {
        crate::nsuniq::lemma_keys_unique(ut.u@, ut.v@, e, n, a, kt@, ks@, idx);
        lemma_sort_mono(wrange(ks@, 0, ks@.len() as int), ks@.len(), (ksz(a, l) + 2 * a.len()) as nat, a.len());
    }
    (ok, Ghost(c3 + c4))
}

/// **The four namespace constraints at a start tag** named `n` with the attributes `atts`, in the
/// scope `(env, cur)` that stands for `e0`: the tag's declarations are bound, so that the scope
/// stands for `e0 + decls_of(atts)`, and `r.0` is whether each constraint holds at the tag in it.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
#[allow(clippy::too_many_arguments)]
pub fn start_tag(
    tb: &Names,
    ut: &Names,
    k: &NsK,
    env: &mut Vec<Bx>,
    cur: &mut Vec<usize>,
    n: &[u32],
    atts: &[AttX],
    Ghost(e0): Ghost<Seq<Binding>>,
) -> (r: ((bool, bool, bool, bool), Ghost<nat>))
    requires
        tab_ok(tb),
        tab_ok(ut),
        ut.v@.len() < UMAX,
        k_ok(k),
        env_ok(old(env)@, old(cur)@, tb.v@.len()),
        uids_ok(ut, old(env)@),
        e0 == envv(tb.u@, tb.v@, old(env)@),
        ns_p_qname()(n@),
        atts_ok(tb, attxs(atts@)),
        vals_ok(ut, attxs(atts@)),
        ut.v@.len() == 0 ==> crate::nsapart::tag_free(attxs(atts@)),
        old(env)@.len() + atts@.len() + 1 < NONE,
    ensures
        env_ok(final(env)@, final(cur)@, tb.v@.len()),
        uids_ok(ut, final(env)@),
        final(env)@.subrange(0, old(env)@.len() as int) == old(env)@,
        old(env)@.len() <= final(env)@.len() <= old(env)@.len() + atts@.len(),
        envv(tb.u@, tb.v@, final(env)@) == e0 + decls_of(attxs(atts@)),
        r.0.0 == nsc_check(0)(e0 + decls_of(attxs(atts@)), n@, attxs(atts@)),
        r.0.1 == nsc_check(1)(e0 + decls_of(attxs(atts@)), n@, attxs(atts@)),
        r.0.2 == nsc_check(2)(e0 + decls_of(attxs(atts@)), n@, attxs(atts@)),
        r.0.3 == nsc_check(3)(e0 + decls_of(attxs(atts@)), n@, attxs(atts@)),
        r.1@ <= tag_cost(tb.v@.len() as nat, ut.v@.len() as nat, n@, attxs(atts@)),
{
    hide(env_ok);
    hide(tab_ok);
    hide(atts_ok);
    hide(vals_ok);
    hide(uids_ok);
    hide(decls_of);
    hide(prefix_declared);
    hide(pruvo_xml_spec::namespaces::nsc_reserved_at);
    hide(pruvo_xml_spec::namespaces::nsc_no_prefix_undeclaring_at);
    hide(pruvo_xml_spec::namespaces::nsc_attributes_unique_at);
    hide(decl_cost);
    hide(key_cost);
    hide(ksz);
    hide(dsum);
    hide(sort_bound);
    hide(k_ok);
    hide(envv);
    hide(crate::nsapart::tag_free);
    let ghost a = attxs(atts@);
    let ghost m = tb.v@.len() as nat;
    let ghost mu = ut.v@.len() as nat;
    let ghost l = atts@.len() as int;
    let mark = env.len();
    let Ghost(c0) = crate::nstag::declare(tb, ut, env, cur, atts);
    let ghost e2 = e0 + decls_of(a);
    proof {
        assert(envv(tb.u@, tb.v@, env@) == e2);
        assert(e0.len() == mark) by {
            reveal(envv);
        }
        assert(e2.subrange(mark as int, e2.len() as int) =~= decls_of(a));
        crate::nscheck::lemma_decl_rules(tb.u@, tb.v@, env@, mark as int, e2, n@, a);
    }
    proof {
        assert(forall|i: int| 0 <= i < env@.len() ==> (#[trigger] env@[i]).pid <= tb.v@.len()) by {
            reveal(env_ok);
        }
    }
    let (r0, r2, Ghost(c1)) = decl_checks(tb, env.as_slice(), mark, k);
    let ok0 = r0 && !(n.len() >= 6 && n[0] == 0x78 && n[1] == 0x6D && n[2] == 0x6C && n[3] == 0x6E && n[4] == 0x73 && n[5] == 0x3A);
    // Prefix Declared on the name and on each attribute's.
    let (d0, Ghost(c2)) = declared(tb, Ghost(env@), cur.as_slice(), n, k);
    let mut ok1 = d0;
    let mut i: usize = 0;
    let ghost mut cd: nat = 0;
    proof {
        reveal(dsum);
    }
    while i < atts.len()
        invariant
            a == attxs(atts@),
            l == a.len(),
            m == tb.v@.len(),
            tab_ok(tb),
            k_ok(k),
            env_ok(env@, cur@, m),
            envv(tb.u@, tb.v@, env@) == e2,
            atts_ok(tb, a),
            i <= l,
            ok1 == (prefix_declared(e2, n@) && forall|j: int| 0 <= j < i ==> prefix_declared(e2, #[trigger] a[j].name)),
            cd <= dsum(m, a, i as int),
        decreases l - i,
    {
        let q = &atts[i].0;
        proof {
            assert(a[i as int] == pruvo_xml_spec::interp::attrs::attx(atts@[i as int]));
            assert(a[i as int].name == q@);
            assert(ns_p_qname()(q@)) by {
                reveal(atts_ok);
            }
        }
        let (di, Ghost(ci)) = declared(tb, Ghost(env@), cur.as_slice(), q.as_slice(), k);
        ok1 = ok1 && di;
        proof {
            reveal(dsum);
            assert(dsum(m, a, i + 1) == dsum(m, a, i as int) + dcl(m, q@) + 1);
            cd = cd + ci + 1;
        }
        i += 1;
    }
    // Attributes Unique by sorted keys, of two attributes or more; without the table of namespace
    // names, no two of the tag's names can have the same expanded name.
    let (ok3, Ghost(c3)) = if atts.len() < 2 {
        proof {
            reveal(pruvo_xml_spec::namespaces::nsc_attributes_unique_at);
        }
        (true, Ghost(0nat))
    } else if ut.v.is_empty() {
        proof {
            assert(forall|j: int| 0 <= j < a.len() ==> ns_p_qname()(#[trigger] a[j].name)) by {
                reveal(atts_ok);
            }
            crate::nsapart::lemma_free_unique(e2, n@, a);
        }
        (true, Ghost(0nat))
    } else {
        unique_at(tb, ut, env.as_slice(), cur.as_slice(), atts, Ghost(n@), Ghost(e2))
    };
    proof {
        assert(nsc_check(0)(e2, n@, a) == pruvo_xml_spec::namespaces::nsc_reserved_at(e2, n@, a));
        assert(nsc_check(1)(e2, n@, a) == pruvo_xml_spec::namespaces::nsc_prefix_declared_at(e2, n@, a));
        assert(nsc_check(2)(e2, n@, a) == pruvo_xml_spec::namespaces::nsc_no_prefix_undeclaring_at(e2, n@, a));
        assert(nsc_check(3)(e2, n@, a) == pruvo_xml_spec::namespaces::nsc_attributes_unique_at(e2, n@, a));
        assert(ok0 == (r0 && !crate::nsptab::xp(n@)));
        assert(env@.len() - mark <= l);
        reveal(tag_cost);
    }
    ((ok0, ok1, r2, ok3), Ghost(c0 + c1 + c2 + cd + c3 + 6))
}

} // verus!
