//! **A start tag in the namespace scope** (NS §6.1, for the namespace constraints, NS §5): its
//! declarations bound innermost, in order, so that the scope it and its content see is the spec's
//! `env + decls_of(atts)`.

use crate::badnames::Names;
#[cfg(verus_only)]
use crate::entdecl::in_list;
use crate::nsenv::*;
#[cfg(verus_only)]
use crate::nsptab::{strict, xp};
#[cfg(verus_only)]
use crate::sortnames::{clog, nm, sorted_perm, spans_ok};
use pruvo_xml_spec::interp::attrs::AttX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::attrs::attxs;
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::{decls_of, ns_p_qname};
#[cfg(verus_only)]
use pruvo_xml_spec::tree::RawAttribute;
use vstd::prelude::*;

verus! {

/// The table of declared prefixes: its names in strict order, searchable.
pub open spec fn tab_ok(tb: &Names) -> bool {
    &&& spans_ok(tb.u@, tb.v@, 0, tb.v@.len() as int)
    &&& sorted_perm(tb.u@, tb.v@, tb.s@, 0, tb.v@.len() as int)
    &&& strict(tb.u@, tb.v@)
    &&& tb.v@.len() + 1 < NONE
}

/// The attributes' names are `QName`s, and each prefix they declare is in the table.
pub open spec fn atts_ok(tb: &Names, a: Seq<RawAttribute>) -> bool {
    forall|k: int|
        0 <= k < a.len() ==> ns_p_qname()(#[trigger] a[k].name) && (xp(a[k].name) ==> in_list(
            tb.u@,
            tb.v@,
            a[k].name.subrange(6, a[k].name.len() as int),
        ))
}

/// What declaring the attributes `a[..k]` may cost, with `m` prefixes and `mu` namespace names in
/// the tables: per attribute, the test of its name, the two searches, the copy of its value and the
/// binding.
pub open spec fn decl_cost(m: nat, mu: nat, a: Seq<RawAttribute>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        decl_cost(m, mu, a, k - 1) + (clog(m) + 1) * (a[k - 1].name.len() + 4) + (clog(mu) + 1) * (a[k - 1].value.len() + 4)
            + 4 * a[k - 1].value.len() + 31
    }
}

/// Each binding's namespace name is the name of its index in the table `ut`, unless the table was
/// not built and is empty (`nsx::ns_tables`).
pub open spec fn uids_ok(ut: &Names, env: Seq<Bx>) -> bool {
    ut.v@.len() > 0 ==> forall|i: int| 0 <= i < env.len() ==> (#[trigger] env[i]).uid < ut.v@.len() && nm(ut.u@, ut.v@, env[i].uid as int) == env[i].uri@
}

/// The values the attributes declare are in the table `ut`, unless it was not built.
pub open spec fn vals_ok(ut: &Names, a: Seq<RawAttribute>) -> bool {
    ut.v@.len() > 0 ==> forall|k: int| 0 <= k < a.len() && crate::nsptab::dn(#[trigger] a[k].name) ==> in_list(ut.u@, ut.v@, a[k].value)
}

/// The attributes `a[..k+1]` declare what `a[..k]` do, and `a[k]`'s binding if it is one.
pub proof fn lemma_decls_step(a: Seq<RawAttribute>, k: int)
    requires
        0 <= k < a.len(),
    ensures
        decls_of(a.subrange(0, k + 1)) == match pruvo_xml_spec::namespaces::ns_decl(a[k].name) {
            Some(p) => decls_of(a.subrange(0, k)).push((p, a[k].value)),
            None => decls_of(a.subrange(0, k)),
        },
{
    assert(a.subrange(0, k + 1).drop_last() =~= a.subrange(0, k));
    assert(a.subrange(0, k + 1).last() == a[k]);
}

/// **Binds the declarations of the attributes `atts`**, in order, innermost: the scope is then the
/// spec's `env + decls_of(atts)`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn declare(tb: &Names, ut: &Names, env: &mut Vec<Bx>, cur: &mut Vec<usize>, atts: &[AttX]) -> (r: Ghost<nat>)
    requires
        tab_ok(tb),
        env_ok(old(env)@, old(cur)@, tb.v@.len()),
        atts_ok(tb, attxs(atts@)),
        tab_ok(ut),
        vals_ok(ut, attxs(atts@)),
        uids_ok(ut, old(env)@),
        old(env)@.len() + atts@.len() + 1 < NONE,
    ensures
        uids_ok(ut, final(env)@),
        env_ok(final(env)@, final(cur)@, tb.v@.len()),
        final(env)@.subrange(0, old(env)@.len() as int) == old(env)@,
        envv(tb.u@, tb.v@, final(env)@) == envv(tb.u@, tb.v@, old(env)@) + decls_of(attxs(atts@)),
        old(env)@.len() <= final(env)@.len() <= old(env)@.len() + atts@.len(),
        r@ <= decl_cost(tb.v@.len() as nat, ut.v@.len() as nat, attxs(atts@), atts@.len() as int) + 1,
{
    let ghost a = attxs(atts@);
    let ghost m = tb.v@.len() as nat;
    let ghost mu = ut.v@.len() as nat;
    let ghost e0 = env@;
    let ghost u = tb.u@;
    let ghost v = tb.v@;
    let mut k: usize = 0;
    let ghost mut cost: nat = 1;
    proof {
        assert(a.subrange(0, 0) =~= Seq::<RawAttribute>::empty());
        assert(envv(u, v, env@) =~= envv(u, v, e0) + decls_of(a.subrange(0, 0)));
        assert(env@.subrange(0, e0.len() as int) =~= e0);
    }
    while k < atts.len()
        invariant
            a == attxs(atts@),
            a.len() == atts@.len(),
            m == tb.v@.len(),
            u == tb.u@,
            v == tb.v@,
            tab_ok(tb),
            atts_ok(tb, a),
            mu == ut.v@.len(),
            tab_ok(ut),
            vals_ok(ut, a),
            uids_ok(ut, env@),
            k <= atts@.len(),
            e0.len() <= env@.len() <= e0.len() + k,
            e0.len() + atts@.len() + 1 < NONE,
            env_ok(env@, cur@, m),
            env@.subrange(0, e0.len() as int) == e0,
            envv(u, v, env@) == envv(u, v, e0) + decls_of(a.subrange(0, k as int)),
            cost <= decl_cost(m, mu, a, k as int) + 1,
        decreases atts@.len() - k,
    {
        let n = &atts[k].0;
        let val = &atts[k].1;
        let ghost ek = env@;
        proof {
            assert(a[k as int] == pruvo_xml_spec::interp::attrs::attx(atts@[k as int]));
            assert(a[k as int].name == n@ && a[k as int].value == val@);
            lemma_decls_step(a, k as int);
            crate::nsq::lemma_ns_decl(n@);
            reveal_strlit("xmlns");
        }
        let is_default = n.len() == 5 && n[0] == 0x78 && n[1] == 0x6D && n[2] == 0x6C && n[3] == 0x6E && n[4] == 0x73;
        let is_pref = n.len() >= 6 && n[0] == 0x78 && n[1] == 0x6D && n[2] == 0x6C && n[3] == 0x6E && n[4] == 0x73 && n[5]
            == 0x3A;
        proof {
            assert(is_default == (n@ == pruvo_xml_spec::grammar::str("xmlns"))) by {
                if is_default {
                    assert(n@ =~= pruvo_xml_spec::grammar::str("xmlns"));
                }
            }
            assert(is_pref == xp(n@));
        }
        if is_default || is_pref {
            let (pid, Ghost(c1)) = if is_default {
                (tb.v.len(), Ghost(0nat))
            } else {
                let (fp, Ghost(c)) = crate::entdecl::find_pos(tb.u.as_slice(), tb.v.as_slice(), tb.s.as_slice(), n.as_slice(), 6, n.len());
                proof {
                    assert(c <= (clog(m) + 1) * (n@.len() + 4) + 1) by (nonlinear_arith)
                        requires
                            c <= (clog(m) + 1) * (n@.len() - 6 + 4) + 1,
                            n@.len() >= 6,
                    ;
                }
                match fp {
                    Some(x) => (x, Ghost(c)),
                    None => {
                        proof {
                            assert(in_list(u, v, n@.subrange(6, n@.len() as int)));
                            assert(false);
                        }
                        (0, Ghost(c))
                    },
                }
            };
            let (copy, Ghost(c2)) = crate::rtext::copy_span(val.as_slice(), 0, val.len());
            proof {
                assert(copy@ =~= val@);
                assert(crate::nsptab::dn(n@));
                assert(ut.v@.len() > 0 ==> in_list(ut.u@, ut.v@, val@));
            }
            let (fu, Ghost(c4)) = crate::entdecl::find_pos(ut.u.as_slice(), ut.v.as_slice(), ut.s.as_slice(), val.as_slice(), 0, val.len());
            let uid = match fu {
                Some(y) => y,
                None => {
                    proof {
                        assert(val@.subrange(0, val@.len() as int) =~= val@);
                        assert(ut.v@.len() == 0);
                    }
                    0
                },
            };
            proof {
                assert(val@.subrange(0, val@.len() as int) =~= val@);
                assert(c4 <= (clog(mu) + 1) * (val@.len() + 4) + 1);
            }
            let ghost eb = env@;
            let Ghost(c3) = bind(env, cur, pid, std::rc::Rc::new(copy), uid, Ghost(m));
            proof {
                assert forall|i: int| ut.v@.len() > 0 && 0 <= i < env@.len() implies (#[trigger] env@[i]).uid < ut.v@.len() && nm(
                    ut.u@,
                    ut.v@,
                    env@[i].uid as int,
                ) == env@[i].uri@ by {
                    if i < eb.len() {
                        assert(env@.subrange(0, eb.len() as int)[i] == env@[i]);
                    }
                }
            }
            proof {
                assert(env@ =~= ek.push(env@.last()));
                assert(envv(u, v, env@) =~= envv(u, v, ek).push(bview(u, v, env@.last())));
                if is_default {
                    assert(bview(u, v, env@.last()) == (None::<Seq<u32>>, val@));
                } else {
                    assert(nm(u, v, pid as int) == n@.subrange(6, n@.len() as int));
                    assert(bview(u, v, env@.last()) == (Some(n@.subrange(6, n@.len() as int)), val@));
                }
                assert(envv(u, v, env@) =~= envv(u, v, e0) + decls_of(a.subrange(0, k + 1)));
                assert(env@.subrange(0, e0.len() as int) =~= ek.subrange(0, e0.len() as int));
                assert(c1 <= (clog(m) + 1) * (n@.len() + 4) + 1);
                cost = cost + c1 + c2 + c3 + c4 + 2;
            }
        } else {
            proof {
                assert(decls_of(a.subrange(0, k + 1)) == decls_of(a.subrange(0, k as int)));
                cost = cost + 2;
            }
        }
        proof {
            assert(decl_cost(m, mu, a, k + 1) == decl_cost(m, mu, a, k as int) + (clog(m) + 1) * (a[k as int].name.len() + 4)
                + (clog(mu) + 1) * (a[k as int].value.len() + 4) + 4 * a[k as int].value.len() + 31);
        }
        k += 1;
    }
    proof {
        assert(a.subrange(0, a.len() as int) =~= a);
    }
    Ghost(cost)
}

} // verus!
