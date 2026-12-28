//! **The namespace constraints at one start tag** (NS §3, §5), in the scope `nsenv` keeps: Reserved
//! Prefixes and Namespace Names and No Prefix Undeclaring on the tag's own declarations, and Prefix
//! Declared on a name, by one search in the declared-prefix table and one look at the innermost
//! binding.

use crate::badnames::Names;
use crate::nsenv::*;
#[cfg(verus_only)]
use crate::nstag::tab_ok;
#[cfg(verus_only)]
use crate::sortnames::nm;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::Binding;
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::{
    lookup, ns_p_qname, nsc_no_prefix_undeclaring_at, nsc_reserved_at, prefix_declared,
    qname_parts, reserved_ok, xml_ns, xmlns_ns,
};
#[cfg(verus_only)]
use pruvo_xml_spec::tree::RawAttribute;
use vstd::prelude::*;

verus! {

/// The reserved names: the prefixes `xml` and `xmlns` and their namespace names (NS §3).
pub struct NsK {
    pub xml: Vec<u32>,
    pub xmlns: Vec<u32>,
    pub xml_ns: Vec<u32>,
    pub xmlns_ns: Vec<u32>,
}

/// The reserved names are the spec's.
pub open spec fn k_ok(k: &NsK) -> bool {
    &&& k.xml@ == str("xml")
    &&& k.xmlns@ == str("xmlns")
    &&& k.xml_ns@ == xml_ns()
    &&& k.xmlns_ns@ == xmlns_ns()
}

/// **The reserved names.** Their 73 characters.
pub fn ns_consts() -> (r: (NsK, Ghost<nat>))
    ensures
        k_ok(&r.0),
        r.1@ == 73,
{
    let xml = vec![0x78, 0x6D, 0x6C];
    let xmlns = vec![0x78, 0x6D, 0x6C, 0x6E, 0x73];
    // http://www.w3.org/XML/1998/namespace
    let xns = vec![
        0x68, 0x74, 0x74, 0x70, 0x3A, 0x2F, 0x2F, 0x77, 0x77, 0x77, 0x2E, 0x77, 0x33, 0x2E, 0x6F, 0x72, 0x67, 0x2F, 0x58, 0x4D, 0x4C, 0x2F,
        0x31, 0x39, 0x39, 0x38, 0x2F, 0x6E, 0x61, 0x6D, 0x65, 0x73, 0x70, 0x61, 0x63, 0x65,
    ];
    // http://www.w3.org/2000/xmlns/
    let xsns = vec![
        0x68, 0x74, 0x74, 0x70, 0x3A, 0x2F, 0x2F, 0x77, 0x77, 0x77, 0x2E, 0x77, 0x33, 0x2E, 0x6F, 0x72, 0x67, 0x2F, 0x32, 0x30, 0x30, 0x30,
        0x2F, 0x78, 0x6D, 0x6C, 0x6E, 0x73, 0x2F,
    ];
    proof {
        reveal_strlit("xml");
        reveal_strlit("xmlns");
        reveal_strlit("http://www.w3.org/XML/1998/namespace");
        reveal_strlit("http://www.w3.org/2000/xmlns/");
        assert(xml@ =~= str("xml"));
        assert(xmlns@ =~= str("xmlns"));
        assert(xns@ =~= xml_ns());
        assert(xsns@ =~= xmlns_ns());
    }
    (NsK { xml, xmlns, xml_ns: xns, xmlns_ns: xsns }, Ghost(73))
}

/// Whether `t[a..b]` is `w`, at most `|w| + 2` steps.
fn is_word(t: &[u32], a: usize, b: usize, w: &[u32]) -> (r: (bool, Ghost<nat>))
    requires
        a <= b <= t@.len(),
    ensures
        r.0 == (t@.subrange(a as int, b as int) == w@),
        r.1@ <= w@.len() + 2,
{
    let (_le, eq, Ghost(c)) = crate::sortnames::cmp2(t, a, b, w, 0, w.len());
    proof {
        assert(w@.subrange(0, w@.len() as int) =~= w@);
    }
    (eq, Ghost(c))
}

/// **The declarations `env[mark..]`, against the reserved names**: whether each respects them
/// (`reserved_ok`), and whether each that declares a prefix gives it a namespace name. At most the
/// reserved names' lengths, and a few steps, per declaration.
pub fn decl_checks(tb: &Names, env: &[Bx], mark: usize, k: &NsK) -> (r: (bool, bool, Ghost<nat>))
    requires
        tab_ok(tb),
        k_ok(k),
        mark <= env@.len(),
        forall|i: int| 0 <= i < env@.len() ==> (#[trigger] env@[i]).pid <= tb.v@.len(),
    ensures
        r.0 == forall|i: int| mark <= i < env@.len() ==> reserved_ok(#[trigger] bview(tb.u@, tb.v@, env@[i])),
        r.1 == forall|i: int| mark <= i < env@.len() && (#[trigger] bview(tb.u@, tb.v@, env@[i])).0 is Some ==> bview(
            tb.u@,
            tb.v@,
            env@[i],
        ).1.len() > 0,
        r.2@ <= 90 * (env@.len() - mark) + 1,
{
    let ghost u = tb.u@;
    let ghost v = tb.v@;
    let m = tb.v.len();
    let mut ok0 = true;
    let mut ok2 = true;
    let mut i = mark;
    let ghost mut cost: nat = 1;
    while i < env.len()
        invariant
            tab_ok(tb),
            k_ok(k),
            u == tb.u@,
            v == tb.v@,
            m == v.len(),
            mark <= i <= env@.len(),
            forall|j: int| 0 <= j < env@.len() ==> (#[trigger] env@[j]).pid <= v.len(),
            ok0 == forall|j: int| mark <= j < i ==> reserved_ok(#[trigger] bview(u, v, env@[j])),
            ok2 == forall|j: int| mark <= j < i && (#[trigger] bview(u, v, env@[j])).0 is Some ==> bview(u, v, env@[j]).1.len() > 0,
            cost <= 90 * (i - mark) + 1,
        decreases env@.len() - i,
    {
        let b = &env[i];
        let ghost bv = bview(u, v, *b);
        let (is_xml, is_xmlns, Ghost(c0)) = if b.pid < m {
            let x = &tb.v[b.pid];
            proof {
                assert(crate::sortnames::spans_ok(u, v, 0, v.len() as int));
                assert(x.start <= x.name_end <= u.len());
            }
            let (a1, Ghost(c1)) = is_word(tb.u.as_slice(), x.start, x.name_end, k.xml.as_slice());
            let (a2, Ghost(c2)) = is_word(tb.u.as_slice(), x.start, x.name_end, k.xmlns.as_slice());
            proof {
                assert(nm(u, v, b.pid as int) == u.subrange(x.start as int, x.name_end as int));
                assert(bv.0 == Some(nm(u, v, b.pid as int)));
            }
            proof {
                reveal_strlit("xml");
                reveal_strlit("xmlns");
                assert(c1 + c2 <= 12);
            }
            (a1, a2, Ghost(c1 + c2))
        } else {
            proof {
                assert(bv.0 is None);
            }
            (false, false, Ghost(0nat))
        };
        let (to_xml, Ghost(c3)) = is_word(b.uri.as_slice(), 0, b.uri.len(), k.xml_ns.as_slice());
        let (to_xmlns, Ghost(c4)) = is_word(b.uri.as_slice(), 0, b.uri.len(), k.xmlns_ns.as_slice());
        proof {
            reveal_strlit("http://www.w3.org/XML/1998/namespace");
            reveal_strlit("http://www.w3.org/2000/xmlns/");
            assert(c0 <= 12 && c3 <= 38 && c4 <= 31);
            assert(b.uri@.subrange(0, b.uri@.len() as int) =~= b.uri@);
            assert(bv.1 == b.uri@);
            assert(is_xml == (bv.0 == Some(str("xml"))));
            assert(is_xmlns == (bv.0 == Some(str("xmlns"))));
        }
        let this0 = (if is_xml {
            to_xml
        } else {
            !to_xml
        }) && !is_xmlns && !to_xmlns;
        let this2 = b.pid == m || !b.uri.is_empty();
        proof {
            assert(this0 == reserved_ok(bv));
            assert(this2 == (bv.0 is Some ==> bv.1.len() > 0));
            cost = cost + c0 + c3 + c4 + 3;
        }
        ok0 = ok0 && this0;
        ok2 = ok2 && this2;
        i += 1;
    }
    (ok0, ok2, Ghost(cost))
}

/// **Prefix Declared on the `QName` `q`** (`namespaces::prefix_declared`): unless it has no prefix,
/// or `xml` or `xmlns`, its prefix has a binding. Its colon found, one search and one look.
pub fn declared(tb: &Names, Ghost(env): Ghost<Seq<Bx>>, cur: &[usize], q: &[u32], k: &NsK) -> (r: (bool, Ghost<nat>))
    requires
        tab_ok(tb),
        k_ok(k),
        env_ok(env, cur@, tb.v@.len()),
        ns_p_qname()(q@),
    ensures
        r.0 == prefix_declared(envv(tb.u@, tb.v@, env), q@),
        r.1@ <= (crate::sortnames::clog(tb.v@.len() as nat) + 1) * (q@.len() + 4) + q@.len() + 20,
{
    let ghost u = tb.u@;
    let ghost v = tb.v@;
    let ghost e = envv(u, v, env);
    let (c, Ghost(c0)) = crate::nsname::colon_from(q, 0, q.len());
    proof {
        assert(crate::nsq::first_colon_at(q@, c as int));
        crate::nsq::lemma_split(q@, c as int);
        assert forall|p: Seq<u32>, l: Seq<u32>| #[trigger] qname_parts(q@, Some(p), l) implies c < q@.len() && p == q@.subrange(
            0,
            c as int,
        ) by {
            if c == q@.len() {
                pruvo_xml_spec::interp::namespaces::lemma_qname_parts_unique(q@, Some(p), l, None, q@);
            } else {
                pruvo_xml_spec::interp::namespaces::lemma_qname_parts_unique(
                    q@,
                    Some(p),
                    l,
                    Some(q@.subrange(0, c as int)),
                    q@.subrange(c + 1, q@.len() as int),
                );
            }
        }
        assert(env.subrange(0, env.len() as int) =~= env);
        lemma_lookup(u, v, env, env.len() as int);
    }
    if c == q.len() {
        return (true, Ghost(c0 + 1));
    }
    let ghost p = q@.subrange(0, c as int);
    let (a1, Ghost(c1)) = is_word(q, 0, c, k.xml.as_slice());
    let (a2, Ghost(c2)) = is_word(q, 0, c, k.xmlns.as_slice());
    if a1 || a2 {
        proof {
            reveal_strlit("xml");
            reveal_strlit("xmlns");
        }
        return (true, Ghost(c0 + c1 + c2 + 1));
    }
    let (fp, Ghost(c3)) = crate::entdecl::find_pos(tb.u.as_slice(), tb.v.as_slice(), tb.s.as_slice(), q, 0, c);
    proof {
        reveal_strlit("xml");
        reveal_strlit("xmlns");
        crate::sortnames::lemma_clog_mono(0, 0);
        assert(c3 <= (crate::sortnames::clog(v.len() as nat) + 1) * (q@.len() + 4) + 1) by (nonlinear_arith)
            requires
                c3 <= (crate::sortnames::clog(v.len() as nat) + 1) * (c - 0 + 4) + 1,
                c <= q@.len(),
        ;
    }
    let ok = match fp {
        Some(x) => {
            proof {
                assert(nm(u, v, x as int) == p);
                assert(cur@[x as int] == at(last_of(env, x, env.len() as int)));
                lemma_last_of(env, x, env.len() as int);
            }
            cur[x] != NONE
        },
        None => false,
    };
    proof {
        let l = q@.subrange(c + 1, q@.len() as int);
        assert(qname_parts(q@, Some(p), l));
        assert(p != str("xml") && p != str("xmlns"));
        assert(ok == (lookup(e, Some(p)) is Some));
    }
    (ok, Ghost(c0 + c1 + c2 + c3 + 1))
}

/// A `QName` has the prefix `xmlns` exactly when it starts with `xmlns:`.
pub proof fn lemma_xmlns_prefix(n: Seq<u32>)
    requires
        ns_p_qname()(n),
    ensures
        (forall|l: Seq<u32>| !#[trigger] qname_parts(n, Some(str("xmlns")), l)) == !crate::nsptab::xp(n),
{
    reveal_strlit("xmlns");
    reveal_strlit(":");
    if crate::nsptab::xp(n) {
        assert(crate::nsq::first_colon_at(n, 5));
        crate::nsq::lemma_split(n, 5);
        assert(n.subrange(0, 5) =~= str("xmlns"));
        assert(qname_parts(n, Some(str("xmlns")), n.subrange(6, n.len() as int)));
    } else {
        assert forall|l: Seq<u32>| !#[trigger] qname_parts(n, Some(str("xmlns")), l) by {
            if qname_parts(n, Some(str("xmlns")), l) {
                assert(n == str("xmlns") + str(":") + l);
                assert(n[0] == 0x78 && n[1] == 0x6D && n[2] == 0x6C && n[3] == 0x6E && n[4] == 0x73 && n[5] == 0x3A);
            }
        }
    }
}

/// **Reserved Prefixes and No Prefix Undeclaring at a tag** are its name's prefix and what
/// `decl_checks` finds of its declarations, the bindings `env[mark..]`.
pub proof fn lemma_decl_rules(u: Seq<u32>, v: Seq<crate::atts::Att>, env: Seq<Bx>, mark: int, e: Seq<Binding>, n: Seq<u32>, a: Seq<RawAttribute>)
    requires
        0 <= mark <= env.len(),
        envv(u, v, env) == e,
        e.subrange(mark, e.len() as int) == pruvo_xml_spec::namespaces::decls_of(a),
        ns_p_qname()(n),
    ensures
        nsc_reserved_at(e, n, a) == (!crate::nsptab::xp(n) && forall|i: int|
            mark <= i < env.len() ==> reserved_ok(#[trigger] bview(u, v, env[i]))),
        nsc_no_prefix_undeclaring_at(e, n, a) == forall|i: int|
            mark <= i < env.len() && (#[trigger] bview(u, v, env[i])).0 is Some ==> bview(u, v, env[i]).1.len() > 0,
{
    let d = pruvo_xml_spec::namespaces::decls_of(a);
    lemma_xmlns_prefix(n);
    assert forall|i: int| 0 <= i < d.len() implies #[trigger] d[i] == bview(u, v, env[mark + i]) by {
        assert(d[i] == e.subrange(mark, e.len() as int)[i]);
    }
    assert((forall|i: int| 0 <= i < d.len() ==> reserved_ok(#[trigger] d[i])) == forall|i: int|
        mark <= i < env.len() ==> reserved_ok(#[trigger] bview(u, v, env[i]))) by {
        if forall|i: int| 0 <= i < d.len() ==> reserved_ok(#[trigger] d[i]) {
            assert forall|i: int| mark <= i < env.len() implies reserved_ok(#[trigger] bview(u, v, env[i])) by {
                assert(d[i - mark] == bview(u, v, env[i]));
            }
        }
    }
    assert((forall|i: int| 0 <= i < d.len() && (#[trigger] d[i]).0 is Some ==> d[i].1.len() > 0) == forall|i: int|
        mark <= i < env.len() && (#[trigger] bview(u, v, env[i])).0 is Some ==> bview(u, v, env[i]).1.len() > 0) by {
        if forall|i: int| 0 <= i < d.len() && (#[trigger] d[i]).0 is Some ==> d[i].1.len() > 0 {
            assert forall|i: int| mark <= i < env.len() && (#[trigger] bview(u, v, env[i])).0 is Some implies bview(u, v, env[i]).1.len()
                > 0 by {
                assert(d[i - mark] == bview(u, v, env[i]));
            }
        }
    }
}

} // verus!
