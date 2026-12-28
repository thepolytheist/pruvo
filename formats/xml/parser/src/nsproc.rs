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
use crate::nsscope::{win, wu};
#[cfg(verus_only)]
use crate::nstag::{tab_ok, uids_ok};
#[cfg(verus_only)]
use crate::nsuniq::UMAX;
use crate::nsx::{NsTabs, ns_state};
#[cfg(verus_only)]
use crate::nsx::{
    lemma_alen, lemma_envv_prefix, lemma_ev_end, lemma_ev_other, lemma_ev_start, lemma_ev_tree,
    lemma_vsz_mono, mv, setup_cost, tabs_have,
};
#[cfg(verus_only)]
use crate::nsx::{state_cost, tabs_ok};
#[cfg(verus_only)]
use crate::sortnames::{clog, nm};
#[cfg(verus_only)]
use crate::theorems::{atts_size, mev_size, mevs_size, name_size, nbs_size, opt_len};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::str;
use pruvo_xml_spec::interp::attrs::AttX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::attrs::attxs;
use pruvo_xml_spec::interp::build::EventX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::build::evs as evv;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::Event as TEvent;
use pruvo_xml_spec::interp::namespaces::BS;
use pruvo_xml_spec::interp::namespaces::MEventX;
use pruvo_xml_spec::interp::namespaces::{AttributeX, NameX};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::namespaces::{MEvent, ev_ok, mev_v, mevs, ns_out, ser_mnode};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::namespaces::{att_v, atts_v, name_v, nbs_v, ov};
#[cfg(verus_only)]
use pruvo_xml_spec::model::{Name, NamespaceBinding};
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::{
    Binding, decl_name, decls_of, in_scope, lookup, ns_attribute, ns_attributes, ns_decl,
    ns_decl_attributes, ns_name, ns_p_qname, qname_parts, qnames_check, root_env,
};
#[cfg(verus_only)]
use pruvo_xml_spec::tree::RawAttribute;
use std::rc::Rc;
use vstd::prelude::*;

verus! {

// --- Names ------------------------------------------------------------------------------------------

/// What reading a `QName` `q` as a model name may cost, with `m` prefixes, beyond copying the name
/// it gives: the search for its prefix, and reading and copying `q`.
pub open spec fn nm_cost(m: nat, q: Seq<u32>) -> nat {
    (clog(m) + 1) * (q.len() + 4) + 9 * q.len() + 80
}

/// The namespace name of the binding at `x` on the stack, if there is one.
fn uri_at(env: &[Bx], x: usize) -> (r: (Option<Rc<Vec<u32>>>, Ghost<nat>))
    ensures
        x < env@.len() ==> ov(r.0) == Some(env@[x as int].uri@),
        x >= env@.len() ==> r.0 is None,
        r.1@ <= 4 * opt_len(ov(r.0)) + 17,
{
    if x < env.len() {
        (Some(env[x].uri.clone()), Ghost(1))
    } else {
        (None, Ghost(1))
    }
}

/// **The model name of the `QName` `q`** (`namespaces::ns_name`): split at its first colon, a
/// prefix's binding found in the table and looked up on the stack, an unprefixed element name's the
/// default namespace's.
#[verifier::rlimit(100)]
pub fn qname_model(tb: &Names, env: &[Bx], cur: &[usize], q: Vec<u32>, elem: bool) -> (r: (NameX, Ghost<nat>))
    requires
        tab_ok(tb),
        env_ok(env@, cur@, tb.v@.len()),
        ns_p_qname()(q@),
    ensures
        name_v(r.0) == ns_name(envv(tb.u@, tb.v@, env@), q@, elem),
        r.1@ <= nm_cost(tb.v@.len() as nat, q@) + 4 * name_size(name_v(r.0)),
{
    let ghost u = tb.u@;
    let ghost v = tb.v@;
    let ghost e = envv(u, v, env@);
    let ghost n = env@.len() as int;
    let m = tb.v.len();
    let (c, Ghost(c0)) = crate::nsname::colon_from(q.as_slice(), 0, q.len());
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
                    pruvo_xml_spec::interp::namespaces::lemma_qname_parts_unique(q@, Some(p), l, None, q@);
                }
            }
        }
        let (ns, Ghost(c2)) = if elem {
            let d = cur[m];
            proof {
                assert(d == at(last_of(env@, m, n)));
                lemma_last_of(env@, m, n);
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
            assert(c2 <= 4 * opt_len(ov(ns)) + 17);
        }
        return (NameX { namespace: ns, local: q, prefix: None }, Ghost(c0 + c2 + 1));
    }
    let ghost p = q@.subrange(0, c as int);
    let ghost l = q@.subrange(c + 1, q@.len() as int);
    proof {
        assert forall|p2: Seq<u32>, l2: Seq<u32>| #[trigger] qname_parts(q@, Some(p2), l2) implies p2 == p && l2 == l by {
            pruvo_xml_spec::interp::namespaces::lemma_qname_parts_unique(q@, Some(p2), l2, Some(p), l);
        }
        assert(qname_parts(q@, Some(p), l));
    }
    let (fp, Ghost(c3)) = crate::entdecl::find_pos(tb.u.as_slice(), tb.v.as_slice(), tb.s.as_slice(), q.as_slice(), 0, c);
    let (ns, Ghost(c4)) = match fp {
        Some(x) => {
            let d = cur[x];
            proof {
                assert(nm(u, v, x as int) == p);
                assert(d == at(last_of(env@, x, n)));
                lemma_last_of(env@, x, n);
            }
            uri_at(env, d)
        },
        None => (None, Ghost(1nat)),
    };
    let (local, Ghost(c6)) = crate::rtext::copy_span(q.as_slice(), c + 1, q.len());
    // The prefix is what is left of the name.
    let ghost q0 = q@;
    let mut pre = q;
    pre.truncate(c);
    let ghost c5: nat = 1;
    proof {
        assert(ov(ns) == lookup(e, Some(p)));
        assert(c3 <= (clog(m as nat) + 1) * (q@.len() + 4) + 1) by (nonlinear_arith)
            requires
                c3 <= (clog(m as nat) + 1) * (c - 0 + 4) + 1,
                c <= q@.len(),
        ;
        assert(c4 <= 4 * opt_len(ov(ns)) + 17);
    }
    (NameX { namespace: ns, local, prefix: Some(pre) }, Ghost(c0 + c3 + c4 + c5 + c6 + 1))
}

// --- Attributes ----------------------------------------------------------------------------------------

/// What reading the attributes `a[..k]` as model attributes may cost, with `m` prefixes, beyond
/// copying the model attributes they give: reading each name.
pub open spec fn acost(m: nat, a: Seq<RawAttribute>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        acost(m, a, k - 1) + nm_cost(m, a[k - 1].name) + 300
    }
}

/// A list of attributes with one more weighs what it did and the new one.
pub proof fn lemma_atts_size_push(s: Seq<pruvo_xml_spec::model::Attribute>, x: pruvo_xml_spec::model::Attribute)
    ensures
        atts_size(s.push(x)) == atts_size(s) + name_size(x.name) + x.value.len(),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s.push(x).drop_first() =~= Seq::<pruvo_xml_spec::model::Attribute>::empty());
        assert(atts_size(Seq::<pruvo_xml_spec::model::Attribute>::empty()) == 0);
    } else {
        assert(s.push(x).drop_first() =~= s.drop_first().push(x));
        assert(s.push(x)[0] == s[0]);
        lemma_atts_size_push(s.drop_first(), x);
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
        (NameX { namespace: Some(Rc::new(ns)), local: x, prefix: None }, Ghost(c1 + c2 + 1))
    } else {
        let (p, Ghost(c3)) = crate::rtext::copy_span(n, 6, n.len());
        (NameX { namespace: Some(Rc::new(ns)), local: p, prefix: Some(x) }, Ghost(c1 + c2 + c3 + 1))
    }
}

/// **The model attributes of a start tag's attributes `atts`** (`namespaces::ns_attributes`), and its
/// namespace declarations as model attributes (`ns_decl_attributes`), in order, with the scope that
/// already holds its declarations.
#[verifier::rlimit(100)]
pub fn att_models(tb: &Names, k: &NsK, env: &[Bx], cur: &[usize], atts: Vec<AttX>) -> (r: (Vec<AttributeX>, Vec<AttributeX>, Ghost<nat>))
    requires
        tab_ok(tb),
        k_ok(k),
        env_ok(env@, cur@, tb.v@.len()),
        forall|i: int| 0 <= i < atts@.len() ==> ns_p_qname()(#[trigger] attxs(atts@)[i].name),
    ensures
        atts_v(r.0@) == ns_attributes(envv(tb.u@, tb.v@, env@), attxs(atts@)),
        atts_v(r.1@) == ns_decl_attributes(envv(tb.u@, tb.v@, env@), attxs(atts@)),
        r.2@ <= acost(tb.v@.len() as nat, attxs(atts@), atts@.len() as int) + 4 * (atts_size(atts_v(r.0@)) + atts_size(atts_v(r.1@))) + 1,
{
    let ghost e = envv(tb.u@, tb.v@, env@);
    let ghost a = attxs(atts@);
    let ghost m = tb.v@.len() as nat;
    let mut pa: Vec<AttributeX> = Vec::with_capacity(atts.len());
    let mut da: Vec<AttributeX> = Vec::new();
    let mut rest = atts;
    let mut i: usize = 0;
    // The room for `pa` is charged as it is filled, one step an attribute.
    let ghost mut cost: nat = 1;
    proof {
        assert(a.subrange(0, 0) =~= Seq::<RawAttribute>::empty());
        assert(atts_v(pa@) =~= Seq::<pruvo_xml_spec::model::Attribute>::empty());
        assert(atts_v(da@) =~= Seq::<pruvo_xml_spec::model::Attribute>::empty());
    }
    while i < rest.len()
        invariant
            rest@.len() == atts@.len(),
            forall|q: int| i <= q < atts@.len() ==> #[trigger] rest@[q] == atts@[q],
            e == envv(tb.u@, tb.v@, env@),
            a == attxs(atts@),
            a.len() == atts@.len(),
            m == tb.v@.len(),
            tab_ok(tb),
            k_ok(k),
            env_ok(env@, cur@, m),
            forall|j: int| 0 <= j < atts@.len() ==> ns_p_qname()(#[trigger] attxs(atts@)[j].name),
            i <= atts@.len(),
            atts_v(pa@) == ns_attributes(e, a.subrange(0, i as int)),
            atts_v(da@) == ns_decl_attributes(e, a.subrange(0, i as int)),
            cost <= acost(m, a, i as int) + 4 * (atts_size(atts_v(pa@)) + atts_size(atts_v(da@))) + 1,
        decreases atts@.len() - i,
    {
        // The attribute is taken out of the list, so its name and value move to the model.
        let mut x0: AttX = (Vec::new(), Vec::new(), false);
        core::mem::swap(&mut rest[i], &mut x0);
        assert(x0 == atts@[i as int]);
        let (n, value, sp) = x0;
        let ghost p0 = pa@;
        let ghost d0 = da@;
        proof {
            assert(a[i as int] == pruvo_xml_spec::interp::attrs::attx(atts@[i as int]));
            assert(a[i as int].name == n@ && a[i as int].value == value@ && a[i as int].specified == sp);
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
        if is_default || is_pref {
            let (name, Ghost(c2)) = decl_model(k, n.as_slice(), is_default);
            da.push(AttributeX { name, value, specified: sp });
            proof {
                assert(atts_v(da@) =~= atts_v(d0).push(ns_attribute(e, a[i as int])));
                lemma_atts_size_push(atts_v(d0), ns_attribute(e, a[i as int]));
                assert(c2 <= nm_cost(m, n@) + 200);
                cost = cost + c2 + 3;
            }
        } else {
            let (name, Ghost(c2)) = qname_model(tb, env, cur, n, false);
            pa.push(AttributeX { name, value, specified: sp });
            proof {
                assert(atts_v(pa@) =~= atts_v(p0).push(ns_attribute(e, a[i as int])));
                lemma_atts_size_push(atts_v(p0), ns_attribute(e, a[i as int]));
                cost = cost + c2 + 3;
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

/// What the pass may cost on the events `e[..i]`, with `m` prefixes and `mu` namespace names, beyond
/// copying the model events it gives (`theorems::mevs_size`): each start tag's declarations and the
/// reading of its names, and a few steps an event and a declaration.
pub open spec fn pk(m: nat, mu: nat, e: Seq<TEvent>, i: int) -> nat
    decreases i,
{
    if i <= 0 {
        0
    } else {
        pk(m, mu, e, i - 1) + 8 + match e[i - 1] {
            TEvent::Start(n, a) => crate::nstag::decl_cost(m, mu, a, a.len() as int) + nm_cost(m, n) + acost(m, a, a.len() as int)
                + 5 * a.len() + 8,
            _ => 0,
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

/// A list of model events with one more weighs what it did and the new one.
pub proof fn lemma_mevs_size_push(s: Seq<MEvent>, x: MEvent)
    ensures
        mevs_size(s.push(x)) == mevs_size(s) + mev_size(x),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s.push(x).drop_first() =~= Seq::<MEvent>::empty());
        assert(mevs_size(Seq::<MEvent>::empty()) == 0);
    } else {
        assert(s.push(x).drop_first() =~= s.drop_first().push(x));
        assert(s.push(x)[0] == s[0]);
        lemma_mevs_size_push(s.drop_first(), x);
    }
}

/// Where the scope stood for the `i`th list of places in scope: before the `i`th open element's
/// declarations, and the whole stack for the last.
pub open spec fn send(marks: Seq<usize>, env: Seq<Bx>, i: int) -> int {
    if i < marks.len() {
        marks[i] as int
    } else {
        env.len() as int
    }
}

/// The lists of places in scope, one for the root and one for each open element, are those of the
/// stack as it stood for each.
pub open spec fn scopes_ok(sc: Seq<Rc<Vec<usize>>>, marks: Seq<usize>, env: Seq<Bx>, m: nat) -> bool {
    &&& sc.len() == marks.len() + 1
    &&& forall|i: int| 0 <= i < marks.len() ==> #[trigger] marks[i] <= env.len()
    &&& forall|i: int|
        0 <= i < sc.len() ==> (#[trigger] sc[i])@ == wu(env.subrange(0, send(marks, env, i)), m, send(marks, env, i))
}

/// A start tag: its declarations bound from `mark`, its list pushed.
proof fn lemma_scopes_push(sc: Seq<Rc<Vec<usize>>>, marks: Seq<usize>, env: Seq<Bx>, env2: Seq<Bx>, m: nat, l2: Rc<Vec<usize>>)
    requires
        scopes_ok(sc, marks, env, m),
        env.len() <= env2.len(),
        env2.subrange(0, env.len() as int) == env,
        l2@ == wu(env2, m, env2.len() as int),
        env.len() <= usize::MAX,
    ensures
        scopes_ok(sc.push(l2), marks.push(env.len() as usize), env2, m),
{
    let sc2 = sc.push(l2);
    let mk2 = marks.push(env.len() as usize);
    assert forall|i: int| 0 <= i < mk2.len() implies #[trigger] mk2[i] <= env2.len() by {
        if i < marks.len() {
            assert(mk2[i] == marks[i]);
        }
    }
    assert forall|i: int| 0 <= i < sc2.len() implies (#[trigger] sc2[i])@ == wu(env2.subrange(0, send(mk2, env2, i)), m, send(mk2, env2, i)) by {
        if i < sc.len() {
            assert(sc2[i] == sc[i]);
            let k = send(mk2, env2, i);
            if i < marks.len() {
                assert(mk2[i] == marks[i]);
                assert(k == send(marks, env, i));
            } else {
                assert(k == env.len());
                assert(send(marks, env, i) == env.len());
            }
            assert(k <= env.len());
            assert(env2.subrange(0, k) =~= env.subrange(0, k));
        } else {
            assert(env2.subrange(0, env2.len() as int) =~= env2);
        }
    }
}

/// An end tag: the stack cut back to `top`, the last list popped.
proof fn lemma_scopes_pop(sc: Seq<Rc<Vec<usize>>>, marks: Seq<usize>, env: Seq<Bx>, m: nat)
    requires
        scopes_ok(sc, marks, env, m),
        marks.len() > 0,
        forall|q1: int, q2: int| 0 <= q1 < q2 < marks.len() ==> #[trigger] marks[q1] <= #[trigger] marks[q2],
    ensures
        scopes_ok(sc.drop_last(), marks.drop_last(), env.subrange(0, marks.last() as int), m),
{
    let top = marks.last() as int;
    let env3 = env.subrange(0, top);
    let sc3 = sc.drop_last();
    let mk3 = marks.drop_last();
    assert forall|i: int| 0 <= i < mk3.len() implies #[trigger] mk3[i] <= env3.len() by {
        assert(mk3[i] == marks[i]);
    }
    assert forall|i: int| 0 <= i < sc3.len() implies (#[trigger] sc3[i])@ == wu(env3.subrange(0, send(mk3, env3, i)), m, send(mk3, env3, i)) by {
        assert(sc3[i] == sc[i]);
        let k = send(marks, env, i);
        if i < mk3.len() {
            assert(mk3[i] == marks[i]);
            assert(marks[i] <= marks[marks.len() - 1]);
        }
        assert(send(mk3, env3, i) == k);
        assert(k <= top);
        assert(env3.subrange(0, k) =~= env.subrange(0, k));
    }
}

/// The bindings in scope at each open element, shared with the start tag's event (decision 0028):
/// the model's `in_scope` of the stack as it stood after the element's declarations, up to the next
/// open element's mark or the whole stack for the last.
pub open spec fn ins_ok(ins: Seq<Rc<Vec<BS>>>, marks: Seq<usize>, u: Seq<u32>, v: Seq<crate::atts::Att>, env: Seq<Bx>) -> bool {
    &&& ins.len() == marks.len()
    &&& forall|i: int|
        0 <= i < ins.len() ==> nbs_v((#[trigger] ins[i])@) == in_scope(envv(u, v, env.subrange(0, send(marks, env, i + 1))))
}

/// A start tag: its declarations bound from `env.len()`, its bindings in scope pushed.
proof fn lemma_ins_push(ins: Seq<Rc<Vec<BS>>>, marks: Seq<usize>, u: Seq<u32>, v: Seq<crate::atts::Att>, env: Seq<Bx>, env2: Seq<Bx>, x: Rc<Vec<BS>>)
    requires
        ins_ok(ins, marks, u, v, env),
        forall|q: int| 0 <= q < marks.len() ==> #[trigger] marks[q] <= env.len(),
        env.len() <= env2.len(),
        env2.subrange(0, env.len() as int) == env,
        nbs_v(x@) == in_scope(envv(u, v, env2)),
        env.len() <= usize::MAX,
    ensures
        ins_ok(ins.push(x), marks.push(env.len() as usize), u, v, env2),
{
    let in2 = ins.push(x);
    let mk2 = marks.push(env.len() as usize);
    assert forall|i: int| 0 <= i < in2.len() implies nbs_v((#[trigger] in2[i])@) == in_scope(envv(u, v, env2.subrange(0, send(mk2, env2, i + 1)))) by {
        if i < ins.len() {
            assert(in2[i] == ins[i]);
            let k = send(mk2, env2, i + 1);
            if i + 1 < marks.len() {
                assert(mk2[i + 1] == marks[i + 1]);
            } else {
                assert(mk2[i + 1] == env.len());
            }
            assert(k == send(marks, env, i + 1));
            assert(k <= env.len());
            assert(env2.subrange(0, k) =~= env.subrange(0, k));
        } else {
            assert(env2.subrange(0, env2.len() as int) =~= env2);
        }
    }
}

/// An end tag: the stack cut back to the last mark, the last bindings in scope popped.
proof fn lemma_ins_pop(ins: Seq<Rc<Vec<BS>>>, marks: Seq<usize>, u: Seq<u32>, v: Seq<crate::atts::Att>, env: Seq<Bx>)
    requires
        ins_ok(ins, marks, u, v, env),
        marks.len() > 0,
        forall|q: int| 0 <= q < marks.len() ==> #[trigger] marks[q] <= env.len(),
        forall|q1: int, q2: int| 0 <= q1 < q2 < marks.len() ==> #[trigger] marks[q1] <= #[trigger] marks[q2],
    ensures
        ins_ok(ins.drop_last(), marks.drop_last(), u, v, env.subrange(0, marks.last() as int)),
{
    let top = marks.last() as int;
    let env3 = env.subrange(0, top);
    let in3 = ins.drop_last();
    let mk3 = marks.drop_last();
    assert forall|i: int| 0 <= i < in3.len() implies nbs_v((#[trigger] in3[i])@) == in_scope(envv(u, v, env3.subrange(0, send(mk3, env3, i + 1)))) by {
        assert(in3[i] == ins[i]);
        let k = send(marks, env, i + 1);
        assert(marks[i + 1] <= marks[marks.len() - 1]);
        if i + 1 < mk3.len() {
            assert(mk3[i + 1] == marks[i + 1]);
        }
        assert(send(mk3, env3, i + 1) == k);
        assert(k <= top);
        assert(env3.subrange(0, k) =~= env.subrange(0, k));
    }
}

/// What the pass returns: the model events, the cost, and the tables' sizes.
pub type NsOut = (Vec<MEventX>, Ghost<nat>, Ghost<nat>, Ghost<nat>);

/// **Namespace processing over the events `v`** of a tree whose names are `QName`s: `r.0` stands for
/// `interp::namespaces::ns_out` of them from `xml`'s binding, the spec's model events of the tree.
/// Its cost is the tables', `pk`'s, and fifty steps for each unit of the model events it gives.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
#[allow(non_shorthand_field_patterns)]
pub fn ns_pass(v: Vec<EventX>, t: &NsTabs) -> (r: NsOut)
    requires
        vsz(evv(v@), v@.len() as int) + 64 < UMAX,
        ev_ok(qnames_check(), root_env(), Seq::empty(), evv(v@)),
        tabs_ok(t, evv(v@)),
        t.tb.v@.len() <= vsz(evv(v@), v@.len() as int) + 1,
        t.ut.v@.len() <= vsz(evv(v@), v@.len() as int) + 1,
    ensures
        mevs(r.0@) == ns_out(root_env(), Seq::empty(), evv(v@)),
        r.2@ <= vsz(evv(v@), v@.len() as int) + 1,
        r.3@ <= vsz(evv(v@), v@.len() as int) + 1,
        r.1@ <= state_cost(vsz(evv(v@), v@.len() as int)) + pk(r.2@, r.3@, evv(v@), v@.len() as int) + 50 * mevs_size(mevs(r.0@)) + 3,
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
    hide(nm_cost);
    hide(crate::nstag::decl_cost);
    hide(scopes_ok);
    hide(mevs_size);
    hide(name_size);
    hide(atts_size);
    hide(nbs_size);
    let ghost all = evv(v@);
    let ghost len = v@.len() as int;
    let ghost w = vsz(all, len);
    let tb = &t.tb;
    let ut = &t.ut;
    let k = &t.k;
    let (mut env, mut cur, Ghost(c0)) = ns_state(t, Ghost(evv(v@)));
    let ghost m = tb.v@.len() as nat;
    let ghost mu = ut.v@.len() as nat;
    // An event in, at most one out.
    let mut out: Vec<MEventX> = Vec::with_capacity(v.len());
    let mut marks: Vec<usize> = Vec::new();
    let root: Rc<Vec<usize>> = Rc::new(vec![0]);
    let mut scopes: Vec<Rc<Vec<usize>>> = vec![root];
    let mut ins: Vec<Rc<Vec<BS>>> = Vec::new();
    let mut rest = v;
    let mut i: usize = 0;
    let ghost mut cost: nat = c0 + 2 + v@.len();
    proof {
        assert(all.subrange(0, len) =~= all);
        assert(mv(marks@) =~= Seq::<nat>::empty());
        assert(mevs(out@) =~= Seq::<MEvent>::empty());
        reveal(mevs_size);
        assert(mevs_size(mevs(out@)) == 0);
        assert(ns_out(root_env(), Seq::empty(), all) == mevs(out@) + ns_out(envv(tb.u@, tb.v@, env@), mv(marks@), all.subrange(0, len)));
        // The root's place in scope: `xml`'s binding.
        assert(env@[0].pid != m) by {
            reveal(envv);
            assert(envv(tb.u@, tb.v@, env@)[0] == bview(tb.u@, tb.v@, env@[0]));
            reveal_strlit("xml");
        }
        let e1 = env@.subrange(0, 1);
        assert(e1 =~= env@);
        assert(win(env@, m, 0));
        assert(wu(env@, m, 0) =~= Seq::<usize>::empty());
        assert(wu(env@, m, 1) =~= seq![0usize]);
        reveal(scopes_ok);
        assert(scopes@[0]@ =~= seq![0usize]);
        assert(scopes_ok(scopes@, marks@, env@, m));
        assert(ins_ok(ins@, marks@, tb.u@, tb.v@, env@));
    }
    while i < rest.len()
        invariant
            rest@.len() == v@.len(),
            forall|q: int| i <= q < len ==> #[trigger] rest@[q] == v@[q],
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
            scopes_ok(scopes@, marks@, env@, m),
            ins_ok(ins@, marks@, tb.u@, tb.v@, env@),
            ns_out(root_env(), Seq::empty(), all) == mevs(out@) + ns_out(envv(tb.u@, tb.v@, env@), mv(marks@), all.subrange(i as int, len)),
            ev_ok(qnames_check(), envv(tb.u@, tb.v@, env@), mv(marks@), all.subrange(i as int, len)),
            cost + env@.len() <= c0 + 3 + (len - i) + pk(m, mu, all, i as int) + 50 * mevs_size(mevs(out@)),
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
            assert(all[i as int] == pruvo_xml_spec::interp::build::ev_view(v@[i as int]));
            assert(vsz(all, i + 1) >= vsz(all, i as int) + 1);
            assert(vsz(all, i + 1) <= w) by {
                lemma_vsz_mono(all, i + 1, len);
            }
            reveal_with_fuel(ns_out, 1);
        }
        // The event is taken out of the list, so its text moves to the model event.
        let mut x0 = EventX::End;
        core::mem::swap(&mut rest[i], &mut x0);
        assert(x0 == v@[i as int]);
        match x0 {
            EventX::Start(n, a) => {
                let ghost ra = attxs(a@);
                let ghost e2 = e + decls_of(ra);
                proof {
                    assert(s[0] == TEvent::Start(n@, ra));
                    lemma_ev_start(qnames_check(), e, mk, s, n@, ra);
                    assert(pruvo_xml_spec::namespaces::qnames_at(e2, n@, ra));
                    assert(crate::nstag::atts_ok(tb, ra)) by {
                        reveal(tabs_have);
                        assert(all[i as int] is Start && all[i as int]->Start_1 == ra);
                    }
                    assert(crate::nstag::vals_ok(ut, ra)) by {
                        reveal(tabs_have);
                        assert(all[i as int] is Start && all[i as int]->Start_1 == ra);
                    }
                    assert(vsz(all, i + 1) == vsz(all, i as int) + 1 + avsz(ra, ra.len() as int));
                    lemma_alen(ra, ra.len() as int);
                    assert(pk(m, mu, all, i + 1) == pk(m, mu, all, i as int) + 8 + crate::nstag::decl_cost(m, mu, ra, ra.len() as int)
                        + nm_cost(m, n@) + acost(m, ra, ra.len() as int) + 5 * ra.len() + 8);
                }
                let mark = env.len();
                let ghost env1 = env@;
                let Ghost(c1) = crate::nstag::declare(tb, ut, &mut env, &mut cur, a.as_slice());
                proof {
                    assert(envv(tb.u@, tb.v@, env@) == e2);
                    assert(e2.len() == env@.len()) by {
                        reveal(envv);
                    }
                    assert forall|j: int| 0 <= j < ra.len() implies ns_p_qname()(#[trigger] attxs(a@)[j].name) by {
                        assert(ra[j].name == attxs(a@)[j].name);
                    }
                    assert(env@.subrange(0, mark as int) == env1);
                    reveal(scopes_ok);
                    let tl = scopes@.len() - 1;
                    assert(send(marks@, env1, tl) == env1.len());
                    assert(env1.subrange(0, env1.len() as int) =~= env1);
                    assert(scopes@[tl]@ == wu(env@.subrange(0, mark as int), m, mark as int));
                }
                let (name, Ghost(c2)) = qname_model(tb, env.as_slice(), cur.as_slice(), n, true);
                let (pa, da, Ghost(c3)) = att_models(tb, k, env.as_slice(), cur.as_slice(), a);
                // A tag that declares nothing shares its parent's lists (decision 0028). Either way
                // the two lists cost two steps, two clones or two `Rc::new`, charged below.
                let (l2, sc, Ghost(c4)) = if env.len() == mark && !ins.is_empty() {
                    proof {
                        reveal(scopes_ok);
                        assert(env@ =~= env1);
                        let tl = scopes@.len() - 1;
                        assert(send(marks@, env1, tl) == env1.len());
                        assert(env1.subrange(0, env1.len() as int) =~= env1);
                        assert(send(marks@, env1, (ins@.len() - 1) + 1) == env1.len());
                        assert(nbs_v(ins@[ins@.len() - 1]@) == in_scope(envv(tb.u@, tb.v@, env1)));
                        assert(nbs_size(nbs_v(ins@[ins@.len() - 1]@)) >= 0);
                    }
                    (scopes[scopes.len() - 1].clone(), ins[ins.len() - 1].clone(), Ghost(0nat))
                } else {
                    let (l2, sc, Ghost(c4)) = crate::nsscope::scope_next(tb, env.as_slice(), cur.as_slice(), scopes[scopes.len() - 1].as_slice(), mark);
                    (Rc::new(l2), Rc::new(sc), Ghost(c4))
                };
                proof {
                    assert(l2@ == crate::nsscope::wu(env@, m, env@.len() as int));
                    assert(nbs_v(sc@) == in_scope(e2));
                    assert(c4 <= 50 * nbs_size(nbs_v(sc@)) + 4 * (env@.len() - mark) + 3);
                }
                let ghost x = MEvent::Start(name_v(name), atts_v(pa@), atts_v(da@), nbs_v(sc@));
                let ghost in0 = ins@;
                ins.push(sc.clone());
                out.push(MEventX::Start(name, pa, da, sc));
                let ghost sc0 = scopes@;
                scopes.push(l2);
                marks.push(mark);
                proof {
                    lemma_ins_push(in0, marks@.drop_last(), tb.u@, tb.v@, env1, env@, ins@.last());
                    assert(ins@ =~= in0.push(ins@.last()));
                    assert(mark as nat == e.len()) by {
                        reveal(envv);
                    }
                    assert(mv(marks@) =~= mk.push(e.len()));
                    lemma_mevs_push(o0, out@.last());
                    assert(out@ =~= o0.push(out@.last()));
                    assert(mev_v(out@.last()) == x);
                    assert(ns_out(e, mk, s) == seq![
                        MEvent::Start(ns_name(e2, n@, true), ns_attributes(e2, ra), ns_decl_attributes(e2, ra), in_scope(e2)),
                    ] + ns_out(e2, mk.push(e.len()), s1));
                    assert(mevs(out@) + ns_out(e2, mv(marks@), s1) =~= mevs(o0) + ns_out(e, mk, s));
                    lemma_scopes_push(sc0, marks@.drop_last(), env1, env@, m, l2);
                    assert(marks@.drop_last() =~= mk.map_values(|x: nat| x as usize)) by {
                        assert(marks@.drop_last().len() == mk.len());
                    }
                    assert(scopes@ =~= sc0.push(l2));
                    assert(marks@ =~= marks@.drop_last().push(mark));
                    assert(scopes_ok(scopes@, marks@, env@, m));
                    lemma_mevs_size_push(mevs(o0), x);
                    reveal(mev_size);
                    assert(mev_size(x) == 1 + name_size(name_v(name)) + atts_size(atts_v(pa@)) + atts_size(atts_v(da@)) + nbs_size(nbs_v(sc@)));
                    assert(env@.len() <= mark + ra.len());
                    assert(env@.len() <= vsz(all, i + 1) + 1);
                    // The two lists (2), the clone of the bindings in scope and the four pushes (5),
                    // and the event (1).
                    cost = cost + c1 + c2 + c3 + c4 + 8;
                }
            },
            EventX::End => {
                proof {
                    assert(s[0] == TEvent::End);
                    lemma_ev_end(qnames_check(), e, mk, s);
                    assert(pk(m, mu, all, i + 1) == pk(m, mu, all, i as int) + 8);
                }
                out.push(MEventX::End);
                proof {
                    lemma_mevs_push(o0, MEventX::End);
                    lemma_mevs_size_push(mevs(o0), MEvent::End);
                    reveal(mev_size);
                }
                let ghost mk0 = marks@;
                let ghost sc0 = scopes@;
                if let Some(top) = marks.pop() {
                    let _ = scopes.pop();
                    let ghost in0 = ins@;
                    let _ = ins.pop();
                    let ghost env0 = env@;
                    proof {
                        assert(forall|q: int| 0 <= q < mk0.len() - 1 ==> #[trigger] mk0[q] <= mk0[mk0.len() - 1]);
                    }
                    let Ghost(c1) = unbind_to(&mut env, &mut cur, top, Ghost(m));
                    proof {
                        assert(env@ == env0.subrange(0, top as int));
                        assert(uids_ok(ut, env@)) by {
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
                        reveal(scopes_ok);
                        lemma_scopes_pop(sc0, mk0, env0, m);
                        lemma_ins_pop(in0, mk0, tb.u@, tb.v@, env0);
                        assert(ins@ =~= in0.drop_last());
                        assert(scopes@ =~= sc0.drop_last());
                        assert(scopes_ok(scopes@, marks@, env@, m));
                        assert(mv(marks@) =~= mk.drop_last());
                        assert(mk.last() == top as nat);
                        lemma_envv_prefix(tb.u@, tb.v@, env0, top as int);
                        assert(envv(tb.u@, tb.v@, env@) == e.subrange(0, top as int));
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
                    assert(pk(m, mu, all, i + 1) == pk(m, mu, all, i as int) + 8);
                }
                if !t.is_empty() {
                    out.push(MEventX::Text(t));
                    proof {
                        lemma_mevs_push(o0, out@.last());
                        assert(mevs(out@) + ns_out(e, mk, s1) =~= mevs(o0) + ns_out(e, mk, s));
                        lemma_mevs_size_push(mevs(o0), MEvent::Text(t@));
                        reveal(mev_size);
                        cost = cost + 2;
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
                    assert(pk(m, mu, all, i + 1) == pk(m, mu, all, i as int) + 8);
                }
                out.push(MEventX::Comment(c));
                proof {
                    lemma_mevs_push(o0, out@.last());
                    assert(mevs(out@) + ns_out(e, mk, s1) =~= mevs(o0) + ns_out(e, mk, s));
                    lemma_mevs_size_push(mevs(o0), MEvent::Misc(pruvo_xml_spec::model::Misc::Comment(c@)));
                    reveal(mev_size);
                    reveal(crate::theorems::misc_size);
                    cost = cost + 2;
                }
            },
            EventX::Pi(t, d) => {
                proof {
                    assert(s[0] == TEvent::Pi(t@, d@));
                    lemma_ev_other(qnames_check(), e, mk, s);
                    assert(pk(m, mu, all, i + 1) == pk(m, mu, all, i as int) + 8);
                }
                out.push(MEventX::Pi(t, d));
                proof {
                    lemma_mevs_push(o0, out@.last());
                    assert(mevs(out@) + ns_out(e, mk, s1) =~= mevs(o0) + ns_out(e, mk, s));
                    lemma_mevs_size_push(mevs(o0), MEvent::Misc(pruvo_xml_spec::model::Misc::ProcessingInstruction { target: t@, data: d@ }));
                    reveal(mev_size);
                    reveal(crate::theorems::misc_size);
                    cost = cost + 2;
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
pub fn ns_root_of(v: Vec<EventX>, t: &NsTabs, Ghost(e): Ghost<pruvo_xml_spec::tree::RawElement>) -> (r: NsOut)
    requires
        evv(v@) == pruvo_xml_spec::interp::content::ser_node(pruvo_xml_spec::tree::RawNode::Element(e)),
        pruvo_xml_spec::namespaces::tree_qnames(e),
        vsz(evv(v@), v@.len() as int) + 64 < UMAX,
        tabs_ok(t, evv(v@)),
        t.tb.v@.len() <= vsz(evv(v@), v@.len() as int) + 1,
        t.ut.v@.len() <= vsz(evv(v@), v@.len() as int) + 1,
    ensures
        mevs(r.0@) == ser_mnode(pruvo_xml_spec::model::Node::Element(pruvo_xml_spec::namespaces::ns_root(e))),
        r.2@ <= vsz(evv(v@), v@.len() as int) + 1,
        r.3@ <= vsz(evv(v@), v@.len() as int) + 1,
        r.1@ <= state_cost(vsz(evv(v@), v@.len() as int)) + pk(r.2@, r.3@, evv(v@), v@.len() as int) + 50 * mevs_size(mevs(r.0@)) + 3,
{
    proof {
        lemma_ev_tree(qnames_check(), evv(v@), e);
        let n = pruvo_xml_spec::tree::RawNode::Element(e);
        pruvo_xml_spec::interp::namespaces::lemma_ns_out_elem(root_env(), Seq::empty(), e, Seq::empty());
        assert(pruvo_xml_spec::interp::content::ser_node(n) + Seq::<TEvent>::empty() =~= pruvo_xml_spec::interp::content::ser_node(n));
        reveal_with_fuel(ns_out, 1);
        let me = ser_mnode(pruvo_xml_spec::model::Node::Element(pruvo_xml_spec::namespaces::ns_root(e)));
        assert(me + Seq::<MEvent>::empty() =~= me);
    }
    ns_pass(v, t)
}

} // verus!
