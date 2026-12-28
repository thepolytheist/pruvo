//! **The bindings in scope at a start tag, from its parent's** (NS §6.1; Infoset §2.2 [in-scope
//! namespaces]; `namespaces::in_scope`): the places on the scope stack (`nsenv`) of the bindings in
//! scope, in order. A child's are its parent's that its own declarations do not shadow, then its own
//! declarations that are in scope. So the work at a tag is its parent's list, its own declarations
//! and its own list, never the shadowed bindings beneath: a tag's list is part of the output, and a
//! parent's list is at most the child's plus the child's declarations.

use crate::badnames::Names;
use crate::nsenv::*;
#[cfg(verus_only)]
use crate::nsptab::strict;
#[cfg(verus_only)]
use crate::nstag::tab_ok;
#[cfg(verus_only)]
use crate::sortnames::nm;
#[cfg(verus_only)]
use crate::theorems::{nbs_size, opt_len};
use pruvo_xml_spec::interp::namespaces::BS;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::namespaces::{nbs_v, ov};
#[cfg(verus_only)]
use pruvo_xml_spec::model::NamespaceBinding;
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::{Binding, in_scope};
use vstd::prelude::*;

verus! {

// --- Which bindings are in scope ------------------------------------------------------------------

/// The binding at `j` on the stack `env` is in scope: its prefix's innermost, and not an empty
/// default namespace (NS §6.2).
pub open spec fn win(env: Seq<Bx>, m: nat, j: int) -> bool {
    &&& last_of(env, env[j].pid, env.len() as int) == j
    &&& !(env[j].pid as nat == m && env[j].uri@.len() == 0)
}

/// The places of the bindings in scope among the first `k` on the stack, in order.
pub open spec fn wu(env: Seq<Bx>, m: nat, k: int) -> Seq<usize>
    decreases k,
{
    if k <= 0 {
        Seq::empty()
    } else {
        wu(env, m, k - 1) + if win(env, m, k - 1) {
            seq![(k - 1) as usize]
        } else {
            Seq::<usize>::empty()
        }
    }
}

/// The places of the bindings in scope among `env[k0..k]`, in order.
pub open spec fn wm(env: Seq<Bx>, m: nat, k0: int, k: int) -> Seq<usize>
    decreases k - k0,
{
    if k <= k0 {
        Seq::empty()
    } else {
        wm(env, m, k0, k - 1) + if win(env, m, k - 1) {
            seq![(k - 1) as usize]
        } else {
            Seq::<usize>::empty()
        }
    }
}

/// The places among `top` whose bindings are still their prefix's innermost on the stack `env`.
pub open spec fn keep(env: Seq<Bx>, top: Seq<usize>) -> Seq<usize>
    decreases top.len(),
{
    if top.len() == 0 {
        Seq::empty()
    } else {
        keep(env, top.drop_last()) + if last_of(env, env[top.last() as int].pid, env.len() as int) == top.last() as int {
            seq![top.last()]
        } else {
            Seq::<usize>::empty()
        }
    }
}

/// The places `s` on the stack, as the bindings in scope the model lists.
pub open spec fn nbs_of(u: Seq<u32>, v: Seq<crate::atts::Att>, env: Seq<Bx>, s: Seq<usize>) -> Seq<NamespaceBinding> {
    s.map_values(|j: usize| NamespaceBinding { prefix: bview(u, v, env[j as int]).0, namespace: env[j as int].uri@ })
}

/// When nothing after `j` before `k` has its prefix, `j` is the last of its prefix before `k`.
pub proof fn lemma_last_is(env: Seq<Bx>, p: usize, j: int, k: int)
    requires
        0 <= j < k <= env.len(),
        env[j].pid == p,
        forall|q: int| j < q < k ==> #[trigger] env[q].pid != p,
    ensures
        last_of(env, p, k) == j,
    decreases k,
{
    if k - 1 > j {
        lemma_last_is(env, p, j, k - 1);
    }
}

/// The places in scope are increasing and below `k`.
pub proof fn lemma_wu_shape(env: Seq<Bx>, m: nat, k: int)
    requires
        0 <= k <= env.len(),
        env.len() < NONE,
    ensures
        forall|i: int| 0 <= i < wu(env, m, k).len() ==> #[trigger] wu(env, m, k)[i] < k && win(env, m, wu(env, m, k)[i] as int),
        forall|i: int, i2: int| 0 <= i < i2 < wu(env, m, k).len() ==> #[trigger] wu(env, m, k)[i] < #[trigger] wu(env, m, k)[i2],
        wu(env, m, k).len() <= k,
    decreases k,
{
    if k > 0 {
        lemma_wu_shape(env, m, k - 1);
        let w0 = wu(env, m, k - 1);
        if win(env, m, k - 1) {
            let w = w0 + seq![(k - 1) as usize];
            assert(wu(env, m, k) == w);
            assert(w[w0.len() as int] == (k - 1) as usize);
            assert(((k - 1) as usize) as int == k - 1);
            assert forall|i: int| 0 <= i < w.len() implies #[trigger] w[i] < k && win(env, m, w[i] as int) by {
                if i < w0.len() {
                    assert(w[i] == w0[i]);
                }
            }
            assert forall|i: int, i2: int| 0 <= i < i2 < w.len() implies #[trigger] w[i] < #[trigger] w[i2] by {
                assert(w[i] == w0[i]);
                if i2 < w0.len() {
                    assert(w[i2] == w0[i2]);
                }
            }
        } else {
            assert(wu(env, m, k) =~= w0);
        }
    }
}

/// A binding in scope on a prefix of the stack stays in scope on the whole stack exactly when no later
/// binding has its prefix.
proof fn lemma_win_ext(env1: Seq<Bx>, env2: Seq<Bx>, m: nat, j: int)
    requires
        0 <= j < env1.len() <= env2.len(),
        env2.subrange(0, env1.len() as int) == env1,
    ensures
        win(env2, m, j) == (win(env1, m, j) && last_of(env2, env2[j].pid, env2.len() as int) == j),
{
    let n1 = env1.len() as int;
    let n2 = env2.len() as int;
    assert(env2[j] == env1[j]);
    let p = env2[j].pid;
    if last_of(env2, p, n2) == j {
        lemma_last_of(env2, p, n2);
        assert forall|q: int| j < q < n1 implies #[trigger] env1[q].pid != p by {
            assert(env2[q] == env1[q]);
        }
        lemma_last_is(env1, p, j, n1);
    }
}

/// **A child's places in scope from its parent's**: on the stack `env2` that extends `env1` with the
/// child's declarations, the parent's places that stay innermost, then the child's own in scope.
pub proof fn lemma_wu_ext(env1: Seq<Bx>, env2: Seq<Bx>, m: nat)
    requires
        env1.len() <= env2.len() < NONE,
        env2.subrange(0, env1.len() as int) == env1,
    ensures
        wu(env2, m, env2.len() as int) == keep(env2, wu(env1, m, env1.len() as int)) + wm(env2, m, env1.len() as int, env2.len() as int),
{
    let n1 = env1.len() as int;
    let n2 = env2.len() as int;
    lemma_wu_keep(env1, env2, m, n1);
    lemma_wu_wm(env2, m, n1, n2);
}

/// The first `k` of the parent's stack, in the child's.
proof fn lemma_wu_keep(env1: Seq<Bx>, env2: Seq<Bx>, m: nat, k: int)
    requires
        0 <= k <= env1.len() <= env2.len(),
        env2.len() < NONE,
        env2.subrange(0, env1.len() as int) == env1,
    ensures
        wu(env2, m, k) == keep(env2, wu(env1, m, k)),
    decreases k,
{
    if k > 0 {
        lemma_wu_keep(env1, env2, m, k - 1);
        lemma_win_ext(env1, env2, m, k - 1);
        let w1 = wu(env1, m, k - 1);
        let w2 = wu(env2, m, k - 1);
        assert(env2[k - 1] == env1[k - 1]);
        assert(((k - 1) as usize) as int == k - 1);
        if win(env1, m, k - 1) {
            let s = w1 + seq![(k - 1) as usize];
            assert(wu(env1, m, k) == s);
            assert(s.drop_last() =~= w1);
            assert(s.last() == (k - 1) as usize);
            assert(keep(env2, s) == keep(env2, w1) + if last_of(env2, env2[k - 1].pid, env2.len() as int) == k - 1 {
                seq![(k - 1) as usize]
            } else {
                Seq::<usize>::empty()
            });
        } else {
            assert(wu(env1, m, k) =~= w1);
            assert(!win(env2, m, k - 1));
            assert(wu(env2, m, k) =~= w2);
        }
    }
}

/// From `k0`, the places in scope are those before and those from `k0`.
proof fn lemma_wu_wm(env: Seq<Bx>, m: nat, k0: int, k: int)
    requires
        0 <= k0 <= k,
    ensures
        wu(env, m, k) == wu(env, m, k0) + wm(env, m, k0, k),
    decreases k - k0,
{
    if k > k0 {
        lemma_wu_wm(env, m, k0, k - 1);
        assert(wu(env, m, k) =~= wu(env, m, k0) + wm(env, m, k0, k));
    } else {
        assert(wu(env, m, k0) + Seq::<usize>::empty() =~= wu(env, m, k0));
    }
}

// --- The model's bindings in scope ------------------------------------------------------------------

/// The places in scope among `env[k..k2]`, read from the front.
pub open spec fn wf(env: Seq<Bx>, m: nat, k: int, k2: int) -> Seq<usize>
    decreases k2 - k,
{
    if k >= k2 {
        Seq::empty()
    } else {
        (if win(env, m, k) {
            seq![k as usize]
        } else {
            Seq::<usize>::empty()
        }) + wf(env, m, k + 1, k2)
    }
}

/// Read from the front or from the back, the same places.
proof fn lemma_wf_back(env: Seq<Bx>, m: nat, k: int, k2: int)
    requires
        k < k2,
    ensures
        wf(env, m, k, k2) == wf(env, m, k, k2 - 1) + if win(env, m, k2 - 1) {
            seq![(k2 - 1) as usize]
        } else {
            Seq::<usize>::empty()
        },
    decreases k2 - k,
{
    if k + 1 < k2 {
        lemma_wf_back(env, m, k + 1, k2);
        let h = if win(env, m, k) {
            seq![k as usize]
        } else {
            Seq::<usize>::empty()
        };
        let t = if win(env, m, k2 - 1) {
            seq![(k2 - 1) as usize]
        } else {
            Seq::<usize>::empty()
        };
        assert(h + (wf(env, m, k + 1, k2 - 1) + t) =~= (h + wf(env, m, k + 1, k2 - 1)) + t);
    } else {
        let t = if win(env, m, k2 - 1) {
            seq![(k2 - 1) as usize]
        } else {
            Seq::<usize>::empty()
        };
        assert(wf(env, m, k + 1, k2) =~= Seq::<usize>::empty());
        assert(wf(env, m, k, k2 - 1) =~= Seq::<usize>::empty());
        assert(t + Seq::<usize>::empty() =~= Seq::<usize>::empty() + t);
    }
}

/// From the front, the places in scope are `wu`'s.
proof fn lemma_wf_wu(env: Seq<Bx>, m: nat, k2: int)
    requires
        0 <= k2,
    ensures
        wf(env, m, 0, k2) == wu(env, m, k2),
    decreases k2,
{
    if k2 > 0 {
        lemma_wf_wu(env, m, k2 - 1);
        lemma_wf_back(env, m, 0, k2);
    }
}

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

/// The model's bindings in scope over `env[k..]` are those of the places in scope there.
#[verifier::spinoff_prover]
proof fn lemma_in_scope_from(u: Seq<u32>, v: Seq<crate::atts::Att>, env: Seq<Bx>, k: int)
    requires
        strict(u, v),
        0 <= k <= env.len(),
        env.len() < NONE,
        forall|i: int| 0 <= i < env.len() ==> (#[trigger] env[i]).pid <= v.len(),
    ensures
        in_scope(envv(u, v, env).subrange(k, env.len() as int)) == nbs_of(u, v, env, wf(env, v.len() as nat, k, env.len() as int)),
    decreases env.len() - k,
{
    let e = envv(u, v, env);
    let n = env.len() as int;
    let m = v.len() as nat;
    let s = e.subrange(k, n);
    if k == n {
        assert(s =~= Seq::<Binding>::empty());
        assert(nbs_of(u, v, env, wf(env, m, k, n)) =~= Seq::<NamespaceBinding>::empty());
    } else {
        lemma_in_scope_from(u, v, env, k + 1);
        assert(s.drop_first() =~= e.subrange(k + 1, n));
        assert(s[0] == e[k]);
        assert(e[k] == bview(u, v, env[k]));
        let pid = env[k].pid;
        let last = last_of(env, pid, n);
        lemma_last_of(env, pid, n);
        assert(last >= k);
        let later = exists|j: int| 0 <= j < s.len() - 1 && #[trigger] s.drop_first()[j].0 == s[0].0;
        if last > k {
            let j = last - k - 1;
            assert(s.drop_first()[j] == e[last]);
            assert(e[last] == bview(u, v, env[last]));
            assert(env[last].pid == pid);
            assert(0 <= j < s.len() - 1 && s.drop_first()[j].0 == s[0].0);
            assert(later);
        } else {
            assert forall|j: int| 0 <= j < s.len() - 1 implies #[trigger] s.drop_first()[j].0 != s[0].0 by {
                let q = j + k + 1;
                assert(s.drop_first()[j] == e[q]);
                assert(e[q] == bview(u, v, env[q]));
                assert(env[q].pid != pid);
                if s.drop_first()[j].0 == s[0].0 {
                    lemma_pfx_inj(u, v, env[q], env[k]);
                }
            }
            assert(!later);
        }
        assert(later == !(last == k));
        assert((s[0].0 is None && s[0].1.len() == 0) == (pid as nat == m && env[k].uri@.len() == 0));
        let h = if win(env, m, k) {
            seq![k as usize]
        } else {
            Seq::<usize>::empty()
        };
        let rest = wf(env, m, k + 1, n);
        assert(nbs_of(u, v, env, h + rest) =~= nbs_of(u, v, env, h) + nbs_of(u, v, env, rest));
        if win(env, m, k) {
            assert((k as usize) as int == k);
            assert(nbs_of(u, v, env, h)[0] == NamespaceBinding { prefix: s[0].0, namespace: s[0].1 });
            assert(nbs_of(u, v, env, h) =~= seq![NamespaceBinding { prefix: s[0].0, namespace: s[0].1 }]);
        } else {
            assert(nbs_of(u, v, env, h) =~= Seq::<NamespaceBinding>::empty());
            assert(nbs_of(u, v, env, h) + nbs_of(u, v, env, rest) =~= nbs_of(u, v, env, rest));
        }
    }
}

/// **The model's bindings in scope are those of the places in scope** (`namespaces::in_scope`).
pub proof fn lemma_in_scope_wu(u: Seq<u32>, v: Seq<crate::atts::Att>, env: Seq<Bx>)
    requires
        strict(u, v),
        env.len() < NONE,
        forall|i: int| 0 <= i < env.len() ==> (#[trigger] env[i]).pid <= v.len(),
    ensures
        in_scope(envv(u, v, env)) == nbs_of(u, v, env, wu(env, v.len() as nat, env.len() as int)),
{
    lemma_in_scope_from(u, v, env, 0);
    lemma_wf_wu(env, v.len() as nat, env.len() as int);
    assert(envv(u, v, env).subrange(0, env.len() as int) =~= envv(u, v, env));
}

// --- Executable -------------------------------------------------------------------------------------

/// The prefix of index `pid`, as the model writes it: none for the default namespace.
pub fn prefix_of(tb: &Names, pid: usize) -> (r: (Option<Vec<u32>>, Ghost<nat>))
    requires
        tab_ok(tb),
        pid <= tb.v@.len(),
    ensures
        ov(r.0) == (if pid as int == tb.v@.len() {
            None
        } else {
            Some(nm(tb.u@, tb.v@, pid as int))
        }),
        r.1@ <= 4 * opt_len(ov(r.0)) + 17,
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

/// **The bindings in scope at a tag, from its parent's places `top`** on the stack before the tag's
/// declarations (`env[..mark]`): the places in scope now (`wu`), and the model's bindings in scope
/// (`namespaces::in_scope`). It looks at the parent's places, the tag's declarations and its own
/// places, each once: the parent's places that do not stay are shadowed by the tag's declarations,
/// one each, so they are no more than those.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub fn scope_next(tb: &Names, env: &[Bx], cur: &[usize], top: &[usize], mark: usize) -> (r: (Vec<usize>, Vec<BS>, Ghost<nat>))
    requires
        tab_ok(tb),
        env_ok(env@, cur@, tb.v@.len() as nat),
        mark <= env@.len(),
        top@ == wu(env@.subrange(0, mark as int), tb.v@.len() as nat, mark as int),
    ensures
        r.0@ == wu(env@, tb.v@.len() as nat, env@.len() as int),
        nbs_v(r.1@) == in_scope(envv(tb.u@, tb.v@, env@)),
        r.2@ <= 50 * nbs_size(nbs_v(r.1@)) + 4 * (env@.len() - mark) + 3,
{
    let ghost u = tb.u@;
    let ghost v = tb.v@;
    let ghost m = v.len() as nat;
    let ghost n = env@.len() as int;
    let ghost e1 = env@.subrange(0, mark as int);
    let mm = tb.v.len();
    proof {
        assert(e1.len() == mark);
        lemma_wu_shape(e1, m, mark as int);
        assert(n < NONE);
    }
    // The parent's places that stay.
    let mut l2: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    let ghost mut used: Set<int> = Set::empty();
    let ghost mut cost: nat = 1;
    proof {
        assert(top@.subrange(0, 0) =~= Seq::<usize>::empty());
    }
    while i < top.len()
        invariant
            u == tb.u@,
            v == tb.v@,
            m == v.len(),
            mm == m,
            n == env@.len(),
            n < NONE,
            e1 == env@.subrange(0, mark as int),
            mark <= n,
            env_ok(env@, cur@, m),
            top@ == wu(e1, m, mark as int),
            forall|q: int| 0 <= q < top@.len() ==> #[trigger] top@[q] < mark && win(e1, m, top@[q] as int),
            forall|q: int, q2: int| 0 <= q < q2 < top@.len() ==> #[trigger] top@[q] < #[trigger] top@[q2],
            i <= top@.len(),
            l2@ == keep(env@, top@.subrange(0, i as int)),
            l2@.len() <= i,
            i - l2@.len() == used.len(),
            forall|x: int| #[trigger] used.contains(x) ==> mark <= x < n && exists|q: int|
                0 <= q < i && #[trigger] last_of(env@, env@[top@[q] as int].pid, n) == x,
            cost <= 2 * i + 1,
        decreases top@.len() - i,
    {
        let j = top[i];
        let p = env[j].pid;
        let ghost l0 = l2@;
        let ghost last = last_of(env@, p, n);
        proof {
            assert(env@[j as int].pid <= m);
            assert(cur@[p as int] == at(last));
            lemma_last_of(env@, p, n);
            assert(e1[j as int] == env@[j as int]);
            lemma_last_of(e1, p, mark as int);
            assert(top@.subrange(0, i + 1).drop_last() =~= top@.subrange(0, i as int));
            assert(top@.subrange(0, i + 1).last() == j);
        }
        if cur[p] == j {
            l2.push(j);
            proof {
                assert(l2@ =~= l0 + seq![j]);
                assert(forall|x: int| #[trigger] used.contains(x) ==> exists|q: int|
                    0 <= q < i + 1 && #[trigger] last_of(env@, env@[top@[q] as int].pid, n) == x);
            }
        } else {
            proof {
                // The binding that shadows `j` is one of the tag's own.
                assert(last >= mark) by {
                    if last < mark {
                        assert(last != j as int);
                        assert(last > j as int);
                        assert(e1[last] == env@[last]);
                    }
                }
                assert(!used.contains(last)) by {
                    if used.contains(last) {
                        let q = choose|q: int| 0 <= q < i && #[trigger] last_of(env@, env@[top@[q] as int].pid, n) == last;
                        let p2 = env@[top@[q] as int].pid;
                        lemma_last_of(env@, p2, n);
                        assert(env@[last].pid == p2);
                        assert(p2 == p);
                        assert(e1[top@[q] as int] == env@[top@[q] as int]);
                        assert(win(e1, m, top@[q] as int));
                        assert(top@[q] < top@[i as int]);
                    }
                }
                vstd::set::lemma_set_insert_len(used, last);
                used = used.insert(last);
                assert(l2@ =~= l0 + Seq::<usize>::empty());
                assert forall|x: int| #[trigger] used.contains(x) implies mark <= x < n && exists|q: int|
                    0 <= q < i + 1 && #[trigger] last_of(env@, env@[top@[q] as int].pid, n) == x by {
                    if x == last {
                        assert(last_of(env@, env@[top@[i as int] as int].pid, n) == x);
                    }
                }
            }
        }
        proof {
            cost = cost + 2;
        }
        i += 1;
    }
    proof {
        assert(top@.subrange(0, top@.len() as int) =~= top@);
        assert(used.subset_of(vstd::set_lib::set_int_range(mark as int, n)));
        vstd::set_lib::lemma_int_range(mark as int, n);
        vstd::set_lib::lemma_len_subset(used, vstd::set_lib::set_int_range(mark as int, n));
        assert(top@.len() <= l2@.len() + (n - mark));
    }
    // The tag's own declarations in scope.
    let mut k = mark;
    let ghost l1 = l2@;
    proof {
        assert(wm(env@, m, mark as int, mark as int) =~= Seq::<usize>::empty());
        assert(l2@ =~= l1 + wm(env@, m, mark as int, mark as int));
    }
    while k < env.len()
        invariant
            u == tb.u@,
            v == tb.v@,
            m == v.len(),
            mm == m,
            n == env@.len(),
            mark <= k <= n,
            env_ok(env@, cur@, m),
            l2@ == l1 + wm(env@, m, mark as int, k as int),
            l2@.len() <= l1.len() + (k - mark),
            cost <= 2 * top@.len() + 1 + 2 * (k - mark),
        decreases n - k,
    {
        let p = env[k].pid;
        proof {
            assert(env@[k as int].pid <= m);
            assert(cur@[p as int] == at(last_of(env@, p, n)));
            lemma_last_of(env@, p, n);
            assert(((k as int) as usize) == k);
        }
        let w = cur[p] == k && !(p == mm && env[k].uri.is_empty());
        let ghost l0 = l2@;
        if w {
            l2.push(k);
            proof {
                assert(l2@ =~= l1 + wm(env@, m, mark as int, k + 1));
            }
        } else {
            proof {
                assert(l2@ =~= l1 + wm(env@, m, mark as int, k + 1));
            }
        }
        proof {
            cost = cost + 2;
        }
        k += 1;
    }
    proof {
        lemma_wu_ext(e1, env@, m);
        assert(l2@ == wu(env@, m, n));
        lemma_wu_shape(env@, m, n);
        lemma_lookup_pids(env@, cur@, m);
        lemma_in_scope_wu(u, v, env@);
    }
    // The model's bindings for them.
    let mut out: Vec<BS> = Vec::new();
    let mut q: usize = 0;
    let ghost c1 = cost;
    proof {
        assert(nbs_of(u, v, env@, l2@.subrange(0, 0)) =~= Seq::<NamespaceBinding>::empty());
        assert(nbs_v(out@) =~= Seq::<NamespaceBinding>::empty());
    }
    while q < l2.len()
        invariant
            u == tb.u@,
            v == tb.v@,
            m == v.len(),
            mm == m,
            n == env@.len(),
            tab_ok(tb),
            env_ok(env@, cur@, m),
            l2@ == wu(env@, m, n),
            forall|i2: int| 0 <= i2 < l2@.len() ==> #[trigger] l2@[i2] < n,
            q <= l2@.len(),
            nbs_v(out@) == nbs_of(u, v, env@, l2@.subrange(0, q as int)),
            cost <= c1 + 44 * nbs_size(nbs_v(out@)),
        decreases l2@.len() - q,
    {
        let j = l2[q];
        proof {
            assert(env@[j as int].pid <= m);
        }
        let (p, Ghost(cp)) = prefix_of(tb, env[j].pid);
        // The binding's namespace name, shared with the scope's (decision 0028).
        let w = env[j].uri.clone();
        let ghost o0 = out@;
        out.push((p, w));
        proof {
            assert(w@ =~= env@[j as int].uri@);
            let nb = NamespaceBinding { prefix: bview(u, v, env@[j as int]).0, namespace: env@[j as int].uri@ };
            assert(nbs_v(out@) =~= nbs_v(o0).push(nb));
            assert(l2@.subrange(0, q + 1) =~= l2@.subrange(0, q as int).push(j));
            assert(nbs_of(u, v, env@, l2@.subrange(0, q + 1)) =~= nbs_of(u, v, env@, l2@.subrange(0, q as int)).push(nb));
            lemma_nbs_size_push(nbs_v(o0), nb);
            assert(opt_len(ov(p)) == opt_len(nb.prefix));
            cost = cost + cp + 3;
        }
        q += 1;
    }
    proof {
        assert(l2@.subrange(0, l2@.len() as int) =~= l2@);
        lemma_nbs_size_len(nbs_v(out@));
        assert(nbs_v(out@).len() == l2@.len());
    }
    (l2, out, Ghost(cost))
}

/// The stack's indices are within the table, as `env_ok` says.
pub proof fn lemma_lookup_pids(env: Seq<Bx>, cur: Seq<usize>, m: nat)
    requires
        env_ok(env, cur, m),
    ensures
        forall|i: int| 0 <= i < env.len() ==> (#[trigger] env[i]).pid <= m,
        env.len() < NONE,
{
}

/// A list of bindings with one more weighs what it did and the new one.
pub proof fn lemma_nbs_size_push(s: Seq<NamespaceBinding>, x: NamespaceBinding)
    ensures
        nbs_size(s.push(x)) == nbs_size(s) + 1 + opt_len(x.prefix) + x.namespace.len(),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s.push(x).drop_first() =~= Seq::<NamespaceBinding>::empty());
        assert(nbs_size(Seq::<NamespaceBinding>::empty()) == 0);
    } else {
        assert(s.push(x).drop_first() =~= s.drop_first().push(x));
        assert(s.push(x)[0] == s[0]);
        lemma_nbs_size_push(s.drop_first(), x);
    }
}

/// A list of bindings weighs at least one each.
pub proof fn lemma_nbs_size_len(s: Seq<NamespaceBinding>)
    ensures
        s.len() <= nbs_size(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_nbs_size_len(s.drop_first());
    }
}

} // verus!
