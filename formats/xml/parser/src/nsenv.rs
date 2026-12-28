//! **The namespace scope** (decision 0018, section 4: "namespace processing uses a scope stack"): the
//! bindings in scope as a stack, each with its prefix's index in a table of the declared prefixes
//! (`nsptab`), and for each index where its innermost binding is. A lookup is one step; a
//! declaration and its undoing are one step each.

#[cfg(verus_only)]
use crate::atts::Att;
#[cfg(verus_only)]
use crate::entdecl::in_list;
#[cfg(verus_only)]
use crate::nsptab::strict;
#[cfg(verus_only)]
use crate::sortnames::nm;
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::{Binding, lookup};
use std::rc::Rc;
use vstd::prelude::*;

verus! {

/// No binding.
pub const NONE: usize = usize::MAX;

/// A binding on the stack: its prefix's index (`m`, the number of prefixes, for the default
/// namespace), its namespace name, where the binding of the same index before it is, and its
/// namespace name's index in a table of them.
pub struct Bx {
    pub pid: usize,
    pub uri: Rc<Vec<u32>>,
    pub prev: usize,
    pub uid: usize,
}

/// Where the last binding of index `id` among `env[..k]` is, or -1.
pub open spec fn last_of(env: Seq<Bx>, id: usize, k: int) -> int
    decreases k,
{
    if k <= 0 {
        -1
    } else if env[k - 1].pid == id {
        k - 1
    } else {
        last_of(env, id, k - 1)
    }
}

/// A position as the stack keeps it: `NONE` for none.
pub open spec fn at(x: int) -> usize {
    if x < 0 {
        NONE
    } else {
        x as usize
    }
}

/// The stack `env` and the innermost bindings `cur`, for `m` prefixes: each binding's index is one
/// of them or the default namespace's, each points to the binding of its index before it, and `cur`
/// to the last of each.
pub open spec fn env_ok(env: Seq<Bx>, cur: Seq<usize>, m: nat) -> bool {
    &&& cur.len() == m + 1
    &&& env.len() < NONE
    &&& forall|i: int| 0 <= i < env.len() ==> (#[trigger] env[i]).pid <= m && env[i].prev == at(last_of(env, env[i].pid, i))
    &&& forall|id: usize| id <= m ==> #[trigger] cur[id as int] == at(last_of(env, id, env.len() as int))
}

/// The last binding of an index before `k` is before `k`, has that index, and no later one before
/// `k` does.
pub proof fn lemma_last_of(env: Seq<Bx>, id: usize, k: int)
    requires
        0 <= k <= env.len(),
    ensures
        -1 <= last_of(env, id, k) < k,
        last_of(env, id, k) >= 0 ==> env[last_of(env, id, k)].pid == id,
        forall|j: int| last_of(env, id, k) < j < k ==> #[trigger] env[j].pid != id,
    decreases k,
{
    if k > 0 && env[k - 1].pid != id {
        lemma_last_of(env, id, k - 1);
    }
}

/// The last bindings of a prefix of the stack are what they were.
pub proof fn lemma_last_of_prefix(env: Seq<Bx>, env2: Seq<Bx>, id: usize, k: int)
    requires
        0 <= k <= env.len(),
        k <= env2.len(),
        env.subrange(0, k) == env2.subrange(0, k),
    ensures
        last_of(env, id, k) == last_of(env2, id, k),
    decreases k,
{
    if k > 0 {
        assert(env[k - 1] == env.subrange(0, k)[k - 1]);
        assert(env2[k - 1] == env2.subrange(0, k)[k - 1]);
        assert(env.subrange(0, k - 1) == env.subrange(0, k).subrange(0, k - 1));
        assert(env2.subrange(0, k - 1) == env2.subrange(0, k).subrange(0, k - 1));
        lemma_last_of_prefix(env, env2, id, k - 1);
    }
}

/// **Binds** the prefix of index `pid` (or the default namespace, `m`) to `uri`, innermost.
pub fn bind(env: &mut Vec<Bx>, cur: &mut Vec<usize>, pid: usize, uri: Rc<Vec<u32>>, uid: usize, Ghost(m): Ghost<nat>) -> (r: Ghost<nat>)
    requires
        env_ok(old(env)@, old(cur)@, m),
        pid <= m,
        old(env)@.len() + 1 < NONE,
    ensures
        env_ok(final(env)@, final(cur)@, m),
        final(env)@.len() == old(env)@.len() + 1,
        final(env)@.subrange(0, old(env)@.len() as int) == old(env)@,
        final(env)@.last().pid == pid,
        final(env)@.last().uri@ == uri@,
        final(env)@.last().uid == uid,
        r@ == 2,
{
    let ghost e0 = env@;
    let ghost c0 = cur@;
    let k = env.len();
    let b = Bx { pid, uri, prev: cur[pid], uid };
    env.push(b);
    cur.set(pid, k);
    proof {
        assert(env@.subrange(0, k as int) =~= e0);
        assert forall|i: int| 0 <= i < env@.len() implies (#[trigger] env@[i]).pid <= m && env@[i].prev == at(
            last_of(env@, env@[i].pid, i),
        ) by {
            if i < k {
                assert(env@[i] == e0[i]);
                assert(env@.subrange(0, i) =~= e0.subrange(0, i));
                lemma_last_of_prefix(env@, e0, env@[i].pid, i);
            } else {
                assert(env@.subrange(0, k as int) =~= e0.subrange(0, k as int));
                lemma_last_of_prefix(env@, e0, pid, k as int);
            }
        }
        assert forall|id: usize| id <= m implies #[trigger] cur@[id as int] == at(last_of(env@, id, env@.len() as int)) by {
            assert(env@.subrange(0, k as int) =~= e0.subrange(0, k as int));
            lemma_last_of_prefix(env@, e0, id, k as int);
            assert(c0[id as int] == at(last_of(e0, id, k as int)));
        }
    }
    Ghost(2)
}

/// **Undoes the bindings above `mark`**: the stack is cut back to its first `mark` bindings, and
/// each index's innermost binding is the last of those. One step a binding.
pub fn unbind_to(env: &mut Vec<Bx>, cur: &mut Vec<usize>, mark: usize, Ghost(m): Ghost<nat>) -> (r: Ghost<nat>)
    requires
        env_ok(old(env)@, old(cur)@, m),
        mark <= old(env)@.len(),
    ensures
        env_ok(final(env)@, final(cur)@, m),
        final(env)@ == old(env)@.subrange(0, mark as int),
        r@ == old(env)@.len() - mark + 1,
{
    let ghost e0 = env@;
    while env.len() > mark
        invariant
            env_ok(env@, cur@, m),
            mark <= env@.len() <= e0.len(),
            env@ == e0.subrange(0, env@.len() as int),
        decreases env@.len(),
    {
        let ghost e1 = env@;
        let ghost c1 = cur@;
        let k = env.len() - 1;
        let pid = env[k].pid;
        let prev = env[k].prev;
        proof {
            assert(e1[k as int].pid <= m);
        }
        let _ = env.pop();
        cur.set(pid, prev);
        proof {
            assert(env@ =~= e1.subrange(0, k as int));
            assert(env@ =~= e0.subrange(0, k as int));
            assert forall|i: int| 0 <= i < env@.len() implies (#[trigger] env@[i]).pid <= m && env@[i].prev == at(
                last_of(env@, env@[i].pid, i),
            ) by {
                assert(env@[i] == e1[i]);
                assert(env@.subrange(0, i) =~= e1.subrange(0, i));
                lemma_last_of_prefix(env@, e1, env@[i].pid, i);
            }
            assert forall|id: usize| id <= m implies #[trigger] cur@[id as int] == at(last_of(env@, id, env@.len() as int)) by {
                assert(env@.subrange(0, k as int) =~= e1.subrange(0, k as int));
                lemma_last_of_prefix(env@, e1, id, k as int);
                if id != pid {
                    assert(last_of(e1, id, k + 1) == last_of(e1, id, k as int));
                    assert(c1[id as int] == at(last_of(e1, id, k + 1)));
                }
            }
        }
    }
    Ghost((e0.len() - mark + 1) as nat)
}

/// The binding `b` stands for, with the prefixes the table `(u, v)` holds: `None` for the
/// default namespace's index `v.len()`.
pub open spec fn bview(u: Seq<u32>, v: Seq<Att>, b: Bx) -> Binding {
    (if b.pid as int == v.len() {
        None
    } else {
        Some(nm(u, v, b.pid as int))
    }, b.uri@)
}

/// The bindings the stack stands for.
pub open spec fn envv(u: Seq<u32>, v: Seq<Att>, env: Seq<Bx>) -> Seq<Binding> {
    env.map_values(|b: Bx| bview(u, v, b))
}

/// **A prefix's binding is its index's innermost** (`namespaces::lookup`): with the prefixes'
/// names distinct, the last binding of the prefix of index `id` is the last binding of that index;
/// the default namespace's is the last binding of `v.len()`, unless its name is empty; and a
/// prefix that is not in the table has none.
pub proof fn lemma_lookup(u: Seq<u32>, v: Seq<Att>, env: Seq<Bx>, k: int)
    requires
        strict(u, v),
        v.len() < NONE,
        0 <= k <= env.len(),
        forall|i: int| 0 <= i < env.len() ==> (#[trigger] env[i]).pid <= v.len(),
    ensures
        forall|id: usize|
            id < v.len() ==> #[trigger] lookup(envv(u, v, env.subrange(0, k)), Some(nm(u, v, id as int))) == if last_of(env, id, k) >= 0 {
                Some(env[last_of(env, id, k)].uri@)
            } else {
                None
            },
        lookup(envv(u, v, env.subrange(0, k)), None) == if last_of(env, v.len() as usize, k) >= 0 && env[last_of(
            env,
            v.len() as usize,
            k,
        )].uri@.len() > 0 {
            Some(env[last_of(env, v.len() as usize, k)].uri@)
        } else {
            None
        },
        forall|p: Seq<u32>| !in_list(u, v, p) ==> #[trigger] lookup(envv(u, v, env.subrange(0, k)), Some(p)) is None,
    decreases k,
{
    let e = envv(u, v, env.subrange(0, k));
    if k > 0 {
        lemma_lookup(u, v, env, k - 1);
        let e1 = envv(u, v, env.subrange(0, k - 1));
        assert(e.drop_last() =~= e1);
        assert(e.last() == bview(u, v, env[k - 1]));
        let b = env[k - 1];
        assert forall|id: usize|
            id < v.len() implies #[trigger] lookup(e, Some(nm(u, v, id as int))) == if last_of(env, id, k) >= 0 {
                Some(env[last_of(env, id, k)].uri@)
            } else {
                None
            } by {
            let x = Some(nm(u, v, id as int));
            assert(e.len() > 0);
            assert(e.last() == bview(u, v, b));
            if b.pid == id {
                assert(e.last().0 == x);
                assert(lookup(e, x) == Some(b.uri@));
                assert(last_of(env, id, k) == k - 1);
            } else {
                if (b.pid as int) < v.len() {
                    assert(nm(u, v, b.pid as int) != nm(u, v, id as int));
                }
                assert(e.last().0 != x);
                assert(lookup(e, x) == lookup(e.drop_last(), x));
                assert(lookup(e1, x) == if last_of(env, id, k - 1) >= 0 {
                    Some(env[last_of(env, id, k - 1)].uri@)
                } else {
                    None
                });
                assert(last_of(env, id, k) == last_of(env, id, k - 1));
            }
        }
        assert forall|p: Seq<u32>| !in_list(u, v, p) implies #[trigger] lookup(e, Some(p)) is None by {
            if (b.pid as int) < v.len() {
                if nm(u, v, b.pid as int) == p {
                    assert(crate::atts::att_name(u, v[b.pid as int]) == p);
                }
            }
            assert(e.last().0 != Some(p));
            assert(lookup(e, Some(p)) == lookup(e.drop_last(), Some(p)));
            assert(lookup(e1, Some(p)) is None);
        }
        // The default namespace.
        let dn = v.len() as usize;
        if b.pid == dn {
            assert(e.last().0 == None::<Seq<u32>>);
            assert(last_of(env, dn, k) == k - 1);
        } else {
            assert(e.last().0 != None::<Seq<u32>>);
            assert(lookup(e, None) == lookup(e.drop_last(), None));
            assert(last_of(env, dn, k) == last_of(env, dn, k - 1));
        }
    }
}

} // verus!
