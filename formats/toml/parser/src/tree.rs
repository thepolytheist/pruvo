//! Finding a name's place in a table by the name's number, in a binary search tree over the number's
//! bits, the lowest first.
//!
//! Each node is an entry of the table. The numbers below a node's left side agree with it in the bits
//! read so far and have a 0 next, and those below its right side a 1. So no path is longer than a
//! number has bits, whatever the names are and in whatever order they come.

#[cfg(verus_only)]
use crate::names::lemma_lg_mono;
#[cfg(verus_only)]
use crate::theorems::lg;
use vstd::prelude::*;

verus! {

/// A node. `left` and `right` are positions of nodes, 0 for none, since the first node is below no
/// other.
pub struct Node {
    pub rank: usize,
    pub left: usize,
    pub right: usize,
    /// How many bits were read to get here.
    pub level: Ghost<nat>,
}

/// `a` without its lowest `d` bits.
pub open spec fn shr(a: nat, d: nat) -> nat
    decreases d,
{
    if d == 0 {
        a
    } else {
        shr(a / 2, (d - 1) as nat)
    }
}

/// `a` and `b` have the same lowest `d` bits.
pub open spec fn agree(a: nat, b: nat, d: nat) -> bool
    decreases d,
{
    d == 0 || (a % 2 == b % 2 && agree(a / 2, b / 2, (d - 1) as nat))
}

proof fn lemma_shr(a: nat, d: nat)
    ensures
        shr(a, d + 1) == shr(a, d) / 2,
    decreases d,
{
    if d > 0 {
        lemma_shr(a / 2, (d - 1) as nat);
        assert(shr(a, d + 1) == shr(a / 2, d));
    } else {
        assert(shr(a, 1) == shr(a / 2, 0));
    }
}

proof fn lemma_agree_more(a: nat, b: nat, c: nat, d: nat)
    requires
        agree(a, b, d),
        agree(c, b, d),
        shr(a, d) % 2 == shr(c, d) % 2,
    ensures
        agree(a, c, d + 1),
    decreases d,
{
    if d > 0 {
        lemma_agree_more(a / 2, b / 2, c / 2, (d - 1) as nat);
    } else {
        assert(agree(a / 2, c / 2, 0));
    }
}

/// Two numbers up to `n` that agree in more bits than `n` has are equal.
proof fn lemma_agree_all(a: nat, b: nat, d: nat, n: nat)
    requires
        agree(a, b, d),
        a <= n,
        b <= n,
        d > lg(n),
    ensures
        a == b,
    decreases d,
{
    if n >= 2 {
        lemma_agree_all(a / 2, b / 2, (d - 1) as nat, n / 2);
    } else {
        assert(a % 2 == b % 2);
    }
}

/// Where looking for a number ends.
pub enum Found {
    At(int),
    /// Below this node, on its right side or its left, where there is none.
    Below(int, bool),
}

/// Looks for `r` from the node `i` down, with `k` the bits of `r` not yet read.
pub open spec fn find(ns: Seq<Node>, i: int, r: nat, k: nat) -> Found
    decreases ns.len() - i,
{
    if !(0 <= i < ns.len()) {
        Found::Below(i, false)
    } else if ns[i].rank == r {
        Found::At(i)
    } else {
        let right = k % 2 == 1;
        let next = if right {
            ns[i].right
        } else {
            ns[i].left
        };
        if i < next < ns.len() {
            find(ns, next as int, r, k / 2)
        } else {
            Found::Below(i, right)
        }
    }
}

/// `c` is 0, or below `i` on the side whose bit is `b`.
spec fn below(ns: Seq<Node>, i: int, c: int, b: nat) -> bool {
    let d = ns[i].level@;
    c == 0 || {
        &&& i < c < ns.len()
        &&& ns[c].level@ == d + 1
        &&& agree(ns[c].rank as nat, ns[i].rank as nat, d)
        &&& shr(ns[c].rank as nat, d) % 2 == b
    }
}

/// Every node is found by its number, and is where its bits say.
pub closed spec fn tree_ok(ns: Seq<Node>) -> bool {
    &&& ns.len() > 0 ==> ns[0].level@ == 0
    &&& forall|j: int| 0 <= j < ns.len() ==> find(ns, 0, (#[trigger] ns[j]).rank as nat, ns[j].rank as nat) == Found::At(j)
    &&& forall|i: int| 0 <= i < ns.len() ==> below(ns, i, (#[trigger] ns[i]).left as int, 0) && below(ns, i, ns[i].right as int, 1)
}

/// No two nodes have the same number.
pub proof fn lemma_distinct(ns: Seq<Node>, i: int, j: int)
    requires
        tree_ok(ns),
        0 <= i < ns.len(),
        0 <= j < ns.len(),
        ns[i].rank == ns[j].rank,
    ensures
        i == j,
{
    assert(find(ns, 0, ns[i].rank as nat, ns[i].rank as nat) == Found::At(i));
}

pub proof fn lemma_tree_empty(ns: Seq<Node>)
    requires
        ns.len() == 0,
    ensures
        tree_ok(ns),
{
}

/// Whether a table has a number, and otherwise where it goes.
#[derive(Clone, Copy)]
pub enum Place {
    At(usize),
    Below(usize, bool),
    /// The table is empty.
    First,
}

/// Where `r` is missing.
pub closed spec fn place_ok(ns: Seq<Node>, r: nat, p: Place) -> bool {
    match p {
        Place::At(i) => i < ns.len() && ns[i as int].rank == r,
        Place::Below(i, right) => {
            &&& i < ns.len()
            &&& find(ns, 0, r, r) == Found::Below(i as int, right)
            &&& agree(r, ns[i as int].rank as nat, ns[i as int].level@)
            &&& shr(r, ns[i as int].level@) % 2 == if right {
                1nat
            } else {
                0
            }
            &&& if right {
                ns[i as int].right == 0
            } else {
                ns[i as int].left == 0
            }
        },
        Place::First => ns.len() == 0,
    }
}

/// Looks for `r`. The cost is within one step for each bit of the greatest number, and two.
pub fn look_up(ns: &[Node], r: usize, Ghost(n): Ghost<nat>) -> (p: (Place, Ghost<nat>))
    requires
        tree_ok(ns@),
        r <= n,
        forall|i: int| 0 <= i < ns@.len() ==> (#[trigger] ns@[i]).rank <= n,
    ensures
        place_ok(ns@, r as nat, p.0),
        match p.0 {
            Place::At(i) => i < ns@.len() && ns@[i as int].rank == r,
            _ => forall|i: int| 0 <= i < ns@.len() ==> (#[trigger] ns@[i]).rank != r,
        },
        p.1@ <= lg(n) + 2,
{
    if ns.is_empty() {
        return (Place::First, Ghost(1));
    }
    let ghost t = ns@;
    let ghost rr = r as nat;
    let mut i: usize = 0;
    let mut k: usize = r;
    loop
        invariant
            t == ns@,
            rr == r,
            tree_ok(t),
            i < t.len(),
            r <= n,
            forall|i: int| 0 <= i < t.len() ==> (#[trigger] t[i]).rank <= n,
            find(t, 0, rr, rr) == find(t, i as int, rr, k as nat),
            k == shr(rr, t[i as int].level@),
            agree(rr, t[i as int].rank as nat, t[i as int].level@),
            t[i as int].level@ <= lg(n) + 1,
        decreases t.len() - i,
    {
        let ghost d = t[i as int].level@;
        if ns[i].rank == r {
            return (Place::At(i), Ghost(d + 1));
        }
        proof {
            if d > lg(n) {
                lemma_agree_all(rr, t[i as int].rank as nat, d, n);
            }
            lemma_shr(rr, d);
        }
        let right = k % 2 == 1;
        let next = if right {
            ns[i].right
        } else {
            ns[i].left
        };
        if next == 0 {
            proof {
                assert forall|j: int| 0 <= j < t.len() implies (#[trigger] t[j]).rank != r by {
                    assert(find(t, 0, t[j].rank as nat, t[j].rank as nat) == Found::At(j));
                }
            }
            return (Place::Below(i, right), Ghost(d + 1));
        }
        proof {
            assert(below(t, i as int, t[i as int].left as int, 0) && below(t, i as int, t[i as int].right as int, 1));
            lemma_agree_more(rr, t[i as int].rank as nat, t[next as int].rank as nat, d);
        }
        k /= 2;
        i = next;
    }
}

/// `ns` with a node for `r` in the place `p`.
pub open spec fn grown(ns: Seq<Node>, r: usize, p: Place, ns2: Seq<Node>) -> bool {
    &&& ns2.len() == ns.len() + 1
    &&& ns2[ns.len() as int].rank == r
    &&& forall|i: int| 0 <= i < ns.len() ==> (#[trigger] ns2[i]).rank == ns[i].rank
}

/// A node is still found when another gets a child it did not have.
proof fn lemma_find_kept(ns: Seq<Node>, ns2: Seq<Node>, i: int, r: nat, k: nat)
    requires
        ns2.len() == ns.len() + 1,
        forall|j: int| 0 <= j < ns.len() ==> {
            &&& (#[trigger] ns2[j]).rank == ns[j].rank
            &&& ns[j].left == 0 || ns2[j].left == ns[j].left
            &&& ns[j].right == 0 || ns2[j].right == ns[j].right
        },
        find(ns, i, r, k) is At,
        0 <= i,
    ensures
        find(ns2, i, r, k) == find(ns, i, r, k),
    decreases ns.len() - i,
{
    if i < ns.len() && ns[i].rank != r {
        let next = if k % 2 == 1 {
            ns[i].right
        } else {
            ns[i].left
        };
        if i < next < ns.len() {
            lemma_find_kept(ns, ns2, next as int, r, k / 2);
        }
    }
}

/// A number that ended below a node is found once it is there.
proof fn lemma_find_new(ns: Seq<Node>, ns2: Seq<Node>, i: int, r: nat, k: nat, at: int, right: bool)
    requires
        ns2.len() == ns.len() + 1,
        forall|j: int| 0 <= j < ns.len() ==> {
            &&& (#[trigger] ns2[j]).rank == ns[j].rank
            &&& ns[j].left == 0 || ns2[j].left == ns[j].left
            &&& ns[j].right == 0 || ns2[j].right == ns[j].right
        },
        0 <= i < ns.len(),
        0 <= at < ns.len(),
        find(ns, i, r, k) == Found::Below(at, right),
        ns2[ns.len() as int].rank == r,
        if right {
            ns2[at].right == ns.len()
        } else {
            ns2[at].left == ns.len()
        },
    ensures
        find(ns2, i, r, k) == Found::At(ns.len() as int),
    decreases ns.len() - i,
{
    let next = if k % 2 == 1 {
        ns[i].right
    } else {
        ns[i].left
    };
    if i < next < ns.len() {
        lemma_find_new(ns, ns2, next as int, r, k / 2, at, right);
    } else {
        assert(i == at);
        assert(find(ns2, ns.len() as int, r, k / 2) == Found::At(ns.len() as int));
    }
}

/// `t` is `s` with a node for `r` put below `i`.
spec fn hung(s: Seq<Node>, t: Seq<Node>, r: usize, i: int, right: bool) -> bool {
    let n = s.len() as usize;
    &&& 0 <= i < s.len() <= usize::MAX
    &&& t.len() == s.len() + 1
    &&& forall|j: int| 0 <= j < s.len() && j != i ==> #[trigger] t[j] == s[j]
    &&& t[i].rank == s[i].rank && t[i].level == s[i].level
    &&& t[i].left == (if right {
        s[i].left
    } else {
        n
    })
    &&& t[i].right == (if right {
        n
    } else {
        s[i].right
    })
    &&& if right {
        s[i].right == 0
    } else {
        s[i].left == 0
    }
    &&& t[s.len() as int].rank == r && t[s.len() as int].left == 0 && t[s.len() as int].right == 0
    &&& t[s.len() as int].level@ == s[i].level@ + 1
}

/// The nodes before stay as they were, but for a child that one gets.
proof fn lemma_hung(s: Seq<Node>, t: Seq<Node>, r: usize, i: int, right: bool)
    requires
        hung(s, t, r, i, right),
    ensures
        forall|j: int| 0 <= j < s.len() ==> {
            &&& (#[trigger] t[j]).rank == s[j].rank
            &&& t[j].level == s[j].level
            &&& s[j].left == 0 || t[j].left == s[j].left
            &&& s[j].right == 0 || t[j].right == s[j].right
        },
{
    assert forall|j: int| 0 <= j < s.len() implies {
        &&& (#[trigger] t[j]).rank == s[j].rank
        &&& t[j].level == s[j].level
        &&& s[j].left == 0 || t[j].left == s[j].left
        &&& s[j].right == 0 || t[j].right == s[j].right
    } by {
        assert(j == i || t[j] == s[j]);
    }
}

proof fn lemma_hung_found(s: Seq<Node>, t: Seq<Node>, r: usize, i: int, right: bool, j: int)
    requires
        hung(s, t, r, i, right),
        find(s, 0, r as nat, r as nat) == Found::Below(i, right),
        0 <= j < t.len(),
        j < s.len() ==> find(s, 0, s[j].rank as nat, s[j].rank as nat) == Found::At(j),
    ensures
        find(t, 0, t[j].rank as nat, t[j].rank as nat) == Found::At(j),
{
    lemma_hung(s, t, r, i, right);
    if j < s.len() {
        lemma_find_kept(s, t, 0, s[j].rank as nat, s[j].rank as nat);
    } else {
        lemma_find_new(s, t, 0, r as nat, r as nat, i, right);
    }
}

proof fn lemma_hung_below(s: Seq<Node>, t: Seq<Node>, r: usize, i: int, right: bool, j: int)
    requires
        hung(s, t, r, i, right),
        agree(r as nat, s[i].rank as nat, s[i].level@),
        shr(r as nat, s[i].level@) % 2 == if right {
            1nat
        } else {
            0
        },
        0 <= j < t.len(),
        j < s.len() ==> below(s, j, s[j].left as int, 0) && below(s, j, s[j].right as int, 1),
    ensures
        below(t, j, t[j].left as int, 0),
        below(t, j, t[j].right as int, 1),
{
    if j < s.len() {
        lemma_hung(s, t, r, i, right);
        lemma_below(s, t, j, s[j].left as int, 0);
        lemma_below(s, t, j, s[j].right as int, 1);
        assert(j == i || t[j] == s[j]);
    }
}

/// The tree with a node put below `i`.
proof fn lemma_add(s: Seq<Node>, t: Seq<Node>, r: usize, i: int, right: bool)
    requires
        tree_ok(s),
        hung(s, t, r, i, right),
        place_ok(s, r as nat, Place::Below(i as usize, right)),
    ensures
        tree_ok(t),
        grown(s, r, Place::Below(i as usize, right), t),
{
    lemma_hung(s, t, r, i, right);
    assert forall|j: int| 0 <= j < t.len() implies find(t, 0, (#[trigger] t[j]).rank as nat, t[j].rank as nat) == Found::At(j) by {
        if j < s.len() {
            let _ = s[j];
        }
        lemma_hung_found(s, t, r, i, right, j);
    }
    assert forall|j: int| 0 <= j < t.len() implies below(t, j, (#[trigger] t[j]).left as int, 0) && below(t, j, t[j].right as int, 1) by {
        if j < s.len() {
            let _ = s[j];
        }
        lemma_hung_below(s, t, r, i, right, j);
    }
}

/// What is below a node stays there.
proof fn lemma_below(s: Seq<Node>, t: Seq<Node>, j: int, c: int, b: nat)
    requires
        below(s, j, c, b),
        0 <= j < s.len() < t.len(),
        forall|j: int| 0 <= j < s.len() ==> (#[trigger] t[j]).rank == s[j].rank && t[j].level == s[j].level,
    ensures
        below(t, j, c, b),
{
}

/// Puts a missing number in its place.
pub fn add(ns: &mut Vec<Node>, r: usize, p: Place)
    requires
        tree_ok(old(ns)@),
        place_ok(old(ns)@, r as nat, p),
        !(p is At),
    ensures
        tree_ok(final(ns)@),
        grown(old(ns)@, r, p, final(ns)@),
{
    let ghost s = ns@;
    let new = ns.len();
    match p {
        Place::Below(i, right) => {
            let ghost d = s[i as int].level@;
            if right {
                ns[i].right = new;
            } else {
                ns[i].left = new;
            }
            ns.push(Node { rank: r, left: 0, right: 0, level: Ghost(d + 1) });
            proof {
                lemma_add(s, ns@, r, i as int, right);
            }
        },
        _ => {
            ns.push(Node { rank: r, left: 0, right: 0, level: Ghost(0) });
        },
    }
}

} // verus!
