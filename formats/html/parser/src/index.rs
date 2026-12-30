//! A set of strings in which a string is found, or added, in a time that depends only on its own length.
//!
//! It is a tree with sixteen branches at each node. A character is eight steps down, one for each of its
//! hexadecimal digits, the last one first. There is no hashing and nothing to balance, so no input can
//! make it slow. The tokenizer uses it for tags with many attributes.

use vstd::prelude::*;

verus! {

/// The most steps to add a string, for each of its characters and one more.
pub const ADD_C: u64 = 160;

/// The `n` lowest hexadecimal digits of `c`, the last one first.
pub open spec fn digits(c: u32, n: nat) -> Seq<u32>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        seq![c % 16] + digits(c / 16, (n - 1) as nat)
    }
}

/// The way from the root to the node of `s`.
pub open spec fn path(s: Seq<u32>) -> Seq<u32>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        path(s.drop_last()) + digits(s.last(), 8)
    }
}

proof fn lemma_digits_len(c: u32, n: nat)
    ensures
        digits(c, n).len() == n,
    decreases n,
{
    if n > 0 {
        lemma_digits_len(c / 16, (n - 1) as nat);
    }
}

/// What is left of `c` after `n` digits.
spec fn high(c: u32, n: nat) -> u32
    decreases n,
{
    if n == 0 {
        c
    } else {
        high(c / 16, (n - 1) as nat)
    }
}

proof fn lemma_digits_same(a: u32, b: u32, n: nat)
    requires
        digits(a, n) == digits(b, n),
        high(a, n) == high(b, n),
    ensures
        a == b,
    decreases n,
{
    if n > 0 {
        let (m, da, db) = ((n - 1) as nat, digits(a, n), digits(b, n));
        assert(da[0] == a % 16 && db[0] == b % 16);
        assert(da.skip(1) =~= digits(a / 16, m));
        assert(db.skip(1) =~= digits(b / 16, m));
        lemma_digits_same(a / 16, b / 16, m);
    }
}

proof fn lemma_high(c: u32)
    ensures
        high(c, 8) == 0,
{
    reveal_with_fuel(high, 9);
}

proof fn lemma_path_len(s: Seq<u32>)
    ensures
        path(s).len() == 8 * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_path_len(s.drop_last());
        lemma_digits_len(s.last(), 8);
    }
}

/// Different strings have different ways.
proof fn lemma_path_same(a: Seq<u32>, b: Seq<u32>)
    requires
        path(a) == path(b),
    ensures
        a == b,
    decreases a.len(),
{
    lemma_path_len(a);
    lemma_path_len(b);
    if a.len() > 0 {
        let n = path(a.drop_last()).len() as int;
        lemma_path_len(a.drop_last());
        lemma_path_len(b.drop_last());
        assert(path(a).take(n) =~= path(a.drop_last()));
        assert(path(b).take(n) =~= path(b.drop_last()));
        lemma_digits_len(a.last(), 8);
        lemma_digits_len(b.last(), 8);
        assert(path(a).skip(n) =~= digits(a.last(), 8));
        assert(path(b).skip(n) =~= digits(b.last(), 8));
        lemma_path_same(a.drop_last(), b.drop_last());
        lemma_high(a.last());
        lemma_high(b.last());
        lemma_digits_same(a.last(), b.last(), 8);
        assert(a =~= a.drop_last().push(a.last()));
        assert(b =~= b.drop_last().push(b.last()));
    } else {
        assert(b =~= a);
    }
}

/// The set.
pub struct Index {
    /// Where the sixteen branches of each node go, or 0.
    next: Vec<usize>,
    /// Whether a string ends at each node.
    ends: Vec<bool>,
    /// The way to each node.
    #[allow(dead_code)]
    ways: Ghost<Seq<Seq<u32>>>,
    #[allow(dead_code)]
    strings: Ghost<Set<Seq<u32>>>,
}

impl Index {
    pub closed spec fn view(self) -> Set<Seq<u32>> {
        self.strings@
    }

    /// Node `j` has the way `p`.
    spec fn at(self, j: int, p: Seq<u32>) -> bool {
        0 <= j < self.ways@.len() && self.ways@[j] == p
    }

    /// The nodes are a tree.
    spec fn tree(self) -> bool {
        let w = self.ways@;
        &&& w.len() >= 1
        &&& w[0] == Seq::<u32>::empty()
        &&& self.ends@.len() == w.len()
        &&& self.next@.len() == 16 * w.len()
        &&& forall|i: int, b: int| #![trigger self.next@[16 * i + b]]
            0 <= i < w.len() && 0 <= b < 16 && self.next@[16 * i + b] != 0 ==> self.at(self.next@[16 * i + b] as int, w[i].push(b as u32))
        &&& forall|i: int, b: int, j: int| #![trigger self.next@[16 * i + b], w[j]]
            0 <= i < w.len() && 0 <= b < 16 && 0 <= j < w.len() && w[j] == w[i].push(b as u32) ==> self.next@[16 * i + b] == j
        &&& forall|i: int, j: int| 0 <= i < w.len() && 0 <= j < w.len() && #[trigger] w[i] == #[trigger] w[j] ==> i == j
        // Every node but the root hangs from another.
        &&& forall|j: int| 0 <= j < w.len() && (#[trigger] w[j]).len() > 0 ==> exists|i: int| self.at(i, w[j].drop_last())
    }

    pub closed spec fn wf(self) -> bool {
        &&& self.tree()
        &&& forall|s: Seq<u32>| #[trigger] self.strings@.contains(s) ==> exists|j: int| #[trigger] self.at(j, path(s)) && self.ends@[j]
        &&& forall|j: int, s: Seq<u32>| #![trigger self.at(j, path(s))]
            self.at(j, path(s)) && self.ends@[j] ==> self.strings@.contains(s)
    }

    /// If there is a node with the way `p`, there is one with each start of it.
    proof fn lemma_start(self, j: int, p: Seq<u32>, n: int)
        requires
            self.tree(),
            self.at(j, p),
            0 <= n <= p.len(),
        ensures
            exists|i: int| self.at(i, p.take(n)),
        decreases p.len() - n,
    {
        if n == p.len() {
            assert(p.take(n) =~= p);
        } else {
            self.lemma_start(j, p, n + 1);
            let q = p.take(n + 1);
            let i = choose|i: int| self.at(i, q);
            assert(self.ways@[i].drop_last() =~= p.take(n));
        }
    }

    #[allow(clippy::vec_init_then_push)]
    pub fn new() -> (r: (Index, Ghost<nat>))
        ensures
            r.0.wf(),
            r.0@ == Set::<Seq<u32>>::empty(),
            r.1@ <= 40,
    {
        let mut next: Vec<usize> = Vec::new();
        grow(&mut next);
        let mut ends: Vec<bool> = Vec::new();
        ends.push(false);
        let r = Index { next, ends, ways: Ghost(Seq::empty().push(Seq::empty())), strings: Ghost(Set::empty()) };
        (r, Ghost(20))
    }

    /// Whether `s` is in the set.
    pub fn has(&self, s: &[u32]) -> (r: (bool, Ghost<nat>))
        requires
            self.wf(),
        ensures
            r.0 == self@.contains(s@),
            r.1@ <= 9 * s@.len() + 1,
    {
        let mut at: usize = 0;
        let mut i: usize = 0;
        proof {
            assert(s@.take(0) =~= Seq::empty());
        }
        while i < s.len()
            invariant
                self.wf(),
                i <= s@.len(),
                self.at(at as int, path(s@.take(i as int))),
            decreases s@.len() - i,
        {
            let mut c = s[i];
            let ghost c0 = c;
            let ghost p = path(s@.take(i as int));
            let mut n: usize = 0;
            proof {
                assert(p + Seq::<u32>::empty() =~= p);
                assert(digits(c0, 8) =~= Seq::<u32>::empty() + digits(c, 8));
                assert(s@.take(i + 1).drop_last() =~= s@.take(i as int));
                lemma_digits_len(c0, 8);
            }
            let ghost mut done = Seq::<u32>::empty();
            while n < 8
                invariant
                    self.wf(),
                    i < s@.len(),
                    n <= 8,
                    done.len() == n,
                    p == path(s@.take(i as int)),
                    path(s@.take(i + 1)) == p + digits(c0, 8),
                    digits(c0, 8) == done + digits(c, (8 - n) as nat),
                    self.at(at as int, p + done),
                decreases 8 - n,
            {
                let b = (c % 16) as usize;
                let ghost done1 = done.push(b as u32);
                proof {
                    assert(digits(c, (8 - n) as nat) =~= seq![c % 16] + digits(c / 16, (7 - n) as nat));
                    assert(done + digits(c, (8 - n) as nat) =~= done1 + digits(c / 16, (7 - n) as nat));
                    assert((p + done).push(b as u32) =~= p + done1);
                    assert(16 * at + b < self.next@.len() && self.next@.len() == self.next.len());
                }
                let to = self.next[16 * at + b];
                if to == 0 {
                    proof {
                        if self@.contains(s@) {
                            let j = choose|j: int| #[trigger] self.at(j, path(s@)) && self.ends@[j];
                            lemma_path_start(s@, i + 1);
                            let m = (p + done1).len() as int;
                            assert(path(s@).take(m) =~= path(s@).take(path(s@.take(i + 1)).len() as int).take(m));
                            assert(path(s@).take(m) =~= p + done1);
                            lemma_path_len(s@);
                            self.lemma_start(j, path(s@), m);
                            let k = choose|k: int| self.at(k, path(s@).take(m));
                            assert(self.ways@[k] == self.ways@[at as int].push(b as u32));
                            assert(self.ways@[0].len() == 0);
                        }
                    }
                    return (false, Ghost(9 * i as nat + n as nat + 1));
                }
                at = to;
                c /= 16;
                n += 1;
                proof {
                    done = done1;
                }
            }
            proof {
                assert(done + digits(c, 0) =~= done);
            }
            i += 1;
        }
        proof {
            assert(s@.take(i as int) =~= s@);
            if self@.contains(s@) {
                let j = choose|j: int| #[trigger] self.at(j, path(s@)) && self.ends@[j];
                assert(self.ways@[j] == self.ways@[at as int]);
            }
        }
        (self.ends[at], Ghost(9 * s@.len() + 1))
    }

    /// The branch `b` of the node `at`, which is made if it is not there.
    fn down(&mut self, at: usize, b: usize) -> (r: (usize, Ghost<nat>))
        requires
            old(self).wf(),
            at < old(self).ways@.len(),
            b < 16,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@,
            final(self).at(r.0 as int, old(self).ways@[at as int].push(b as u32)),
            r.1@ <= 18,
    {
        proof {
            assert(16 * at + b < self.next@.len() && self.next@.len() == self.next.len());
        }
        let to = self.next[16 * at + b];
        if to != 0 {
            return (to, Ghost(0));
        }
        let new = self.ends.len();
        let ghost o = *self;
        let ghost p = self.ways@[at as int].push(b as u32);
        self.next.set(16 * at + b, new);
        grow(&mut self.next);
        self.ends.push(false);
        proof {
            self.ways@ = self.ways@.push(p);
            lemma_down(o, *self, at as int, b as int);
        }
        (new, Ghost(18))
    }

    /// Adds `s`.
    pub fn add(&mut self, s: &[u32]) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.insert(s@),
            r@ <= ADD_C * (s@.len() + 1),
    {
        let ghost set = self@;
        let mut at: usize = 0;
        let mut i: usize = 0;
        let ghost mut cost: nat = 0;
        proof {
            assert(s@.take(0) =~= Seq::empty());
        }
        while i < s.len()
            invariant
                self.wf(),
                self@ == set,
                i <= s@.len(),
                self.at(at as int, path(s@.take(i as int))),
                cost <= ADD_C * i,
            decreases s@.len() - i,
        {
            let mut c = s[i];
            let ghost c0 = c;
            let ghost p = path(s@.take(i as int));
            let mut n: usize = 0;
            let ghost start = cost;
            proof {
                assert(p + Seq::<u32>::empty() =~= p);
                assert(digits(c0, 8) =~= Seq::<u32>::empty() + digits(c, 8));
                assert(s@.take(i + 1).drop_last() =~= s@.take(i as int));
            }
            let ghost mut done = Seq::<u32>::empty();
            while n < 8
                invariant
                    self.wf(),
                    self@ == set,
                    n <= 8,
                    done.len() == n,
                    digits(c0, 8) == done + digits(c, (8 - n) as nat),
                    self.at(at as int, p + done),
                    cost <= start + 19 * n,
                decreases 8 - n,
            {
                let b = (c % 16) as usize;
                proof {
                    let done1 = done.push(b as u32);
                    assert(digits(c, (8 - n) as nat) =~= seq![c % 16] + digits(c / 16, (7 - n) as nat));
                    assert(done + digits(c, (8 - n) as nat) =~= done1 + digits(c / 16, (7 - n) as nat));
                    assert((p + done).push(b as u32) =~= p + done1);
                    done = done1;
                }
                let (to, Ghost(k)) = self.down(at, b);
                at = to;
                c /= 16;
                n += 1;
                proof {
                    cost = cost + k + 1;
                }
            }
            proof {
                assert(done + digits(c, 0) =~= done);
                cost = cost + 1;
            }
            i += 1;
        }
        let ghost o = *self;
        self.ends.set(at, true);
        proof {
            assert(s@.take(i as int) =~= s@);
            self.strings@ = self.strings@.insert(s@);
            assert forall|j: int, q: Seq<u32>| self.at(j, q) == o.at(j, q) by {}
            assert(self.tree()) by {
                assert forall|j: int| 0 <= j < self.ways@.len() && (#[trigger] self.ways@[j]).len() > 0 implies exists|i: int| self.at(i, self.ways@[j].drop_last()) by {
                    let i = choose|i: int| o.at(i, o.ways@[j].drop_last());
                    assert(self.at(i, self.ways@[j].drop_last()));
                }
            }
            assert forall|t: Seq<u32>| #[trigger] self.strings@.contains(t) implies exists|j: int| #[trigger] self.at(j, path(t)) && self.ends@[j] by {
                if t == s@ {
                    assert(self.at(at as int, path(t)));
                } else {
                    let j = choose|j: int| #[trigger] o.at(j, path(t)) && o.ends@[j];
                    assert(self.at(j, path(t)) && self.ends@[j]);
                }
            }
            assert forall|j: int, t: Seq<u32>| #![trigger self.at(j, path(t))]
                self.at(j, path(t)) && self.ends@[j] implies self.strings@.contains(t) by {
                if j == at {
                    lemma_path_same(t, s@);
                } else {
                    assert(o.at(j, path(t)));
                }
            }
        }
        Ghost(cost + 1)
    }
}

/// `s` is `o` with a new node below branch `b` of the node `at`, which had none there.
spec fn grown(o: Index, s: Index, at: int, b: int) -> bool {
    let n = o.ways@.len() as int;
    &&& o.wf()
    &&& 0 <= at < n
    &&& 0 <= b < 16
    &&& o.next@[16 * at + b] == 0
    &&& s.strings == o.strings
    &&& s.ways@ == o.ways@.push(o.ways@[at].push(b as u32))
    &&& s.ends@ == o.ends@.push(false)
    &&& s.next@.len() == 16 * n + 16
    &&& s.next@[16 * at + b] == n
    &&& forall|i: int| 0 <= i < 16 * n && i != 16 * at + b ==> s.next@[i] == o.next@[i]
    &&& forall|i: int| 16 * n <= i < 16 * n + 16 ==> s.next@[i] == 0
}

/// No node had the new way.
proof fn lemma_new_way(o: Index, s: Index, at: int, b: int)
    requires
        grown(o, s, at, b),
    ensures
        ({
            let n = o.ways@.len() as int;
            &&& s.ways@[n].drop_last() == o.ways@[at]
            &&& s.ways@[n].last() == b
            &&& forall|j: int| 0 <= j < n ==> #[trigger] o.ways@[j] != s.ways@[n]
            &&& forall|j: int| 0 <= j < n ==> #[trigger] o.ways@[j] == s.ways@[j]
        }),
{
    let p = o.ways@[at].push(b as u32);
    assert(p.drop_last() =~= o.ways@[at]);
    assert forall|j: int| 0 <= j < o.ways@.len() implies #[trigger] o.ways@[j] != p by {
        if o.ways@[j] == p {
            assert(o.next@[16 * at + b] == j);
            assert(o.ways@[0].len() == 0);
        }
    }
}

/// Where each branch goes now.
proof fn lemma_branch(o: Index, s: Index, at: int, b: int, i: int, c: int)
    requires
        grown(o, s, at, b),
        0 <= i < s.ways@.len(),
        0 <= c < 16,
    ensures
        s.next@[16 * i + c] == if i == at && c == b {
            o.ways@.len() as int
        } else if i < o.ways@.len() {
            o.next@[16 * i + c] as int
        } else {
            0
        },
{
}

proof fn lemma_branch_way(o: Index, s: Index, at: int, b: int, i: int, c: int)
    requires
        grown(o, s, at, b),
        0 <= i < s.ways@.len(),
        0 <= c < 16,
        s.next@[16 * i + c] != 0,
    ensures
        s.at(s.next@[16 * i + c] as int, s.ways@[i].push(c as u32)),
{
    lemma_branch(o, s, at, b, i, c);
    lemma_new_way(o, s, at, b);
    if i < o.ways@.len() && !(i == at && c == b) {
        assert(o.at(o.next@[16 * i + c] as int, o.ways@[i].push(c as u32)));
    }
}

proof fn lemma_way_branch(o: Index, s: Index, at: int, b: int, i: int, c: int, j: int)
    requires
        grown(o, s, at, b),
        0 <= i < s.ways@.len(),
        0 <= c < 16,
        0 <= j < s.ways@.len(),
        s.ways@[j] == s.ways@[i].push(c as u32),
    ensures
        s.next@[16 * i + c] == j,
{
    let n = o.ways@.len() as int;
    let w = s.ways@;
    lemma_branch(o, s, at, b, i, c);
    lemma_new_way(o, s, at, b);
    assert(w[i].push(c as u32).drop_last() =~= w[i]);
    assert(w[i].push(c as u32).last() == c as u32);
    if j == n {
        if i == n {
            assert(w[n].len() == w[n].len() + 1);
        }
        assert(w[i] == o.ways@[at]);
        assert(o.ways@[i] == o.ways@[at]);
    } else if i == n {
        // The new node has no nodes below it: its way would be the start of theirs.
        let q = w[j].take(w[j].len() - 1);
        o.lemma_start(j, w[j], w[j].len() - 1);
        let k = choose|k: int| o.at(k, q);
        assert(q =~= w[n]);
        assert(o.ways@[k] == w[n]);
    } else {
        assert(o.ways@[j] == o.ways@[i].push(c as u32));
        assert(o.next@[16 * i + c] == j);
        assert(o.ways@[0].len() == 0);
    }
}

proof fn lemma_down(o: Index, s: Index, at: int, b: int)
    requires
        grown(o, s, at, b),
    ensures
        s.wf(),
{
    let n = o.ways@.len() as int;
    let w = s.ways@;
    lemma_new_way(o, s, at, b);
    assert forall|i: int, c: int| #![trigger s.next@[16 * i + c]]
        0 <= i < w.len() && 0 <= c < 16 && s.next@[16 * i + c] != 0 implies s.at(s.next@[16 * i + c] as int, w[i].push(c as u32)) by {
        lemma_branch_way(o, s, at, b, i, c);
    }
    assert forall|i: int, c: int, j: int| #![trigger s.next@[16 * i + c], w[j]]
        0 <= i < w.len() && 0 <= c < 16 && 0 <= j < w.len() && w[j] == w[i].push(c as u32) implies s.next@[16 * i + c] == j by {
        lemma_way_branch(o, s, at, b, i, c, j);
    }
    assert forall|j: int| 0 <= j < w.len() && (#[trigger] w[j]).len() > 0 implies exists|i: int| s.at(i, w[j].drop_last()) by {
        if j == n {
            assert(s.at(at, w[j].drop_last()));
        } else {
            let i = choose|i: int| o.at(i, o.ways@[j].drop_last());
            assert(s.at(i, w[j].drop_last()));
        }
    }
    assert forall|i: int, j: int| 0 <= i < w.len() && 0 <= j < w.len() && #[trigger] w[i] == #[trigger] w[j] implies i == j by {
        if i < n && j < n {
            assert(o.ways@[i] == o.ways@[j]);
        } else if i < n {
            assert(o.ways@[i] == w[n]);
        } else if j < n {
            assert(o.ways@[j] == w[n]);
        }
    }
    assert(s.tree());
    assert forall|t: Seq<u32>| #[trigger] s.strings@.contains(t) implies exists|j: int| #[trigger] s.at(j, path(t)) && s.ends@[j] by {
        let j = choose|j: int| #[trigger] o.at(j, path(t)) && o.ends@[j];
        assert(s.at(j, path(t)) && s.ends@[j]);
    }
    assert forall|j: int, t: Seq<u32>| #![trigger s.at(j, path(t))]
        s.at(j, path(t)) && s.ends@[j] implies s.strings@.contains(t) by {
        assert(o.at(j, path(t)));
    }
}

/// The way of the first `n` characters is the start of the way of all.
proof fn lemma_path_start(s: Seq<u32>, n: int)
    requires
        0 <= n <= s.len(),
    ensures
        path(s.take(n)).len() <= path(s).len(),
        path(s).take(path(s.take(n)).len() as int) == path(s.take(n)),
    decreases s.len(),
{
    if n == s.len() {
        assert(s.take(n) =~= s);
        assert(path(s).take(path(s).len() as int) =~= path(s));
    } else {
        lemma_path_start(s.drop_last(), n);
        assert(s.drop_last().take(n) =~= s.take(n));
        let k = path(s.take(n)).len() as int;
        assert(path(s).take(k) =~= path(s.drop_last()).take(k));
    }
}

/// Adds sixteen branches that go nowhere: sixteen steps.
fn grow(v: &mut Vec<usize>)
    ensures
        final(v)@.len() == old(v)@.len() + 16,
        forall|i: int| 0 <= i < old(v)@.len() ==> final(v)@[i] == old(v)@[i],
        forall|i: int| old(v)@.len() <= i < old(v)@.len() + 16 ==> final(v)@[i] == 0,
{
    let ghost o = v@;
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            v@.len() == o.len() + i,
            forall|j: int| 0 <= j < o.len() ==> v@[j] == o[j],
            forall|j: int| o.len() <= j < o.len() + i ==> v@[j] == 0,
        decreases 16 - i,
    {
        v.push(0);
        i += 1;
    }
}

} // verus!
