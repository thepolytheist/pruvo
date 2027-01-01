//! What is inside what, in any tree that the parser builds, for the walks that `select` needs. The spec's
//! functions stop after as many steps as there are nodes. In a [`forest`] they never need more, so one step up
//! from a node gives the same answer as starting at its parent, and a walk down meets each node once.

#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::set_lib::*;

verus! {

/// The node `i`, its parent and its children name each other. Template contents have no parent.
pub open spec fn family(n: Nodes, i: nat) -> bool {
    &&& n.children(i).no_duplicates()
    &&& forall|k: int|
        0 <= k < n.children(i).len() ==> #[trigger] n.children(i)[k] < n.at.len() && n.parent(n.children(i)[k])
            == Some(i)
    &&& n.parent(i) matches Some(p) ==> p < n.at.len() && n.children(p).contains(i) && !(n.at[i as int].data is Fragment)
    &&& n.element(i) matches Some(e) ==> (e.content matches Some(c) ==> c < n.at.len())
}

/// `d` gives each node a depth.
pub open spec fn ranks(n: Nodes, d: Seq<nat>) -> bool {
    &&& d.len() == n.at.len()
    &&& forall|i: nat| i < n.at.len() ==> (#[trigger] n.parent(i) matches Some(p) ==> p < d.len() && d[p as int] < d[i as int])
}

/// The nodes are trees.
#[verifier::opaque]
pub open spec fn forest(n: Nodes) -> bool {
    &&& forall|i: nat| i < n.at.len() ==> #[trigger] family(n, i)
    &&& exists|d: Seq<nat>| #[trigger] ranks(n, d)
}

pub proof fn lemma_family(n: Nodes, i: nat)
    requires
        forest(n),
    ensures
        family(n, i),
{
    reveal(forest);
}

/// The numbers below `l`.
pub open spec fn numbers(l: nat) -> Set<nat> {
    Set::<nat>::range(0, l)
}

pub proof fn lemma_numbers(l: nat)
    ensures
        forall|j: nat| #[trigger] numbers(l).contains(j) <==> j < l,
        numbers(l).len() == l,
{
    broadcast use range_set_properties;
}

// Going up.

/// Going up from `x`, the top is at most `f` steps away.
pub open spec fn ends(n: Nodes, x: nat, f: nat) -> bool
    decreases f,
{
    match n.parent(x) {
        None => true,
        Some(p) => f > 0 && ends(n, p, (f - 1) as nat),
    }
}

proof fn lemma_ends_from(n: Nodes, d: Seq<nat>, x: nat, seen: Set<nat>, f: nat)
    requires
        ranks(n, d),
        x < n.at.len(),
        forall|y: nat| #[trigger] seen.contains(y) ==> y < n.at.len() && d[y as int] > d[x as int],
        seen.len() + f + 1 == n.at.len(),
    ensures
        ends(n, x, f),
    decreases f,
{
    if let Some(p) = n.parent(x) {
        let s = seen.insert(x);
        assert(!seen.contains(x));
        if f == 0 {
            let all = numbers(n.at.len());
            lemma_numbers(n.at.len());
            assert(s.subset_of(all));
            lemma_subset_equality(s, all);
            assert(s.contains(p));
            assert(false);
        } else {
            lemma_ends_from(n, d, p, s, (f - 1) as nat);
        }
    }
}

/// As many steps as there are nodes are enough, with one to spare.
pub proof fn lemma_ends(n: Nodes, x: nat)
    requires
        forest(n),
    ensures
        ends(n, x, n.at.len()),
        x < n.at.len() ==> ends(n, x, (n.at.len() - 1) as nat),
{
    if x < n.at.len() {
        reveal(forest);
        let d = choose|d: Seq<nat>| #[trigger] ranks(n, d);
        lemma_ends_from(n, d, x, Set::empty(), (n.at.len() - 1) as nat);
        lemma_ends_more(n, x, (n.at.len() - 1) as nat, n.at.len());
    }
}

pub proof fn lemma_ends_more(n: Nodes, x: nat, f: nat, g: nat)
    requires
        ends(n, x, f),
        f <= g,
    ensures
        ends(n, x, g),
    decreases f,
{
    if let Some(p) = n.parent(x) {
        lemma_ends_more(n, p, (f - 1) as nat, (g - 1) as nat);
    }
}

proof fn lemma_above_more(n: Nodes, x: nat, f: nat, g: nat, set: Seq<Seq<u32>>)
    requires
        ends(n, x, f),
        f <= g,
    ensures
        n.above(x, g, set) == n.above(x, f, set),
    decreases f,
{
    if let Some(p) = n.parent(x) {
        if f > 0 {
            lemma_above_more(n, p, (f - 1) as nat, (g - 1) as nat, set);
        }
    }
}

proof fn lemma_reflected_more(n: Nodes, x: nat, f: nat, g: nat, near: Option<nat>)
    requires
        ends(n, x, f),
        f <= g,
    ensures
        n.reflected_from(x, g, near) == n.reflected_from(x, f, near),
    decreases f,
{
    if let Some(p) = n.parent(x) {
        if f > 0 {
            lemma_reflected_more(n, p, (f - 1) as nat, (g - 1) as nat, near);
            lemma_reflected_more(n, p, (f - 1) as nat, (g - 1) as nat, Some(p));
        }
    }
}

/// One step up, for `above`.
pub proof fn lemma_above_step(n: Nodes, x: nat, p: nat, set: Seq<Seq<u32>>)
    requires
        forest(n),
        n.parent(x) == Some(p),
    ensures
        n.above(x, n.at.len(), set) == if n.is_html(p, set) {
            Some(p)
        } else {
            n.above(p, n.at.len(), set)
        },
{
    let l = n.at.len();
    lemma_ends(n, x);
    assert(ends(n, p, (l - 1) as nat));
    lemma_above_more(n, p, (l - 1) as nat, l, set);
}

/// The same for `reflected`.
pub proof fn lemma_reflected_step(n: Nodes, x: nat, p: nat, near: Option<nat>)
    requires
        forest(n),
        n.parent(x) == Some(p),
    ensures
        n.reflected_from(x, n.at.len(), near) == if n.is_html(p, names(seq!["select"])) {
            if near is None {
                n.reflected_from(p, n.at.len(), Some(p))
            } else {
                (near, true)
            }
        } else if n.is_html(p, names(seq!["option", "selectedcontent"])) {
            (near, true)
        } else {
            n.reflected_from(p, n.at.len(), near)
        },
{
    let l = n.at.len();
    lemma_ends(n, x);
    assert(ends(n, p, (l - 1) as nat));
    lemma_reflected_more(n, p, (l - 1) as nat, l, near);
    lemma_reflected_more(n, p, (l - 1) as nat, l, Some(p));
}

// What is inside a node.

/// Going up from `y` at most `f` steps, there is `x`.
pub open spec fn inside_from(n: Nodes, y: nat, x: nat, f: nat) -> bool
    decreases f,
{
    y == x || match n.parent(y) {
        None => false,
        Some(p) => f > 0 && inside_from(n, p, x, (f - 1) as nat),
    }
}

/// `y` is `x`, or is somewhere in it.
pub open spec fn inside(n: Nodes, y: nat, x: nat) -> bool {
    inside_from(n, y, x, n.at.len())
}

proof fn lemma_inside_more(n: Nodes, y: nat, x: nat, f: nat, g: nat)
    requires
        ends(n, y, f),
        f <= g,
    ensures
        inside_from(n, y, x, g) == inside_from(n, y, x, f),
    decreases f,
{
    if let Some(p) = n.parent(y) {
        if f > 0 {
            lemma_inside_more(n, p, x, (f - 1) as nat, (g - 1) as nat);
        }
    }
}

pub proof fn lemma_inside_step(n: Nodes, y: nat, p: nat, x: nat)
    requires
        forest(n),
        n.parent(y) == Some(p),
    ensures
        inside(n, y, x) == (y == x || inside(n, p, x)),
{
    let l = n.at.len();
    lemma_ends(n, y);
    lemma_inside_more(n, p, x, (l - 1) as nat, l);
}

/// What is inside two nodes: one of them is inside the other.
proof fn lemma_nested(n: Nodes, y: nat, a: nat, b: nat, f: nat)
    requires
        forest(n),
        ends(n, y, f),
        inside(n, y, a),
        inside(n, y, b),
    ensures
        inside(n, a, b) || inside(n, b, a),
    decreases f,
{
    if y != a && y != b {
        if let Some(p) = n.parent(y) {
            lemma_inside_step(n, y, p, a);
            lemma_inside_step(n, y, p, b);
            lemma_nested(n, p, a, b, (f - 1) as nat);
        }
    }
}

proof fn lemma_inside_trans(n: Nodes, y: nat, a: nat, b: nat, f: nat)
    requires
        forest(n),
        ends(n, y, f),
        inside(n, y, a),
        inside(n, a, b),
    ensures
        inside(n, y, b),
    decreases f,
{
    if y != a {
        if let Some(p) = n.parent(y) {
            lemma_inside_step(n, y, p, a);
            lemma_inside_step(n, y, p, b);
            lemma_inside_trans(n, p, a, b, (f - 1) as nat);
        }
    }
}

/// What is inside another node is deeper.
proof fn lemma_inside_deeper(n: Nodes, d: Seq<nat>, y: nat, x: nat, f: nat)
    requires
        ranks(n, d),
        y < n.at.len(),
        inside_from(n, y, x, f),
        y != x,
    ensures
        x < n.at.len(),
        d[x as int] < d[y as int],
    decreases f,
{
    let p = n.parent(y)->Some_0;
    if p != x {
        lemma_inside_deeper(n, d, p, x, (f - 1) as nat);
    }
}

pub proof fn lemma_not_both(n: Nodes, a: nat, b: nat)
    requires
        forest(n),
        a < n.at.len(),
        inside(n, a, b),
        inside(n, b, a),
    ensures
        a == b,
{
    if a != b {
        reveal(forest);
        let d = choose|d: Seq<nat>| #[trigger] ranks(n, d);
        lemma_inside_deeper(n, d, a, b, n.at.len());
        lemma_inside_deeper(n, d, b, a, n.at.len());
    }
}

/// None of the nodes `s` is inside another.
pub open spec fn apart(n: Nodes, s: Seq<nat>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] < n.at.len()
    &&& forall|i: int, j: int|
        0 <= i < s.len() && 0 <= j < s.len() && i != j ==> !inside(n, #[trigger] s[i], #[trigger] s[j])
}

/// All nodes inside those of `s`.
pub open spec fn all_in(n: Nodes, s: Seq<nat>) -> Set<nat> {
    numbers(n.at.len()).filter(|y: nat| exists|i: int| 0 <= i < s.len() && inside(n, y, #[trigger] s[i]))
}

pub proof fn lemma_all_in(n: Nodes, s: Seq<nat>)
    ensures
        all_in(n, s).len() <= n.at.len(),
{
    let all = numbers(n.at.len());
    lemma_numbers(n.at.len());
    lemma_len_subset(all_in(n, s), all);
}

pub proof fn lemma_apart_one(n: Nodes, x: nat)
    requires
        x < n.at.len(),
    ensures
        apart(n, seq![x]),
{
}

/// The children of a node are apart.
pub proof fn lemma_apart_children(n: Nodes, x: nat)
    requires
        forest(n),
    ensures
        apart(n, n.children(x)),
{
    let s = n.children(x);
    lemma_family(n, x);
    assert forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j implies !inside(n, #[trigger] s[i], #[trigger] s[j]) by {
        if inside(n, s[i], s[j]) {
            lemma_inside_step(n, s[i], x, s[j]);
            lemma_inside_step(n, s[j], x, x);
            lemma_not_both(n, x, s[j]);
            reveal(forest);
            let d = choose|d: Seq<nat>| #[trigger] ranks(n, d);
            assert(d[x as int] < d[s[j] as int]);
        }
    }
}

/// A walk takes the first node, and has its children before it instead.
pub open spec fn next_todo(n: Nodes, s: Seq<nat>) -> Seq<nat> {
    n.children(s[0]) + s.subrange(1, s.len() as int)
}

/// `y` is inside one of the children, if it is inside `x` and is not `x`.
proof fn lemma_by_child(n: Nodes, y: nat, x: nat, f: nat) -> (k: int)
    requires
        forest(n),
        ends(n, y, f),
        y < n.at.len(),
        inside(n, y, x),
        y != x,
    ensures
        0 <= k < n.children(x).len(),
        inside(n, y, n.children(x)[k]),
    decreases f,
{
    let p = n.parent(y)->Some_0;
    lemma_inside_step(n, y, p, x);
    lemma_family(n, y);
    if p == x {
        n.children(x).index_of(y)
    } else {
        let k = lemma_by_child(n, p, x, (f - 1) as nat);
        lemma_inside_step(n, y, p, n.children(x)[k]);
        k
    }
}

pub proof fn lemma_next_todo(n: Nodes, s: Seq<nat>)
    requires
        forest(n),
        apart(n, s),
        s.len() > 0,
    ensures
        apart(n, next_todo(n, s)),
        all_in(n, next_todo(n, s)) == all_in(n, s).remove(s[0]),
        all_in(n, s).contains(s[0]),
{
    let x = s[0];
    let c = n.children(x);
    let r = next_todo(n, s);
    let l = n.at.len();
    lemma_family(n, x);
    lemma_apart_children(n, x);
    assert(inside(n, x, s[0]));
    assert forall|i: int| 0 <= i < r.len() implies #[trigger] r[i] < l by {
        if i >= c.len() {
            assert(r[i] == s[i - c.len() + 1]);
        }
    }
    // A child of `x` is inside `x`, and `x` is not inside its child.
    assert forall|k: int| 0 <= k < c.len() implies inside(n, #[trigger] c[k], x) && !inside(n, x, c[k]) by {
        lemma_inside_step(n, c[k], x, x);
        if inside(n, x, c[k]) {
            lemma_not_both(n, x, c[k]);
            reveal(forest);
            let d = choose|d: Seq<nat>| #[trigger] ranks(n, d);
            assert(d[x as int] < d[c[k] as int]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < r.len() && 0 <= j < r.len() && i != j implies !inside(n, #[trigger] r[i], #[trigger] r[j]) by {
        let m = c.len() as int;
        if i < m && j < m {
            assert(r[i] == c[i] && r[j] == c[j]);
        } else if i < m {
            // A child of `x` in another node: then `x` is in that one too, or it is in `x`.
            let b = s[j - m + 1];
            assert(r[i] == c[i] && r[j] == b);
            if inside(n, c[i], b) {
                lemma_inside_step(n, c[i], x, b);
                assert(c[i] == b || inside(n, s[0], s[j - m + 1]));
                assert(!inside(n, s[j - m + 1], s[0]));
            }
        } else if j < m {
            let a = s[i - m + 1];
            assert(r[i] == a && r[j] == c[j]);
            if inside(n, a, c[j]) {
                lemma_ends(n, a);
                lemma_inside_trans(n, a, c[j], x, l);
                assert(!inside(n, s[i - m + 1], s[0]));
            }
        } else {
            assert(r[i] == s[i - m + 1] && r[j] == s[j - m + 1]);
        }
    }
    assert forall|y: nat| #[trigger] all_in(n, r).contains(y) == all_in(n, s).remove(x).contains(y) by {
        if all_in(n, r).contains(y) {
            let i = choose|i: int| 0 <= i < r.len() && inside(n, y, #[trigger] r[i]);
            if i < c.len() {
                assert(r[i] == c[i]);
                lemma_ends(n, y);
                lemma_inside_trans(n, y, c[i], x, l);
                assert(inside(n, y, s[0]));
            } else {
                let k = i - c.len() + 1;
                assert(r[i] == s[k]);
                assert(!inside(n, s[0], s[k]));
            }
        }
        if all_in(n, s).contains(y) && y != x {
            let i = choose|i: int| 0 <= i < s.len() && inside(n, y, #[trigger] s[i]);
            if i == 0 {
                lemma_ends(n, y);
                let k = lemma_by_child(n, y, x, l);
                assert(r[k] == c[k]);
            } else {
                assert(r[i - 1 + c.len()] == s[i]);
            }
        }
    }
    assert(all_in(n, r) =~= all_in(n, s).remove(x));
}

/// A walk meets no more nodes than there are inside those that it starts from.
pub proof fn lemma_walk_len(n: Nodes, s: Seq<nat>, f: nat)
    requires
        forest(n),
        apart(n, s),
    ensures
        n.descendants(s, f).len() <= all_in(n, s).len(),
    decreases f,
{
    if f > 0 && s.len() > 0 {
        lemma_next_todo(n, s);
        lemma_all_in(n, s);
        lemma_walk_len(n, next_todo(n, s), (f - 1) as nat);
    }
}

/// What is inside the first node, and inside the others.
pub proof fn lemma_split(n: Nodes, s: Seq<nat>)
    requires
        forest(n),
        apart(n, s),
        s.len() > 0,
    ensures
        apart(n, s.subrange(1, s.len() as int)),
        all_in(n, seq![s[0]]).len() + all_in(n, s.subrange(1, s.len() as int)).len() <= all_in(n, s).len(),
{
    let r = s.subrange(1, s.len() as int);
    assert forall|i: int, j: int| 0 <= i < r.len() && 0 <= j < r.len() && i != j implies !inside(n, #[trigger] r[i], #[trigger] r[j]) by {
        assert(r[i] == s[i + 1] && r[j] == s[j + 1]);
    }
    let (a, b) = (all_in(n, seq![s[0]]), all_in(n, r));
    lemma_all_in(n, seq![s[0]]);
    lemma_all_in(n, r);
    lemma_all_in(n, s);
    assert(a.disjoint(b)) by {
        assert forall|y: nat| a.contains(y) && b.contains(y) implies false by {
            let i = choose|i: int| 0 <= i < r.len() && inside(n, y, #[trigger] r[i]);
            assert(inside(n, y, seq![s[0]][0]));
            lemma_ends(n, y);
            lemma_nested(n, y, s[0], r[i], n.at.len());
            assert(r[i] == s[i + 1]);
        }
    }
    lemma_set_disjoint_lens(a, b);
    assert forall|y: nat| (a + b).contains(y) implies #[trigger] all_in(n, s).contains(y) by {
        if a.contains(y) {
            assert(inside(n, y, s[0]));
        } else {
            let i = choose|i: int| 0 <= i < r.len() && inside(n, y, #[trigger] r[i]);
            assert(r[i] == s[i + 1]);
        }
    }
    lemma_len_subset(a + b, all_in(n, s));
}

/// A walk takes the first node, and may leave out what is in it.
pub proof fn lemma_take(n: Nodes, s: Seq<nat>)
    requires
        forest(n),
        apart(n, s),
        s.len() > 0,
    ensures
        ({
            let r = s.subrange(1, s.len() as int);
            &&& apart(n, r)
            &&& !all_in(n, r).contains(s[0])
            &&& forall|y: nat| #[trigger] all_in(n, r).contains(y) ==> all_in(n, s).contains(y)
            &&& all_in(n, r).len() + 1 <= all_in(n, s).len()
            &&& all_in(n, next_todo(n, s)).len() + 1 <= all_in(n, s).len()
        }),
{
    let r = s.subrange(1, s.len() as int);
    lemma_split(n, s);
    lemma_next_todo(n, s);
    lemma_all_in(n, s);
    assert(all_in(n, seq![s[0]]).contains(s[0])) by {
        assert(inside(n, s[0], seq![s[0]][0]));
    }
    assert forall|y: nat| #[trigger] all_in(n, r).contains(y) implies all_in(n, s).contains(y) by {
        let i = choose|i: int| 0 <= i < r.len() && inside(n, y, #[trigger] r[i]);
        assert(r[i] == s[i + 1]);
    }
    if all_in(n, r).contains(s[0]) {
        let i = choose|i: int| 0 <= i < r.len() && inside(n, s[0], #[trigger] r[i]);
        assert(r[i] == s[i + 1]);
    }
}

/// Two trees with the same children everywhere but at `p`: a walk that does not come to `p` is the same.
pub proof fn lemma_same_walk(n: Nodes, m: Nodes, s: Seq<nat>, f: nat, p: nat)
    requires
        forest(n),
        apart(n, s),
        !all_in(n, s).contains(p),
        forall|y: nat| y != p ==> #[trigger] m.children(y) == n.children(y),
    ensures
        m.descendants(s, f) == n.descendants(s, f),
    decreases f,
{
    if f > 0 && s.len() > 0 {
        lemma_next_todo(n, s);
        lemma_same_walk(n, m, next_todo(n, s), (f - 1) as nat, p);
    }
}

// What keeps it a forest.

/// The contents that a template names may only get nearer.
pub open spec fn akin(a: NodeData, b: NodeData) -> bool {
    &&& b is Fragment ==> a is Fragment
    &&& b matches NodeData::Element(f) ==> (f.content is Some ==> (a matches NodeData::Element(e) && e.content == f.content))
}

/// Only data changed.
pub proof fn lemma_forest_data(n: Nodes, m: Nodes)
    requires
        forest(n),
        m.at.len() == n.at.len(),
        forall|i: int|
            0 <= i < n.at.len() ==> (#[trigger] m.at[i]).parent == n.at[i].parent && m.at[i].children == n.at[i].children && akin(n.at[i].data, m.at[i].data),
    ensures
        forest(m),
{
    reveal(forest);
    let d = choose|d: Seq<nat>| #[trigger] ranks(n, d);
    assert forall|i: nat| i < m.at.len() implies #[trigger] family(m, i) by {
        assert(family(n, i));
        assert(m.at[i as int].parent == n.at[i as int].parent);
        let s = m.children(i);
        assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k] < m.at.len() && m.parent(s[k]) == Some(i) by {
            assert(n.parent(n.children(i)[k]) == Some(i));
            assert(m.at[s[k] as int].parent == n.at[s[k] as int].parent);
        }
        if let Some(p) = m.parent(i) {
            assert(m.at[p as int].children == n.at[p as int].children);
        }
    }
    assert(ranks(m, d)) by {
        assert forall|i: nat| i < m.at.len() implies (#[trigger] m.parent(i) matches Some(p) ==> p < d.len() && d[p as int] < d[i as int]) by {
            assert(m.at[i as int].parent == n.at[i as int].parent);
            assert(n.parent(i) == m.parent(i));
        }
    }
}

/// New nodes at the end, without parents and children.
pub proof fn lemma_forest_grown(n: Nodes, m: Nodes)
    requires
        forest(n),
        n.at.len() <= m.at.len(),
        forall|i: int| 0 <= i < n.at.len() ==> #[trigger] m.at[i] == n.at[i],
        forall|i: int|
            n.at.len() <= i < m.at.len() ==> (#[trigger] m.at[i]).parent is None && m.at[i].children.len() == 0 && (m.at[i].data matches NodeData::Element(e) ==> (e.content matches Some(c) ==> c < m.at.len())),
    ensures
        forest(m),
{
    reveal(forest);
    let d = choose|d: Seq<nat>| #[trigger] ranks(n, d);
    let e = d + Seq::new((m.at.len() - n.at.len()) as nat, |i: int| 0nat);
    assert forall|i: nat| i < m.at.len() implies #[trigger] family(m, i) by {
        if i < n.at.len() {
            assert(family(n, i));
            assert(m.at[i as int] == n.at[i as int]);
            let s = m.children(i);
            assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k] < m.at.len() && m.parent(s[k]) == Some(i) by {
                assert(n.parent(n.children(i)[k]) == Some(i));
                assert(m.at[s[k] as int] == n.at[s[k] as int]);
            }
            if let Some(p) = m.parent(i) {
                assert(n.parent(i) == Some(p));
                assert(m.at[p as int] == n.at[p as int]);
            }
        } else {
            assert(m.at[i as int].children.len() == 0);
        }
    }
    assert(ranks(m, e)) by {
        assert forall|i: nat| i < m.at.len() implies (#[trigger] m.parent(i) matches Some(p) ==> p < e.len() && e[p as int] < e[i as int]) by {
            if i < n.at.len() {
                assert(m.at[i as int] == n.at[i as int]);
                assert(n.parent(i) == m.parent(i));
            } else {
                assert(m.at[i as int].parent is None);
            }
        }
    }
}

/// The data of a node is not about its place.
proof fn lemma_data_kept(n: Nodes, m: Nodes, i: nat)
    requires
        family(n, i),
        i < n.at.len(),
        m.at.len() == n.at.len(),
        m.at[i as int].data == n.at[i as int].data,
    ensures
        m.element(i) matches Some(e) ==> (e.content matches Some(c) ==> c < m.at.len()),
{
    assert(m.element(i) == n.element(i));
}

/// A node without a parent goes into one that is not inside it.
pub proof fn lemma_forest_insert(n: Nodes, id: nat, l: Location)
    requires
        forest(n),
        id < n.at.len(),
        n.parent(id) is None,
        !(n.at[id as int].data is Fragment),
        l.parent < n.at.len(),
        !inside(n, l.parent, id),
    ensures
        forest(n.insert(id, l)),
{
    let m = n.insert(id, l);
    let p = l.parent;
    let s = n.children(p);
    let k = place_in(s, l.before) as int;
    crate::interp::shape::lemma_position(s, s.len(), l.before->Some_0);
    let t = s.insert(k, id);
    lemma_family(n, p);
    assert(p != id);
    assert(!s.contains(id)) by {
        if s.contains(id) {
            assert(n.parent(s[s.index_of(id)]) == Some(p));
        }
    }
    assert(m.at[p as int].children == t && m.at[id as int].parent == Some(p));
    assert forall|i: nat| i < m.at.len() implies #[trigger] m.parent(i) == (if i == id { Some(p) } else { n.parent(i) }) by {}
    assert forall|i: nat| i < m.at.len() implies #[trigger] m.children(i) == (if i == p { t } else { n.children(i) }) by {}
    assert forall|i: nat| i < m.at.len() implies #[trigger] family(m, i) by {
        lemma_family(n, i);
        lemma_data_kept(n, m, i);
        if i == p {
            assert forall|x: int, y: int| 0 <= x < t.len() && 0 <= y < t.len() && x != y implies t[x] != t[y] by {
                let x2 = if x < k { x } else { x - 1 };
                let y2 = if y < k { y } else { y - 1 };
                assert(x != k ==> t[x] == s[x2]);
                assert(y != k ==> t[y] == s[y2]);
            }
            assert forall|x: int| 0 <= x < t.len() implies #[trigger] t[x] < m.at.len() && m.parent(t[x]) == Some(i) by {
                if x != k {
                    assert(t[x] == s[if x < k { x } else { x - 1 }]);
                    assert(s.contains(t[x]));
                }
            }
        } else {
            let c = n.children(i);
            assert forall|x: int| 0 <= x < c.len() implies #[trigger] c[x] < m.at.len() && m.parent(c[x]) == Some(i) by {
                assert(n.parent(c[x]) == Some(i));
            }
        }
        if let Some(q) = m.parent(i) {
            if i == id {
                assert(t[k] == id);
            } else {
                let c = n.children(q);
                let x = c.index_of(i);
                assert(c[x] == i);
                if q == p {
                    assert(t[if x < k { x } else { x + 1 }] == i);
                }
            }
        }
    }
    reveal(forest);
    let d = choose|d: Seq<nat>| #[trigger] ranks(n, d);
    let e = Seq::new(d.len(), |y: int| if inside(n, y as nat, id) { d[y] + d[p as int] + 1 } else { d[y] });
    assert forall|i: nat| i < m.at.len() implies (#[trigger] m.parent(i) matches Some(q) ==> q < e.len() && e[q as int] < e[i as int]) by {
        if i == id {
            assert(inside(n, id, id));
        } else if let Some(q) = m.parent(i) {
            assert(n.parent(i) == Some(q));
            lemma_inside_step(n, i, q, id);
        }
    }
    assert(ranks(m, e));
}

/// A node is taken out of its parent.
pub proof fn lemma_forest_remove(n: Nodes, id: nat)
    requires
        forest(n),
    ensures
        forest(n.remove(id)),
        n.remove(id).parent(id) is None,
{
    if let Some(q) = n.parent(id) {
        let m = n.remove(id);
        let s = n.children(q);
        let k = position(s, s.len(), id) as int;
        lemma_family(n, id);
        lemma_family(n, q);
        assert(s[s.index_of(id)] == id);
        crate::interp::shape::lemma_position(s, s.len(), id);
        let t = s.remove(k);
        assert(m.at[q as int].children == t && m.at[id as int].parent is None);
        assert forall|i: nat| i < m.at.len() implies #[trigger] m.parent(i) == (if i == id { None } else { n.parent(i) }) by {}
        assert forall|i: nat| i < m.at.len() implies #[trigger] m.children(i) == (if i == q { t } else { n.children(i) }) by {}
        assert forall|i: nat| i < m.at.len() implies #[trigger] family(m, i) by {
            lemma_family(n, i);
            lemma_data_kept(n, m, i);
            if i == q {
                assert forall|x: int| 0 <= x < t.len() implies #[trigger] t[x] < m.at.len() && m.parent(t[x]) == Some(i) by {
                    assert(t[x] == s[if x < k { x } else { x + 1 }]);
                }
            } else {
                let c = n.children(i);
                assert forall|x: int| 0 <= x < c.len() implies #[trigger] c[x] < m.at.len() && m.parent(c[x]) == Some(i) by {
                    assert(n.parent(c[x]) == Some(i));
                }
            }
            if let Some(q2) = m.parent(i) {
                let c = n.children(q2);
                let x = c.index_of(i);
                assert(c[x] == i);
                if q2 == q {
                    assert(t[if x < k { x } else { x - 1 }] == i);
                }
            }
        }
        lemma_fewer(n, m);
    }
}

/// Some nodes lost their parents, and nothing else about those changed.
proof fn lemma_fewer(n: Nodes, m: Nodes)
    requires
        forest(n),
        m.at.len() == n.at.len(),
        forall|i: nat| i < m.at.len() ==> #[trigger] family(m, i),
        forall|i: nat| i < m.at.len() ==> #[trigger] m.parent(i) is None || m.parent(i) == n.parent(i),
    ensures
        forest(m),
{
    reveal(forest);
    let d = choose|d: Seq<nat>| #[trigger] ranks(n, d);
    assert(ranks(m, d)) by {
        assert forall|i: nat| i < m.at.len() implies (#[trigger] m.parent(i) matches Some(p) ==> p < d.len() && d[p as int] < d[i as int]) by {
            assert(n.parent(i) matches Some(p) ==> p < d.len() && d[p as int] < d[i as int]);
        }
    }
}

/// Some children of `p`, next to each other, are taken out of it.
pub proof fn lemma_forest_remove_between(n: Nodes, p: nat, i: nat, j: nat)
    requires
        forest(n),
    ensures
        forest(n.remove_between(p, i, j)),
        n.remove_between(p, i, j).at.len() == n.at.len(),
        forall|x: nat| x != p ==> #[trigger] n.remove_between(p, i, j).children(x) == n.children(x),
{
    let s = n.children(p);
    if p < n.at.len() && i <= j <= s.len() {
        let gone = s.subrange(i as int, j as int);
        let kept = s.subrange(0, i as int) + s.subrange(j as int, s.len() as int);
        let a = n.clear_parents(gone, gone.len());
        let m = n.remove_between(p, i, j);
        lemma_family(n, p);
        assert forall|x: int| 0 <= x < gone.len() implies #[trigger] gone[x] < n.at.len() by {
            assert(gone[x] == s[x + i]);
        }
        crate::interp::shape::lemma_clear_parents(n, gone, gone.len());
        assert(m.at[p as int].children == kept);
        let from = |x: int|
            if x < i {
                x
            } else {
                x - i + j
            };
        assert forall|x: int| 0 <= x < kept.len() implies #[trigger] kept[x] == s[from(x)] && !gone.contains(kept[x]) by {
            if gone.contains(kept[x]) {
                let y = gone.index_of(kept[x]);
                assert(gone[y] == s[y + i]);
            }
        }
        assert forall|x: nat| x < m.at.len() implies #[trigger] m.parent(x) == a.at[x as int].parent && (m.parent(x) is None || m.parent(x) == n.parent(x)) by {
            assert(m.at[x as int].parent == a.at[x as int].parent);
        }
        assert forall|x: nat| x != p implies #[trigger] m.children(x) == n.children(x) by {
            if x < n.at.len() {
                assert(a.at[x as int].children == n.at[x as int].children);
                assert(m.at[x as int].children == a.at[x as int].children);
            }
        }
        assert forall|x: nat| x < m.at.len() implies #[trigger] family(m, x) by {
            lemma_family(n, x);
            assert(a.at[x as int].data == n.at[x as int].data);
            assert(m.at[x as int].data == a.at[x as int].data);
            lemma_data_kept(n, m, x);
            let c = m.children(x);
            assert(m.parent(x) is None || m.parent(x) == n.parent(x));
            if x == p {
                assert(c == kept);
                assert forall|y: int, z: int| 0 <= y < c.len() && 0 <= z < c.len() && y != z implies c[y] != c[z] by {
                    assert(kept[y] == s[from(y)] && kept[z] == s[from(z)]);
                }
            }
            assert forall|y: int| 0 <= y < c.len() implies #[trigger] c[y] < m.at.len() && m.parent(c[y]) == Some(x) by {
                if x == p {
                    assert(kept[y] == s[from(y)]);
                } else {
                    assert(n.parent(n.children(x)[y]) == Some(x));
                    if gone.contains(c[y]) {
                        let z = gone.index_of(c[y]);
                        assert(gone[z] == s[z + i]);
                    }
                }
                assert(a.at[c[y] as int].parent == n.at[c[y] as int].parent);
                assert(m.parent(c[y]) == a.at[c[y] as int].parent);
            }
            if let Some(q) = m.parent(x) {
                assert(n.parent(x) == Some(q));
                if q == p {
                    let y = s.index_of(x);
                    assert(s[y] == x);
                    if i <= y < j {
                        assert(gone[y - i] == x);
                        assert(a.at[gone[y - i] as int].parent is None);
                    } else {
                        assert(kept[if y < i {
                            y
                        } else {
                            y - j + i
                        }] == x);
                    }
                }
            }
        }
        lemma_fewer(n, m);
    }
}

/// The children of one node become those of another, which has neither children nor a parent.
pub proof fn lemma_forest_take_children(n: Nodes, from: nat, to: nat)
    requires
        forest(n),
        from < n.at.len(),
        to < n.at.len(),
        from != to,
        n.children(to).len() == 0,
        n.parent(to) is None,
    ensures
        forest(n.take_children(from, to)),
        n.take_children(from, to).parent(to) is None,
        n.take_children(from, to).parent(from) == n.parent(from),
{
    let s = n.children(from);
    let m = n.take_children(from, to);
    lemma_family(n, from);
    lemma_family(n, to);
    crate::interp::shape::lemma_set_parents(n, s, s.len(), to);
    let a = n.set_parents(s, s.len(), to);
    assert(m.at[to as int].children == s);
    assert(m.at[from as int].children =~= Seq::<nat>::empty());
    assert forall|i: nat| i < n.at.len() implies #[trigger] m.parent(i) == (if n.parent(i) == Some(from) {
        Some(to)
    } else {
        n.parent(i)
    }) by {
        lemma_family(n, i);
        assert(m.at[i as int].parent == a.at[i as int].parent);
        if n.parent(i) == Some(from) {
            let x = s.index_of(i);
            assert(s[x] == i);
        } else if s.contains(i) {
            let x = s.index_of(i);
            assert(s[x] == i);
            assert(n.parent(s[x]) == Some(from));
        } else {
            assert(a.at[i as int].parent == n.at[i as int].parent);
        }
    }
    assert(n.parent(from) != Some(from)) by {
        reveal(forest);
        let d = choose|d: Seq<nat>| #[trigger] ranks(n, d);
        assert(n.parent(from) matches Some(p) ==> d[p as int] < d[from as int]);
    }
    assert forall|i: nat| i < m.at.len() && i != to && i != from implies #[trigger] m.children(i) == n.children(i) by {
        assert(m.at[i as int].children == a.at[i as int].children);
        assert(a.at[i as int].children == n.at[i as int].children);
    }
    assert forall|i: nat| i < m.at.len() implies #[trigger] family(m, i) by {
        lemma_family(n, i);
        assert(a.at[i as int].data == n.at[i as int].data);
        assert(m.at[i as int].data == a.at[i as int].data);
        lemma_data_kept(n, m, i);
        let c = m.children(i);
        assert forall|x: int| 0 <= x < c.len() implies #[trigger] c[x] < m.at.len() && m.parent(c[x]) == Some(i) by {
            if i == to {
                assert(s[x] < n.at.len());
                assert(n.parent(s[x]) == Some(from));
            } else {
                assert(i != from);
                assert(n.parent(n.children(i)[x]) == Some(i));
            }
        }
        assert(m.parent(i) == if n.parent(i) == Some(from) { Some(to) } else { n.parent(i) });
        if let Some(q) = m.parent(i) {
            if n.parent(i) != Some(from) {
                assert(n.children(q).contains(i));
                assert(q != to);
                assert(q != from);
            }
        }
    }
    reveal(forest);
    let d = choose|d: Seq<nat>| #[trigger] ranks(n, d);
    let e = d.update(to as int, d[from as int]);
    assert forall|i: nat| i < m.at.len() implies (#[trigger] m.parent(i) matches Some(p) ==> p < e.len() && e[p as int] < e[i as int]) by {
        assert(n.parent(i) matches Some(p) ==> p < d.len() && d[p as int] < d[i as int]);
        if i != to && n.parent(i) != Some(from) {
            if let Some(q) = m.parent(i) {
                lemma_family(n, i);
                assert(n.children(q).contains(i));
                assert(q != to);
            }
        }
    }
    assert(ranks(m, e));
}

/// Going up by the template of its contents too, one meets each node that one meets without.
pub proof fn lemma_has_ancestor(n: Nodes, y: nat, x: nat, f: nat)
    requires
        forest(n),
        y < n.at.len(),
        inside_from(n, y, x, f),
    ensures
        n.has_ancestor(y, f, x),
    decreases f,
{
    if y != x {
        let p = n.parent(y)->Some_0;
        lemma_family(n, y);
        lemma_has_ancestor(n, p, x, (f - 1) as nat);
    }
}

} // verus!
