//! The adoption agency algorithm: `pruvo_html_spec::adoption`, function by function.
//!
//! The spec's inner loop takes nodes out of the middle of the stack. Here it goes down from the furthest
//! block, and what stays is put on a stack of its own (`kept`), so that no node is moved more than twice.

#[cfg(verus_only)]
use super::insert::{lemma_removed, new_element, roomy};
use super::*;
#[cfg(verus_only)]
use pruvo_html_spec::adoption::*;

verus! {

/// The stack of open elements, with what is `kept` above it, the lowest last.
spec fn with_kept(b: Builder, kept: Seq<usize>) -> Builder {
    Builder { open: b.open + ids(kept.reverse()), ..b }
}

/// `kept` has nodes that are not open, each once.
spec fn kept_ok(b: Bld, kept: Seq<usize>) -> bool {
    &&& kept.no_duplicates()
    &&& forall|i: int| 0 <= i < kept.len() ==> (#[trigger] kept[i]) < b.nodes.at@.len() && !b.open@.contains(kept[i])
}

proof fn lemma_kept_push(b: Builder, kept: Seq<usize>, x: usize)
    ensures
        with_kept(b, kept.push(x)).open == b.open + seq![x as nat] + ids(kept.reverse()),
{
    assert(kept.push(x).reverse() =~= seq![x] + kept.reverse());
    assert(ids(seq![x] + kept.reverse()) =~= seq![x as nat] + ids(kept.reverse()));
    assert(b.open + (seq![x as nat] + ids(kept.reverse())) =~= b.open + seq![x as nat] + ids(kept.reverse()));
}

/// The node at the end of the lower part is found there.
proof fn lemma_open_in_kept(b: Bld, kept: Seq<usize>)
    requires
        b.inv(),
        kept_ok(b, kept),
        b.open@.len() > 0,
    ensures
        ({
            let s = with_kept(b.v(), kept).open;
            let i = (b.open@.len() - 1) as nat;
            let x = b.open@.last() as nat;
            &&& s[i as int] == x
            &&& open_at(s, s.len(), x) == Some(i)
            &&& s.remove(i as int) == b.v().open.drop_last() + ids(kept.reverse())
            &&& forall|y: nat| s.update(i as int, y) == b.v().open.drop_last() + seq![y] + ids(kept.reverse())
        }),
{
    let k = kept.reverse();
    let s = with_kept(b.v(), kept).open;
    let i = (b.open@.len() - 1) as nat;
    let x = b.open@.last() as nat;
    lemma_open_at(s, s.len(), x);
    assert forall|j: int| i < j < s.len() implies s[j] != x by {
        let m = j - b.open@.len();
        assert(s[j] == k[m] as nat);
        assert(k[m] == kept[kept.len() - 1 - m]);
        assert(b.open@.contains(b.open@.last()));
    }
    assert(s.remove(i as int) =~= b.v().open.drop_last() + ids(k));
    assert forall|y: nat| s.update(i as int, y) == b.v().open.drop_last() + seq![y] + ids(k) by {
        assert(s.update(i as int, y) =~= b.v().open.drop_last() + seq![y] + ids(k));
    }
}

proof fn lemma_flag_insert(flags: Seq<bool>, s: Seq<usize>, i: int, x: usize)
    requires
        flagged(flags, s),
        x < flags.len(),
        !s.contains(x),
        0 <= i <= s.len(),
    ensures
        flagged(flags.update(x as int, true), s.insert(i, x)),
{
    let t = s.insert(i, x);
    assert forall|m: int| 0 <= m < t.len() && m != i implies #[trigger] t[m] == s[if m < i { m } else { m - 1 }] by {}
    assert(t[i] == x);
    assert forall|m: int, n: int| 0 <= m < n < t.len() implies t[m] != t[n] by {
        if m == i {
            assert(s.contains(t[n]));
        } else if n == i {
            assert(s.contains(t[m]));
        }
    }
    let g = flags.update(x as int, true);
    assert forall|y: usize| y < g.len() implies #[trigger] g[y as int] == t.contains(y) by {
        if s.contains(y) {
            let j = s.index_of(y);
            assert(t[if j < i { j } else { j + 1 }] == y);
        }
        if t.contains(y) && y != x {
            let j = t.index_of(y);
            assert(s[if j < i { j } else { j - 1 }] == y);
        }
    }
}

proof fn lemma_set_parents(n: Nodes, s: Seq<nat>, k: nat, p: nat)
    requires
        k <= s.len(),
    ensures
        n.set_parents(s, k, p).at.len() == n.at.len(),
        forall|i: int|
            0 <= i < n.at.len() ==> {
                &&& (#[trigger] n.set_parents(s, k, p).at[i]).children == n.at[i].children
                &&& n.set_parents(s, k, p).at[i].data == n.at[i].data
            },
    decreases k,
{
    if k > 0 {
        lemma_set_parents(n, s, (k - 1) as nat, p);
    }
}

/// `outer_loop` stops here, or goes on with one round less.
spec fn round(b: Builder, tag: Tag, c: Builder, more: bool) -> bool {
    forall|n: nat|
        n > 0 ==> #[trigger] outer_loop(b, tag, n) == if more {
            outer_loop(c, tag, (n - 1) as nat)
        } else {
            c
        }
}

/// What the view shows of a parser's stack.
proof fn lemma_view(b: Bld)
    ensures
        b.v().open == ids(b.open@),
        b.v().formatting == entries(b.formatting@),
        b.v().nodes == b.nodes.v(),
{
}

/// An element that is not on the list has no entry.
proof fn lemma_unlisted(b: Bld, x: usize)
    requires
        !elements(b.formatting@).contains(x),
    ensures
        entry_of(b.v().formatting, b.v().formatting.len(), x as nat) is None,
{
    let s = b.v().formatting;
    lemma_entry_of(s, s.len(), x as nat);
    if let Some(i) = entry_of(s, s.len(), x as nat) {
        assert(entry_view(b.formatting@[i as int]) == Entry::Element(x as nat));
        assert(b.formatting@[i as int] == EntryX::Element(x));
        lemma_elements_has(b.formatting@, i as int);
    }
}

/// Dropping the current node keeps what is said of `kept`.
proof fn lemma_kept_drop(a: Bld, b: Bld, kept: Seq<usize>)
    requires
        kept_ok(a, kept),
        a.open@.len() > 0,
        b.open@ == a.open@.drop_last(),
        b.nodes.at@.len() >= a.nodes.at@.len(),
    ensures
        kept_ok(b, kept),
{
    assert forall|i: int| 0 <= i < kept.len() implies (#[trigger] kept[i]) < b.nodes.at@.len() && !b.open@.contains(kept[i]) by {
        if b.open@.contains(kept[i]) {
            assert(a.open@[b.open@.index_of(kept[i])] == kept[i]);
        }
    }
}

/// And so does adding a new node.
proof fn lemma_kept_new(a: Bld, b: Bld, kept: Seq<usize>, x: usize)
    requires
        kept_ok(a, kept),
        a.shaped(),
        a.open@.len() > 0,
        b.open@ == a.open@.drop_last(),
        x as nat == a.nodes.at@.len(),
        b.nodes.at@.len() > x,
    ensures
        kept_ok(b, kept.push(x)),
{
    lemma_kept_drop(a, b, kept);
    a.lemma_fresh();
    let k = kept.push(x);
    if b.open@.contains(x) {
        let i = b.open@.index_of(x);
        assert(a.open@[i] == x);
        assert(a.v().open[i] == x as nat);
    }
    assert forall|i: int| 0 <= i < k.len() implies (#[trigger] k[i]) < b.nodes.at@.len() && !b.open@.contains(k[i]) by {
        if i < kept.len() {
            assert(k[i] == kept[i]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < k.len() implies k[i] != k[j] by {
        assert(k[i] == kept[i]);
    }
}

/// Creating an element does not look at the stack.
proof fn lemma_create_kept(b: Builder, kept: Seq<usize>, id: nat)
    ensures
        create_again(with_kept(b, kept), id) == with_kept(create_again(b, id), kept),
        create_again(b, id).open == b.open,
        create_again(b, id).formatting == b.formatting,
{
}

/// The nodes that there were are still there, with what they are.
spec fn grew(a: Bld, b: Bld) -> bool {
    &&& b.nodes.at@.len() >= a.nodes.at@.len()
    &&& forall|x: nat| x < a.nodes.at@.len() ==> #[trigger] b.nodes.v().element(x) == a.nodes.v().element(x)
}

/// `replace_formatting_element`, after the new element was created: the list.
spec fn place_entry(b: Builder, new: nat, formatting_element: nat, bookmark: Option<nat>) -> Builder {
    match entry_of(b.formatting, b.formatting.len(), formatting_element) {
        None => b.fail(),
        Some(i) => match bookmark {
            None => Builder { formatting: b.formatting.update(i as int, Entry::Element(new)), ..b },
            Some(x) => match entry_of(b.formatting, b.formatting.len(), x) {
                None => b.fail(),
                Some(k) => Builder {
                    formatting: b.formatting.insert(k as int + 1, Entry::Element(new)),
                    ..b
                }.forget(formatting_element),
            },
        },
    }
}

/// `replace_formatting_element`, after that: the stack and the tree.
spec fn place_open(b: Builder, new: nat, block: nat) -> Builder {
    match open_at(b.open, b.open.len(), block) {
        None => b.fail(),
        Some(i) => Builder {
            open: b.open.insert(i as int + 1, new),
            nodes: b.nodes.take_children(block, new).insert(new, Location { parent: block, before: None }),
            ..b
        },
    }
}

/// Paying makes room for one more child everywhere.
proof fn lemma_paid_roomy(a: Bld, b: Bld)
    requires
        a.shaped(),
        counted(a, b),
        b.ops@ >= a.ops@ + 1,
    ensures
        roomy(b),
{
    assert forall|i: int| 0 <= i < b.nodes.at@.len() implies (#[trigger] b.nodes.at@[i]).children@.len()
        < b.nodes.full@ + b.ops@ by {
        assert(a.nodes.at@[i].children@.len() <= a.nodes.full@ + a.ops@);
    }
}

impl Bld {
    /// "Any other end tag".
    pub fn any_other_end_tag(&mut self, tag: &TagX)
        requires
            old(self).inv(),
        ensures
            did(
                *old(self),
                *final(self),
                any_other_end_tag(old(self).v(), tag_view(*tag)),
                2 * tag.name@.len() + 5int,
            ),
    {
        let ghost v = self.v();
        let ghost n = self.open@.len();
        let ghost t = tag_view(*tag);
        let set = Set::Name(&tag.name);
        let ghost w = set.weight();
        let ghost mut cost: nat = 0;
        proof {
            self.lemma_unit();
            lemma_fewer(w, 0, n + 1int, cost);
            assert(set.v() =~= seq![t.name]);
        }
        // Where the element is; or 0 with whether it is an error, and not a failure.
        let mut found: usize = 0;
        let mut unexpected = false;
        let mut i = self.open.len();
        while i > 0
            invariant_except_break
                found == 0,
                !unexpected,
                any_other_end_tag(v, t) == any_other_end_tag_from(v, t, i as nat),
                cost <= (2001 * w + 6000) * (n + 1),
                cost <= (2001 * w + 6000) * (n - i),
            invariant
                *self == *old(self),
                v == self.v(),
                self.open@.len() == n,
                i <= n,
                t == tag_view(*tag),
                set.ok(),
                set.v() == seq![t.name],
                w == set.weight(),
                w >= 1,
            ensures
                found <= n,
                found > 0 ==> any_other_end_tag(v, t) == any_other_end_tag_from(v, t, found as nat)
                    && v.nodes.is_html(v.open[found - 1], seq![t.name]),
                found == 0 ==> any_other_end_tag(v, t) == if unexpected {
                    v.unexpected(Token::EndTag(t))
                } else {
                    v.fail()
                },
                cost <= (2001 * w + 6000) * (n + 1),
            decreases i,
        {
            let id = self.open[i - 1];
            let (b, Ghost(c)) = self.node_is(i - 1, &set);
            proof {
                lemma_test_more(w, c);
                lemma_more(w, n - i, cost, c + 1);
                lemma_more(w, n - i, cost, c + SET_C as nat + 1);
            }
            if b {
                proof {
                    cost = cost + c + 1;
                    lemma_fewer(w, n - i + 1, n + 1int, cost);
                }
                found = i;
                break;
            }
            match self.nodes.element(id) {
                None => {
                    proof {
                        cost = cost + c + 1;
                        lemma_fewer(w, n - i + 1, n + 1int, cost);
                    }
                    break;
                },
                Some(e) => {
                    let (s, Ghost(d)) = is_special(e);
                    proof {
                        cost = cost + c + d + 1;
                        lemma_fewer(w, n - i + 1, n + 1int, cost);
                    }
                    if s {
                        unexpected = true;
                        break;
                    }
                },
            }
            proof {
                lemma_fewer(w, n - i + 1, n + 1int, cost);
            }
            i -= 1;
        }
        self.pay_loop(Ghost(cost), Ghost(n), Ghost(w));
        if found > 0 {
            self.implied_end_tags(&set);
            self.error_if(self.open.len() != found, Kind::ElementNotClosed);
            self.pop_to(found - 1);
        } else if unexpected {
            self.error(Kind::UnexpectedEndTag);
        } else {
            self.fail();
        }
    }

    /// Where the element `id` is on the stack.
    fn find_place_of(&self, id: usize) -> (r: (Option<usize>, Ghost<nat>))
        requires
            self.inv(),
        ensures
            id_view(r.0) == open_at(self.v().open, self.v().open.len(), id as nat),
            r.0 matches Some(i) ==> i < self.open@.len() && self.open@[i as int] == id,
            r.1@ <= self.open@.len() + 1,
    {
        let ghost s = self.v().open;
        let mut i = self.open.len();
        proof {
            lemma_open_at(s, s.len(), id as nat);
        }
        while i > 0
            invariant
                s == ids(self.open@),
                i <= s.len(),
                open_at(s, s.len(), id as nat) == open_at(s, i as nat, id as nat),
            decreases i,
        {
            if self.open[i - 1] == id {
                return (Some(i - 1), Ghost((s.len() - i + 1) as nat));
            }
            i -= 1;
        }
        (None, Ghost((s.len() + 1) as nat))
    }

    /// The spec's `furthest_block`.
    fn find_block(&self, start: usize) -> (r: (Option<usize>, Ghost<nat>))
        requires
            self.inv(),
        ensures
            id_view(r.0) == furthest_block(self.v(), start as nat),
            r.0 matches Some(j) ==> start <= j < self.open@.len(),
            r.1@ <= 2001 * self.open@.len() + 1,
    {
        let ghost v = self.v();
        let ghost mut cost: nat = 1;
        let mut i = start;
        while i < self.open.len()
            invariant
                v == self.v(),
                start <= i,
                furthest_block(v, start as nat) == furthest_block(v, i as nat),
                cost <= 2001 * (i - start) + 1,
                i > start ==> i <= self.open@.len(),
            decreases self.open@.len() - i,
        {
            if let Some(e) = self.nodes.element(self.open[i]) {
                let (b, Ghost(c)) = is_special(e);
                proof {
                    cost = cost + c;
                }
                if b {
                    return (Some(i), Ghost(cost));
                }
            }
            proof {
                cost = cost + 1;
            }
            i += 1;
        }
        (None, Ghost(cost))
    }

    /// "Create an element for the token for which the element" `id` "was created". Whether it could.
    fn create_again(&mut self, id: usize) -> (r: (bool, Ghost<nat>))
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), create_again(old(self).v(), id as nat), 0),
            r.0 == (old(self).nodes.v().element(id as nat) is Some),
            r.0 ==> roomy(*final(self)),
            r.0 && simple_at(old(self).nodes.v(), id as nat) ==> simple_at(
                final(self).nodes.v(),
                old(self).nodes.at@.len(),
            ),
            r.0 ==> old(self).nodes.at@.len() <= usize::MAX && final(self).nodes.at@.len() > old(self).nodes.at@.len(),
            grew(*old(self), *final(self)),
            final(self).open == old(self).open,
            final(self).formatting == old(self).formatting,
            final(self).ops == old(self).ops,
            final(self).unit() >= old(self).unit(),
            r.1@ <= 10 * final(self).unit() + 40,
    {
        let _ = self.nodes.at.len();
        let (name, attributes, Ghost(c)) = match self.nodes.element(id) {
            None => {
                self.fail();
                return (false, Ghost(0));
            },
            Some(e) => {
                let (name, Ghost(c)) = copy(&e.name);
                let (attributes, Ghost(d)) = copy_attributes(&e.attributes);
                (name, attributes, Ghost(c + d))
            },
        };
        let ghost v = self.v();
        let ghost nv = name@;
        let ghost a = attributes_view(attributes@);
        let Ghost(d) = self.new_element(Namespace::Html, name, attributes);
        proof {
            let b = v.create_element(Namespace::Html, nv, a);
            assert(b.nodes.element(v.nodes.at.len()) == Some(new_element(v, Namespace::Html, nv, a)));
            assert forall|x: nat| x < v.nodes.at.len() implies #[trigger] b.nodes.element(x) == v.nodes.element(x) by {
                assert(b.nodes.at[x as int] == v.nodes.at[x as int]);
            }
            lemma_view(*old(self));
            lemma_view(*self);
        }
        (true, Ghost(c + d))
    }

    /// Takes the entry `k`, for the element `id`, out of the list. Finding it took `c` steps.
    #[allow(unused_variables)]
    fn forget_at(&mut self, k: usize, id: usize, c: Ghost<nat>)
        requires
            old(self).inv(),
            k < old(self).formatting@.len(),
            old(self).formatting@[k as int] == EntryX::Element(id),
            entry_of(old(self).v().formatting, old(self).v().formatting.len(), id as nat) == Some(k as nat),
            c@ <= old(self).formatting@.len() + 1,
        ensures
            final(self).unit() >= old(self).unit(),
            did(*old(self), *final(self), old(self).v().forget(id as nat), 0),
            entry_of(final(self).v().formatting, final(self).v().formatting.len(), id as nat) is None,
            final(self).open == old(self).open,
            final(self).nodes == old(self).nodes,
    {
        let ghost n = self.formatting@.len();
        proof {
            self.lemma_unit();
            lemma_list_remove(self.listed@, self.formatting@, k as int);
        }
        self.pay_flat(Ghost(c@ + n), Ghost(n));
        let ghost flags = self.listed@.update(id as int, false);
        self.take_out(k);
        proof {
            assert(flagged(flags, elements(self.formatting@)));
            assert(flags[id as int] == elements(self.formatting@).contains(id));
            lemma_unlisted(*self, id);
        }
    }

    /// One step of the inner loop for a node that stays: it is created again, and `last_node` goes into it.
    /// Finding its entry `k` took `c` steps.
    #[allow(unused_variables)]
    fn keep_node(&mut self, node: usize, k: usize, last_node: usize, c: Ghost<nat>) -> (new: usize)
        requires
            old(self).inv(),
            k < old(self).formatting@.len(),
            old(self).formatting@[k as int] == EntryX::Element(node),
            c@ <= old(self).formatting@.len() + 1,
        ensures
            final(self).unit() >= old(self).unit(),
            new as nat == old(self).nodes.at@.len(),
            final(self).open == old(self).open,
            final(self).nodes.at@.len() > new,
            grew(*old(self), *final(self)),
            did(
                *old(self),
                *final(self),
                ({
                    let b = create_again(old(self).v(), node as nat);
                    Builder {
                        formatting: b.formatting.update(k as int, Entry::Element(new as nat)),
                        nodes: b.nodes.remove(last_node as nat).insert(
                            last_node as nat,
                            Location { parent: new as nat, before: None },
                        ),
                        ..b
                    }
                }),
                1,
            ),
    {
        let new = self.nodes.at.len();
        proof {
            let l = elements(self.formatting@);
            lemma_elements_has(self.formatting@, k as int);
            assert(simple_at(self.nodes.v(), l[l.index_of(node)] as nat));
            self.lemma_fresh();
            self.lemma_unit();
        }
        let (_, Ghost(d)) = self.create_again(node);
        self.replace_entry(k, node, new);
        let ghost n = self.nodes.v();
        let Ghost(e) = self.unlink(last_node);
        let Ghost(f) = self.link(last_node, LocationX { parent: new, before: None });
        proof {
            lemma_same_elements(n, last_node as nat, Location { parent: new as nat, before: None });
        }
        self.pay(Ghost(c@ + d + e + f), Ghost(1));
        new
    }

    /// Takes everything from the place `j` of the stack on, for later.
    fn set_aside(&mut self, j: usize) -> (r: (Vec<usize>, Ghost<nat>))
        requires
            old(self).inv(),
            j <= old(self).open@.len(),
        ensures
            did(*old(self), *final(self), final(self).v(), 0),
            quiet(*old(self), *final(self)),
            with_kept(final(self).v(), r.0@) == old(self).v(),
            kept_ok(*final(self), r.0@),
            final(self).open@.len() == j,
            r.0@.len() + j == old(self).open@.len(),
            r.1@ <= old(self).open@.len() + 1,
    {
        let ghost v = self.v();
        let ghost n = self.open@.len();
        let mut kept: Vec<usize> = Vec::new();
        assert(v.open + ids(kept@.reverse()) =~= v.open);
        while self.open.len() > j
            invariant
                did(*old(self), *self, self.v(), 0),
                quiet(*old(self), *self),
                with_kept(self.v(), kept@) == v,
                kept_ok(*self, kept@),
                j <= self.open@.len(),
                kept@.len() + self.open@.len() == n,
            decreases self.open@.len(),
        {
            let ghost b = *self;
            let x = self.open[self.open.len() - 1];
            self.drop_current();
            proof {
                lemma_kept_push(self.v(), kept@, x);
                assert(self.v().open + seq![x as nat] =~= b.v().open);
                lemma_kept_drop(b, *self, kept@);
                lemma_apart(b, *self, kept@);
            }
            kept.push(x);
        }
        (kept, Ghost(n + 1))
    }

    /// Puts it back.
    fn put_back(&mut self, kept: Vec<usize>) -> (c: Ghost<nat>)
        requires
            old(self).inv(),
            kept_ok(*old(self), kept@),
        ensures
            did(*old(self), *final(self), with_kept(old(self).v(), kept@), 0),
            quiet(*old(self), *final(self)),
            c@ <= kept@.len() + 1,
    {
        let ghost v = with_kept(self.v(), kept@);
        let mut i = kept.len();
        assert(kept@.take(i as int) =~= kept@);
        while i > 0
            invariant
                i <= kept@.len(),
                did(*old(self), *self, self.v(), 0),
                quiet(*old(self), *self),
                with_kept(self.v(), kept@.take(i as int)) == v,
                kept_ok(*self, kept@.take(i as int)),
            decreases i,
        {
            let ghost b = *self;
            let ghost t = kept@.take(i - 1);
            let x = kept[i - 1];
            proof {
                assert(kept@.take(i as int) =~= t.push(x));
                assert(t.push(x)[i - 1] == x);
                lemma_ids_contains(self.open@, x);
                lemma_kept_push(self.v(), t, x);
            }
            self.push(x);
            proof {
                assert(self.v().open =~= b.v().open + seq![x as nat]);
                assert forall|m: int| 0 <= m < t.len() implies (#[trigger] t[m]) < self.nodes.at@.len() && !self.open@.contains(
                    t[m],
                ) by {
                    assert(t.push(x)[m] == t[m]);
                    if self.open@.contains(t[m]) {
                        let j = self.open@.index_of(t[m]);
                        if j < b.open@.len() {
                            assert(b.open@[j] == t[m]);
                        }
                    }
                }
                assert forall|m: int, j: int| 0 <= m < j < t.len() implies t[m] != t[j] by {
                    assert(t.push(x)[m] == t[m] && t.push(x)[j] == t[j]);
                }
            }
            i -= 1;
        }
        proof {
            assert(kept@.take(0) =~= Seq::empty());
            assert(ids(Seq::<usize>::empty().reverse()) =~= Seq::empty());
            assert(self.v().open + Seq::<nat>::empty() =~= self.v().open);
        }
        Ghost(kept@.len() as nat)
    }

    /// One step of the inner loop, for the node above. `None` says that this was the last.
    #[allow(clippy::len_zero)]
    fn inner_step(&mut self, kept: &mut Vec<usize>, s: (usize, Option<usize>), counter: usize, formatting_element: usize) -> (r: Option<
        (usize, Option<usize>),
    >)
        requires
            old(self).inv(),
            kept_ok(*old(self), old(kept)@),
            counter < usize::MAX,
            simple_at(old(self).nodes.v(), formatting_element as nat),
        ensures
            final(self).unit() >= old(self).unit(),
            did(*old(self), *final(self), final(self).v(), if r is Some && counter < 3 {
                1
            } else {
                0
            }),
            kept_ok(*final(self), final(kept)@),
            grew(*old(self), *final(self)),
            ({
                let a = inner_loop(
                    Inner { b: with_kept(old(self).v(), old(kept)@), last_node: s.0 as nat, bookmark: id_view(s.1) },
                    old(self).open@.len(),
                    counter as nat,
                    formatting_element as nat,
                );
                match r {
                    None => a == Inner { b: with_kept(final(self).v(), final(kept)@), last_node: s.0 as nat, bookmark: id_view(s.1) },
                    Some(t) => old(self).open@.len() > 0 && final(self).open@.len() + 1 == old(self).open@.len() && a == inner_loop(
                        Inner { b: with_kept(final(self).v(), final(kept)@), last_node: t.0 as nat, bookmark: id_view(t.1) },
                        final(self).open@.len(),
                        counter as nat + 1,
                        formatting_element as nat,
                    ),
                }
            }),
            final(kept)@.len() + final(self).open@.len() <= old(kept)@.len() + old(self).open@.len(),
    {
        hide(Bld::priced);
        hide(Bld::shaped);
        hide(Bld::v);
        hide(create_again);
        let (last_node, bookmark) = s;
        proof {
            lemma_view(*self);
        }
        if self.open.len() == 0 {
            self.fail();
            return None;
        }
        let node = self.open[self.open.len() - 1];
        proof {
            lemma_open_in_kept(*self, kept@);
        }
        if node == formatting_element {
            return None;
        }
        let (k, Ghost(c)) = self.find_entry(node);
        match k {
            Some(k) if counter < 3 => {
                let new = self.step_keep(kept, node, k, last_node, Ghost(c));
                Some(
                    (
                        new,
                        match bookmark {
                            None => Some(new),
                            moved => moved,
                        },
                    ),
                )
            },
            _ => {
                self.step_drop(kept, node, k, Ghost(c));
                Some((last_node, bookmark))
            },
        }
    }

    /// The node above, whose entry is `k`, stays.
    fn step_keep(&mut self, kept: &mut Vec<usize>, node: usize, k: usize, last_node: usize, c: Ghost<nat>) -> (new: usize)
        requires
            old(self).inv(),
            kept_ok(*old(self), old(kept)@),
            old(self).open@.len() > 0,
            k < old(self).formatting@.len(),
            old(self).formatting@[k as int] == EntryX::Element(node),
            c@ <= old(self).formatting@.len() + 1,
        ensures
            final(self).unit() >= old(self).unit(),
            did(*old(self), *final(self), final(self).v(), 1),
            kept_ok(*final(self), final(kept)@),
            grew(*old(self), *final(self)),
            new as nat == old(self).v().nodes.at.len(),
            final(self).open@.len() + 1 == old(self).open@.len(),
            final(kept)@.len() == old(kept)@.len() + 1,
            with_kept(final(self).v(), final(kept)@) == ({
                let b = with_kept(old(self).v(), old(kept)@);
                let c = create_again(b, node as nat);
                Builder {
                    formatting: c.formatting.update(k as int, Entry::Element(new as nat)),
                    open: c.open.update(old(self).open@.len() - 1, new as nat),
                    nodes: c.nodes.remove(last_node as nat).insert(
                        last_node as nat,
                        Location { parent: new as nat, before: None },
                    ),
                    ..c
                }
            }),
    {
        hide(Bld::priced);
        hide(create_again);
        let ghost b0 = *self;
        proof {
            lemma_view(*self);
            lemma_open_in_kept(*self, kept@);
            lemma_create_kept(b0.v(), kept@, node as nat);
        }
        let new = self.keep_node(node, k, last_node, c);
        let ghost b2 = *self;
        self.drop_current();
        proof {
            lemma_view(*self);
            lemma_view(b2);
            lemma_kept_new(b0, *self, kept@, new);
            lemma_kept_push(self.v(), kept@, new);
            assert(self.v().open =~= b0.v().open.drop_last());
        }
        kept.push(new);
        new
    }

    /// The node above goes, from the list too if it is there.
    #[allow(clippy::ptr_arg, unused_variables)]
    fn step_drop(&mut self, kept: &Vec<usize>, node: usize, k: Option<usize>, c: Ghost<nat>)
        requires
            old(self).inv(),
            kept_ok(*old(self), kept@),
            old(self).open@.len() > 0,
            old(self).open@.last() == node,
            id_view(k) == entry_of(old(self).v().formatting, old(self).v().formatting.len(), node as nat),
            k matches Some(k) ==> k < old(self).formatting@.len() && old(self).formatting@[k as int] == EntryX::Element(node),
            c@ <= old(self).formatting@.len() + 1,
        ensures
            final(self).unit() >= old(self).unit(),
            did(*old(self), *final(self), final(self).v(), 0),
            kept_ok(*final(self), kept@),
            grew(*old(self), *final(self)),
            final(self).open@.len() + 1 == old(self).open@.len(),
            entry_of(final(self).v().formatting, final(self).v().formatting.len(), node as nat) is None,
            with_kept(final(self).v(), kept@) == with_kept(old(self).v(), kept@).forget(node as nat).close(node as nat),
            with_kept(old(self).v(), kept@).forget(node as nat).formatting == final(self).v().formatting,
    {
        hide(Bld::priced);
        let ghost b0 = *self;
        if let Some(k) = k {
            self.forget_at(k, node, c);
        }
        let ghost b1 = *self;
        self.drop_current();
        proof {
            lemma_view(b0);
            lemma_view(b1);
            lemma_view(*self);
            lemma_open_in_kept(b0, kept@);
            lemma_kept_drop(b1, *self, kept@);
            assert(self.v().open =~= b0.v().open.drop_last());
            assert(with_kept(b0.v(), kept@).forget(node as nat).open == with_kept(b0.v(), kept@).open);
        }
    }

    /// The inner loop, for the furthest block at the place `j` of the stack. It gives lastNode and the
    /// bookmark.
    fn inner_loop(&mut self, j: usize, formatting_element: usize) -> (r: (usize, Option<usize>))
        requires
            old(self).inv(),
            j < old(self).open@.len(),
            simple_at(old(self).nodes.v(), formatting_element as nat),
        ensures
            ({
                let b = old(self).v();
                let s = inner_loop(
                    Inner { b, last_node: b.open[j as int], bookmark: None },
                    j as nat,
                    0,
                    formatting_element as nat,
                );
                &&& did(*old(self), *final(self), s.b, 4)
                &&& s.last_node == r.0 as nat
                &&& s.bookmark == id_view(r.1)
            }),
            simple_at(final(self).nodes.v(), formatting_element as nat),
    {
        hide(Bld::priced);
        hide(Bld::shaped);
        let ghost n = self.open@.len();
        let ghost f = formatting_element as nat;
        let _ = self.open.len();
        let last_node = self.open[j];
        let ghost all = inner_loop(Inner { b: self.v(), last_node: last_node as nat, bookmark: None }, j as nat, 0, f);
        proof {
            lemma_view(*self);
            assert(self.v().open[j as int] == last_node as nat);
            self.lemma_room();
        }
        let ghost start = *self;
        let (mut kept, Ghost(c)) = self.set_aside(j);
        let mut s = (last_node, None);
        let mut counter: usize = 0;
        let _ = self.open.len();
        let ghost mut cost: nat = c;
        loop
            invariant_except_break
                all == inner_loop(
                    Inner { b: with_kept(self.v(), kept@), last_node: s.0 as nat, bookmark: id_view(s.1) },
                    self.open@.len(),
                    counter as nat,
                    f,
                ),
                counter + self.open@.len() == j,
            invariant
                counter <= j,
                j < usize::MAX,
                f == formatting_element as nat,
                self.unit() >= start.unit(),
                did(start, *self, self.v(), if counter < 3 {
                    counter as int
                } else {
                    3
                }),
                kept_ok(*self, kept@),
                grew(start, *self),
                simple_at(start.nodes.v(), f),
                n == start.open@.len(),
                kept@.len() + self.open@.len() <= n,
                j < n,
                cost <= n + 1 + counter,
            ensures
                all == (Inner { b: with_kept(self.v(), kept@), last_node: s.0 as nat, bookmark: id_view(s.1) }),
            decreases self.open@.len(),
        {
            proof {
                lemma_grew_simple(start, *self, f);
            }
            let r = self.inner_step(&mut kept, s, counter, formatting_element);
            match r {
                None => {
                    break;
                },
                Some(t) => {
                    s = t;
                    counter += 1;
                    proof {
                        cost = cost + 1;
                    }
                },
            }
        }
        let Ghost(d) = self.put_back(kept);
        proof {
            lemma_grew_simple(start, *self, f);
        }
        self.pay_flat(Ghost(cost + d + 1), Ghost(n));
        s
    }

    /// The spec's `place_last_node`.
    fn place_last_node(&mut self, last_node: usize, common_ancestor: usize)
        requires
            old(self).inv(),
        ensures
            did(
                *old(self),
                *final(self),
                place_last_node(old(self).v(), last_node as nat, common_ancestor as nat),
                2,
            ),
            forall|x: nat| #[trigger] final(self).nodes.v().element(x) == old(self).nodes.v().element(x),
    {
        let ghost a = *self;
        self.pay_one();
        proof {
            lemma_paid_roomy(a, *self);
            self.lemma_unit();
        }
        let (l, Ghost(c)) = self.find_place(common_ancestor);
        let l = match l {
            None => {
                self.fail();
                self.pay(Ghost(c), Ghost(1));
                return;
            },
            Some(l) => l,
        };
        let ghost n = self.nodes.v();
        let Ghost(d) = self.unlink(last_node);
        proof {
            self.lemma_unit();
            lemma_removed(n, last_node as nat);
            lemma_same_elements(n, last_node as nat, location_view(l));
        }
        let (x, Ghost(e)) = self.nodes.has_ancestor(l.parent, last_node);
        let (y, Ghost(f)) = self.nodes.full_document(l.parent);
        assert(self.nodes.v().children(l.parent as nat).len() + 1 <= self.unit());
        let z = match l.before {
            None => true,
            Some(b) => match self.nodes.parent(b) {
                Some(p) => p == l.parent,
                None => false,
            },
        };
        let ghost mut g: nat = 0;
        if !x && !y && z {
            let Ghost(h) = self.link(last_node, l);
            proof {
                g = h;
            }
        }
        self.pay(Ghost(c + d + e + f + g), Ghost(1));
    }

    /// Puts the new simple element `new` at the place `i` of the list.
    fn insert_entry(&mut self, i: usize, new: usize)
        requires
            old(self).inv(),
            old(self).formatting@.len() < old(self).ops@,
            i <= old(self).formatting@.len(),
            new < old(self).nodes.at@.len(),
            simple_at(old(self).nodes.v(), new as nat),
            !elements(old(self).formatting@).contains(new),
        ensures
            did(
                *old(self),
                *final(self),
                Builder { formatting: old(self).v().formatting.insert(i as int, Entry::Element(new as nat)), ..old(self).v() },
                1,
            ),
            final(self).nodes == old(self).nodes,
            final(self).open == old(self).open,
    {
        let ghost s = self.formatting@;
        proof {
            lemma_list_insert(self.listed@, s, i as int, new);
        }
        self.formatting.insert(i, EntryX::Element(new));
        self.listed[new] = true;
        proof {
            assert(self.listed@ =~= old(self).listed@.update(new as int, true));
            assert(entries(self.formatting@) =~= entries(s).insert(i as int, Entry::Element(new as nat)));
            self.lemma_list_simple(*old(self), new);
        }
    }

    /// The spec's `place_entry`, for a new simple element.
    fn place_entry(&mut self, new: usize, formatting_element: usize, bookmark: Option<usize>)
        requires
            old(self).inv(),
            new < old(self).nodes.at@.len(),
            simple_at(old(self).nodes.v(), new as nat),
            !elements(old(self).formatting@).contains(new),
        ensures
            did(
                *old(self),
                *final(self),
                place_entry(old(self).v(), new as nat, formatting_element as nat, id_view(bookmark)),
                4,
            ),
            final(self).nodes == old(self).nodes,
            final(self).open == old(self).open,
    {
        hide(Bld::priced);
        hide(Bld::shaped);
        let ghost n = self.formatting@.len();
        proof {
            self.lemma_room();
            lemma_view(*self);
            self.lemma_list_paid();
        }
        let (i, Ghost(c)) = self.find_entry(formatting_element);
        self.pay_flat(Ghost(c), Ghost(n));
        let i = match i {
            None => {
                self.fail();
                return;
            },
            Some(i) => i,
        };
        let x = match bookmark {
            None => {
                self.replace_entry(i, formatting_element, new);
                return;
            },
            Some(x) => x,
        };
        self.place_after(new, formatting_element, x);
    }

    /// The new simple element `new` goes after the entry for `x`, and that for the formatting element out.
    fn place_after(&mut self, new: usize, formatting_element: usize, x: usize)
        requires
            old(self).inv(),
            old(self).formatting@.len() < old(self).ops@,
            new < old(self).nodes.at@.len(),
            simple_at(old(self).nodes.v(), new as nat),
            !elements(old(self).formatting@).contains(new),
        ensures
            did(
                *old(self),
                *final(self),
                {
                    let b = old(self).v();
                    match entry_of(b.formatting, b.formatting.len(), x as nat) {
                        None => b.fail(),
                        Some(k) => Builder {
                            formatting: b.formatting.insert(k as int + 1, Entry::Element(new as nat)),
                            ..b
                        }.forget(formatting_element as nat),
                    }
                },
                3,
            ),
            final(self).nodes == old(self).nodes,
            final(self).open == old(self).open,
    {
        hide(Bld::priced);
        hide(Bld::shaped);
        let ghost n = self.formatting@.len();
        proof {
            self.lemma_room();
        }
        let (k, Ghost(d)) = self.find_entry(x);
        self.pay_flat(Ghost(d + n), Ghost(n));
        match k {
            None => self.fail(),
            Some(k) => {
                let _ = self.formatting.len();
                self.insert_entry(k + 1, new);
                self.forget_quietly(formatting_element);
            },
        }
    }

    /// `forget`, which leaves the stack and the tree.
    fn forget_quietly(&mut self, id: usize)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().forget(id as nat), 1),
            final(self).nodes == old(self).nodes,
            final(self).open == old(self).open,
    {
        let (i, Ghost(c)) = self.find_entry(id);
        match i {
            Some(i) => self.forget_at(i, id, Ghost(c)),
            None => self.pay_one(),
        }
    }

    /// The spec's `place_open`, for a new element.
    fn place_open(&mut self, new: usize, block: usize)
        requires
            old(self).inv(),
            new < old(self).nodes.at@.len(),
            !old(self).open@.contains(new),
        ensures
            did(*old(self), *final(self), place_open(old(self).v(), new as nat, block as nat), 2),
    {
        let ghost a = *self;
        self.pay_one();
        proof {
            lemma_paid_roomy(a, *self);
            self.lemma_unit();
        }
        let ghost n = self.open@.len();
        let (i, Ghost(c)) = self.find_place_of(block);
        let i = match i {
            None => {
                self.fail();
                self.pay_flat(Ghost(c), Ghost(n));
                return;
            },
            Some(i) => i,
        };
        let _ = self.open.len();
        let Ghost(d) = self.give_children(block, new);
        let ghost s = self.open@;
        proof {
            lemma_flag_insert(self.opened@, s, i + 1, new);
        }
        self.open.insert(i + 1, new);
        self.opened[new] = true;
        proof {
            assert(ids(self.open@) =~= ids(s).insert(i + 1, new as nat));
        }
        let Ghost(e) = self.link(new, LocationX { parent: block, before: None });
        self.pay(Ghost(c + d + e + n), Ghost(1));
    }

    /// The children of the node `from` are now those of `to`.
    fn give_children(&mut self, from: usize, to: usize) -> (c: Ghost<nat>)
        requires
            old(self).inv(),
            roomy(*old(self)),
        ensures
            did(
                *old(self),
                *final(self),
                Builder { nodes: old(self).v().nodes.take_children(from as nat, to as nat), ..old(self).v() },
                0,
            ),
            *final(self) == (Bld { nodes: final(self).nodes, ..*old(self) }),
            final(self).unit() == old(self).unit(),
            final(self).nodes.at@.len() == old(self).nodes.at@.len(),
            roomy(*final(self)),
            c@ <= old(self).unit() + 2,
    {
        let ghost v = self.nodes.v();
        proof {
            self.lemma_unit();
            assert(v.children(from as nat).len() + 1 <= self.unit());
            lemma_take_children_sized(v, from as nat, to as nat);
            let s = v.children(from as nat);
            lemma_set_parents(v, s, s.len(), to as nat);
            assert forall|i: int| 0 <= i < v.at.len() implies {
                &&& (#[trigger] v.take_children(from as nat, to as nat).at[i]).children.len() < self.nodes.full@ + self.ops@
                &&& v.take_children(from as nat, to as nat).at[i].data == v.at[i].data
            } by {
                assert(v.at[i] == node_view(self.nodes.at@[i]));
                assert(v.at[i].children.len() == self.nodes.at@[i].children@.len());
                if from < v.at.len() {
                    assert(v.at[from as int] == node_view(self.nodes.at@[from as int]));
                    assert(v.at[from as int].children.len() == self.nodes.at@[from as int].children@.len());
                }
            }
        }
        let c = self.nodes.take_children(from, to);
        proof {
            assert(v.take_children(from as nat, to as nat).at.len() == v.at.len());
            Bld::lemma_moved(*old(self), *self);
            assert forall|i: int| 0 <= i < self.nodes.at@.len() implies (#[trigger] self.nodes.at@[i]).children@.len()
                < self.nodes.full@ + self.ops@ by {
                assert(self.nodes.v().at[i] == node_view(self.nodes.at@[i]));
                assert(self.nodes.v().at[i].children.len() == self.nodes.at@[i].children@.len());
            }
        }
        c
    }

    /// The spec's `replace_formatting_element`.
    fn replace_formatting_element(&mut self, formatting_element: usize, block: usize, bookmark: Option<usize>)
        requires
            old(self).inv(),
            simple_at(old(self).nodes.v(), formatting_element as nat),
        ensures
            did(
                *old(self),
                *final(self),
                replace_formatting_element(
                    old(self).v(),
                    formatting_element as nat,
                    block as nat,
                    id_view(bookmark),
                ),
                8,
            ),
    {
        hide(Bld::priced);
        let new = self.nodes.at.len();
        proof {
            self.lemma_fresh();
            lemma_ids_contains(self.open@, new);
        }
        let (_, Ghost(c)) = self.create_again(formatting_element);
        self.pay(Ghost(c), Ghost(1));
        self.place_entry(new, formatting_element, bookmark);
        self.close_quietly(formatting_element);
        self.place_open(new, block);
    }

    /// `close`, which puts nothing on the stack.
    fn close_quietly(&mut self, id: usize)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().close(id as nat), 1),
            final(self).nodes == old(self).nodes,
            forall|x: usize| #[trigger] final(self).open@.contains(x) ==> old(self).open@.contains(x),
    {
        let ghost n = self.open@.len();
        let ghost s = self.open@;
        proof {
            self.lemma_unit();
        }
        let (i, Ghost(c)) = self.find_place_of(id);
        if let Some(i) = i {
            self.take_off(i);
            assert forall|x: usize| #[trigger] self.open@.contains(x) implies s.contains(x) by {
                let j = self.open@.index_of(x);
                assert(s[if j < i { j } else { j + 1 }] == x);
            }
        }
        self.pay_flat(Ghost(c + n), Ghost(n));
    }

    /// One round of the outer loop. Whether there is another.
    fn agency_round(&mut self, tag: &TagX) -> (more: bool)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), final(self).v(), 3 * tag.name@.len() + 30int),
            more ==> did(*old(self), *final(self), final(self).v(), tag.name@.len() + 30int),
            round(old(self).v(), tag_view(*tag), final(self).v(), more),
    {
        hide(Bld::priced);
        hide(Bld::shaped);
        hide(inner_loop);
        hide(any_other_end_tag_from);
        let ghost t = tag_view(*tag);
        let ghost v = self.v();
        let f = match self.formatting_named(&Set::Name(&tag.name)) {
            None => {
                self.any_other_end_tag(tag);
                return false;
            },
            Some(f) => f,
        };
        proof {
            self.lemma_named(tag.name@, f);
            lemma_view(*self);
            self.lemma_room();
        }
        let ghost n = self.open@.len();
        let (i, Ghost(c)) = self.find_place_of(f);
        self.pay_flat(Ghost(c), Ghost(n));
        let i = match i {
            None => {
                self.error(Kind::UnexpectedEndTag);
                self.forget(f);
                return false;
            },
            Some(i) => i,
        };
        if !self.has_node(f) {
            self.error(Kind::UnexpectedEndTag);
            return false;
        }
        let depth = self.open.len();
        self.error_if(i + 1 != depth, Kind::ElementNotClosed);
        proof {
            lemma_view(*self);
            self.lemma_room();
        }
        let (j, Ghost(c)) = self.find_block(i + 1);
        self.pay_flat(Ghost(c), Ghost(n));
        let j = match j {
            None => {
                self.pop_to(i);
                self.forget(f);
                return false;
            },
            Some(j) => j,
        };
        if i == 0 {
            self.fail();
            return false;
        }
        let common_ancestor = self.open[i - 1];
        let block = self.open[j];
        let (last_node, bookmark) = self.inner_loop(j, f);
        self.place_last_node(last_node, common_ancestor);
        self.replace_formatting_element(f, block, bookmark);
        true
    }

    /// "Run the adoption agency algorithm for the token".
    #[allow(clippy::collapsible_if, clippy::len_zero)]
    pub fn adoption_agency(&mut self, tag: &TagX)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), adoption_agency(old(self).v(), tag_view(*tag)), 11 * tag.name@.len() + 300int),
    {
        hide(Bld::priced);
        hide(Bld::shaped);
        let ghost t = tag_view(*tag);
        if self.open.len() > 0 {
            if self.current_is(&Set::Name(&tag.name)) {
                let last = self.open[self.open.len() - 1];
                proof {
                    lemma_view(*self);
                    self.lemma_room();
                }
                let ghost n = self.formatting@.len();
                let (k, Ghost(c)) = self.find_entry(last);
                self.pay_flat(Ghost(c), Ghost(n));
                if k.is_none() {
                    self.pop();
                    return;
                }
            }
        }
        self.agency_rounds(tag);
    }

    /// The outer loop.
    fn agency_rounds(&mut self, tag: &TagX)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), outer_loop(old(self).v(), tag_view(*tag), 8), 10 * tag.name@.len() + 240int),
    {
        hide(Bld::priced);
        hide(Bld::shaped);
        hide(Bld::v);
        hide(outer_loop);
        let ghost t = tag_view(*tag);
        let ghost l = tag.name@.len() as int;
        let ghost v = self.v();
        let ghost start = *self;
        let mut n: usize = 8;
        assert((8 - 8) * (l + 30) == 0) by (nonlinear_arith);
        while n > 0
            invariant_except_break
                outer_loop(v, t, 8) == outer_loop(self.v(), t, n as nat),
                did(start, *self, self.v(), (8 - n) * (l + 30)),
                (8 - n) * (l + 30) <= 8 * l + 240,
                n == 0 ==> outer_loop(self.v(), t, 0) == self.v(),
            invariant
                n <= 8,
                l == tag.name@.len(),
                t == tag_view(*tag),
            ensures
                did(start, *self, outer_loop(v, t, 8), 10 * tag.name@.len() + 240int),
            decreases n,
        {
            let ghost b = self.v();
            let more = self.agency_round(tag);
            proof {
                assert((8 - n) * (l + 30) + (l + 30) == (8 - (n - 1)) * (l + 30)) by (nonlinear_arith);
                assert((8 - (n - 1)) * (l + 30) <= 8 * (l + 30)) by (nonlinear_arith)
                    requires
                        1 <= n,
                        0 <= l,
                ;
                assert((8 - n) * (l + 30) <= 7 * (l + 30)) by (nonlinear_arith)
                    requires
                        1 <= n,
                        0 <= l,
                ;
                assert(round(b, t, self.v(), more));
                assert(outer_loop(b, t, n as nat) == if more {
                    outer_loop(self.v(), t, (n - 1) as nat)
                } else {
                    self.v()
                });
            }
            if !more {
                break;
            }
            n -= 1;
            proof {
                lemma_no_rounds(self.v(), t);
            }
        }
    }

    /// The stack and the list are no larger than a unit.
    proof fn lemma_room(self)
        requires
            self.inv(),
        ensures
            self.open@.len() < self.unit(),
            self.formatting@.len() < self.unit(),
    {
        self.lemma_unit();
    }

    proof fn lemma_list_paid(self)
        requires
            self.inv(),
        ensures
            self.formatting@.len() <= self.ops@,
    {
    }

    /// What `formatting_named` gives is on the list, so it is a simple element.
    proof fn lemma_named(self, name: Seq<u32>, f: usize)
        requires
            self.inv(),
            self.v().formatting_named(self.v().formatting.len(), name) == Some(f as nat),
        ensures
            simple_at(self.nodes.v(), f as nat),
    {
        let s = self.v().formatting;
        lemma_named_in(self.v(), s.len(), name);
        let i = choose|i: int| 0 <= i < s.len() && s[i] == Entry::Element(f as nat);
        assert(entry_view(self.formatting@[i]) == s[i]);
        assert(self.formatting@[i] == EntryX::Element(f));
        lemma_elements_has(self.formatting@, i);
        let l = elements(self.formatting@);
        assert(simple_at(self.nodes.v(), l[l.index_of(f)] as nat));
    }
}

proof fn lemma_no_rounds(b: Builder, tag: Tag)
    ensures
        outer_loop(b, tag, 0) == b,
{
}

proof fn lemma_named_in(b: Builder, n: nat, name: Seq<u32>)
    requires
        n <= b.formatting.len(),
    ensures
        b.formatting_named(n, name) matches Some(x) ==> exists|i: int|
            0 <= i < b.formatting.len() && #[trigger] b.formatting[i] == Entry::Element(x),
    decreases n,
{
    if n > 0 {
        lemma_named_in(b, (n - 1) as nat, name);
        assert(b.formatting[n - 1] == b.formatting[n - 1]);
    }
}

proof fn lemma_grew_simple(a: Bld, b: Bld, f: nat)
    requires
        grew(a, b),
        simple_at(a.nodes.v(), f),
    ensures
        simple_at(b.nodes.v(), f),
{
    assert(f < a.nodes.v().at.len());
}

/// Moving a node changes what no node is.
proof fn lemma_same_elements(n: Nodes, id: nat, l: Location)
    ensures
        forall|x: nat| #[trigger] n.remove(id).element(x) == n.element(x),
        forall|x: nat| #[trigger] n.remove(id).insert(id, l).element(x) == n.element(x),
        n.remove(id).insert(id, l).at.len() == n.at.len(),
{
    lemma_removed(n, id);
}

/// The current node is set aside.
proof fn lemma_apart(a: Bld, b: Bld, kept: Seq<usize>)
    requires
        a.shaped(),
        a.open@.len() > 0,
        kept_ok(a, kept),
        kept_ok(b, kept),
        b.open@ == a.open@.drop_last(),
        b.nodes == a.nodes,
    ensures
        kept_ok(b, kept.push(a.open@.last())),
{
    let x = a.open@.last();
    let k = kept.push(x);
    assert(a.open@.contains(x));
    if b.open@.contains(x) {
        assert(a.open@[b.open@.index_of(x)] == x);
    }
    assert(x < a.opened@.len());
    assert forall|i: int| 0 <= i < k.len() implies (#[trigger] k[i]) < b.nodes.at@.len() && !b.open@.contains(k[i]) by {
        if i < kept.len() {
            assert(k[i] == kept[i]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < k.len() implies k[i] != k[j] by {
        assert(k[i] == kept[i]);
    }
}

} // verus!
