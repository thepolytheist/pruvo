//! The adoption agency algorithm: `pruvo_html_spec::adoption`, function by function.
//!
//! The spec's inner loop takes nodes out of the middle of the stack. Here it goes down from the furthest
//! block, and what stays is put on a stack of its own (`kept`), so that no node is moved more than twice.

#[cfg(verus_only)]
use super::insert::{element_size, lemma_removed, roomy};
use super::*;
#[cfg(verus_only)]
use pruvo_html_spec::adoption::*;
#[cfg(verus_only)]
use pruvo_html_spec::tree::{place_in, position};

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
                cost <= (2001 * w + 6000) * (n - i),
            invariant
                *self == *old(self),
                v == self.v(),
                self.open@.len() == n,
                i <= n,
                t == tag_view(*tag),
                set == Set::Name(&tag.name),
                w == set.weight(),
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
            final(self).open == old(self).open,
            final(self).formatting == old(self).formatting,
            final(self).ops == old(self).ops,
            final(self).unit() >= old(self).unit(),
            r.1@ <= 10 * final(self).unit() + 40,
    {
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
        let new = self.nodes.at.len();
        let Ghost(d) = self.new_element(Namespace::Html, name, attributes);
        proof {
            super::insert::lemma_created(v, Namespace::Html, nv, a);
        }
        (true, Ghost(c + d))
    }

    /// One step of the inner loop for a node that stays: it is created again, and `last_node` goes into it.
    fn keep_node(&mut self, node: usize, k: usize, last_node: usize) -> (new: usize)
        requires
            old(self).inv(),
            k < old(self).formatting@.len(),
            old(self).formatting@[k as int] == EntryX::Element(node),
        ensures
            new as nat == old(self).nodes.at@.len(),
            final(self).open == old(self).open,
            final(self).nodes.at@.len() > new,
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
        }
        let (b, Ghost(c)) = self.create_again(node);
        self.replace_entry(k, node, new);
        let Ghost(d) = self.unlink(last_node);
        let Ghost(e) = self.link(last_node, LocationX { parent: new, before: None });
        self.pay(Ghost(c + d + e), Ghost(1));
        new
    }

    /// The inner loop, for the furthest block at the place `j` of the stack. It gives lastNode and the
    /// bookmark.
    fn inner_loop(&mut self, j: usize, formatting_element: usize) -> (r: (usize, Option<usize>))
        requires
            old(self).inv(),
            j < old(self).open@.len(),
        ensures
            ({
                let b = old(self).v();
                let s = inner_loop(
                    Inner { b, last_node: b.open[j as int], bookmark: None },
                    j as nat,
                    0,
                    formatting_element as nat,
                );
                &&& did(*old(self), *final(self), s.b, 5)
                &&& s.last_node == r.0 as nat
                &&& s.bookmark == id_view(r.1)
            }),
    {
        hide(Bld::priced);
        hide(Bld::shaped);
        let ghost v = self.v();
        let ghost n = self.open@.len();
        let ghost f = formatting_element as nat;
        let mut last_node = self.open[j];
        let mut bookmark: Option<usize> = None;
        let ghost all = inner_loop(Inner { b: v, last_node: last_node as nat, bookmark: None }, j as nat, 0, f);
        let mut kept: Vec<usize> = Vec::new();
        proof {
            self.lemma_units();
        }
        let ghost u = self.unit();
        let ghost start = *self;
        self.set_aside(j, &mut kept);
        let mut counter: usize = 0;
        while self.open.len() > 0
            invariant_except_break
                all == inner_loop(
                    Inner { b: with_kept(self.v(), kept@), last_node: last_node as nat, bookmark: id_view(bookmark) },
                    self.open@.len(),
                    counter as nat,
                    f,
                ),
            invariant
                f == formatting_element as nat,
                self.inv(),
                self.again == start.again,
                self.tokenizer == start.tokenizer,
                self.used() <= start.used() + if counter < 3 {
                    counter as int
                } else {
                    3
                },
                kept_ok(*self, kept@),
                counter + self.open@.len() <= j,
                kept@.len() + self.open@.len() <= n,
            ensures
                all == (Inner { b: with_kept(self.v(), kept@), last_node: last_node as nat, bookmark: id_view(bookmark) }),
            decreases self.open@.len(),
        {
            let node = self.open[self.open.len() - 1];
            proof {
                lemma_open_in_kept(*self, kept@);
            }
            if node == formatting_element {
                break;
            }
            counter += 1;
            let ghost b0 = *self;
            let ghost j0 = self.open@.len();
            let ghost s0 = Inner { b: with_kept(self.v(), kept@), last_node: last_node as nat, bookmark: id_view(bookmark) };
            let listed = self.is_listed(node);
            if listed && counter > 3 {
                self.forget(node);
            }
            if !listed || counter > 3 {
                assert(entry_of(self.v().formatting, self.v().formatting.len(), node as nat) is None);
                self.drop_current();
                proof {
                    lemma_kept_drop(b0, *self, kept@);
                    assert(with_kept(self.v(), kept@) == ({
                        let b = if counter > 3 {
                            s0.b.forget(node as nat)
                        } else {
                            s0.b
                        };
                        b.close(node as nat)
                    }));
                }
                continue;
            }
            let k = self.entry_place(node);
            let ghost b1 = self.v();
            let new = self.keep_node(node, k, last_node);
            let ghost b2 = *self;
            self.drop_current();
            proof {
                lemma_kept_new(b2, *self, kept@, new);
                lemma_kept_push(self.v(), kept@, new);
                assert(with_kept(self.v(), kept@.push(new)).open == s0.b.open.update(j0 - 1, new as nat));
                assert(create_again(s0.b, node as nat) == with_kept(create_again(b1, node as nat), kept@));
            }
            kept.push(new);
            last_node = new;
            if bookmark.is_none() {
                bookmark = Some(new);
            }
        }
        if self.open.len() == 0 {
            self.fail();
        }
        self.put_back(&mut kept);
        (last_node, bookmark)
    }
}

} // verus!
