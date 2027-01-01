//! The adoption agency algorithm: `pruvo_html_spec::adoption`, function by function.
//!
//! The spec's inner loop takes nodes out of the middle of the stack. Here it goes down from the furthest
//! block, and what stays is put on a stack of its own (`Bld::aside`), so that no node is moved more than twice.

#[cfg(verus_only)]
use super::insert::{lemma_one_name, lemma_simple, new_element, roomy};
#[cfg(verus_only)]
use super::select::{lemma_moving_gives, lemma_moving_trans, moving};
use super::*;
#[cfg(verus_only)]
use crate::cuts::lemma_taken_outside;
#[cfg(verus_only)]
use pruvo_html_spec::adoption::*;
#[cfg(verus_only)]
use pruvo_html_spec::interp::copies;
#[cfg(verus_only)]
use pruvo_html_spec::interp::kin::*;

verus! {

/// A round of `outer_loop` that moves nodes.
spec fn agency_moved(b: Builder, f: nat, i: nat, j: nat) -> Builder {
    let s = inner_loop(Inner { b, last_node: b.open[j as int], bookmark: None }, j, 0, f);
    replace_formatting_element(
        place_last_node(s.b, s.last_node, b.open[i - 1]),
        f,
        b.open[j as int],
        s.bookmark,
    )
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
        b.v().open == ids(b.stack()),
        b.aside@.len() == 0 ==> b.v().open == ids(b.open@),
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
            nodes: b.nodes.take_children(block, new),
            ..b.children_removed(block, 0, b.nodes.children(block).len())
        }.insert_node(new, Location { parent: block, before: None }),
    }
}

/// `replace_formatting_element` in these parts.
proof fn lemma_replaced(b: Builder, f: nat, block: nat, bookmark: Option<nat>)
    ensures
        replace_formatting_element(b, f, block, bookmark) == place_open(
            place_entry(create_again(b, f), b.nodes.at.len(), f, bookmark).close(f),
            b.nodes.at.len(),
            block,
        ),
{
    hide(create_again);
    hide(Builder::close);
    hide(Builder::forget);
}

/// One round of `outer_loop`, and whether there is another.
spec fn round_of(b: Builder, tag: Tag) -> (Builder, bool) {
    match b.formatting_named(b.formatting.len(), tag.name) {
        None => (any_other_end_tag(b, tag), false),
        Some(f) => match open_at(b.open, b.open.len(), f) {
            None => (b.unexpected(Token::EndTag(tag)).forget(f), false),
            Some(i) => if !b.has_node(f) {
                (b.unexpected(Token::EndTag(tag)), false)
            } else {
                let b = b.error_if(i + 1 != b.open.len(), Kind::ElementNotClosed);
                match furthest_block(b, i + 1) {
                    None => (b.pop_to(i).forget(f), false),
                    Some(j) => if i == 0 {
                        (b.fail(), false)
                    } else {
                        (agency_moved(b, f, i, j), true)
                    },
                }
            },
        },
    }
}

proof fn lemma_round(b: Builder, tag: Tag)
    ensures
        round(b, tag, round_of(b, tag).0, round_of(b, tag).1),
{
    hide(inner_loop);
    hide(place_last_node);
    hide(replace_formatting_element);
    hide(furthest_block);
    hide(any_other_end_tag);
    hide(Builder::pop_to);
    hide(Builder::forget);
    hide(Builder::has_node);
    hide(Builder::formatting_named);
    hide(open_at);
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
                s == self.v().open,
                i <= s.len(),
                open_at(s, s.len(), id as nat) == open_at(s, i as nat, id as nat),
            decreases i,
        {
            assert(s[i - 1] == self.open@[i - 1] as nat);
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
            old(self).apart(),
        ensures
            done(*old(self), *final(self), create_again(old(self).v(), id as nat), 0),
            r.0 == (old(self).nodes.v().element(id as nat) is Some),
            r.0 ==> roomy(*final(self)),
            r.0 && simple_at(old(self).nodes.v(), id as nat) ==> simple_at(
                final(self).nodes.v(),
                old(self).nodes.at@.len(),
            ),
            r.0 ==> old(self).nodes.at@.len() <= usize::MAX && final(self).nodes.at@.len() > old(self).nodes.at@.len(),
            r.0 ==> final(self).nodes.v().children(old(self).nodes.at@.len()).len() == 0 && final(self).nodes.v().parent(
                old(self).nodes.at@.len(),
            ) is None,
            grew(*old(self), *final(self)),
            final(self).open == old(self).open,
            final(self).formatting == old(self).formatting,
            final(self).ops == old(self).ops,
            final(self).unit() >= old(self).unit(),
            r.1@ <= 14 * final(self).unit() + 70,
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
            old(self).apart(),
            k < old(self).formatting@.len(),
            old(self).formatting@[k as int] == EntryX::Element(id),
            entry_of(old(self).v().formatting, old(self).v().formatting.len(), id as nat) == Some(k as nat),
            c@ <= old(self).formatting@.len() + 1,
        ensures
            final(self).unit() >= old(self).unit(),
            done(*old(self), *final(self), old(self).v().forget(id as nat), 0),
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

    /// The last element of `open` goes to `aside`, or comes back.
    fn step_down(&mut self)
        requires
            old(self).apart(),
            old(self).open@.len() > 0,
        ensures
            final(self).apart(),
            final(self).v() == old(self).v(),
            *final(self) == (Bld { open: final(self).open, aside: final(self).aside, ..*old(self) }),
            final(self).open@ == old(self).open@.drop_last(),
            final(self).aside@ == old(self).aside@.push(old(self).open@.last()),
            final(self).unit() == old(self).unit(),
    {
        let x = self.open[self.open.len() - 1];
        let _ = self.open.pop();
        self.aside.push(x);
        proof {
            let (a, b) = (old(self).aside@, self.aside@);
            assert(self.open@ =~= old(self).open@.drop_last());
            assert(b.reverse() =~= seq![x] + a.reverse());
            assert(self.stack() =~= old(self).stack());
        }
    }

    /// Takes everything from the place `j` of the stack on, for later.
    fn set_aside(&mut self, j: usize) -> (c: Ghost<nat>)
        requires
            old(self).inv(),
            j <= old(self).open@.len(),
        ensures
            final(self).apart(),
            final(self).v() == old(self).v(),
            *final(self) == (Bld { open: final(self).open, aside: final(self).aside, ..*old(self) }),
            final(self).unit() == old(self).unit(),
            final(self).open@.len() == j,
            final(self).aside@.len() + j == old(self).open@.len(),
            c@ <= 2 * old(self).open@.len() + 1,
    {
        let ghost n = self.open@.len();
        while self.open.len() > j
            invariant
                self.apart(),
                self.v() == old(self).v(),
                *self == (Bld { open: self.open, aside: self.aside, ..*old(self) }),
                self.unit() == old(self).unit(),
                j <= self.open@.len(),
                self.aside@.len() + self.open@.len() == n,
                n == old(self).open@.len(),
            decreases self.open@.len(),
        {
            self.step_down();
        }
        // A turn for each element, which goes into the other list.
        Ghost(2 * n + 1)
    }

    /// Puts it back.
    fn put_back(&mut self) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
        ensures
            final(self).inv(),
            final(self).v() == old(self).v(),
            *final(self) == (Bld { open: final(self).open, aside: final(self).aside, ..*old(self) }),
            final(self).unit() == old(self).unit(),
            c@ <= 2 * old(self).aside@.len() + 1,
    {
        let ghost n = self.aside@.len();
        loop
            invariant
                self.apart(),
                self.v() == old(self).v(),
                *self == (Bld { open: self.open, aside: self.aside, ..*old(self) }),
                self.unit() == old(self).unit(),
            ensures
                self.aside@.len() == 0,
            decreases self.aside@.len(),
        {
            let ghost b = *self;
            match self.aside.pop() {
                None => {
                    break;
                },
                Some(x) => {
                    self.open.push(x);
                    proof {
                        let (a, c) = (b.aside@, self.aside@);
                        assert(a =~= c.push(x));
                        assert(a.reverse() =~= seq![x] + c.reverse());
                        assert(self.stack() =~= b.stack());
                    }
                },
            }
        }
        Ghost(2 * n + 1)
    }

    /// Where the last element of `open` is on the whole stack.
    proof fn lemma_lowest(self)
        requires
            self.shaped(),
            self.open@.len() > 0,
        ensures
            ({
                let s = self.v().open;
                let i = (self.open@.len() - 1) as nat;
                let x = self.open@.last() as nat;
                &&& i < s.len()
                &&& s[i as int] == x
                &&& open_at(s, s.len(), x) == Some(i)
                &&& x < self.nodes.at@.len()
            }),
    {
        let t = self.stack();
        let s = self.v().open;
        let i = self.open@.len() - 1;
        assert(t[i] == self.open@.last());
        lemma_open_at(s, s.len(), s[i]);
        assert forall|j: int| 0 <= j < s.len() && j != i implies s[j] != s[i] by {
            assert(t[j] != t[i]);
        }
    }

    /// The new node `new` takes the place of the last element of `open`.
    fn trade(&mut self, new: usize)
        requires
            old(self).apart(),
            old(self).open@.len() > 0,
            new < old(self).nodes.at@.len(),
            !old(self).v().open.contains(new as nat),
        ensures
            final(self).apart(),
            *final(self) == (Bld { open: final(self).open, opened: final(self).opened, ..*old(self) }),
            final(self).v() == (Builder {
                open: old(self).v().open.update(old(self).open@.len() - 1, new as nat),
                ..old(self).v()
            }),
            final(self).open@ == old(self).open@.update(old(self).open@.len() - 1, new),
            final(self).unit() == old(self).unit(),
    {
        let i = self.open.len() - 1;
        let node = self.open[i];
        let ghost t = self.stack();
        let ghost f = self.opened@;
        proof {
            lemma_ids_contains(t, new);
            assert(t[i as int] == node);
            lemma_flag_remove(f, t, i as int);
            let u = t.remove(i as int);
            if u.contains(new) {
                let j = u.index_of(new);
                assert(t[if j < i { j } else { j + 1 }] == new);
            }
            lemma_flag_insert(f.update(node as int, false), u, i as int, new);
            assert(u.insert(i as int, new) =~= t.update(i as int, new));
        }
        self.open[i] = new;
        self.opened[node] = false;
        self.opened[new] = true;
        proof {
            assert(self.opened@ =~= f.update(node as int, false).update(new as int, true));
            assert(self.stack() =~= t.update(i as int, new));
            assert(ids(self.stack()) =~= ids(t).update(i as int, new as nat));
        }
    }

    /// One step of the inner loop, for the node above. `None` says that this was the last. What it takes besides
    /// operations comes back.
    #[allow(clippy::len_zero)]
    fn inner_step(&mut self, s: (usize, Option<usize>), counter: usize, formatting_element: usize) -> (r: (Option<
        (usize, Option<usize>),
    >, Ghost<nat>))
        requires
            old(self).apart(),
            counter < usize::MAX,
            simple_at(old(self).nodes.v(), formatting_element as nat),
            old(self).nodes.v().element(s.0 as nat) is Some,
        ensures
            final(self).unit() >= old(self).unit(),
            final(self).apart(),
            final(self).again == old(self).again,
            final(self).tokenizer == old(self).tokenizer,
            final(self).used() <= old(self).used() + if r.0 is Some && counter < 3 {
                1int
            } else {
                0
            },
            grew(*old(self), *final(self)),
            ({
                let a = inner_loop(
                    Inner { b: old(self).v(), last_node: s.0 as nat, bookmark: id_view(s.1) },
                    old(self).open@.len(),
                    counter as nat,
                    formatting_element as nat,
                );
                match r.0 {
                    None => a == Inner { b: final(self).v(), last_node: s.0 as nat, bookmark: id_view(s.1) },
                    Some(t) => old(self).open@.len() > 0 && final(self).open@.len() + 1 == old(self).open@.len() && a == inner_loop(
                        Inner { b: final(self).v(), last_node: t.0 as nat, bookmark: id_view(t.1) },
                        final(self).open@.len(),
                        counter as nat + 1,
                        formatting_element as nat,
                    ) && final(self).nodes.v().element(t.0 as nat) is Some,
                }
            }),
            final(self).aside@.len() + final(self).open@.len() <= old(self).aside@.len() + old(self).open@.len(),
            r.1@ <= 2100,
    {
        hide(Bld::priced);
        hide(Bld::shaped);
        hide(Bld::v);
        hide(create_again);
        let (last_node, bookmark) = s;
        if self.open.len() == 0 {
            self.fail();
            return (None, Ghost(0));
        }
        let node = self.open[self.open.len() - 1];
        proof {
            self.lemma_lowest_apart();
        }
        if node == formatting_element {
            return (None, Ghost(0));
        }
        let (k, Ghost(c)) = self.find_entry(node);
        match k {
            Some(k) if counter < 3 => {
                let new = self.step_keep(node, k, last_node, Ghost(c));
                (Some(
                    (
                        new,
                        match bookmark {
                            None => Some(new),
                            moved => moved,
                        },
                    ),
                ), Ghost(0))
            },
            _ => {
                let Ghost(c) = self.step_drop(node, k, Ghost(c));
                (Some((last_node, bookmark)), Ghost(c))
            },
        }
    }

    proof fn lemma_lowest_apart(self)
        requires
            self.apart(),
            self.open@.len() > 0,
        ensures
            ({
                let s = self.v().open;
                let i = (self.open@.len() - 1) as nat;
                let x = self.open@.last() as nat;
                &&& i < s.len()
                &&& s[i as int] == x
                &&& open_at(s, s.len(), x) == Some(i)
            }),
    {
        self.lemma_lowest();
    }

    /// The node above, whose entry is `k`, is created again, and the new one takes its places.
    fn step_again(&mut self, node: usize, k: usize) -> (r: (usize, Ghost<nat>))
        requires
            old(self).apart(),
            old(self).open@.len() > 0,
            old(self).open@.last() == node,
            k < old(self).formatting@.len(),
            old(self).formatting@[k as int] == EntryX::Element(node),
        ensures
            final(self).unit() >= old(self).unit(),
            final(self).apart(),
            roomy(*final(self)),
            final(self).again == old(self).again,
            final(self).tokenizer == old(self).tokenizer,
            final(self).used() <= old(self).used(),
            grew(*old(self), *final(self)),
            r.0 as nat == old(self).v().nodes.at.len(),
            r.0 < final(self).nodes.at@.len(),
            final(self).nodes.v().element(r.0 as nat) is Some,
            final(self).nodes.v().parent(r.0 as nat) is None,
            final(self).open@.len() == old(self).open@.len(),
            final(self).aside == old(self).aside,
            final(self).v() == ({
                let c = create_again(old(self).v(), node as nat);
                Builder {
                    formatting: c.formatting.update(k as int, Entry::Element(r.0 as nat)),
                    open: c.open.update(old(self).open@.len() - 1, r.0 as nat),
                    ..c
                }
            }),
            r.1@ <= 14 * final(self).unit() + 70,
    {
        hide(Bld::priced);
        let new = self.nodes.at.len();
        proof {
            let l = elements(self.formatting@);
            lemma_elements_has(self.formatting@, k as int);
            assert(simple_at(self.nodes.v(), l[l.index_of(node)] as nat));
            self.lemma_fresh();
            self.lemma_unit();
        }
        let (_, Ghost(d)) = self.create_again(node);
        let ghost a = *self;
        proof {
            lemma_view(*old(self));
            lemma_view(a);
            assert(!a.v().open.contains(new as nat));
        }
        self.replace_entry(k, node, new);
        self.trade(new);
        proof {
            self.lemma_same_nodes();
            a.lemma_same_nodes();
        }
        (new, Ghost(d))
    }

    /// The node `id` goes into the new node `new`.
    fn step_under(&mut self, id: usize, new: usize) -> (r: Ghost<nat>)
        requires
            old(self).apart(),
            roomy(*old(self)),
            id != new,
            new < old(self).nodes.at@.len(),
            old(self).nodes.v().element(id as nat) is Some,
            old(self).nodes.v().parent(new as nat) is None,
        ensures
            moving(*old(self), *final(self)),
            final(self).v() == old(self).v().remove_node(id as nat).insert_node(
                id as nat,
                Location { parent: new as nat, before: None },
            ),
            r@ <= 31_100 * old(self).unit() + 2120,
    {
        hide(Bld::priced);
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Bld::unit);
        let ghost n = self.nodes.v();
        proof {
            self.lemma_forest();
            self.lemma_same_nodes();
            lemma_element_node(n, id as nat);
        }
        let ghost a = *self;
        let Ghost(e) = self.remove_node(id);
        let ghost b = *self;
        proof {
            lemma_moved_under(n, id as nat, new as nat);
            lemma_moving_gives(a, b);
            b.lemma_same_nodes();
            b.lemma_forest();
            lemma_element_node(b.nodes.v(), id as nat);
        }
        let Ghost(f) = self.insert_node(id, LocationX { parent: new, before: None });
        proof {
            lemma_moving_trans(a, b, *self);
        }
        Ghost(e + f)
    }

    /// The node above, whose entry is `k`, stays: it is created again, and `last_node` goes into it. Finding the
    /// entry took `c` steps.
    #[allow(unused_variables)]
    fn step_keep(&mut self, node: usize, k: usize, last_node: usize, c: Ghost<nat>) -> (new: usize)
        requires
            old(self).apart(),
            old(self).open@.len() > 0,
            old(self).open@.last() == node,
            k < old(self).formatting@.len(),
            old(self).formatting@[k as int] == EntryX::Element(node),
            old(self).nodes.v().element(last_node as nat) is Some,
            c@ <= old(self).formatting@.len() + 1,
        ensures
            final(self).unit() >= old(self).unit(),
            final(self).apart(),
            final(self).again == old(self).again,
            final(self).tokenizer == old(self).tokenizer,
            final(self).used() <= old(self).used() + 1,
            grew(*old(self), *final(self)),
            new as nat == old(self).v().nodes.at.len(),
            final(self).nodes.v().element(new as nat) is Some,
            final(self).open@.len() + 1 == old(self).open@.len(),
            final(self).aside@.len() == old(self).aside@.len() + 1,
            final(self).v() == ({
                let c = create_again(old(self).v(), node as nat);
                Builder {
                    formatting: c.formatting.update(k as int, Entry::Element(new as nat)),
                    open: c.open.update(old(self).open@.len() - 1, new as nat),
                    ..c
                }.remove_node(last_node as nat).insert_node(
                    last_node as nat,
                    Location { parent: new as nat, before: None },
                )
            }),
    {
        hide(Bld::priced);
        hide(Bld::shaped);
        hide(Bld::v);
        hide(create_again);
        proof {
            self.lemma_unit();
            self.lemma_same_nodes();
            lemma_element_node(self.nodes.v(), last_node as nat);
        }
        let (new, Ghost(d)) = self.step_again(node, k);
        let ghost b = *self;
        let Ghost(e) = self.step_under(last_node, new);
        proof {
            lemma_moving_gives(b, *self);
        }
        let ghost u = self.unit();
        proof {
            assert(c@ + d + e <= 100_000 * (1 * u)) by (nonlinear_arith)
                requires
                    c@ <= u,
                    d <= 14 * u + 70,
                    e <= 31_100 * u + 2120,
                    u >= 1,
            ;
        }
        self.pay(Ghost(c@ + d + e), Ghost(1));
        self.step_down();
        new
    }

    proof fn lemma_is_forest(self)
        requires
            self.shaped(),
        ensures
            forest(self.nodes.v()),
            self.nodes.v().at.len() == self.nodes.at@.len(),
    {
    }

    /// The node above goes, from the list too if it is there.
    #[allow(unused_variables)]
    fn step_drop(&mut self, node: usize, k: Option<usize>, c: Ghost<nat>) -> (r: Ghost<nat>)
        requires
            old(self).apart(),
            old(self).open@.len() > 0,
            old(self).open@.last() == node,
            id_view(k) == entry_of(old(self).v().formatting, old(self).v().formatting.len(), node as nat),
            k matches Some(k) ==> k < old(self).formatting@.len() && old(self).formatting@[k as int] == EntryX::Element(node),
            c@ <= old(self).formatting@.len() + 1,
        ensures
            final(self).unit() >= old(self).unit(),
            final(self).apart(),
            final(self).again == old(self).again,
            final(self).tokenizer == old(self).tokenizer,
            final(self).used() <= old(self).used(),
            grew(*old(self), *final(self)),
            final(self).open@.len() + 1 == old(self).open@.len(),
            final(self).aside == old(self).aside,
            entry_of(
                old(self).v().forget(node as nat).formatting,
                old(self).v().forget(node as nat).formatting.len(),
                node as nat,
            ) is None,
            final(self).v() == old(self).v().forget(node as nat).close(node as nat),
            r@ <= 2100,
    {
        hide(Bld::priced);
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Builder::forget);
        hide(Builder::close);
        let ghost a = *self;
        proof {
            lemma_view(a);
            self.lemma_lowest();
            lemma_dropped(a.v(), node as nat, (a.open@.len() - 1) as nat);
        }
        if let Some(k) = k {
            self.forget_at(k, node, c);
        }
        self.drop_current()
    }

    /// The inner loop, for the furthest block at the place `j` of the stack. It gives lastNode and the
    /// bookmark.
    fn inner_loop(&mut self, j: usize, formatting_element: usize) -> (r: (usize, Option<usize>))
        requires
            old(self).inv(),
            j < old(self).open@.len(),
            simple_at(old(self).nodes.v(), formatting_element as nat),
            old(self).nodes.v().element(old(self).open@[j as int] as nat) is Some,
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
            final(self).nodes.v().element(r.0 as nat) is Some,
            grew(*old(self), *final(self)),
    {
        hide(Bld::priced);
        hide(Bld::shaped);
        hide(Bld::v);
        hide(grew);
        hide(simple_at);
        hide(Bld::unit);
        hide(place_last_node);
        hide(furthest_block);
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
        let Ghost(c) = self.set_aside(j);
        proof {
            lemma_grew_same(start, *self);
        }
        let mut s = (last_node, None);
        let mut counter: usize = 0;
        let _ = self.open.len();
        let ghost mut cost: nat = c;
        loop
            invariant_except_break
                all == inner_loop(
                    Inner { b: self.v(), last_node: s.0 as nat, bookmark: id_view(s.1) },
                    self.open@.len(),
                    counter as nat,
                    f,
                ),
                counter + self.open@.len() == j,
                cost <= 2 * n + 1 + 2102 * counter,
            invariant
                counter <= j,
                j < usize::MAX,
                f == formatting_element as nat,
                self.unit() >= start.unit(),
                self.apart(),
                self.again == start.again,
                self.tokenizer == start.tokenizer,
                self.used() <= start.used() + if counter < 3 {
                    counter as int
                } else {
                    3
                },
                self.nodes.v().element(s.0 as nat) is Some,
                grew(start, *self),
                simple_at(start.nodes.v(), f),
                n == start.open@.len(),
                self.aside@.len() + self.open@.len() <= n,
                j < n,
                n < start.unit(),
            ensures
                cost <= 2 * n + 1 + 2102 * counter + 2100,
                all == (Inner { b: self.v(), last_node: s.0 as nat, bookmark: id_view(s.1) }),
            decreases self.open@.len(),
        {
            proof {
                lemma_grew_simple(start, *self, f);
            }
            let ghost g = *self;
            let (r, Ghost(c)) = self.inner_step(s, counter, formatting_element);
            proof {
                lemma_grew_trans(start, g, *self);
                lemma_grew_element(g, *self, s.0 as nat);
                cost = cost + c;
            }
            match r {
                None => {
                    break;
                },
                Some(t) => {
                    s = t;
                    counter += 1;
                    // The turn, and the element that went aside in it.
                    proof {
                        cost = cost + 2;
                    }
                },
            }
        }
        let ghost g = *self;
        let Ghost(d) = self.put_back();
        proof {
            lemma_grew_same(g, *self);
            lemma_grew_trans(start, g, *self);
            lemma_grew_simple(start, *self, f);
        }
        let ghost g = *self;
        self.pay_flat(Ghost(cost + d + 1), Ghost(n));
        proof {
            lemma_grew_same(g, *self);
            lemma_grew_trans(start, g, *self);
        }
        s
    }

    /// The spec's `place_last_node`.
    fn place_last_node(&mut self, last_node: usize, common_ancestor: usize)
        requires
            old(self).inv(),
            old(self).nodes.v().element(last_node as nat) is Some,
            common_ancestor < old(self).nodes.at@.len(),
        ensures
            did(
                *old(self),
                *final(self),
                place_last_node(old(self).v(), last_node as nat, common_ancestor as nat),
                2,
            ),
            grew(*old(self), *final(self)),
    {
        hide(Bld::shaped);
        hide(Bld::v);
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
        proof {
            self.lemma_place(common_ancestor as nat);
            lemma_element_node(self.nodes.v(), last_node as nat);
        }
        let ghost w = *self;
        proof {
            lemma_view(w);
        }
        let Ghost(d) = self.remove_node(last_node);
        proof {
            self.lemma_unit();
            lemma_moving_gives(w, *self);
            self.lemma_forest();
            assert(self.nodes.v().element(last_node as nat) == w.nodes.v().element(last_node as nat));
            lemma_element_node(self.nodes.v(), last_node as nat);
            let m = self.nodes.v();
            if inside(m, l.parent as nat, last_node as nat) {
                lemma_has_ancestor(m, l.parent as nat, last_node as nat, m.at.len());
            }
        }
        let (x, Ghost(e)) = self.nodes.has_ancestor(l.parent, last_node);
        let (y, Ghost(f)) = self.nodes.full_document(l.parent);
        assert(self.nodes.v().children(l.parent as nat).len() + 1 <= self.unit());
        let ghost b = *self;
        proof {
            lemma_view(b);
        }
        let z = match l.before {
            None => true,
            Some(b) => match self.nodes.parent(b) {
                Some(p) => p == l.parent,
                None => false,
            },
        };
        let ghost mut g: nat = 0;
        if !x && !y && z {
            let Ghost(h) = self.insert_node(last_node, l);
            proof {
                lemma_moving_gives(b, *self);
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
        hide(Bld::v);
        hide(simple_at);
        hide(Builder::forget);
        proof {
            lemma_view(*self);
        }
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

    /// Puts the new element `new` on the stack, at the place `i`.
    fn put_open(&mut self, i: usize, new: usize)
        requires
            old(self).inv(),
            i <= old(self).open@.len(),
            new < old(self).nodes.at@.len(),
            !old(self).open@.contains(new),
        ensures
            final(self).inv(),
            *final(self) == (Bld { open: final(self).open, opened: final(self).opened, ..*old(self) }),
            final(self).v() == (Builder { open: old(self).v().open.insert(i as int, new as nat), ..old(self).v() }),
            final(self).unit() == old(self).unit(),
    {
        let ghost s = self.open@;
        proof {
            lemma_flag_insert(self.opened@, s, i as int, new);
        }
        self.open.insert(i, new);
        self.opened[new] = true;
        proof {
            assert(ids(self.open@) =~= ids(s).insert(i as int, new as nat));
        }
    }

    /// The spec's `place_open`, for a new element.
    fn place_open(&mut self, new: usize, block: usize)
        requires
            old(self).inv(),
            new < old(self).nodes.at@.len(),
            block < old(self).nodes.at@.len(),
            !old(self).open@.contains(new),
            old(self).nodes.v().element(new as nat) is Some,
            old(self).nodes.v().children(new as nat).len() == 0,
            old(self).nodes.v().parent(new as nat) is None,
        ensures
            did(*old(self), *final(self), place_open(old(self).v(), new as nat, block as nat), 2),
    {
        hide(Bld::shaped);
        hide(Bld::v);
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
        let ghost m = self.nodes.v();
        proof {
            self.lemma_forest();
            self.lemma_same_nodes();
            lemma_view(*self);
            lemma_forest_take_children(m, block as nat, new as nat);
            lemma_taken_outside(m, block as nat, new as nat);
        }
        let Ghost(d) = self.move_children(block, new);
        let ghost w = *self;
        proof {
            lemma_view(w);
            w.lemma_same_nodes();
        }
        self.put_open(i + 1, new);
        proof {
            self.lemma_same_nodes();
            self.lemma_forest();
            lemma_element_node(self.nodes.v(), new as nat);
        }
        let Ghost(e) = self.insert_node(new, LocationX { parent: block, before: None });
        self.pay(Ghost(c + d + e + n + 1), Ghost(1));
    }

    /// The spec's `replace_formatting_element`.
    fn replace_formatting_element(&mut self, formatting_element: usize, block: usize, bookmark: Option<usize>)
        requires
            old(self).inv(),
            simple_at(old(self).nodes.v(), formatting_element as nat),
            block < old(self).nodes.at@.len(),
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
        hide(Bld::shaped);
        hide(Bld::v);
        hide(simple);
        hide(create_again);
        hide(place_entry);
        hide(place_open);
        hide(replace_formatting_element);
        hide(Builder::close);
        hide(Bld::unit);
        let ghost a = *self;
        proof {
            lemma_replaced(a.v(), formatting_element as nat, block as nat, id_view(bookmark));
        }
        let new = self.nodes.at.len();
        proof {
            self.lemma_fresh();
            lemma_view(*self);
            lemma_ids_contains(self.open@, new);
        }
        let (_, Ghost(c)) = self.create_again(formatting_element);
        proof {
            lemma_grew_simple(a, *self, formatting_element as nat);
            self.lemma_credit_some();
        }
        self.pay(Ghost(c), Ghost(1));
        self.place_entry(new, formatting_element, bookmark);
        let ghost w = *self;
        proof {
            lemma_view(w);
            lemma_simple_finish(w.v(), formatting_element as nat);
        }
        self.close(formatting_element);
        proof {
            lemma_view(w);
            lemma_view(*self);
            assert(self.nodes.v() == w.nodes.v());
        }
        self.place_open(new, block);
    }

    /// The last part of a round, which moves nodes: `f` is the formatting element, at the place `i` of the stack,
    /// and the furthest block is at `j`.
    fn agency_move(&mut self, f: usize, i: usize, j: usize)
        requires
            old(self).inv(),
            0 < i < old(self).open@.len(),
            furthest_block(old(self).v(), i as nat + 1) == Some(j as nat),
            j < old(self).open@.len(),
            simple_at(old(self).nodes.v(), f as nat),
        ensures
            did(*old(self), *final(self), agency_moved(old(self).v(), f as nat, i as nat, j as nat), 14),
    {
        hide(Bld::priced);
        hide(Bld::shaped);
        hide(Bld::unit);
        hide(inner_loop);
        hide(place_last_node);
        hide(replace_formatting_element);
        hide(simple_at);
        let common_ancestor = self.open[i - 1];
        let block = self.open[j];
        proof {
            self.lemma_opened(i - 1);
            self.lemma_opened(j as int);
            lemma_block(self.v(), i as nat + 1);
        }
        let ghost a = *self;
        let (last_node, bookmark) = self.inner_loop(j, f);
        let ghost b = *self;
        self.place_last_node(last_node, common_ancestor);
        proof {
            lemma_grew_simple(b, *self, f as nat);
        }
        self.replace_formatting_element(f, block, bookmark);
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
        hide(Bld::v);
        hide(inner_loop);
        hide(furthest_block);
        hide(Bld::unit);
        hide(replace_formatting_element);
        hide(place_last_node);
        hide(any_other_end_tag);
        hide(any_other_end_tag_from);
        hide(agency_moved);
        hide(round);
        proof {
            lemma_round(self.v(), tag_view(*tag));
        }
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
        proof {
            lemma_view(*self);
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
        self.agency_move(f, i, j);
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
        hide(Bld::v);
        hide(Bld::unit);
        hide(outer_loop);
        let ghost t = tag_view(*tag);
        let ghost a = *self;
        proof {
            lemma_view(a);
        }
        if self.open.len() > 0 {
            if self.current_is(&Set::Name(&tag.name)) {
                proof {
                    lemma_view(*self);
                }
                let last = self.open[self.open.len() - 1];
                proof {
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

    proof fn lemma_opened(self, i: int)
        requires
            self.inv(),
            0 <= i < self.open@.len(),
        ensures
            self.open@[i] < self.nodes.at@.len(),
            self.v().open[i] == self.open@[i] as nat,
            self.v().nodes == self.nodes.v(),
    {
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

/// Forgetting and closing an element, step by step.
proof fn lemma_dropped(b: Builder, id: nat, i: nat)
    requires
        open_at(b.open, b.open.len(), id) == Some(i),
    ensures
        entry_of(b.formatting, b.formatting.len(), id) is None ==> b.forget(id) == b,
        b.forget(id).close(id) == (Builder { open: b.forget(id).open.remove(i as int), ..b.forget(id) }).finish(id),
{
}

proof fn lemma_grew_element(a: Bld, b: Bld, x: nat)
    requires
        grew(a, b),
        a.nodes.v().element(x) is Some,
    ensures
        b.nodes.v().element(x) is Some,
{
    assert(x < a.nodes.v().at.len());
    assert(a.nodes.v().at.len() == a.nodes.at@.len());
}

proof fn lemma_grew_same(a: Bld, b: Bld)
    requires
        a.nodes == b.nodes,
    ensures
        grew(a, b),
{
}

proof fn lemma_grew_trans(a: Bld, b: Bld, c: Bld)
    requires
        grew(a, b),
        grew(b, c),
    ensures
        grew(a, c),
{
    assert forall|x: nat| x < a.nodes.at@.len() implies #[trigger] c.nodes.v().element(x) == a.nodes.v().element(x) by {
        assert(b.nodes.v().element(x) == a.nodes.v().element(x));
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

/// An element is not the contents of a template.
proof fn lemma_element_node(n: Nodes, id: nat)
    requires
        n.element(id) is Some,
    ensures
        id < n.at.len(),
        !(n.at[id as int].data is Fragment),
{
}

/// A new node is not inside another.
proof fn lemma_moved_under(n: Nodes, id: nat, new: nat)
    requires
        forest(n),
        n.parent(new) is None,
        id != new,
        id < n.at.len(),
    ensures
        n.remove(id).parent(new) is None,
        !inside(n.remove(id), new, id),
{
    let m = n.remove(id);
    assert(m.parent(new) is None);
    reveal_with_fuel(inside_from, 2);
}

/// Closing a formatting element changes nothing in the tree.
proof fn lemma_simple_finish(b: Builder, id: nat)
    requires
        simple_at(b.nodes, id),
    ensures
        b.close(id).nodes == b.nodes,
{
    lemma_simple(b.nodes, id);
    lemma_two_simple(b.nodes, id);
    if let Some(i) = open_at(b.open, b.open.len(), id) {
        copies::lemma_finish_other(Builder { open: b.open.remove(i as int), ..b }, id);
    }
}

proof fn lemma_two_simple(n: Nodes, id: nat)
    requires
        simple_at(n, id),
    ensures
        !n.is_html(id, names(seq!["option"])),
        !n.is_html(id, names(seq!["select"])),
{
    let t = seq!["table", "tbody", "tfoot", "thead", "tr", "template", "selectedcontent", "option", "select"];
    assert(names(t)[7] == str("option"));
    assert(names(t)[8] == str("select"));
    lemma_one_name("option", n.element(id)->Some_0.name);
    lemma_one_name("select", n.element(id)->Some_0.name);
}

/// The furthest block is an element.
proof fn lemma_block(b: Builder, i: nat)
    ensures
        furthest_block(b, i) matches Some(j) ==> b.nodes.element(b.open[j as int]) is Some,
    decreases b.open.len() - i,
{
    if i < b.open.len() {
        lemma_block(b, i + 1);
    }
}

} // verus!
