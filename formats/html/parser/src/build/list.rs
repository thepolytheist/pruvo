//! The list of active formatting elements, where it needs new elements: "push onto the list" and
//! "reconstruct" (§13.2.4.3).

#[cfg(verus_only)]
use super::insert::{element_size, lemma_simple, near, new_element, roomy};
use super::ops::is_same_element;
#[cfg(verus_only)]
use super::ops::{lemma_html_size, lemma_list_replace};
use super::*;
#[cfg(verus_only)]
use pruvo_html_spec::builder::same_element;

verus! {

proof fn lemma_sum_add(at: Seq<Node>, s: Seq<nat>, t: Seq<nat>)
    ensures
        sum(at, s + t) == sum(at, s) + sum(at, t),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(s + t =~= s);
    } else {
        assert((s + t).drop_last() =~= s + t.drop_last());
        lemma_sum_add(at, s, t.drop_last());
    }
}

/// How large the elements of the entries `s` are together.
spec fn entries_size(n: Nodes, s: Seq<EntryX>) -> nat {
    sum(n.at, ids(elements(s)))
}

/// The entries from the place `i` on, and one more.
proof fn lemma_entries_size(n: Nodes, s: Seq<EntryX>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        entries_size(n, s.skip(i)) == entries_size(n, s.skip(i + 1)) + match s[i] {
            EntryX::Marker => 0,
            EntryX::Element(x) => size_at(n.at, x as nat),
        },
        entries_size(n, s.skip(i)) <= entries_size(n, s),
{
    lemma_elements_at(s, i);
    let one = seq![s[i]];
    assert(s.skip(i) =~= one + s.skip(i + 1));
    lemma_elements_add(one, s.skip(i + 1));
    assert(ids(elements(one) + elements(s.skip(i + 1))) =~= ids(elements(one)) + ids(elements(s.skip(i + 1))));
    lemma_sum_add(n.at, ids(elements(one)), ids(elements(s.skip(i + 1))));
    if let EntryX::Element(x) = s[i] {
        let t = ids(elements(one));
        assert(t =~= seq![x as nat]);
        assert(t.drop_last() =~= Seq::empty());
        assert(sum(n.at, t.drop_last()) == 0);
    } else {
        assert(ids(elements(one)) =~= Seq::empty());
    }
    assert(s =~= s.take(i) + s.skip(i));
    lemma_elements_add(s.take(i), s.skip(i));
    assert(ids(elements(s.take(i)) + elements(s.skip(i))) =~= ids(elements(s.take(i))) + ids(elements(s.skip(i))));
    lemma_sum_add(n.at, ids(elements(s.take(i))), ids(elements(s.skip(i))));
}

impl Bld {
    /// How many entries after the last marker are the same as `e`, and the first of them: the spec's
    /// `same_entries`.
    fn find_same(&self, id: usize) -> (r: (usize, usize, Ghost<nat>))
        requires
            self.inv(),
            self.nodes.v().element(id as nat) is Some,
        ensures
            ({
                let e = self.nodes.v().element(id as nat)->Some_0;
                let s = self.v().same_entries(self.v().formatting.len(), e);
                &&& r.0 as nat == s.len()
                &&& r.0 > 0 ==> r.1 as nat == s[0] && r.1 < self.formatting@.len()
                &&& r.2@ <= 6 * (data_size(NodeData::Element(e)) * self.unit())
            }),
    {
        let ghost v = self.v();
        let ghost n = self.nodes.v();
        let ghost f = self.formatting@;
        let e = match self.nodes.element(id) {
            Some(e) => e,
            None => {
                return (0, 0, Ghost(0));
            },
        };
        let ghost ev = element_view(*e);
        let ghost w = data_size(NodeData::Element(ev));
        let ghost all = v.same_entries(f.len(), ev);
        let mut count: usize = 0;
        let mut first: usize = 0;
        let n0 = self.formatting.len();
        let mut i = n0;
        let ghost mut cost: nat = 0;
        let ghost mut tail: Seq<nat> = Seq::empty();
        proof {
            assert(f.skip(f.len() as int) =~= Seq::empty());
            assert(ids(elements(f.skip(f.len() as int))) =~= Seq::empty());
            assert(all + tail =~= all);
            assert(w * 0 == 0) by (nonlinear_arith);
        }
        while i > 0
            invariant_except_break
                all == v.same_entries(i as nat, ev) + tail,
            invariant
                self.inv(),
                v == self.v(),
                n == self.nodes.v(),
                f == self.formatting@,
                ev == element_view(*e),
                w == data_size(NodeData::Element(ev)),
                i <= f.len(),
                tail.len() == count,
                count <= n0 - i,
                n0 as int == f.len(),
                count > 0 ==> tail[0] == first && first < f.len(),
                cost <= 4 * (w * entries_size(n, f.skip(i as int))) + (f.len() - i),
            ensures
                all == tail,
                cost <= 4 * (w * entries_size(n, f.skip(i as int))) + f.len(),
            decreases i,
        {
            assert(v.formatting[i - 1] == entry_view(f[i - 1]));
            match self.formatting[i - 1] {
                EntryX::Marker => {
                    assert(all =~= tail);
                    break;
                },
                EntryX::Element(x) => {
                    let ghost before = v.same_entries((i - 1) as nat, ev);
                    proof {
                        lemma_entries_size(n, f, i - 1);
                    }
                    let same = match self.nodes.element(x) {
                        Some(g) => {
                            let (b, Ghost(c)) = is_same_element(g, e);
                            proof {
                                let (z, y) = (size_at(n.at, x as nat), entries_size(n, f.skip(i as int)));
                                assert(n.at[x as int].data == NodeData::Element(element_view(*g)));
                                assert(z == data_size(NodeData::Element(element_view(*g))));
                                assert(w * (y + z) == w * y + z * w) by (nonlinear_arith);
                                cost = cost + c + 1;
                            }
                            b
                        },
                        None => {
                            proof {
                                let (z, y) = (size_at(n.at, x as nat), entries_size(n, f.skip(i as int)));
                                assert(w * y <= w * (y + z)) by (nonlinear_arith)
                                    requires
                                        w >= 0,
                                        z >= 0,
                                ;
                                cost = cost + 1;
                            }
                            false
                        },
                    };
                    if same {
                        first = i - 1;
                        count += 1;
                        proof {
                            let old = tail;
                            tail = seq![(i - 1) as nat] + old;
                            assert(before.push((i - 1) as nat) + old =~= before + tail);
                        }
                    }
                },
            }
            i -= 1;
            proof {
                if i == 0 {
                    assert(v.same_entries(0, ev) + tail =~= tail);
                }
            }
        }
        proof {
            let l = elements(f);
            let t = entries_size(n, f.skip(i as int));
            assert(t <= total(n.at)) by {
                if i < f.len() {
                    lemma_entries_size(n, f, i as int);
                }
                assert forall|a: int, b: int| 0 <= a < b < ids(l).len() implies ids(l)[a] != ids(l)[b] by {
                    assert(l[a] != l[b]);
                }
                lemma_sum_total(n.at, ids(l));
            }
            self.lemma_unit();
            let u = self.unit();
            assert(4 * (w * t) + f.len() <= 6 * (w * u)) by (nonlinear_arith)
                requires
                    0 <= t <= u,
                    f.len() <= u,
                    w >= 1,
            ;
        }
        (count, first, Ghost(cost))
    }

    /// The spec's `insert_html` and then `push_formatting`.
    pub fn insert_formatting(&mut self, tag: &TagX)
        requires
            old(self).inv(),
            simple(tag.name@),
        ensures
            did(
                *old(self),
                *final(self),
                old(self).v().insert_html(tag_view(*tag)).push_formatting(),
                tag_size(tag_view(*tag)) + 3int,
            ),
    {
        let ghost a = adjusted(Namespace::Html, tag_view(*tag).attributes);
        let ghost e = new_element(self.v(), Namespace::Html, tag.name@, a);
        let id = self.nodes.at.len();
        proof {
            self.lemma_fresh();
            lemma_html_size(tag_view(*tag).attributes);
            super::insert::lemma_inserted(self.v(), Namespace::Html, tag.name@, a);
        }
        self.insert_html(tag);
        assert(self.nodes.v().element(id as nat) == Some(e));
        self.enter(id);
    }

    /// The spec's `push_formatting`, for the current node, which is new.
    fn enter(&mut self, id: usize)
        requires
            old(self).inv(),
            old(self).open@.len() > 0,
            old(self).open@.last() == id,
            simple_at(old(self).nodes.v(), id as nat),
            !elements(old(self).formatting@).contains(id),
        ensures
            did(*old(self), *final(self), old(self).v().push_formatting(), size_at(old(self).nodes.v().at, id as nat) + 2int),
    {
        let ghost w = size_at(self.nodes.v().at, id as nat);
        let (count, first, Ghost(c)) = self.find_same(id);
        proof {
            self.lemma_unit();
            let u = self.unit();
            assert(c + self.formatting@.len() + 1 <= 20000 * (w * u)) by (nonlinear_arith)
                requires
                    c <= 6 * (w * u),
                    self.formatting@.len() + 1 <= u,
                    w >= 1,
            ;
        }
        self.pay(Ghost(c + self.formatting@.len() + 1), Ghost(w));
        if count >= 3 {
            self.take_out(first);
        }
        self.pay_one();
        self.add_entry(id);
    }

    /// Puts the element `id`, which is not on the list, at its end.
    fn add_entry(&mut self, id: usize)
        requires
            old(self).inv(),
            old(self).formatting@.len() < old(self).ops@,
            id < old(self).nodes.at@.len(),
            simple_at(old(self).nodes.v(), id as nat),
            !elements(old(self).formatting@).contains(id),
        ensures
            did(
                *old(self),
                *final(self),
                Builder { formatting: old(self).v().formatting.push(Entry::Element(id as nat)), ..old(self).v() },
                1,
            ),
    {
        let ghost s = self.formatting@;
        proof {
            lemma_list_insert(self.listed@, s, s.len() as int, id);
            assert(s.insert(s.len() as int, EntryX::Element(id)) =~= s.push(EntryX::Element(id)));
        }
        self.formatting.push(EntryX::Element(id));
        self.listed[id] = true;
        proof {
            assert(self.listed@ =~= old(self).listed@.update(id as int, true));
            assert(entries(self.formatting@) =~= entries(s).push(Entry::Element(id as nat)));
            self.lemma_list_simple(*old(self), id);
        }
    }

    /// The list has, of what it did not have before, only the simple element `id`.
    pub(super) proof fn lemma_list_simple(self, a: Bld, id: usize)
        requires
            a.shaped(),
            self.nodes == a.nodes,
            simple_at(a.nodes.v(), id as nat),
            forall|y: usize| #[trigger] elements(self.formatting@).contains(y) ==> y == id || elements(a.formatting@).contains(y),
        ensures
            forall|k: int|
                0 <= k < elements(self.formatting@).len() ==> simple_at(
                    self.nodes.v(),
                    #[trigger] elements(self.formatting@)[k] as nat,
                ),
    {
        let (l, m) = (elements(self.formatting@), elements(a.formatting@));
        assert forall|k: int| 0 <= k < l.len() implies simple_at(self.nodes.v(), #[trigger] l[k] as nat) by {
            assert(l.contains(l[k]));
            if l[k] != id {
                assert(m[m.index_of(l[k])] == l[k]);
            }
        }
    }

    /// The entry `i`, for the element `x`, is for the new element `y` from now on.
    pub(super) fn replace_entry(&mut self, i: usize, x: usize, y: usize)
        requires
            old(self).inv(),
            i < old(self).formatting@.len(),
            old(self).formatting@[i as int] == EntryX::Element(x),
            y < old(self).nodes.at@.len(),
            simple_at(old(self).nodes.v(), y as nat),
            !elements(old(self).formatting@).contains(y),
        ensures
            did(
                *old(self),
                *final(self),
                Builder { formatting: old(self).v().formatting.update(i as int, Entry::Element(y as nat)), ..old(self).v() },
                0,
            ),
            *final(self) == (Bld { formatting: final(self).formatting, listed: final(self).listed, ..*old(self) }),
            final(self).formatting@ == old(self).formatting@.update(i as int, EntryX::Element(y)),
    {
        let ghost s = self.formatting@;
        proof {
            lemma_list_replace(self.listed@, s, i as int, x, y);
        }
        self.formatting[i] = EntryX::Element(y);
        self.listed[x] = false;
        self.listed[y] = true;
        proof {
            assert(self.formatting@ =~= s.update(i as int, EntryX::Element(y)));
            assert(self.listed@ =~= old(self).listed@.update(x as int, false).update(y as int, true));
            assert(entries(self.formatting@) =~= entries(s).update(i as int, Entry::Element(y as nat)));
            self.lemma_list_simple(*old(self), y);
        }
    }

    /// The spec's `settled`, of the whole list.
    fn find_settled(&self) -> (r: (usize, Ghost<nat>))
        requires
            self.inv(),
        ensures
            r.0 as nat == self.v().settled(self.v().formatting.len()),
            r.0 <= self.formatting@.len(),
            r.1@ <= self.formatting@.len() + 1,
    {
        let ghost v = self.v();
        let ghost n = self.formatting@.len();
        let mut i = self.formatting.len();
        while i > 0
            invariant
                self.inv(),
                v == self.v(),
                n == self.formatting@.len(),
                i <= n,
                v.settled(n) == v.settled(i as nat),
            decreases i,
        {
            assert(v.formatting[i - 1] == entry_view(self.formatting@[i - 1]));
            match self.formatting[i - 1] {
                EntryX::Marker => {
                    return (i, Ghost((n - i + 1) as nat));
                },
                EntryX::Element(x) => {
                    proof {
                        let l = elements(self.formatting@);
                        lemma_elements_has(self.formatting@, i - 1);
                        assert(l[l.index_of(x)] < self.listed@.len());
                        lemma_open_at(v.open, v.open.len(), x as nat);
                        lemma_ids_contains(self.open@, x);
                        assert(self.opened@[x as int] == v.is_open(x as nat));
                    }
                    if self.opened[x] {
                        return (i, Ghost((n - i + 1) as nat));
                    }
                },
            }
            i -= 1;
        }
        (0, Ghost((n + 1) as nat))
    }

    /// The current node is a simple element, so that the next one goes into it.
    spec fn homely(self) -> bool {
        self.open@.len() > 0 && simple_at(self.nodes.v(), self.open@.last() as nat)
    }

    /// Creates the entry `i` again: one step of the spec's `reopen`. Whether it could.
    fn reopen_one(&mut self, i: usize) -> (r: (bool, Ghost<nat>))
        requires
            old(self).inv(),
            i < old(self).formatting@.len(),
        ensures
            did(*old(self), *final(self), final(self).v(), 0),
            ({
                let b = old(self).v();
                let n = (b.formatting.len() - i) as nat;
                b.reopen(n) == if r.0 {
                    final(self).v().reopen((n - 1) as nat)
                } else {
                    final(self).v()
                }
            }),
            final(self).formatting@.len() == old(self).formatting@.len(),
            r.0 ==> final(self).homely() && final(self).unit() >= old(self).unit() + 1,
            final(self).unit() >= old(self).unit(),
            r.1@ <= 7100 * (final(self).unit() - old(self).unit()) + if old(self).homely() {
                0
            } else {
                4100 * final(self).unit() + 12000
            },
    {
        let ghost b = self.v();
        assert(b.formatting[i as int] == entry_view(self.formatting@[i as int]));
        let x = match self.formatting[i] {
            EntryX::Marker => {
                self.fail();
                return (false, Ghost(0));
            },
            EntryX::Element(x) => x,
        };
        let (name, attributes, Ghost(c)) = match self.nodes.element(x) {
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
        let id = self.nodes.at.len();
        proof {
            let l = elements(self.formatting@);
            lemma_elements_has(self.formatting@, i as int);
            assert(simple_at(self.nodes.v(), l[l.index_of(x)] as nat));
            self.lemma_fresh();
        }
        let Ghost(d) = self.insert_new(Namespace::Html, name, attributes);
        assert(self.open@.last() == id);
        self.replace_entry(i, x, id);
        (true, Ghost(c + d))
    }

    pub fn reconstruct(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().reconstruct(), 3),
    {
        hide(Bld::shaped);
        hide(Bld::priced);
        hide(Bld::homely);
        let ghost v = self.v();
        let (settled, Ghost(c)) = self.find_settled();
        proof {
            self.lemma_units();
        }
        self.pay(Ghost(c), Ghost(1));
        let n = self.formatting.len();
        let ghost start = *self;
        let mut i = settled;
        let ghost mut cost: nat = 0;
        while i < n
            invariant_except_break
                v.reconstruct() == self.v().reopen((n - i) as nat),
                i > settled ==> self.homely(),
                i == settled ==> cost == 0,
                cost <= 7101 * (self.unit() - start.unit()) + 4100 * self.unit() + 12001,
            invariant
                did(start, *self, self.v(), 0),
                self.unit() >= start.unit(),
                self.formatting@.len() == n,
                self.v().formatting.len() == n,
                settled <= i <= n,
            ensures
                cost <= 7101 * (self.unit() - start.unit()) + 4100 * self.unit() + 12002,
                v.reconstruct() == self.v(),
            decreases n - i,
        {
            let (b, Ghost(c)) = self.reopen_one(i);
            proof {
                cost = cost + c + 1;
            }
            if !b {
                break;
            }
            i += 1;
        }
        self.pay(Ghost(cost + 1), Ghost(2));
    }

    proof fn lemma_units(self)
        requires
            self.inv(),
        ensures
            self.formatting@.len() + 1 <= self.unit(),
    {
        self.lemma_unit();
    }
}

} // verus!
