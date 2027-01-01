//! The steps of the insertion modes that go down the stack of open elements and look at each element.

use super::*;
#[cfg(verus_only)]
use pruvo_html_spec::body::close_item;
#[cfg(verus_only)]
use pruvo_html_spec::foreign::{foreign_end_tag_from, pop_foreign};
#[cfg(verus_only)]
use pruvo_html_spec::interp::copies;

verus! {

proof fn lemma_quiet_trans(a: Bld, b: Bld, c: Bld)
    requires
        quiet(a, b),
        quiet(b, c),
    ensures
        quiet(a, c),
{
    assert forall|x: nat| x < a.nodes.at@.len() implies #[trigger] c.nodes.v().element(x) == a.nodes.v().element(x) by {
        assert(b.nodes.v().element(x) == a.nodes.v().element(x));
    }
}

/// Where an end tag in foreign content stops.
pub enum Stop {
    /// There is no such element.
    Fail,
    /// At the topmost element: nothing is to be done.
    Top,
    /// At the element that it closes, with this many elements from it on up.
    Close(usize),
    /// Right below a `template` element.
    Template,
    /// Right below another element of HTML.
    Html,
}

impl Bld {
    /// The loop of the start tags "li", and "dd" and "dt": the spec's `close_item`.
    pub fn close_item(&mut self, set: &'static [&'static str])
        requires
            old(self).inv(),
            short(set@),
        ensures
            did(*old(self), *final(self), close_item(old(self).v(), old(self).v().open.len(), set@), 60),
    {
        let ghost v = self.v();
        let ghost n = self.open@.len();
        let ghost mut cost: nat = 0;
        proof {
            self.lemma_unit();
        }
        // The name of the element to close, or that it is missing.
        let mut found: Option<Vec<u32>> = None;
        let mut fail = false;
        let mut i = self.open.len();
        loop
            invariant_except_break
                found is None,
                !fail,
                close_item(v, n, set@) == close_item(v, i as nat, set@),
                cost <= 8001 * (n - i),
            invariant
                *self == *old(self),
                v == self.v(),
                n == self.open@.len(),
                i <= n,
                short(set@),
            ensures
                found matches Some(x) ==> close_item(v, n, set@) == v.close_element(seq![x@], seq![x@]) && x@.len() <= 16,
                found is None ==> close_item(v, n, set@) == if fail {
                    v.fail()
                } else {
                    v
                },
                cost <= 8001 * (n + 1),
            decreases i,
        {
            if i == 0 {
                fail = true;
                break;
            }
            let e = match self.nodes.element(self.open[i - 1]) {
                None => {
                    fail = true;
                    break;
                },
                Some(e) => e,
            };
            let (b, Ghost(c)) = is_word(e, set);
            if b {
                proof {
                    let k = names(set@).index_of(e.name@);
                    assert(names(set@)[k] == str(set@[k]));
                    assert(set@[k]@.len() <= 16);
                }
                let (name, Ghost(d)) = copy(&e.name);
                proof {
                    cost = cost + c + d + 1;
                }
                found = Some(name);
                break;
            }
            let (s, Ghost(d)) = is_special(e);
            let (o, Ghost(f)) = is_word(e, words!["address", "div", "p"]);
            proof {
                cost = cost + c + d + f + 1;
            }
            if s && !o {
                break;
            }
            i -= 1;
        }
        self.pay_flat(Ghost(cost), Ghost(n));
        match found {
            Some(name) => self.close_element(&Set::Name(&name), &Set::Name(&name)),
            None => if fail {
                self.fail();
            },
        }
    }

    /// One turn of the loop below, and whether it is the last.
    #[allow(clippy::len_zero)]
    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    fn foreign_step(&mut self) -> (r: (bool, Ghost<nat>))
        requires
            old(self).inv(),
        ensures
            quiet(*old(self), *final(self)),
            did(*old(self), *final(self), final(self).v(), 0),
            final(self).v() == (Builder { open: final(self).v().open, broken: final(self).v().broken, ..old(self).v() }),
            r.0 ==> pop_foreign(old(self).v()) == final(self).v() && final(self).open@ == old(self).open@ && r.1@ <= 8300 + 10
                * sum(old(self).nodes.v().at, ids(old(self).open@)),
            !r.0 ==> {
                let (at, x, y) = (old(self).nodes.v().at, old(self).open@, final(self).open@);
                &&& pop_foreign(old(self).v()) == pop_foreign(final(self).v())
                &&& x.len() > 0
                &&& y == x.drop_last()
                &&& r.1@ + 10 * sum(at, ids(y)) <= 8300 + 10 * sum(at, ids(x))
            },
    {
        hide(Bld::shaped);
        let ghost at = self.nodes.v().at;
        if self.open.len() == 0 {
            self.fail();
            return (true, Ghost(0));
        }
        let ghost s = ids(self.open@);
        let ghost g = *self;
        let last = self.open[self.open.len() - 1];
        assert(s.last() == last as nat);
        let (r, Ghost(c)) = self.is_taking_html(last);
        assert(sum(at, s) == sum(at, s.drop_last()) + size_at(at, last as nat));
        match r {
            None => {
                self.fail();
                return (true, Ghost(c));
            },
            Some(b) => if b {
                return (true, Ghost(c));
            },
        }
        let Ghost(d) = self.drop_current();
        proof {
            let w = g.v().open;
            assert(w =~= s);
            copies::lemma_finish_other(Builder { open: w.drop_last(), ..g.v() }, last as nat);
            assert(ids(self.open@) =~= s.drop_last());
        }
        (false, Ghost(c + d))
    }

    /// The spec's `pop_foreign`.
    #[allow(clippy::len_zero)]
    pub fn pop_foreign(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), pop_foreign(old(self).v()), 1),
            forall|x: nat| #[trigger] final(self).v().open.contains(x) ==> old(self).v().open.contains(x),
            final(self).v() == (Builder { open: final(self).v().open, broken: final(self).v().broken, ..old(self).v() }),
    {
        let ghost v = self.v();
        let ghost n = self.open@.len();
        let ghost at = self.nodes.v().at;
        let ghost mut cost: nat = 0;
        proof {
            self.lemma_unit();
            lemma_flag_len(at, self.open@);
        }
        loop
            invariant_except_break
                pop_foreign(v) == pop_foreign(self.v()),
                cost <= 8300 * (n - self.open@.len()) + 10 * (sum(at, ids(old(self).open@)) - sum(at, ids(self.open@))),
            invariant
                self.inv(),
                quiet(*old(self), *self),
                did(*old(self), *self, self.v(), 0),
                self.v() == (Builder { open: self.v().open, broken: self.v().broken, ..v }),
                v == old(self).v(),
                at == self.nodes.v().at,
                self.open@.len() <= n,
                forall|x: nat| #[trigger] self.v().open.contains(x) ==> v.open.contains(x),
            ensures
                pop_foreign(v) == self.v(),
                cost <= 8300 * (n + 1) + 10 * sum(at, ids(old(self).open@)),
            decreases self.open@.len(),
        {
            let ghost g = *self;
            let ghost w = self.v().open;
            let (stop, Ghost(c)) = self.foreign_step();
            proof {
                cost = cost + c;
                lemma_quiet_trans(*old(self), g, *self);
                assert(ids(self.open@) == self.v().open);
                if !stop {
                    assert(ids(self.open@) =~= w.drop_last());
                }
                assert forall|x: nat| #[trigger] self.v().open.contains(x) implies v.open.contains(x) by {
                    assert(w[self.v().open.index_of(x)] == x);
                    assert(w.contains(x));
                }
            }
            if stop {
                break;
            }
        }
        self.pay(Ghost(cost), Ghost(1));
    }

    /// Goes down the stack for the end tag `tag` in foreign content: the spec's `foreign_end_tag_from`.
    #[allow(unused_assignments)]
    pub fn find_foreign(&mut self, tag: &TagX) -> (r: Stop)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v(), 1),
            ({
                let v = old(self).v();
                let t = tag_view(*tag);
                foreign_end_tag_from(v, t, v.open.len()) == match r {
                    Stop::Fail => v.fail(),
                    Stop::Top => v,
                    Stop::Close(k) => v.pop_to(k as nat),
                    Stop::Template => pruvo_html_spec::foreign::end_tag_at_template(v, t),
                    Stop::Html => pruvo_html_spec::document::by_mode(v, Token::EndTag(t)),
                }
            }),
    {
        hide(pruvo_html_spec::document::by_mode);
        let ghost v = self.v();
        let ghost t = tag_view(*tag);
        let ghost n = self.open@.len();
        let ghost at = self.nodes.v().at;
        let ghost s = ids(self.open@);
        let ghost mut cost: nat = 0;
        proof {
            self.lemma_unit();
            lemma_flag_len(at, self.open@);
            assert(s.take(n as int) =~= s);
        }
        let mut i = self.open.len();
        let mut r = Stop::Fail;
        loop
            invariant_except_break
                foreign_end_tag_from(v, t, n) == foreign_end_tag_from(v, t, i as nat),
                cost <= 2002 * (n - i) + sum(at, s) - sum(at, s.take(i as int)),
            invariant
                *self == *old(self),
                v == self.v(),
                t == tag_view(*tag),
                at == self.nodes.v().at,
                s == ids(self.open@),
                n == self.open@.len(),
                i <= n,
            ensures
                foreign_end_tag_from(v, t, n) == match r {
                    Stop::Fail => v.fail(),
                    Stop::Top => v,
                    Stop::Close(k) => v.pop_to(k as nat),
                    Stop::Template => pruvo_html_spec::foreign::end_tag_at_template(v, t),
                    Stop::Html => pruvo_html_spec::document::by_mode(v, Token::EndTag(t)),
                },
                cost <= 2002 * (n + 1) + sum(at, s),
            decreases i,
        {
            if i == 0 {
                r = Stop::Fail;
                break;
            }
            if i == 1 {
                r = Stop::Top;
                break;
            }
            let (a, Ghost(c)) = self.is_same_lowercase(self.open[i - 1], tag);
            let previous = self.open[i - 2];
            let html = match self.nodes.element(previous) {
                None => None,
                Some(e) => match e.namespace {
                    Namespace::Html => Some(true),
                    _ => Some(false),
                },
            };
            let (p, Ghost(d)) = self.nodes.is_html(previous, &Set::Words(words!["template"]));
            proof {
                assert(s.take(i as int).drop_last() =~= s.take(i - 1));
                assert(s.take(i as int).last() == self.open@[i - 1] as nat);
                cost = cost + c + d + 1;
            }
            match (a, html) {
                (Some((same, _)), Some(html)) => {
                    if same {
                r = Stop::Close(i - 1);
                break;
                    }
                    if html {
                        if p {
                r = Stop::Template;
                break;
                        }
                        {
                r = Stop::Html;
                break;
            }
                    }
                },
                _ => {
                r = Stop::Fail;
                break;
                },
            }
            i -= 1;
        }
        self.pay(Ghost(cost), Ghost(1));
        r
    }
}

} // verus!
