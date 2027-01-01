//! Patching in the tree builder: `pruvo_html_spec::patch`, and what the other modes ask of an open template
//! that patches the tree.

#[cfg(verus_only)]
use super::insert::{lemma_position_in, roomy};
use super::*;
use crate::patch::{PatchX, find_wanted};
#[cfg(verus_only)]
use crate::patch::{lemma_cut, lemma_no_marker, patch_view, patches_view};
use crate::quirks::is_like;
#[cfg(verus_only)]
use pruvo_html_spec::builder::{html_integration, mathml_text, patch_of};
#[cfg(verus_only)]
use pruvo_html_spec::foreign::{at_foreign_template, pop_foreign};
#[cfg(verus_only)]
use pruvo_html_spec::head::wants_shadow_root;
#[cfg(verus_only)]
use pruvo_html_spec::patch::*;
#[cfg(verus_only)]
use pruvo_html_spec::tree::position;

#[cfg(verus_only)]
use super::select::lemma_moving_gives;
#[cfg(verus_only)]
use pruvo_html_spec::interp::copies;
#[cfg(verus_only)]
use pruvo_html_spec::interp::kin::lemma_family;
verus! {

/// `first_of`, once one is found.
proof fn lemma_first_of(nodes: Nodes, s: Seq<nat>, k: nat, n: nat, set: Seq<Seq<u32>>)
    requires
        k < n <= s.len(),
        first_of(nodes, s, k, set) is None,
        nodes.is_html(s[k as int], set),
    ensures
        first_of(nodes, s, n, set) == Some(s[k as int]),
    decreases n,
{
    if n > k + 1 {
        lemma_first_of(nodes, s, k, (n - 1) as nat, set);
    }
}

/// `pop_foreign`, where the stack is cut to its first `i`.
spec fn cut(b: Builder, i: int) -> Builder {
    Builder { open: b.open.take(i), ..b }
}

impl Bld {
    /// The last patch for the template `id`.
    pub(super) fn find_patch(&self, id: usize) -> (r: (Option<usize>, Ghost<nat>))
        ensures
            match r.0 {
                Some(k) => {
                    &&& k < self.patches@.len()
                    &&& self.patches@[k as int].template == id
                    &&& patch_of(self.v().patches, self.v().patches.len(), id as nat) == Some(patch_view(self.patches@[k as int]))
                    &&& without_patch(self.v().patches, self.v().patches.len(), id as nat) == self.v().patches.remove(k as int)
                },
                None => patch_of(self.v().patches, self.v().patches.len(), id as nat) is None,
            },
            r.1@ <= self.patches@.len() + 1,
    {
        let ghost s = self.v().patches;
        let ghost n = s.len();
        let mut i = self.patches.len();
        while i > 0
            invariant
                i <= n,
                n == s.len(),
                n == self.patches@.len(),
                s == patches_view(self.patches@),
                patch_of(s, n, id as nat) == patch_of(s, i as nat, id as nat),
                without_patch(s, n, id as nat) == without_patch(s, i as nat, id as nat),
            decreases i,
        {
            assert(s[i - 1] == patch_view(self.patches@[i - 1]));
            if self.patches[i - 1].template == id {
                return (Some(i - 1), Ghost((n - i + 1) as nat));
            }
            i -= 1;
        }
        (None, Ghost((n + 1) as nat))
    }

    /// The spec's `patch`, of the node `id`.
    pub(super) fn patch_at(&self, id: usize) -> (r: (Option<PatchX>, Ghost<nat>))
        ensures
            match r.0 {
                Some(p) => self.v().patch(id as nat) == Some(patch_view(p)),
                None => self.v().patch(id as nat) is None,
            },
            r.1@ <= self.patches@.len() + 2001,
    {
        let (k, Ghost(c)) = self.find_patch(id);
        match k {
            None => (None, Ghost(c)),
            Some(k) => {
                let (b, Ghost(d)) = self.nodes.is_html(id, &Set::Words(words!["template"]));
                (if b {
                    Some(self.patches[k])
                } else {
                    None
                }, Ghost(c + d))
            },
        }
    }

    /// The spec's `current_namespace`.
    #[allow(clippy::len_zero)]
    pub(super) fn namespace_here(&self) -> (r: (Option<Namespace>, Ghost<nat>))
        requires
            self.aside@.len() == 0,
        ensures
            r.0 == self.v().current_namespace(),
            r.1@ <= self.patches@.len() + 2001,
    {
        let ns = match self.adjusted_current() {
            None => {
                return (None, Ghost(0));
            },
            Some(e) => e.namespace,
        };
        if self.context.is_some() && self.open.len() == 1 {
            return (Some(ns), Ghost(0));
        }
        assert(self.v().open =~= ids(self.open@));
        let last = self.open[self.open.len() - 1];
        assert(self.v().open.last() == last as nat);
        match self.patch_at(last) {
            (Some(p), c) => (Some(p.namespace), c),
            (None, c) => (Some(ns), c),
        }
    }

    pub fn current_namespace(&mut self) -> (r: Option<Namespace>)
        requires
            old(self).inv(),
        ensures
            r == old(self).v().current_namespace(),
            did(*old(self), *final(self), old(self).v(), 1),
    {
        proof {
            self.lemma_unit();
        }
        let (r, c) = self.namespace_here();
        self.pay(c, Ghost(1));
        r
    }

    /// The tags that end foreign content would stop at a template that patches it: the spec's
    /// `at_foreign_template` after `pop_foreign`.
    pub fn stops_at_template(&mut self) -> (r: bool)
        requires
            old(self).inv(),
        ensures
            r == at_foreign_template(pop_foreign(old(self).v())),
            did(*old(self), *final(self), old(self).v(), 1),
    {
        let ghost v = self.v();
        let ghost n = self.open@.len();
        let ghost at = self.nodes.v().at;
        let ghost s = ids(self.open@);
        let ghost mut cost: nat = 0;
        proof {
            self.lemma_unit();
            lemma_flag_len(at, self.open@);
            assert(s.take(n as int) =~= s);
            assert(cut(v, n as int).open =~= v.open);
        }
        let mut i = self.open.len();
        let mut r = false;
        while i > 0
            invariant_except_break
                !r,
                pop_foreign(v) == pop_foreign(cut(v, i as int)),
                cost <= 6001 * (n - i) + 10 * (sum(at, s) - sum(at, s.take(i as int))),
            invariant
                *self == *old(self),
                v == self.v(),
                at == self.nodes.v().at,
                s == ids(self.open@),
                n == self.open@.len(),
                i <= n,
            ensures
                r == at_foreign_template(pop_foreign(v)),
                cost <= 6001 * n + 10 * sum(at, s) + self.patches@.len() + 2001 + 6000,
            decreases i,
        {
            let last = self.open[i - 1];
            let ghost w = cut(v, i as int);
            proof {
                assert(w.open.last() == last as nat);
                assert(s.take(i as int).drop_last() =~= s.take(i - 1));
                assert(w.open.drop_last() =~= cut(v, i - 1).open);
            }
            let (t, Ghost(c)) = self.is_taking_html(last);
            proof {
                cost = cost + c + 1;
                assert(sum(at, s.take(i as int)) == sum(at, s.take(i - 1)) + size_at(at, last as nat));
            }
            match t {
                None => {
                    assert(pop_foreign(w) == w.fail());
                    assert(w.fail().patch(last as nat) is None);
                    break;
                },
                Some(b) => if b {
                    let (p, Ghost(d)) = self.patch_at(last);
                    proof {
                        cost = cost + d;
                        assert(pop_foreign(w) == w);
                        assert(w.patch(last as nat) == v.patch(last as nat));
                    }
                    if let Some(p) = p {
                        r = !matches!(p.namespace, Namespace::Html);
                    }
                    break;
                },
            }
            proof {
                copies::lemma_finish_other(cut(v, i - 1), last as nat);
                assert(w.pop() == cut(v, i - 1));
            }
            i -= 1;
        }
        self.pay(Ghost(cost), Ghost(1));
        r
    }

    /// The spec's `patch_scope`.
    #[allow(clippy::len_zero)]
    fn find_scope(&self, parent: usize) -> (r: (usize, Ghost<nat>))
        requires
            self.inv(),
        ensures
            r.0 as nat == patch_scope(self.v(), parent as nat),
            r.1@ <= 2003 * self.unit() + 2001,
    {
        let ghost v = self.v();
        let ghost body = names(seq!["body"]);
        let ghost both = names(seq!["body", "frameset"]);
        proof {
            self.lemma_unit();
            if body_element(v) == Some(parent as nat) {
                assert(v.nodes.is_html(parent as nat, body));
            }
        }
        let (b, Ghost(c0)) = self.nodes.is_html(parent, &Set::Words(words!["body"]));
        if !b || self.context.is_some() || self.open.len() == 0 {
            return (parent, Ghost(c0));
        }
        let root = self.open[0];
        if root >= self.nodes.at.len() {
            assert(v.nodes.children(root as nat).len() == 0);
            return (parent, Ghost(c0));
        }
        let ghost s = v.nodes.children(root as nat);
        assert(v.nodes.at[root as int] == node_view(self.nodes.at@[root as int]));
        assert(s =~= ids(self.nodes.at@[root as int].children@));
        let c = &self.nodes.at[root].children;
        let mut i: usize = 0;
        let ghost mut cost: nat = c0 + 1;
        while i < c.len()
            invariant
                i <= c@.len(),
                self.inv(),
                v == self.v(),
                v.context is None,
                v.open.len() > 0,
                s == v.nodes.children(v.open[0]),
                c@.len() + 1 <= self.unit(),
                v.nodes == self.nodes.v(),
                s == ids(c@),
                both == names(seq!["body", "frameset"]),
                body == names(seq!["body"]),
                v.nodes.is_html(parent as nat, body),
                first_of(v.nodes, s, i as nat, both) is None,
                cost <= 2001 * i + 2001,
            decreases c@.len() - i,
        {
            let x = c[i];
            assert(s[i as int] == x as nat);
            let (b, Ghost(c1)) = self.nodes.is_html(x, &Set::Words(words!["body", "frameset"]));
            proof {
                cost = cost + c1 + 1;
            }
            if b {
                proof {
                    lemma_first_of(v.nodes, s, i as nat, s.len(), both);
                    assert(parent < self.opened@.len());
                    assert(self.opened@[parent as int] == self.open@.contains(parent));
                    lemma_ids_contains(self.open@, parent);
                    lemma_open_at(v.open, v.open.len(), parent as nat);
                    if self.open@.contains(parent) {
                        assert(v.open[self.open@.index_of(parent)] == parent as nat);
                    }
                    assert(v.is_open(parent as nat) == self.opened@[parent as int]);
                    assert(body_element(v) == if v.nodes.is_html(x as nat, body) {
                        Some(x as nat)
                    } else {
                        None
                    });
                }
                if x == parent && parent < self.opened.len() && self.opened[parent] {
                    return match self.nodes.parent(parent) {
                        Some(p) => (p, Ghost(cost)),
                        None => (parent, Ghost(cost)),
                    };
                }
                return (parent, Ghost(cost));
            }
            i += 1;
        }
        (parent, Ghost(cost))
    }

    /// Where a patch goes: the node `target`'s namespace for what is parsed, or `None` if it refuses it.
    fn namespace_in(&self, target: usize) -> (r: (Option<Namespace>, Ghost<nat>))
        requires
            self.inv(),
        ensures
            ({
                let e = patch_target(self.v(), target as nat);
                r.0 == if refuses_patch(e) {
                    None
                } else {
                    Some(context_namespace(e))
                }
            }),
            r.1@ <= 10 * self.unit() + 8000,
    {
        proof {
            self.lemma_attributes(target);
            reveal(context_size);
        }
        let e = if self.context.is_some() && target == 1 {
            self.context.as_ref()
        } else {
            self.nodes.element(target)
        };
        match e {
            None => (Some(Namespace::Html), Ghost(0)),
            Some(e) => {
                let (a, Ghost(c)) = ask::is_mathml_text(e);
                let (b, Ghost(d)) = ask::is_annotation(e);
                let (i, Ghost(f)) = ask::is_html_integration(e);
                (if a || b {
                    None
                } else if i {
                    Some(Namespace::Html)
                } else {
                    Some(e.namespace)
                }, Ghost(c + d + f))
            },
        }
    }

    /// Takes out what is between two markers.
    fn clear(&mut self, p: usize, start: usize, end: Option<usize>) -> (c: Ghost<nat>)
        requires
            old(self).inv(),
            p < old(self).v().nodes.at.len(),
        ensures
            did(*old(self), *final(self), clear_range(old(self).v(), p as nat, start as nat, id_view(end)), 0),
            final(self).unit() == old(self).unit(),
            final(self).open == old(self).open,
            final(self).ops == old(self).ops,
            final(self).nodes.at@.len() == old(self).nodes.at@.len(),
            c@ <= 4210 * old(self).unit() + 20,
    {
        hide(Bld::shaped);
        hide(Bld::priced);
        hide(Bld::unit);
        hide(Nodes::remove_between);
        hide(Bld::v);
        hide(clear_range);
        let ghost a = *self;
        let ghost s = self.nodes.v().children(p as nat);
        proof {
            self.lemma_unit();
            self.lemma_same_nodes();
            self.lemma_forest();
            assert(s.len() + 1 <= self.unit());
            self.nodes.lemma_children(p as int);
        }
        let (i, Ghost(c1)) = find(&self.nodes.at[p].children, start);
        assert(ids(self.nodes.at@[p as int].children@) == s);
        assert(i as nat == position(s, s.len(), start as nat));
        let (j, Ghost(c2)) = match end {
            Some(end) => find(&self.nodes.at[p].children, end),
            None => (self.nodes.at[p].children.len(), Ghost(0)),
        };
        proof {
            lemma_position_in(s, s.len(), start as nat);
            if let Some(end) = end {
                lemma_position_in(s, s.len(), end as nat);
            }
            lemma_cleared(a.v(), p as nat, start as nat, id_view(end), i as nat, j as nat);
        }
        if i >= j {
            return Ghost(c1 + c2);
        }
        let Ghost(c3) = self.remove_children(p, i + 1, j);
        proof {
            lemma_moving_gives(a, *self);
        }
        Ghost(c1 + c2 + c3)
    }

    /// The marker with the name `name` for a template that would go into `parent`, its parent, and the
    /// namespace there, if there is such a marker and a patch can go there.
    fn find_target(&self, parent: usize, name: &[u32]) -> (r: (Option<(usize, usize, Namespace)>, Ghost<nat>))
        requires
            self.inv(),
        ensures
            ({
                let v = self.v();
                let scope = patch_scope(v, parent as nat);
                match r.0 {
                    Some((start, target, ns)) => {
                        let e = patch_target(v, target as nat);
                        &&& name@.len() > 0
                        &&& v.nodes.first_marker(v.nodes.children(scope), v.nodes.at.len(), name@) == Some(start as nat)
                        &&& v.nodes.parent(start as nat) == Some(target as nat)
                        &&& !refuses_patch(e)
                        &&& ns == context_namespace(e)
                    },
                    None => forall|t: nat| (#[trigger] prepare_patch(v, t, scope, name@)) is None,
                }
            }),
            r.1@ <= 2040 * self.unit() + 11000,
    {
        let ghost v = self.v();
        let ghost n = v.nodes.at.len();
        let ghost scope = patch_scope(v, parent as nat);
        proof {
            self.lemma_unit();
            lemma_total_len(v.nodes.at);
        }
        if name.is_empty() {
            return (None, Ghost(0));
        }
        let (wanted, Ghost(c1)) = find_wanted(&self.nodes, &self.markers, name);
        let wanted = match wanted {
            Some(w) => w,
            None => {
                proof {
                    lemma_no_marker(v.nodes, v.nodes.children(scope), n, name@);
                }
                return (None, Ghost(c1));
            },
        };
        let (at, Ghost(c2)) = self.find_scope(parent);
        let (start, Ghost(c3)) = self.nodes.first_marker(at, &wanted, Ghost(name@));
        let start = match start {
            Some(x) => x,
            None => {
                return (None, Ghost(c1 + c2 + c3));
            },
        };
        let target = match self.nodes.parent(start) {
            Some(p) => p,
            None => {
                return (None, Ghost(c1 + c2 + c3));
            },
        };
        let (ns, Ghost(c4)) = self.namespace_in(target);
        match ns {
            Some(ns) => (Some((start, target, ns)), Ghost(c1 + c2 + c3 + c4)),
            None => (None, Ghost(c1 + c2 + c3 + c4)),
        }
    }

    fn push_patch(&mut self, p: PatchX)
        requires
            old(self).inv(),
            p.target < old(self).nodes.at@.len(),
        ensures
            did(
                *old(self),
                *final(self),
                Builder { patches: old(self).v().patches.push(patch_view(p)), ..old(self).v() },
                1,
            ),
            final(self).open == old(self).open,
            final(self).nodes == old(self).nodes,
            final(self).ops@ >= old(self).ops@,
    {
        self.pay_one();
        let ghost before = self.v().patches;
        self.patches.push(p);
        assert(self.v().patches =~= before.push(patch_view(p)));
    }

    /// The patch `p` starts: "push a template insertion mode", in the place of the one that was pushed.
    fn start_patch(&mut self, p: PatchX)
        requires
            old(self).inv(),
            p.target < old(self).nodes.at@.len(),
        ensures
            did(
                *old(self),
                *final(self),
                started(old(self).v(), patch_view(p)),
                2,
            ),
            final(self).open == old(self).open,
            final(self).nodes == old(self).nodes,
            final(self).ops@ >= old(self).ops@,
    {
        hide(Bld::inv);
        hide(Bld::v);
        hide(Bld::used);
        self.push_patch(p);
        let mode = match p.namespace {
            Namespace::Html => Mode::InTemplate,
            _ => Mode::InBody,
        };
        self.pop_template_mode();
        self.push_template_mode(mode);
        self.switch(mode);
    }

    /// The spec's `prepare_patch`, where the template would go into `parent`. Whether there is a patch.
    fn prepare_patch(&mut self, template: usize, parent: usize, name: &[u32]) -> (r: bool)
        requires
            old(self).inv(),
        ensures
            match prepare_patch(old(self).v(), template as nat, patch_scope(old(self).v(), parent as nat), name@) {
                Some(c) => r && did(*old(self), *final(self), c, 3),
                None => !r && did(*old(self), *final(self), old(self).v(), 3) && counted(*old(self), *final(self)),
            },
            final(self).open == old(self).open,
            final(self).ops@ >= old(self).ops@ + 1,
            final(self).nodes.at@.len() == old(self).nodes.at@.len(),
    {
        hide(Bld::shaped);
        hide(Bld::priced);
        hide(Bld::v);
        hide(Bld::used);
        hide(patch_scope);
        hide(clear_range);
        hide(marker_end);
        hide(prepare_patch);
        hide(patch_target);
        hide(started);
        hide(Bld::unit);
        let ghost v = self.v();
        proof {
            self.lemma_inv_unit();
        }
        let (r, Ghost(c)) = self.find_target(parent, name);
        let (start, target, namespace) = match r {
            Some(r) => r,
            None => {
                self.pay(Ghost(c), Ghost(1));
                return false;
            },
        };
        let (end, Ghost(d)) = self.nodes.marker_end(start);
        proof {
            self.lemma_forest();
            lemma_family(self.nodes.v(), start as nat);
            lemma_prepared(
                v,
                patch_scope(v, parent as nat),
                name@,
                PatchX { template, target, start, end, namespace },
            );
            assert(target < self.nodes.at@.len());
            assert(v.nodes.children(target as nat).len() + 1 <= self.unit());
        }
        let whole = match end {
            Some(e) => e == start,
            None => false,
        };
        let Ghost(e) = if whole {
            Ghost(0)
        } else {
            self.clear(target, start, end)
        };
        self.pay(Ghost(c + d + e), Ghost(1));
        self.start_patch(PatchX { template, target, start, end, namespace });
        true
    }

    proof fn lemma_inv_unit(self)
        requires
            self.inv(),
        ensures
            forall|id: nat| #[trigger] self.nodes.v().children(id).len() + 1 <= self.unit(),
            self.v().nodes == self.nodes.v(),
    {
        self.lemma_unit();
    }

    /// The spec's `end_patch`.
    pub fn end_patch(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), end_patch(old(self).v()), 2),
    {
        let ghost v = self.v();
        proof {
            self.lemma_unit();
        }
        if self.patches.is_empty() {
            return;
        }
        let (i, Ghost(c)) = self.find_open(&Set::Words(words!["template"]));
        let i = match i {
            None => {
                self.pay(Ghost(c), Ghost(1));
                return;
            },
            Some(i) => i,
        };
        let id = self.open[i];
        proof {
            lemma_last_open(v, v.open.len(), names(seq!["template"]));
        }
        let (k, Ghost(d)) = self.find_patch(id);
        self.pay(Ghost(c + d), Ghost(1));
        let k = match k {
            None => {
                return;
            },
            Some(k) => k,
        };
        let p = self.patches[k];
        let Ghost(e) = self.unlink(p.start);
        let Ghost(f) = match p.end {
            Some(end) => self.unlink(end),
            None => Ghost(0),
        };
        let ghost before = self.v().patches;
        let _ = self.patches.remove(k);
        assert(self.v().patches =~= before.remove(k as int));
        proof {
            self.lemma_unit();
        }
        self.pay(Ghost(e + f + self.patches@.len() + 1), Ghost(1));
    }

    /// "template's shadowrootmode attribute is not in the None state".
    fn wants_shadow_root(&mut self, tag: &TagX) -> (r: bool)
        requires
            old(self).inv(),
        ensures
            r == wants_shadow_root(tag_view(*tag)),
            did(*old(self), *final(self), old(self).v(), tag_size(tag_view(*tag)) as int),
    {
        let (i, Ghost(c)) = ask::find_attribute(tag, "shadowrootmode");
        match i {
            None => {
                self.pay_tag(tag, Ghost(c));
                false
            },
            Some(i) => {
                let (a, Ghost(d)) = is_like(&tag.attributes[i].value, "open");
                let (b, Ghost(e)) = is_like(&tag.attributes[i].value, "closed");
                self.pay_tag(tag, Ghost(c + d + e));
                a || b
            },
        }
    }

    /// The start tag "template", once the mode was pushed: with a patch if the tag asks for one and there is
    /// its marker.
    #[verifier::rlimit(60)]
    pub fn insert_template(&mut self, tag: &TagX)
        requires
            old(self).inv(),
        ensures
            did(
                *old(self),
                *final(self),
                ({
                    let b = old(self).v();
                    let t = tag_view(*tag);
                    match (pruvo_html_spec::builder::token_value(t, "for"), b.place()) {
                        (Some(name), Some(l)) if !wants_shadow_root(t) => {
                            let id = b.nodes.at.len();
                            let c = b.create_html(t);
                            match prepare_patch(c, id, patch_scope(c, l.parent), name) {
                                Some(c) => c.push(id),
                                None => c.insert_element(id, Some(l)).push(id),
                            }
                        },
                        _ => b.insert_html(t),
                    }
                }),
                2 * tag_size(tag_view(*tag)) + 10int,
            ),
    {
        let (i, Ghost(c0)) = ask::find_attribute(tag, "for");
        self.pay_tag(tag, Ghost(c0));
        let i = match i {
            None => {
                self.insert_html(tag);
                return;
            },
            Some(i) => i,
        };
        if self.wants_shadow_root(tag) {
            self.insert_html(tag);
            return;
        }
        proof {
            self.lemma_here();
        }
        let (l, Ghost(c)) = self.find_here();
        self.pay(Ghost(c), Ghost(1));
        let l = match l {
            None => {
                self.insert_html(tag);
                return;
            },
            Some(l) => l,
        };
        let id = self.nodes.at.len();
        assert(l.parent < id);
        let (name, Ghost(c1)) = copy(&tag.name);
        let (attributes, Ghost(c2)) = adjust(Namespace::Html, tag);
        proof {
            super::ops::lemma_html_size(tag_view(*tag).attributes);
            self.lemma_fresh();
        }
        let Ghost(c3) = self.new_element(Namespace::Html, name, attributes);
        self.pay(Ghost(c1 + c2 + c3), Ghost(1));
        let ghost w = *self;
        let patched = self.prepare_patch(id, l.parent, &tag.attributes[i].value);
        if !patched {
            proof {
                lemma_paid_more(w, *self);
            }
            let Ghost(c4) = self.link_element(id, Some(l));
            self.pay(Ghost(c4), Ghost(1));
        }
        self.push(id);
    }
}

/// The patch `p` starts in `b`.
spec fn started(b: Builder, p: pruvo_html_spec::builder::Patch) -> Builder {
    let mode = if p.namespace == Namespace::Html {
        Mode::InTemplate
    } else {
        Mode::InBody
    };
    Builder { patches: b.patches.push(p), ..b }.pop_template_mode().push_template_mode(mode).switch(mode)
}

/// `prepare_patch`, where there is a patch, `p`.
proof fn lemma_prepared(v: Builder, scope: nat, name: Seq<u32>, p: PatchX)
    requires
        name.len() > 0,
        v.nodes.first_marker(v.nodes.children(scope), v.nodes.at.len(), name) == Some(p.start as nat),
        v.nodes.parent(p.start as nat) == Some(p.target as nat),
        !refuses_patch(patch_target(v, p.target as nat)),
        p.namespace == context_namespace(patch_target(v, p.target as nat)),
        id_view(p.end) == marker_end(v.nodes, p.start as nat),
    ensures
        prepare_patch(v, p.template as nat, scope, name) == Some(
            started(
                if id_view(p.end) == Some(p.start as nat) {
                    v
                } else {
                    clear_range(v, p.target as nat, p.start as nat, id_view(p.end))
                },
                patch_view(p),
            ),
        ),
{
    hide(clear_range);
    hide(marker_end);
    hide(patch_target);
    hide(refuses_patch);
    hide(context_namespace);
    lemma_cleared_keeps(v, p.target as nat, p.start as nat, id_view(p.end));
}

proof fn lemma_cleared_keeps(b: Builder, p: nat, start: nat, end: Option<nat>)
    ensures
        clear_range(b, p, start, end).patches == b.patches,
{
    let s = b.nodes.children(p);
    let i = position(s, s.len(), start) + 1;
    let j = match end {
        Some(end) => position(s, s.len(), end),
        None => s.len(),
    };
    if i <= j {
        copies::lemma_children_removed(b, p, i, (j - i) as nat);
    }
}

/// `clear_range`, where the markers are at the places `i` and `j`.
proof fn lemma_cleared(b: Builder, p: nat, start: nat, end: Option<nat>, i: nat, j: nat)
    requires
        i == position(b.nodes.children(p), b.nodes.children(p).len(), start),
        j == match end {
            Some(end) => position(b.nodes.children(p), b.nodes.children(p).len(), end),
            None => b.nodes.children(p).len(),
        },
    ensures
        i >= j ==> clear_range(b, p, start, end) == b,
        i < j ==> clear_range(b, p, start, end) == (Builder {
            nodes: b.nodes.remove_between(p, i + 1, j),
            ..b.children_removed(p, i + 1, (j - (i + 1)) as nat)
        }),
{
}

/// Paying makes room for one more child everywhere.
proof fn lemma_paid_more(a: Bld, b: Bld)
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

proof fn lemma_last_open(b: Builder, n: nat, set: Seq<Seq<u32>>)
    requires
        n <= b.open.len(),
    ensures
        b.last_open(n, set) matches Some(i) ==> i < n && b.nodes.is_html(b.open[i as int], set),
    decreases n,
{
    if n > 0 {
        lemma_last_open(b, (n - 1) as nat, set);
    }
}

} // verus!
