//! The tokenizer has no part in what happens at the end of the input ([`crate::document::the_end`]): of two
//! builders that are the same but for it, the same becomes.

#[cfg(verus_only)]
use crate::builder::Builder;
#[cfg(verus_only)]
use crate::document::{pop_all, the_end};
#[cfg(verus_only)]
use crate::select::{Selects, excluded};
#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;

verus! {

spec fn same(b: Builder, c: Builder) -> bool {
    c == Builder { tokenizer: c.tokenizer, ..b }
}

proof fn sm_copy_single(b: Builder, c: Builder, id: nat, parent: nat)
    requires
        same(b, c),
    ensures
        same(b.copy_single(id, parent), c.copy_single(id, parent)),
{
}

proof fn sm_copy_node(b: Builder, c: Builder, id: nat, parent: nat, n: nat, exclude: bool)
    requires
        same(b, c),
    ensures
        same(b.copy_node(id, parent, n, exclude), c.copy_node(id, parent, n, exclude)),
    decreases n, 0nat,
{
    hide(Builder::copy_single);
    if n > 0 {
        let new = b.nodes.at.len();
        let m = (n - 1) as nat;
        let d = b.copy_single(id, parent);
        let e = c.copy_single(id, parent);
        sm_copy_single(b, c, id, parent);
        let s = b.nodes.children(id);
        match b.nodes.element(id) {
            Some(Element { content: Some(x), .. }) => {
                let t = b.nodes.children(x);
                sm_copy_nodes(d, e, t, t.len(), new + 1, m, false);
                sm_copy_nodes(
                    d.copy_nodes(t, t.len(), new + 1, m, false),
                    e.copy_nodes(t, t.len(), new + 1, m, false),
                    s,
                    s.len(),
                    new,
                    m,
                    exclude,
                );
            },
            _ => {
                sm_copy_nodes(d, e, s, s.len(), new, m, exclude);
            },
        }
    }
}

proof fn sm_copy_nodes(b: Builder, c: Builder, s: Seq<nat>, k: nat, parent: nat, n: nat, exclude: bool)
    requires
        same(b, c),
    ensures
        same(b.copy_nodes(s, k, parent, n, exclude), c.copy_nodes(s, k, parent, n, exclude)),
    decreases n, k,
{
    if 0 < k <= s.len() {
        let j = (k - 1) as nat;
        sm_copy_nodes(b, c, s, j, parent, n, exclude);
        sm_copy_node(
            b.copy_nodes(s, j, parent, n, exclude),
            c.copy_nodes(s, j, parent, n, exclude),
            s[k - 1],
            parent,
            n,
            exclude,
        );
    }
}

proof fn sm_copy_options(b: Builder, c: Builder, s: Seq<nat>, k: nat, parent: nat)
    requires
        same(b, c),
    ensures
        same(b.copy_options(s, k, parent), c.copy_options(s, k, parent)),
    decreases k,
{
    hide(Builder::copy_nodes);
    hide(Builder::copy_single);
    if 0 < k <= s.len() {
        let j = (k - 1) as nat;
        sm_copy_options(b, c, s, j, parent);
        let (d, e) = (b.copy_options(s, j, parent), c.copy_options(s, j, parent));
        let o = s[k - 1];
        let new = d.nodes.at.len();
        let (x, y) = (d.copy_single(o, parent), e.copy_single(o, parent));
        sm_copy_single(d, e, o, parent);
        let t = if x.selects.selected.contains(o) {
            x.selects.selected.insert(new)
        } else {
            x.selects.selected.remove(new)
        };
        let z = x.nodes.children(o);
        sm_copy_nodes(
            Builder { selects: Selects { selected: t, ..x.selects }, ..x },
            Builder { selects: Selects { selected: t, ..y.selects }, ..y },
            z,
            z.len(),
            new,
            x.nodes.at.len(),
            true,
        );
    }
}

proof fn sm_refill(b: Builder, c: Builder, id: nat, select: nat)
    requires
        same(b, c),
    ensures
        same(b.refill(id, select), c.refill(id, select)),
{
    hide(Builder::copy_nodes);
    hide(Builder::copy_options);
    if b.nodes.size <= b.most {
        let d = Builder { nodes: b.nodes.remove_between(id, 0, b.nodes.children(id).len()), ..b.turn() };
        let e = Builder { nodes: d.nodes, ..c.turn() };
        let s = d.nodes.options(select);
        sm_copy_options(d, e, s, s.len(), id);
        if let Some(o) = d.nodes.first_selected(s, 0, d.selects.selected) {
            let t = d.nodes.children(o);
            sm_copy_nodes(d, e, t, t.len(), id, d.nodes.at.len(), true);
        }
    }
}

proof fn sm_refill_each(b: Builder, c: Builder, s: Seq<nat>, k: nat, select: nat)
    requires
        same(b, c),
    ensures
        same(b.refill_each(s, k, select), c.refill_each(s, k, select)),
    decreases k,
{
    hide(Builder::refill);
    if 0 < k <= s.len() {
        let j = (k - 1) as nat;
        sm_refill_each(b, c, s, j, select);
        sm_refill(b.refill_each(s, j, select), c.refill_each(s, j, select), s[k - 1], select);
    }
}

proof fn sm_update(b: Builder, c: Builder, select: nat)
    requires
        same(b, c),
    ensures
        same(b.update(select), c.update(select)),
{
    hide(Builder::refill_each);
    let (d, e) = (b.not_pending(select).turn(), c.not_pending(select).turn());
    let s = d.nodes.contents_of(select);
    sm_refill_each(d, e, s, s.len(), select);
}

proof fn sm_perform_first(b: Builder, c: Builder, n: nat)
    requires
        same(b, c),
    ensures
        same(b.perform_first(n), c.perform_first(n)),
    decreases n,
{
    hide(Builder::update);
    if 0 < n <= b.selects.queue.len() {
        let m = (n - 1) as nat;
        sm_perform_first(b, c, m);
        sm_update(b.perform_first(m), c.perform_first(m), b.selects.queue[m as int]);
    }
}

proof fn sm_checkpoint(b: Builder, c: Builder)
    requires
        same(b, c),
    ensures
        same(b.checkpoint(), c.checkpoint()),
{
    reveal(Builder::checkpoint);
    sm_perform_first(b, c, b.selects.queue.len());
}

proof fn sm_finish(b: Builder, c: Builder, id: nat)
    requires
        same(b, c),
    ensures
        same(b.finish(id), c.finish(id)),
{
    hide(Builder::update);
    reveal(Builder::finish);
    sm_update(b, c, id);
    if let Some(select) = b.nodes.nearest_select(id) {
        sm_update(b.turn(), c.turn(), select);
    }
}

proof fn sm_pop_all(b: Builder, c: Builder)
    requires
        same(b, c),
    ensures
        same(pop_all(b), pop_all(c)),
    decreases b.open.len(),
{
    if b.open.len() > 0 {
        let (d, e) = (Builder { open: b.open.drop_last(), ..b }, Builder { open: c.open.drop_last(), ..c });
        sm_finish(d, e, b.open.last());
        b.pop_ends();
        sm_pop_all(b.pop(), c.pop());
    }
}

pub proof fn lemma_the_end_apart(b: Builder, c: Builder)
    requires
        c == (Builder { tokenizer: c.tokenizer, ..b }),
    ensures
        the_end(c) == (Builder { tokenizer: the_end(c).tokenizer, ..the_end(b) }),
        the_end(c).tokenizer == c.tokenizer,
{
    sm_pop_all(b, c);
    sm_checkpoint(pop_all(b), pop_all(c));
    lemma_pop_all_tokenizer(c);
    super::copies::lemma_checkpoint(pop_all(c));
}

proof fn lemma_pop_all_tokenizer(b: Builder)
    ensures
        pop_all(b).tokenizer == b.tokenizer,
    decreases b.open.len(),
{
    if b.open.len() > 0 {
        super::copies::lemma_finish(Builder { open: b.open.drop_last(), ..b }, b.open.last());
        b.pop_ends();
        lemma_pop_all_tokenizer(b.pop());
    }
}

} // verus!
