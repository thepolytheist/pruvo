//! What the adoption agency algorithm does to the shape and the size of the tree. It is the one that moves
//! elements about and puts new ones between old ones.

#[cfg(verus_only)]
use crate::adoption::*;
#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::interp::adopt::*;
#[cfg(verus_only)]
use crate::interp::grown::*;
#[cfg(verus_only)]
use crate::interp::grown_copies::*;
#[cfg(verus_only)]
use crate::interp::shape::*;
#[cfg(verus_only)]
use crate::interp::sizes::*;
#[cfg(verus_only)]
use crate::interp::stack::{
    calm, class_of, good, kinds, lemma_ends_scope, lemma_entry_of, lemma_is_template,
    lemma_last_open, lemma_open_at,
};
#[cfg(verus_only)]
use crate::interp::tags::*;
#[cfg(verus_only)]
use crate::tokenizer::{Tag, Token};
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use crate::tree_errors::Kind;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

pub open spec fn listed_in(b: Builder) -> nat {
    listed(b.nodes, b.formatting)
}

pub open spec fn builder_with(b: Builder, d: Seq<nat>) -> bool {
    tree_with(b.nodes, b.open, b.formatting, b.patches, d)
}

/// The elements of the stack after the place `i` are neither tables nor templates.
pub open spec fn clear_after(b: Builder, i: int) -> bool {
    forall|k: int|
        i < k < b.open.len() ==> !b.nodes.is_html(#[trigger] b.open[k], names(seq!["template", "table"]))
}

/// All that the elements in the first `j` places of the stack hold is less deep than `last`.
pub open spec fn lower(b: Builder, d: Seq<nat>, j: int, last: nat) -> bool {
    forall|k: int| 0 <= k < j ==> top(b.nodes, d, #[trigger] b.open[k]) < d[last as int]
}

/// Where the inner loop is.
pub open spec fn turning(s: Inner, d: Seq<nat>, i: int, j: int, fe: nat, block: nat) -> bool {
    let b = s.b;
    &&& builder_with(b, d)
    &&& 0 <= i < j <= b.open.len()
    &&& b.open[i] == fe
    &&& b.nodes.element(s.last_node) is Some
    &&& lower(b, d, j, s.last_node)
    &&& clear_after(b, i)
    &&& exists|k: int| j <= k < b.open.len() && b.open[k] == block
}

proof fn lemma_top(b: Builder, d: Seq<nat>, k: int)
    requires
        builder_with(b, d),
        0 <= k < b.open.len(),
    ensures
        b.open[k] < b.nodes.at.len(),
        d[b.open[k] as int] <= top(b.nodes, d, b.open[k]),
{
    let x = b.open[k];
    assert(b.nodes.element(x) is Some);
    assert(node_ok(b.nodes, x as int));
    if let Some(Element { content: Some(c), .. }) = b.nodes.element(x) {
        assert(under(b.nodes, d, c as int));
    }
}

proof fn lemma_distinct(b: Builder, d: Seq<nat>, j: int, k: int)
    requires
        builder_with(b, d),
        0 <= j < k < b.open.len(),
    ensures
        b.open[j] != b.open[k],
{
    lemma_top(b, d, j);
}

/// The size of what was not copied.
pub open spec fn net(b: Builder) -> int {
    b.nodes.size - b.selects.copied
}

/// That, and what is in the list, together.
pub open spec fn both(b: Builder) -> int {
    net(b) + listed_in(b)
}

/// There is something copied only with a `selectedcontent` element.
pub open spec fn pays(b: Builder, c: Builder) -> bool {
    &&& b.selects.copied <= c.selects.copied
    &&& paid(b.nodes, b.selects.copied) ==> paid(c.nodes, c.selects.copied)
}

/// Copying keeps the depths.
proof fn lemma_copied(b: Builder, c: Builder, d: Seq<nat>) -> (e: Seq<nat>)
    requires
        builder_with(b, d),
        c == (Builder { nodes: c.nodes, selects: c.selects, ..b }),
        spread(b, c),
    ensures
        builder_with(c, e),
        more_depths(d, e),
        listed_in(c) == listed_in(b),
        net(c) == net(b),
        pays(b, c),
        forall|x: nat| #[trigger] b.nodes.element(x) is Some ==> c.nodes.element(x) == b.nodes.element(x) && x < d.len() && e[x as int] == d[x as int]
            && top(c.nodes, e, x) == top(b.nodes, d, x),
{
    let e = lemma_spreads_with(b.nodes, c.nodes, b.open, b.formatting, b.patches, d);
    assert forall|x: nat| #[trigger] b.nodes.element(x) is Some implies c.nodes.element(x) == b.nodes.element(x) && x < d.len() && e[x as int] == d[x as int]
        && top(c.nodes, e, x) == top(b.nodes, d, x) by {
        assert(node_ok(b.nodes, x as int));
    }
    e
}

/// The inner loop is where it was.
proof fn lemma_turned(s: Inner, c: Builder, d: Seq<nat>, i: int, j: int, fe: nat, block: nat) -> (e: Seq<nat>)
    requires
        turning(s, d, i, j, fe, block),
        c == (Builder { nodes: c.nodes, selects: c.selects, ..s.b }),
        spread(s.b, c),
    ensures
        turning(Inner { b: c, ..s }, e, i, j, fe, block),
        listed_in(c) == listed_in(s.b),
        net(c) == net(s.b),
        pays(s.b, c),
{
    let b = s.b;
    let e = lemma_copied(b, c, d);
    assert forall|k: int| i < k < c.open.len() implies !c.nodes.is_html(#[trigger] c.open[k], names(seq!["template", "table"])) by {
        assert(!b.nodes.is_html(b.open[k], names(seq!["template", "table"])));
        assert(b.nodes.element(b.open[k]) is Some);
    }
    assert forall|k: int| 0 <= k < j implies top(c.nodes, e, #[trigger] c.open[k]) < e[s.last_node as int] by {
        assert(top(b.nodes, d, b.open[k]) < d[s.last_node as int]);
        assert(b.nodes.element(b.open[k]) is Some);
    }
    e
}

/// The element at `j - 1` is not in the list: it leaves the stack.
proof fn lemma_turn_close(s: Inner, d: Seq<nat>, i: int, j: int, fe: nat, block: nat) -> (e: Seq<nat>)
    requires
        turning(s, d, i, j, fe, block),
        s.b.open[j - 1] != fe,
    ensures
        ({
            let c = s.b.close(s.b.open[j - 1]);
            &&& turning(Inner { b: c, ..s }, e, i, j - 1, fe, block)
            &&& both(c) == both(s.b)
            &&& pays(s.b, c)
            &&& listed_in(c) == listed_in(s.b)
            &&& forall|x: int| 0 <= x <= i ==> #[trigger] c.open[x] == s.b.open[x]
        }),
{
    let b = s.b;
    let node = b.open[j - 1];
    lemma_open_at(b.open, b.open.len(), node);
    let p = open_at(b.open, b.open.len(), node)->Some_0;
    if p > j - 1 {
        lemma_distinct(b, d, j - 1, p as int);
    }
    assert(p == j - 1);
    let c = Builder { open: b.open.remove(p as int), ..b };
    let f = |x: int|
        if x < p {
            x
        } else {
            x + 1
        };
    lemma_part_with(b.nodes, b.open, c.open, b.formatting, b.patches, f, d);
    let k = choose|k: int| j <= k < b.open.len() && b.open[k] == block;
    assert(c.open[k - 1] == block);
    assert forall|x: int| i < x < c.open.len() implies !c.nodes.is_html(#[trigger] c.open[x], names(seq!["template", "table"])) by {
        assert(c.open[x] == b.open[f(x)]);
    }
    assert forall|x: int| 0 <= x < j - 1 implies top(c.nodes, d, #[trigger] c.open[x]) < d[s.last_node as int] by {
        assert(c.open[x] == b.open[x]);
    }
    crate::interp::copies::lemma_finish(c, node);
    lemma_finish_spread(c, node);
    lemma_turned(Inner { b: c, ..s }, c.finish(node), d, i, j - 1, fe, block)
}

/// An element at `j - 1` that is in the list, at `k`: a new one takes its place, with its depth, and the
/// last node goes into that.
proof fn lemma_turn_new(s: Inner, d: Seq<nat>, i: int, j: int, fe: nat, block: nat, k: int) -> (r: (Inner, Seq<nat>))
    requires
        turning(s, d, i, j, fe, block),
        i < j - 1,
        0 <= k < s.b.formatting.len(),
        s.b.formatting[k] == Entry::Element(s.b.open[j - 1]),
    ensures
        ({
            let node = s.b.open[j - 1];
            let new = s.b.nodes.at.len();
            let c = create_again(s.b, node);
            &&& r.0.b == Builder {
                formatting: c.formatting.update(k as int, Entry::Element(new)),
                open: c.open.update(j - 1, new),
                ..c
            }.remove_node(s.last_node).insert_node(s.last_node, Location { parent: new, before: None })
            &&& r.0.last_node == new
            &&& r.0.bookmark == match s.bookmark {
                None => Some(new),
                moved => moved,
            }
            &&& !c.broken || s.b.broken
        }),
        turning(r.0, r.1, i, j - 1, fe, block),
        forall|x: int| 0 <= x <= i ==> #[trigger] r.0.b.open[x] == s.b.open[x],
        listed_in(r.0.b) == listed_in(s.b),
        net(r.0.b) == net(s.b) + entry_size(s.b.nodes, s.b.formatting[k]),
        pays(s.b, r.0.b),
{
    let b = s.b;
    let node = b.open[j - 1];
    let new = b.nodes.at.len();
    let last = s.last_node;
    assert(entry_fine(b.nodes, b.formatting[k]));
    let e = b.nodes.element(node)->Some_0;
    assert(e.name != str("template")) by {
        set_template();
        assert(names(seq!["template"])[0] == str("template"));
    }
    let c = create_again(b, node);
    lemma_create_element(b, Namespace::Html, e.name, e.attributes);
    let l = Location { parent: new, before: None };
    let m1 = c.nodes.remove(last);
    let m2 = m1.insert(last, l);
    lemma_remove(c.nodes, last);
    lemma_remove_sized(c.nodes, last);
    assert(c.nodes.element(last) is Some);
    assert(m1.at[last as int].data == c.nodes.at[last as int].data);
    assert(m1.at[new as int].data == c.nodes.at[new as int].data);
    lemma_insert(m1, last, l);
    lemma_insert_sized(m1, last, l);
    let f0 = Builder {
        formatting: c.formatting.update(k, Entry::Element(new)),
        open: c.open.update(j - 1, new),
        ..c
    };
    let f1 = f0.remove_node(last);
    crate::interp::copies::lemma_remove_quiet(f0, last);
    let f = Builder { nodes: m2, ..f1 };
    let g = d.push(d[node as int]);
    assert forall|x: nat| #[trigger] m2.element(x) == c.nodes.element(x) by {
        if x < c.nodes.at.len() {
            assert(m2.at[x as int].data == m1.at[x as int].data);
            assert(m1.at[x as int].data == c.nodes.at[x as int].data);
        }
    }
    // The depths.
    lemma_top(b, d, j - 1);
    assert(top(b.nodes, d, node) < d[last as int]);
    assert forall|x: int| 0 <= x < m2.at.len() implies #[trigger] under(m2, g, x) by {
        assert(m2.at[x].data == m1.at[x].data);
        assert(m1.at[x].data == c.nodes.at[x].data);
        if x == last {
            assert(m2.at[x].parent == Some(new));
        } else {
            assert(m2.at[x].parent == m1.at[x].parent);
            assert(m1.at[x].parent == c.nodes.at[x].parent);
            assert(m2.up(x as nat) == c.nodes.up(x as nat));
            if x < new {
                assert(under(b.nodes, d, x));
                assert(c.nodes.up(x as nat) == b.nodes.up(x as nat));
            }
        }
    }
    // The stack.
    assert forall|x: int| 0 <= x < b.open.len() implies b.nodes.element(#[trigger] b.open[x]) is Some && m2.element(b.open[x]) == b.nodes.element(b.open[x]) && b.open[x] < new && top(m2, g, b.open[x]) == top(b.nodes, d, b.open[x]) by {
        let y = b.open[x];
        assert(b.nodes.element(y) is Some);
        assert(c.nodes.element(y) == b.nodes.element(y));
        assert(node_ok(b.nodes, y as int));
    }
    assert(m2.element(new) == c.nodes.element(new));
    assert(top(m2, g, new) == d[node as int]);
    assert forall|x: int| 0 <= x < f.open.len() implies m2.element(#[trigger] f.open[x]) is Some by {
        if x != j - 1 {
            assert(f.open[x] == b.open[x]);
        }
    }
    assert forall|x: int, y: int| 0 <= x < y < f.open.len() implies top(m2, g, #[trigger] f.open[x]) < g[#[trigger] f.open[y] as int] by {
        assert(top(b.nodes, d, b.open[x]) < d[b.open[y] as int]);
        if x != j - 1 {
            assert(f.open[x] == b.open[x]);
        }
        if y != j - 1 {
            assert(f.open[y] == b.open[y]);
        }
    }
    // The list.
    assert forall|x: nat| entry_fine(b.nodes, Entry::Element(x)) implies #[trigger] m2.element(x) == b.nodes.element(x) by {
        assert(c.nodes.element(x) == b.nodes.element(x));
    }
    lemma_listed_same(b.nodes, m2, b.formatting);
    assert(entry_fine(m2, Entry::Element(new)));
    assert forall|x: int| 0 <= x < f.formatting.len() implies entry_fine(m2, #[trigger] f.formatting[x]) by {
        if x != k {
            assert(entry_fine(m2, b.formatting[x]));
        }
    }
    lemma_listed_update(m2, b.formatting, k, Entry::Element(new));
    assert(size_at(m2.at, new) == new_size(e.name, e.attributes));
    assert(size_at(m2.at, node) == size_at(b.nodes.at, node)) by {
        assert(m2.element(node) == b.nodes.element(node));
    }
    assert forall|x: int| 0 <= x < b.patches.len() implies patch_fine(m2, g, #[trigger] b.patches[x]) by {
        let p = b.patches[x];
        assert(patch_fine(b.nodes, d, p));
        assert(c.nodes.element(p.template) == b.nodes.element(p.template));
        assert(node_ok(b.nodes, p.template as int));
        assert(holder(c.nodes, p.target));
        assert(m2.at[p.target as int].data == m1.at[p.target as int].data);
        assert(m1.at[p.target as int].data == c.nodes.at[p.target as int].data);
    }
    assert(tree_with(m2, f.open, f.formatting, f.patches, g));
    let r = Inner {
        b: f,
        last_node: new,
        bookmark: match s.bookmark {
            None => Some(new),
            moved => moved,
        },
    };
    assert(lower(f, g, j - 1, new)) by {
        assert forall|x: int| 0 <= x < j - 1 implies top(f.nodes, g, #[trigger] f.open[x]) < g[new as int] by {
            assert(top(b.nodes, d, b.open[x]) < d[b.open[j - 1] as int]);
            assert(f.open[x] == b.open[x]);
        }
    }
    assert(clear_after(f, i)) by {
        assert forall|x: int| i < x < f.open.len() implies !f.nodes.is_html(#[trigger] f.open[x], names(seq!["template", "table"])) by {
            assert(!b.nodes.is_html(b.open[x], names(seq!["template", "table"])));
            assert(m2.element(b.open[x]) == b.nodes.element(b.open[x]));
        }
    }
    let q = choose|q: int| j <= q < b.open.len() && b.open[q] == block;
    assert(f.open[q] == block);
    assert(f.open[i] == fe);
    assert(pays(c, f)) by {
        crate::interp::stack::lemma_remove_node(c.nodes, last);
        crate::interp::stack::lemma_insert_node(m1, last, l);
        crate::interp::stack::lemma_moves_trans(c.nodes, m1, m2);
        lemma_paid_moves(c.nodes, m2);
    }
    let z = f1.insert_node(last, l);
    crate::interp::copies::lemma_insert_quiet(f1, last, l);
    lemma_insert_spread(f1, last, l);
    let e = lemma_turned(r, z, g, i, j - 1, fe, block);
    (Inner { b: z, ..r }, e)
}

/// The inner loop: at most three new elements, and one for each entry that it takes out of the list.
proof fn lemma_inner(s: Inner, d: Seq<nat>, i: int, j: nat, counter: nat, fe: nat, block: nat, m: nat) -> (e: Seq<nat>)
    requires
        turning(s, d, i, j as int, fe, block),
        listed_in(s.b) <= m,
    ensures
        ({
            let r = inner_loop(s, j, counter, fe);
            &&& turning(r, e, i, i + 1, fe, block)
            &&& forall|x: int| 0 <= x <= i ==> #[trigger] r.b.open[x] == s.b.open[x]
            &&& listed_in(r.b) <= listed_in(s.b)
            &&& pays(s.b, r.b)
            &&& both(r.b) <= both(s.b) + (if counter < 3 {
                3 - counter
            } else {
                0
            }) * m
        }),
    decreases j,
{
    let b0 = s.b;
    let i2 = (j - 1) as nat;
    let node = b0.open[i2 as int];
    if node == fe {
        if i2 != i {
            lemma_distinct(b0, d, i, i2 as int);
        }
        assert(0 <= (if counter < 3 {
            3 - counter
        } else {
            0
        }) * m) by (nonlinear_arith);
        d
    } else {
        let b = if counter + 1 > 3 {
            b0.forget(node)
        } else {
            b0
        };
        lemma_entry_of(b0.formatting, b0.formatting.len(), node);
        if counter + 1 > 3 {
            if let Some(q) = entry_of(b0.formatting, b0.formatting.len(), node) {
                lemma_listed_remove(b0.nodes, b0.formatting, q as int);
                assert forall|x: int| 0 <= x < b.formatting.len() implies entry_fine(b.nodes, #[trigger] b.formatting[x]) by {
                    assert(b.formatting[x] == b0.formatting[if x < q {
                        x
                    } else {
                        x + 1
                    }]);
                }
            }
        }
        let s1 = Inner { b, ..s };
        assert(turning(s1, d, i, j as int, fe, block)) by {
            assert(b.open == b0.open && b.nodes == b0.nodes);
            assert forall|k: int| i < k < b.open.len() implies !b.nodes.is_html(#[trigger] b.open[k], names(seq!["template", "table"])) by {
                assert(!b0.nodes.is_html(b0.open[k], names(seq!["template", "table"])));
            }
            assert forall|k: int| 0 <= k < j implies top(b.nodes, d, #[trigger] b.open[k]) < d[s.last_node as int] by {
                assert(top(b0.nodes, d, b0.open[k]) < d[s.last_node as int]);
            }
        }
        lemma_entry_of(b.formatting, b.formatting.len(), node);
        let left = if counter < 3 {
            3 - counter
        } else {
            0
        };
        let next = if counter + 1 < 3 {
            3 - (counter + 1)
        } else {
            0
        };
        assert(left * m == next * m + (if counter < 3 {
            m as int
        } else {
            0
        })) by (nonlinear_arith)
            requires
                left == next + (if counter < 3 {
                    1int
                } else {
                    0
                }),
        ;
        match entry_of(b.formatting, b.formatting.len(), node) {
            None => {
                let e = lemma_turn_close(s1, d, i, j as int, fe, block);
                lemma_inner(Inner { b: b.close(node), ..s }, e, i, i2, counter + 1, fe, block, m)
            },
            Some(k) => {
                let (r, g) = lemma_turn_new(s1, d, i, j as int, fe, block, k as int);
                lemma_listed_update(b.nodes, b.formatting, k as int, Entry::Marker);
                lemma_inner(r, g, i, i2, counter + 1, fe, block, m)
            },
        }
    }
}

/// What goes into the template `x` is less deep than `last`, if all that is in its contents is.
proof fn lemma_patch_low(b: Builder, d: Seq<nat>, last: nat, x: nat, before: Option<nat>)
    requires
        builder_with(b, d),
    ensures
        b.nodes.is_html(x, names(seq!["template"])) && top(b.nodes, d, x) < d[last as int] ==> (b.inside_of(x, before) matches Some(l)
            ==> holder(b.nodes, l.parent) && d[l.parent as int] < d[last as int]),
{
    if b.nodes.is_html(x, names(seq!["template"])) {
        lemma_patch_of(b.patches, b.patches.len(), x);
        lemma_holder(b.nodes, x as int);
        if let Some(p) = b.patch(x) {
            let i = choose|i: int| 0 <= i < b.patches.len() && b.patches[i] == p;
            assert(patch_fine(b.nodes, d, b.patches[i]));
        }
    }
}

/// The appropriate place for the last node is less deep than it.
proof fn lemma_place_low(b: Builder, d: Seq<nat>, i: int, last: nat)
    requires
        builder_with(b, d),
        0 < i < b.open.len(),
        lower(b, d, i + 1, last),
        clear_after(b, i),
    ensures
        b.place_for(b.open[i - 1]) matches Some(l) ==> holder(b.nodes, l.parent) && d[l.parent as int]
            < d[last as int],
{
    let set = names(seq!["template", "table"]);
    let target = b.open[i - 1];
    lemma_patch_low(b, d, last, target, None);
    assert forall|k: int| 0 <= k <= i implies #[trigger] b.nodes.element(b.open[k]) is Some && d[b.open[k] as int] < d[last as int] && top(b.nodes, d, b.open[k]) < d[last as int] by {
        lemma_top(b, d, k);
        assert(b.nodes.element(b.open[k]) is Some);
    }
    assert(b.nodes.element(b.open[i - 1]) is Some);
    assert(b.nodes.element(b.open[0]) is Some);
    lemma_holder(b.nodes, target as int);
    lemma_holder(b.nodes, b.open[0] as int);
    lemma_template_table(b.nodes, b.open[0]);
    lemma_last_open(b, b.open.len(), set);
    if let Some(k) = b.last_open(b.open.len(), set) {
        let x = b.open[k as int];
        assert(k <= i);
        assert(b.nodes.element(b.open[k as int]) is Some);
        lemma_holder(b.nodes, x as int);
        assert(under(b.nodes, d, x as int));
        lemma_patch_low(b, d, last, x, None);
        if let Some(p) = b.nodes.parent(x) {
            lemma_holder(b.nodes, p as int);
            assert(d[p as int] < d[x as int]);
            assert(holder(b.nodes, p));
            lemma_patch_low(b, d, last, p, Some(x));
        }
        if k > 0 {
            lemma_patch_low(b, d, last, b.open[k - 1], None);
            assert(b.nodes.element(b.open[k - 1]) is Some);
            lemma_holder(b.nodes, b.open[k - 1] as int);
        }
    }
}


/// `place_last_node`, with the same depths.
proof fn lemma_placed(b: Builder, d: Seq<nat>, i: int, last: nat) -> (e: Seq<nat>)
    requires
        builder_with(b, d),
        0 < i < b.open.len(),
        lower(b, d, i + 1, last),
        clear_after(b, i),
        b.nodes.element(last) is Some,
    ensures
        ({
            let c = place_last_node(b, last, b.open[i - 1]);
            c.broken || {
                &&& builder_with(c, e)
                &&& c.open == b.open
                &&& c.formatting == b.formatting
                &&& net(c) == net(b)
                &&& pays(b, c)
                &&& listed_in(c) == listed_in(b)
                &&& clear_after(c, i)
            }
        }),
{
    lemma_place_low(b, d, i, last);
    if let Some(l) = b.place_for(b.open[i - 1]) {
        let n = b.nodes.remove(last);
        lemma_remove(b.nodes, last);
        lemma_remove_sized(b.nodes, last);
        assert(n.at[last as int].data == b.nodes.at[last as int].data);
        assert(n.at[l.parent as int].data == b.nodes.at[l.parent as int].data);
        lemma_insert(n, last, l);
        lemma_insert_sized(n, last, l);
        assert forall|x: int| 0 <= x < b.nodes.at.len() implies #[trigger] under(n, d, x) && under(n.insert(last, l), d, x) by {
            assert(under(b.nodes, d, x));
            assert(n.at[x].data == b.nodes.at[x].data);
            assert(n.insert(last, l).at[x].data == n.at[x].data);
            if x != last {
                assert(n.at[x].parent == b.nodes.at[x].parent);
                assert(n.insert(last, l).at[x].parent == n.at[x].parent);
            }
        }
        assert forall|x: int| 0 <= x < b.nodes.at.len() implies #[trigger] under(n.insert(last, l), d, x) by {
            assert(under(n, d, x));
        }
        lemma_moved_with(b, n, d);
        assert(same_data(b.nodes, n.insert(last, l))) by {
            assert forall|x: int| 0 <= x < b.nodes.at.len() implies (#[trigger] n.insert(last, l).at[x]).data == b.nodes.at[x].data by {
                assert(n.at[x].data == b.nodes.at[x].data);
            }
        }
        lemma_moved_with(b, n.insert(last, l), d);
        let c = place_last_node(b, last, b.open[i - 1]);
        let b1 = b.remove_node(last);
        crate::interp::copies::lemma_remove_quiet(b, last);
        crate::interp::stack::lemma_remove_node(b.nodes, last);
        lemma_paid_moves(b.nodes, n);
        crate::interp::stack::lemma_insert_node(n, last, l);
        lemma_paid_moves(n, n.insert(last, l));
        crate::interp::copies::lemma_insert_quiet(b1, last, l);
        lemma_insert_spread(b1, last, l);
        let g = Builder { nodes: n.insert(last, l), ..b1 };
        let e = if c == b1 {
            d
        } else {
            lemma_copied(g, c, d)
        };
        assert forall|k: int| i < k < c.open.len() implies !c.nodes.is_html(#[trigger] c.open[k], names(seq!["template", "table"])) by {
            assert(!b.nodes.is_html(b.open[k], names(seq!["template", "table"])));
            assert(b.nodes.element(b.open[k]) is Some);
            assert(n.element(b.open[k]) == b.nodes.element(b.open[k]));
            assert(g.nodes.element(b.open[k]) == b.nodes.element(b.open[k]));
        }
        e
    } else {
        d
    }
}

/// Nodes in other places, for which the same depths do.
pub proof fn lemma_moved_with(b: Builder, m: Nodes, d: Seq<nat>)
    requires
        builder_with(b, d),
        linked(m),
        sized(m),
        same_data(b.nodes, m),
        depths(m, d),
    ensures
        tree_with(m, b.open, b.formatting, b.patches, d),
        listed(m, b.formatting) == listed_in(b),
        forall|x: nat| #[trigger] m.element(x) == b.nodes.element(x),
{
    assert forall|x: nat| #[trigger] m.element(x) == b.nodes.element(x) by {
        if x < m.at.len() {
            assert(m.at[x as int].data == b.nodes.at[x as int].data);
        }
    }
    lemma_listed_same(b.nodes, m, b.formatting);
    assert forall|k: int| 0 <= k < b.open.len() implies m.element(#[trigger] b.open[k]) is Some && top(m, d, b.open[k]) == top(b.nodes, d, b.open[k]) by {
        assert(b.nodes.element(b.open[k]) is Some);
    }
}

/// Depths with room for `new` between `block` and what is under it.
pub open spec fn spaced(d: Seq<nat>, new: int, block: int) -> Seq<nat> {
    Seq::new(
        d.len(),
        |x: int|
            if x == new {
                2 * d[block] + 1
            } else {
                2 * d[x]
            },
    )
}

/// The new element, which has no place yet, takes the children of `block`, and goes under it and right
/// after it in the stack, where it is at `k`.
proof fn lemma_under_block(b: Builder, d: Seq<nat>, k: int, new: nat)
    requires
        builder_with(b, d),
        0 <= k < b.open.len(),
        !b.nodes.is_html(b.open[k], names(seq!["template"])),
        new < b.nodes.at.len(),
        !b.open.contains(new),
        forall|x: int| 0 <= x < b.patches.len() ==> (#[trigger] b.patches[x]).target != new,
        b.nodes.element(new) matches Some(e) && e.content is None,
        b.nodes.at[new as int].parent is None,
        b.nodes.at[new as int].children.len() == 0,
    ensures
        ({
            let block = b.open[k];
            let m = b.nodes.take_children(block, new).insert(new, Location { parent: block, before: None });
            &&& tree_with(m, b.open.insert(k + 1, new), b.formatting, b.patches, spaced(d, new as int, block as int))
            &&& m.size == b.nodes.size
            &&& listed(m, b.formatting) == listed_in(b)
        }),
{
    let n = b.nodes;
    let block = b.open[k];
    let l = Location { parent: block, before: None };
    let m1 = n.take_children(block, new);
    let m = m1.insert(new, l);
    let g = spaced(d, new as int, block as int);
    assert(n.element(block) is Some);
    lemma_holder(n, block as int);
    assert(b.open.contains(block));
    lemma_take_children(n, block, new);
    lemma_take_children_sized(n, block, new);
    assert(m1.at[new as int].data == n.at[new as int].data);
    assert(m1.at[block as int].data == n.at[block as int].data);
    lemma_insert(m1, new, l);
    lemma_insert_sized(m1, new, l);
    assert forall|x: nat| #[trigger] m.element(x) == n.element(x) by {
        if x < n.at.len() {
            assert(m.at[x as int].data == m1.at[x as int].data);
            assert(m1.at[x as int].data == n.at[x as int].data);
        }
    }
    assert(node_ok(n, block as int));
    assert(node_ok(n, new as int));
    assert forall|x: int| 0 <= x < m.at.len() implies #[trigger] under(m, g, x) by {
        assert(under(n, d, x));
        assert(node_ok(n, x));
        assert(m.at[x].data == m1.at[x].data);
        assert(m1.at[x].data == n.at[x].data);
        if x != new {
            assert(m.at[x].parent == m1.at[x].parent);
            assert(m1.at[x].parent == if n.at[x].parent == Some(block) {
                Some(new)
            } else {
                n.at[x].parent
            });
        } else {
            assert(m.at[x].parent == Some(block));
        }
    }
    assert forall|x: int| 0 <= x < b.open.len() implies n.element(#[trigger] b.open[x]) is Some && b.open[x] != new && top(m, g, b.open[x]) == 2 * top(n, d, b.open[x]) by {
        assert(n.element(b.open[x]) is Some);
        assert(node_ok(n, b.open[x] as int));
    }
    assert(top(n, d, block) == d[block as int]);
    let s = b.open.insert(k + 1, new);
    let f = |x: int|
        if x <= k {
            x
        } else {
            x - 1
        };
    assert forall|x: int| 0 <= x < s.len() implies m.element(#[trigger] s[x]) is Some by {
        if x != k + 1 {
            assert(s[x] == b.open[f(x)]);
        }
    }
    assert forall|x: int, y: int| 0 <= x < y < s.len() implies top(m, g, #[trigger] s[x]) < g[#[trigger] s[y] as int] by {
        if x != k + 1 {
            assert(s[x] == b.open[f(x)]);
        }
        if y != k + 1 {
            assert(s[y] == b.open[f(y)]);
        }
        if x != k + 1 && y != k + 1 {
            assert(top(n, d, b.open[f(x)]) < d[b.open[f(y)] as int]);
        } else if x == k + 1 {
            assert(top(n, d, b.open[k]) < d[b.open[f(y)] as int]);
        } else if x < k {
            assert(top(n, d, b.open[x]) < d[b.open[k] as int]);
        }
    }
    assert forall|x: int| 0 <= x < b.patches.len() implies patch_fine(m, g, #[trigger] b.patches[x]) by {
        let p = b.patches[x];
        assert(patch_fine(n, d, p));
        assert(m.element(p.template) == n.element(p.template));
        assert(node_ok(n, p.template as int));
        assert(m.at[p.target as int].data == m1.at[p.target as int].data);
        assert(m1.at[p.target as int].data == n.at[p.target as int].data);
    }
    lemma_listed_same(n, m, b.formatting);
}

/// The new element in the list, in the place of the formatting element.
proof fn lemma_new_entry(c: Builder, fe: nat, new: nat, bookmark: Option<nat>)
    requires
        entries_fine(c.nodes, c.formatting),
        entry_fine(c.nodes, Entry::Element(new)),
        size_at(c.nodes.at, new) == size_at(c.nodes.at, fe),
        entry_of(c.formatting, c.formatting.len(), fe) is Some,
    ensures
        ({
            let i = entry_of(c.formatting, c.formatting.len(), fe)->Some_0;
            let r = match bookmark {
                None => Builder { formatting: c.formatting.update(i as int, Entry::Element(new)), ..c },
                Some(x) => match entry_of(c.formatting, c.formatting.len(), x) {
                    None => c.fail(),
                    Some(k) => Builder {
                        formatting: c.formatting.insert(k as int + 1, Entry::Element(new)),
                        ..c
                    }.forget(fe),
                },
            };
            r.broken || {
                &&& r == Builder { formatting: r.formatting, ..c }
                &&& entries_fine(c.nodes, r.formatting)
                &&& listed(c.nodes, r.formatting) == listed(c.nodes, c.formatting)
            }
        }),
{
    let n = c.nodes;
    let s = c.formatting;
    lemma_entry_of(s, s.len(), fe);
    let i = entry_of(s, s.len(), fe)->Some_0;
    match bookmark {
        None => {
            lemma_listed_update(n, s, i as int, Entry::Element(new));
        },
        Some(x) => {
            lemma_entry_of(s, s.len(), x);
            if let Some(k) = entry_of(s, s.len(), x) {
                let t = s.insert(k as int + 1, Entry::Element(new));
                lemma_listed_insert(n, s, k as int + 1, Entry::Element(new));
                assert forall|q: int| 0 <= q < t.len() implies entry_fine(n, #[trigger] t[q]) by {
                    if q <= k {
                        assert(entry_fine(n, s[q]));
                    } else if q > k + 1 {
                        assert(entry_fine(n, s[q - 1]));
                    }
                }
                lemma_entry_of(t, t.len(), fe);
                assert(t[if i <= k {
                    i as int
                } else {
                    i as int + 1
                }] == Entry::Element(fe));
                let q = entry_of(t, t.len(), fe)->Some_0;
                lemma_listed_remove(n, t, q as int);
                assert forall|y: int| 0 <= y < t.remove(q as int).len() implies entry_fine(n, #[trigger] t.remove(q as int)[y]) by {
                    assert(entry_fine(n, t[if y < q {
                        y
                    } else {
                        y + 1
                    }]));
                }
            }
        },
    }
}

/// A builder that is broken stays so.
proof fn lemma_after_broken(f: Builder, new: nat, fe: nat, block: nat)
    ensures
        f.broken ==> after_block(f, new, fe, block).broken,
{
    step_close(f, fe);
    let h = f.close(fe);
    if let Some(k) = open_at(h.open, h.open.len(), block) {
        let n = h.nodes.take_children(block, new);
        let s = h.nodes.children(block);
        crate::interp::copies::lemma_children_removed(h, block, 0, s.len());
        let w = Builder { open: h.open.insert(k as int + 1, new), nodes: n, ..h.children_removed(block, 0, s.len()) };
        crate::interp::copies::lemma_insert_quiet(w, new, Location { parent: block, before: None });
    }
}

/// `replace_formatting_element`, up to the stack.
pub open spec fn in_list(b: Builder, fe: nat, bookmark: Option<nat>) -> Builder {
    let c = create_again(b, fe);
    match entry_of(c.formatting, c.formatting.len(), fe) {
        None => c.fail(),
        Some(i) => match bookmark {
            None => Builder { formatting: c.formatting.update(i as int, Entry::Element(b.nodes.at.len())), ..c },
            Some(x) => match entry_of(c.formatting, c.formatting.len(), x) {
                None => c.fail(),
                Some(k) => Builder {
                    formatting: c.formatting.insert(k as int + 1, Entry::Element(b.nodes.at.len())),
                    ..c
                }.forget(fe),
            },
        },
    }
}

pub proof fn lemma_replace_broken(b: Builder, fe: nat, block: nat, bookmark: Option<nat>)
    ensures
        replace_formatting_element(b, fe, block, bookmark) == after_block(
            in_list(b, fe, bookmark),
            b.nodes.at.len(),
            fe,
            block,
        ),
        b.broken || in_list(b, fe, bookmark).broken ==> replace_formatting_element(b, fe, block, bookmark).broken,
{
    lemma_after_broken(in_list(b, fe, bookmark), b.nodes.at.len(), fe, block);
}

/// `replace_formatting_element`.
proof fn lemma_replaced(b: Builder, d: Seq<nat>, i: int, fe: nat, block: nat, bookmark: Option<nat>)
    requires
        0 <= i,
        builder_with(b, d),
        clear_after(b, i),
        exists|k: int| i < k < b.open.len() && b.open[k] == block,
    ensures
        ({
            let r = replace_formatting_element(b, fe, block, bookmark);
            r.broken || {
                &&& is_treed(r)
                &&& listed_in(r) == listed_in(b)
                &&& net(r) <= net(b) + listed_in(b)
                &&& pays(b, r)
            }
        }),
{
    let r = replace_formatting_element(b, fe, block, bookmark);
    lemma_replace_broken(b, fe, block, bookmark);
    let new = b.nodes.at.len();
    let q = choose|q: int| i < q < b.open.len() && b.open[q] == block;
    assert(opened(b.nodes, b.open));
    assert(0 <= q < b.open.len());
    assert(!b.nodes.is_html(b.open[q], names(seq!["template", "table"])));
    lemma_template_table(b.nodes, block);
    assert(b.nodes.element(b.open[q]) is Some);
    lemma_entry_of(b.formatting, b.formatting.len(), fe);
    if !r.broken {
        let c = create_again(b, fe);
        assert(b.nodes.element(fe) is Some);
        let e = b.nodes.element(fe)->Some_0;
        lemma_create_element(b, Namespace::Html, e.name, e.attributes);
        assert(entry_of(c.formatting, c.formatting.len(), fe) is Some);
        let i0 = entry_of(b.formatting, b.formatting.len(), fe)->Some_0;
        assert(entry_fine(b.nodes, b.formatting[i0 as int]));
        lemma_listed_update(b.nodes, b.formatting, i0 as int, Entry::Marker);
        assert(e.name != str("template")) by {
            set_template();
            assert(names(seq!["template"])[0] == str("template"));
        }
        // The depths, with one for the new element.
        let g = deeper(d, 1);
        lemma_deeper(d, 1);
        reveal_with_fuel(deeper, 2);
        lemma_with_new(b, c, d, g);
        assert(c.nodes.element(fe) == b.nodes.element(fe));
        lemma_new_entry(c, fe, new, bookmark);
        let i1 = entry_of(c.formatting, c.formatting.len(), fe)->Some_0;
        let f = in_list(b, fe, bookmark);
        assert(r == after_block(f, new, fe, block));
        assert(!f.broken);
        assert(builder_with(f, g));
        assert(f.nodes.element(block) == b.nodes.element(block));
        assert(!f.open.contains(new)) by {
            if f.open.contains(new) {
                let x = choose|x: int| 0 <= x < f.open.len() && f.open[x] == new;
                assert(b.nodes.element(b.open[x]) is Some);
            }
        }
        assert forall|x: int| 0 <= x < f.patches.len() implies (#[trigger] f.patches[x]).target != new by {
            assert(patch_fine(b.nodes, d, b.patches[x]));
        }
        lemma_after_block(f, g, new, fe, block);
    }
}

/// `replace_formatting_element`, from the stack on.
pub open spec fn after_block(f: Builder, new: nat, fe: nat, block: nat) -> Builder {
    let b = f.close(fe);
    match open_at(b.open, b.open.len(), block) {
        None => b.fail(),
        Some(i) => Builder {
            open: b.open.insert(i as int + 1, new),
            nodes: b.nodes.take_children(block, new),
            ..b.children_removed(block, 0, b.nodes.children(block).len())
        }.insert_node(new, Location { parent: block, before: None }),
    }
}

/// The last of its steps, where `block` is at `k`.
proof fn lemma_below(h: Builder, g: Seq<nat>, k: int, new: nat)
    requires
        builder_with(h, g),
        0 <= k < h.open.len(),
        !h.nodes.is_html(h.open[k], names(seq!["template"])),
        new < h.nodes.at.len(),
        !h.open.contains(new),
        forall|x: int| 0 <= x < h.patches.len() ==> (#[trigger] h.patches[x]).target != new,
        h.nodes.element(new) matches Some(e) && e.content is None,
        h.nodes.at[new as int].parent is None,
        h.nodes.at[new as int].children.len() == 0,
    ensures
        ({
            let block = h.open[k];
            let r = Builder {
                open: h.open.insert(k + 1, new),
                nodes: h.nodes.take_children(block, new),
                ..h.children_removed(block, 0, h.nodes.children(block).len())
            }.insert_node(new, Location { parent: block, before: None });
            &&& is_treed(r)
            &&& listed_in(r) == listed_in(h)
            &&& net(r) == net(h)
            &&& pays(h, r)
        }),
{
    let block = h.open[k];
    lemma_under_block(h, g, k, new);
    let l = Location { parent: block, before: None };
    let n = h.nodes.take_children(block, new);
    let v = h.children_removed(block, 0, h.nodes.children(block).len());
    crate::interp::copies::lemma_children_removed(h, block, 0, h.nodes.children(block).len());
    let w = Builder { open: h.open.insert(k + 1, new), nodes: n, ..v };
    let y = Builder { nodes: n.insert(new, l), ..w };
    crate::interp::copies::lemma_insert_quiet(w, new, l);
    lemma_insert_spread(w, new, l);
    crate::interp::stack::lemma_take_children(h.nodes, block, new);
    lemma_paid_moves(h.nodes, n);
    crate::interp::stack::lemma_insert_node(n, new, l);
    lemma_paid_moves(n, n.insert(new, l));
    let r = w.insert_node(new, l);
    let e = lemma_copied(y, r, spaced(g, new as int, block as int));
    reveal(treed);
    assert(tree_with(r.nodes, r.open, r.formatting, r.patches, e));
}

proof fn lemma_after_block(f: Builder, g: Seq<nat>, new: nat, fe: nat, block: nat)
    requires
        builder_with(f, g),
        !f.nodes.is_html(block, names(seq!["template"])),
        new < f.nodes.at.len(),
        !f.open.contains(new),
        forall|x: int| 0 <= x < f.patches.len() ==> (#[trigger] f.patches[x]).target != new,
        f.nodes.element(new) matches Some(e) && e.content is None,
        f.nodes.at[new as int].parent is None,
        f.nodes.at[new as int].children.len() == 0,
        f.nodes.element(fe) matches Some(e) && unlike(e.name),
    ensures
        ({
            let r = after_block(f, new, fe, block);
            r.broken || {
                &&& is_treed(r)
                &&& listed_in(r) == listed_in(f)
                &&& net(r) == net(f)
                &&& pays(f, r)
            }
        }),
{
    let h = f.close(fe);
    assert(h == (Builder { open: h.open, ..f }) && h.open == match open_at(f.open, f.open.len(), fe) {
        Some(p) => f.open.remove(p as int),
        None => f.open,
    }) by {
        let e = f.nodes.element(fe)->Some_0;
        assert(names(seq!["option"]) =~= seq![str("option")]);
        assert(names(seq!["select"]) =~= seq![str("select")]);
        lemma_open_at(f.open, f.open.len(), fe);
        if let Some(p) = open_at(f.open, f.open.len(), fe) {
            crate::interp::copies::lemma_finish_other(Builder { open: f.open.remove(p as int), ..f }, fe);
        }
    }
    let r = after_block(f, new, fe, block);
    lemma_open_at(h.open, h.open.len(), block);
    lemma_open_at(f.open, f.open.len(), fe);
    if !r.broken {
        let gap = match open_at(f.open, f.open.len(), fe) {
            Some(p) => p as int,
            None => f.open.len() as int,
        };
        let w = |x: int|
            if x < gap {
                x
            } else {
                x + 1
            };
        lemma_part_with(f.nodes, f.open, h.open, f.formatting, f.patches, w, g);
        let k = open_at(h.open, h.open.len(), block)->Some_0;
        assert(!h.open.contains(new)) by {
            if h.open.contains(new) {
                let x = choose|x: int| 0 <= x < h.open.len() && h.open[x] == new;
                assert(h.open[x] == f.open[w(x)]);
            }
        }
        lemma_below(h, g, k as int, new);
    }
}

/// One more element at the end, without a place.
proof fn lemma_with_new(b: Builder, c: Builder, d: Seq<nat>, g: Seq<nat>)
    requires
        builder_with(b, d),
        linked(c.nodes),
        sized(c.nodes),
        longer(b.nodes, c.nodes),
        c.nodes.at.len() == b.nodes.at.len() + 1,
        c.nodes.up(b.nodes.at.len()) is None,
        c.open == b.open,
        c.formatting == b.formatting,
        c.patches == b.patches,
        forall|x: nat| holder(b.nodes, x) ==> #[trigger] holder(c.nodes, x),
        g.len() == d.len() + 1,
        forall|x: int| 0 <= x < d.len() ==> #[trigger] g[x] == d[x],
    ensures
        builder_with(c, g),
        listed_in(c) == listed_in(b),
{
    lemma_listed_same(b.nodes, c.nodes, b.formatting);
    assert forall|x: int| 0 <= x < c.nodes.at.len() implies #[trigger] under(c.nodes, g, x) by {
        if x < b.nodes.at.len() {
            assert(under(b.nodes, d, x));
            assert(c.nodes.up(x as nat) == b.nodes.up(x as nat));
        }
    }
    assert forall|x: int| 0 <= x < b.open.len() implies c.nodes.element(#[trigger] b.open[x]) is Some && top(c.nodes, g, b.open[x]) == top(b.nodes, d, b.open[x]) && b.open[x] < d.len() by {
        assert(b.nodes.element(b.open[x]) is Some);
        assert(node_ok(b.nodes, b.open[x] as int));
    }
    assert forall|x: int| 0 <= x < b.patches.len() implies patch_fine(c.nodes, g, #[trigger] b.patches[x]) by {
        let p = b.patches[x];
        assert(patch_fine(b.nodes, d, p));
        assert(c.nodes.element(p.template) == b.nodes.element(p.template));
        assert(node_ok(b.nodes, p.template as int));
        assert(holder(b.nodes, p.target));
    }
}


// The whole algorithm.

/// `c` comes after `b`, and is larger by at most `s`.
pub open spec fn grown_by(b: Builder, c: Builder, s: nat) -> bool {
    c.broken || {
        &&& is_treed(c)
        &&& listed_in(c) <= listed_in(b)
        &&& net(c) <= net(b) + s
        &&& pays(b, c)
    }
}

/// Nothing after the formatting element ends its scope.
proof fn lemma_clear(b: Builder, i: nat, fe: nat)
    requires
        good(b),
        calm(kinds(b)),
        open_at(b.open, b.open.len(), fe) == Some(i),
        b.has_node(fe),
    ensures
        clear_after(b, i as int),
{
    lemma_open_at(b.open, b.open.len(), fe);
    lemma_has_node(b, b.open.len(), fe, i as int);
    assert forall|k: int| i < k < b.open.len() implies !b.nodes.is_html(#[trigger] b.open[k], names(seq!["template", "table"])) by {
        set_template_table();
        assert(!(kinds(b)[k] is Template) && !(kinds(b)[k] is Table));
        assert(kinds(b)[k] == class_of(b.nodes, b.open[k]));
    }
}

/// One round of the outer loop, with a furthest block at `j`.
proof fn lemma_grown_round(b: Builder, i: nat, j: nat, fe: nat)
    requires
        is_treed(b),
        clear_after(b, i as int),
        0 < i < j < b.open.len(),
        b.open[i as int] == fe,
    ensures
        ({
            let block = b.open[j as int];
            let s = inner_loop(Inner { b, last_node: block, bookmark: None }, j, 0, fe);
            let c = place_last_node(s.b, s.last_node, b.open[i - 1]);
            grown_by(b, replace_formatting_element(c, fe, block, s.bookmark), 5 * listed_in(b))
        }),
{
    reveal(treed);
    let block = b.open[j as int];
    let d = choose|d: Seq<nat>| #[trigger] tree_with(b.nodes, b.open, b.formatting, b.patches, d);
    let s0 = Inner { b, last_node: block, bookmark: None };
    assert(b.nodes.element(b.open[j as int]) is Some);
    assert(turning(s0, d, i as int, j as int, fe, block));
    let e = lemma_inner(s0, d, i as int, j, 0, fe, block, listed_in(b));
    let s = inner_loop(s0, j, 0, fe);
    let g = lemma_placed(s.b, e, i as int, s.last_node);
    let c = place_last_node(s.b, s.last_node, b.open[i - 1]);
    lemma_replace_broken(c, fe, block, s.bookmark);
    if !c.broken {
        lemma_replaced(c, g, i as int, fe, block, s.bookmark);
    }
}

proof fn step_any_other_from(b: Builder, tag: Tag, n: nat)
    ensures
        step(b, any_other_end_tag_from(b, tag, n), 0, 0),
    decreases n,
{
    if n > 0 && n <= b.open.len() {
        let c = b.implied_end_tags(seq![tag.name]);
        step_implied(b, seq![tag.name]);
        step_pop_to(c.error_if(c.open.len() != n, Kind::ElementNotClosed), (n - 1) as nat);
        step_any_other_from(b, tag, (n - 1) as nat);
    }
}

pub broadcast proof fn step_any_other_end_tag(b: Builder, tag: Tag)
    ensures
        step(b, #[trigger] any_other_end_tag(b, tag), 0, 0),
{
    step_any_other_from(b, tag, b.open.len());
}

/// The builder after a round with a furthest block at `j`.
spec fn round(c: Builder, i: nat, j: nat, fe: nat) -> Builder {
    let block = c.open[j as int];
    let s = inner_loop(Inner { b: c, last_node: block, bookmark: None }, j, 0, fe);
    replace_formatting_element(place_last_node(s.b, s.last_node, c.open[i - 1]), fe, block, s.bookmark)
}

/// A round that finds a furthest block.
proof fn lemma_with_block(b: Builder, tag: Tag, fe: nat, i: nat, j: nat)
    requires
        good(b),
        calm(kinds(b)),
        is_treed(b),
        b.formatting_named(b.formatting.len(), tag.name) == Some(fe),
        open_at(b.open, b.open.len(), fe) == Some(i),
        b.has_node(fe),
        furthest_block(b.error_if(i + 1 != b.open.len(), Kind::ElementNotClosed), i + 1) == Some(j),
    ensures
        i > 0,
        ({
            let r = round(b.error_if(i + 1 != b.open.len(), Kind::ElementNotClosed), i, j, fe);
            &&& good(r)
            &&& calm(kinds(r))
            &&& !r.broken
            &&& is_treed(r)
            &&& listed_in(r) <= listed_in(b)
            &&& net(r) <= net(b) + 5 * listed_in(b)
            &&& pays(b, r)
        }),
{
    hide(inner_loop);
    hide(place_last_node);
    hide(replace_formatting_element);
    hide(furthest_block);
    hide(open_at);
    hide(Builder::has_node);
    hide(Builder::formatting_named);
    let c = b.error_if(i + 1 != b.open.len(), Kind::ElementNotClosed);
    lemma_formatting_named(b, b.formatting.len(), tag.name);
    lemma_found(b, i, fe);
    lemma_clear(b, i, fe);
    lemma_error(b, c);
    lemma_keeps_good(b, c);
    lemma_furthest_block(c, i + 1);
    lemma_grown_round(c, i, j, fe);
    lemma_kept_round(b, c, i, j, fe, tag);
    lemma_keeps_good(c, round(c, i, j, fe));
}

proof fn lemma_grown_outer(b: Builder, tag: Tag, n: nat)
    requires
        good(b),
        calm(kinds(b)),
        class(tag.name) is Other,
        is_treed(b),
    ensures
        grown_by(b, outer_loop(b, tag, n), 5 * n * listed_in(b)),
    decreases n,
{
    hide(kinds);
    hide(calm);
    hide(good);
    hide(listed);
    hide(furthest_block);
    hide(open_at);
    hide(inner_loop);
    hide(any_other_end_tag);
    hide(Builder::has_node);
    hide(Builder::formatting_named);
    hide(Builder::pop_to);
    hide(Builder::forget);
    hide(replace_formatting_element);
    hide(place_last_node);
    let t = Token::EndTag(tag);
    let m = listed_in(b);
    assert(0 <= 5 * n * m) by (nonlinear_arith);
    if n > 0 {
        if let Some(fe) = b.formatting_named(b.formatting.len(), tag.name) {
            step_forget(b.unexpected(t), fe);
            if let Some(i) = open_at(b.open, b.open.len(), fe) {
                if b.has_node(fe) {
                    let c = b.error_if(i + 1 != b.open.len(), Kind::ElementNotClosed);
                    match furthest_block(c, i + 1) {
                        None => {
                            step_pop_to(c, i);
                            step_forget(c.pop_to(i), fe);
                        },
                        Some(j) => {
                            lemma_with_block(b, tag, fe, i, j);
                            let f = round(c, i, j, fe);
                            assert(outer_loop(b, tag, n) == outer_loop(f, tag, (n - 1) as nat));
                            lemma_grown_outer(f, tag, (n - 1) as nat);
                            assert(5 * (n - 1) * listed_in(f) <= 5 * (n - 1) * m) by (nonlinear_arith)
                                requires
                                    listed_in(f) <= m,
                                    n >= 1,
                            ;
                            assert(5 * n * m == 5 * (n - 1) * m + 5 * m) by (nonlinear_arith);
                        },
                    }
                }
            }
        } else {
            step_any_other_end_tag(b, tag);
        }
    }
}

/// What [`lemma_round`] says, for the outer loop.
proof fn lemma_kept_round(b: Builder, c: Builder, i: nat, j: nat, fe: nat, tag: Tag)
    requires
        good(b),
        calm(kinds(b)),
        c == (Builder { errors: c.errors, ..b }),
        good(c),
        calm(kinds(c)),
        b.formatting_named(b.formatting.len(), tag.name) == Some(fe),
        open_at(b.open, b.open.len(), fe) == Some(i),
        b.has_node(fe),
        furthest_block(c, i + 1) == Some(j),
    ensures
        ({
            let block = c.open[j as int];
            let s = inner_loop(Inner { b: c, last_node: block, bookmark: None }, j, 0, fe);
            let d = place_last_node(s.b, s.last_node, c.open[i - 1]);
            crate::interp::stack::keeps(c, replace_formatting_element(d, fe, block, s.bookmark))
        }),
{
    hide(inner_loop);
    hide(place_last_node);
    hide(replace_formatting_element);
    lemma_formatting_named(b, b.formatting.len(), tag.name);
    lemma_found(b, i, fe);
    lemma_furthest_block(c, i + 1);
    assert(kinds(c) == kinds(b));
    assert(has_entry(c, fe)) by {
        let k = choose|k: int| 0 <= k < b.formatting.len() && #[trigger] b.formatting[k] == Entry::Element(fe);
        assert(c.formatting[k] == Entry::Element(fe));
    }
    lemma_round(c, i, j, fe);
}

/// "Run the adoption agency algorithm for the token": it makes the tree larger by at most 40 times what is
/// in the list.
pub proof fn step_adoption_agency(b: Builder, tag: Tag)
    requires
        good(b),
        calm(kinds(b)),
        class(tag.name) is Other,
    ensures
        step(b, adoption_agency(b, tag), 40 * listed_in(b), 0),
{
    hide(outer_loop);
    step_pop(b);
    crate::interp::adopt::lemma_adoption_agency(b, tag);
    if is_treed(b) {
        lemma_grown_outer(b, tag, 8);
        assert(5 * 8 * listed_in(b) == 40 * listed_in(b));
    }
}

} // verus!
