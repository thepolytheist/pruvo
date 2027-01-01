//! The adoption agency algorithm ([`crate::adoption`]) finds everything that it asks for, and keeps what
//! [`super::stack`] says of the tree builder's memory.

#[cfg(verus_only)]
use crate::adoption::*;
#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::interp::copies::*;
#[cfg(verus_only)]
use crate::interp::stack::*;
#[cfg(verus_only)]
use crate::interp::tags::*;
#[cfg(verus_only)]
use crate::tokenizer::*;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use crate::tree_errors::Kind;
use vstd::prelude::*;

verus! {

/// The node `id` is a special element.
pub open spec fn special_at(b: Builder, id: nat) -> bool {
    b.nodes.element(id) matches Some(e) && special(e)
}

/// An element that is not special is one that the proofs do not tell apart.
proof fn lemma_ordinary(b: Builder, id: nat)
    ensures
        !special_at(b, id) ==> plain(class_of(b.nodes, id)),
{
    if let Some(e) = b.nodes.element(id) {
        lemma_special(e);
    }
}

/// The elements from the place `n` of the stack on are not special.
pub open spec fn ordinary_from(b: Builder, n: int) -> bool {
    forall|j: int| n <= j < b.open.len() ==> !special_at(b, #[trigger] b.open[j])
}

/// A builder with other errors.
pub proof fn lemma_error(b: Builder, c: Builder)
    requires
        good(b),
        calm(kinds(b)),
        c == (Builder { errors: c.errors, ..b }),
    ensures
        keeps(b, c),
        kinds(c) == kinds(b),
{
}

pub proof fn lemma_any_other_from(b: Builder, tag: Tag, n: nat)
    requires
        good(b),
        calm(kinds(b)),
        1 <= n <= b.open.len(),
        ordinary_from(b, n as int),
        !(class(tag.name) is Html),
        !(class(tag.name) is Template),
    ensures
        stays(b, any_other_end_tag_from(b, tag, n)),
        !(class(tag.name) is Cell) ==> keeps(b, any_other_end_tag_from(b, tag, n)),
    decreases n,
{
    let node = b.open[n - 1];
    let set = seq![tag.name];
    let r = any_other_end_tag_from(b, tag, n);
    assert(set.contains(tag.name)) by {
        assert(set[0] == tag.name);
    }
    assert(b.nodes.element(node) is Some);
    let e = b.nodes.element(node)->Some_0;
    assert(set.contains(e.name) ==> e.name == tag.name);
    if b.nodes.is_html(node, set) {
        let k = lemma_implied(b, set);
        let c = b.implied_end_tags(set);
        assert(kinds(b)[n - 1] == class(tag.name));
        if k < n {
            assert(!b.nodes.is_html(b.open[n - 1], set));
        }
        assert(n >= 2);
        let d = c.error_if(c.open.len() != n, Kind::ElementNotClosed);
        lemma_cut(b, c, k);
        assert(kinds(d) == kinds(c));
        lemma_pop_to(d, (n - 1) as nat);
        assert(cut(b, d, k));
        lemma_cut_trans(b, d, d.pop_to((n - 1) as nat), k, n - 1);
        assert forall|j: int| n - 1 <= j < b.open.len() implies !(#[trigger] kinds(b)[j] is Template)
            && (kinds(b)[j] is Cell ==> class(tag.name) is Cell) by {
            if j > n - 1 {
                lemma_ordinary(b, b.open[j]);
            }
        }
        lemma_cut_calm(b, r, n - 1);
    } else if special(e) {
        lemma_error(b, r);
    } else {
        if n == 1 {
            lemma_special(e);
            assert(kinds(b)[0] == class_of(b.nodes, node));
        }
        lemma_any_other_from(b, tag, (n - 1) as nat);
    }
}

/// "Any other end tag".
pub proof fn lemma_any_other_end_tag(b: Builder, tag: Tag)
    requires
        good(b),
        calm(kinds(b)),
        !(class(tag.name) is Html),
        !(class(tag.name) is Template),
    ensures
        stays(b, any_other_end_tag(b, tag)),
        !(class(tag.name) is Cell) ==> keeps(b, any_other_end_tag(b, tag)),
{
    lemma_any_other_from(b, tag, b.open.len());
}

pub proof fn lemma_furthest_block(b: Builder, i: nat)
    requires
        i <= b.open.len(),
    ensures
        furthest_block(b, i) matches Some(j) ==> i <= j < b.open.len() && special_at(b, b.open[j as int])
            && forall|k: int| i <= k < j ==> !special_at(b, #[trigger] b.open[k]),
        furthest_block(b, i) is None ==> ordinary_from(b, i as int),
    decreases b.open.len() - i,
{
    if i < b.open.len() && !special_at(b, b.open[i as int]) {
        lemma_furthest_block(b, i + 1);
    }
}

pub proof fn lemma_formatting_named(b: Builder, n: nat, name: Seq<u32>)
    requires
        good(b),
        n <= b.formatting.len(),
    ensures
        b.formatting_named(n, name) matches Some(x) ==> has_entry(b, x) && entry_ok(
            b.nodes,
            Entry::Element(x),
        ),
    decreases n,
{
    if n > 0 {
        if let Entry::Element(x) = b.formatting[n - 1] {
            assert(entry_ok(b.nodes, b.formatting[n - 1]));
            lemma_formatting_named(b, (n - 1) as nat, name);
        }
    }
}

/// `x` is in the list of active formatting elements.
pub open spec fn has_entry(b: Builder, x: nat) -> bool {
    exists|i: int| 0 <= i < b.formatting.len() && #[trigger] b.formatting[i] == Entry::Element(x)
}

proof fn lemma_forget_keeps(b: Builder, id: nat, x: nat)
    requires
        has_entry(b, x),
        id != x,
    ensures
        has_entry(b.forget(id), x),
{
    lemma_entry_of(b.formatting, b.formatting.len(), id);
    if let Some(k) = entry_of(b.formatting, b.formatting.len(), id) {
        let i = choose|i: int|
            0 <= i < b.formatting.len() && #[trigger] b.formatting[i] == Entry::Element(x);
        assert(b.forget(id).formatting[if i < k {
            i
        } else {
            i - 1
        }] == Entry::Element(x));
    }
}

/// What the inner loop needs: the formatting element is at `i` in the stack, and the last node that the
/// loop handled is at `j`, with no special element between them.
pub open spec fn looping(s: Inner, i: int, j: int, fe: nat, block: nat) -> bool {
    let b = s.b;
    &&& good(b)
    &&& calm(kinds(b))
    &&& 0 <= i < j <= b.open.len()
    &&& b.open[i] == fe
    &&& has_entry(b, fe)
    &&& forall|k: int| i < k < j ==> !special_at(b, #[trigger] b.open[k])
    &&& special_at(b, block)
    &&& b.open.contains(block)
    &&& s.bookmark matches Some(x) ==> {
        &&& has_entry(b, x)
        &&& forall|k: int| 0 <= k < j ==> #[trigger] b.open[k] != x
    }
}

/// `special` looks at the namespace and the name only.
proof fn lemma_special_grows(b: Builder, c: Builder, id: nat)
    requires
        kind(c.nodes, id) == kind(b.nodes, id),
    ensures
        special_at(c, id) == special_at(b, id),
{
}

proof fn lemma_close_loop(b: Builder, id: nat, block: nat, i: int)
    requires
        good(b),
        calm(kinds(b)),
        !special_at(b, id),
        special_at(b, block),
        b.open.contains(block),
        0 <= i < b.open.len(),
        b.open[i] == id,
    ensures
        keeps(b, b.close(id)),
        b.close(id).open.contains(block),
        b.close(id).open.len() == b.open.len() - 1,
        forall|k: int| 0 <= k < i ==> #[trigger] b.close(id).open[k] == b.open[k],
        b.close(id).formatting == b.formatting,
        special_at(b.close(id), block),
{
    lemma_ordinary(b, id);
    lemma_close(b, id);
    lemma_open_at(b.open, b.open.len(), id);
    let m = open_at(b.open, b.open.len(), id)->Some_0;
    let k = b.open.index_of(block);
    assert(b.open[k] == block);
    lemma_same_html(b.nodes, b.close(id).nodes, block);
    lemma_special_grows(b, b.close(id), block);
    assert(b.close(id).open[if k < m {
        k
    } else {
        k - 1
    }] == block);
}

/// An element that is not in the scope of the proofs is in the list, and a new one like it takes its
/// place in the stack and in the list.
proof fn lemma_replace(s: Inner, i: int, j: int, fe: nat, block: nat, k: int) -> (r: Inner)
    requires
        looping(s, i, j, fe, block),
        i < j - 1,
        s.b.open[j - 1] != fe,
        0 <= k < s.b.formatting.len(),
        s.b.formatting[k] == Entry::Element(s.b.open[j - 1]),
    ensures
        keeps(s.b, r.b),
        looping(r, i, j - 1, fe, block),
        ({
            let node = s.b.open[j - 1];
            let new = s.b.nodes.at.len();
            let c = create_again(s.b, node);
            let f = Builder {
                formatting: c.formatting.update(k as int, Entry::Element(new)),
                open: c.open.update(j - 1, new),
                ..c
            };
            r == Inner {
                b: f.remove_node(s.last_node).insert_node(s.last_node, Location { parent: new, before: None }),
                last_node: new,
                bookmark: match s.bookmark {
                    None => Some(new),
                    moved => moved,
                },
            }
        }),
{
    let b = s.b;
    let node = b.open[j - 1];
    let new = b.nodes.at.len();
    assert(entry_ok(b.nodes, b.formatting[k]));
    let e = b.nodes.element(node)->Some_0;
    let c = create_again(b, node);
    lemma_create_element(b, Namespace::Html, e.name, e.attributes);
    let f0 = Builder {
        formatting: c.formatting.update(k, Entry::Element(new)),
        open: c.open.update(j - 1, new),
        ..c
    };
    assert(kinds(f0) =~= kinds(b)) by {
        assert forall|q: int| 0 <= q < b.open.len() implies kinds(f0)[q] == kinds(b)[q] by {
            if q != j - 1 {
                assert(kinds(c)[q] == kinds(b)[q]);
            } else {
                assert(kinds(b)[q] == class_of(b.nodes, node));
            }
        }
    }
    assert forall|q: int| 0 <= q < f0.formatting.len() implies entry_ok(
        f0.nodes,
        #[trigger] f0.formatting[q],
    ) by {
        if q != k {
            assert(entry_ok(c.nodes, c.formatting[q]));
        }
    }
    assert(good(f0));
    let l = Location { parent: new, before: None };
    let f1 = f0.remove_node(s.last_node);
    let f = f1.insert_node(s.last_node, l);
    lemma_remove_quiet(f0, s.last_node);
    lemma_insert_quiet(f1, s.last_node, l);
    lemma_quiet_trans(f0, f1, f);
    lemma_quiet(f0, f);
    lemma_grows_trans(b.nodes, f0.nodes, f.nodes);
    assert(open_ok(b.nodes, b.open));
    assert forall|q: int| 0 <= q < b.open.len() implies #[trigger] b.open[q] < new by {
        assert(b.nodes.element(b.open[q]) is Some);
    }
    let r = Inner {
        b: f,
        last_node: new,
        bookmark: match s.bookmark {
            None => Some(new),
            moved => moved,
        },
    };
    assert(has_entry(f, fe)) by {
        let q = choose|q: int|
            0 <= q < b.formatting.len() && #[trigger] b.formatting[q] == Entry::Element(fe);
        assert(f.formatting[q] == Entry::Element(fe));
    }
    assert(f.formatting[k] == Entry::Element(new));
    if let Some(x) = s.bookmark {
        let q = choose|q: int|
            0 <= q < b.formatting.len() && #[trigger] b.formatting[q] == Entry::Element(x);
        assert(f.formatting[q] == Entry::Element(x));
    }
    assert forall|q: int| i < q < j - 1 implies !special_at(f, #[trigger] f.open[q]) by {
        assert(!special_at(b, b.open[q]));
        lemma_same_html(b.nodes, f.nodes, b.open[q]);
        lemma_special_grows(b, f, b.open[q]);
    }
    let q = b.open.index_of(block);
    assert(b.open[q] == block);
    lemma_same_html(b.nodes, f.nodes, block);
    lemma_special_grows(b, f, block);
    assert(!special_at(b, node));
    assert(f.open[q] == block);
    r
}

proof fn lemma_inner_loop(s: Inner, i: int, j: nat, counter: nat, fe: nat, block: nat)
    requires
        looping(s, i, j as int, fe, block),
    ensures
        ({
            let r = inner_loop(s, j, counter, fe);
            &&& keeps(s.b, r.b)
            &&& looping(r, i, i + 1, fe, block)
        }),
    decreases j,
{
    let b0 = s.b;
    let i2 = (j - 1) as nat;
    let node = b0.open[i2 as int];
    if node == fe {
    } else {
        let b = if counter + 1 > 3 {
            b0.forget(node)
        } else {
            b0
        };
        lemma_forget(b0, node);
        lemma_forget_keeps(b0, node, fe);
        if let Some(x) = s.bookmark {
            lemma_forget_keeps(b0, node, x);
        }
        assert(kinds(b) == kinds(b0));
        assert(keeps(b0, b));
        let s1 = Inner { b, ..s };
        assert(looping(s1, i, j as int, fe, block)) by {
            assert forall|k: int| i < k < j implies !special_at(b, #[trigger] b.open[k]) by {
                assert(!special_at(b0, b0.open[k]));
            }
        }
        lemma_entry_of(b.formatting, b.formatting.len(), node);
        match entry_of(b.formatting, b.formatting.len(), node) {
            None => {
                lemma_close_loop(b, node, block, i2 as int);
                let c = b.close(node);
                let s2 = Inner { b: c, ..s };
                assert forall|k: int| i < k < i2 implies !special_at(c, #[trigger] c.open[k]) by {
                    assert(!special_at(b, b.open[k]));
                    assert(c.open[k] == b.open[k]);
                    assert(b.nodes.element(b.open[k]) is Some);
                    lemma_same_html(b.nodes, c.nodes, b.open[k]);
                    lemma_special_grows(b, c, b.open[k]);
                }
                assert(has_entry(c, fe));
                assert(looping(s2, i, i2 as int, fe, block));
                lemma_inner_loop(s2, i, i2, counter + 1, fe, block);
                lemma_keeps_trans(b, c, inner_loop(s2, i2, counter + 1, fe).b);
            },
            Some(k) => {
                let r = lemma_replace(s1, i, j as int, fe, block, k as int);
                lemma_inner_loop(r, i, i2, counter + 1, fe, block);
                lemma_keeps_trans(b, r.b, inner_loop(r, i2, counter + 1, fe).b);
            },
        }
        lemma_keeps_trans(b0, b, inner_loop(s, j, counter, fe).b);
    }
}

proof fn lemma_place_last_node(b: Builder, last_node: nat, target: nat)
    requires
        good(b),
        calm(kinds(b)),
    ensures
        ({
            let c = place_last_node(b, last_node, target);
            &&& quiet(b, c)
            &&& keeps(b, c)
        }),
{
    lemma_place_for(b, target);
    let l = b.place_for(target)->Some_0;
    let c = b.remove_node(last_node);
    lemma_remove_quiet(b, last_node);
    lemma_insert_quiet(c, last_node, l);
    lemma_quiet_trans(b, c, c.insert_node(last_node, l));
    lemma_quiet(b, place_last_node(b, last_node, target));
}

/// Puts an element that the proofs do not tell apart into the stack, not right after a `head`.
proof fn lemma_insert_at(s: Seq<Class>, i: int, c: Class)
    requires
        calm(s),
        0 < i <= s.len(),
        !(s[i - 1] is Head),
        plain(c),
    ensures
        calm(s.insert(i, c)),
        templates(s.insert(i, c)) == templates(s),
        heavies(s.insert(i, c)) == heavies(s),
        cell(s) ==> cell(s.insert(i, c)),
{
    let t = s.insert(i, c);
    assert forall|j: int| 0 <= j < t.len() - 1 implies #[trigger] head_then(t, j) by {
        if j < i - 1 {
            assert(head_then(s, j));
        } else if j > i {
            assert(head_then(s, j - 1));
        }
    }
    assert forall|x: int, y: int|
        0 <= y < x < t.len() && (#[trigger] t[x] is Head || t[x] is Frameset) implies !(
    #[trigger] t[y] is Template) by {
        let x2 = if x < i {
            x
        } else {
            x - 1
        };
        let y2 = if y < i {
            y
        } else {
            y - 1
        };
        if y != i {
            assert(t[x] == s[x2] && t[y] == s[y2]);
        }
    }
    lemma_templates_insert(s, i, c);
    if cell(s) {
        let k = choose|k: int| cell_at(s, k);
        assert(cell_at(
            t,
            if k < i {
                k
            } else {
                k + 1
            },
        ));
    }
}

proof fn lemma_templates_insert(s: Seq<Class>, i: int, c: Class)
    requires
        0 <= i <= s.len(),
        !heavy(c),
    ensures
        templates(s.insert(i, c)) == templates(s),
        heavies(s.insert(i, c)) == heavies(s),
    decreases s.len(),
{
    if i == s.len() {
        assert(s.insert(i, c) =~= s.push(c));
        lemma_templates_push(s, c);
    } else {
        lemma_templates_insert(s.drop_last(), i, c);
        assert(s.insert(i, c).drop_last() =~= s.drop_last().insert(i, c));
    }
}

/// `replace_formatting_element`, up to the list.
spec fn in_the_list(b: Builder, fe: nat, bookmark: Option<nat>) -> Builder {
    let new = b.nodes.at.len();
    let b = create_again(b, fe);
    match entry_of(b.formatting, b.formatting.len(), fe) {
        None => b.fail(),
        Some(i) => match bookmark {
            None => Builder { formatting: b.formatting.update(i as int, Entry::Element(new)), ..b },
            Some(x) => match entry_of(b.formatting, b.formatting.len(), x) {
                None => b.fail(),
                Some(k) => Builder {
                    formatting: b.formatting.insert(k as int + 1, Entry::Element(new)),
                    ..b
                }.forget(fe),
            },
        },
    }
}

/// `replace_formatting_element`, from there on.
spec fn in_the_stack(b: Builder, new: nat, fe: nat, block: nat) -> Builder {
    let b = b.close(fe);
    match open_at(b.open, b.open.len(), block) {
        None => b.fail(),
        Some(i) => Builder {
            open: b.open.insert(i as int + 1, new),
            nodes: b.nodes.take_children(block, new),
            ..b.children_removed(block, 0, b.nodes.children(block).len())
        }.insert_node(new, Location { parent: block, before: None }),
    }
}

proof fn lemma_in_the_list(b: Builder, fe: nat, bookmark: Option<nat>)
    requires
        good(b),
        calm(kinds(b)),
        has_entry(b, fe),
        entry_ok(b.nodes, Entry::Element(fe)),
        bookmark matches Some(x) ==> has_entry(b, x),
    ensures
        ({
            let d = in_the_list(b, fe, bookmark);
            &&& keeps(b, d)
            &&& d.open == b.open
            &&& class_of(d.nodes, b.nodes.at.len()) is Other
            &&& d.nodes.element(b.nodes.at.len()) is Some
        }),
{
    let new = b.nodes.at.len();
    let e = b.nodes.element(fe)->Some_0;
    let c = create_again(b, fe);
    lemma_create_element(b, Namespace::Html, e.name, e.attributes);
    assert(keeps(b, c));
    assert(entry_ok(c.nodes, Entry::Element(new)));
    lemma_entry_of(c.formatting, c.formatting.len(), fe);
    let i = entry_of(c.formatting, c.formatting.len(), fe)->Some_0;
    match bookmark {
        None => {
            let d = Builder { formatting: c.formatting.update(i as int, Entry::Element(new)), ..c };
            assert(kinds(d) == kinds(c));
            assert(list_ok(d.nodes, d.formatting));
        },
        Some(x) => {
            lemma_entry_of(c.formatting, c.formatting.len(), x);
            let k = entry_of(c.formatting, c.formatting.len(), x)->Some_0;
            let f = Builder { formatting: c.formatting.insert(k as int + 1, Entry::Element(new)), ..c };
            assert forall|q: int| 0 <= q < f.formatting.len() implies entry_ok(
                f.nodes,
                #[trigger] f.formatting[q],
            ) by {
                if q < k + 1 {
                    assert(entry_ok(c.nodes, c.formatting[q]));
                } else if q > k + 1 {
                    assert(entry_ok(c.nodes, c.formatting[q - 1]));
                }
            }
            assert(kinds(f) == kinds(c));
            assert(good(f));
            lemma_forget(f, fe);
            assert(kinds(f.forget(fe)) == kinds(f));
        },
    }
}

/// Puts the new element, which is `new`, after `block`.
proof fn lemma_open_after(g: Builder, new: nat, block: nat, p: int)
    requires
        good(g),
        calm(kinds(g)),
        0 <= p < g.open.len(),
        !(kinds(g)[p] is Head),
        class_of(g.nodes, new) is Other,
        g.nodes.element(new) is Some,
    ensures
        keeps(
            g,
            Builder {
                open: g.open.insert(p + 1, new),
                nodes: g.nodes.take_children(block, new),
                ..g.children_removed(block, 0, g.nodes.children(block).len())
            }.insert_node(new, Location { parent: block, before: None }),
        ),
{
    let l = Location { parent: block, before: None };
    let m1 = g.nodes.take_children(block, new);
    lemma_take_children(g.nodes, block, new);
    lemma_moves_copies(g.nodes, m1);
    lemma_children_removed(g, block, 0, g.nodes.children(block).len());
    let h = Builder { nodes: m1, ..g.children_removed(block, 0, g.nodes.children(block).len()) };
    lemma_quiet(g, h);
    assert(kind(h.nodes, new) == kind(g.nodes, new));
    lemma_kind_class(g.nodes, h.nodes, new);
    lemma_insert_at(kinds(h), p + 1, Class::Other);
    let r = Builder { open: h.open.insert(p + 1, new), ..h };
    assert(kinds(r) =~= kinds(h).insert(p + 1, Class::Other));
    assert forall|x: int| 0 <= x < r.open.len() implies r.nodes.element(#[trigger] r.open[x]) is Some by {
        if x < p + 1 {
            assert(h.nodes.element(h.open[x]) is Some);
        } else if x > p + 1 {
            assert(h.nodes.element(h.open[x - 1]) is Some);
        }
    }
    assert(good(r));
    lemma_insert_quiet(r, new, l);
    lemma_quiet(r, r.insert_node(new, l));
    lemma_grows_trans(g.nodes, r.nodes, r.insert_node(new, l).nodes);
}

proof fn lemma_in_the_stack(d: Builder, new: nat, fe: nat, block: nat)
    requires
        good(d),
        calm(kinds(d)),
        fe != block,
        class_of(d.nodes, fe) is Other,
        d.open.contains(block),
        !(class_of(d.nodes, block) is Head),
        class_of(d.nodes, new) is Other,
        d.nodes.element(new) is Some,
    ensures
        keeps(d, in_the_stack(d, new, fe, block)),
{
    lemma_close(d, fe);
    let g = d.close(fe);
    lemma_open_at(d.open, d.open.len(), fe);
    let q = d.open.index_of(block);
    assert(d.open[q] == block);
    assert(g.open.contains(block)) by {
        if let Some(m) = open_at(d.open, d.open.len(), fe) {
            assert(g.open[if q < m {
                q
            } else {
                q - 1
            }] == block);
        }
    }
    lemma_open_at(g.open, g.open.len(), block);
    assert(g.open[g.open.index_of(block)] == block);
    let p = open_at(g.open, g.open.len(), block)->Some_0;
    lemma_same_html(d.nodes, g.nodes, block);
    lemma_same_html(d.nodes, g.nodes, new);
    assert(kinds(g)[p as int] == class_of(g.nodes, block));
    lemma_open_after(g, new, block, p as int);
    lemma_keeps_trans(d, g, in_the_stack(d, new, fe, block));
}

proof fn lemma_replace_formatting_element(b: Builder, fe: nat, block: nat, bookmark: Option<nat>)
    requires
        good(b),
        calm(kinds(b)),
        has_entry(b, fe),
        fe != block,
        entry_ok(b.nodes, Entry::Element(fe)),
        b.open.contains(block),
        !(class_of(b.nodes, block) is Head),
        bookmark matches Some(x) ==> has_entry(b, x),
    ensures
        keeps(b, replace_formatting_element(b, fe, block, bookmark)),
{
    let new = b.nodes.at.len();
    lemma_in_the_list(b, fe, bookmark);
    let d = in_the_list(b, fe, bookmark);
    assert(kind(d.nodes, fe) == kind(b.nodes, fe));
    assert(kind(d.nodes, block) == kind(b.nodes, block)) by {
        assert(b.nodes.element(b.open[b.open.index_of(block)]) is Some);
    }
    lemma_kind_class(b.nodes, d.nodes, block);
    lemma_kind_class(b.nodes, d.nodes, fe);
    lemma_in_the_stack(d, new, fe, block);
    let r = replace_formatting_element(b, fe, block, bookmark);
    assert(r == in_the_stack(d, new, fe, block));
    lemma_keeps_trans(b, d, r);
}

/// The element is in scope: nothing after it in the stack ends the scope.
pub proof fn lemma_has_node(b: Builder, n: nat, id: nat, i: int)
    requires
        n <= b.open.len(),
        b.has_node_from(n, id),
        i < n,
        forall|j: int| i < j < n ==> #[trigger] b.open[j] != id,
    ensures
        forall|j: int|
            i < j < n ==> !(#[trigger] kinds(b)[j] is Template) && !(kinds(b)[j] is Cell) && !(
            kinds(b)[j] is Table) && !(kinds(b)[j] is Html),
    decreases n,
{
    if n - 1 > i {
        let e = b.nodes.element(b.open[n - 1])->Some_0;
        lemma_ends_scope(Scope::Default, e);
        lemma_has_node(b, (n - 1) as nat, id, i);
    }
}

/// One round of the outer loop, with a furthest block.
pub proof fn lemma_round(c: Builder, i: nat, j: nat, fe: nat)
    requires
        good(c),
        calm(kinds(c)),
        0 < i < j < c.open.len(),
        c.open[i as int] == fe,
        c.open[j as int] != fe,
        has_entry(c, fe),
        entry_ok(c.nodes, Entry::Element(fe)),
        special_at(c, c.open[j as int]),
        forall|k: int| i + 1 <= k < j ==> !special_at(c, #[trigger] c.open[k]),
        forall|k: int| i < k < c.open.len() ==> !(#[trigger] kinds(c)[k] is Template),
    ensures
        ({
            let block = c.open[j as int];
            let s = inner_loop(Inner { b: c, last_node: block, bookmark: None }, j, 0, fe);
            let d = place_last_node(s.b, s.last_node, c.open[i - 1]);
            keeps(c, replace_formatting_element(d, fe, block, s.bookmark))
        }),
{
    let block = c.open[j as int];
    let s = Inner { b: c, last_node: block, bookmark: None };
    assert(kinds(c)[j as int] == class_of(c.nodes, block));
    assert(!(kinds(c)[j as int] is Head)) by {
        if j < c.open.len() - 1 {
            assert(head_then(kinds(c), j as int));
            assert(!(kinds(c)[j as int + 1] is Template));
        }
    }
    assert(looping(s, i as int, j as int, fe, block));
    lemma_inner_loop(s, i as int, j, 0, fe, block);
    let r = inner_loop(s, j, 0, fe);
    let ancestor = c.open[i - 1];
    lemma_place_last_node(r.b, r.last_node, ancestor);
    let d = place_last_node(r.b, r.last_node, ancestor);
    lemma_keeps_trans(c, r.b, d);
    assert(kind(d.nodes, fe) == kind(c.nodes, fe));
    assert(c.nodes.element(block) is Some);
    assert(kind(d.nodes, block) == kind(c.nodes, block));
    lemma_kind_class(c.nodes, d.nodes, block);
    lemma_replace_formatting_element(d, fe, block, r.bookmark);
    lemma_keeps_trans(c, d, replace_formatting_element(d, fe, block, r.bookmark));
}

/// What a round finds in the stack.
pub proof fn lemma_found(b: Builder, i: nat, fe: nat)
    requires
        good(b),
        calm(kinds(b)),
        open_at(b.open, b.open.len(), fe) == Some(i),
        b.has_node(fe),
        entry_ok(b.nodes, Entry::Element(fe)),
    ensures
        0 < i < b.open.len(),
        b.open[i as int] == fe,
        forall|j: int| i < j < b.open.len() ==> #[trigger] b.open[j] != fe,
        forall|j: int|
            i < j < b.open.len() ==> !(#[trigger] kinds(b)[j] is Template) && !(kinds(b)[j] is Cell),
{
    lemma_open_at(b.open, b.open.len(), fe);
    lemma_has_node(b, b.open.len(), fe, i as int);
    assert(kinds(b)[i as int] == class_of(b.nodes, fe));
}

/// A round without a furthest block.
pub proof fn lemma_no_block(c: Builder, i: nat, fe: nat)
    requires
        good(c),
        calm(kinds(c)),
        0 < i < c.open.len(),
        c.open[i as int] == fe,
        entry_ok(c.nodes, Entry::Element(fe)),
        ordinary_from(c, i as int + 1),
    ensures
        keeps(c, c.pop_to(i).forget(fe)),
{
    let d = c.pop_to(i);
    lemma_pop_to(c, i);
    assert forall|j: int| i <= j < c.open.len() implies plain(#[trigger] kinds(c)[j]) by {
        lemma_ordinary(c, c.open[j]);
    }
    lemma_cut_calm(c, d, i as int);
    lemma_forget(d, fe);
    assert(kinds(d.forget(fe)) == kinds(d));
}

/// "Forget" an entry, after an error or not.
pub proof fn lemma_error_forget(b: Builder, t: Token, id: nat)
    requires
        good(b),
        calm(kinds(b)),
    ensures
        keeps(b, b.unexpected(t).forget(id)),
{
    let u = b.unexpected(t);
    lemma_error(b, u);
    lemma_forget(u, id);
    assert(kinds(u.forget(id)) == kinds(u));
}

pub proof fn lemma_keeps_good(b: Builder, c: Builder)
    requires
        keeps(b, c),
    ensures
        good(c),
        calm(kinds(c)),
{
}

pub proof fn lemma_outer_loop(b: Builder, tag: Tag, n: nat)
    requires
        good(b),
        calm(kinds(b)),
        class(tag.name) is Other,
    ensures
        keeps(b, outer_loop(b, tag, n)),
    decreases n,
{
    hide(kinds);
    hide(heavies);
    hide(stays);
    hide(calm);
    hide(core);
    hide(entry_ok);
    hide(good);
    hide(keeps);
    hide(has_entry);
    hide(special_at);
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
    lemma_formatting_named(b, b.formatting.len(), tag.name);
    let u = b.unexpected(t);
    lemma_error(b, u);
    if n == 0 {
        lemma_keeps_self(b);
    } else if b.formatting_named(b.formatting.len(), tag.name) is None {
        lemma_any_other_end_tag(b, tag);
    } else {
        let fe = b.formatting_named(b.formatting.len(), tag.name)->Some_0;
        if open_at(b.open, b.open.len(), fe) is None {
            lemma_error_forget(b, t, fe);
        } else if b.has_node(fe) {
            let i = open_at(b.open, b.open.len(), fe)->Some_0;
            lemma_found(b, i, fe);
            let c = b.error_if(i + 1 != b.open.len(), Kind::ElementNotClosed);
            lemma_error(b, c);
            lemma_keeps_good(b, c);
            assert(has_entry(c, fe)) by {
                reveal(has_entry);
            }
            lemma_furthest_block(c, i + 1);
            if let Some(j) = furthest_block(c, i + 1) {
                let block = c.open[j as int];
                lemma_round(c, i, j, fe);
                let s = inner_loop(Inner { b: c, last_node: block, bookmark: None }, j, 0, fe);
                let d = place_last_node(s.b, s.last_node, c.open[i - 1]);
                let f = replace_formatting_element(d, fe, block, s.bookmark);
                lemma_keeps_good(c, f);
                lemma_outer_loop(f, tag, (n - 1) as nat);
                lemma_keeps_trans(b, c, f);
                lemma_keeps_trans(b, f, outer_loop(f, tag, (n - 1) as nat));
            } else {
                lemma_no_block(c, i, fe);
                lemma_keeps_trans(b, c, c.pop_to(i).forget(fe));
            }
        }
    }
}

/// "Run the adoption agency algorithm for the token".
pub proof fn lemma_adoption_agency(b: Builder, tag: Tag)
    requires
        good(b),
        calm(kinds(b)),
        class(tag.name) is Other,
    ensures
        keeps(b, adoption_agency(b, tag)),
{
    let set = seq![tag.name];
    if b.open.len() > 0 && b.current_is(set) && entry_of(
        b.formatting,
        b.formatting.len(),
        b.open.last(),
    ) is None {
        let k = b.open.len() - 1;
        let e = b.nodes.element(b.open.last())->Some_0;
        assert(e.name == tag.name);
        assert(kinds(b)[k] is Other);
        lemma_pop(b);
        lemma_cut_calm(b, b.pop(), k);
    } else {
        lemma_outer_loop(b, tag, 8);
    }
}

} // verus!
