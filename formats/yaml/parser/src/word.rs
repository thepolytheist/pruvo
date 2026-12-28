//! The states of a block node: at a word, and after properties on the line of a word.

#[cfg(verus_only)]
use crate::after::*;
#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::block::*;
#[cfg(verus_only)]
use crate::coll::*;
#[cfg(verus_only)]
use crate::entry::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::lines::*;
#[cfg(verus_only)]
use crate::node::*;
#[cfg(verus_only)]
use crate::oneline::*;
#[cfg(verus_only)]
use crate::plain::*;
#[cfg(verus_only)]
use crate::props::*;
#[cfg(verus_only)]
use crate::rest::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use crate::scalars::*;
#[cfg(verus_only)]
use crate::split::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::flow::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::interp::recursion::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

/// What can follow a node with the properties `total` at a word: the end of the node, or the `:` of a key with
/// the properties `own`, which are those on the line of the word.
pub open spec fn node_or_key(t: Seq<u32>, total: Option<Seq<Item>>, own: Seq<Item>, key: K, k: K) -> K {
    both(
        match total {
            Some(po) => flow_end(t, po, k),
            None => no_k(),
        },
        if own.len() == 0 {
            key
        } else {
            with_items(own, key)
        },
    )
}

/// `po` and one more, if it can have it.
pub open spec fn and_prop(po: Option<Seq<Item>>, x: Item) -> Option<Seq<Item>> {
    match po {
        Some(p) => if fits(p, x) {
            Some(p.push(x))
        } else {
            None
        },
        None => None,
    }
}

/// After the properties `own` on the line of a word, of a node with the properties `total` or of a key.
pub open spec fn props_goal(
    n: int,
    c: Ctx,
    t: Seq<u32>,
    j: int,
    total: Option<Seq<Item>>,
    own: Seq<Item>,
    key: K,
    k: K,
) -> Goal {
    or(
        match total {
            Some(po) => after(n, c, t, j, po, k),
            None => none(),
        },
        match next_prop(n + 1, t, j, own) {
            Some((j2, x)) => after_props(false, n + 1, t, j2, own.push(x), key),
            None => after_props(false, n + 1, t, j, own, key),
        },
    )
}

/// The rest of a block node at the word at `q`, after the properties `po`. `col` is the column of `q` if a
/// collection can start there.
pub open spec fn word_goal(
    n: int,
    c: Ctx,
    t: Seq<u32>,
    q: int,
    po: Seq<Item>,
    col: Option<int>,
    k: K,
) -> Goal {
    or(
        rest_at(n, t, q, po, col, k),
        match prop_at(t, q) {
            Some((j, x)) => when(fits(po, x), after(n, c, t, j, po.push(x), k)),
            None => none(),
        },
    )
}

/// [The same], from the first character.
pub open spec fn word_next(
    n: int,
    c: Ctx,
    t: Seq<u32>,
    q: int,
    po: Seq<Item>,
    col: Option<int>,
    k: K,
) -> Goal {
    let w = with_items(po, k);
    let key = key_if(col, t, q, w);
    if t[q] == 0x7C || t[q] == 0x3E {
        match block_scalar_at(n, t, q) {
            Some((j, x)) => w(j, seq![Item::Node(scalar_of(x, false))]),
            None => none(),
        }
    } else if mark(0x2D, t, q) {
        match col {
            Some(w0) => seq_at(w0, t, q, w),
            None => none(),
        }
    } else if mark(0x3F, t, q) || mark(0x3A, t, q) {
        map_if(col, t, q, w)
    } else if t[q] == 0x26 || t[q] == 0x21 {
        match prop_at(t, q) {
            Some((j, x)) => props_goal(n, c, t, j, and_prop(Some(po), x), seq![x], key, k),
            None => none(),
        }
    } else if t[q] == 0x2A {
        match name_end(t, q) {
            Some(j) => node_or_key(
                t,
                if po.len() == 0 {
                    Some(po)
                } else {
                    None
                },
                e(),
                key,
                k,
            )(j, seq![Item::Node(Node::Alias(t.subrange(q + 1, j)))]),
            None => none(),
        }
    } else {
        content_rest(false, n + 1, t, q, node_or_key(t, Some(po), e(), key, k))
    }
}

pub proof fn lemma_content_both(n: int, t: Seq<u32>, q: int, a: K, b: K)
    requires
        0 <= q <= t.len(),
    ensures
        content_rest(false, n, t, q, both(a, b)) == or(
            content_rest(false, n, t, q, a),
            content_rest(false, n, t, q, b),
        ),
        content_rest(false, n, t, q, no_k()) == none(),
{
    run_content_part(false, n, t, q, a);
    run_content_part(false, n, t, q, b);
    run_content_part(false, n, t, q, both(a, b));
    run_both(content_part(false, n), t, q, a, b);
    run_content_part(false, n, t, q, no_k());
    run_none(content_part(false, n), t, q, no_k());
}

proof fn lemma_second(n: int, t: Seq<u32>, q: int)
    ensures
        prop_at(t, q) is Some ==> next_prop(n, t, (prop_at(t, q)->0).0, seq![(prop_at(t, q)->0).1])
            == second_prop(n, t, q, (prop_at(t, q)->0).0),
{
    if prop_at(t, q) is Some {
        let (j, x) = prop_at(t, q)->0;
        if separated(n, t, j) is Some {
            let q2 = separated(n, t, j)->0;
        }
    }
}

pub proof fn lemma_word(
    n: int,
    c: Ctx,
    t: Seq<u32>,
    q: int,
    po: Seq<Item>,
    col: Option<int>,
    k: K,
)
    requires
        solid(t, q),
        n >= -1,
        col_ok(col),
        is_props(po),
    ensures
        word_goal(n, c, t, q, po, col, k) == word_next(n, c, t, q, po, col, k),
{
    let w = with_items(po, k);
    let key = key_if(col, t, q, w);
    if !mark(0x3F, t, q) && !mark(0x3A, t, q) {
        lemma_map_if(col, n + 1, t, q, w);
    }
    if prop_at(t, q) is Some {
        let (j, x) = prop_at(t, q)->0;
        lemma_second(n + 1, t, q);
        if second_prop(n + 1, t, q, j) is Some {
            let x2 = (second_prop(n + 1, t, q, j)->0).1;
            assert(seq![x].push(x2) =~= seq![x, x2]);
        }
        let a = map_if(col, t, q, w);
        let b = when(fits(po, x), after(n, c, t, j, po.push(x), k));
        assert(a == props_start(false, n + 1, t, q, key));
        assert(word_goal(n, c, t, q, po, col, k) == or(a, b));
        or_comm(a, b);
    } else if t[q] == 0x2A {
        if name_end(t, q) is Some {
            let j = name_end(t, q)->0;
            let x = seq![Item::Node(Node::Alias(t.subrange(q + 1, j)))];
            or_comm(key(j, x), comments_k(t, k)(j, x));
        }
    } else {
        lemma_content_both(n + 1, t, q, flow_end(t, po, k), key);
        or_comm(content_rest(false, n + 1, t, q, flow_end(t, po, k)), content_rest(false, n + 1, t, q, key));
    }
}

// --- A node where it can start on a later line ----------------------------------------------------

/// The rest of a node, from the text that comes next.
pub open spec fn node_next(
    n: int,
    c: Ctx,
    t: Seq<u32>,
    j: int,
    po: Seq<Item>,
    opt: bool,
    compact: bool,
    k: K,
) -> Goal {
    match after_comments(t, j) {
        None => {
            let q = wend(t, j);
            when(
                q > j && solid(t, q),
                word_next(
                    n,
                    c,
                    t,
                    q,
                    po,
                    if compact && q == j + spaces(t, j) {
                        Some(n + 1 + spaces(t, j))
                    } else {
                        None
                    },
                    k,
                ),
            )
        },
        Some(p) => {
            let s = spaces(t, p) as int;
            let q = wend(t, p);
            if solid(t, q) && s > n {
                word_next(
                    n,
                    c,
                    t,
                    q,
                    po,
                    if q == p + s {
                        Some(s)
                    } else {
                        None
                    },
                    k,
                )
            } else if c is BlockOut && mark_at(0x2D, n, t, p) {
                seq_at(n, t, p + n, with_items(po, k))
            } else {
                when(
                    opt || po.len() > 0,
                    k(p, seq![Item::Node(with_props(empty_scalar(), props_of(po)))]),
                )
            }
        },
    }
}

/// A node, or a collection on its line, with no properties read.
proof fn lemma_no_items(k: K, w: int, t: Seq<u32>, x: int)
    ensures
        seq_at(w, t, x, with_items(e(), k)) == seq_at(w, t, x, k),
        map_at(w, t, x, with_items(e(), k)) == map_at(w, t, x, k),
{
    let v = with_items(e(), k);
    let s = nodes_as_sequence();
    let m = nodes_as_mapping();
    assert(props_of(e()) == no_props());
    assert forall|j: int, o: Seq<Item>, y: Item| #[trigger] s(o, y) implies #[trigger] v(j, seq![y]) == k(
        j,
        seq![y],
    ) by {
        let z = y->Node_0;
        assert(y == Item::Node(z));
        lemma_with_items(e(), k, j, z);
        assert(with_props(z, no_props()) == z);
    }
    assert forall|j: int, o: Seq<Item>, y: Item| #[trigger] m(o, y) implies #[trigger] v(j, seq![y]) == k(
        j,
        seq![y],
    ) by {
        let z = y->Node_0;
        assert(y == Item::Node(z));
        lemma_with_items(e(), k, j, z);
        assert(with_props(z, no_props()) == z);
    }
    lemma_wrapped_same(s, v, k);
    lemma_wrapped_same(m, v, k);
}

proof fn lemma_wrapped_same(w: spec_fn(Seq<Item>, Item) -> bool, a: K, b: K)
    requires
        forall|j: int, o: Seq<Item>, y: Item| #[trigger] w(o, y) ==> #[trigger] a(j, seq![y]) == b(j, seq![y]),
    ensures
        wrapped(w, a) == wrapped(w, b),
{
    assert forall|j: int, o: Seq<Item>| wrapped(w, a)(j, o) =~= #[trigger] wrapped(w, b)(j, o) by {}
    assert(wrapped(w, a) =~= wrapped(w, b));
}

proof fn lemma_after_word(n: int, c: Ctx, t: Seq<u32>, j: int, po: Seq<Item>, k: K)
    requires
        node_pos(n, c, t, j, po),
    ensures
        after(n, c, t, j, po, k) == or(
            rest_next(n, c, t, j, po, k),
            match separated(n + 1, t, j) {
                Some(q) => match prop_at(t, q) {
                    Some((j2, x)) => when(fits(po, x), after(n, c, t, j2, po.push(x), k)),
                    None => none(),
                },
                None => none(),
            },
        ),
{
    lemma_props_len(po);
}

pub proof fn lemma_node_next(
    n: int,
    c: Ctx,
    t: Seq<u32>,
    j: int,
    po: Seq<Item>,
    opt: bool,
    compact: bool,
    k: K,
)
    requires
        node_pos(n, c, t, j, po),
        level(n, c is BlockOut, t, k),
        opt || compact ==> po.len() == 0,
        compact ==> !starts_line(t, j) && !solid(t, j),
    ensures
        node_goal(n, c, t, j, po, opt, compact, k) == node_next(n, c, t, j, po, opt, compact, k),
{
    let s = spaces(t, j);
    let w = n + 1 + s;
    let z = j + s;
    let kc = comments_k(t, k);
    lemma_after_word(n, c, t, j, po, k);
    lemma_after_comments(t, j);
    lemma_next_word(n, t, j);
    lemma_separated(n + 1, t, j);
    lemma_cend(whites(), t, j);
    lemma_spaces(t, j);
    lemma_wend_from(t, j, z);
    if compact {
        assert(po =~= e());
        lemma_no_items(k, w, t, z);
        if !solid(t, z) {
            lemma_map_at(w, n + 1, t, z, k);
        } else {
            assert(wend(t, z) == z);
            lemma_line_solid(t, j);
        }
    }
    if opt {
        assert(po =~= e());
        assert(with_props(empty_scalar(), props_of(po)) == empty_scalar());
    }
    match after_comments(t, j) {
        None => {
            let q = wend(t, j);
            if q > j && solid(t, q) {
                let col = if compact && q == z {
                    Some(w)
                } else {
                    None
                };
                lemma_word(n, c, t, q, po, col, k);
                if col is Some {
                    lemma_word_compact(n, c, t, q, po, w, k);
                }
            } else if compact && solid(t, z) {
                assert(q == z && s == 0 && z == j);
            }
        },
        Some(p) => {
            let s = spaces(t, p) as int;
            let q = wend(t, p);
            lemma_spaces(t, p);
            lemma_cend(whites(), t, p);
            lemma_wend_from(t, p, p + s);
            if solid(t, q) && s > n {
                lemma_word(
                    n,
                    c,
                    t,
                    q,
                    po,
                    if q == p + s {
                        Some(s)
                    } else {
                        None
                    },
                    k,
                );
                assert(kc(j, seq![empty_item()]) == none());
            } else if c is BlockOut && mark_at(0x2D, n, t, p) {
                lemma_mark_text(0x2D, n, t, p);
                assert(kc(j, seq![empty_item()]) == none());
            }
        },
    }
}

/// A collection that can start at a word is one more reading.
proof fn lemma_word_compact(n: int, c: Ctx, t: Seq<u32>, q: int, po: Seq<Item>, w: int, k: K)
    requires
        solid(t, q),
        n >= -1,
        w >= 0,
        is_props(po),
    ensures
        word_goal(n, c, t, q, po, Some(w), k) == or(
            word_goal(n, c, t, q, po, None, k),
            or(seq_at(w, t, q, with_items(po, k)), map_at(w, t, q, with_items(po, k))),
        ),
{
    let y = with_items(po, k);
    let m = map_at(w, t, q, y);
    lemma_map_at(w, n + 1, t, q, y);
    let p = match prop_at(t, q) {
        Some((j, x)) => when(fits(po, x), after(n, c, t, j, po.push(x), k)),
        None => none(),
    };
    let a = rest_at(n, t, q, po, None, k);
    let b = rest_at(n, t, q, po, Some(w), k);
    if mark(0x2D, t, q) {
        assert(b == or(a, seq_at(w, t, q, y)));
    } else {
        or_comm(a, m);
        assert(b == or(a, or(seq_at(w, t, q, y), m)));
    }
    let r = or(seq_at(w, t, q, y), m);
    assert(or(or(a, r), p) =~= or(or(a, p), r));
}


// --- After properties on the line of a word -------------------------------------------------------

/// The same as `props_goal`, from the text that comes next.
pub open spec fn props_next(
    n: int,
    c: Ctx,
    t: Seq<u32>,
    j: int,
    total: Option<Seq<Item>>,
    own: Seq<Item>,
    key: K,
    k: K,
) -> Goal {
    let q = wend(t, j);
    let empty = key(j, seq![Item::Node(with_props(empty_scalar(), props_of(own)))]);
    if after_comments(t, j) is Some {
        match total {
            Some(po) => node_goal(n, c, t, j, po, false, false, k),
            None => none(),
        }
    } else if q == j || q >= t.len() {
        empty
    } else if t[q] == 0x7C || t[q] == 0x3E {
        match total {
            Some(po) => match block_scalar_at(n, t, q) {
                Some((z, x)) => with_items(po, k)(z, seq![Item::Node(scalar_of(x, false))]),
                None => none(),
            },
            None => none(),
        }
    } else if t[q] == 0x26 || t[q] == 0x21 {
        match prop_at(t, q) {
            Some((j2, x)) => when(
                fits(own, x),
                props_goal(n, c, t, j2, and_prop(total, x), own.push(x), key, k),
            ),
            None => none(),
        }
    } else if node_start(false, t, q) {
        content_rest(false, n + 1, t, q, node_or_key(t, total, own, key, k))
    } else {
        empty
    }
}

/// The properties of a node, those on the line of the word and perhaps some before it.
pub open spec fn props_ok(total: Option<Seq<Item>>, own: Seq<Item>) -> bool {
    &&& is_props(own)
    &&& own.len() > 0
    &&& total is Some ==> is_props(total->0) && total->0.len() > 0 && forall|x: Item| #[trigger]
        fits(total->0, x) ==> fits(own, x)
}

/// A key at `q` in the column `col`, given that what follows is `k`.
pub proof fn lemma_key_if(col: Option<int>, t: Seq<u32>, q: int, k: K, j: int, o: Seq<Item>)
    ensures
        !(wend(t, j) < t.len() && t[wend(t, j)] == 0x3A) ==> key_if(col, t, q, k)(j, o) == none(),
        !one_line(t, q, j) ==> key_if(col, t, q, k)(j, o) == none(),
{
}

/// There is a line break before the next word, so what is before it cannot be in a key with that word.
proof fn lemma_key_breaks(n: int, t: Seq<u32>, j: int)
    requires
        inside(t, j),
        n >= 0,
        after_comments(t, j) is Some,
    ensures
        separated(n, t, j) is Some && separated(n, t, j)->0 < t.len() ==> {
            let b = before_break(t, j);
            j <= b < separated(n, t, j)->0 && is_b_char(t[b])
        },
        !(wend(t, j) < t.len() && t[wend(t, j)] == 0x3A),
{
    let b = before_break(t, j);
    lemma_cend(whites(), t, j);
    lemma_line_solid(t, j);
    lemma_before_break(t, j);
    lemma_after_comments(t, j);
    let r = rest_of_line(t, j)->0;
    lemma_skip_lines(t, r);
    lemma_cend(whites(), t, after_comments(t, j)->0);
}

proof fn lemma_key_far(
    col: Option<int>,
    n: int,
    t: Seq<u32>,
    q0: int,
    j: int,
    own: Seq<Item>,
    k: K,
)
    requires
        inside(t, j),
        q0 <= j,
        n >= 0,
        after_comments(t, j) is Some,
        is_props(own),
        own.len() > 0,
    ensures
        ({
            let key = key_if(col, t, q0, k);
            match next_prop(n, t, j, own) {
                Some((j2, x)) => after_props(false, n, t, j2, own.push(x), key),
                None => after_props(false, n, t, j, own, key),
            }
        }) == none(),
{
    let key = key_if(col, t, q0, k);
    lemma_key_breaks(n, t, j);
    lemma_separated(n, t, j);
    if separated(n, t, j) is Some && separated(n, t, j)->0 < t.len() {
        let q = separated(n, t, j)->0;
        let b = before_break(t, j);
        assert forall|po: Seq<Item>, r: int| q <= r <= t.len() implies #[trigger] content_rest(
            false,
            n,
            t,
            r,
            with_items(po, key),
        ) == none() by {
            let v = with_items(po, key);
            run_content_part(false, n, t, r, v);
            assert forall|z: int, o: Seq<Item>| r <= z implies #[trigger] v(z, o) == none() by {
                assert(v(z, o) =~= none()) by {
                    assert(!one_line(t, q0, z)) by {
                        assert(q0 <= b < z);
                    }
                }
            }
            run_none(content_part(false, n), t, r, v);
        }
        match next_prop(n, t, j, own) {
            Some((j2, x)) => {
                lemma_prop_at(t, q);
                assert(!one_line(t, q0, j2)) by {
                    assert(q0 <= b < j2);
                }
                lemma_separated(n, t, j2);
            },
            None => {},
        }
    }
}

pub proof fn lemma_props_next(
    n: int,
    c: Ctx,
    t: Seq<u32>,
    j: int,
    total: Option<Seq<Item>>,
    own: Seq<Item>,
    col: Option<int>,
    q0: int,
    w: K,
    k: K,
)
    requires
        node_pos(n, c, t, j, own),
        n >= -1,
        q0 <= j,
        props_ok(total, own),
    ensures
        props_goal(n, c, t, j, total, own, key_if(col, t, q0, w), k) == props_next(
            n,
            c,
            t,
            j,
            total,
            own,
            key_if(col, t, q0, w),
            k,
        ),
{
    let key = key_if(col, t, q0, w);
    let q = wend(t, j);
    lemma_after_comments(t, j);
    lemma_next_word(n, t, j);
    lemma_cend(whites(), t, j);
    lemma_props_len(own);
    if total is Some {
        lemma_after_word(n, c, t, j, total->0, k);
    }
    if after_comments(t, j) is Some {
        lemma_key_far(col, n + 1, t, q0, j, own, w);
    } else if q == j || q >= t.len() {
    } else if t[q] == 0x7C || t[q] == 0x3E {
    } else if t[q] == 0x26 || t[q] == 0x21 {
        lemma_content_both(n + 1, t, q, no_k(), no_k());
    } else if node_start(false, t, q) {
        let b = if own.len() == 0 {
            key
        } else {
            with_items(own, key)
        };
        let a = match total {
            Some(po) => flow_end(t, po, k),
            None => no_k(),
        };
        lemma_content_both(n + 1, t, q, a, b);
    }
}

} // verus!
