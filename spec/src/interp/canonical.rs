//! The checker for the canonical form (`crate::canonical`, decision 0013, point 5): `canonical_x`
//! writes out a `DocumentX`, and its result is `canonical(d)` for every model document `d` the
//! `DocumentX` stands for.
//!
//! The document element is written from its events (`DocumentX::root`), left to right, with a
//! stack of the open elements' names. `walk` is that pass as a spec function, and
//! `lemma_walk_node` shows that it writes the events of a node as `node_out` writes the node. The
//! attributes are sorted as `sort_atts` sorts them, an insertion sort from the last attribute to
//! the first; `lemma_sort_atts` shows that the result is ordered and holds the same attributes.

#[cfg(verus_only)]
use crate::canonical::*;
#[cfg(verus_only)]
use crate::grammar::str;
use crate::interp::docmodel::{DocumentX, MiscX};
#[cfg(verus_only)]
use crate::interp::docmodel::{doc_ok, misc_xv, miscs_xv};
#[cfg(verus_only)]
use crate::interp::namespaces::MEvent;
use crate::interp::namespaces::{AttributeX, MEventX, NameX};
#[cfg(verus_only)]
use crate::interp::namespaces::{att_v, atts_v, mev_v, mevs, name_v, ser_mnode, ser_mnodes};
#[cfg(verus_only)]
use crate::model::{Attribute, Node};
use vstd::prelude::*;

verus! {

// --- The sort -------------------------------------------------------------------------------------

/// The result of the sort is ordered: no attribute's name comes before the name of the one
/// before it.
pub open spec fn atts_sorted(s: Seq<Attribute>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> !cp_lt(qname(s[j].name), qname(s[i].name))
}

/// `cp_lt` is a strict order: irreflexive and transitive, and two names neither of which comes
/// before the other are equal.
pub proof fn lemma_cp_lt(a: Seq<u32>, b: Seq<u32>, c: Seq<u32>)
    ensures
        !cp_lt(a, a),
        cp_lt(a, b) && cp_lt(b, c) ==> cp_lt(a, c),
        !cp_lt(a, b) && !cp_lt(b, a) ==> a == b,
    decreases a.len(),
{
    lemma_cp_lt_irrefl(a);
    if a.len() > 0 && b.len() > 0 && c.len() > 0 {
        lemma_cp_lt(
            a.subrange(1, a.len() as int),
            b.subrange(1, b.len() as int),
            c.subrange(1, c.len() as int),
        );
        if !cp_lt(a, b) && !cp_lt(b, a) {
            assert(a =~= seq![a[0]] + a.subrange(1, a.len() as int));
            assert(b =~= seq![b[0]] + b.subrange(1, b.len() as int));
        }
    } else if a.len() > 0 && b.len() > 0 {
        lemma_cp_lt(
            a.subrange(1, a.len() as int),
            b.subrange(1, b.len() as int),
            Seq::empty(),
        );
        if !cp_lt(a, b) && !cp_lt(b, a) {
            assert(a =~= seq![a[0]] + a.subrange(1, a.len() as int));
            assert(b =~= seq![b[0]] + b.subrange(1, b.len() as int));
        }
    } else if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    }
}

/// No name comes before itself.
proof fn lemma_cp_lt_irrefl(a: Seq<u32>)
    ensures
        !cp_lt(a, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_cp_lt_irrefl(a.subrange(1, a.len() as int));
    }
}

/// Inserting into an ordered list keeps it ordered, and adds `a` to what it holds.
proof fn lemma_insert_att(a: Attribute, s: Seq<Attribute>)
    requires
        atts_sorted(s),
    ensures
        atts_sorted(insert_att(a, s)),
        insert_att(a, s).to_multiset() == s.to_multiset().insert(a),
    decreases s.len(),
{
    let qa = qname(a.name);
    if s.len() == 0 {
        assert(seq![a].to_multiset() =~= s.to_multiset().insert(a)) by {
            s.to_multiset_ensures();
            Seq::<Attribute>::empty().to_multiset_ensures();
            seq![a].to_multiset_ensures();
            assert(seq![a] =~= Seq::<Attribute>::empty().push(a));
            assert(s =~= Seq::<Attribute>::empty());
        };
    } else if cp_lt(qa, qname(s[0].name)) {
        let r = seq![a] + s;
        assert forall|i: int, j: int| 0 <= i < j < r.len() implies !cp_lt(
            qname(r[j].name),
            qname(r[i].name),
        ) by {
            if i == 0 {
                lemma_cp_lt(qname(s[0].name), qname(s[j - 1].name), qa);
                lemma_cp_lt(qa, qname(s[0].name), qname(s[j - 1].name));
                lemma_cp_lt(qname(s[j - 1].name), qa, qname(s[0].name));
                if j - 1 > 0 {
                    assert(!cp_lt(qname(s[j - 1].name), qname(s[0].name)));
                }
                lemma_cp_lt(qname(s[j - 1].name), qname(s[0].name), qa);
            }
        };
        assert(r =~= s.insert(0, a));
        s.to_multiset_ensures();
        lemma_multiset_insert(s, 0, a);
    } else {
        let t = s.subrange(1, s.len() as int);
        assert forall|i: int, j: int| 0 <= i < j < t.len() implies !cp_lt(
            qname(t[j].name),
            qname(t[i].name),
        ) by {
            assert(t[i] == s[i + 1] && t[j] == s[j + 1]);
        };
        lemma_insert_att(a, t);
        let it = insert_att(a, t);
        let r = seq![s[0]] + it;
        assert(insert_att(a, s) == r);
        // Everything in `it` is `a` or in `t`, and so not before `s[0]`.
        assert forall|k: int| 0 <= k < it.len() implies !cp_lt(
            qname(it[k].name),
            qname(s[0].name),
        ) by {
            it.to_multiset_ensures();
            t.to_multiset_ensures();
            assert(it.to_multiset().count(it[k]) > 0);
            if it[k] != a {
                assert(t.to_multiset().count(it[k]) > 0);
                assert(t.contains(it[k]));
                let m = choose|m: int| 0 <= m < t.len() && t[m] == it[k];
                assert(s[m + 1] == it[k]);
            }
        };
        assert forall|i: int, j: int| 0 <= i < j < r.len() implies !cp_lt(
            qname(r[j].name),
            qname(r[i].name),
        ) by {
            if i == 0 {
                assert(r[j] == it[j - 1]);
            } else {
                assert(r[i] == it[i - 1] && r[j] == it[j - 1]);
            }
        };
        assert(s =~= seq![s[0]] + t);
        lemma_multiset_cons(s[0], t);
        lemma_multiset_cons(s[0], it);
        assert(r.to_multiset() =~= s.to_multiset().insert(a));
    }
}

/// The multiset of a list with one more item at the front.
proof fn lemma_multiset_cons(x: Attribute, t: Seq<Attribute>)
    ensures
        (seq![x] + t).to_multiset() == t.to_multiset().insert(x),
{
    lemma_multiset_insert(t, 0, x);
    assert(seq![x] + t =~= t.insert(0, x));
}

/// The multiset of a list with one more item at `p`.
proof fn lemma_multiset_insert(t: Seq<Attribute>, p: int, x: Attribute)
    requires
        0 <= p <= t.len(),
    ensures
        t.insert(p, x).to_multiset() == t.to_multiset().insert(x),
{
    broadcast use vstd::seq_lib::group_seq_properties;
    vstd::seq_lib::lemma_multiset_commutative(
        t.subrange(0, p).push(x),
        t.subrange(p, t.len() as int),
    );
    vstd::seq_lib::lemma_multiset_commutative(t.subrange(0, p), t.subrange(p, t.len() as int));
    assert(t.insert(p, x) =~= t.subrange(0, p).push(x) + t.subrange(p, t.len() as int));
    assert(t =~= t.subrange(0, p) + t.subrange(p, t.len() as int));
    t.subrange(0, p).to_multiset_ensures();
}

/// **The sort is a sort** (decision 0013, point 2): `sort_atts(s)` is ordered by name in code
/// point order and holds the attributes of `s`, each as often as `s` does.
pub proof fn lemma_sort_atts(s: Seq<Attribute>)
    ensures
        atts_sorted(sort_atts(s)),
        sort_atts(s).to_multiset() == s.to_multiset(),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.subrange(1, s.len() as int);
        lemma_sort_atts(t);
        lemma_insert_att(s[0], sort_atts(t));
        assert(s =~= seq![s[0]] + t);
        lemma_multiset_cons(s[0], t);
    } else {
        assert(sort_atts(s).to_multiset() =~= s.to_multiset()) by {
            s.to_multiset_ensures();
            sort_atts(s).to_multiset_ensures();
            assert(s =~= Seq::<Attribute>::empty());
        };
    }
}

/// `insert_att` puts `a` at the first place `p` whose attribute it comes before.
proof fn lemma_insert_att_at(a: Attribute, s: Seq<Attribute>, p: int)
    requires
        0 <= p <= s.len(),
        forall|t: int| 0 <= t < p ==> !cp_lt(qname(a.name), #[trigger] qname(s[t].name)),
        p < s.len() ==> cp_lt(qname(a.name), qname(s[p].name)),
    ensures
        insert_att(a, s) == s.insert(p, a),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s.insert(0, a) =~= seq![a]);
    } else if p == 0 {
        assert(s.insert(0, a) =~= seq![a] + s);
    } else {
        let r = s.subrange(1, s.len() as int);
        assert(!cp_lt(qname(a.name), qname(s[0].name)));
        assert forall|t: int| 0 <= t < p - 1 implies !cp_lt(
            qname(a.name),
            #[trigger] qname(r[t].name),
        ) by {
            assert(r[t] == s[t + 1]);
        };
        lemma_insert_att_at(a, r, p - 1);
        assert(s.insert(p, a) =~= seq![s[0]] + r.insert(p - 1, a));
    }
}

// --- Writing out lists ----------------------------------------------------------------------------

/// Escaping writes a concatenation as the concatenation of its parts.
proof fn lemma_escape_add(x: Seq<u32>, y: Seq<u32>)
    ensures
        escape(x + y) == escape(x) + escape(y),
    decreases x.len(),
{
    if x.len() == 0 {
        assert(x + y =~= y);
        assert(escape(x) + escape(y) =~= escape(y));
    } else {
        lemma_escape_add(x.subrange(1, x.len() as int), y);
        assert((x + y).subrange(1, (x + y).len() as int) =~= x.subrange(1, x.len() as int) + y);
        assert(escape(x + y) =~= escape(x) + escape(y));
    }
}

/// Escaping one more character.
proof fn lemma_escape_push(s: Seq<u32>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        escape(s.subrange(0, i + 1)) == escape(s.subrange(0, i)) + escape_char(s[i]),
{
    lemma_escape_add(s.subrange(0, i), seq![s[i]]);
    assert(s.subrange(0, i + 1) =~= s.subrange(0, i) + seq![s[i]]);
    assert(seq![s[i]].subrange(1, 1) =~= Seq::<u32>::empty());
    reveal_with_fuel(escape, 2);
    assert(escape(seq![s[i]].subrange(1, 1)) == escape(Seq::<u32>::empty()));
    assert(escape(seq![s[i]]) =~= escape_char(s[i]));
}

/// Writing attributes out: a concatenation as the concatenation of its parts.
proof fn lemma_atts_out_add(x: Seq<Attribute>, y: Seq<Attribute>)
    ensures
        atts_out(x + y) == atts_out(x) + atts_out(y),
    decreases x.len(),
{
    if x.len() == 0 {
        assert(x + y =~= y);
        assert(atts_out(x) + atts_out(y) =~= atts_out(y));
    } else {
        lemma_atts_out_add(x.subrange(1, x.len() as int), y);
        assert((x + y).subrange(1, (x + y).len() as int) =~= x.subrange(1, x.len() as int) + y);
        assert(atts_out(x + y) =~= atts_out(x) + atts_out(y));
    }
}

/// Writing out one more attribute.
proof fn lemma_atts_out_push(s: Seq<Attribute>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        atts_out(s.subrange(0, i + 1)) == atts_out(s.subrange(0, i)) + att_out(s[i]),
{
    lemma_atts_out_add(s.subrange(0, i), seq![s[i]]);
    assert(s.subrange(0, i + 1) =~= s.subrange(0, i) + seq![s[i]]);
    assert(seq![s[i]].subrange(1, 1) =~= Seq::<Attribute>::empty());
    reveal_with_fuel(atts_out, 2);
    assert(atts_out(seq![s[i]].subrange(1, 1)) == atts_out(Seq::<Attribute>::empty()));
    assert(atts_out(seq![s[i]]) =~= att_out(s[i]));
}

/// Writing comments and PIs out: a concatenation as the concatenation of its parts.
proof fn lemma_miscs_out_add(x: Seq<crate::model::Misc>, y: Seq<crate::model::Misc>)
    ensures
        miscs_out(x + y) == miscs_out(x) + miscs_out(y),
    decreases x.len(),
{
    if x.len() == 0 {
        assert(x + y =~= y);
        assert(miscs_out(x) + miscs_out(y) =~= miscs_out(y));
    } else {
        lemma_miscs_out_add(x.subrange(1, x.len() as int), y);
        assert((x + y).subrange(1, (x + y).len() as int) =~= x.subrange(1, x.len() as int) + y);
        assert(miscs_out(x + y) =~= miscs_out(x) + miscs_out(y));
    }
}

/// Writing out one more comment or PI.
proof fn lemma_miscs_out_push(s: Seq<crate::model::Misc>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        miscs_out(s.subrange(0, i + 1)) == miscs_out(s.subrange(0, i)) + misc_out(s[i]),
{
    lemma_miscs_out_add(s.subrange(0, i), seq![s[i]]);
    assert(s.subrange(0, i + 1) =~= s.subrange(0, i) + seq![s[i]]);
    assert(seq![s[i]].subrange(1, 1) =~= Seq::<crate::model::Misc>::empty());
    reveal_with_fuel(miscs_out, 2);
    assert(miscs_out(seq![s[i]].subrange(1, 1)) == miscs_out(Seq::<crate::model::Misc>::empty()));
    assert(miscs_out(seq![s[i]]) =~= misc_out(s[i]));
}

// --- The pass over the events ---------------------------------------------------------------------

/// What one event writes, given the names of the open elements `st`: a start tag, an end tag
/// with the name of the innermost open element, escaped text, or a comment or PI as `misc_out`.
pub open spec fn ev_out(e: MEvent, st: Seq<Seq<u32>>) -> Seq<u32> {
    match e {
        MEvent::Start(n, a, d, _) => str("<") + qname(n) + atts_out(sort_atts(a + d)) + str(">"),
        MEvent::End => if st.len() > 0 {
            str("</") + st.last() + str(">")
        } else {
            str("</>")
        },
        MEvent::Text(t) => escape(t),
        MEvent::Misc(m) => misc_out(m),
    }
}

/// The names of the open elements after one event: a start pushes its name, an end pops one.
pub open spec fn ev_step(e: MEvent, st: Seq<Seq<u32>>) -> Seq<Seq<u32>> {
    match e {
        MEvent::Start(n, _, _, _) => st.push(qname(n)),
        MEvent::End => if st.len() > 0 {
            st.drop_last()
        } else {
            st
        },
        _ => st,
    }
}

/// What the events `evs` write, left to right, from the open elements `st`.
pub open spec fn walk(evs: Seq<MEvent>, st: Seq<Seq<u32>>) -> Seq<u32>
    decreases evs.len(),
{
    if evs.len() == 0 {
        Seq::empty()
    } else {
        ev_out(evs[0], st) + walk(evs.drop_first(), ev_step(evs[0], st))
    }
}

/// The pass writes the events of a node, and whatever follows them, as `node_out` writes the
/// node.
pub proof fn lemma_walk_node(n: Node, rest: Seq<MEvent>, st: Seq<Seq<u32>>)
    ensures
        walk(ser_mnode(n) + rest, st) == node_out(n) + walk(rest, st),
    decreases n,
{
    match n {
        Node::Element(e) => {
            let s = MEvent::Start(e.name, e.attributes, e.namespace_attributes, e.in_scope_namespaces);
            let x = ser_mnodes(e.children);
            let end_rest = seq![MEvent::End] + rest;
            let all = ser_mnode(n) + rest;
            assert(all =~= seq![s] + (x + end_rest));
            assert(all[0] == s);
            assert(all.drop_first() =~= x + end_rest);
            let st1 = st.push(qname(e.name));
            assert(ev_step(s, st) == st1);
            lemma_walk_nodes(e.children, end_rest, st1);
            assert(end_rest[0] == MEvent::End);
            assert(end_rest.drop_first() =~= rest);
            assert(st1.drop_last() =~= st);
            assert(st1.last() == qname(e.name));
            assert(walk(end_rest, st1) == end_out(e) + walk(rest, st));
            assert(ev_out(s, st) == start_out(e));
            assert(walk(all, st) == start_out(e) + (nodes_out(e.children) + (end_out(e) + walk(
                rest,
                st,
            ))));
            assert(node_out(n) == start_out(e) + nodes_out(e.children) + end_out(e));
            assert(walk(all, st) =~= node_out(n) + walk(rest, st));
        },
        Node::Text(t) => {
            let all = ser_mnode(n) + rest;
            assert(all[0] == MEvent::Text(t));
            assert(all.drop_first() =~= rest);
        },
        Node::Misc(m) => {
            let all = ser_mnode(n) + rest;
            assert(all[0] == MEvent::Misc(m));
            assert(all.drop_first() =~= rest);
        },
    }
}

/// The pass writes the events of a list of nodes as `nodes_out` writes the list.
pub proof fn lemma_walk_nodes(cs: Seq<Node>, rest: Seq<MEvent>, st: Seq<Seq<u32>>)
    ensures
        walk(ser_mnodes(cs) + rest, st) == nodes_out(cs) + walk(rest, st),
    decreases cs,
{
    if cs.len() == 0 {
        assert(ser_mnodes(cs) + rest =~= rest);
        assert(nodes_out(cs) + walk(rest, st) =~= walk(rest, st));
    } else {
        let tl = cs.drop_first();
        lemma_walk_nodes(tl, rest, st);
        lemma_walk_node(cs[0], ser_mnodes(tl) + rest, st);
        assert(ser_mnodes(cs) + rest =~= ser_mnode(cs[0]) + (ser_mnodes(tl) + rest));
        assert(nodes_out(cs) + walk(rest, st) =~= node_out(cs[0]) + (nodes_out(tl) + walk(
            rest,
            st,
        )));
    }
}

// --- Executable pieces -----------------------------------------------------------------------------

/// Executable: `s` appended to `out`.
fn push_all(out: &mut Vec<u32>, s: &[u32])
    ensures
        final(out)@ == old(out)@ + s@,
{
    let ghost base = out@;
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s@.len(),
            out@ == base + s@.subrange(0, i as int),
        decreases s@.len() - i,
    {
        out.push(s[i]);
        i += 1;
        assert(out@ =~= base + s@.subrange(0, i as int));
    }
    assert(s@.subrange(0, s@.len() as int) =~= s@);
}

/// Executable: `escape_char(c)` appended to `out`, with no temporary vector.
fn escape_char_x(out: &mut Vec<u32>, c: u32)
    ensures
        final(out)@ == old(out)@ + escape_char(c),
{
    let ghost o0 = out@;
    if c == 0x26 {
        out.push(0x26);
        out.push(0x61);
        out.push(0x6D);
        out.push(0x70);
        out.push(0x3B);
        proof {
            reveal_strlit("&amp;");
            assert(out@ =~= o0 + str("&amp;"));
        }
    } else if c == 0x3C {
        out.push(0x26);
        out.push(0x6C);
        out.push(0x74);
        out.push(0x3B);
        proof {
            reveal_strlit("&lt;");
            assert(out@ =~= o0 + str("&lt;"));
        }
    } else if c == 0x3E {
        out.push(0x26);
        out.push(0x67);
        out.push(0x74);
        out.push(0x3B);
        proof {
            reveal_strlit("&gt;");
            assert(out@ =~= o0 + str("&gt;"));
        }
    } else if c == 0x22 {
        out.push(0x26);
        out.push(0x71);
        out.push(0x75);
        out.push(0x6F);
        out.push(0x74);
        out.push(0x3B);
        proof {
            reveal_strlit("&quot;");
            assert(out@ =~= o0 + str("&quot;"));
        }
    } else if c == 0x09 {
        out.push(0x26);
        out.push(0x23);
        out.push(0x39);
        out.push(0x3B);
        proof {
            reveal_strlit("&#9;");
            assert(out@ =~= o0 + str("&#9;"));
        }
    } else if c == 0x0A {
        out.push(0x26);
        out.push(0x23);
        out.push(0x31);
        out.push(0x30);
        out.push(0x3B);
        proof {
            reveal_strlit("&#10;");
            assert(out@ =~= o0 + str("&#10;"));
        }
    } else if c == 0x0D {
        out.push(0x26);
        out.push(0x23);
        out.push(0x31);
        out.push(0x33);
        out.push(0x3B);
        proof {
            reveal_strlit("&#13;");
            assert(out@ =~= o0 + str("&#13;"));
        }
    } else {
        out.push(c);
        assert(out@ =~= o0 + seq![c]);
    }
}

/// Executable: `escape(s)` appended to `out`.
fn escape_x(out: &mut Vec<u32>, s: &[u32])
    ensures
        final(out)@ == old(out)@ + escape(s@),
{
    let ghost base = out@;
    let mut i: usize = 0;
    assert(s@.subrange(0, 0) =~= Seq::<u32>::empty());
    while i < s.len()
        invariant
            i <= s@.len(),
            out@ == base + escape(s@.subrange(0, i as int)),
        decreases s@.len() - i,
    {
        escape_char_x(out, s[i]);
        proof {
            lemma_escape_push(s@, i as int);
        }
        i += 1;
        assert(out@ =~= base + escape(s@.subrange(0, i as int)));
    }
    assert(s@.subrange(0, s@.len() as int) =~= s@);
}

/// Executable: `qname(name_v(n))`.
fn qname_x(n: &NameX) -> (r: Vec<u32>)
    ensures
        r@ == qname(name_v(*n)),
{
    let mut r: Vec<u32> = Vec::new();
    match &n.prefix {
        Some(p) => {
            push_all(&mut r, p.as_slice());
            r.push(0x3A);
            push_all(&mut r, n.local.as_slice());
            assert(r@ =~= p@ + seq![0x3Au32] + n.local@);
        },
        None => {
            push_all(&mut r, n.local.as_slice());
            assert(r@ =~= n.local@);
        },
    }
    r
}

/// Executable: `cp_lt(a, b)`.
fn cp_lt_x(a: &[u32], b: &[u32]) -> (r: bool)
    ensures
        r == cp_lt(a@, b@),
{
    let mut i: usize = 0;
    assert(a@.subrange(0, a@.len() as int) =~= a@);
    assert(b@.subrange(0, b@.len() as int) =~= b@);
    loop
        invariant
            i <= a@.len(),
            i <= b@.len(),
            cp_lt(a@, b@) == cp_lt(
                a@.subrange(i as int, a@.len() as int),
                b@.subrange(i as int, b@.len() as int),
            ),
        decreases a@.len() - i,
    {
        if i == b.len() {
            return false;
        }
        if i == a.len() {
            return true;
        }
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        assert(a@.subrange(i as int, a@.len() as int).subrange(1, a@.len() - i) =~= a@.subrange(
            i + 1,
            a@.len() as int,
        ));
        assert(b@.subrange(i as int, b@.len() as int).subrange(1, b@.len() - i) =~= b@.subrange(
            i + 1,
            b@.len() as int,
        ));
        i += 1;
    }
}

/// The attributes and namespace declarations of a start tag, as the model has them.
pub open spec fn all_atts(a: Seq<AttributeX>, d: Seq<AttributeX>) -> Seq<Attribute> {
    atts_v(a) + atts_v(d)
}

/// The attributes at the places `ix` of `all`.
pub open spec fn at_ix(all: Seq<Attribute>, ix: Seq<usize>) -> Seq<Attribute> {
    ix.map_values(|j: usize| all[j as int])
}

/// Executable: the attribute at place `j` of `a` followed by `d`.
fn att_at<'a>(a: &'a [AttributeX], d: &'a [AttributeX], j: usize) -> (r: &'a AttributeX)
    requires
        j < a@.len() + d@.len(),
    ensures
        att_v(*r) == all_atts(a@, d@)[j as int],
{
    if j < a.len() {
        &a[j]
    } else {
        &d[j - a.len()]
    }
}

/// Executable: the places of the attributes of `a` followed by `d`, in the order `sort_atts`
/// puts them in, with their names as written.
fn sort_x(a: &[AttributeX], d: &[AttributeX]) -> (r: (Vec<usize>, Vec<Vec<u32>>))
    ensures
        at_ix(all_atts(a@, d@), r.0@) == sort_atts(all_atts(a@, d@)),
        forall|t: int| 0 <= t < r.0@.len() ==> (#[trigger] r.0@[t] as int) < a@.len() + d@.len(),
        r.1@.len() == a@.len() + d@.len(),
        forall|j: int|
            0 <= j < r.1@.len() ==> (#[trigger] r.1@[j])@ == qname(all_atts(a@, d@)[j].name),
{
    let ghost all = all_atts(a@, d@);
    let mut names: Vec<Vec<u32>> = Vec::new();
    let mut j: usize = 0;
    while j < a.len()
        invariant
            all == all_atts(a@, d@),
            j <= a@.len(),
            names@.len() == j,
            forall|k: int| 0 <= k < j ==> (#[trigger] names@[k])@ == qname(all[k].name),
        decreases a@.len() - j,
    {
        names.push(qname_x(&a[j].name));
        j += 1;
    }
    let mut j: usize = 0;
    while j < d.len()
        invariant
            all == all_atts(a@, d@),
            j <= d@.len(),
            names@.len() == a@.len() + j,
            forall|k: int| 0 <= k < names@.len() ==> (#[trigger] names@[k])@ == qname(all[k].name),
        decreases d@.len() - j,
    {
        assert(all[a@.len() + j] == att_v(d@[j as int]));
        names.push(qname_x(&d[j].name));
        j += 1;
    }
    let n = names.len();
    let mut ix: Vec<usize> = Vec::new();
    let mut k: usize = n;
    assert(at_ix(all, ix@) =~= sort_atts(all.subrange(n as int, n as int)));
    while k > 0
        invariant
            n == all.len(),
            all == all_atts(a@, d@),
            k <= n,
            names@.len() == n,
            forall|m: int| 0 <= m < n ==> (#[trigger] names@[m])@ == qname(all[m].name),
            ix@.len() == n - k,
            forall|t: int| 0 <= t < ix@.len() ==> (#[trigger] ix@[t] as int) < n,
            at_ix(all, ix@) == sort_atts(all.subrange(k as int, n as int)),
        decreases k,
    {
        k -= 1;
        let ghost cur = at_ix(all, ix@);
        let mut p: usize = 0;
        while p < ix.len() && !cp_lt_x(names[k].as_slice(), names[ix[p]].as_slice())
            invariant
                n == all.len(),
                k < n,
                names@.len() == n,
                forall|m: int| 0 <= m < n ==> (#[trigger] names@[m])@ == qname(all[m].name),
                forall|t: int| 0 <= t < ix@.len() ==> (#[trigger] ix@[t] as int) < n,
                cur == at_ix(all, ix@),
                p <= ix@.len(),
                forall|t: int|
                    0 <= t < p ==> !cp_lt(qname(all[k as int].name), #[trigger] qname(cur[t].name)),
            decreases ix@.len() - p,
        {
            assert(cur[p as int] == all[ix@[p as int] as int]);
            p += 1;
        }
        proof {
            if p < ix@.len() {
                assert(cur[p as int] == all[ix@[p as int] as int]);
            }
            lemma_insert_att_at(all[k as int], cur, p as int);
            let sub = all.subrange(k as int, n as int);
            assert(sub[0] == all[k as int]);
            assert(sub.subrange(1, sub.len() as int) =~= all.subrange(k + 1, n as int));
        }
        ix.insert(p, k);
        assert(at_ix(all, ix@) =~= cur.insert(p as int, all[k as int]));
    }
    assert(all.subrange(0, n as int) =~= all);
    (ix, names)
}

/// Executable: the attributes and namespace declarations of a start tag, sorted and written out,
/// appended to `out`.
fn atts_x(out: &mut Vec<u32>, a: &[AttributeX], d: &[AttributeX])
    ensures
        final(out)@ == old(out)@ + atts_out(sort_atts(all_atts(a@, d@))),
{
    let ghost base = out@;
    let ghost all = all_atts(a@, d@);
    let (ix, names) = sort_x(a, d);
    let ghost sorted = at_ix(all, ix@);
    let mut t: usize = 0;
    assert(sorted.subrange(0, 0) =~= Seq::<Attribute>::empty());
    while t < ix.len()
        invariant
            all == all_atts(a@, d@),
            sorted == at_ix(all, ix@),
            names@.len() == all.len(),
            forall|j: int| 0 <= j < names@.len() ==> (#[trigger] names@[j])@ == qname(all[j].name),
            forall|u: int| 0 <= u < ix@.len() ==> (#[trigger] ix@[u] as int) < all.len(),
            t <= ix@.len(),
            out@ == base + atts_out(sorted.subrange(0, t as int)),
        decreases ix@.len() - t,
    {
        let j = ix[t];
        let x = att_at(a, d, j);
        let ghost o0 = out@;
        out.push(0x20);
        push_all(out, names[j].as_slice());
        out.push(0x3D);
        out.push(0x22);
        escape_x(out, x.value.as_slice());
        out.push(0x22);
        proof {
            reveal_strlit("=\"");
            reveal_strlit("\"");
            assert(sorted[t as int] == all[j as int]);
            assert(out@ =~= o0 + att_out(sorted[t as int]));
            lemma_atts_out_push(sorted, t as int);
        }
        t += 1;
        assert(out@ =~= base + atts_out(sorted.subrange(0, t as int)));
    }
    assert(sorted.subrange(0, ix@.len() as int) =~= sorted);
}

/// Executable: a PI written out, appended to `out`.
fn pi_x(out: &mut Vec<u32>, t: &[u32], d: &[u32])
    ensures
        final(out)@ == old(out)@ + misc_out(crate::model::Misc::ProcessingInstruction { target: t@, data: d@ }),
{
    let ghost o0 = out@;
    out.push(0x3C);
    out.push(0x3F);
    push_all(out, t);
    out.push(0x20);
    push_all(out, d);
    out.push(0x3F);
    out.push(0x3E);
    proof {
        reveal_strlit("<?");
        reveal_strlit("?>");
        assert(out@ =~= o0 + (str("<?") + t@ + seq![0x20u32] + d@ + str("?>")));
    }
}

/// Executable: comments and PIs written out, appended to `out`.
fn miscs_x(out: &mut Vec<u32>, ms: &[MiscX])
    ensures
        final(out)@ == old(out)@ + miscs_out(miscs_xv(ms@)),
{
    let ghost base = out@;
    let ghost v = miscs_xv(ms@);
    let mut i: usize = 0;
    assert(v.subrange(0, 0) =~= Seq::<crate::model::Misc>::empty());
    while i < ms.len()
        invariant
            v == miscs_xv(ms@),
            i <= ms@.len(),
            out@ == base + miscs_out(v.subrange(0, i as int)),
        decreases ms@.len() - i,
    {
        let ghost o0 = out@;
        match &ms[i] {
            MiscX::Comment(_) => {
                assert(out@ =~= o0 + misc_out(v[i as int]));
            },
            MiscX::Pi(t, d) => {
                pi_x(out, t.as_slice(), d.as_slice());
            },
        }
        proof {
            assert(v[i as int] == misc_xv(ms@[i as int]));
            lemma_miscs_out_push(v, i as int);
        }
        i += 1;
        assert(out@ =~= base + miscs_out(v.subrange(0, i as int)));
    }
    assert(v.subrange(0, ms@.len() as int) =~= v);
}

/// The names of the open elements, as the model has them.
pub open spec fn stv(st: Seq<Vec<u32>>) -> Seq<Seq<u32>> {
    st.map_values(|v: Vec<u32>| v@)
}

/// Executable: what the events `evs` write, appended to `out`: `walk` from no open elements.
fn walk_x(out: &mut Vec<u32>, evs: &[MEventX])
    ensures
        final(out)@ == old(out)@ + walk(mevs(evs@), Seq::empty()),
{
    let ghost base = out@;
    let ghost all = mevs(evs@);
    let mut st: Vec<Vec<u32>> = Vec::new();
    let mut i: usize = 0;
    assert(all.subrange(0, all.len() as int) =~= all);
    assert(stv(st@) =~= Seq::<Seq<u32>>::empty());
    while i < evs.len()
        invariant
            all == mevs(evs@),
            i <= evs@.len(),
            base + walk(all, Seq::empty()) == out@ + walk(
                all.subrange(i as int, all.len() as int),
                stv(st@),
            ),
        decreases evs@.len() - i,
    {
        let ghost w = all.subrange(i as int, all.len() as int);
        let ghost s0 = stv(st@);
        let ghost o0 = out@;
        assert(w[0] == mev_v(evs@[i as int]));
        assert(w.drop_first() =~= all.subrange(i + 1, all.len() as int));
        match &evs[i] {
            MEventX::Start(n, a, d, _) => {
                let q = qname_x(n);
                out.push(0x3C);
                push_all(out, q.as_slice());
                atts_x(out, a.as_slice(), d.as_slice());
                out.push(0x3E);
                st.push(q);
                proof {
                    reveal_strlit("<");
                    reveal_strlit(">");
                    assert(out@ =~= o0 + ev_out(w[0], s0));
                    assert(stv(st@) =~= ev_step(w[0], s0));
                }
            },
            MEventX::End => {
                match st.pop() {
                    Some(q) => {
                        out.push(0x3C);
                        out.push(0x2F);
                        push_all(out, q.as_slice());
                        out.push(0x3E);
                        proof {
                            reveal_strlit("</");
                            reveal_strlit(">");
                            assert(out@ =~= o0 + ev_out(w[0], s0));
                            assert(stv(st@) =~= ev_step(w[0], s0));
                        }
                    },
                    None => {
                        out.push(0x3C);
                        out.push(0x2F);
                        out.push(0x3E);
                        proof {
                            reveal_strlit("</>");
                            assert(out@ =~= o0 + ev_out(w[0], s0));
                            assert(stv(st@) =~= ev_step(w[0], s0));
                        }
                    },
                }
            },
            MEventX::Text(t) => {
                escape_x(out, t.as_slice());
            },
            MEventX::Comment(_) => {
                assert(out@ =~= o0 + ev_out(w[0], s0));
            },
            MEventX::Pi(t, d) => {
                pi_x(out, t.as_slice(), d.as_slice());
            },
        }
        i += 1;
        assert(out@ + walk(all.subrange(i as int, all.len() as int), stv(st@)) =~= o0 + walk(
            w,
            s0,
        ));
    }
    assert(all.subrange(evs@.len() as int, all.len() as int) =~= Seq::<MEvent>::empty());
}

/// **The checker** (decision 0013, point 5): the canonical form of every model document that `x`
/// stands for.
pub fn canonical_x(x: &DocumentX) -> (r: Vec<u32>)
    ensures
        forall|d: crate::model::Document| doc_ok(*x, d) ==> r@ == canonical(d),
{
    let mut out: Vec<u32> = Vec::new();
    miscs_x(&mut out, x.misc_before.as_slice());
    let ghost o1 = out@;
    walk_x(&mut out, x.root.as_slice());
    let ghost o2 = out@;
    miscs_x(&mut out, x.misc_after.as_slice());
    proof {
        assert forall|d: crate::model::Document| doc_ok(*x, d) implies out@ == canonical(d) by {
            let n = Node::Element(d.root);
            lemma_walk_node(n, Seq::empty(), Seq::empty());
            assert(ser_mnode(n) + Seq::<MEvent>::empty() =~= ser_mnode(n));
            assert(walk(Seq::<MEvent>::empty(), Seq::empty()) =~= Seq::<u32>::empty());
            assert(o2 =~= o1 + node_out(n));
            assert(out@ =~= canonical(d));
        };
    }
    out
}

} // verus!
