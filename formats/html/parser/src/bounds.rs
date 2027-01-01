//! The bounds on the tree, as [`crate::tree_theorems`] states them: `trees_ok`, `t4a_size` and
//! `t4a_monotone`. They speak of the spec alone, whose proofs are in `pruvo_html_spec::interp::bounded` and
//! `limits`; here they are put in the words of the statements.

#[cfg(verus_only)]
use crate::tree_theorems::*;
#[cfg(verus_only)]
use pruvo_html_spec::document::{Limits, Options, Outcome, Tree, spec_bytes, spec_characters};
#[cfg(verus_only)]
use pruvo_html_spec::input;
#[cfg(verus_only)]
use pruvo_html_spec::interp::bounded::{bytes_tree, characters_tree, tree_within};
#[cfg(verus_only)]
use pruvo_html_spec::interp::grown::tree_with;
#[cfg(verus_only)]
use pruvo_html_spec::interp::limits::lemma_wider;
#[cfg(verus_only)]
use pruvo_html_spec::interp::shape;
#[cfg(verus_only)]
use pruvo_html_spec::interp::sizes::total;
#[cfg(verus_only)]
use pruvo_html_spec::interp::whole::{bytes_total, characters_total};
#[cfg(verus_only)]
use pruvo_html_spec::tree::Nodes;
use vstd::prelude::*;

verus! {

proof fn lemma_nodes_size(t: Tree, n: nat)
    requires
        n <= t.nodes.len(),
    ensures
        nodes_size(t, n) == total(t.nodes.subrange(0, n as int)),
    decreases n,
{
    if n > 0 {
        let s = t.nodes.subrange(0, n as int);
        lemma_nodes_size(t, (n - 1) as nat);
        assert(s.drop_last() =~= t.nodes.subrange(0, n - 1));
        assert(s.last() == t.nodes[n - 1]);
    } else {
        assert(t.nodes.subrange(0, 0) =~= Seq::empty());
    }
}

/// What the spec's proofs say of a tree, in the words of the statements.
proof fn lemma_tree(t: Tree, n: nat, o: Options)
    requires
        tree_within(t, o.limits, TREE_SIZE_C * ((n + 1) * (n + 1))),
    ensures
        tree_ok(t),
        size_ok(t, n, o),
{
    let m = Nodes { at: t.nodes, size: t.size };
    let d = choose|d: Seq<nat>| #[trigger] tree_with(m, Seq::empty(), Seq::empty(), Seq::empty(), d);
    assert forall|i: int|
        #![trigger t.nodes[i]]
        0 <= i < t.nodes.len() implies children_ok(t, i) && parent_ok(t, i) && data_ok(t, i) by {
        assert(shape::node_ok(m, i));
    }
    assert(depths_ok(t, d)) by {
        assert forall|i: int| 0 <= i < t.nodes.len() implies (#[trigger] m.up(i as nat) matches Some(p) ==> p < d.len()
            && d[p as int] < d[i]) by {
            assert(shape::under(m, d, i));
        }
    }
    lemma_nodes_size(t, t.nodes.len());
    assert(t.nodes.subrange(0, t.nodes.len() as int) =~= t.nodes);
}

/// **T4a, bounded trees**, and **a tree is a tree**, as the statements say.
pub proof fn lemma_trees()
    ensures
        t4a_size(),
        trees_ok(),
{
    hide(tree_ok);
    hide(size_ok);
    hide(tree_within);
    assert forall|x: Seq<u32>, o: Options| (#[trigger] spec_characters(x, o) matches Some(Outcome::Tree(_))) implies {
        let t = spec_characters(x, o)->Some_0->Tree_0;
        size_ok(t, x.len(), o) && tree_ok(t)
    } by {
        characters_tree(x, o);
        lemma_tree(spec_characters(x, o)->Some_0->Tree_0, x.len(), o);
    }
    assert forall|x: Seq<u8>, o: Options| (#[trigger] spec_bytes(x, o) matches Some(Outcome::Tree(_))) implies {
        let t = spec_bytes(x, o)->Some_0->Tree_0;
        size_ok(t, x.len(), o) && tree_ok(t)
    } by {
        bytes_tree(x, o);
        lemma_tree(spec_bytes(x, o)->Some_0->Tree_0, x.len(), o);
    }
}

proof fn lemma_characters_wider(x: Seq<u32>, o: Options, l: Limits)
    requires
        o.limits.nesting <= l.nesting,
        o.limits.size <= l.size,
        spec_characters(x, o) matches Some(Outcome::Tree(_)),
    ensures
        spec_characters(x, with_limits(o, l)) == spec_characters(x, o),
{
    hide(pruvo_core::machine::outcome);
    hide(pruvo_html_spec::document::machine);
    hide(pruvo_html_spec::document::document_start);
    hide(pruvo_html_spec::document::fragment_start);
    hide(input::preprocess);
    lemma_wider(input::preprocess(x), o.limits, l, pruvo_html_spec::document::start(o));
}

/// **T4a, limits only stop**, as the statement says.
pub proof fn lemma_monotone()
    ensures
        t4a_monotone(),
{
    hide(spec_characters);
    assert forall|x: Seq<u32>, o: Options, l: Limits|
        o.limits.nesting <= l.nesting && o.limits.size <= l.size && (#[trigger] spec_characters(x, o) matches Some(
            Outcome::Tree(_),
        )) implies #[trigger] spec_characters(x, with_limits(o, l)) == spec_characters(x, o) by {
        lemma_characters_wider(x, o, l);
    }
    assert forall|x: Seq<u8>, o: Options, l: Limits|
        o.limits.nesting <= l.nesting && o.limits.size <= l.size && (#[trigger] spec_bytes(x, o) matches Some(
            Outcome::Tree(_),
        )) implies #[trigger] spec_bytes(x, with_limits(o, l)) == spec_bytes(x, o) by {
        lemma_characters_wider(input::decode(x), o, l);
    }
}

} // verus!
