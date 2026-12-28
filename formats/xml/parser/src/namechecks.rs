//! WFC Parsed Entity and No External Entity References on the references the document element
//! reaches (decision 0018, step 5d; decision 0020; `expansion::entities_parsed`,
//! `entities_att_no_external`): no reference reached names an unparsed entity, and none reached in
//! an attribute value names an external one. The search's marks (`reach::reach_marks`) and the
//! kind flags of the table's entries (`kindflags::kind_flags`) decide both; each result is proven
//! equal to its constraint over the references the document element reaches
//! (`docroots::root_reach`).

#[cfg(verus_only)]
use crate::bind::NONE;
#[cfg(verus_only)]
use crate::docroots::{lemma_bound_entry, lemma_doc_reach, root_reach};
#[cfg(verus_only)]
use crate::gebinds::ge_bound;
#[cfg(verus_only)]
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::rgraph::RGraph;
#[cfg(verus_only)]
use crate::rgraph::{edges_ok, node, path_ctx};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::ge_binds;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::Lang;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refgraph::reach_from;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::RefT;
use vstd::prelude::*;

verus! {

/// No reference the document element reaches, in an attribute value when `att_only`, names an
/// entity the DTD as read `o` binds in `def`.
pub open spec fn none_bound(o: Seq<u32>, ns: Seq<RefT>, def: Lang, att_only: bool) -> bool {
    forall|a: bool, n: Seq<u32>| #[trigger] root_reach(o, ns, a, n) && (a || !att_only) ==> !ge_binds(o, n, def)
}

/// No marked node, in an attribute value when `att_only`, has its entry flagged.
pub open spec fn none_flagged(marks: Seq<bool>, f: Seq<bool>, n: int, att_only: bool) -> bool {
    forall|j: int, b: bool| 0 <= j < n && #[trigger] marks[node(j, b)] && (b || !att_only) ==> !f[j]
}

/// **The flags of the marked nodes decide the constraint** (`none_bound`), when the marks are the
/// search's from the element's references and the flags are the kind's (`kind_flags`).
#[verifier::spinoff_prover]
pub proof fn lemma_none_bound(
    gr: &RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    o: Seq<u32>,
    bs: Seq<int>,
    ns: Seq<RefT>,
    roots: Seq<usize>,
    marks: Seq<bool>,
    f: Seq<bool>,
    def: Lang,
    att_only: bool,
)
    requires
        path_ctx(gr, rts, g, o, bs),
        edges_ok(roots, ns, g),
        marks.len() == 2 * rts.len(),
        forall|v: int| 0 <= v < 2 * rts.len() ==> (#[trigger] marks[v] <==> reach_from(gr.adj@, roots, v)),
        f.len() == rts.len(),
        forall|j: int| 0 <= j < rts.len() ==> #[trigger] f[j] == ge_bound(o, g.gnm@[j], def),
    ensures
        none_flagged(marks, f, rts.len() as int, att_only) == none_bound(o, ns, def, att_only),
{
    if none_flagged(marks, f, rts.len() as int, att_only) {
        assert forall|a: bool, n: Seq<u32>| #[trigger] root_reach(o, ns, a, n) && (a || !att_only) implies !ge_binds(o, n, def) by {
            if ge_binds(o, n, def) {
                crate::gebinds::lemma_ge_bridge(o, bs, n, def);
                let j = lemma_bound_entry(g, o, n);
                lemma_doc_reach(gr, rts, g, o, bs, ns, roots, j, a);
                assert(marks[node(j, a)]);
                assert(f[j]);
            }
        }
    }
    if none_bound(o, ns, def, att_only) {
        assert forall|j: int, b: bool| 0 <= j < rts.len() && #[trigger] marks[node(j, b)] && (b || !att_only) implies !f[j] by {
            if f[j] {
                assert(g.gk@[j] != NONE);
                lemma_doc_reach(gr, rts, g, o, bs, ns, roots, j, b);
                crate::gebinds::lemma_ge_bridge(o, bs, g.gnm@[j], def);
                assert(root_reach(o, ns, b, g.gnm@[j]));
            }
        }
    }
}

/// Whether no marked node, in an attribute value when `att_only`, has its entry flagged: one
/// iteration per entry.
#[allow(unused_variables)]
pub fn none_flagged_x(marks: &[bool], f: &[bool], att_only: bool) -> (res: (bool, Ghost<nat>))
    requires
        marks@.len() == 2 * f@.len(),
    ensures
        res.0 == none_flagged(marks@, f@, f@.len() as int, att_only),
        res.1@ <= f@.len() + 1,
{
    let n = f.len();
    let m = marks.len();
    let mut j: usize = 0;
    while j < n
        invariant
            n == f@.len(),
            m == marks@.len(),
            marks@.len() == 2 * n,
            j <= n,
            none_flagged(marks@, f@, j as int, att_only),
        decreases n - j,
    {
        proof {
            assert(2 * j + 1 < m);
        }
        let hit = f[j] && ((!att_only && marks[2 * j]) || marks[2 * j + 1]);
        proof {
            assert(node(j as int, false) == 2 * j && node(j as int, true) == 2 * j + 1);
        }
        if hit {
            proof {
                if !att_only && marks@[2 * j] {
                    assert(marks@[node(j as int, false)]);
                } else {
                    assert(marks@[node(j as int, true)]);
                }
            }
            return (false, Ghost((j + 1) as nat));
        }
        proof {
            assert forall|j2: int, b: bool| 0 <= j2 < j + 1 && #[trigger] marks@[node(j2, b)] && (b || !att_only) implies !f@[j2] by {
                if j2 == j {
                    assert(node(j2, b) == if b { 2 * j + 1 } else { 2 * j });
                }
            }
        }
        j += 1;
    }
    (true, Ghost((n + 1) as nat))
}

} // verus!
