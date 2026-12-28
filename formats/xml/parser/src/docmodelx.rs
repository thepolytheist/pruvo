//! **The document as a `model::Document`** (decision 0012, point 6; decision 0018, the last
//! stage): the XML declaration's values (`declvals`), the comments and PIs of the prolog's runs of
//! `Misc` and of the run after the document element (`docparts`), and the document element after
//! namespace processing (`nsproc`), at the skeleton's split. Proven to stand for the document's one
//! model (`docmodel::doc_model`) with `interp::docmodel::lemma_doc_reader`.

use crate::nsproc::ns_root_of;
use crate::skeleton::Skeleton;
#[cfg(verus_only)]
use crate::skeleton::{skel_subset, skeleton_ok, sub_x};
#[cfg(verus_only)]
use pruvo_xml_spec::docmodel::doc_model;
use pruvo_xml_spec::interp::build::EventX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::build::evs as evv;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::ser_node;
use pruvo_xml_spec::interp::docmodel::DocumentX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::docmodel::MiscX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::docmodel::doc_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::model::Document;
#[cfg(verus_only)]
use pruvo_xml_spec::normalize::le_norm;
use pruvo_xml_spec::tree::RawElement;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{RawNode, doc_tree};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// What reading the document's model may cost, beyond namespace processing: the XML declaration
/// and the three runs of `Misc`, each linear in the document's length.
pub open spec fn model_cost(n: nat) -> nat {
    180 * n + 120
}

/// Where the run of `Misc` before the document type declaration (or the document element) ends.
pub open spec fn m1_end(sk: Skeleton) -> int {
    match sk.doctype {
        Some(d) => d.start as int,
        None => sk.body.el_start as int,
    }
}

/// What the skeleton says of the document's parts: the split at the document element, the
/// prolog's parts, the XML declaration, and the three runs of `Misc` with their items.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_skel_model(tt: Seq<u32>, sk: Skeleton)
    requires
        skeleton_ok(tt, sk),
    ensures
        pruvo_xml_spec::expansion::doc_split_raw(tt, sub_x(tt, skel_subset(sk)), sk.body.el_start as int, sk.body.el_end as int),
        pruvo_xml_spec::element::p_element()(tt.subrange(sk.body.el_start as int, sk.body.el_end as int)),
        sk.body.el_start + 1 < tt.len(),
        tt[sk.body.el_start as int] == 0x3C && pruvo_xml_spec::names::name_start_char()(tt[sk.body.el_start + 1]),
        pruvo_xml_spec::interp::split::prolog_parts(sub_x(tt, skel_subset(sk)), tt, sk.body.el_start as int, crate::entexempt::skel_pp(sk)),
        crate::entexempt::skel_pp(sk).0 == sk.xml_end,
        crate::entexempt::skel_pp(sk).1 == m1_end(sk),
        sk.xml_end > 0 ==> pruvo_xml_spec::prolog::p_xml_decl()(tt.subrange(0, sk.xml_end as int)),
        0 <= sk.xml_end <= m1_end(sk) <= sk.body.el_start <= sk.body.el_end <= tt.len(),
        crate::skeleton::items_tile(tt, sk.misc1@, sk.xml_end as int, m1_end(sk), crate::skeleton::misc_kind()),
        crate::skeleton::items_tile(tt, sk.body.misc@, sk.body.el_end as int, tt.len() as int, crate::skeleton::misc_kind()),
        match sk.doctype {
            Some(d) => {
                &&& crate::entexempt::skel_pp(sk).2 == d.end
                &&& crate::entexempt::skel_pp(sk).2 > crate::entexempt::skel_pp(sk).1
                &&& d.end <= sk.body.el_start
                &&& crate::skeleton::items_tile(tt, sk.misc2@, d.end as int, sk.body.el_start as int, crate::skeleton::misc_kind())
            },
            None => crate::entexempt::skel_pp(sk).2 == crate::entexempt::skel_pp(sk).1,
        },
{
    hide(crate::skeleton::items_tile);
    hide(pruvo_xml_spec::interp::split::prolog_parts);
    hide(pruvo_xml_spec::entities::prolog_with);
    hide(pruvo_xml_spec::element::p_element);
    hide(pruvo_xml_spec::document::p_document);
    crate::entexempt::lemma_skel_parts(tt, sk);
    reveal(crate::skeleton::body_ok);
    reveal(pruvo_xml_spec::outcome::split_at);
    match sk.doctype {
        Some(d) => {
            assert(crate::skeleton::doctype_ok(tt, d));
            if d.start == d.end {
                crate::nsmisc::lemma_dt_nonempty(sub_x(tt, d.subset));
                assert(tt.subrange(d.start as int, d.end as int) =~= Seq::<u32>::empty());
            }
        },
        None => {},
    }
}

/// The reader's parts stand for the document's one model (`interp::docmodel::lemma_doc_reader`),
/// the tree being the only one.
#[verifier::spinoff_prover]
proof fn lemma_model_of(
    s0: Seq<u32>,
    sk: Skeleton,
    decl: Option<pruvo_xml_spec::interp::docmodel::XmlDeclX>,
    w1: Seq<MiscX>,
    w2: Seq<MiscX>,
    va: Seq<MiscX>,
    e: RawElement,
    r: DocumentX,
)
    requires
        skeleton_ok(le_norm(s0), sk),
        doc_tree(s0, e),
        pruvo_xml_spec::interp::namespaces::mevs(r.root@) == pruvo_xml_spec::interp::namespaces::ser_mnode(
            pruvo_xml_spec::model::Node::Element(pruvo_xml_spec::namespaces::ns_root(e)),
        ),
        sk.xml_end == 0 <==> decl is None,
        sk.xml_end > 0 ==> pruvo_xml_spec::interp::docmodel::decl_ok(le_norm(s0).subrange(0, sk.xml_end as int), decl->Some_0),
        pruvo_xml_spec::interp::docmodel::misc_ok(le_norm(s0).subrange(sk.xml_end as int, m1_end(sk)), w1),
        match sk.doctype {
            Some(d) => pruvo_xml_spec::interp::docmodel::misc_ok(le_norm(s0).subrange(d.end as int, sk.body.el_start as int), w2),
            None => w2.len() == 0,
        },
        pruvo_xml_spec::interp::docmodel::misc_ok(le_norm(s0).subrange(sk.body.el_end as int, le_norm(s0).len() as int), va),
        r.xml_declaration == decl,
        r.misc_before@ == w1 + w2,
        r.misc_after@ == va,
    ensures
        exists|d: Document| #[trigger] doc_model(s0, d) && doc_ok(r, d),
        forall|d: Document| #[trigger] doc_model(s0, d) ==> doc_ok(r, d),
{
    hide(doc_model);
    hide(doc_tree);
    hide(skeleton_ok);
    let tt = le_norm(s0);
    lemma_skel_model(tt, sk);
    let p = crate::entexempt::skel_pp(sk);
    assert forall|e2: RawElement| #[trigger] doc_tree(s0, e2) implies pruvo_xml_spec::interp::namespaces::mevs(r.root@)
        == pruvo_xml_spec::interp::namespaces::ser_mnode(pruvo_xml_spec::model::Node::Element(pruvo_xml_spec::namespaces::ns_root(e2))) by {
        pruvo_xml_spec::interp::doctree::lemma_doc_tree_unique(s0, e, e2);
    }
    pruvo_xml_spec::interp::docmodel::lemma_doc_reader(
        s0,
        sub_x(tt, skel_subset(sk)),
        sk.body.el_start as int,
        sk.body.el_end as int,
        p.0,
        p.1,
        p.2,
        decl,
        w1,
        w2,
        va,
        e,
        r,
    );
}

/// **The document's model**, from the normalized text `t` of `s0`, its skeleton `sk`, and the
/// events `v` of its tree `e`: `r.0` stands for the document's one model; `r.2` and `r.3` are the
/// sizes of namespace processing's tables.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
// The runs' bounds are read only by the contracts and proofs, which normal builds erase.
#[allow(unused_variables)]
pub fn doc_model_of(t: &[u32], sk: &Skeleton, v: Vec<EventX>, tabs: &crate::nsx::NsTabs, Ghost(e): Ghost<RawElement>, Ghost(s0): Ghost<Seq<u32>>) -> (r: (
    DocumentX,
    Ghost<nat>,
    Ghost<nat>,
    Ghost<nat>,
))
    requires
        t@ == le_norm(s0),
        skeleton_ok(t@, *sk),
        doc_tree(s0, e),
        evv(v@) == ser_node(RawNode::Element(e)),
        pruvo_xml_spec::namespaces::tree_qnames(e),
        crate::nsptab::vsz(evv(v@), v@.len() as int) + 64 < crate::nsuniq::UMAX,
        crate::nsx::tabs_ok(tabs, evv(v@)),
        tabs.tb.v@.len() <= crate::nsptab::vsz(evv(v@), v@.len() as int) + 1,
        tabs.ut.v@.len() <= crate::nsptab::vsz(evv(v@), v@.len() as int) + 1,
    ensures
        exists|d: Document| #[trigger] doc_model(s0, d) && doc_ok(r.0, d),
        forall|d: Document| #[trigger] doc_model(s0, d) ==> doc_ok(r.0, d),
        r.2@ <= crate::nsptab::vsz(evv(v@), v@.len() as int) + 1,
        r.3@ <= crate::nsptab::vsz(evv(v@), v@.len() as int) + 1,
        r.1@ <= model_cost(t@.len()) + crate::nsx::state_cost(crate::nsptab::vsz(evv(v@), v@.len() as int)) + crate::nsproc::pk(
            r.2@,
            r.3@,
            evv(v@),
            v@.len() as int,
        ) + 50 * crate::theorems::mevs_size(pruvo_xml_spec::interp::namespaces::mevs(r.0.root@)) + 3,
{
    hide(doc_model);
    hide(doc_tree);
    hide(skeleton_ok);
    hide(crate::skeleton::items_tile);
    let ghost tt = t@;
    let i = sk.body.el_start;
    let j = sk.body.el_end;
    proof {
        lemma_skel_model(tt, *sk);
    }
    // The XML declaration.
    let (decl, Ghost(c0)) = if sk.xml_end > 0 {
        let xs = slice_subrange(t, 0, sk.xml_end);
        proof {
            assert(xs@ =~= tt.subrange(0, sk.xml_end as int));
        }
        let (d, Ghost(c)) = crate::declvals::decl_values(xs);
        (Some(d), Ghost(c))
    } else {
        (None, Ghost(1nat))
    };
    // The run before the document type declaration (or the document element).
    let m1 = match &sk.doctype {
        Some(d) => d.start,
        None => i,
    };
    let (v1, Ghost(o1), Ghost(c1)) = crate::docparts::misc_values(t, sk.misc1.as_slice(), Ghost(sk.xml_end as int), Ghost(m1 as int));
    // The run after it.
    let (mut v2, Ghost(c2)) = match &sk.doctype {
        Some(d) => {
            let (w, _, Ghost(c)) = crate::docparts::misc_values(t, sk.misc2.as_slice(), Ghost(d.end as int), Ghost(i as int));
            (w, Ghost(c))
        },
        None => (Vec::new(), Ghost(1nat)),
    };
    // The run after the document element.
    let (va, _, Ghost(c3)) = crate::docparts::misc_values(t, sk.body.misc.as_slice(), Ghost(j as int), Ghost(t@.len() as int));
    let (root, Ghost(c4), Ghost(m), Ghost(mu)) = ns_root_of(v, tabs, Ghost(e));
    let ghost w1 = v1@;
    let ghost w2 = v2@;
    let ghost n2 = v2@.len();
    let mut before = v1;
    before.append(&mut v2);
    let r = DocumentX { xml_declaration: decl, misc_before: before, root, misc_after: va };
    proof {
        lemma_model_of(s0, *sk, r.xml_declaration, w1, w2, r.misc_after@, e, r);
        assert(c1 <= 50 * tt.len() + 1);
        assert(c2 <= 50 * tt.len() + 1);
        assert(c3 <= 50 * tt.len() + 1);
        assert(c0 <= 30 * tt.len() + 100);
        assert(n2 <= tt.len());
    }
    (r, Ghost(c0 + c1 + c2 + c3 + c4 + n2 + 1), Ghost(m), Ghost(mu))
}

} // verus!
