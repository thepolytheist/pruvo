//! The PI targets around the document element (decision 0018, step 6): `namespaces::misc_pi_targets`
//! of the comments and PIs of a run of [27] `Misc`, from the skeleton's items. The run has one
//! trace as nodes (`docmodel::misc_t`); the scan of `interp::traced` follows it item by item, white
//! space character by character.

use crate::nsdecl::pi_names;
use crate::skeleton::{Item, Part};
#[cfg(verus_only)]
use crate::skeleton::{items_tile, misc_kind};
#[cfg(verus_only)]
use pruvo_xml_spec::docmodel::{misc_t, miscs_of};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::traced::{lemma_t_scan_start, t_scanned};
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::{misc_pi_targets, ns_p_nc_name};
#[cfg(verus_only)]
use pruvo_xml_spec::traced::*;
use pruvo_xml_spec::tree::RawNode;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{comment_leaf, pi_parts};
use vstd::prelude::*;

verus! {

/// `misc_pi_targets` of a concatenation.
pub proof fn lemma_mpt_cat(a: Seq<RawNode>, b: Seq<RawNode>)
    ensures
        misc_pi_targets(miscs_of(a + b)) == (misc_pi_targets(miscs_of(a)) && misc_pi_targets(miscs_of(b))),
{
    assert(miscs_of(a + b) =~= miscs_of(a) + miscs_of(b));
    let (x, y) = (miscs_of(a), miscs_of(b));
    if misc_pi_targets(x) && misc_pi_targets(y) {
        assert forall|i: int| 0 <= i < (x + y).len() implies match #[trigger] (x + y)[i] {
            pruvo_xml_spec::model::Misc::ProcessingInstruction { target, data } => ns_p_nc_name()(target),
            _ => true,
        } by {
            if i < x.len() {
                assert((x + y)[i] == x[i]);
            } else {
                assert((x + y)[i] == y[i - x.len()]);
            }
        }
    }
    if misc_pi_targets(x + y) {
        assert forall|i: int| 0 <= i < x.len() implies match #[trigger] x[i] {
            pruvo_xml_spec::model::Misc::ProcessingInstruction { target, data } => ns_p_nc_name()(target),
            _ => true,
        } by {
            assert((x + y)[i] == x[i]);
        }
        assert forall|i: int| 0 <= i < y.len() implies match #[trigger] y[i] {
            pruvo_xml_spec::model::Misc::ProcessingInstruction { target, data } => ns_p_nc_name()(target),
            _ => true,
        } by {
            assert((x + y)[x.len() + i] == y[i]);
        }
    }
}

/// A comment in the run: the scan goes past it, and it holds no PI.
proof fn lemma_comment_step(u: Seq<u32>, i: int, k: int, out: Seq<RawNode>) -> (out2: Seq<RawNode>)
    requires
        t_scanned(misc_t(), u, i, out),
        0 <= i < k <= u.len(),
        pruvo_xml_spec::comment::p_comment()(u.subrange(i, k)),
    ensures
        t_scanned(misc_t(), u, k, out2),
        misc_pi_targets(miscs_of(out2)) == misc_pi_targets(miscs_of(out)),
{
    let s1 = u.subrange(i, k);
    pruvo_xml_spec::interp::docmodel::lemma_misc_comment(u, i, k);
    pruvo_xml_spec::interp::traced::lemma_t_scan_step(misc_t(), u, i, k, out, comment_leaf()(s1));
    lemma_mpt_cat(out, comment_leaf()(s1));
    assert(miscs_of(comment_leaf()(s1)) =~= seq![pruvo_xml_spec::model::Misc::Comment(s1.subrange(4, s1.len() - 3))]);
    assert(misc_pi_targets(miscs_of(comment_leaf()(s1)))) by {
        assert(miscs_of(comment_leaf()(s1))[0] == pruvo_xml_spec::model::Misc::Comment(s1.subrange(4, s1.len() - 3)));
    }
    out + comment_leaf()(s1)
}

/// A PI in the run: the scan goes past it, with its target `NCName` exactly when `pi_n(NCName)`.
proof fn lemma_pi_step(u: Seq<u32>, i: int, k: int, out: Seq<RawNode>) -> (out2: Seq<RawNode>)
    requires
        t_scanned(misc_t(), u, i, out),
        0 <= i < k <= u.len(),
        pruvo_xml_spec::pi::p_pi()(u.subrange(i, k)),
    ensures
        t_scanned(misc_t(), u, k, out2),
        misc_pi_targets(miscs_of(out2)) == (misc_pi_targets(miscs_of(out)) && pruvo_xml_spec::nsnames::pi_n(ns_p_nc_name())(u.subrange(i, k))),
{
    let s1 = u.subrange(i, k);
    pruvo_xml_spec::interp::docmodel::lemma_pi_has_parts(s1);
    let (tg, c) = choose|tg: Seq<u32>, c: Seq<u32>| #[trigger] pi_parts(s1, tg, c);
    pruvo_xml_spec::interp::docmodel::lemma_misc_pi(u, i, k, tg, c);
    let o = seq![RawNode::Pi(tg, c)];
    pruvo_xml_spec::interp::traced::lemma_t_scan_step(misc_t(), u, i, k, out, o);
    lemma_mpt_cat(out, o);
    crate::tagnames::lemma_pi_ok_n(s1);
    let t2 = pruvo_xml_spec::interp::treepis::pt(s1);
    assert(pruvo_xml_spec::interp::treepis::has_target(s1, tg));
    let c2 = choose|c2: Seq<u32>| #[trigger] pi_parts(s1, t2, c2);
    pruvo_xml_spec::interp::tree::lemma_pi_parts_unique(s1, tg, c, t2, c2);
    assert(miscs_of(o) =~= seq![pruvo_xml_spec::model::Misc::ProcessingInstruction { target: tg, data: c }]);
    assert(misc_pi_targets(miscs_of(o)) == ns_p_nc_name()(tg)) by {
        assert(miscs_of(o)[0] == pruvo_xml_spec::model::Misc::ProcessingInstruction { target: tg, data: c });
    }
    out + o
}

/// White space in the run, character by character: the scan goes past it with the same trace.
// `t` is read only by the contract and the proof, which normal builds erase.
#[allow(unused_variables)]
pub fn scan_space(t: &[u32], i: usize, e: usize, Ghost(a): Ghost<int>, Ghost(b): Ghost<int>, Ghost(out): Ghost<Seq<RawNode>>) -> (c: Ghost<nat>)
    requires
        0 <= a <= i <= e <= b <= t@.len(),
        pruvo_xml_spec::common::p_s()(t@.subrange(i as int, e as int)),
        t_scanned(misc_t(), t@.subrange(a, b), i - a, out),
    ensures
        t_scanned(misc_t(), t@.subrange(a, b), e - a, out),
        c@ == e - i,
{
    let ghost u = t@.subrange(a, b);
    let mut k = i;
    proof {
        pruvo_xml_spec::interp::grammar::lemma_plus_class(pruvo_xml_spec::common::space(), t@.subrange(i as int, e as int));
    }
    while k < e
        invariant
            u == t@.subrange(a, b),
            0 <= a <= i <= k <= e <= b <= t@.len(),
            forall|q: int| 0 <= q < e - i ==> pruvo_xml_spec::common::space()(#[trigger] t@.subrange(i as int, e as int)[q]),
            t_scanned(misc_t(), u, k - a, out),
        decreases e - k,
    {
        proof {
            assert(t@.subrange(i as int, e as int)[k - i] == t@[k as int]);
            assert(u[k - a] == t@[k as int]);
            pruvo_xml_spec::interp::docmodel::lemma_misc_space(u, k - a, out);
        }
        k += 1;
    }
    Ghost((e - i) as nat)
}

/// The facts of `items_tile` about item `q`.
pub proof fn lemma_item_at(t: Seq<u32>, v: Seq<Item>, a: int, b: int, q: int)
    requires
        items_tile(t, v, a, b, misc_kind()),
        0 <= q < v.len(),
    ensures
        crate::skeleton::item_ok(t, v[q]),
        misc_kind()(v[q].kind),
        q == 0 ==> v[q].start == a,
        q + 1 < v.len() ==> v[q].end == v[q + 1].start,
        q + 1 == v.len() ==> v[q].end == b,
        v[q].end <= b,
    decreases v.len() - q,
{
    if q + 1 < v.len() {
        lemma_item_at(t, v, a, b, q + 1);
    }
}

/// **The PI targets of a run of `Misc` are `NCName`s**: over the items `v` that tile `t[a..b]`, the
/// run's one trace as nodes, and whether its PIs' targets are `NCName`s. At most `6 * (b - a) + 1`
/// steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub fn misc_pis(t: &[u32], v: &[Item], Ghost(a): Ghost<int>, Ghost(b): Ghost<int>) -> (r: (bool, Ghost<Seq<RawNode>>, Ghost<nat>))
    requires
        0 <= a <= b <= t@.len(),
        items_tile(t@, v@, a, b, misc_kind()),
    ensures
        in_t_star(misc_t(), t@.subrange(a, b), r.1@),
        forall|o: Seq<RawNode>| #[trigger] in_t_star(misc_t(), t@.subrange(a, b), o) ==> o == r.1@,
        r.0 == misc_pi_targets(miscs_of(r.1@)),
        r.2@ <= 6 * (b - a) + 1,
{
    hide(misc_pi_targets);
    hide(miscs_of);
    hide(t_scanned);
    hide(items_tile);
    hide(in_t_star);
    let ghost u = t@.subrange(a, b);
    let mut q: usize = 0;
    let mut ok = true;
    let ghost mut out: Seq<RawNode> = Seq::empty();
    let ghost mut pos: int = a;
    let ghost mut cost: nat = 0;
    proof {
        lemma_t_scan_start(misc_t(), u);
        reveal(miscs_of);
        reveal(misc_pi_targets);
        assert(miscs_of(out) =~= Seq::<pruvo_xml_spec::model::Misc>::empty());
    }
    proof {
        if v@.len() > 0 {
            lemma_item_at(t@, v@, a, b, 0);
        } else {
            reveal(items_tile);
        }
    }
    while q < v.len()
        invariant
            u == t@.subrange(a, b),
            0 <= a <= pos <= b <= t@.len(),
            items_tile(t@, v@, a, b, misc_kind()),
            q <= v@.len(),
            q < v@.len() ==> v@[q as int].start == pos,
            q == v@.len() ==> pos == b,
            t_scanned(misc_t(), u, pos - a, out),
            ok == misc_pi_targets(miscs_of(out)),
            cost <= 6 * (pos - a),
        decreases v@.len() - q,
    {
        let it = v[q];
        proof {
            lemma_item_at(t@, v@, a, b, q as int);
            assert(it.start as int == pos);
            assert(u.subrange(it.start - a, it.end - a) =~= t@.subrange(it.start as int, it.end as int));
        }
        match it.kind {
            Part::S => {
                let Ghost(cs) = scan_space(t, it.start, it.end, Ghost(a), Ghost(b), Ghost(out));
                proof {
                    // The scan and this item's iteration.
                    cost = cost + cs + 1;
                }
            },
            Part::Comment => {
                proof {
                    out = lemma_comment_step(u, it.start - a, it.end - a, out);
                    cost = (cost + 4 * (it.end - it.start)) as nat;
                }
            },
            _ => {
                proof {
                    assert(misc_kind()(it.kind));
                    assert(it.kind == Part::PI);
                }
                let (pk, Ghost(cp)) = pi_names(t, it.start, it.end);
                proof {
                    out = lemma_pi_step(u, it.start - a, it.end - a, out);
                    cost = cost + cp + 1;
                }
                ok = ok && pk;
            },
        }
        proof {
            pos = it.end as int;
        }
        q += 1;
    }
    proof {
        assert(u.len() == b - a);
        if v@.len() == 0 {
            reveal(items_tile);
        }
        pruvo_xml_spec::interp::traced::lemma_t_scan_done(misc_t(), u, out);
    }
    (ok, Ghost(out), Ghost(cost + 1))
}


// --- The document's runs of `Misc` --------------------------------------------------------------------

/// Where the run of `Misc` before the document type declaration (or the document element) ends.
pub open spec fn misc1_end(sk: crate::skeleton::Skeleton) -> int {
    match sk.doctype {
        Some(d) => d.start as int,
        None => sk.body.el_start as int,
    }
}

/// Two strings of two languages, side by side.
proof fn lemma_lcat(a: Lang, b: Lang, x: Seq<u32>, y: Seq<u32>)
    requires
        a(x),
        b(y),
    ensures
        cat(a, b)(x + y),
{
    assert((x + y).subrange(0, x.len() as int) =~= x);
    assert((x + y).subrange(x.len() as int, (x + y).len() as int) =~= y);
}

/// An XML declaration with values is an [23] `XMLDecl`.
#[verifier::spinoff_prover]
proof fn lemma_xml_decl_of(s: Seq<u32>, d: pruvo_xml_spec::model::XmlDeclaration)
    requires
        pruvo_xml_spec::docmodel::xml_decl_of(s, d),
    ensures
        pruvo_xml_spec::prolog::p_xml_decl()(s),
{
    hide(pruvo_xml_spec::prolog::p_version_info);
    hide(pruvo_xml_spec::encoding::p_encoding_decl);
    hide(pruvo_xml_spec::prolog::p_sd_decl);
    hide(pruvo_xml_spec::common::p_s);
    use pruvo_xml_spec::prolog::{p_version_info, p_sd_decl};
    use pruvo_xml_spec::encoding::p_encoding_decl;
    let (a, b, c, e) = choose|a: Seq<u32>, b: Seq<u32>, c: Seq<u32>, e: Seq<u32>|
        #![trigger p_version_info()(a), opt(p_encoding_decl())(b), opt(p_sd_decl())(c), opt(pruvo_xml_spec::common::p_s())(e)]
        s == str("<?xml") + a + b + c + e + str("?>") && p_version_info()(a) && opt(p_encoding_decl())(b) && opt(p_sd_decl())(c)
            && opt(pruvo_xml_spec::common::p_s())(e) && d.version == pruvo_xml_spec::docmodel::quoted_value(a);
    let cl = lit(str("?>"));
    lemma_lcat(opt(pruvo_xml_spec::common::p_s()), cl, e, str("?>"));
    lemma_lcat(opt(p_sd_decl()), cat(opt(pruvo_xml_spec::common::p_s()), cl), c, e + str("?>"));
    lemma_lcat(opt(p_encoding_decl()), cat(opt(p_sd_decl()), cat(opt(pruvo_xml_spec::common::p_s()), cl)), b, c + (e + str("?>")));
    lemma_lcat(
        p_version_info(),
        cat(opt(p_encoding_decl()), cat(opt(p_sd_decl()), cat(opt(pruvo_xml_spec::common::p_s()), cl))),
        a,
        b + (c + (e + str("?>"))),
    );
    lemma_lcat(
        lit(str("<?xml")),
        cat(p_version_info(), cat(opt(p_encoding_decl()), cat(opt(p_sd_decl()), cat(opt(pruvo_xml_spec::common::p_s()), cl)))),
        str("<?xml"),
        a + (b + (c + (e + str("?>")))),
    );
    assert(str("<?xml") + (a + (b + (c + (e + str("?>"))))) =~= s);
}

/// A `doctypedecl` is not empty.
pub proof fn lemma_dt_nonempty(x: Seq<u32>)
    ensures
        !pruvo_xml_spec::entities::doctypedecl_with(x)(Seq::<u32>::empty()),
{
    reveal_strlit("<!DOCTYPE");
    let e = Seq::<u32>::empty();
    assert(str("<!DOCTYPE").len() == 9);
    assert(e.subrange(0, 0).len() == 0);
    assert(!lit(str("<!DOCTYPE"))(e.subrange(0, 0)));
}

/// The document model's parts at the skeleton's split: the prolog's model over the skeleton's
/// internal subset, and the trailing run's trace.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_doc_model_parts(sd: Seq<u32>, sk: crate::skeleton::Skeleton, dc: pruvo_xml_spec::model::Document) -> (r: (
    Option<pruvo_xml_spec::model::XmlDeclaration>,
    Seq<RawNode>,
    Seq<RawNode>,
))
    requires
        crate::skeleton::skeleton_ok(pruvo_xml_spec::normalize::le_norm(sd), sk),
        pruvo_xml_spec::docmodel::doc_model(sd, dc),
    ensures
        pruvo_xml_spec::docmodel::prolog_model(
            crate::skeleton::sub_x(pruvo_xml_spec::normalize::le_norm(sd), crate::skeleton::skel_subset(sk)),
            pruvo_xml_spec::normalize::le_norm(sd).subrange(0, sk.body.el_start as int),
            r.0,
            r.1,
        ),
        in_t_star(misc_t(), pruvo_xml_spec::normalize::le_norm(sd).subrange(sk.body.el_end as int, pruvo_xml_spec::normalize::le_norm(sd).len() as int), r.2),
        dc.misc_before_root == miscs_of(r.1),
        dc.misc_after_root == miscs_of(r.2),
{
    hide(pruvo_xml_spec::element::p_element);
    hide(pruvo_xml_spec::document::p_document);
    hide(pruvo_xml_spec::tree::doc_tree);
    hide(pruvo_xml_spec::namespaces::ns_root);
    hide(miscs_of);
    hide(pruvo_xml_spec::docmodel::prolog_model);
    hide(pruvo_xml_spec::entities::prolog_with);
    hide(in_t_star);
    use pruvo_xml_spec::expansion::doc_split_raw;
    let t = pruvo_xml_spec::normalize::le_norm(sd);
    let (x, i, j, e, xd, mb, ma) = choose|x: Seq<u32>, i: int, j: int, e: pruvo_xml_spec::tree::RawElement, xd: Option<pruvo_xml_spec::model::XmlDeclaration>, mb: Seq<RawNode>, ma: Seq<RawNode>|
        #![trigger doc_split_raw(t, x, i, j), pruvo_xml_spec::tree::doc_tree(sd, e), pruvo_xml_spec::docmodel::prolog_model(x, t.subrange(0, i), xd, mb), t_star(misc_t())(t.subrange(j, t.len() as int), ma)]
        doc_split_raw(t, x, i, j) && pruvo_xml_spec::element::p_element()(t.subrange(i, j)) && pruvo_xml_spec::tree::doc_tree(sd, e)
            && pruvo_xml_spec::docmodel::prolog_model(x, t.subrange(0, i), xd, mb) && t_star(misc_t())(t.subrange(j, t.len() as int), ma)
            && dc == pruvo_xml_spec::model::Document { xml_declaration: xd, misc_before_root: miscs_of(mb), root: pruvo_xml_spec::namespaces::ns_root(e), misc_after_root: miscs_of(ma) };
    let sx = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(sk));
    crate::entexempt::lemma_skel_parts(t, sk);
    assert(doc_split_raw(t, sx, sk.body.el_start as int, sk.body.el_end as int));
    pruvo_xml_spec::interp::split::lemma_doc_split_unique(t, x, i, j, sx, sk.body.el_start as int, sk.body.el_end as int);
    (xd, mb, ma)
}

/// The `Misc` of a prolog's model are those of its two runs, given each run's one trace.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_prolog_miscs(
    x: Seq<u32>,
    t: Seq<u32>,
    i: int,
    p: (int, int, int),
    xd: Option<pruvo_xml_spec::model::XmlDeclaration>,
    mb: Seq<RawNode>,
    o1: Seq<RawNode>,
    o2: Seq<RawNode>,
)
    requires
        0 <= i,
        i + 1 < t.len(),
        t[i] == 0x3C && pruvo_xml_spec::names::name_start_char()(t[i + 1]),
        pruvo_xml_spec::interp::split::prolog_parts(x, t, i, p),
        pruvo_xml_spec::docmodel::prolog_model(x, t.subrange(0, i), xd, mb),
        forall|o: Seq<RawNode>| #[trigger] in_t_star(misc_t(), t.subrange(p.0, p.1), o) ==> o == o1,
        p.2 > p.1 ==> forall|o: Seq<RawNode>| #[trigger] in_t_star(misc_t(), t.subrange(p.2, i), o) ==> o == o2,
        p.2 == p.1 ==> o2 == Seq::<RawNode>::empty(),
    ensures
        mb == o1 + o2,
{
    hide(pruvo_xml_spec::prolog::p_xml_decl);
    hide(pruvo_xml_spec::docmodel::xml_decl_of);
    hide(pruvo_xml_spec::prolog::p_misc);
    hide(pruvo_xml_spec::entities::doctypedecl_with);
    hide(in_t_star);
    let s = t.subrange(0, i);
    let (i0, j0, k0, m1, m2) = choose|i0: int, j0: int, k0: int, m1: Seq<RawNode>, m2: Seq<RawNode>|
        #![trigger t_star(misc_t())(s.subrange(i0, j0), m1), t_star(misc_t())(s.subrange(k0, s.len() as int), m2)]
        0 <= i0 <= j0 <= k0 <= s.len() && match xd {
            None => i0 == 0,
            Some(dd) => pruvo_xml_spec::docmodel::xml_decl_of(s.subrange(0, i0), dd),
        } && t_star(misc_t())(s.subrange(i0, j0), m1) && ((pruvo_xml_spec::entities::doctypedecl_with(x)(s.subrange(j0, k0)) && t_star(
            misc_t(),
        )(s.subrange(k0, s.len() as int), m2)) || (j0 == k0 && k0 == s.len() && pruvo_xml_spec::entities::empty_when_empty(x)(Seq::empty())
            && m2 == Seq::<RawNode>::empty())) && mb == m1 + m2;
    assert(s.subrange(0, i0) =~= t.subrange(0, i0));
    assert(s.subrange(i0, j0) =~= t.subrange(i0, j0));
    assert(s.subrange(j0, k0) =~= t.subrange(j0, k0));
    assert(s.subrange(k0, s.len() as int) =~= t.subrange(k0, i));
    match xd {
        Some(dd) => {
            lemma_xml_decl_of(s.subrange(0, i0), dd);
        },
        None => {
            assert(t.subrange(0, 0).len() == 0);
        },
    }
    pruvo_xml_spec::interp::docmodel::lemma_misc_trace_star(s.subrange(i0, j0), m1);
    let dt = pruvo_xml_spec::entities::doctypedecl_with(x)(s.subrange(j0, k0)) && t_star(misc_t())(s.subrange(k0, s.len() as int), m2);
    if dt {
        pruvo_xml_spec::interp::docmodel::lemma_misc_trace_star(s.subrange(k0, s.len() as int), m2);
        if j0 == k0 {
            lemma_dt_nonempty(x);
            assert(s.subrange(j0, k0) =~= Seq::<u32>::empty());
        }
    }
    assert(pruvo_xml_spec::interp::split::prolog_parts(x, t, i, (i0, j0, k0)));
    pruvo_xml_spec::interp::split::lemma_prolog_parts_unique(x, t, i, (i0, j0, k0), p);
    assert(m1 == o1);
    if p.2 > p.1 {
        assert(dt);
        assert(m2 == o2);
    } else {
        if dt {
            assert(j0 == k0);
        }
    }
}

/// **The document model's runs of `Misc`** are the skeleton's, read as nodes: before the document
/// element, the run before the document type declaration and the one after it; after it, the
/// trailing run.
#[verifier::spinoff_prover]
pub proof fn lemma_doc_miscs(
    sd: Seq<u32>,
    sk: crate::skeleton::Skeleton,
    dc: pruvo_xml_spec::model::Document,
    o1: Seq<RawNode>,
    o2: Seq<RawNode>,
    oa: Seq<RawNode>,
)
    requires
        crate::skeleton::skeleton_ok(pruvo_xml_spec::normalize::le_norm(sd), sk),
        pruvo_xml_spec::docmodel::doc_model(sd, dc),
        forall|o: Seq<RawNode>| #[trigger] in_t_star(misc_t(), pruvo_xml_spec::normalize::le_norm(sd).subrange(sk.xml_end as int, misc1_end(sk)), o) ==> o == o1,
        match sk.doctype {
            Some(d) => forall|o: Seq<RawNode>|
                #[trigger] in_t_star(misc_t(), pruvo_xml_spec::normalize::le_norm(sd).subrange(d.end as int, sk.body.el_start as int), o) ==> o == o2,
            None => o2 == Seq::<RawNode>::empty(),
        },
        forall|o: Seq<RawNode>|
            #[trigger] in_t_star(misc_t(), pruvo_xml_spec::normalize::le_norm(sd).subrange(sk.body.el_end as int, pruvo_xml_spec::normalize::le_norm(sd).len() as int), o)
                ==> o == oa,
    ensures
        dc.misc_before_root == miscs_of(o1 + o2),
        dc.misc_after_root == miscs_of(oa),
{
    hide(crate::skeleton::items_tile);
    hide(crate::skeleton::body_ok);
    hide(pruvo_xml_spec::outcome::split_at);
    hide(pruvo_xml_spec::interp::split::prolog_parts);
    hide(pruvo_xml_spec::docmodel::doc_model);
    hide(pruvo_xml_spec::docmodel::prolog_model);
    hide(in_t_star);
    hide(pruvo_xml_spec::entities::doctypedecl_with);
    hide(pruvo_xml_spec::prolog::p_xml_decl);
    hide(pruvo_xml_spec::entities::prolog_with);
    hide(pruvo_xml_spec::element::p_element);
    hide(pruvo_xml_spec::document::p_document);
    let t = pruvo_xml_spec::normalize::le_norm(sd);
    let (xd, mb, ma) = lemma_doc_model_parts(sd, sk, dc);
    crate::entexempt::lemma_skel_parts(t, sk);
    let p = crate::entexempt::skel_pp(sk);
    match sk.doctype {
        Some(d) => {
            assert(p.0 == sk.xml_end && p.1 == misc1_end(sk) && p.2 == d.end);
            assert(crate::skeleton::doctype_ok(t, d));
            if d.start == d.end {
                lemma_dt_nonempty(crate::skeleton::sub_x(t, d.subset));
                assert(t.subrange(d.start as int, d.end as int) =~= Seq::<u32>::empty());
            }
        },
        None => {
            assert(p.0 == sk.xml_end && p.1 == misc1_end(sk) && p.2 == p.1);
        },
    }
    lemma_prolog_miscs(crate::skeleton::sub_x(t, crate::skeleton::skel_subset(sk)), t, sk.body.el_start as int, p, xd, mb, o1, o2);
}

} // verus!
