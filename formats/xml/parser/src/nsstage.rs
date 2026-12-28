//! The DTD side of the two namespace name rules at the document's one split (Namespaces in XML
//! 1.0 (Third Edition) §7, decision 0011, point 2; decision 0018, step 6b): `nsnames::dtd_qnames`,
//! from the `doctypedecl` name (`dt_qname`), the internal subset as written (`decls_names`) and the
//! DTD as read (`dtd_names`), and `nsnames::dtd_ncnames`, from the same two and the document
//! element's references (`nc_walk`).

use crate::dtdb::DtdRest;
#[cfg(verus_only)]
use crate::dtdb::rest_ok;
#[cfg(verus_only)]
use crate::element::starts_outside;
#[cfg(verus_only)]
use crate::entexempt::{lemma_skel_parts, skel_pp};
#[cfg(verus_only)]
use crate::lex::longest_run;
use crate::nsdecl::head_name;
#[cfg(verus_only)]
use crate::nsdecl::lemma_hsn;
use crate::nsdtd::{decls_names, dtd_names};
use crate::nsname::qname_at;
use crate::nswalk::nc_walk;
#[cfg(verus_only)]
use crate::seq::*;
use crate::skeleton::Skeleton;
#[cfg(verus_only)]
use crate::skeleton::{skel_subset, skeleton_ok, sub_x};
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::{p_int_subset, wfc_pes_in_internal_subset};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{doctypedecl_with, empty_when_empty, prolog_with, subset_part};
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::p_external_id;
use pruvo_xml_spec::expansion::Budget;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::nsnames::{ncm, qm};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::split::{
    lemma_doc_split_unique, lemma_prolog_parts_unique, prolog_parts,
};
#[cfg(verus_only)]
use pruvo_xml_spec::names::{name_char, p_name_grammar};
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::{ns_p_nc_name, ns_p_qname};
#[cfg(verus_only)]
use pruvo_xml_spec::nsnames::{
    decls_n, doctypedecl_with_n, dtd_ncnames, dtd_qnames, names_of, prolog_with_n,
};
#[cfg(verus_only)]
use pruvo_xml_spec::outcome::split_at;
#[cfg(verus_only)]
use pruvo_xml_spec::params::dtd_text;
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::{p_misc, p_xml_decl};
use vstd::prelude::*;

verus! {

// --- The `doctypedecl` name -------------------------------------------------------------------------

/// What follows the name in [28] `doctypedecl`.
pub open spec fn dt_rest(x: Seq<u32>) -> Lang {
    cat(opt(cat(p_s(), p_external_id())), cat(opt(p_s()), cat(subset_part(x, p_int_subset()), lit(str(">")))))
}

/// What follows the name starts with white space, `[` or `>`: outside the name characters.
proof fn lemma_dt_rest_starts(x: Seq<u32>)
    ensures
        starts_outside(dt_rest(x), name_char()),
{
    crate::decls::lemma_name_class();
    reveal_strlit("[");
    reveal_strlit(">");
    assert(str("[") =~= seq![0x5Bu32]);
    assert(str(">") =~= seq![0x3Eu32]);
    assert(!name_char()(0x5B) && !name_char()(0x3E)) by {
        reveal(pruvo_xml_spec::names::p_name_char);
        reveal(pruvo_xml_spec::names::p_name_start_char);
    }
    let tl = cat(subset_part(x, p_int_subset()), lit(str(">")));
    assert(starts_outside(tl, name_char())) by {
        assert forall|w: Seq<u32>| #[trigger] tl(w) implies w.len() >= 1 && !name_char()(w[0]) by {
            let n = w.len() as int;
            assert(w.subrange(0, n) =~= w);
            let q = lemma_mid(subset_part(x, p_int_subset()), lit(str(">")), w, 0, n);
            if q == 0 {
                assert(w.subrange(q, n) == str(">"));
                assert(w.subrange(q, n)[0] == w[0]);
            } else {
                let v = w.subrange(0, q);
                lemma_cat_lit(str("["), cat(pruvo_xml_spec::entities::exactly(x, p_int_subset()), cat(lit(str("]")), opt(p_s()))), v, 0, q);
                assert(v.subrange(0, q) =~= v);
                assert(v.subrange(0, 1)[0] == v[0]);
                assert(v[0] == w[0]);
            }
        }
    }
    assert forall|w: Seq<u32>| #[trigger] p_s()(w) implies w.len() >= 1 && !name_char()(w[0]) by {
        pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), w);
    }
    lemma_starts_cat(p_s(), p_external_id(), name_char());
    crate::nsdecl::lemma_opt_s_starts(tl, name_char());
    lemma_cat_opt_eq(cat(p_s(), p_external_id()), cat(opt(p_s()), tl));
    lemma_starts_cat(cat(p_s(), p_external_id()), cat(opt(p_s()), tl), name_char());
}

/// [28] with the name `q`, as `'<!DOCTYPE' S q rest`.
proof fn lemma_dt_form(q: Lang, x: Seq<u32>)
    ensures
        doctypedecl_with_n(q, x) == cat(lit(str("<!DOCTYPE")), cat(p_s(), cat(q, dt_rest(x)))),
        doctypedecl_with(x) == doctypedecl_with_n(p_name_grammar(), x),
        str("<!DOCTYPE").len() == 9,
{
    reveal_strlit("<!DOCTYPE");
}

/// The prolog with its `doctypedecl` name in `q`: its parts, as `interp::split::prolog_parts`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_prolog_n_parts(q: Lang, x: Seq<u32>, t: Seq<u32>, i: int) -> (p: (int, int, int))
    requires
        crate::nsname::name_sub(q),
        0 <= i <= t.len(),
        prolog_with_n(q, x)(t.subrange(0, i)),
    ensures
        prolog_parts(x, t, i, p),
        p.2 > p.1 ==> doctypedecl_with_n(q, x)(t.subrange(p.1, p.2)),
{
    let m = star(p_misc());
    let d = doctypedecl_with_n(q, x);
    let tail = alt(cat(d, m), empty_when_empty(x));
    let a = lemma_mid(opt(p_xml_decl()), cat(m, tail), t, 0, i);
    let b = lemma_mid(m, tail, t, a, i);
    lemma_dt_form(q, x);
    lemma_dt_form(p_name_grammar(), x);
    // `doctypedecl` with the names `q` is [28].
    assert(sub_lang(d, doctypedecl_with(x))) by {
        let r = dt_rest(x);
        lemma_cat_sub(q, p_name_grammar(), r, r);
        lemma_cat_sub(p_s(), p_s(), cat(q, r), cat(p_name_grammar(), r));
        lemma_cat_sub(lit(str("<!DOCTYPE")), lit(str("<!DOCTYPE")), cat(p_s(), cat(q, r)), cat(p_s(), cat(p_name_grammar(), r)));
    }
    if cat(d, m)(t.subrange(b, i)) {
        let c = lemma_mid(d, m, t, b, i);
        if c == b {
            assert(t.subrange(b, b).len() == 0);
            reveal_strlit("<!DOCTYPE");
            let w = t.subrange(b, c);
            lemma_cat_lit(str("<!DOCTYPE"), cat(p_s(), cat(q, dt_rest(x))), w, 0, 0);
        }
        (a, b, c)
    } else {
        assert(t.subrange(b, i).len() == 0);
        (a, b, b)
    }
}

/// **The prolog with its `doctypedecl` name a [7] `QName`** (`prolog_with_n(QName, x)`), at the
/// skeleton's split: when there is a `doctypedecl`, its name, the name characters from `sn` to
/// `nn` after `<!DOCTYPE` and white space, is a `QName`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_prolog_qname(t: Seq<u32>, s: Skeleton, sn: int, nn: int)
    requires
        skeleton_ok(t, s),
        s.doctype matches Some(d) ==> d.start + 9 <= t.len() && longest_run(space(), t, d.start + 9, sn) && longest_run(
            name_char(),
            t,
            sn,
            nn,
        ),
    ensures
        prolog_with_n(ns_p_qname(), sub_x(t, skel_subset(s)))(t.subrange(0, s.body.el_start as int)) == match s.doctype {
            Some(d) => ns_p_qname()(t.subrange(sn, nn)),
            None => true,
        },
        s.doctype is Some ==> p_name_grammar()(t.subrange(sn, nn)) && sn <= nn,
{
    let x = sub_x(t, skel_subset(s));
    let i = s.body.el_start as int;
    let qq = ns_p_qname();
    let pp = skel_pp(s);
    lemma_skel_parts(t, s);
    crate::nsname::lemma_name_subs();
    lemma_dt_rest_starts(x);
    lemma_dt_form(qq, x);
    lemma_dt_form(p_name_grammar(), x);
    let m = star(p_misc());
    let tail = alt(cat(doctypedecl_with_n(qq, x), m), empty_when_empty(x));
    if let Some(d) = s.doctype {
        let h = str("<!DOCTYPE");
        lemma_hsn(h, p_name_grammar(), dt_rest(x), t, d.start as int, sn, nn, d.end as int);
        lemma_hsn(h, qq, dt_rest(x), t, d.start as int, sn, nn, d.end as int);
        assert(doctypedecl_with(x)(t.subrange(d.start as int, d.end as int)));
    }
    if prolog_with_n(qq, x)(t.subrange(0, i)) {
        let p = lemma_prolog_n_parts(qq, x, t, i);
        lemma_prolog_parts_unique(x, t, i, p, pp);
    }
    // Back: the skeleton's parts, with the name a `QName`.
    let ok = match s.doctype {
        Some(d) => qq(t.subrange(sn, nn)),
        None => true,
    };
    if ok {
        match s.doctype {
            Some(d) => {
                lemma_cat_at(doctypedecl_with_n(qq, x), m, t, d.start as int, d.end as int, i);
                lemma_cat_at(m, tail, t, pp.0, d.start as int, i);
            },
            None => {
                assert(t.subrange(i, i).len() == 0);
                assert(tail(t.subrange(i, i)));
                lemma_cat_at(m, tail, t, pp.0, i, i);
            },
        }
        lemma_cat_at(opt(p_xml_decl()), cat(m, tail), t, 0, pp.0, i);
    }
}

/// **The `doctypedecl` name of the document is a [7] `QName`, if it has one**
/// (`prolog_with_n(QName, x)` at the skeleton's split). At most `3 * t.len() + 6` steps.
pub fn dt_qname(t: &[u32], s: &Skeleton) -> (r: (bool, Ghost<nat>))
    requires
        skeleton_ok(t@, *s),
    ensures
        r.0 == prolog_with_n(ns_p_qname(), sub_x(t@, skel_subset(*s)))(t@.subrange(0, s.body.el_start as int)),
        r.1@ <= 3 * t@.len() + 6,
{
    match &s.doctype {
        Some(d) => {
            proof {
                assert(d.start + 9 <= t@.len());
            }
            let (sn, nn, Ghost(c0)) = head_name(t, d.start, 9);
            proof {
                lemma_prolog_qname(t@, *s, sn as int, nn as int);
            }
            let (ok, Ghost(c1)) = qname_at(t, sn, nn);
            (ok, Ghost(c0 + c1 + 1))
        },
        None => {
            proof {
                lemma_prolog_qname(t@, *s, 0, 0);
            }
            (true, Ghost(1))
        },
    }
}


// --- The stage ------------------------------------------------------------------------------------

/// The cost of `ns_dtd_stage` on a text of `n` characters with a DTD as read of `no`.
pub open spec fn ns_dtd_cost(n: int, no: int) -> int {
    1100 * n + 1800 * no + 40
}

/// The subset's names with the names of a mode, or none when there is no internal subset.
fn subset_names(t: &[u32], s: &Skeleton, m: bool) -> (r: (bool, Ghost<nat>))
    requires
        skeleton_ok(t@, *s),
        wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
    ensures
        r.0 == decls_n(qm(m), ncm(m))(sub_x(t@, skel_subset(*s))),
        r.1@ <= 501 * t@.len() + 1,
{
    match &s.doctype {
        Some(d) => match &d.subset {
            Some(sub) => {
                proof {
                    assert(crate::skeleton::doctype_ok(t@, *d));
                    assert(crate::skeleton::subset_ok(t@, d.subset, d.name_end as int, d.end as int));
                }
                decls_names(t, sub.items.as_slice(), sub.start, sub.end, m)
            },
            None => {
                proof {
                    assert(in_star(pruvo_xml_spec::nsnames::markupdecl_n(qm(m), ncm(m)), Seq::<u32>::empty()) || true);
                }
                (true, Ghost(1))
            },
        },
        None => (true, Ghost(1)),
    }
}

/// **The DTD side of `NS-P-7-QNAME` and `NS-P-4-NCNAME`** (`dtd_qnames`, `dtd_ncnames`) at every
/// split of the document `t` with the skeleton `s`, after expansion: there is one split, the
/// skeleton's, and the DTD as read there is `o` (`xresult::lemma_split_ctx`).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
// `d` is read only by the contract and the proof, which normal builds erase.
#[allow(unused_variables)]
pub fn ns_dtd_stage(t: &[u32], s: &Skeleton, Ghost(b): Ghost<Budget>, o: &[u32], d: &DtdRest) -> (r: (bool, bool, Ghost<nat>))
    requires
        skeleton_ok(t@, *s),
        wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
        rest_ok(t@, *s, b, o@, d),
    ensures
        r.0 == forall|x: Seq<u32>, i: int, j: int| #[trigger] split_at(t@, x, i, j) ==> dtd_qnames(t@, x, i),
        r.1 == forall|x: Seq<u32>, i: int, j: int| #[trigger] split_at(t@, x, i, j) ==> dtd_ncnames(t@, x, i, j),
        r.2@ <= ns_dtd_cost(t@.len() as int, o@.len() as int),
{
    let ghost x = sub_x(t@, skel_subset(*s));
    let ghost i = s.body.el_start as int;
    let ghost j = s.body.el_end as int;
    proof {
        crate::xresult::lemma_split_ctx(t@, *s, b, o@, d);
        lemma_skel_parts(t@, *s);
        assert(split_at(t@, x, i, j));
        crate::kindwalk::lemma_read_atoms(d.sa, x);
        crate::atroots::lemma_atoms_decls(o@);
        assert(qm(true) == ns_p_qname() && ncm(true) == p_name_grammar());
        assert(qm(false) == p_name_grammar() && ncm(false) == ns_p_nc_name());
        crate::nswalk::lemma_ncn();
    }
    let (q0, Ghost(c0)) = dt_qname(t, s);
    let (q1, Ghost(c1)) = subset_names(t, s, true);
    let (n1, Ghost(c3)) = subset_names(t, s, false);
    // With no parameter entity read, the DTD as read is the subset as written, whose names were
    // just checked.
    let (same, Ghost(cs)) = crate::bulk::same_chars(crate::xresult::subset_text(t, s), o);
    let (q2, n2, Ghost(c24)) = if same {
        (q1, n1, Ghost(0nat))
    } else {
        let (q2, Ghost(c2)) = dtd_names(o, true);
        let (n2, Ghost(c4)) = dtd_names(o, false);
        (q2, n2, Ghost(c2 + c4))
    };
    let (n3, Ghost(c5)) = nc_walk(t, &s.body);
    proof {
        assert forall|x0: Seq<u32>, i0: int, j0: int| #[trigger] split_at(t@, x0, i0, j0) implies x0 == x && i0 == i && j0
            == j by {
            lemma_doc_split_unique(t@, x, i, j, x0, i0, j0);
        }
        assert(dtd_qnames(t@, x, i) == (q0 && q1 && q2));
        assert(dtd_ncnames(t@, x, i, j) == (n1 && n2 && n3));
        reveal(crate::uniqueatt::mulc);
        assert(c5 <= 20 * t@.len() + 21);
    }
    (q0 && q1 && q2, n1 && n2 && n3, Ghost(c0 + c1 + c3 + cs + c24 + c5 + 1))
}

} // verus!
