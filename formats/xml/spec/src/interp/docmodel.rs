//! Checkers for the document model (`crate::docmodel`): the values of an XML declaration, the
//! comments and processing instructions of a run of [27] `Misc`, the parts of the prolog, and the
//! document as a `model::Document` (`document_model`).

#[cfg(verus_only)]
use crate::cdata::any_char;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::{p_s, space};
#[cfg(verus_only)]
use crate::docmodel::*;
#[cfg(verus_only)]
use crate::element::p_element;
#[cfg(verus_only)]
use crate::encoding::p_encoding_decl;
#[cfg(verus_only)]
use crate::entities::empty_when_empty;
#[cfg(verus_only)]
use crate::entities::{doctypedecl_with, prolog_with};
#[cfg(verus_only)]
use crate::expansion::doc_split_raw;
#[cfg(verus_only)]
use crate::expansion::nothing;
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::build::evs;
use crate::interp::comment::w_comment;
use crate::interp::common::is_space;
#[cfg(verus_only)]
use crate::interp::content::ser_node;
#[cfg(verus_only)]
use crate::interp::content::{lemma_tl_star_at, tl};
use crate::interp::doctree::doc_tree_parts;
#[cfg(verus_only)]
use crate::interp::doctree::{doc_tree_l, split_at_element};
use crate::interp::dtd::is_int_subset;
#[cfg(verus_only)]
use crate::interp::ends::is_ends;
use crate::interp::entities::copy_slice;
use crate::interp::entities::seq_eq;
use crate::interp::entities::{w_doctypedecl_with, w_star_misc};
#[cfg(verus_only)]
use crate::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use crate::interp::grammar::{lemma_cat_lit_left, lemma_cat_lit_right};
use crate::interp::names::is_name_start_char;
#[cfg(verus_only)]
use crate::interp::namespaces::ov;
use crate::interp::namespaces::{MEventX, is_nc_name, ns_events};
#[cfg(verus_only)]
use crate::interp::namespaces::{mevs, ser_mnode};
use crate::interp::pi::w_pi;
#[cfg(verus_only)]
use crate::interp::prolog_layout::*;
#[cfg(verus_only)]
use crate::interp::split::{lemma_comment_lt, lemma_pi_lt};
#[cfg(verus_only)]
use crate::interp::split::{lemma_doc_split_unique, lemma_elem_start, lemma_prolog_parts_unique};
#[cfg(verus_only)]
use crate::interp::split::{
    lemma_prolog_decl_at, lemma_prolog_doctype_at, lemma_prolog_misc_at, lemma_prolog_parts,
    prolog_parts, tail_start,
};
#[cfg(verus_only)]
use crate::interp::traced::*;
#[cfg(verus_only)]
use crate::interp::tree::lemma_pi_parts_unique;
use crate::interp::tree::pi_parts_of;
#[cfg(verus_only)]
use crate::interp::unique::*;
#[cfg(verus_only)]
use crate::interp::wends::win_at;
use crate::interp::wends::{Ends, len_below_max};
#[cfg(verus_only)]
use crate::interp::xml_decl::{
    decl_end, decl_tail_enc, decl_tail_sd, lemma_decl_end_first, lemma_decl_tail_sd_first,
    lemma_parts_shape,
};
use crate::interp::xml_decl::{first_nonspace_exec, second_quote, w_xml_decl};
#[cfg(verus_only)]
use crate::model::{Document, Node};
#[cfg(verus_only)]
use crate::model::{Misc, XmlDeclaration};
#[cfg(verus_only)]
use crate::names::name_start_char;
#[cfg(verus_only)]
use crate::namespaces::ns_root;
#[cfg(verus_only)]
use crate::namespaces::{misc_pi_targets, ns_p_nc_name};
#[cfg(verus_only)]
use crate::normalize::le_norm;
#[cfg(verus_only)]
use crate::pi::{p_pi, p_pi_target, pi_content};
#[cfg(verus_only)]
use crate::prolog::p_misc;
#[cfg(verus_only)]
use crate::prolog::{p_sd_decl, p_version_info, p_xml_decl};
#[cfg(verus_only)]
use crate::traced::*;
#[cfg(verus_only)]
use crate::tree::{RawElement, doc_tree};
#[cfg(verus_only)]
use crate::tree::{RawNode, comment_leaf, pi_leaf, pi_parts};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- The pieces of a Misc run -------------------------------------------------------------------

/// A piece of `misc_t` is a comment, a PI or white space, with its trace.
proof fn lemma_misc_piece(x: Seq<u32>, o: Seq<RawNode>)
    requires
        misc_t()(x, o),
    ensures
        (p_comment()(x) && o == comment_leaf()(x)) || pi_leaf()(x, o) || (p_s()(x) && o == Seq::<RawNode>::empty()),
{
}

/// A piece that starts with a character other than white space is not white space.
proof fn lemma_not_s(x: Seq<u32>)
    requires
        x.len() > 0,
        !space()(x[0]),
    ensures
        !p_s()(x),
{
    lemma_plus_class(space(), x);
}

/// A white space character: `t_scanned` moves past it with the same trace. Every piece of
/// `misc_t` that starts there is white space and emits nothing.
pub proof fn lemma_misc_space(u: Seq<u32>, i: int, out: Seq<RawNode>)
    requires
        t_scanned(misc_t(), u, i, out),
        0 <= i < u.len(),
        space()(u[i]),
    ensures
        t_scanned(misc_t(), u, i + 1, out),
{
    let a = misc_t();
    let e = Seq::<RawNode>::empty();
    let one = u.subrange(i, i + 1);
    lemma_plus_class(space(), one);
    assert(one[0] == u[i]);
    assert(p_s()(one));
    assert(t_lang(p_s(), nothing::<RawNode>())(one, e));
    assert(a(one, e));
    lemma_t_star_append(a, u.subrange(0, i), out, one, e);
    assert(u.subrange(0, i) + one =~= u.subrange(0, i + 1));
    assert(out + e =~= out);
    assert forall|r: Seq<RawNode>| #[trigger] in_t_star(a, u, r) implies out.len() <= r.len() && r.subrange(0, out.len() as int)
        == out && in_t_star(a, u.subrange(i + 1, u.len() as int), r.subrange(out.len() as int, r.len() as int)) by {
        let rest = r.subrange(out.len() as int, r.len() as int);
        let (k, o) = lemma_t_star_first(a, u, i, rest);
        let x = u.subrange(i, k);
        assert(x[0] == u[i]);
        lemma_misc_piece(x, o);
        if p_comment()(x) {
            lemma_comment_lt(x);
        }
        if p_pi()(x) {
            lemma_pi_lt(x);
        }
        assert(p_s()(x) && o == e);
        let tail = rest.subrange(o.len() as int, rest.len() as int);
        assert(tail =~= rest);
        if k > i + 1 {
            let y = u.subrange(i + 1, k);
            lemma_plus_class(space(), x);
            lemma_plus_class(space(), y);
            assert forall|q: int| 0 <= q < y.len() implies space()(#[trigger] y[q]) by {
                assert(y[q] == x[q + 1]);
            }
            assert(a(y, e));
            let w = u.subrange(i + 1, u.len() as int);
            assert(w.subrange(0, k - i - 1) =~= y);
            assert(w.subrange(k - i - 1, w.len() as int) =~= u.subrange(k, u.len() as int));
            assert(rest.subrange(0, 0) =~= e);
            assert(rest.subrange(0, rest.len() as int) =~= rest);
            assert(in_t_star(a, w, rest));
        }
    }
}

/// A comment ends at `k` from `i`: the only piece of `misc_t` there is that comment.
pub proof fn lemma_misc_comment(u: Seq<u32>, i: int, k: int)
    requires
        0 <= i < k <= u.len(),
        p_comment()(u.subrange(i, k)),
    ensures
        misc_t()(u.subrange(i, k), comment_leaf()(u.subrange(i, k))),
        t_first_is(misc_t(), u, i, k, comment_leaf()(u.subrange(i, k))),
{
    let a = misc_t();
    let x = u.subrange(i, k);
    lemma_comment_lt(x);
    lemma_comment_det(anything());
    reveal(det2);
    assert forall|kk: int, oo: Seq<RawNode>| i < kk <= u.len() && #[trigger] a(u.subrange(i, kk), oo) implies kk == k && oo
        == comment_leaf()(x) by {
        let y = u.subrange(i, kk);
        lemma_misc_piece(y, oo);
        assert(y[0] == x[0] && y[0] == u[i]);
        lemma_not_s(y);
        if p_pi()(y) {
            lemma_pi_lt(y);
            assert(y[1] == x[1]);
        }
        assert(p_comment()(y));
        assert(anything()(u.subrange(k, k)));
        assert(anything()(u.subrange(kk, kk)));
        assert(starts(anything(), u, k));
        assert(starts(anything(), u, kk));
    }
}

/// A PI with parts `t`, `c` ends at `k` from `i`: the only piece of `misc_t` there is that PI.
pub proof fn lemma_misc_pi(u: Seq<u32>, i: int, k: int, t: Seq<u32>, c: Seq<u32>)
    requires
        0 <= i < k <= u.len(),
        p_pi()(u.subrange(i, k)),
        pi_parts(u.subrange(i, k), t, c),
    ensures
        misc_t()(u.subrange(i, k), seq![RawNode::Pi(t, c)]),
        t_first_is(misc_t(), u, i, k, seq![RawNode::Pi(t, c)]),
{
    let a = misc_t();
    let x = u.subrange(i, k);
    lemma_pi_lt(x);
    lemma_pi_det(anything());
    reveal(det2);
    assert(pi_leaf()(x, seq![RawNode::Pi(t, c)]));
    assert forall|kk: int, oo: Seq<RawNode>| i < kk <= u.len() && #[trigger] a(u.subrange(i, kk), oo) implies kk == k && oo
        == seq![RawNode::Pi(t, c)] by {
        let y = u.subrange(i, kk);
        lemma_misc_piece(y, oo);
        assert(y[0] == x[0] && y[0] == u[i]);
        lemma_not_s(y);
        if p_comment()(y) {
            lemma_comment_lt(y);
            assert(y[1] == x[1]);
        }
        assert(pi_leaf()(y, oo));
        assert(anything()(u.subrange(k, k)));
        assert(anything()(u.subrange(kk, kk)));
        assert(starts(anything(), u, k));
        assert(starts(anything(), u, kk));
        assert(kk == k);
        let (t2, c2) = choose|t2: Seq<u32>, c2: Seq<u32>| #[trigger] pi_parts(y, t2, c2) && oo == seq![RawNode::Pi(t2, c2)];
        lemma_pi_parts_unique(x, t, c, t2, c2);
    }
}

// --- The reader -----------------------------------------------------------------------------------

/// An executable `Misc`: a comment's content, or a PI's target and content.
pub enum MiscX {
    Comment(Vec<u32>),
    Pi(Vec<u32>, Vec<u32>),
}

/// The `Misc` a `MiscX` stands for.
pub open spec fn misc_xv(m: MiscX) -> Misc {
    match m {
        MiscX::Comment(c) => Misc::Comment(c@),
        MiscX::Pi(t, c) => Misc::ProcessingInstruction { target: t@, data: c@ },
    }
}

/// The `Misc`s `MiscX`s stand for.
pub open spec fn miscs_xv(v: Seq<MiscX>) -> Seq<Misc> {
    v.map_values(|m: MiscX| misc_xv(m))
}

/// The first end after `i` that `e` marks, if any: only `e`'s window is visited.
fn first_end(e: &Ends, i: usize) -> (r: Option<usize>)
    requires
        e.wf(),
        i < e@.len(),
    ensures
        match r {
            Some(k) => i < k < e@.len() && e@[k as int] && forall|j: int| i < j < k ==> !#[trigger] e@[j],
            None => forall|j: int| i < j < e@.len() ==> !#[trigger] e@[j],
        },
{
    let h = e.hi();
    let mut k = if e.lo > i {
        e.lo
    } else {
        i + 1
    };
    proof {
        assert forall|j: int| i < j < k implies !#[trigger] e@[j] by {
            assert(e@[j] == win_at(e.lo, e.bits@, j));
        }
    }
    while k < h
        invariant
            e.wf(),
            h == e.lo + e.bits@.len(),
            i < k,
            forall|j: int| i < j < k ==> !#[trigger] e@[j],
        decreases h - k,
    {
        if e.get(k) {
            return Some(k);
        }
        k += 1;
    }
    proof {
        assert forall|j: int| i < j < e@.len() implies !#[trigger] e@[j] by {
            assert(e@[j] == win_at(e.lo, e.bits@, j));
        }
    }
    None
}

/// Executable: the comments and PIs of the run of [27] `Misc` `u`, from its one trace
/// (`t_star(misc_t())`); `None` when `u` has no trace.
pub fn misc_run(u: &[u32]) -> (res: Option<Vec<MiscX>>)
    ensures
        match res {
            Some(v) => exists|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), u@, r) && miscs_xv(v@) == miscs_of(r),
            None => forall|r: Seq<RawNode>| !#[trigger] in_t_star(misc_t(), u@, r),
        },
        res is Some ==> forall|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), u@, r) ==> miscs_xv(res->Some_0@) == miscs_of(r),
{
    let ghost a = misc_t();
    let ghost mut out: Seq<RawNode> = Seq::empty();
    let mut v: Vec<MiscX> = Vec::new();
    let mut i: usize = 0;
    len_below_max(u);
    proof {
        lemma_t_scan_start(a, u@);
        assert(miscs_xv(v@) =~= miscs_of(out));
    }
    while i < u.len()
        invariant
            a == misc_t(),
            u@.len() < usize::MAX,
            i <= u@.len(),
            t_scanned(a, u@, i as int, out),
            miscs_xv(v@) == miscs_of(out),
        decreases u@.len() - i,
    {
        if is_space(u[i]) {
            proof {
                lemma_misc_space(u@, i as int, out);
            }
            i += 1;
            continue;
        }
        let ce = w_comment(u, i);
        if let Some(k) = first_end(&ce, i) {
            proof {
                let x = u@.subrange(i as int, k as int);
                reveal_strlit("<!--");
                reveal_strlit("-->");
                crate::interp::grammar::lemma_delimited(str("<!--"), star(crate::comment::comment_piece()), str("-->"), x);
            }
            let c = copy_slice(slice_subrange(u, i + 4, k - 3));
            proof {
                let x = u@.subrange(i as int, k as int);
                lemma_misc_comment(u@, i as int, k as int);
                lemma_t_scan_step(a, u@, i as int, k as int, out, comment_leaf()(x));
                assert(c@ =~= x.subrange(4, x.len() - 3));
            }
            let ghost v0 = v@;
            v.push(MiscX::Comment(c));
            proof {
                let x = u@.subrange(i as int, k as int);
                let o0 = out;
                out = o0 + comment_leaf()(x);
                assert(miscs_xv(v@) =~= miscs_xv(v0).push(misc_xv(v@.last())));
                assert(miscs_of(out) =~= miscs_of(o0).push(misc_of(RawNode::Comment(x.subrange(4, x.len() - 3)))));
            }
            i = k;
            continue;
        }
        let pe = w_pi(u, i);
        match first_end(&pe, i) {
            Some(k) => {
                let piece = slice_subrange(u, i, k);
                match pi_parts_of(piece) {
                    Some((t, c)) => {
                        proof {
                            let x = u@.subrange(i as int, k as int);
                            assert(piece@ =~= x);
                            lemma_misc_pi(u@, i as int, k as int, t@, c@);
                            lemma_t_scan_step(a, u@, i as int, k as int, out, seq![RawNode::Pi(t@, c@)]);
                        }
                        let ghost v0 = v@;
                        let ghost o0 = out;
                        let ghost tv = t@;
                        let ghost cv = c@;
                        v.push(MiscX::Pi(t, c));
                        proof {
                            out = o0 + seq![RawNode::Pi(tv, cv)];
                            assert(miscs_xv(v@) =~= miscs_xv(v0).push(Misc::ProcessingInstruction { target: tv, data: cv }));
                            assert(miscs_of(out) =~= miscs_of(o0).push(Misc::ProcessingInstruction { target: tv, data: cv }));
                        }
                        i = k;
                        continue;
                    },
                    None => {
                        proof {
                            let x = u@.subrange(i as int, k as int);
                            assert(piece@ =~= x);
                            lemma_pi_det(anything());
                            reveal(det2);
                            assert forall|kk: int, oo: Seq<RawNode>| i < kk <= u@.len() implies !#[trigger] a(u@.subrange(i as int, kk), oo) by {
                                let y = u@.subrange(i as int, kk);
                                if a(y, oo) {
                                    lemma_misc_piece(y, oo);
                                    assert(y[0] == u@[i as int]);
                                    lemma_not_s(y);
                                    assert(!ce@[kk]);
                                    assert(!p_comment()(y));
                                    assert(pi_leaf()(y, oo));
                                    assert(anything()(u@.subrange(k as int, k as int)));
                                    assert(anything()(u@.subrange(kk, kk)));
                                    assert(starts(anything(), u@, k as int));
                                    assert(starts(anything(), u@, kk));
                                    assert(kk == k);
                                    let (t2, c2) = choose|t2: Seq<u32>, c2: Seq<u32>| #[trigger] pi_parts(y, t2, c2) && oo == seq![RawNode::Pi(t2, c2)];
                                }
                            }
                            lemma_t_scan_stuck(a, u@, i as int, out);
                        }
                        return None;
                    },
                }
            },
            None => {
                proof {
                    assert forall|kk: int, oo: Seq<RawNode>| i < kk <= u@.len() implies !#[trigger] a(u@.subrange(i as int, kk), oo) by {
                        let y = u@.subrange(i as int, kk);
                        if a(y, oo) {
                            lemma_misc_piece(y, oo);
                            assert(y[0] == u@[i as int]);
                            lemma_not_s(y);
                            assert(!pe@[kk]);
                            assert(!ce@[kk]);
                        }
                    }
                    lemma_t_scan_stuck(a, u@, i as int, out);
                }
                return None;
            },
        }
    }
    proof {
        lemma_t_scan_done(a, u@, out);
    }
    Some(v)
}

// --- The XML declaration's values -----------------------------------------------------------------

/// `first_quote` is the index of the first quote.
pub proof fn lemma_first_quote(a: Seq<u32>, f: int)
    requires
        0 <= f <= a.len(),
        forall|j: int| 0 <= j < f ==> !is_quote(#[trigger] a[j]),
        f == a.len() || is_quote(a[f]),
    ensures
        first_quote(a) == f,
    decreases f,
{
    if f > 0 {
        let t = a.drop_first();
        assert forall|j: int| 0 <= j < f - 1 implies !is_quote(#[trigger] t[j]) by {
            assert(t[j] == a[j + 1]);
        }
        if f < a.len() {
            assert(t[f - 1] == a[f]);
        }
        assert(!is_quote(a[0]));
        lemma_first_quote(t, f - 1);
    }
}

/// Executable `quoted_value`.
fn quoted_value_x(a: &[u32]) -> (r: Vec<u32>)
    requires
        a@.len() >= 1,
        exists|j: int| 0 <= j < a@.len() - 1 && is_quote(#[trigger] a@[j]),
    ensures
        r@ == quoted_value(a@),
{
    let mut f: usize = 0;
    while f < a.len() && !(a[f] == 0x27 || a[f] == 0x22)
        invariant
            f <= a@.len(),
            forall|j: int| 0 <= j < f ==> !is_quote(#[trigger] a@[j]),
        decreases a@.len() - f,
    {
        f += 1;
    }
    proof {
        lemma_first_quote(a@, f as int);
        let j = choose|j: int| 0 <= j < a@.len() - 1 && is_quote(#[trigger] a@[j]);
        assert(f <= j);
    }
    copy_slice(slice_subrange(a, f + 1, a.len() - 1))
}

/// A string with the quote shape has a quote before its last character.
pub proof fn lemma_shape_has_quote(z: Seq<u32>)
    requires
        quote_shape(z),
    ensures
        exists|j: int| 0 <= j < z.len() - 1 && is_quote(#[trigger] z[j]),
{
    let w = z.drop_last();
    assert(z == w.push(z.last()));
    assert(qcount(w) == 1) by {
        assert(z.drop_last() == w);
    }
    if forall|j: int| 0 <= j < z.len() - 1 ==> !is_quote(#[trigger] z[j]) {
        assert forall|j: int| 0 <= j < w.len() implies !is_quote(#[trigger] w[j]) by {
            assert(w[j] == z[j]);
        }
        lemma_qcount_zero(w);
    }
}

/// No quote: no count.
proof fn lemma_qcount_zero(w: Seq<u32>)
    requires
        forall|j: int| 0 <= j < w.len() ==> !is_quote(#[trigger] w[j]),
    ensures
        qcount(w) == 0,
    decreases w.len(),
{
    if w.len() > 0 {
        let v = w.drop_last();
        assert forall|j: int| 0 <= j < v.len() implies !is_quote(#[trigger] v[j]) by {
            assert(v[j] == w[j]);
        }
        lemma_qcount_zero(v);
    }
}

/// Where an optional part `A` with the quote shape, starting (after white space) with `ch`, ends
/// in `A? B`, when no `B` string starts with `ch`: the only split of `y`.
fn opt_part_end(y: &[u32], ch: u32, Ghost(a): Ghost<Lang>, Ghost(b): Ghost<Lang>) -> (k: usize)
    requires
        forall|z: Seq<u32>| #[trigger] a(z) ==> quote_shape(z) && fns_char_is(z, ch),
        forall|z: Seq<u32>| #[trigger] b(z) ==> !fns_char_is(z, ch),
    ensures
        k <= y@.len(),
        forall|i: int| 0 <= i <= y@.len() && #[trigger] opt(a)(y@.subrange(0, i)) && b(y@.subrange(i, y@.len() as int)) ==> i == k,
{
    let f = first_nonspace_exec(y);
    if !(f < y.len() && y[f] == ch) {
        proof {
            assert forall|i: int| 0 <= i <= y@.len() && #[trigger] opt(a)(y@.subrange(0, i)) && b(y@.subrange(i, y@.len() as int)) implies i == 0 by {
                if i > 0 {
                    lemma_fns_prefix(y@, i, ch);
                }
            }
        }
        return 0;
    }
    match second_quote(y) {
        Some(q) => {
            proof {
                assert forall|i: int| 0 <= i <= y@.len() && #[trigger] opt(a)(y@.subrange(0, i)) && b(y@.subrange(i, y@.len() as int)) implies i == q + 1 by {
                    if i > 0 {
                        lemma_quote_shape_unique(y@, i, q + 1);
                    } else {
                        assert(y@.subrange(0, y@.len() as int) =~= y@);
                    }
                }
            }
            q + 1
        },
        None => {
            proof {
                assert forall|i: int| 0 <= i <= y@.len() && #[trigger] opt(a)(y@.subrange(0, i)) && b(y@.subrange(i, y@.len() as int)) implies i == 0 by {
                    if i > 0 {
                        lemma_qcount_prefix(y@, i);
                    } else {
                        assert(y@.subrange(0, y@.len() as int) =~= y@);
                    }
                }
            }
            0
        },
    }
}

/// Executable XML declaration values.
pub struct XmlDeclX {
    pub version: Vec<u32>,
    pub encoding: Option<Vec<u32>>,
    pub standalone: Option<bool>,
}

/// The values an `XmlDeclX` stands for.
pub open spec fn decl_v(d: XmlDeclX) -> XmlDeclaration {
    XmlDeclaration { version: d.version@, encoding: ov(d.encoding), standalone: d.standalone }
}

/// The values of the XML declaration `s` whose `VersionInfo`, `EncodingDecl` and `SDDecl` take
/// `ka`, `kb` and `kc` characters after `<?xml`.
pub open spec fn decl_values_at(s: Seq<u32>, ka: int, kb: int, kc: int) -> XmlDeclaration {
    let rest = s.subrange(5, s.len() as int);
    XmlDeclaration {
        version: quoted_value(rest.subrange(0, ka)),
        encoding: if kb == 0 {
            None
        } else {
            Some(quoted_value(rest.subrange(ka, ka + kb)))
        },
        standalone: if kc == 0 {
            None
        } else {
            Some(quoted_value(rest.subrange(ka + kb, ka + kb + kc)) == str("yes"))
        },
    }
}

/// What the reader knows of the positions in `s`: the version ends at the second quote, and each
/// optional part is the only split of what follows (`opt_part_end`).
pub open spec fn decl_positions(s: Seq<u32>, ka: int, kb: int, kc: int) -> bool {
    let rest = s.subrange(5, s.len() as int);
    let r1 = rest.subrange(ka, rest.len() as int);
    let r2 = r1.subrange(kb, r1.len() as int);
    &&& s.len() >= 5 && s.subrange(0, 5) == str("<?xml")
    &&& 0 < ka <= rest.len() && quote_shape(rest.subrange(0, ka))
    &&& 0 <= kb <= r1.len() && 0 <= kc <= r2.len()
    &&& forall|i: int|
        0 <= i <= r1.len() && #[trigger] opt(p_encoding_decl())(r1.subrange(0, i)) && decl_tail_sd()(r1.subrange(i, r1.len() as int)) ==> i
            == kb
    &&& forall|i: int| 0 <= i <= r2.len() && #[trigger] opt(p_sd_decl())(r2.subrange(0, i)) && decl_end()(r2.subrange(i, r2.len() as int)) ==> i == kc
}

/// Every reading of the XML declaration has the parts the reader found, so the same values.
#[verifier::spinoff_prover]
proof fn lemma_decl_unique(s: Seq<u32>, ka: int, kb: int, kc: int, d: XmlDeclaration)
    requires
        decl_positions(s, ka, kb, kc),
        xml_decl_of(s, d),
    ensures
        d == decl_values_at(s, ka, kb, kc),
{
    hide(p_version_info);
    hide(p_encoding_decl);
    hide(p_sd_decl);
    reveal_strlit("<?xml");
    reveal_strlit("?>");
    lemma_parts_shape();
    let rest = s.subrange(5, s.len() as int);
    let r1 = rest.subrange(ka, rest.len() as int);
    let r2 = r1.subrange(kb, r1.len() as int);
    let (a2, b2, c2, e2) = choose|a2: Seq<u32>, b2: Seq<u32>, c2: Seq<u32>, e2: Seq<u32>|
        #![trigger p_version_info()(a2), opt(p_encoding_decl())(b2), opt(p_sd_decl())(c2), opt(p_s())(e2)]
        s == str("<?xml") + a2 + b2 + c2 + e2 + str("?>") && p_version_info()(a2) && opt(p_encoding_decl())(b2) && opt(p_sd_decl())(c2)
            && opt(p_s())(e2) && d.version == quoted_value(a2) && d.encoding == (if b2.len() == 0 {
            None
        } else {
            Some(quoted_value(b2))
        }) && d.standalone == (if c2.len() == 0 {
            None
        } else {
            Some(quoted_value(c2) == str("yes"))
        });
    let t4 = e2 + str("?>");
    let t3 = c2 + t4;
    let t2 = b2 + t3;
    assert(s =~= str("<?xml") + (a2 + t2));
    assert(rest =~= a2 + t2);
    assert(rest.subrange(0, a2.len() as int) =~= a2);
    lemma_quote_shape_unique(rest, a2.len() as int, ka);
    assert(r1 =~= t2);
    assert(t4.subrange(0, e2.len() as int) =~= e2);
    assert(t4.subrange(e2.len() as int, t4.len() as int) =~= str("?>"));
    assert(decl_end()(t4));
    assert(t3.subrange(0, c2.len() as int) =~= c2);
    assert(t3.subrange(c2.len() as int, t3.len() as int) =~= t4);
    assert(decl_tail_sd()(t3));
    assert(r1.subrange(0, b2.len() as int) =~= b2);
    assert(r1.subrange(b2.len() as int, r1.len() as int) =~= t3);
    assert(b2.len() == kb);
    assert(r2 =~= t3);
    assert(r2.subrange(0, c2.len() as int) =~= c2);
    assert(r2.subrange(c2.len() as int, r2.len() as int) =~= t4);
    assert(c2.len() == kc);
    assert(rest.subrange(0, ka) =~= a2);
    assert(rest.subrange(ka, ka + kb) =~= b2);
    assert(rest.subrange(ka + kb, ka + kb + kc) =~= c2);
}

/// The reader's parts are a reading of the XML declaration.
#[verifier::spinoff_prover]
proof fn lemma_decl_exists(s: Seq<u32>, ka: int, kb: int, kc: int)
    requires
        decl_positions(s, ka, kb, kc),
        p_version_info()(s.subrange(5, 5 + ka)),
        opt(p_encoding_decl())(s.subrange(5 + ka, 5 + ka + kb)),
        opt(p_sd_decl())(s.subrange(5 + ka + kb, 5 + ka + kb + kc)),
        decl_end()(s.subrange(5 + ka + kb + kc, s.len() as int)),
    ensures
        xml_decl_of(s, decl_values_at(s, ka, kb, kc)),
{
    hide(p_version_info);
    hide(p_encoding_decl);
    hide(p_sd_decl);
    reveal_strlit("<?xml");
    reveal_strlit("?>");
    let rest = s.subrange(5, s.len() as int);
    let a = s.subrange(5, 5 + ka);
    let b = s.subrange(5 + ka, 5 + ka + kb);
    let c = s.subrange(5 + ka + kb, 5 + ka + kb + kc);
    let r3 = s.subrange(5 + ka + kb + kc, s.len() as int);
    lemma_cat_lit_right(opt(p_s()), str("?>"), r3);
    let e = r3.subrange(0, r3.len() - 2);
    assert(r3.subrange(r3.len() - 2, r3.len() as int) == str("?>"));
    assert(s =~= str("<?xml") + a + b + c + e + str("?>"));
    assert(rest.subrange(0, ka) =~= a);
    assert(rest.subrange(ka, ka + kb) =~= b);
    assert(rest.subrange(ka + kb, ka + kb + kc) =~= c);
    let d = decl_values_at(s, ka, kb, kc);
    assert(p_version_info()(a) && opt(p_encoding_decl())(b) && opt(p_sd_decl())(c) && opt(p_s())(e));
}

/// The reader's positions are the parts of the XML declaration `s`: from what the reader found
/// (the version's quote shape, and the only splits of what follows), its parts are a reading of
/// `s`, and every reading has them.
#[verifier::spinoff_prover]
pub proof fn lemma_decl_reader(s: Seq<u32>, ka: int, kb: int, kc: int)
    requires
        p_xml_decl()(s),
        decl_positions(s, ka, kb, kc),
    ensures
        xml_decl_of(s, decl_values_at(s, ka, kb, kc)),
        forall|d: XmlDeclaration| #[trigger] xml_decl_of(s, d) ==> d == decl_values_at(s, ka, kb, kc),
        exists|j: int| 0 <= j < ka - 1 && is_quote(#[trigger] s[5 + j]),
        kb > 0 ==> exists|j: int| 0 <= j < kb - 1 && is_quote(#[trigger] s[5 + ka + j]),
        kc > 0 ==> exists|j: int| 0 <= j < kc - 1 && is_quote(#[trigger] s[5 + ka + kb + j]),
{
    hide(xml_decl_of);
    hide(p_version_info);
    hide(p_encoding_decl);
    hide(p_sd_decl);
    reveal_strlit("<?xml");
    lemma_cat_lit_left(str("<?xml"), cat(p_version_info(), decl_tail_enc()), s);
    lemma_parts_shape();
    let rest = s.subrange(5, s.len() as int);
    let r1 = rest.subrange(ka, rest.len() as int);
    let r2 = r1.subrange(kb, r1.len() as int);
    lemma_cat_quoted_prefix(p_version_info(), decl_tail_enc(), rest, ka - 1);
    let i1 = choose|i: int| 0 <= i <= r1.len() && opt(p_encoding_decl())(r1.subrange(0, i)) && decl_tail_sd()(r1.subrange(i, r1.len() as int));
    assert(r1.subrange(kb, r1.len() as int) == r2);
    let i2 = choose|i: int| 0 <= i <= r2.len() && opt(p_sd_decl())(r2.subrange(0, i)) && decl_end()(r2.subrange(i, r2.len() as int));
    assert(s.subrange(5, 5 + ka) =~= rest.subrange(0, ka));
    assert(s.subrange(5 + ka, 5 + ka + kb) =~= r1.subrange(0, kb));
    assert(s.subrange(5 + ka + kb, 5 + ka + kb + kc) =~= r2.subrange(0, kc));
    assert(s.subrange(5 + ka + kb + kc, s.len() as int) =~= r2.subrange(kc, r2.len() as int));
    lemma_decl_exists(s, ka, kb, kc);
    assert forall|d: XmlDeclaration| #[trigger] xml_decl_of(s, d) implies d == decl_values_at(s, ka, kb, kc) by {
        lemma_decl_unique(s, ka, kb, kc, d);
    }
    let a = rest.subrange(0, ka);
    lemma_shape_has_quote(a);
    let j = choose|j: int| 0 <= j < a.len() - 1 && is_quote(#[trigger] a[j]);
    assert(a[j] == s[5 + j]);
    if kb > 0 {
        let b = r1.subrange(0, kb);
        lemma_shape_has_quote(b);
        let j = choose|j: int| 0 <= j < b.len() - 1 && is_quote(#[trigger] b[j]);
        assert(b[j] == s[5 + ka + j]);
    }
    if kc > 0 {
        let c = r2.subrange(0, kc);
        lemma_shape_has_quote(c);
        let j = choose|j: int| 0 <= j < c.len() - 1 && is_quote(#[trigger] c[j]);
        assert(c[j] == s[5 + ka + kb + j]);
    }
}

/// The first characters after white space of what follows each optional part.
pub proof fn lemma_tail_firsts()
    ensures
        forall|z: Seq<u32>| #[trigger] decl_tail_sd()(z) ==> !fns_char_is(z, 0x65),
        forall|z: Seq<u32>| #[trigger] decl_end()(z) ==> !fns_char_is(z, 0x73),
        forall|z: Seq<u32>| #[trigger] p_encoding_decl()(z) ==> quote_shape(z) && fns_char_is(z, 0x65),
        forall|z: Seq<u32>| #[trigger] p_sd_decl()(z) ==> quote_shape(z) && fns_char_is(z, 0x73),
        forall|z: Seq<u32>| #[trigger] p_version_info()(z) ==> quote_shape(z),
{
    lemma_parts_shape();
    assert forall|z: Seq<u32>| #[trigger] decl_tail_sd()(z) implies !fns_char_is(z, 0x65) by {
        lemma_decl_tail_sd_first(z);
    }
    assert forall|z: Seq<u32>| #[trigger] decl_end()(z) implies !fns_char_is(z, 0x73) by {
        lemma_decl_end_first(z, 0x73);
    }
}

/// Executable: the values of the [23] `XMLDecl` `s` (`xml_decl_of`), the only ones.
#[verifier::spinoff_prover]
pub fn xml_decl_values(s: &[u32]) -> (r: XmlDeclX)
    requires
        p_xml_decl()(s@),
    ensures
        xml_decl_of(s@, decl_v(r)),
        forall|d: XmlDeclaration| #[trigger] xml_decl_of(s@, d) ==> d == decl_v(r),
{
    hide(xml_decl_of);
    hide(p_version_info);
    hide(p_encoding_decl);
    hide(p_sd_decl);
    hide(decl_positions);
    hide(decl_values_at);
    proof {
        reveal_strlit("<?xml");
        lemma_cat_lit_left(str("<?xml"), cat(p_version_info(), decl_tail_enc()), s@);
        lemma_tail_firsts();
    }
    let rest = slice_subrange(s, 5, s.len());
    let ka = match second_quote(rest) {
        Some(q) => q + 1,
        None => {
            proof {
                lemma_cat_quoted_none(p_version_info(), decl_tail_enc(), rest@);
            }
            return XmlDeclX { version: Vec::new(), encoding: None, standalone: None };
        },
    };
    let r1 = slice_subrange(rest, ka, rest.len());
    let kb = opt_part_end(r1, 0x65, Ghost(p_encoding_decl()), Ghost(decl_tail_sd()));
    let r2 = slice_subrange(r1, kb, r1.len());
    let kc = opt_part_end(r2, 0x73, Ghost(p_sd_decl()), Ghost(decl_end()));
    proof {
        reveal(decl_positions);
        assert(rest@ == s@.subrange(5, s@.len() as int));
        assert(r1@ == rest@.subrange(ka as int, rest@.len() as int));
        assert(r2@ == r1@.subrange(kb as int, r1@.len() as int));
        assert(s@.subrange(0, 5) =~= str("<?xml"));
        assert(decl_positions(s@, ka as int, kb as int, kc as int));
        lemma_decl_reader(s@, ka as int, kb as int, kc as int);
    }
    let av = slice_subrange(s, 5, 5 + ka);
    proof {
        let j = choose|j: int| 0 <= j < ka - 1 && is_quote(#[trigger] s@[5 + j]);
        assert(av@[j] == s@[5 + j]);
    }
    let version = quoted_value_x(av);
    let encoding = if kb == 0 {
        None
    } else {
        let bv = slice_subrange(s, 5 + ka, 5 + ka + kb);
        proof {
            let j = choose|j: int| 0 <= j < kb - 1 && is_quote(#[trigger] s@[5 + ka + j]);
            assert(bv@[j] == s@[5 + ka + j]);
        }
        Some(quoted_value_x(bv))
    };
    let standalone = if kc == 0 {
        None
    } else {
        let cv = slice_subrange(s, 5 + ka + kb, 5 + ka + kb + kc);
        proof {
            let j = choose|j: int| 0 <= j < kc - 1 && is_quote(#[trigger] s@[5 + ka + kb + j]);
            assert(cv@[j] == s@[5 + ka + kb + j]);
        }
        let v = quoted_value_x(cv);
        let yes: [u32; 3] = [0x79, 0x65, 0x73];
        proof {
            reveal_strlit("yes");
            assert(yes@ =~= str("yes"));
        }
        Some(seq_eq(v.as_slice(), yes.as_slice()))
    };
    let r = XmlDeclX { version, encoding, standalone };
    proof {
        reveal(decl_values_at);
        let rr = s@.subrange(5, s@.len() as int);
        assert(rr.subrange(0, ka as int) =~= av@);
        if kb > 0 {
            assert(rr.subrange(ka as int, ka + kb) =~= s@.subrange(5 + ka, 5 + ka + kb));
        }
        if kc > 0 {
            assert(rr.subrange(ka + kb, ka + kb + kc) =~= s@.subrange(5 + ka + kb, 5 + ka + kb + kc));
        }
        assert(decl_v(r) == decl_values_at(s@, ka as int, kb as int, kc as int));
    }
    r
}
// --- Traces and languages ------------------------------------------------------------------------

/// A suffix of PI content is PI content.
proof fn lemma_pi_content_suffix(w: Seq<u32>, f: int)
    requires
        pi_content()(w),
        0 <= f <= w.len(),
    ensures
        pi_content()(w.subrange(f, w.len() as int)),
{
    reveal_strlit("?>");
    let t = str("?>");
    assert(t =~= seq![0x3Fu32, 0x3E]);
    let v = w.subrange(f, w.len() as int);
    crate::interp::grammar::lemma_star_without(any_char(), t, w);
    crate::interp::grammar::lemma_star_without(any_char(), t, v);
    assert forall|q: int| 0 <= q < v.len() implies any_char()(#[trigger] v[q]) by {
        assert(v[q] == w[q + f]);
    }
    if crate::interp::grammar::contains(v, t) {
        let k = choose|k: int| 0 <= k && k + t.len() <= v.len() && #[trigger] v.subrange(k, k + t.len()) == t;
        assert(w.subrange(k + f, k + f + t.len()) =~= v.subrange(k, k + t.len()));
    }
}

/// Every [16] `PI` has a target and content (`pi_parts`): the white space after the target goes
/// as far as it can, and the rest is still PI content.
pub proof fn lemma_pi_has_parts(x: Seq<u32>)
    requires
        p_pi()(x),
    ensures
        exists|t: Seq<u32>, c: Seq<u32>| #[trigger] pi_parts(x, t, c),
{
    reveal_strlit("<?");
    reveal_strlit("?>");
    let tc = cat(p_pi_target(), opt(cat(p_s(), pi_content())));
    crate::interp::grammar::lemma_delimited(str("<?"), tc, str("?>"), x);
    let n = x.len() - 2;
    let y = x.subrange(2, n);
    let i = choose|i: int| 0 <= i <= y.len() && p_pi_target()(y.subrange(0, i)) && opt(cat(p_s(), pi_content()))(y.subrange(i, y.len() as int));
    let t = x.subrange(2, i + 2);
    assert(y.subrange(0, i) =~= t);
    let z = y.subrange(i, y.len() as int);
    if z.len() == 0 {
        let c = x.subrange(n, n);
        assert(pi_parts(x, t, c));
    } else {
        let k = choose|k: int| 0 <= k <= z.len() && p_s()(z.subrange(0, k)) && pi_content()(z.subrange(k, z.len() as int));
        let w = z.subrange(k, z.len() as int);
        lemma_fns_index(w);
        let f = fns_index(w);
        lemma_pi_content_suffix(w, f);
        let j = i + 2 + k + f;
        let c = x.subrange(j, n);
        assert(w.subrange(f, w.len() as int) =~= c);
        lemma_plus_class(space(), z.subrange(0, k));
        let sp = x.subrange(i + 2, j);
        assert forall|q: int| 0 <= q < sp.len() implies space()(#[trigger] sp[q]) by {
            if q < k {
                assert(sp[q] == z.subrange(0, k)[q]);
            } else {
                assert(sp[q] == w[q - k]);
            }
        }
        lemma_plus_class(space(), sp);
        if j < n {
            assert(x[j] == w[f]);
        }
        assert(pi_parts(x, t, c));
    }
}

/// Every [27] `Misc` string has a trace.
proof fn lemma_misc_has_trace(z: Seq<u32>)
    requires
        p_misc()(z),
    ensures
        exists|o: Seq<RawNode>| #[trigger] misc_t()(z, o),
{
    if p_comment()(z) {
        assert(misc_t()(z, comment_leaf()(z)));
    } else if p_pi()(z) {
        lemma_pi_has_parts(z);
        let (t, c) = choose|t: Seq<u32>, c: Seq<u32>| #[trigger] pi_parts(z, t, c);
        assert(pi_leaf()(z, seq![RawNode::Pi(t, c)]));
        assert(misc_t()(z, seq![RawNode::Pi(t, c)]));
    } else {
        assert(misc_t()(z, Seq::<RawNode>::empty()));
    }
}

/// Every string of [27] `Misc*` has a trace of `misc_t`.
pub proof fn lemma_misc_star_has_trace(u: Seq<u32>)
    requires
        star(p_misc())(u),
    ensures
        exists|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), u, r),
    decreases u.len(),
{
    if u.len() == 0 {
        assert(in_t_star(misc_t(), u, Seq::<RawNode>::empty()));
    } else {
        let i = choose|i: int| 1 <= i <= u.len() && #[trigger] p_misc()(u.subrange(0, i)) && in_star(p_misc(), u.subrange(i, u.len() as int));
        let rest = u.subrange(i, u.len() as int);
        lemma_misc_star_has_trace(rest);
        let r2 = choose|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), rest, r);
        lemma_misc_has_trace(u.subrange(0, i));
        let o = choose|o: Seq<RawNode>| #[trigger] misc_t()(u.subrange(0, i), o);
        let r = o + r2;
        assert(r.subrange(0, o.len() as int) =~= o);
        assert(r.subrange(o.len() as int, r.len() as int) =~= r2);
        assert(in_t_star(misc_t(), u, r));
    }
}

/// The strings of `misc_t` are [27] `Misc`.
proof fn lemma_misc_tl()
    ensures
        tl(misc_t(), p_misc()),
{
    assert forall|z: Seq<u32>, o: Seq<RawNode>| #[trigger] misc_t()(z, o) implies p_misc()(z) by {}
}

/// A string with a trace of `misc_t*` is in [27] `Misc*`.
pub proof fn lemma_misc_trace_star(u: Seq<u32>, r: Seq<RawNode>)
    requires
        in_t_star(misc_t(), u, r),
    ensures
        star(p_misc())(u),
{
    lemma_misc_tl();
    lemma_tl_star_at(misc_t(), p_misc(), u, r);
}

/// Executable: the comments and PIs of a run of [27] `Misc` that `u` is.
pub fn misc_run_of(u: &[u32]) -> (v: Vec<MiscX>)
    requires
        star(p_misc())(u@),
    ensures
        exists|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), u@, r) && miscs_xv(v@) == miscs_of(r),
        forall|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), u@, r) ==> miscs_xv(v@) == miscs_of(r),
{
    proof {
        lemma_misc_star_has_trace(u@);
    }
    match misc_run(u) {
        Some(v) => v,
        None => {
            proof {
                let r = choose|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), u@, r);
            }
            Vec::new()
        },
    }
}

// --- The prolog's parts ---------------------------------------------------------------------------

/// Whether `tail_start` starts at `b` in `t`: the document type declaration or the document
/// element.
fn tail_at(t: &[u32], b: usize) -> (r: bool)
    requires
        b <= t@.len(),
    ensures
        r ==> starts(tail_start(), t@, b as int),
        r == (b + 1 < t@.len() && t@[b as int] == 0x3C && ((b + 2 < t@.len() && t@[b + 1] == 0x21 && t@[b + 2] == 0x44)
            || name_start_char()(t@[b + 1]))),
{
    let r = !t.is_empty() && b < t.len() - 1 && t[b] == 0x3C && ((b < t.len() - 2 && t[b + 1] == 0x21 && t[b + 2] == 0x44) || is_name_start_char(t[b + 1]));
    proof {
        if r {
            let e = if b + 3 <= t@.len() { b + 3 } else { b + 2 };
            let u = t@.subrange(b as int, e as int);
            assert(u[0] == t@[b as int] && u[1] == t@[b + 1]);
            if e == b + 3 {
                assert(u[2] == t@[b + 2]);
            }
            assert(tail_start()(u));
            crate::interp::unique::lemma_starts(tail_start(), t@, b as int, e as int);
        }
    }
    r
}

/// Executable: the parts of the prolog before the document element at `i` (`prolog_parts`), with
/// the internal subset `x`: the end of the XML declaration, and the start and end of the document
/// type declaration. There are no others (`split::lemma_prolog_parts_unique`).
#[allow(unused_variables)]
pub fn prolog_positions(t: &[u32], x: &[u32], i: usize) -> (p: (usize, usize, usize))
    requires
        i + 1 < t@.len(),
        t@[i as int] == 0x3C && name_start_char()(t@[i + 1]),
        prolog_with(x@)(t@.subrange(0, i as int)),
    ensures
        prolog_parts(x@, t@, i as int, (p.0 as int, p.1 as int, p.2 as int)),
{
    let ghost q = lemma_prolog_parts(x@, t@, i as int);
    len_below_max(t);
    // The XML declaration.
    let xt = w_xml_decl(t, 0);
    let a = match first_end(&xt, 0) {
        Some(k) => {
            proof {
                lemma_prolog_decl_at(x@, t@, i as int, q, k as int);
            }
            k
        },
        None => {
            proof {
                if q.0 > 0 {
                    assert(xt@[q.0]);
                }
            }
            0
        },
    };
    // `Misc*`, up to the document type declaration or the document element.
    let m = w_star_misc(t, a);
    proof {
        lemma_prolog_doctype_at(x@, t@, i as int, q);
        assert(m@[q.1]);
    }
    let mut b = a;
    while !(m.get(b) && tail_at(t, b))
        invariant
            a as int == q.0,
            q.0 <= b <= q.1,
            q.1 <= i,
            i + 1 < t@.len(),
            m@.len() == t@.len() + 1,
            m@[q.1],
            is_ends(t@, a as int, star(p_misc()), m@),
            q.1 + 1 < t@.len() && t@[q.1] == 0x3C && ((q.1 + 2 < t@.len() && t@[q.1 + 1] == 0x21 && t@[q.1 + 2] == 0x44) || name_start_char()(t@[q.1 + 1])),
        decreases q.1 - b,
    {
        b += 1;
    }
    proof {
        lemma_prolog_misc_at(x@, t@, i as int, q, b as int);
    }
    // The document type declaration, if any.
    let c = if t[b + 1] == 0x21 {
        let lx = is_int_subset(x);
        let d = w_doctypedecl_with(t, b, x, lx);
        proof {
            lemma_prolog_doctype_at(x@, t@, i as int, q);
            assert(q.2 > q.1);
            assert(d@[q.2]);
        }
        match first_end(&d, b) {
            Some(k) => k,
            None => {
                proof {
                    assert(!d@[q.2]);
                }
                b
            },
        }
    } else {
        b
    };
    (a, b, c)
}

// --- The document ---------------------------------------------------------------------------------

/// A [23] `XMLDecl` with values is a [23] `XMLDecl`.
#[verifier::spinoff_prover]
proof fn lemma_decl_of_grammar(s: Seq<u32>, d: XmlDeclaration)
    requires
        xml_decl_of(s, d),
    ensures
        p_xml_decl()(s),
{
    hide(p_version_info);
    hide(p_encoding_decl);
    hide(p_sd_decl);
    hide(p_s);
    reveal_strlit("<?xml");
    reveal_strlit("?>");
    let (a, b, c, e) = choose|a: Seq<u32>, b: Seq<u32>, c: Seq<u32>, e: Seq<u32>|
        #![trigger p_version_info()(a), opt(p_encoding_decl())(b), opt(p_sd_decl())(c), opt(p_s())(e)]
        s == str("<?xml") + a + b + c + e + str("?>") && p_version_info()(a) && opt(p_encoding_decl())(b) && opt(p_sd_decl())(c)
            && opt(p_s())(e) && d.version == quoted_value(a) && d.encoding == (if b.len() == 0 {
            None
        } else {
            Some(quoted_value(b))
        }) && d.standalone == (if c.len() == 0 {
            None
        } else {
            Some(quoted_value(c) == str("yes"))
        });
    let t5 = str("?>");
    let t4 = e + t5;
    let t3 = c + t4;
    let t2 = b + t3;
    let t1 = a + t2;
    assert(t4.subrange(0, e.len() as int) =~= e && t4.subrange(e.len() as int, t4.len() as int) =~= t5);
    assert(cat(opt(p_s()), lit(t5))(t4));
    assert(t3.subrange(0, c.len() as int) =~= c && t3.subrange(c.len() as int, t3.len() as int) =~= t4);
    assert(cat(opt(p_sd_decl()), cat(opt(p_s()), lit(t5)))(t3));
    assert(t2.subrange(0, b.len() as int) =~= b && t2.subrange(b.len() as int, t2.len() as int) =~= t3);
    assert(cat(opt(p_encoding_decl()), cat(opt(p_sd_decl()), cat(opt(p_s()), lit(t5))))(t2));
    assert(t1.subrange(0, a.len() as int) =~= a && t1.subrange(a.len() as int, t1.len() as int) =~= t2);
    assert(s =~= str("<?xml") + t1);
    assert(s.subrange(0, 5) =~= str("<?xml") && s.subrange(5, s.len() as int) =~= t1);
}

/// The positions of a `prolog_model` reading are the prolog's parts.
#[verifier::spinoff_prover]
proof fn lemma_prolog_model_parts(x: Seq<u32>, t: Seq<u32>, i: int, d: Option<XmlDeclaration>, ms: Seq<RawNode>) -> (res: (
    int,
    int,
    int,
    Seq<RawNode>,
    Seq<RawNode>,
))
    requires
        0 <= i <= t.len(),
        prolog_model(x, t.subrange(0, i), d, ms),
    ensures
        prolog_parts(x, t, i, (res.0, res.1, res.2)),
        match d {
            None => res.0 == 0,
            Some(dd) => xml_decl_of(t.subrange(0, res.0), dd),
        },
        in_t_star(misc_t(), t.subrange(res.0, res.1), res.3),
        res.2 > res.1 ==> in_t_star(misc_t(), t.subrange(res.2, i), res.4),
        res.2 == res.1 ==> res.4 == Seq::<RawNode>::empty(),
        ms == res.3 + res.4,
{
    hide(xml_decl_of);
    hide(doctypedecl_with);
    hide(p_misc);
    let pr = t.subrange(0, i);
    let (a, b, c, m1, m2) = choose|a: int, b: int, c: int, m1: Seq<RawNode>, m2: Seq<RawNode>|
        #![trigger t_star(misc_t())(pr.subrange(a, b), m1), t_star(misc_t())(pr.subrange(c, pr.len() as int), m2)]
        0 <= a <= b <= c <= pr.len() && match d {
            None => a == 0,
            Some(d) => xml_decl_of(pr.subrange(0, a), d),
        } && t_star(misc_t())(pr.subrange(a, b), m1) && ((doctypedecl_with(x)(pr.subrange(b, c)) && t_star(misc_t())(
            pr.subrange(c, pr.len() as int),
            m2,
        )) || (b == c && c == pr.len() && empty_when_empty(x)(Seq::empty()) && m2 == Seq::<RawNode>::empty())) && ms == m1 + m2;
    assert(pr.subrange(0, a) =~= t.subrange(0, a));
    assert(pr.subrange(a, b) =~= t.subrange(a, b));
    assert(pr.subrange(b, c) =~= t.subrange(b, c));
    assert(pr.subrange(c, pr.len() as int) =~= t.subrange(c, i));
    match d {
        None => {
            assert(t.subrange(0, 0).len() == 0);
        },
        Some(dd) => {
            lemma_decl_of_grammar(t.subrange(0, a), dd);
        },
    }
    lemma_misc_trace_star(t.subrange(a, b), m1);
    if doctypedecl_with(x)(pr.subrange(b, c)) {
        crate::interp::split::lemma_doctype_nonempty(x, pr.subrange(b, c));
        assert(c > b);
        lemma_misc_trace_star(t.subrange(c, i), m2);
    }
    (a, b, c, m1, m2)
}

/// An optional XML declaration's values.
pub open spec fn decl_ov(o: Option<XmlDeclX>) -> Option<XmlDeclaration> {
    match o {
        Some(d) => Some(decl_v(d)),
        None => None,
    }
}

/// An executable document: its XML declaration, the comments and PIs before and after its
/// document element, and the document element as events (`namespaces::ser_mnode`).
pub struct DocumentX {
    pub xml_declaration: Option<XmlDeclX>,
    pub misc_before: Vec<MiscX>,
    pub root: Vec<MEventX>,
    pub misc_after: Vec<MiscX>,
}

/// `r` stands for the document `d`.
pub open spec fn doc_ok(r: DocumentX, d: Document) -> bool {
    &&& decl_ov(r.xml_declaration) == d.xml_declaration
    &&& miscs_xv(r.misc_before@) == d.misc_before_root
    &&& mevs(r.root@) == ser_mnode(Node::Element(d.root))
    &&& miscs_xv(r.misc_after@) == d.misc_after_root
}

/// What the document reader found, in `t = le_norm(s)`: the split `(x, i, j)` at the document
/// element, the prolog's parts `(a, b, c)`, the XML declaration's values `xd`, and the traces of the
/// three runs of `Misc`.
pub open spec fn doc_found(
    s: Seq<u32>,
    x: Seq<u32>,
    i: int,
    j: int,
    a: int,
    b: int,
    c: int,
    xd: Option<XmlDeclaration>,
    r1: Seq<RawNode>,
    r2: Seq<RawNode>,
    ra: Seq<RawNode>,
) -> bool {
    let t = le_norm(s);
    &&& doc_split_raw(t, x, i, j)
    &&& p_element()(t.subrange(i, j))
    &&& i + 1 < t.len() && t[i] == 0x3C && name_start_char()(t[i + 1])
    &&& prolog_parts(x, t, i, (a, b, c))
    &&& (a == 0 <==> xd is None)
    &&& a > 0 ==> xml_decl_of(t.subrange(0, a), xd->Some_0)
    &&& in_t_star(misc_t(), t.subrange(a, b), r1)
    &&& c > b ==> in_t_star(misc_t(), t.subrange(c, i), r2)
    &&& c == b ==> r2 == Seq::<RawNode>::empty()
    &&& in_t_star(misc_t(), t.subrange(j, t.len() as int), ra)
}

/// A reading of the prolog, from its parts.
#[verifier::spinoff_prover]
proof fn lemma_prolog_model_intro(
    x: Seq<u32>,
    pr: Seq<u32>,
    a: int,
    b: int,
    c: int,
    xd: Option<XmlDeclaration>,
    r1: Seq<RawNode>,
    r2: Seq<RawNode>,
)
    requires
        0 <= a <= b <= c <= pr.len(),
        match xd {
            None => a == 0,
            Some(d) => xml_decl_of(pr.subrange(0, a), d),
        },
        t_star(misc_t())(pr.subrange(a, b), r1),
        (doctypedecl_with(x)(pr.subrange(b, c)) && t_star(misc_t())(pr.subrange(c, pr.len() as int), r2)) || (b == c && c == pr.len()
            && empty_when_empty(x)(Seq::empty()) && r2 == Seq::<RawNode>::empty()),
    ensures
        prolog_model(x, pr, xd, r1 + r2),
{
    hide(xml_decl_of);
    hide(doctypedecl_with);
    assert(t_star(misc_t())(pr.subrange(c, pr.len() as int), r2) == t_star(misc_t())(pr.subrange(c, pr.len() as int), r2));
}

/// What the reader found is a reading of the document.
#[verifier::spinoff_prover]
pub proof fn lemma_doc_exists(
    s: Seq<u32>,
    x: Seq<u32>,
    i: int,
    j: int,
    a: int,
    b: int,
    c: int,
    xd: Option<XmlDeclaration>,
    r1: Seq<RawNode>,
    r2: Seq<RawNode>,
    ra: Seq<RawNode>,
    e: RawElement,
)
    requires
        doc_found(s, x, i, j, a, b, c, xd, r1, r2, ra),
        doc_tree(s, e),
    ensures
        doc_model(
            s,
            Document { xml_declaration: xd, misc_before_root: miscs_of(r1 + r2), root: ns_root(e), misc_after_root: miscs_of(ra) },
        ),
{
    hide(xml_decl_of);
    hide(doctypedecl_with);
    hide(doc_tree);
    hide(p_element);
    let t = le_norm(s);
    let pr = t.subrange(0, i);
    assert(pr.subrange(0, a) =~= t.subrange(0, a));
    assert(pr.subrange(a, b) =~= t.subrange(a, b));
    assert(pr.subrange(b, c) =~= t.subrange(b, c));
    assert(pr.subrange(c, pr.len() as int) =~= t.subrange(c, i));
    if c == b {
        assert(c == pr.len());
        assert(empty_when_empty(x)(Seq::<u32>::empty()));
    }
    assert(t_star(misc_t())(pr.subrange(a, b), r1));
    let dok = match xd {
        None => a == 0,
        Some(dd) => xml_decl_of(pr.subrange(0, a), dd),
    };
    assert(dok);
    if c > b {
        assert(doctypedecl_with(x)(pr.subrange(b, c)));
        assert(t_star(misc_t())(pr.subrange(c, pr.len() as int), r2));
    } else {
        assert(b == c && c == pr.len() && empty_when_empty(x)(Seq::empty()) && r2 == Seq::<RawNode>::empty());
    }
    assert(0 <= a <= b <= c <= pr.len());
    lemma_prolog_model_intro(x, pr, a, b, c, xd, r1, r2);
    assert(t_star(misc_t())(t.subrange(j, t.len() as int), ra));
}

/// Every reading of the document has what the reader found.
#[verifier::spinoff_prover]
proof fn lemma_doc_unique(
    s: Seq<u32>,
    x: Seq<u32>,
    i: int,
    j: int,
    a: int,
    b: int,
    c: int,
    xd: Option<XmlDeclaration>,
    r1: Seq<RawNode>,
    r2: Seq<RawNode>,
    ra: Seq<RawNode>,
    d: Document,
) -> (e: RawElement)
    requires
        doc_found(s, x, i, j, a, b, c, xd, r1, r2, ra),
        forall|d2: XmlDeclaration| #[trigger] xml_decl_of(le_norm(s).subrange(0, a), d2) ==> Some(d2) == xd,
        forall|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), le_norm(s).subrange(a, b), r) ==> miscs_of(r) == miscs_of(r1),
        c > b ==> forall|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), le_norm(s).subrange(c, i), r) ==> miscs_of(r) == miscs_of(r2),
        forall|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), le_norm(s).subrange(j, le_norm(s).len() as int), r) ==> miscs_of(r) == miscs_of(ra),
        doc_model(s, d),
    ensures
        doc_tree(s, e),
        d == (Document { xml_declaration: xd, misc_before_root: miscs_of(r1 + r2), root: ns_root(e), misc_after_root: miscs_of(ra) }),
{
    hide(xml_decl_of);
    hide(doctypedecl_with);
    hide(doc_tree);
    let t = le_norm(s);
    let (x2, i2, j2, e, xd2, mb, ma) = choose|x2: Seq<u32>, i2: int, j2: int, e: RawElement, xd2: Option<XmlDeclaration>, mb: Seq<RawNode>, ma: Seq<RawNode>|
        #![trigger doc_split_raw(t, x2, i2, j2), doc_tree(s, e), prolog_model(x2, t.subrange(0, i2), xd2, mb), t_star(misc_t())(t.subrange(j2, t.len() as int), ma)]
        doc_split_raw(t, x2, i2, j2) && p_element()(t.subrange(i2, j2)) && doc_tree(s, e) && prolog_model(x2, t.subrange(0, i2), xd2, mb)
            && t_star(misc_t())(t.subrange(j2, t.len() as int), ma) && d == Document {
            xml_declaration: xd2,
            misc_before_root: miscs_of(mb),
            root: ns_root(e),
            misc_after_root: miscs_of(ma),
        };
    lemma_doc_split_unique(t, x, i, j, x2, i2, j2);
    let res = lemma_prolog_model_parts(x, t, i, xd2, mb);
    lemma_prolog_parts_unique(x, t, i, (a, b, c), (res.0, res.1, res.2));
    match xd2 {
        Some(dd) => {
            reveal(xml_decl_of);
            assert(a > 0);
        },
        None => {},
    }
    assert(miscs_of(mb) =~= miscs_of(res.3) + miscs_of(res.4));
    assert(miscs_of(r1 + r2) =~= miscs_of(r1) + miscs_of(r2));
    if c == b {
        assert(miscs_of(res.4) =~= miscs_of(r2));
    }
    e
}

/// `v` is the comments and PIs of the run of `Misc` `u`, the only ones (`misc_run_of`).
#[verifier::opaque]
pub open spec fn misc_ok(u: Seq<u32>, v: Seq<MiscX>) -> bool {
    &&& exists|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), u, r) && miscs_xv(v) == miscs_of(r)
    &&& forall|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), u, r) ==> miscs_xv(v) == miscs_of(r)
}

/// `d` is the values of the XML declaration `u`, the only ones (`xml_decl_values`).
#[verifier::opaque]
pub open spec fn decl_ok(u: Seq<u32>, d: XmlDeclX) -> bool {
    &&& xml_decl_of(u, decl_v(d))
    &&& forall|d2: XmlDeclaration| #[trigger] xml_decl_of(u, d2) ==> d2 == decl_v(d)
}

/// `misc_run_of`, with its result as `misc_ok`.
fn misc_ok_of(u: &[u32]) -> (v: Vec<MiscX>)
    requires
        star(p_misc())(u@),
    ensures
        misc_ok(u@, v@),
{
    let v = misc_run_of(u);
    proof {
        reveal(misc_ok);
    }
    v
}

/// `xml_decl_values`, with its result as `decl_ok`.
fn decl_ok_of(u: &[u32]) -> (d: XmlDeclX)
    requires
        p_xml_decl()(u@),
    ensures
        decl_ok(u@, d),
{
    let d = xml_decl_values(u);
    proof {
        reveal(decl_ok);
    }
    d
}

/// What the prolog's parts say about its pieces.
proof fn lemma_parts_facts(x: Seq<u32>, t: Seq<u32>, i: int, a: int, b: int, c: int)
    requires
        prolog_parts(x, t, i, (a, b, c)),
    ensures
        0 <= a <= b <= c <= i <= t.len(),
        a > 0 ==> p_xml_decl()(t.subrange(0, a)),
        star(p_misc())(t.subrange(a, b)),
        c > b ==> star(p_misc())(t.subrange(c, i)),
{
}

/// The document reader's result is the document: from what it found (the split, the prolog's parts,
/// the values of the XML declaration and the comments and PIs of the three `Misc` runs, each the
/// only one), `r` stands for a reading of `s` and for every reading.
#[verifier::spinoff_prover]
pub proof fn lemma_doc_reader(
    s: Seq<u32>,
    x: Seq<u32>,
    i: int,
    j: int,
    a: int,
    b: int,
    c: int,
    decl: Option<XmlDeclX>,
    v1: Seq<MiscX>,
    v2: Seq<MiscX>,
    va: Seq<MiscX>,
    e: RawElement,
    r: DocumentX,
)
    requires
        doc_split_raw(le_norm(s), x, i, j),
        p_element()(le_norm(s).subrange(i, j)),
        i + 1 < le_norm(s).len() && le_norm(s)[i] == 0x3C && name_start_char()(le_norm(s)[i + 1]),
        prolog_parts(x, le_norm(s), i, (a, b, c)),
        a == 0 <==> decl is None,
        a > 0 ==> decl_ok(le_norm(s).subrange(0, a), decl->Some_0),
        misc_ok(le_norm(s).subrange(a, b), v1),
        c > b ==> misc_ok(le_norm(s).subrange(c, i), v2),
        c == b ==> v2.len() == 0,
        misc_ok(le_norm(s).subrange(j, le_norm(s).len() as int), va),
        doc_tree(s, e),
        forall|e2: RawElement| #[trigger] doc_tree(s, e2) ==> mevs(r.root@) == ser_mnode(Node::Element(ns_root(e2))),
        r.xml_declaration == decl,
        r.misc_before@ == v1 + v2,
        r.misc_after@ == va,
    ensures
        exists|d: Document| #[trigger] doc_model(s, d) && doc_ok(r, d),
        forall|d: Document| #[trigger] doc_model(s, d) ==> doc_ok(r, d),
{
    hide(doc_model);
    hide(doc_tree);
    hide(xml_decl_of);
    reveal(misc_ok);
    reveal(decl_ok);
    let t = le_norm(s);
    let r1 = choose|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), t.subrange(a, b), r) && miscs_xv(v1) == miscs_of(r);
    let r2 = if c > b {
        choose|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), t.subrange(c, i), r) && miscs_xv(v2) == miscs_of(r)
    } else {
        Seq::<RawNode>::empty()
    };
    let ra = choose|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), t.subrange(j, t.len() as int), r) && miscs_xv(va) == miscs_of(r);
    let xd = decl_ov(decl);
    if c == b {
        assert(miscs_xv(v2) =~= miscs_of(r2));
    }
    assert(miscs_xv(v1 + v2) =~= miscs_xv(v1) + miscs_xv(v2));
    assert(miscs_of(r1 + r2) =~= miscs_of(r1) + miscs_of(r2));
    assert(doc_found(s, x, i, j, a, b, c, xd, r1, r2, ra));
    let d0 = Document { xml_declaration: xd, misc_before_root: miscs_of(r1 + r2), root: ns_root(e), misc_after_root: miscs_of(ra) };
    lemma_doc_exists(s, x, i, j, a, b, c, xd, r1, r2, ra, e);
    assert(doc_ok(r, d0));
    assert forall|d: Document| #[trigger] doc_model(s, d) implies doc_ok(r, d) by {
        if a > 0 {
            assert forall|d2: XmlDeclaration| #[trigger] xml_decl_of(t.subrange(0, a), d2) implies Some(d2) == xd by {}
        } else {
            assert forall|d2: XmlDeclaration| #[trigger] xml_decl_of(t.subrange(0, a), d2) implies Some(d2) == xd by {
                reveal(xml_decl_of);
                reveal_strlit("<?xml");
                let (a2, b2, c2, e2) = choose|a2: Seq<u32>, b2: Seq<u32>, c2: Seq<u32>, e2: Seq<u32>|
                    #![trigger p_version_info()(a2), opt(p_encoding_decl())(b2), opt(p_sd_decl())(c2), opt(p_s())(e2)]
                    t.subrange(0, a) == str("<?xml") + a2 + b2 + c2 + e2 + str("?>") && p_version_info()(a2) && opt(p_encoding_decl())(b2)
                        && opt(p_sd_decl())(c2) && opt(p_s())(e2) && d2.version == quoted_value(a2) && d2.encoding == (if b2.len() == 0 {
                        None
                    } else {
                        Some(quoted_value(b2))
                    }) && d2.standalone == (if c2.len() == 0 {
                        None
                    } else {
                        Some(quoted_value(c2) == str("yes"))
                    });
            }
        }
        let e2 = lemma_doc_unique(s, x, i, j, a, b, c, xd, r1, r2, ra, d);
    }
}

/// Executable: the document `s` as a `model::Document` (`doc_model`), the only one, with the tree
/// read within the fuel bounds `f` and `fa` (`doctree::doc_tree_events`). `None` exactly when the
/// builder finds no tree within them. Like the tree's builder, it is for a document whose expansion
/// is within budget (decision 0012, point 7).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub fn document_model(s: &[u32], f: usize, fa: usize) -> (r: Option<DocumentX>)
    ensures
        r is Some ==> exists|d: Document| #[trigger] doc_model(s@, d) && doc_ok(r->Some_0, d),
        r is Some ==> forall|d: Document| #[trigger] doc_model(s@, d) ==> doc_ok(r->Some_0, d),
        r is Some ==> exists|e: RawElement| #[trigger] doc_tree_l(s@, f as nat, fa as nat, e),
        r is None ==> forall|e: RawElement| !#[trigger] doc_tree_l(s@, f as nat, fa as nat, e),
{
    hide(doc_model);
    hide(doc_tree);
    hide(xml_decl_of);
    hide(prolog_parts);
    hide(doc_split_raw);
    hide(crate::params::dtd_read);
    let (t, x0, i, j, ev) = match doc_tree_parts(s, f, fa) {
        Some(p) => p,
        None => {
            return None;
        },
    };
    let root = ns_events(ev.as_slice());
    let ghost e = choose|e: RawElement| #[trigger] doc_tree(s@, e) && doc_tree_l(s@, f as nat, fa as nat, e) && evs(ev@) == ser_node(RawNode::Element(e));
    proof {
        reveal(split_at_element);
        reveal(doc_split_raw);
        assert(0 <= i <= j <= t@.len());
        assert(prolog_with(x0@)(t@.subrange(0, i as int)));
        assert(star(p_misc())(t@.subrange(j as int, t@.len() as int)));
        lemma_elem_start(t@, i as int, j as int);
    }
    let (a, b, c) = prolog_positions(t.as_slice(), x0.as_slice(), i);
    proof {
        lemma_parts_facts(x0@, t@, i as int, a as int, b as int, c as int);
    }
    let decl = if a > 0 {
        Some(decl_ok_of(slice_subrange(t.as_slice(), 0, a)))
    } else {
        None
    };
    let m1 = misc_ok_of(slice_subrange(t.as_slice(), a, b));
    let mut m2: Vec<MiscX> = if c > b {
        misc_ok_of(slice_subrange(t.as_slice(), c, i))
    } else {
        Vec::new()
    };
    let after = misc_ok_of(slice_subrange(t.as_slice(), j, t.len()));
    let ghost v1 = m1@;
    let ghost v2 = m2@;
    let mut before = m1;
    before.append(&mut m2);
    let r = DocumentX { xml_declaration: decl, misc_before: before, root, misc_after: after };
    proof {
        lemma_doc_reader(s@, x0@, i as int, j as int, a as int, b as int, c as int, decl, v1, v2, after@, e, r);
    }
    Some(r)
}

// --- The comments and PIs around the document element, without the tree --------------------------

/// The comments and PIs before (`v1 + v2`) and after (`va`) the document element, read from the
/// prolog's parts and the trailing `Misc*`, are those of every `model::Document` of `s`.
#[verifier::spinoff_prover]
proof fn lemma_misc_reader(
    s: Seq<u32>,
    x: Seq<u32>,
    i: int,
    j: int,
    a: int,
    b: int,
    c: int,
    decl: Option<XmlDeclX>,
    v1: Seq<MiscX>,
    v2: Seq<MiscX>,
    va: Seq<MiscX>,
)
    requires
        doc_split_raw(le_norm(s), x, i, j),
        p_element()(le_norm(s).subrange(i, j)),
        i + 1 < le_norm(s).len() && le_norm(s)[i] == 0x3C && name_start_char()(le_norm(s)[i + 1]),
        prolog_parts(x, le_norm(s), i, (a, b, c)),
        a == 0 <==> decl is None,
        a > 0 ==> decl_ok(le_norm(s).subrange(0, a), decl->Some_0),
        misc_ok(le_norm(s).subrange(a, b), v1),
        c > b ==> misc_ok(le_norm(s).subrange(c, i), v2),
        c == b ==> v2.len() == 0,
        misc_ok(le_norm(s).subrange(j, le_norm(s).len() as int), va),
    ensures
        forall|d: Document| #[trigger] doc_model(s, d) ==> d.misc_before_root == miscs_xv(v1 + v2) && d.misc_after_root == miscs_xv(va),
        (exists|e: RawElement| #[trigger] doc_tree(s, e)) ==> exists|d: Document| #[trigger] doc_model(s, d),
{
    hide(doc_model);
    hide(doc_tree);
    hide(xml_decl_of);
    reveal(misc_ok);
    reveal(decl_ok);
    let t = le_norm(s);
    let r1 = choose|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), t.subrange(a, b), r) && miscs_xv(v1) == miscs_of(r);
    let r2 = if c > b {
        choose|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), t.subrange(c, i), r) && miscs_xv(v2) == miscs_of(r)
    } else {
        Seq::<RawNode>::empty()
    };
    let ra = choose|r: Seq<RawNode>| #[trigger] in_t_star(misc_t(), t.subrange(j, t.len() as int), r) && miscs_xv(va) == miscs_of(r);
    let xd = decl_ov(decl);
    if c == b {
        assert(miscs_xv(v2) =~= miscs_of(r2));
    }
    assert(miscs_xv(v1 + v2) =~= miscs_xv(v1) + miscs_xv(v2));
    assert(miscs_of(r1 + r2) =~= miscs_of(r1) + miscs_of(r2));
    assert(doc_found(s, x, i, j, a, b, c, xd, r1, r2, ra));
    if exists|e: RawElement| #[trigger] doc_tree(s, e) {
        let e = choose|e: RawElement| #[trigger] doc_tree(s, e);
        lemma_doc_exists(s, x, i, j, a, b, c, xd, r1, r2, ra, e);
    }
    assert forall|d: Document| #[trigger] doc_model(s, d) implies d.misc_before_root == miscs_xv(v1 + v2) && d.misc_after_root == miscs_xv(va) by {
        if a > 0 {
            assert forall|d2: XmlDeclaration| #[trigger] xml_decl_of(t.subrange(0, a), d2) implies Some(d2) == xd by {}
        } else {
            assert forall|d2: XmlDeclaration| #[trigger] xml_decl_of(t.subrange(0, a), d2) implies Some(d2) == xd by {
                reveal(xml_decl_of);
                reveal_strlit("<?xml");
                let (a2, b2, c2, e2) = choose|a2: Seq<u32>, b2: Seq<u32>, c2: Seq<u32>, e2: Seq<u32>|
                    #![trigger p_version_info()(a2), opt(p_encoding_decl())(b2), opt(p_sd_decl())(c2), opt(p_s())(e2)]
                    t.subrange(0, a) == str("<?xml") + a2 + b2 + c2 + e2 + str("?>") && p_version_info()(a2) && opt(p_encoding_decl())(b2)
                        && opt(p_sd_decl())(c2) && opt(p_s())(e2) && d2.version == quoted_value(a2) && d2.encoding == (if b2.len() == 0 {
                        None
                    } else {
                        Some(quoted_value(b2))
                    }) && d2.standalone == (if c2.len() == 0 {
                        None
                    } else {
                        Some(quoted_value(c2) == str("yes"))
                    });
            }
        }
        let e2 = lemma_doc_unique(s, x, i, j, a, b, c, xd, r1, r2, ra, d);
    }
}

/// Executable: the comments and PIs before and after the document element of `s`, as every
/// `model::Document` of `s` has them (`doc_model`), read without the tree. `t` is `le_norm(s)` and
/// `x0`, `i`, `j` its one split.
#[verifier::spinoff_prover]
pub fn doc_miscs(Ghost(s): Ghost<Seq<u32>>, t: &[u32], x0: &[u32], i: usize, j: usize) -> (r: (Vec<MiscX>, Vec<MiscX>))
    requires
        t@ == le_norm(s),
        doc_split_raw(t@, x0@, i as int, j as int),
        p_element()(t@.subrange(i as int, j as int)),
    ensures
        forall|d: Document| #[trigger] doc_model(s, d) ==> d.misc_before_root == miscs_xv(r.0@) && d.misc_after_root == miscs_xv(r.1@),
        (exists|e: RawElement| #[trigger] doc_tree(s, e)) ==> exists|d: Document| #[trigger] doc_model(s, d),
{
    hide(doc_model);
    hide(doc_tree);
    hide(xml_decl_of);
    hide(prolog_parts);
    hide(doc_split_raw);
    hide(crate::params::dtd_read);
    proof {
        reveal(split_at_element);
        reveal(doc_split_raw);
        assert(0 <= i <= j <= t@.len());
        assert(prolog_with(x0@)(t@.subrange(0, i as int)));
        assert(star(p_misc())(t@.subrange(j as int, t@.len() as int)));
        lemma_elem_start(t@, i as int, j as int);
    }
    let (a, b, c) = prolog_positions(t, x0, i);
    proof {
        lemma_parts_facts(x0@, t@, i as int, a as int, b as int, c as int);
    }
    let _decl = if a > 0 {
        Some(decl_ok_of(slice_subrange(t, 0, a)))
    } else {
        None
    };
    let m1 = misc_ok_of(slice_subrange(t, a, b));
    let mut m2: Vec<MiscX> = if c > b {
        misc_ok_of(slice_subrange(t, c, i))
    } else {
        Vec::new()
    };
    let after = misc_ok_of(slice_subrange(t, j, t.len()));
    let ghost v1 = m1@;
    let ghost v2 = m2@;
    let mut before = m1;
    before.append(&mut m2);
    proof {
        lemma_misc_reader(s, x0@, i as int, j as int, a as int, b as int, c as int, _decl, v1, v2, after@);
        assert(before@ == v1 + v2);
    }
    (before, after)
}


/// Executable: the target of every PI among the comments and PIs `ms` is an `NCName`
/// (`namespaces::misc_pi_targets`).
#[allow(clippy::collapsible_if)]
pub fn misc_pi_targets_x(ms: &[MiscX]) -> (r: bool)
    ensures
        r == misc_pi_targets(miscs_xv(ms@)),
{
    let ghost mv = miscs_xv(ms@);
    let mut i: usize = 0;
    while i < ms.len()
        invariant
            mv == miscs_xv(ms@),
            i <= ms@.len(),
            forall|k: int| 0 <= k < i ==> match #[trigger] mv[k] {
                Misc::ProcessingInstruction { target, data } => ns_p_nc_name()(target),
                _ => true,
            },
        decreases ms@.len() - i,
    {
        proof {
            assert(mv[i as int] == misc_xv(ms@[i as int]));
        }
        if let MiscX::Pi(t, _) = &ms[i] {
            if !is_nc_name(t.as_slice()) {
                return false;
            }
        }
        i += 1;
    }
    true
}

} // verus!
