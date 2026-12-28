//! The attribute definitions of an attribute-list declaration (XML 1.0 (Fifth Edition) §3.3,
//! productions [52] and [53]; decision 0018, step 6c), for part (B) of
//! `OUT-OF-SCOPE-UNREAD-ENTITY`: which attributes a declaration declares
//! (`normalize::attlist_declares`) and which default values its binding definitions give
//! (`defaults::attlist_default`). The declaration is read as a traced grammar whose trace is its
//! element type's name and the text of each `AttDef` (`dl_t`); any two traces of one string are
//! equal (`lemma_dl_u2`), so the walk's definitions are the spec's.

use crate::attlist::rec_type_default;
#[cfg(verus_only)]
use crate::attlist::{lemma_def_starts, type_default};
#[cfg(verus_only)]
use crate::attnames::{close_l, lemma_leaf_sub, rest_l};
#[cfg(verus_only)]
use crate::decls::{
    close_gt_l, lemma_close_gt_at, lemma_name_then, lemma_s_then, lemma_starts_not_name,
};
#[cfg(verus_only)]
use crate::element::starts_outside;
#[cfg(verus_only)]
use crate::lex::{cost_ok, longest_run, one_end};
use crate::lex::{has_at, rec_name, run_end};
#[cfg(verus_only)]
use crate::seq::*;
#[cfg(verus_only)]
use pruvo_xml_spec::attlist::p_att_def;
#[cfg(verus_only)]
use pruvo_xml_spec::attlist::p_attlist_decl;
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::defaults::whole;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::nothing;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::tagsuniq::{eq2, lemma_rcat_eq2};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treetags::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::*;
#[cfg(verus_only)]
use pruvo_xml_spec::names::{name_char, name_start_char, p_name_grammar};
#[cfg(verus_only)]
use pruvo_xml_spec::traced::*;
use vstd::prelude::*;

verus! {

/// `<!ATTLIST S`.
pub open spec fn hd_l() -> Lang {
    cat(lit(str("<!ATTLIST")), p_s())
}

/// An `AttDef`, traced as its text.
pub open spec fn adw_t() -> Traced<Seq<u32>> {
    t_lang(p_att_def(), whole())
}

/// [52] `AttlistDecl`, traced as its element type's name and its `AttDef`s' texts.
pub open spec fn dl_t() -> Traced<Seq<u32>> {
    t_cat(
        t_lang(hd_l(), nothing()),
        t_cat(t_lang(p_name_grammar(), whole()), t_cat(t_star(adw_t()), t_lang(close_l(), nothing()))),
    )
}

/// **Two traces of an `AttlistDecl` are equal.**
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_dl_u2()
    ensures
        tu2(dl_t(), dl_t(), anything(), eq2()),
{
    let nn = p_name_grammar();
    let r = eq2();
    let f = anything();
    let ad = p_att_def();
    lemma_rcat_eq2();
    lemma_runs();
    lemma_firsts_basic();
    // The close.
    lemma_close_det(f);
    let ct = t_lang(close_l(), nothing::<Seq<u32>>());
    lemma_leaf_sub(close_l(), close_l(), nothing(), f);
    // The definitions.
    let g = cat(close_l(), f);
    let k = cat(star(ad), g);
    lemma_att_def_det(g);
    lemma_firsts_star_cat(ad, g, space(), sp_gt_c(), sp_gt_c());
    lemma_att_def_det(k);
    lemma_leaf_sub(ad, ad, whole(), k);
    lemma_excl_ws(ad, g, name_start_char(), gt_c());
    lemma_u2_star(adw_t(), adw_t(), ad, g, r);
    lemma_tl_star(adw_t(), ad);
    lemma_u2_cat(t_star(adw_t()), ct, t_star(adw_t()), ct, star(ad), close_l(), f, r);
    lemma_tl_cat(t_star(adw_t()), ct, star(ad), close_l());
    // The element type's name.
    let h = cat(cat(star(ad), close_l()), f);
    assert(forall|x: u32| #[trigger] sp_gt_c()(x) ==> !name_char()(x)) by {
        reveal(pruvo_xml_spec::names::p_name_char);
    }
    lemma_firsts_star_cat(ad, close_l(), space(), sp_gt_c(), sp_gt_c());
    lemma_firsts_cat(cat(star(ad), close_l()), f, sp_gt_c());
    lemma_det_run(nn, nn, name_char(), h);
    lemma_leaf_sub(nn, nn, whole(), h);
    let rest = t_cat(t_star(adw_t()), ct);
    lemma_u2_cat(t_lang(nn, whole()), rest, t_lang(nn, whole()), rest, nn, cat(star(ad), close_l()), f, r);
    lemma_tl_cat(t_lang(nn, whole()), rest, nn, cat(star(ad), close_l()));
    // `<!ATTLIST S`.
    let hd = hd_l();
    let h2 = cat(cat(nn, cat(star(ad), close_l())), f);
    lemma_firsts_cat(nn, cat(star(ad), close_l()), name_start_char());
    lemma_firsts_cat(cat(nn, cat(star(ad), close_l())), f, name_start_char());
    assert(forall|x: u32| #[trigger] name_start_char()(x) ==> !space()(x)) by {}
    lemma_det_run(p_s(), p_s(), space(), h2);
    lemma_det_cat_lit(str("<!ATTLIST"), p_s(), h2);
    lemma_leaf_sub(hd, hd, nothing(), h2);
    let rest2 = t_cat(t_lang(nn, whole()), rest);
    lemma_u2_cat(t_lang(hd, nothing()), rest2, t_lang(hd, nothing()), rest2, hd, cat(nn, cat(star(ad), close_l())), f, r);
}

// --- The walk ----------------------------------------------------------------------------------------

/// An `AttDef` at `start..end`, its name at `ns..ne`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ADef {
    pub start: usize,
    pub ns: usize,
    pub ne: usize,
    pub end: usize,
}

/// `x` is an `AttDef` of `t`: white space, the longest, then a name, the longest, then the rest.
pub open spec fn def_ok(t: Seq<u32>, x: ADef) -> bool {
    &&& x.start < x.ns < x.ne <= x.end <= t.len()
    &&& longest_run(space(), t, x.start as int, x.ns as int)
    &&& p_name_grammar()(t.subrange(x.ns as int, x.ne as int))
    &&& longest_run(name_char(), t, x.ns + 1, x.ne as int)
    &&& rest_l()(t.subrange(x.ne as int, x.end as int))
    &&& p_att_def()(t.subrange(x.start as int, x.end as int))
}

/// The definitions `v` follow each other from `b` to `c`.
pub open spec fn defs_ok(t: Seq<u32>, b: int, c: int, v: Seq<ADef>) -> bool {
    &&& 0 <= b <= c <= t.len()
    &&& forall|q: int| 0 <= q < v.len() ==> b <= (#[trigger] v[q]).start && v[q].end <= c
    &&& v.len() == 0 ==> b == c
    &&& v.len() > 0 ==> v[0].start == b && v.last().end == c
    &&& forall|q: int| 0 <= q < v.len() ==> def_ok(t, #[trigger] v[q])
    &&& forall|q: int| 0 <= q < v.len() - 1 ==> #[trigger] v[q].end == v[q + 1].start
}

/// The `AttDef` from `k`, with its name: as `attlist::rec_att_def`.
#[verifier::spinoff_prover]
pub fn att_def_at(t: &[u32], k: usize) -> (r: (Option<ADef>, Ghost<nat>))
    requires
        k <= t@.len(),
    ensures
        one_end(p_att_def(), t@, k as int, match r.0 {
            Some(x) => Some(x.end),
            None => None,
        }),
        r.0 matches Some(x) ==> x.start == k && def_ok(t@, x),
        cost_ok(
            match r.0 {
                Some(x) => Some(x.end),
                None => None,
            },
            r.1@,
            t@,
            k as int,
            8,
            160,
        ),
{
    let ghost rest = cat(p_s(), type_default());
    let ghost named = cat(p_name_grammar(), rest);
    proof {
        lemma_def_starts();
        assert(p_att_def() == cat(p_s(), named));
        assert(rest == rest_l());
    }
    let (a, Ghost(c0)) = run_end(t, k, &is_space, Ghost(space()));
    proof {
        assert forall|e: int| k <= e <= t@.len() implies #[trigger] p_att_def()(t@.subrange(k as int, e)) == (a > k && a
            <= e && named(t@.subrange(a as int, e))) by {
            lemma_s_then(named, t@, k as int, a as int, e);
        }
    }
    if a == k {
        return (None, Ghost(c0 + 1));
    }
    let (nm, Ghost(c1)) = rec_name(t, a);
    let n = match nm {
        Some(n) => n,
        None => {
            proof {
                assert forall|e: int| k <= e <= t@.len() implies !#[trigger] p_att_def()(t@.subrange(k as int, e)) by {
                    if a <= e && named(t@.subrange(a as int, e)) {
                        let z = lemma_mid(p_name_grammar(), rest, t@, a as int, e);
                    }
                }
            }
            return (None, Ghost(c0 + c1 + 1));
        },
    };
    let (m, Ghost(c2)) = run_end(t, n, &is_space, Ghost(space()));
    let (r, Ghost(c3)) = if m == n {
        (None, Ghost(0nat))
    } else {
        rec_type_default(t, m)
    };
    proof {
        assert forall|e: int| k <= e <= t@.len() implies #[trigger] p_att_def()(t@.subrange(k as int, e)) == (match r {
            Some(f) => e == f,
            None => false,
        }) by {
            if a <= e {
                lemma_name_then(rest, t@, a as int, n as int, e);
                if n <= e {
                    lemma_s_then(type_default(), t@, n as int, m as int, e);
                }
            }
        }
        if let Some(f) = r {
            assert(p_att_def()(t@.subrange(k as int, f as int)));
            lemma_s_then(type_default(), t@, n as int, m as int, f as int);
        }
    }
    match r {
        Some(f) => (Some(ADef { start: k, ns: a, ne: n, end: f }), Ghost(c0 + c1 + c2 + c3 + 1)),
        None => (None, Ghost(c0 + c1 + c2 + c3 + 1)),
    }
}

/// The parts of the [52] `AttlistDecl` at `t[s..e]`: its element type's name at `en0..en1`, its
/// `AttDef`s from `en1` to `c`, and `S? '>'` from `c` to `e`.
pub open spec fn decl_ok(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>) -> bool {
    &&& 0 <= s && s + 9 < en0 < en1 <= c <= e <= t.len()
    &&& t.subrange(s, s + 9) == str("<!ATTLIST")
    &&& longest_run(space(), t, s + 9, en0)
    &&& p_name_grammar()(t.subrange(en0, en1))
    &&& longest_run(name_char(), t, en0 + 1, en1)
    &&& defs_ok(t, en1, c, v)
    &&& close_gt_l()(t.subrange(c, e))
}

/// A definition after the definitions `v`.
proof fn lemma_defs_push(t: Seq<u32>, n: int, k: int, v: Seq<ADef>, x: ADef)
    requires
        defs_ok(t, n, k, v),
        x.start == k,
        def_ok(t, x),
    ensures
        defs_ok(t, n, x.end as int, v.push(x)),
{
    hide(def_ok);
    let w = v.push(x);
    assert(x.start < x.end <= t.len()) by {
        reveal(def_ok);
    }
    assert forall|q: int| 0 <= q < w.len() implies n <= (#[trigger] w[q]).start && w[q].end <= x.end by {
        if q < v.len() {
            assert(w[q] == v[q]);
        }
    }
    assert forall|q: int| 0 <= q < w.len() implies def_ok(t, #[trigger] w[q]) by {
        if q < v.len() {
            assert(w[q] == v[q]);
        }
    }
    assert forall|q: int| 0 <= q < w.len() - 1 implies #[trigger] w[q].end == w[q + 1].start by {
        if q < v.len() - 1 {
            assert(w[q] == v[q] && w[q + 1] == v[q + 1]);
        } else {
            assert(w[q] == v.last());
        }
    }
}

/// A match from `n` to `e` passes through `p`.
proof fn lemma_star_past(t: Seq<u32>, n: int, p: int, e: int)
    requires
        star_inv(p_att_def(), close_gt_l(), t, n, p),
        n <= e <= t.len(),
        crate::attlist::defs_close()(t.subrange(n, e)),
    ensures
        p <= e,
{
    assert(crate::attlist::defs_close() == star_then(p_att_def(), close_gt_l()));
    if p > e {
        assert(star_then(p_att_def(), close_gt_l())(t.subrange(n, e)));
    }
}

/// **The parts of the `AttlistDecl` `t[s..e]`**: as `attlist::rec_attlist_decl`, recording each
/// `AttDef`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
// `e` is read only by the proof, which normal builds erase.
#[allow(unused_variables)]
pub fn att_defs(t: &[u32], s: usize, e: usize) -> (r: (usize, usize, Vec<ADef>, usize, Ghost<nat>))
    requires
        s <= e <= t@.len(),
        p_attlist_decl()(t@.subrange(s as int, e as int)),
    ensures
        decl_ok(t@, s as int, e as int, r.0 as int, r.1 as int, r.3 as int, r.2@),
        r.2@.len() <= e - s,
        r.4@ <= 175 * (e - s) + 200,
{
    hide(def_ok);
    let open: [u32; 9] = [0x3C, 0x21, 0x41, 0x54, 0x54, 0x4C, 0x49, 0x53, 0x54];
    let ghost named = cat(p_name_grammar(), crate::attlist::defs_close());
    let ghost i = s as int;
    proof {
        crate::attlist::lemma_attlist_open();
        assert(open@ =~= str("<!ATTLIST"));
        assert(p_attlist_decl() == cat(lit(str("<!ATTLIST")), cat(p_s(), named)));
        lemma_def_starts();
        lemma_starts_not_name();
        lemma_star_then_starts(p_att_def(), close_gt_l(), name_char());
        crate::decls::lemma_name_starts();
        crate::seq::lemma_starts_cat(p_name_grammar(), crate::attlist::defs_close(), space());
    }
    let (h, Ghost(c0)) = has_at(t, s, open.as_slice());
    if !h {
        proof {
            lemma_cat_lit(str("<!ATTLIST"), cat(p_s(), named), t@, i, e as int);
        }
        return (0, 0, Vec::new(), 0, Ghost(0));
    }
    let k0 = s + 9;
    proof {
        assert(t@.subrange(i, i + 9) =~= open@);
        assert(t@.subrange(i, i + 9) == str("<!ATTLIST"));
    }
    let (a, Ghost(c1)) = run_end(t, k0, &is_space, Ghost(space()));
    let (nm, Ghost(c2)) = if a == k0 {
        (None, Ghost(0nat))
    } else {
        rec_name(t, a)
    };
    proof {
        assert forall|e2: int| i <= e2 <= t@.len() implies #[trigger] p_attlist_decl()(t@.subrange(i, e2)) == (a > k0 && a <= e2
            && named(t@.subrange(a as int, e2))) by {
            lemma_cat_lit(str("<!ATTLIST"), cat(p_s(), named), t@, i, e2);
            if k0 <= e2 {
                lemma_s_then(named, t@, k0 as int, a as int, e2);
            }
        }
    }
    let n = match nm {
        Some(n) => n,
        None => {
            proof {
                let z = lemma_mid(p_name_grammar(), crate::attlist::defs_close(), t@, a as int, e as int);
            }
            return (0, 0, Vec::new(), 0, Ghost(0));
        },
    };
    proof {
        assert forall|e2: int| i <= e2 <= t@.len() implies #[trigger] p_attlist_decl()(t@.subrange(i, e2)) == (n <= e2
            && crate::attlist::defs_close()(t@.subrange(n as int, e2))) by {
            if a <= e2 {
                lemma_name_then(crate::attlist::defs_close(), t@, a as int, n as int, e2);
            }
        }
        lemma_star_start(p_att_def(), close_gt_l(), t@, n as int);
    }
    let mut k = n;
    let mut v: Vec<ADef> = Vec::new();
    let ghost mut cost: nat = c0 + c1 + c2 + 1;
    loop
        invariant
            s < n <= k <= e <= t@.len(),
            i == s,
            s + 9 == k0,
            k0 < a < n,
            t@.subrange(i, i + 9) == str("<!ATTLIST"),
            longest_run(space(), t@, k0 as int, a as int),
            p_name_grammar()(t@.subrange(a as int, n as int)),
            longest_run(name_char(), t@, a + 1, n as int),
            p_attlist_decl()(t@.subrange(i, e as int)),
            star_inv(p_att_def(), close_gt_l(), t@, n as int, k as int),
            forall|e2: int| i <= e2 <= t@.len() ==> #[trigger] p_attlist_decl()(t@.subrange(i, e2)) == (n <= e2
                && crate::attlist::defs_close()(t@.subrange(n as int, e2))),
            defs_ok(t@, n as int, k as int, v@),
            v@.len() <= k - n,
            crate::attlist::defs_close()(t@.subrange(n as int, e as int)),
            cost <= 175 * (k - s) + 30,
        decreases t@.len() - k,
    {
        let (w, Ghost(c3)) = run_end(t, k, &is_space, Ghost(space()));
        proof {
            lemma_def_starts();
            assert forall|e2: int| k <= e2 <= t@.len() implies #[trigger] close_gt_l()(t@.subrange(k as int, e2)) == (w
                < t@.len() && t@[w as int] == 0x3E && e2 == w + 1) by {
                lemma_close_gt_at(t@, k as int, w as int, e2);
            }
        }
        if w < t.len() && t[w] == 0x3E {
            proof {
                assert forall|p: int| k <= p <= t@.len() implies !#[trigger] p_att_def()(t@.subrange(k as int, p)) by {
                    if p_att_def()(t@.subrange(k as int, p)) {
                        lemma_s_then(cat(p_name_grammar(), cat(p_s(), type_default())), t@, k as int, w as int, p);
                        let z = lemma_mid(p_name_grammar(), cat(p_s(), type_default()), t@, w as int, p);
                        lemma_name_grammar(t@.subrange(w as int, z));
                        assert(t@.subrange(w as int, z)[0] == t@[w as int]);
                    }
                }
                lemma_star_close(p_att_def(), close_gt_l(), t@, n as int, k as int, Some((w + 1) as usize));
                lemma_one_end_from(p_attlist_decl(), crate::attlist::defs_close(), t@, i, n as int, Some((w + 1) as usize));
                assert(e == w + 1);
                assert(close_gt_l()(t@.subrange(k as int, e as int)));
            }
            return (a, n, v, k, Ghost(cost + c3 + 1));
        }
        let (ra, Ghost(c4)) = att_def_at(t, k);
        match ra {
            Some(x) => {
                let ghost v0 = v@;
                proof {
                    assert(t@.subrange(k as int, x.end as int).len() >= 1);
                    lemma_star_advance(p_att_def(), close_gt_l(), t@, n as int, k as int, x.end as int);
                    cost = cost + c3 + c4 + 2;
                }
                v.push(x);
                proof {
                    lemma_star_past(t@, n as int, x.end as int, e as int);
                    lemma_defs_push(t@, n as int, k as int, v0, x);
                    assert(v@ == v0.push(x));
                }
                k = x.end;
            },
            None => {
                proof {
                    lemma_star_close(p_att_def(), close_gt_l(), t@, n as int, k as int, None);
                    lemma_one_end_from(p_attlist_decl(), crate::attlist::defs_close(), t@, i, n as int, None);
                }
                return (0, 0, Vec::new(), 0, Ghost(0));
            },
        }
    }
}

// --- The trace of the walk's parts -----------------------------------------------------------------

/// The texts of the definitions `v`.
pub open spec fn texts(t: Seq<u32>, v: Seq<ADef>) -> Seq<Seq<u32>> {
    Seq::new(v.len(), |q: int| t.subrange(v[q].start as int, v[q].end as int))
}

/// The definitions after the first follow each other from its end.
proof fn lemma_defs_tail(t: Seq<u32>, b: int, c: int, v: Seq<ADef>)
    requires
        defs_ok(t, b, c, v),
        v.len() > 0,
    ensures
        defs_ok(t, v[0].end as int, c, v.subrange(1, v.len() as int)),
        def_ok(t, v[0]),
        v[0].start == b,
{
    hide(def_ok);
    let w = v.subrange(1, v.len() as int);
    let m = v[0].end as int;
    assert forall|q: int| 0 <= q < w.len() implies def_ok(t, #[trigger] w[q]) by {
        assert(w[q] == v[q + 1]);
    }
    assert forall|q: int| 0 <= q < w.len() - 1 implies #[trigger] w[q].end == w[q + 1].start by {
        assert(w[q] == v[q + 1] && w[q + 1] == v[q + 2]);
    }
    assert forall|q: int| 0 <= q < w.len() implies m <= (#[trigger] w[q]).start && w[q].end <= c by {
        assert(w[q] == v[q + 1]);
        assert(v[0].end == v[1].start);
        lemma_chain(t, b, c, v, 1, q + 1);
    }
    if w.len() > 0 {
        assert(w[0] == v[1]);
        assert(v[0].end == v[1].start);
        assert(w.last() == v.last());
    } else {
        assert(v.last() == v[0]);
    }
}

/// The definitions from `b` to `c` are a trace of `AttDef*`.
#[verifier::spinoff_prover]
pub proof fn lemma_defs_trace(t: Seq<u32>, b: int, c: int, v: Seq<ADef>)
    requires
        defs_ok(t, b, c, v),
    ensures
        in_t_star(adw_t(), t.subrange(b, c), texts(t, v)),
    decreases v.len(),
{
    hide(adw_t);
    hide(def_ok);
    hide(in_t_star);
    if v.len() == 0 {
        assert(b == c);
        assert(t.subrange(b, c).len() == 0);
        assert(in_t_star(adw_t(), t.subrange(b, c), texts(t, v))) by {
            reveal(in_t_star);
        }
        assert(texts(t, v).len() == 0);
    } else {
        let w = v.subrange(1, v.len() as int);
        let m = v[0].end as int;
        lemma_defs_tail(t, b, c, v);
        lemma_defs_trace(t, m, c, w);
        let x = t.subrange(b, m);
        assert(adw_t()(x, seq![x])) by {
            reveal(adw_t);
            reveal(def_ok);
        }
        assert(x.len() >= 1) by {
            reveal(def_ok);
        }
        crate::nametrace::lemma_star_in(adw_t(), x, seq![x], t.subrange(m, c), texts(t, w));
        assert(x + t.subrange(m, c) =~= t.subrange(b, c));
        assert(seq![x] + texts(t, w) =~= texts(t, v));
    }
}

/// Along the chain, an earlier definition ends before a later one starts.
pub proof fn lemma_chain_end(t: Seq<u32>, b: int, c: int, v: Seq<ADef>, q: int, l: int)
    requires
        defs_ok(t, b, c, v),
        0 <= q < l < v.len(),
    ensures
        v[q].end <= v[l].start,
{
    assert(v[q].end == v[q + 1].start);
    lemma_chain(t, b, c, v, q + 1, l);
}

/// Along the chain, a later definition starts no sooner.
proof fn lemma_chain(t: Seq<u32>, b: int, c: int, v: Seq<ADef>, p: int, q: int)
    requires
        defs_ok(t, b, c, v),
        0 <= p <= q < v.len(),
    ensures
        v[p].start <= v[q].start,
    decreases q - p,
{
    if p < q {
        lemma_chain(t, b, c, v, p + 1, q);
        assert(def_ok(t, v[p]));
        assert(v[p].end == v[p + 1].start);
    }
}

/// **The walk's parts are a trace of the `AttlistDecl`**: its element type's name, then its
/// definitions' texts.
#[verifier::spinoff_prover]
pub proof fn lemma_decl_trace(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>)
    requires
        decl_ok(t, s, e, en0, en1, c, v),
    ensures
        dl_t()(t.subrange(s, e), seq![t.subrange(en0, en1)] + texts(t, v)),
{
    hide(defs_ok);
    hide(p_name_grammar);
    hide(in_t_star);
    hide(adw_t);
    let em = Seq::<Seq<u32>>::empty();
    // `<!ATTLIST S`.
    let s1 = t.subrange(s, en0);
    crate::decls::lemma_s_span(t, s + 9, en0);
    assert(s1.subrange(0, 9) =~= t.subrange(s, s + 9));
    assert(s1.subrange(9, s1.len() as int) =~= t.subrange(s + 9, en0));
    assert(hd_l()(s1));
    assert(t_lang(hd_l(), nothing())(s1, em));
    // The name.
    let s2 = t.subrange(en0, en1);
    assert(t_lang(p_name_grammar(), whole())(s2, seq![s2]));
    // The definitions and the close.
    lemma_defs_trace(t, en1, c, v);
    let s3 = t.subrange(en1, c);
    let s4 = t.subrange(c, e);
    assert(close_l() == close_gt_l());
    assert(t_lang(close_l(), nothing())(s4, em));
    crate::nametrace::lemma_cat_in(t_star(adw_t()), t_lang(close_l(), nothing()), s3, texts(t, v), s4, em);
    crate::nametrace::lemma_cat_in(
        t_lang(p_name_grammar(), whole()),
        t_cat(t_star(adw_t()), t_lang(close_l(), nothing())),
        s2,
        seq![s2],
        s3 + s4,
        texts(t, v) + em,
    );
    crate::nametrace::lemma_cat_in(
        t_lang(hd_l(), nothing()),
        t_cat(t_lang(p_name_grammar(), whole()), t_cat(t_star(adw_t()), t_lang(close_l(), nothing()))),
        s1,
        em,
        s2 + (s3 + s4),
        seq![s2] + (texts(t, v) + em),
    );
    assert(s1 + (s2 + (s3 + s4)) =~= t.subrange(s, e));
    assert(em + (seq![s2] + (texts(t, v) + em)) =~= seq![s2] + texts(t, v));
}

// --- A definition's name -------------------------------------------------------------------------

/// **A definition is for the attribute `a`** (`normalize::att_def_for`) exactly when its name is
/// `a`.
#[verifier::spinoff_prover]
pub proof fn lemma_def_name(t: Seq<u32>, x: ADef, a: Seq<u32>)
    requires
        def_ok(t, x),
        p_name_grammar()(a),
    ensures
        pruvo_xml_spec::normalize::att_def_for(a)(t.subrange(x.start as int, x.end as int)) == (a == t.subrange(x.ns as int, x.ne as int)),
{
    let b = cat(lit(a), rest_l());
    let (st, ns, ne, en) = (x.start as int, x.ns as int, x.ne as int, x.end as int);
    crate::attnames::lemma_att_def_parts();
    assert(pruvo_xml_spec::normalize::att_def_for(a) == cat(p_s(), b));
    lemma_name_grammar(a);
    crate::decls::lemma_name_class();
    lemma_def_starts();
    assert(crate::attlist::type_default() == cat(pruvo_xml_spec::attlist::p_att_type(), crate::attlist::s_default()));
    assert(rest_l() == cat(p_s(), type_default()));
    assert(starts_outside(b, space())) by {
        assert forall|w: Seq<u32>| #[trigger] b(w) implies w.len() >= 1 && !space()(w[0]) by {
            let i = choose|i: int| 0 <= i <= w.len() && lit(a)(w.subrange(0, i)) && rest_l()(w.subrange(i, w.len() as int));
            assert(w.subrange(0, i) == a);
            assert(w[0] == a[0]);
        }
    }
    lemma_s_then(b, t, st, ns, en);
    if b(t.subrange(ns, en)) {
        let i = choose|i: int| 0 <= i <= en - ns && lit(a)(t.subrange(ns, en).subrange(0, i)) && rest_l()(t.subrange(ns, en).subrange(i, en - ns));
        assert(t.subrange(ns, en).subrange(0, i) =~= t.subrange(ns, ns + i));
        assert(t.subrange(ns, en).subrange(i, en - ns) =~= t.subrange(ns + i, en));
        assert(i == a.len());
        let w = t.subrange(ns + i, en);
        assert(w.len() >= 1 && !name_char()(w[0]));
        assert(w[0] == t[ns + i]);
        if ns + i > ne {
            assert(t[ne] == a[ne - ns]);
            assert(name_char()(a[ne - ns]));
        }
        if ns + i < ne {
            assert(ns + i >= ns + 1);
        }
        assert(ns + i == ne);
    }
    if a == t.subrange(ns, ne) {
        let y = t.subrange(ns, en);
        assert(y.subrange(0, ne - ns) =~= a);
        assert(y.subrange(ne - ns, y.len() as int) =~= t.subrange(ne, en));
        assert(b(y));
    }
}

// --- The spec's bindings are the walk's definitions ---------------------------------------------------

/// Two traces of one `AttlistDecl` are equal.
pub proof fn lemma_dl_eq(d: Seq<u32>, o1: Seq<Seq<u32>>, o2: Seq<Seq<u32>>)
    requires
        dl_t()(d, o1),
        dl_t()(d, o2),
    ensures
        o1 == o2,
{
    lemma_dl_u2();
    reveal(tu2);
    let n = d.len() as int;
    assert(d.subrange(0, n) =~= d);
    assert(anything()(d.subrange(n, n)));
    assert(starts(anything(), d, n));
    assert(dl_t()(d.subrange(0, n), o1) && dl_t()(d.subrange(0, n), o2));
}

/// A string of `l*`, where every string of `l` is an `AttDef`, as a trace of `AttDef*`, each piece
/// in `l`.
pub proof fn lemma_star_whole(l: Lang, w: Seq<u32>) -> (o: Seq<Seq<u32>>)
    requires
        star(l)(w),
        forall|x: Seq<u32>| #[trigger] l(x) ==> p_att_def()(x),
    ensures
        in_t_star(adw_t(), w, o),
        forall|i: int| 0 <= i < o.len() ==> l(#[trigger] o[i]),
    decreases w.len(),
{
    if w.len() == 0 {
        Seq::empty()
    } else {
        let i = choose|i: int| 1 <= i <= w.len() && #[trigger] l(w.subrange(0, i)) && in_star(l, w.subrange(i, w.len() as int));
        let x = w.subrange(0, i);
        let o2 = lemma_star_whole(l, w.subrange(i, w.len() as int));
        assert(adw_t()(x, seq![x]));
        crate::nametrace::lemma_star_in(adw_t(), x, seq![x], w.subrange(i, w.len() as int), o2);
        assert(x + w.subrange(i, w.len() as int) =~= w);
        let o = seq![x] + o2;
        assert forall|k: int| 0 <= k < o.len() implies l(#[trigger] o[k]) by {
            if k > 0 {
                assert(o[k] == o2[k - 1]);
            }
        }
        o
    }
}

/// A definition for a `Name` is an `AttDef`.
pub proof fn lemma_adf_def(a: Seq<u32>, w: Seq<u32>)
    requires
        p_name_grammar()(a),
        pruvo_xml_spec::normalize::att_def_for(a)(w),
    ensures
        p_att_def()(w),
{
    crate::attnames::lemma_att_def_parts();
    let b = cat(lit(a), rest_l());
    assert(pruvo_xml_spec::normalize::att_def_for(a) == cat(p_s(), b));
    assert(w.subrange(0, w.len() as int) =~= w);
    let m1 = lemma_mid(p_s(), b, w, 0, w.len() as int);
    let m2 = lemma_mid(lit(a), rest_l(), w, m1, w.len() as int);
    pruvo_xml_spec::interp::entities::lemma_cat_in(p_name_grammar(), rest_l(), w, m1, m2, w.len() as int);
    pruvo_xml_spec::interp::entities::lemma_cat_in(p_s(), cat(p_name_grammar(), rest_l()), w, 0, m1, w.len() as int);
    assert(w.subrange(0, w.len() as int) =~= w);
}

/// The trace of an `AttlistDecl` from its parts.
#[verifier::spinoff_prover]
proof fn lemma_dl_parts(d: Seq<u32>, m2: int, m3: int, m6: int, o: Seq<Seq<u32>>)
    requires
        0 <= m2 <= m3 <= m6 <= d.len(),
        hd_l()(d.subrange(0, m2)),
        p_name_grammar()(d.subrange(m2, m3)),
        in_t_star(adw_t(), d.subrange(m3, m6), o),
        close_l()(d.subrange(m6, d.len() as int)),
    ensures
        dl_t()(d, seq![d.subrange(m2, m3)] + o),
{
    hide(hd_l);
    hide(close_l);
    hide(p_name_grammar);
    hide(in_t_star);
    hide(adw_t);
    let em = Seq::<Seq<u32>>::empty();
    let (s1, s2, s3, s4) = (d.subrange(0, m2), d.subrange(m2, m3), d.subrange(m3, m6), d.subrange(m6, d.len() as int));
    assert(t_lang(hd_l(), nothing())(s1, em));
    assert(t_lang(p_name_grammar(), whole())(s2, seq![s2]));
    assert(t_lang(close_l(), nothing())(s4, em));
    crate::nametrace::lemma_cat_in(t_star(adw_t()), t_lang(close_l(), nothing()), s3, o, s4, em);
    crate::nametrace::lemma_cat_in(
        t_lang(p_name_grammar(), whole()),
        t_cat(t_star(adw_t()), t_lang(close_l(), nothing())),
        s2,
        seq![s2],
        s3 + s4,
        o + em,
    );
    crate::nametrace::lemma_cat_in(
        t_lang(hd_l(), nothing()),
        t_cat(t_lang(p_name_grammar(), whole()), t_cat(t_star(adw_t()), t_lang(close_l(), nothing()))),
        s1,
        em,
        s2 + (s3 + s4),
        seq![s2] + (o + em),
    );
    assert(s1 + (s2 + (s3 + s4)) =~= d);
    assert(em + (seq![s2] + (o + em)) =~= seq![s2] + o);
}

/// The name of the walk's definition `q`.
pub open spec fn dname(t: Seq<u32>, v: Seq<ADef>, q: int) -> Seq<u32> {
    t.subrange(v[q].ns as int, v[q].ne as int)
}

/// `q` is the first of the walk's definitions named `a`.
pub open spec fn first_named(t: Seq<u32>, v: Seq<ADef>, a: Seq<u32>, q: int) -> bool {
    &&& 0 <= q < v.len()
    &&& dname(t, v, q) == a
    &&& forall|q2: int| 0 <= q2 < q ==> dname(t, v, q2) != a
}

/// **A binding position of the spec's is one of the walk's definitions**: given a split of the
/// declaration `d = t[s..e]` into `pre_l(n, a)`, a definition for `a` and `tail_l`, the element
/// type is the walk's, and the definition is the walk's first named `a`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_binding_is(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>, n: Seq<u32>, a: Seq<u32>, p: int, f: int) -> (q: int)
    requires
        decl_ok(t, s, e, en0, en1, c, v),
        p_name_grammar()(n),
        p_name_grammar()(a),
        0 <= p <= f <= e - s,
        pruvo_xml_spec::interp::normalize::pre_l(n, a)(t.subrange(s, e).subrange(0, p)),
        pruvo_xml_spec::normalize::att_def_for(a)(t.subrange(s, e).subrange(p, f)),
        pruvo_xml_spec::interp::normalize::tail_l()(t.subrange(s, e).subrange(f, e - s)),
    ensures
        n == t.subrange(en0, en1),
        first_named(t, v, a, q),
        texts(t, v)[q] == t.subrange(s, e).subrange(p, f),
        v[q].start == s + p,
{
    hide(def_ok);
    hide(decl_ok);
    assert(0 <= s <= e <= t.len()) by {
        reveal(decl_ok);
    }
    let d = t.subrange(s, e);
    let mm = minus(p_att_def(), pruvo_xml_spec::normalize::att_def_for(a));
    let lt = lit(str("<!ATTLIST"));
    assert(pruvo_xml_spec::interp::normalize::pre_l(n, a) == cat(lt, cat(p_s(), cat(lit(n), star(mm)))));
    assert(pruvo_xml_spec::interp::normalize::tail_l() == cat(star(p_att_def()), close_l()));
    // The parts of `pre_l`.
    let m1 = lemma_mid(lt, cat(p_s(), cat(lit(n), star(mm))), d, 0, p);
    let m2 = lemma_mid(p_s(), cat(lit(n), star(mm)), d, m1, p);
    let m3 = lemma_mid(lit(n), star(mm), d, m2, p);
    pruvo_xml_spec::interp::entities::lemma_cat_in(lt, p_s(), d, 0, m1, m2);
    assert(d.subrange(m2, m3) == n);
    let w1 = lemma_star_whole(mm, d.subrange(m3, p));
    // The definition.
    let w = d.subrange(p, f);
    lemma_adf_def(a, w);
    // The tail.
    let m6 = lemma_mid(star(p_att_def()), close_l(), d, f, e - s);
    let w2 = lemma_star_whole(p_att_def(), d.subrange(f, m6));
    assert(adw_t()(w, seq![w]));
    crate::nametrace::lemma_star_in(adw_t(), w, seq![w], d.subrange(f, m6), w2);
    assert(w + d.subrange(f, m6) =~= d.subrange(p, m6));
    crate::attnames::lemma_star_cat(adw_t(), d.subrange(m3, p), w1, d.subrange(p, m6), seq![w] + w2);
    assert(d.subrange(m3, p) + d.subrange(p, m6) =~= d.subrange(m3, m6));
    assert(d.len() == e - s);
    lemma_dl_parts(d, m2, m3, m6, w1 + (seq![w] + w2));
    // The walk's trace is the same.
    assert(decl_ok(t, s, e, en0, en1, c, v) ==> dl_t()(d, seq![t.subrange(en0, en1)] + texts(t, v))) by {
        reveal(decl_ok);
        lemma_decl_trace(t, s, e, en0, en1, c, v);
    }
    let o1 = seq![t.subrange(en0, en1)] + texts(t, v);
    let o2 = seq![n] + (w1 + (seq![w] + w2));
    lemma_dl_eq(d, o1, o2);
    assert(o1[0] == o2[0]);
    let q = w1.len() as int;
    assert(texts(t, v) =~= w1 + (seq![w] + w2)) by {
        assert(o1.subrange(1, o1.len() as int) =~= texts(t, v));
        assert(o2.subrange(1, o2.len() as int) =~= w1 + (seq![w] + w2));
    }
    assert(texts(t, v)[q] == w);
    assert(v.len() == texts(t, v).len());
    assert(defs_ok(t, en1, c, v)) by {
        reveal(decl_ok);
    }
    // Where the definition starts: after the name, and the definitions before it.
    lemma_adw_len(d.subrange(m3, p), w1);
    assert(texts(t, v).subrange(0, q) =~= w1);
    lemma_defs_lsum(t, en1, c, v, q);
    lemma_name_place(t, s, e, en0, en1, c, v, n, m1, m2, m3);
    assert(v[q].start == dpos(v, c, q));
    assert(def_ok(t, v[q]));
    lemma_def_name(t, v[q], a);
    assert forall|q2: int| 0 <= q2 < q implies dname(t, v, q2) != a by {
        assert(def_ok(t, v[q2]));
        lemma_def_name(t, v[q2], a);
        assert(texts(t, v)[q2] == w1[q2]);
        assert(mm(w1[q2]));
    }
    q
}

/// The element type's name, after `<!ATTLIST` and white space at `m1..m2`, ends where the walk's
/// does.
proof fn lemma_name_place(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>, n: Seq<u32>, m1: int, m2: int, m3: int)
    requires
        decl_ok(t, s, e, en0, en1, c, v),
        0 <= m1 <= m2 <= m3 <= e - s,
        lit(str("<!ATTLIST"))(t.subrange(s, e).subrange(0, m1)),
        p_s()(t.subrange(s, e).subrange(m1, m2)),
        t.subrange(s, e).subrange(m2, m3) == n,
        p_name_grammar()(n),
        n == t.subrange(en0, en1),
    ensures
        en1 == s + m3,
{
    let d = t.subrange(s, e);
    assert(0 <= s <= e <= t.len()) by {
        reveal(decl_ok);
    }
    assert(m1 == 9) by {
        reveal_strlit("<!ATTLIST");
        assert(d.subrange(0, m1) == str("<!ATTLIST"));
        assert(str("<!ATTLIST").len() == 9);
    }
    pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), d.subrange(m1, m2));
    lemma_name_grammar(n);
    assert(d.subrange(m2, m3)[0] == d[m2]);
    assert(!space()(d[m2]));
    assert(en0 == s + m2) by {
        reveal(decl_ok);
        if en0 < s + m2 {
            assert(d.subrange(m1, m2)[en0 - s - m1] == t[en0]);
        } else if en0 > s + m2 {
            assert(t[s + m2] == d[m2]);
        }
    }
    assert(t.subrange(en0, en1).len() == en1 - en0) by {
        reveal(decl_ok);
    }
}

/// The total length of the strings `o`.
pub open spec fn lsum(o: Seq<Seq<u32>>) -> int
    decreases o.len(),
{
    if o.len() == 0 {
        0
    } else {
        o[0].len() + lsum(o.subrange(1, o.len() as int))
    }
}

/// Appending a string adds its length.
proof fn lemma_lsum_push(o: Seq<Seq<u32>>, x: Seq<u32>)
    ensures
        lsum(o.push(x)) == lsum(o) + x.len(),
    decreases o.len(),
{
    assert(o.push(x)[0] == if o.len() > 0 {
        o[0]
    } else {
        x
    });
    if o.len() > 0 {
        assert(o.push(x).subrange(1, o.len() as int + 1) =~= o.subrange(1, o.len() as int).push(x));
        lemma_lsum_push(o.subrange(1, o.len() as int), x);
    } else {
        assert(o.push(x).subrange(1, 1) =~= Seq::<Seq<u32>>::empty());
        reveal_with_fuel(lsum, 2);
    }
}

/// A string of `AttDef*` is as long as its pieces together.
proof fn lemma_adw_len(w: Seq<u32>, o: Seq<Seq<u32>>)
    requires
        in_t_star(adw_t(), w, o),
    ensures
        w.len() == lsum(o),
    decreases w.len(),
{
    if w.len() > 0 {
        let (i, j) = choose|i: int, j: int|
            1 <= i <= w.len() && 0 <= j <= o.len() && #[trigger] adw_t()(w.subrange(0, i), o.subrange(0, j)) && in_t_star(
                adw_t(),
                w.subrange(i, w.len() as int),
                o.subrange(j, o.len() as int),
            );
        assert(o.subrange(0, j) == seq![w.subrange(0, i)]);
        assert(j == 1);
        lemma_adw_len(w.subrange(i, w.len() as int), o.subrange(j, o.len() as int));
        assert(o.subrange(1, o.len() as int) == o.subrange(j, o.len() as int));
        assert(o[0] == o.subrange(0, j)[0]);
    } else {
        assert(o.len() == 0);
    }
}

/// The definitions before `q` reach from `b` to where definition `q` starts.
#[verifier::spinoff_prover]
proof fn lemma_defs_lsum(t: Seq<u32>, b: int, c: int, v: Seq<ADef>, q: int)
    requires
        defs_ok(t, b, c, v),
        0 <= q <= v.len(),
    ensures
        dpos(v, c, q) == b + lsum(texts(t, v).subrange(0, q)),
    decreases q,
{
    if q == 0 {
        assert(texts(t, v).subrange(0, 0) =~= Seq::<Seq<u32>>::empty());
        if v.len() > 0 {
            assert(v[0].start == b);
        }
    } else {
        lemma_defs_lsum(t, b, c, v, q - 1);
        assert(texts(t, v).subrange(0, q) =~= texts(t, v).subrange(0, q - 1).push(texts(t, v)[q - 1]));
        lemma_lsum_push(texts(t, v).subrange(0, q - 1), texts(t, v)[q - 1]);
        assert(def_ok(t, v[q - 1]));
        assert(v[q - 1].start <= v[q - 1].end <= t.len()) by {
            reveal(def_ok);
        }
        assert(texts(t, v)[q - 1] == t.subrange(v[q - 1].start as int, v[q - 1].end as int));
        assert(texts(t, v)[q - 1].len() == v[q - 1].end - v[q - 1].start);
        if q < v.len() {
            assert(v[q - 1].end == v[q].start);
        } else {
            assert(v.last().end == c);
        }
    }
}

/// Where definition `i` starts, or `c` after the last.
pub open spec fn dpos(v: Seq<ADef>, c: int, i: int) -> int {
    if i < v.len() {
        v[i].start as int
    } else {
        c
    }
}

/// Definitions start between `b` and `c`.
proof fn lemma_dpos_bound(t: Seq<u32>, b: int, c: int, v: Seq<ADef>, i: int)
    requires
        defs_ok(t, b, c, v),
        0 <= i <= v.len(),
    ensures
        b <= dpos(v, c, i) <= c,
        c <= t.len(),
        0 <= b,
{
    if i < v.len() {
        assert(b <= v[i].start && v[i].end <= c);
    }
}

/// The definitions `p..q`, each in `l`, are a string of `l*`.
#[verifier::spinoff_prover]
proof fn lemma_defs_star(t: Seq<u32>, b: int, c: int, v: Seq<ADef>, p: int, q: int, l: Lang)
    requires
        defs_ok(t, b, c, v),
        0 <= p <= q <= v.len(),
        forall|i: int| p <= i < q ==> l(#[trigger] texts(t, v)[i]),
    ensures
        dpos(v, c, p) <= dpos(v, c, q),
        star(l)(t.subrange(dpos(v, c, p), dpos(v, c, q))),
    decreases q - p,
{
    hide(def_ok);
    lemma_dpos_bound(t, b, c, v, p);
    lemma_dpos_bound(t, b, c, v, q);
    if p == q {
        assert(t.subrange(dpos(v, c, p), dpos(v, c, q)).len() == 0);
    } else {
        lemma_defs_star(t, b, c, v, p + 1, q, l);
        assert(def_ok(t, v[p]));
        assert(v[p].start < v[p].end) by {
            reveal(def_ok);
        }
        assert(dpos(v, c, p + 1) == v[p].end) by {
            if p + 1 < v.len() {
                assert(v[p].end == v[p + 1].start);
            } else {
                assert(v.last() == v[p]);
            }
        }
        let (x0, x1, x2) = (dpos(v, c, p), dpos(v, c, p + 1), dpos(v, c, q));
        let u = t.subrange(x0, x2);
        assert(u.subrange(0, x1 - x0) =~= t.subrange(x0, x1));
        assert(u.subrange(x1 - x0, u.len() as int) =~= t.subrange(x1, x2));
        assert(texts(t, v)[p] == t.subrange(x0, x1));
        assert(l(u.subrange(0, x1 - x0)));
    }
}

/// **The walk's first definition named `a` is the binding position**: `pre_l` before it, the
/// definition, and `tail_l` after it.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_binding_at(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>, a: Seq<u32>, q: int)
    requires
        decl_ok(t, s, e, en0, en1, c, v),
        p_name_grammar()(a),
        first_named(t, v, a, q),
    ensures
        s <= v[q].start < v[q].end <= e,
        def_ok(t, v[q]),
        pruvo_xml_spec::interp::normalize::pre_l(t.subrange(en0, en1), a)(t.subrange(s, e).subrange(0, v[q].start - s)),
        pruvo_xml_spec::normalize::att_def_for(a)(t.subrange(s, e).subrange(v[q].start - s, v[q].end - s)),
        pruvo_xml_spec::interp::normalize::tail_l()(t.subrange(s, e).subrange(v[q].end - s, e - s)),
{
    hide(def_ok);
    let d = t.subrange(s, e);
    let n = t.subrange(en0, en1);
    let mm = minus(p_att_def(), pruvo_xml_spec::normalize::att_def_for(a));
    let lt = lit(str("<!ATTLIST"));
    assert(pruvo_xml_spec::interp::normalize::pre_l(n, a) == cat(lt, cat(p_s(), cat(lit(n), star(mm)))));
    assert(pruvo_xml_spec::interp::normalize::tail_l() == cat(star(p_att_def()), close_l()));
    assert(def_ok(t, v[q]));
    assert(v[q].start < v[q].end) by {
        reveal(def_ok);
    }
    assert(en1 <= v[q].start && v[q].end <= c);
    let (ps, pe) = (v[q].start as int, v[q].end as int);
    // Before it.
    assert forall|i: int| 0 <= i < q implies mm(#[trigger] texts(t, v)[i]) by {
        assert(def_ok(t, v[i]));
        lemma_def_name(t, v[i], a);
        assert(texts(t, v)[i] == t.subrange(v[i].start as int, v[i].end as int));
        assert(dname(t, v, i) != a);
        assert(p_att_def()(t.subrange(v[i].start as int, v[i].end as int))) by {
            reveal(def_ok);
        }
    }
    lemma_defs_star(t, en1, c, v, 0, q, mm);
    assert(dpos(v, c, 0) == en1);
    assert(dpos(v, c, q) == ps);
    crate::decls::lemma_s_span(t, s + 9, en0);
    pruvo_xml_spec::interp::entities::lemma_cat_in(lit(n), star(mm), t, en0, en1, ps);
    pruvo_xml_spec::interp::entities::lemma_cat_in(p_s(), cat(lit(n), star(mm)), t, s + 9, en0, ps);
    pruvo_xml_spec::interp::entities::lemma_cat_in(lt, cat(p_s(), cat(lit(n), star(mm))), t, s, s + 9, ps);
    assert(d.subrange(0, ps - s) =~= t.subrange(s, ps));
    // The definition.
    lemma_def_name(t, v[q], a);
    assert(d.subrange(ps - s, pe - s) =~= t.subrange(ps, pe));
    // After it.
    assert forall|i: int| q + 1 <= i < v.len() implies p_att_def()(#[trigger] texts(t, v)[i]) by {
        assert(def_ok(t, v[i]));
        reveal(def_ok);
    }
    lemma_defs_star(t, en1, c, v, q + 1, v.len() as int, p_att_def());
    assert(dpos(v, c, q + 1) == pe) by {
        if q + 1 < v.len() {
            assert(v[q].end == v[q + 1].start);
        } else {
            assert(v.last() == v[q]);
        }
    }
    assert(close_l() == close_gt_l());
    pruvo_xml_spec::interp::entities::lemma_cat_in(star(p_att_def()), close_l(), t, pe, c, e);
    assert(d.subrange(pe - s, e - s) =~= t.subrange(pe, e));
}

// --- What a declaration declares ----------------------------------------------------------------

/// A definition's type and default: after its name, white space to `k1`, its [54] `AttType` to `k2`,
/// white space to `k3`, and its [60] `DefaultDecl` to its end.
pub proof fn lemma_def_type(t: Seq<u32>, x: ADef) -> (r: (int, int, int))
    requires
        def_ok(t, x),
    ensures
        x.ne < r.0 <= r.1 < r.2 <= x.end,
        p_s()(t.subrange(x.ne as int, r.0)),
        pruvo_xml_spec::attlist::p_att_type()(t.subrange(r.0, r.1)),
        p_s()(t.subrange(r.1, r.2)),
        pruvo_xml_spec::attlist::p_default_decl()(t.subrange(r.2, x.end as int)),
        pruvo_xml_spec::normalize::att_def_typed(t.subrange(x.ns as int, x.ne as int), t.subrange(r.0, r.1))(
            t.subrange(x.start as int, x.end as int),
        ),
{
    let (st, ns, ne, en) = (x.start as int, x.ns as int, x.ne as int, x.end as int);
    crate::attnames::lemma_att_def_parts();
    let at = pruvo_xml_spec::attlist::p_att_type();
    let dd = pruvo_xml_spec::attlist::p_default_decl();
    let k1 = lemma_mid(p_s(), cat(at, cat(p_s(), dd)), t, ne, en);
    let k2 = lemma_mid(at, cat(p_s(), dd), t, k1, en);
    let k3 = lemma_mid(p_s(), dd, t, k2, en);
    pruvo_xml_spec::interp::grammar::lemma_plus_class(pruvo_xml_spec::common::space(), t.subrange(ne, k1));
    pruvo_xml_spec::interp::grammar::lemma_plus_class(pruvo_xml_spec::common::space(), t.subrange(k2, k3));
    let a = t.subrange(ns, ne);
    let ty = t.subrange(k1, k2);
    let ld = cat(p_s(), dd);
    pruvo_xml_spec::interp::entities::lemma_cat_in(lit(ty), ld, t, k1, k2, en);
    pruvo_xml_spec::interp::entities::lemma_cat_in(p_s(), cat(lit(ty), ld), t, ne, k1, en);
    pruvo_xml_spec::interp::entities::lemma_cat_in(lit(a), cat(p_s(), cat(lit(ty), ld)), t, ns, ne, en);
    crate::decls::lemma_s_span(t, st, ns);
    pruvo_xml_spec::interp::entities::lemma_cat_in(p_s(), cat(lit(a), cat(p_s(), cat(lit(ty), ld))), t, st, ns, en);
    (k1, k2, k3)
}

/// The walk has a definition named `a`; then it has a first one.
pub proof fn lemma_first_exists(t: Seq<u32>, v: Seq<ADef>, a: Seq<u32>, q: int) -> (f: int)
    requires
        0 <= q < v.len(),
        dname(t, v, q) == a,
    ensures
        first_named(t, v, a, f),
    decreases q,
{
    if exists|q2: int| 0 <= q2 < q && dname(t, v, q2) == a {
        let q2 = choose|q2: int| 0 <= q2 < q && dname(t, v, q2) == a;
        lemma_first_exists(t, v, a, q2)
    } else {
        q
    }
}

/// **What an `AttlistDecl` declares**: the attributes the walk's definitions name, for the walk's
/// element type.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_declares(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>, n: Seq<u32>, a: Seq<u32>)
    requires
        decl_ok(t, s, e, en0, en1, c, v),
    ensures
        pruvo_xml_spec::normalize::attlist_declares(t.subrange(s, e), n, a) == (p_name_grammar()(a) && n == t.subrange(en0, en1) && exists|q: int|
            0 <= q < v.len() && #[trigger] dname(t, v, q) == a),
{
    hide(decl_ok);
    hide(def_ok);
    hide(pruvo_xml_spec::normalize::attlist_binds);
    hide(pruvo_xml_spec::interp::normalize::pre_l);
    hide(pruvo_xml_spec::interp::normalize::tail_l);
    hide(pruvo_xml_spec::normalize::att_def_for);
    hide(pruvo_xml_spec::normalize::att_def_typed);
    hide(pruvo_xml_spec::attlist::p_att_type);
    hide(p_name_grammar);
    let d = t.subrange(s, e);
    assert(0 <= s <= e <= t.len() && p_name_grammar()(t.subrange(en0, en1))) by {
        reveal(decl_ok);
    }
    if pruvo_xml_spec::normalize::attlist_declares(d, n, a) {
        let ty = choose|ty: Seq<u32>| #[trigger] pruvo_xml_spec::normalize::attlist_binds(d, n, a, ty);
        assert(p_name_grammar()(n) && p_name_grammar()(a)) by {
            reveal(pruvo_xml_spec::normalize::attlist_binds);
        }
        let (p, f) = pruvo_xml_spec::interp::normalize::lemma_binds_positions(d, n, a, ty);
        assert(d.len() == e - s);
        let q = lemma_binding_is(t, s, e, en0, en1, c, v, n, a, p, f);
    }
    if p_name_grammar()(a) && n == t.subrange(en0, en1) && exists|q: int| 0 <= q < v.len() && #[trigger] dname(t, v, q) == a {
        let q0 = choose|q: int| 0 <= q < v.len() && #[trigger] dname(t, v, q) == a;
        let q = lemma_first_exists(t, v, a, q0);
        lemma_binding_at(t, s, e, en0, en1, c, v, a, q);
        let (k1, k2, k3) = lemma_def_type(t, v[q]);
        let ty = t.subrange(k1, k2);
        let (ps, pe) = (v[q].start as int, v[q].end as int);
        assert(d.subrange(ps - s, pe - s) =~= t.subrange(ps, pe));
        pruvo_xml_spec::interp::normalize::lemma_binds_split(d, n, a, ty, ps - s, pe - s);
    }
}

// --- Default values ------------------------------------------------------------------------------

/// The definition `x` ends with an [10] `AttValue` from `vs`: it ends with a quote, and `vs` holds
/// the same quote with no other between.
pub open spec fn val_at(t: Seq<u32>, x: ADef, vs: int) -> bool {
    &&& x.start < vs && vs + 2 <= x.end <= t.len()
    &&& t[x.end - 1] == 0x22 || t[x.end - 1] == 0x27
    &&& t[vs] == t[x.end - 1]
    &&& forall|k: int| vs < k < x.end - 1 ==> #[trigger] t[k] != t[vs]
}

/// At most one start of a value.
pub proof fn lemma_val_unique(t: Seq<u32>, x: ADef, v1: int, v2: int)
    requires
        val_at(t, x, v1),
        val_at(t, x, v2),
    ensures
        v1 == v2,
{
    if v1 < v2 {
        assert(t[v2] != t[v1]);
    }
    if v2 < v1 {
        assert(t[v1] != t[v2]);
    }
}

/// A value the spec reads from the definition `x` (`att_def_valued`) starts at a `val_at`.
pub proof fn lemma_valued_val(t: Seq<u32>, x: ADef, a: Seq<u32>, ty: Seq<u32>, val: Seq<u32>)
    requires
        def_ok(t, x),
        pruvo_xml_spec::defaults::att_def_valued(a, ty, val)(t.subrange(x.start as int, x.end as int)),
        pruvo_xml_spec::common::p_att_value()(val),
    ensures
        val.len() <= x.end,
        val_at(t, x, x.end - val.len()),
        val == t.subrange(x.end - val.len(), x.end as int),
{
    let (s1, s3, s5, s6) = pruvo_xml_spec::interp::defaults::lemma_valued_parts(t, a, ty, val, x.start as int, x.end as int);
    pruvo_xml_spec::interp::grammar::lemma_plus_class(pruvo_xml_spec::common::space(), t.subrange(x.start as int, s1));
    assert(t.subrange(s6, x.end as int).len() == val.len());
    crate::lex::lemma_quoted_at(false, t, s6, x.end as int);
}

/// A definition that ends with a quote ends with a value: its start, at a `val_at`, and the spec's
/// reading of it (`att_def_valued`), with the definition's name and type.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_val_exists(t: Seq<u32>, x: ADef) -> (r: (int, Seq<u32>))
    requires
        def_ok(t, x),
        t[x.end - 1] == 0x22 || t[x.end - 1] == 0x27,
    ensures
        val_at(t, x, r.0),
        pruvo_xml_spec::attlist::p_att_type()(r.1),
        pruvo_xml_spec::common::p_att_value()(t.subrange(r.0, x.end as int)),
        pruvo_xml_spec::defaults::att_def_valued(t.subrange(x.ns as int, x.ne as int), r.1, t.subrange(r.0, x.end as int))(
            t.subrange(x.start as int, x.end as int),
        ),
{
    let (st, ns, ne, en) = (x.start as int, x.ns as int, x.ne as int, x.end as int);
    let (k1, k2, k3) = lemma_def_type(t, x);
    let ty = t.subrange(k1, k2);
    let dd = t.subrange(k3, en);
    reveal_strlit("#REQUIRED");
    reveal_strlit("#IMPLIED");
    let fx = pruvo_xml_spec::interp::defaults::fx_l();
    assert(fx == cat(lit(str("#FIXED")), p_s()));
    if lit(str("#REQUIRED"))(dd) {
        assert(dd[dd.len() - 1] == t[en - 1]);
        assert(false);
    }
    if lit(str("#IMPLIED"))(dd) {
        assert(dd[dd.len() - 1] == t[en - 1]);
        assert(false);
    }
    assert(cat(opt(fx), pruvo_xml_spec::common::p_att_value())(dd));
    let k4 = lemma_mid(opt(fx), pruvo_xml_spec::common::p_att_value(), t, k3, en);
    crate::lex::lemma_quoted_at(false, t, k4, en);
    let val = t.subrange(k4, en);
    let a = t.subrange(ns, ne);
    let r6 = cat(opt(fx), lit(val));
    pruvo_xml_spec::interp::entities::lemma_cat_in(opt(fx), lit(val), t, k3, k4, en);
    pruvo_xml_spec::interp::entities::lemma_cat_in(p_s(), r6, t, k2, k3, en);
    pruvo_xml_spec::interp::entities::lemma_cat_in(lit(ty), cat(p_s(), r6), t, k1, k2, en);
    pruvo_xml_spec::interp::entities::lemma_cat_in(p_s(), cat(lit(ty), cat(p_s(), r6)), t, ne, k1, en);
    pruvo_xml_spec::interp::entities::lemma_cat_in(lit(a), cat(p_s(), cat(lit(ty), cat(p_s(), r6))), t, ns, ne, en);
    crate::decls::lemma_s_span(t, st, ns);
    pruvo_xml_spec::interp::entities::lemma_cat_in(p_s(), cat(lit(a), cat(p_s(), cat(lit(ty), cat(p_s(), r6)))), t, st, ns, en);
    (k4, ty)
}

/// **The default value of the definition `x`**, if it has one: its start (`val_at`), found from
/// its end. At most `x.end - x.start + 1` steps.
pub fn def_value(t: &[u32], x: ADef) -> (r: (Option<usize>, Ghost<nat>))
    requires
        def_ok(t@, x),
    ensures
        match r.0 {
            Some(vs) => val_at(t@, x, vs as int),
            None => !(t@[x.end - 1] == 0x22 || t@[x.end - 1] == 0x27),
        },
        r.1@ <= x.end - x.start + 1,
{
    let q = t[x.end - 1];
    if q != 0x22 && q != 0x27 {
        return (None, Ghost(1));
    }
    let ghost vs0 = lemma_val_exists(t@, x).0;
    let mut i: usize = x.end - 2;
    while i > x.start && t[i] != q
        invariant
            x.start <= i <= x.end - 2,
            def_ok(t@, x),
            q == t@[x.end - 1],
            val_at(t@, x, vs0),
            forall|k: int| i < k < x.end - 1 ==> #[trigger] t@[k] != q,
        decreases i,
    {
        i -= 1;
    }
    if i == x.start {
        proof {
            assert(vs0 > i);
            assert(t@[vs0] == q);
        }
        return (None, Ghost((x.end - x.start) as nat));
    }
    proof {
        assert(val_at(t@, x, i as int));
    }
    (Some(i), Ghost((x.end - i) as nat))
}

/// **What default value an `AttlistDecl`'s binding definition gives** (`defaults::attlist_default`):
/// for the walk's element type, the value of the walk's first definition named `a`, when it has one.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_default(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>, n: Seq<u32>, a: Seq<u32>, val: Seq<u32>)
    requires
        decl_ok(t, s, e, en0, en1, c, v),
    ensures
        pruvo_xml_spec::defaults::attlist_default(t.subrange(s, e), n, a, val) == (p_name_grammar()(a) && n == t.subrange(en0, en1) && exists|
            q: int,
            vs: int,
        | #[trigger] first_named(t, v, a, q) && #[trigger] val_at(t, v[q], vs) && val == t.subrange(vs, v[q].end as int)),
{
    hide(decl_ok);
    hide(def_ok);
    hide(pruvo_xml_spec::interp::normalize::pre_l);
    hide(pruvo_xml_spec::interp::normalize::tail_l);
    hide(pruvo_xml_spec::normalize::att_def_for);
    hide(pruvo_xml_spec::defaults::att_def_valued);
    hide(pruvo_xml_spec::attlist::p_att_type);
    hide(pruvo_xml_spec::common::p_att_value);
    hide(p_name_grammar);
    let d = t.subrange(s, e);
    assert(0 <= s <= e <= t.len() && p_name_grammar()(t.subrange(en0, en1))) by {
        reveal(decl_ok);
    }
    assert(d.len() == e - s);
    if pruvo_xml_spec::defaults::attlist_default(d, n, a, val) {
        let (p, f, ty) = pruvo_xml_spec::interp::defaults::lemma_default_positions(d, n, a, val);
        let q = lemma_binding_is(t, s, e, en0, en1, c, v, n, a, p, f);
        assert(texts(t, v)[q] == t.subrange(v[q].start as int, v[q].end as int));
        assert(defs_ok(t, en1, c, v)) by {
            reveal(decl_ok);
        }
        assert(def_ok(t, v[q]));
        lemma_valued_val(t, v[q], a, ty, val);
        let vs = v[q].end - val.len();
        assert(first_named(t, v, a, q) && val_at(t, v[q], vs) && val == t.subrange(vs, v[q].end as int));
    }
    if p_name_grammar()(a) && n == t.subrange(en0, en1) && exists|q: int, vs: int|
        #[trigger] first_named(t, v, a, q) && #[trigger] val_at(t, v[q], vs) && val == t.subrange(vs, v[q].end as int) {
        let (q, vs) = choose|q: int, vs: int|
            #[trigger] first_named(t, v, a, q) && #[trigger] val_at(t, v[q], vs) && val == t.subrange(vs, v[q].end as int);
        lemma_binding_at(t, s, e, en0, en1, c, v, a, q);
        let (vs2, ty) = lemma_val_exists(t, v[q]);
        lemma_val_unique(t, v[q], vs, vs2);
        let (ps, pe) = (v[q].start as int, v[q].end as int);
        assert(d.subrange(ps - s, pe - s) =~= t.subrange(ps, pe));
        pruvo_xml_spec::interp::defaults::lemma_default_split(d, n, a, ty, val, ps - s, pe - s);
    }
}

} // verus!
