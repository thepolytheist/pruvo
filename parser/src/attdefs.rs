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
use pruvo_spec::attlist::p_att_def;
#[cfg(verus_only)]
use pruvo_spec::attlist::p_attlist_decl;
#[cfg(verus_only)]
use pruvo_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_spec::defaults::whole;
#[cfg(verus_only)]
use pruvo_spec::expansion::nothing;
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
use pruvo_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_spec::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use pruvo_spec::interp::tagsuniq::{eq2, lemma_rcat_eq2};
#[cfg(verus_only)]
use pruvo_spec::interp::treetags::*;
#[cfg(verus_only)]
use pruvo_spec::interp::unique::*;
#[cfg(verus_only)]
use pruvo_spec::names::{name_char, name_start_char, p_name_grammar};
#[cfg(verus_only)]
use pruvo_spec::traced::*;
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
        reveal(pruvo_spec::names::p_name_char);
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
                    cost = cost + c3 + c4 + 1;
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

} // verus!
