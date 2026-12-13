//! An internal parameter-entity declaration taken apart (decision 0018, step 5, for Bind): its
//! name and the replacement text of its value, as `interp::fuel::ipd` relates them. XML 1.0
//! (Fifth Edition) §4.2, productions [72] `PEDecl` and [74] `PEDef`, and §4.5.

use crate::decls::rec_close_gt;
#[cfg(verus_only)]
use crate::decls::{close_gt_l, lemma_name_class};
#[cfg(verus_only)]
use crate::element::all_in_class;
#[cfg(verus_only)]
use crate::lex::{longest_run, one_end};
use crate::lex::{rec_entity_value, rec_name, run_end};
#[cfg(verus_only)]
use crate::pes::lemma_ev_head;
use crate::rtext::{copy_span, rt_at};
#[cfg(verus_only)]
use crate::seq::lemma_cat_at;
#[cfg(verus_only)]
use pruvo_spec::common::{p_entity_value, p_s, space};
#[cfg(verus_only)]
use pruvo_spec::expansion::*;
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
use pruvo_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_spec::interp::fuel::{ipd, ipd_name, ipd_of, ipd_rt, lemma_ipd_choose};
#[cfg(verus_only)]
use pruvo_spec::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use pruvo_spec::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use pruvo_spec::interp::params::def_rt;
#[cfg(verus_only)]
use pruvo_spec::names::{name_char, p_name, p_name_grammar};
#[cfg(verus_only)]
use pruvo_spec::params::{pe_decl_def, pe_def_and};
#[cfg(verus_only)]
use pruvo_spec::traced::*;
use vstd::prelude::*;

verus! {

/// A declaration's name, as the span `[start, end)` of its text, and its replacement text.
pub type PeParts = (usize, usize, Vec<u32>);

/// The positions of the parts of a `PEDecl` named `n` with its `PEDef` in `d` spanning `t[i..b]`:
/// white space `[i+8, m)`, `%` at `m`, white space `[m+1, m2)`, the name `[m2, ne)`, white space
/// `[ne, a)`, the value `[a, j)`, and `S? '>'` in `[j, b)`.
pub open spec fn pdd_at(t: Seq<u32>, i: int, b: int, n: Seq<u32>, d: Lang, ps: (int, int, int, int, int)) -> bool {
    let (m, m2, ne, a, j) = ps;
    &&& 0 <= i && i + 8 < m && m + 1 < m2 && m2 <= ne && ne < a && a <= j && j <= b && b <= t.len()
    &&& t.subrange(i, i + 8) == str("<!ENTITY")
    &&& (forall|q: int| i + 8 <= q < m ==> space()(#[trigger] t[q]))
    &&& t[m] == 0x25
    &&& (forall|q: int| m + 1 <= q < m2 ==> space()(#[trigger] t[q]))
    &&& t.subrange(m2, ne) == n
    &&& (forall|q: int| ne <= q < a ==> space()(#[trigger] t[q]))
    &&& pe_def_and(d)(t.subrange(a, j))
    &&& close_gt_l()(t.subrange(j, b))
}

/// The parts of a `PEDecl` that spans `t[i..b]`.
proof fn lemma_pdd_at(t: Seq<u32>, i: int, b: int, n: Seq<u32>, d: Lang) -> (ps: (int, int, int, int, int))
    requires
        0 <= i <= b <= t.len(),
        pe_decl_def(n, d)(t.subrange(i, b)),
    ensures
        pdd_at(t, i, b, n, d, ps),
{
    reveal_strlit("<!ENTITY");
    reveal_strlit("%");
    assert(str("%") =~= seq![0x25u32]);
    let r7 = close_gt_l();
    let c6 = cat(p_s(), cat(pe_def_and(d), r7));
    let c5 = cat(lit(n), c6);
    let c4 = cat(p_s(), c5);
    let c3 = cat(lit(str("%")), c4);
    let c2 = cat(p_s(), c3);
    let o1 = lemma_mid(lit(str("<!ENTITY")), c2, t, i, b);
    assert(t.subrange(i, o1).len() == 8);
    let p = lemma_mid(p_s(), c3, t, o1, b);
    let q = lemma_mid(lit(str("%")), c4, t, p, b);
    assert(t.subrange(p, q).len() == 1);
    assert(t.subrange(p, q)[0] == t[p]);
    let o2 = lemma_mid(p_s(), c5, t, q, b);
    let o3 = lemma_mid(lit(n), c6, t, o2, b);
    let vs = lemma_mid(p_s(), cat(pe_def_and(d), r7), t, o3, b);
    let e5 = lemma_mid(pe_def_and(d), r7, t, vs, b);
    lemma_s_all(t, o1, p);
    lemma_s_all(t, q, o2);
    lemma_s_all(t, o3, vs);
    (p, o2, o3, vs, e5)
}

/// `S` is a non-empty run of white space.
proof fn lemma_s_all(t: Seq<u32>, a: int, b: int)
    requires
        0 <= a <= b <= t.len(),
        p_s()(t.subrange(a, b)),
    ensures
        a < b,
        forall|q: int| a <= q < b ==> space()(#[trigger] t[q]),
{
    lemma_plus_class(space(), t.subrange(a, b));
    assert forall|q: int| a <= q < b implies space()(#[trigger] t[q]) by {
        assert(t.subrange(a, b)[q - a] == t[q]);
    }
}

/// A non-empty run of white space is `S`.
proof fn lemma_s_of(t: Seq<u32>, a: int, b: int)
    requires
        0 <= a < b <= t.len(),
        forall|q: int| a <= q < b ==> space()(#[trigger] t[q]),
    ensures
        p_s()(t.subrange(a, b)),
{
    lemma_plus_class(space(), t.subrange(a, b));
    assert forall|q: int| 0 <= q < b - a implies space()(#[trigger] t.subrange(a, b)[q]) by {
        assert(t.subrange(a, b)[q] == t[a + q]);
    }
}

/// The parts make a `PEDecl`.
proof fn lemma_pdd_build(t: Seq<u32>, i: int, b: int, n: Seq<u32>, d: Lang, ps: (int, int, int, int, int))
    requires
        pdd_at(t, i, b, n, d, ps),
    ensures
        pe_decl_def(n, d)(t.subrange(i, b)),
{
    reveal_strlit("<!ENTITY");
    reveal_strlit("%");
    assert(str("%") =~= seq![0x25u32]);
    let (m, m2, ne, a, j) = ps;
    let r7 = close_gt_l();
    let c6 = cat(p_s(), cat(pe_def_and(d), r7));
    let c5 = cat(lit(n), c6);
    let c4 = cat(p_s(), c5);
    let c3 = cat(lit(str("%")), c4);
    let c2 = cat(p_s(), c3);
    lemma_cat_at(pe_def_and(d), r7, t, a, j, b);
    lemma_s_of(t, ne, a);
    lemma_cat_at(p_s(), cat(pe_def_and(d), r7), t, ne, a, b);
    lemma_cat_at(lit(n), c6, t, m2, ne, b);
    lemma_s_of(t, m + 1, m2);
    lemma_cat_at(p_s(), c5, t, m + 1, m2, b);
    assert(t.subrange(m, m + 1) =~= str("%"));
    lemma_cat_at(lit(str("%")), c4, t, m, m + 1, b);
    lemma_s_of(t, i + 8, m);
    lemma_cat_at(p_s(), c3, t, i + 8, m, b);
    lemma_cat_at(lit(str("<!ENTITY")), c2, t, i, i + 8, b);
}

/// A run of white space that stops at a character outside it ends where the scan's does.
proof fn lemma_run_at(t: Seq<u32>, k: int, m: int, m2: int)
    requires
        longest_run(space(), t, k, m),
        k <= m2 < t.len(),
        forall|q: int| k <= q < m2 ==> space()(#[trigger] t[q]),
        !space()(t[m2]),
    ensures
        m == m2,
{
    if m < m2 {
        assert(space()(t[m]));
    }
    if m > m2 {
        assert(space()(t[m2]));
    }
}

/// The name of a declaration starts where the white space before it ends, and is a `Name` there.
proof fn lemma_name_at(t: Seq<u32>, k: int, m2: int, s: int, e: int, n: Seq<u32>)
    requires
        longest_run(space(), t, k, m2),
        0 <= k <= s <= e < t.len(),
        forall|q: int| k <= q < s ==> space()(#[trigger] t[q]),
        t.subrange(s, e) == n,
        p_name_grammar()(n),
    ensures
        m2 == s,
        s < e,
        p_name_grammar()(t.subrange(s, e)),
{
    lemma_name_class();
    lemma_name_grammar(n);
    assert(p_name(n));
    assert(n.len() >= 1);
    assert(t.subrange(s, e).len() == e - s);
    assert(t.subrange(s, e)[0] == t[s]);
    assert(name_char()(n[0]));
    lemma_run_at(t, k, m2, s);
}

/// A name followed by white space ends where the scan of name characters does.
proof fn lemma_name_end(t: Seq<u32>, s: int, ne: int, e: int, n: Seq<u32>)
    requires
        s < ne,
        longest_run(name_char(), t, s + 1, ne),
        0 <= s < e < t.len(),
        t.subrange(s, e) == n,
        p_name_grammar()(n),
        space()(t[e]),
    ensures
        ne == e,
{
    lemma_name_class();
    assert(t.subrange(s, e).len() == e - s);
    if ne < e {
        assert(t.subrange(s, e)[ne - s] == t[ne]);
        assert(p_name_grammar()(n) && 0 <= ne - s < n.len());
        assert(name_char()(n[ne - s]));
    }
    if ne > e {
        assert(name_char()(t[e]));
    }
}

/// The value of a declaration starts where the white space before it ends, with a quote.
proof fn lemma_value_at(t: Seq<u32>, b: int, ne: int, a: int, a2: int, j2: int, r: Seq<u32>)
    requires
        longest_run(space(), t, ne, a),
        0 <= ne <= a2 <= j2 <= b <= t.len(),
        forall|q: int| ne <= q < a2 ==> space()(#[trigger] t[q]),
        pe_def_and(def_rt(r))(t.subrange(a2, j2)),
    ensures
        a == a2,
        a + 2 <= j2,
        t[a] == 0x22 || t[a] == 0x27,
        p_entity_value()(t.subrange(a, j2)),
        in_t_star(rt_item(), t.subrange(a + 1, j2 - 1), r),
{
    let v = t.subrange(a2, j2);
    assert(def_rt(r)(v));
    assert(replacement_text(v, r));
    assert(p_entity_value()(v));
    lemma_ev_head(v);
    assert(v.len() == j2 - a2);
    assert(v[0] == t[a2]);
    lemma_run_at(t, ne, a, a2);
    assert(v.subrange(1, v.len() - 1) =~= t.subrange(a + 1, j2 - 1));
}

/// The internal parameter-entity declaration `t[i..b]` taken apart: `Some((s, e, r))` when it is
/// one (`ipd`), with its name at `t[s..e]` and the replacement text `r` of its value; `None`
/// when it is not. At most `80 * (b - i) + 120` steps.
#[verifier::spinoff_prover]
pub fn pe_decl_parts(t: &[u32], i: usize, b: usize) -> (res: (Option<PeParts>, Ghost<nat>))
    requires
        i <= b <= t@.len(),
    ensures
        res.0 is Some == ipd_of(t@.subrange(i as int, b as int)),
        res.0 matches Some((s, e, r)) ==> i <= s <= e <= b && ipd_name(t@.subrange(i as int, b as int)) == t@.subrange(
            s as int,
            e as int,
        ) && ipd_rt(t@.subrange(i as int, b as int)) == r@,
        res.1@ <= 80 * (b - i) + 120,
{
    hide(ipd_of);
    hide(ipd_name);
    hide(ipd_rt);
    let (d, Ghost(c0)) = copy_span(t, i, b);
    let (r, Ghost(c1)) = decl_parts(&d);
    proof {
        assert(d@ == t@.subrange(i as int, b as int));
    }
    match r {
        Some((s, e, rt)) => {
            proof {
                assert(t@.subrange(i + s, i + e) =~= d@.subrange(s as int, e as int));
            }
            (Some((i + s, i + e, rt)), Ghost(c0 + c1))
        },
        None => (None, Ghost(c0 + c1)),
    }
}

/// `pe_decl_parts` on the whole of `t`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
fn decl_parts(t: &[u32]) -> (res: (Option<PeParts>, Ghost<nat>))
    ensures
        res.0 is Some == ipd_of(t@),
        res.0 matches Some((s, e, r)) ==> s <= e <= t@.len() && ipd_name(t@) == t@.subrange(s as int, e as int)
            && ipd_rt(t@) == r@,
        res.1@ <= 75 * t@.len() + 100,
{
    let i: usize = 0;
    let b: usize = t.len();
    let ghost d = t@.subrange(i as int, b as int);
    proof {
        assert(d =~= t@);
    }
    if b - i < 8 {
        proof {
            assert forall|n: Seq<u32>, r: Seq<u32>| !ipd(d, n, r) by {
                if ipd(d, n, r) {
                    let ps = lemma_pdd_at(t@, 0, b as int, n, def_rt(r));
                }
            }
        }
        return (None, Ghost(1));
    }
    let open: [u32; 8] = [0x3C, 0x21, 0x45, 0x4E, 0x54, 0x49, 0x54, 0x59];
    let mut q: usize = 0;
    proof {
        reveal_strlit("<!ENTITY");
        assert(open@ =~= str("<!ENTITY"));
    }
    while q < 8
        invariant
            q <= 8,
            i == 0,
            i + 8 <= b == t@.len(),
            d == t@,
            open@ =~= str("<!ENTITY"),
            forall|z: int| 0 <= z < q ==> t@[i + z] == open@[z],
        decreases 8 - q,
    {
        if t[i + q] != open[q] {
            proof {
                reveal_strlit("<!ENTITY");
                assert forall|n: Seq<u32>, r: Seq<u32>| !ipd(d, n, r) by {
                    if ipd(d, n, r) {
                        assert(t@.subrange(0, b as int) =~= t@);
                        let ps = lemma_pdd_at(t@, 0, b as int, n, def_rt(r));
                        assert(t@.subrange(0, 8)[q as int] == t@[q as int]);
                    }
                }
            }
            return (None, Ghost(1 + q as nat));
        }
        q += 1;
    }
    proof {
        reveal_strlit("<!ENTITY");
        assert(t@.subrange(0, 8) =~= str("<!ENTITY"));
        assert(!space()(0x25u32));
    }
    let k = i + 8;
    let (m, Ghost(c0)) = run_end(t, k, &is_space, Ghost(space()));
    if !(m > k && m < b && t[m] == 0x25) {
        proof {
            assert forall|n: Seq<u32>, r: Seq<u32>| !ipd(d, n, r) by {
                if ipd(d, n, r) {
                    let ps = lemma_pdd_at(t@, 0, b as int, n, def_rt(r));
                    lemma_run_at(t@, k as int, m as int, ps.0);
                }
            }
        }
        return (None, Ghost(c0 + 9));
    }
    let (m2, Ghost(c1)) = run_end(t, m + 1, &is_space, Ghost(space()));
    let (nm, Ghost(c2)) = if m2 > m + 1 && m2 < b {
        rec_name(t, m2)
    } else {
        (None, Ghost(0nat))
    };
    let ne = match nm {
        Some(ne) => ne,
        None => {
            proof {
                assert forall|n: Seq<u32>, r: Seq<u32>| !ipd(d, n, r) by {
                    if ipd(d, n, r) {
                        let ps = lemma_pdd_at(t@, 0, b as int, n, def_rt(r));
                        lemma_run_at(t@, k as int, m as int, ps.0);
                        lemma_name_at(t@, m + 1, m2 as int, ps.1, ps.2, n);
                    }
                }
            }
            return (None, Ghost(c0 + c1 + c2 + 9));
        },
    };
    let (a, Ghost(c3)) = run_end(t, ne, &is_space, Ghost(space()));
    let (ve, Ghost(c4)) = if a > ne && a < b && (t[a] == 0x22 || t[a] == 0x27) {
        rec_entity_value(t, a)
    } else {
        (None, Ghost(0nat))
    };
    let (fe, Ghost(c5)) = match ve {
        Some(j) => rec_close_gt(t, j),
        None => (None, Ghost(0nat)),
    };
    let j = match (ve, fe) {
        (Some(j), Some(f)) if f == b && j > a && j - a >= 2 => j,
        _ => {
            proof {
                assert forall|n: Seq<u32>, r: Seq<u32>| !ipd(d, n, r) by {
                    if ipd(d, n, r) {
                        let ps = lemma_pdd_at(t@, 0, b as int, n, def_rt(r));
                        lemma_run_at(t@, k as int, m as int, ps.0);
                        lemma_name_at(t@, m + 1, m2 as int, ps.1, ps.2, n);
                        assert(space()(t@[ps.2]));
                        lemma_name_end(t@, m2 as int, ne as int, ps.2, n);
                        lemma_value_at(t@, b as int, ne as int, a as int, ps.3, ps.4, r);
                    }
                }
            }
            return (None, Ghost(c0 + c1 + c2 + c3 + c4 + c5 + 9));
        },
    };
    let (rt, Ghost(c6)) = rt_at(t, a + 1, j - 1);
    match rt {
        Some(r) => {
            proof {
                let n = t@.subrange(m2 as int, ne as int);
                let v = t@.subrange(a as int, j as int);
                assert(v.subrange(1, v.len() - 1) =~= t@.subrange(a + 1, j - 1));
                assert(in_t_star(rt_item(), t@.subrange(a + 1, j - 1), r@));
                assert(replacement_text(v, r@));
                assert(pe_def_and(def_rt(r@))(v));
                let ps = (m as int, m2 as int, ne as int, a as int, j as int);
                lemma_pdd_build(t@, 0, b as int, n, def_rt(r@), ps);
                assert(ipd(d, n, r@));
                lemma_ipd_choose(d, n, r@);
            }
            (Some((m2, ne, r)), Ghost(c0 + c1 + c2 + c3 + c4 + c5 + c6 + 9))
        },
        None => {
            proof {
                assert forall|n: Seq<u32>, r: Seq<u32>| !ipd(d, n, r) by {
                    if ipd(d, n, r) {
                        let ps = lemma_pdd_at(t@, 0, b as int, n, def_rt(r));
                        lemma_run_at(t@, k as int, m as int, ps.0);
                        lemma_name_at(t@, m + 1, m2 as int, ps.1, ps.2, n);
                        assert(space()(t@[ps.2]));
                        lemma_name_end(t@, m2 as int, ne as int, ps.2, n);
                        lemma_value_at(t@, b as int, ne as int, a as int, ps.3, ps.4, r);
                    }
                }
            }
            (None, Ghost(c0 + c1 + c2 + c3 + c4 + c5 + c6 + 9))
        },
    }
}

} // verus!
