//! Replacement texts (decision 0018, step 5, for Bind): the replacement text of an entity value
//! (XML 1.0 (Fifth Edition) §4.5, `expansion::replacement_text`), in one pass over the value, as
//! `interp::expansion::rt_scan` computes it, with a cost.

use crate::charref::char_ref;
use crate::lex::rec_name;
#[cfg(verus_only)]
use crate::lex::{cost_ok, longest_run};
#[cfg(verus_only)]
use pruvo_spec::expansion::*;
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_spec::interp::expansion::{lemma_rt_piece, lemma_rt_step, lemma_rt_stuck, rt_scanned};
#[cfg(verus_only)]
use pruvo_spec::interp::grammar::lemma_delimited;
#[cfg(verus_only)]
use pruvo_spec::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use pruvo_spec::names::{name_char, p_name_grammar};
#[cfg(verus_only)]
use pruvo_spec::references::*;
#[cfg(verus_only)]
use pruvo_spec::traced::*;
use vstd::prelude::*;

verus! {

/// A copy of `t[a..b]`: 16 steps for the vector and 4 for each character.
pub fn copy_span(t: &[u32], a: usize, b: usize) -> (r: (Vec<u32>, Ghost<nat>))
    requires
        a <= b <= t@.len(),
    ensures
        r.0@ == t@.subrange(a as int, b as int),
        r.1@ <= 4 * (b - a) + 16,
{
    let mut v: Vec<u32> = Vec::new();
    let mut i = a;
    while i < b
        invariant
            a <= i <= b <= t@.len(),
            v@ == t@.subrange(a as int, i as int),
        decreases b - i,
    {
        v.push(t[i]);
        i += 1;
        proof {
            assert(v@ =~= t@.subrange(a as int, i as int));
        }
    }
    (v, Ghost((4 * (b - a) + 16) as nat))
}

/// Whether `p` is a [68] `EntityRef`, given its first character is `&` and its last `;`. At most
/// `2 * p.len() + 2` steps.
fn entity_ref(p: &[u32]) -> (r: (bool, Ghost<nat>))
    requires
        p@.len() >= 2,
        p@[0] == 0x26,
        p@[p@.len() - 1] == 0x3B,
    ensures
        r.0 == p_entity_ref()(p@),
        r.1@ <= 2 * p@.len() + 2,
{
    let n = p.len();
    proof {
        reveal_strlit("&");
        reveal_strlit(";");
        assert(str("&") =~= seq![0x26u32]);
        assert(str(";") =~= seq![0x3Bu32]);
        lemma_delimited(str("&"), p_name_grammar(), str(";"), p@);
        assert(p@.subrange(0, 1) =~= seq![0x26u32]);
        assert(p@.subrange(n - 1, n as int) =~= seq![0x3Bu32]);
    }
    let (e, Ghost(c)) = rec_name(p, 1);
    proof {
        let nm = p@.subrange(1, n - 1);
        match e {
            Some(j) => {
                if j != n - 1 {
                    lemma_name_grammar(nm);
                    if j < n - 1 {
                        if nm.len() > 0 && p_name_grammar()(nm) {
                            assert(nm[j - 1] == p@[j as int]);
                            assert(!name_char()(p@[j as int]));
                        }
                    } else {
                        assert(p@[n - 1] == 0x3B);
                        lemma_name_grammar(p@.subrange(1, j as int));
                        assert(p@.subrange(1, j as int)[n - 2] == p@[n - 1]);
                    }
                }
            },
            None => {},
        }
    }
    let ok = match e {
        Some(j) => j == n - 1,
        None => false,
    };
    (ok, Ghost(c))
}

/// The replacement text of the inside `t[a..b]` of an entity value (§4.5): characters stand for
/// themselves, a `CharRef` to a legal character for that character, an `EntityRef` for itself.
/// It is the only one when there is one. At most `64 * (b - a) + 40` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub fn rt_at(t: &[u32], a: usize, b: usize) -> (r: (Option<Vec<u32>>, Ghost<nat>))
    requires
        a <= b <= t@.len(),
    ensures
        forall|o: Seq<u32>| #[trigger] in_t_star(rt_item(), t@.subrange(a as int, b as int), o) <==> (r.0 is Some && r.0->Some_0@ == o),
        r.1@ <= 64 * (b - a) + 40,
{
    let (u, Ghost(c0)) = copy_span(t, a, b);
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = c0 + 16;
    proof {
        assert(u@.subrange(0, 0) =~= Seq::<u32>::empty());
        assert(u@.subrange(0, u@.len() as int) =~= u@);
        assert forall|r: Seq<u32>| #[trigger] in_t_star(rt_item(), u@, r) implies r.subrange(0, 0) == out@ && in_t_star(
            rt_item(),
            u@.subrange(0, u@.len() as int),
            r.subrange(0, r.len() as int),
        ) by {
            assert(r.subrange(0, r.len() as int) =~= r);
        }
    }
    while i < u.len()
        invariant
            u@ == t@.subrange(a as int, b as int),
            rt_scanned(u@, i as int, out@),
            cost <= 4 * (b - a) + 32 + 60 * i,
            i <= u@.len(),
            u@.len() == b - a,
        decreases u@.len() - i,
    {
        let x = u[i];
        if x == 0x26 {
            let mut j: usize = i + 1;
            while j < u.len() && u[j] != 0x3B
                invariant
                    rt_scanned(u@, i as int, out@),
                    i < u@.len(),
                    u@[i as int] == 0x26,
                    i < j <= u@.len(),
                    forall|q: int| i < q < j ==> #[trigger] u@[q] != 0x3B,
                decreases u@.len() - j,
            {
                j += 1;
            }
            proof {
                assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() && #[trigger] rt_item()(u@.subrange(i as int, kk), oo) implies kk == j + 1 && j < u@.len() by {
                    let tt = u@.subrange(i as int, kk);
                    lemma_rt_piece(tt, oo);
                    assert(tt[0] == u@[i as int]);
                    assert(tt[tt.len() - 1] == u@[kk - 1]);
                    if kk - 1 < j {
                        assert(u@[kk - 1] != 0x3B);
                    }
                    if kk - 1 > j {
                        assert(tt[j - i] == u@[j as int]);
                    }
                }
            }
            if j == u.len() {
                proof {
                    lemma_rt_stuck(u@, i as int, out@);
                }
                return (None, Ghost((cost + (j - i) + 1) as nat));
            }
            let (p, Ghost(cp)) = copy_span(&u, i, j + 1);
            let (is_cr, legal, Ghost(cc)) = char_ref(&p);
            proof {
                assert(p@.len() == j + 1 - i);
            }
            let ghost mut ce: nat = 0;
            let o: Vec<u32> = match legal {
                Some(ch) => vec![ch],
                None => {
                    if is_cr {
                        proof {
                            assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() implies !#[trigger] rt_item()(u@.subrange(i as int, kk), oo) by {
                                if rt_item()(u@.subrange(i as int, kk), oo) {
                                    lemma_rt_piece(u@.subrange(i as int, kk), oo);
                                    assert(u@.subrange(i as int, kk) == p@);
                                }
                            }
                            lemma_rt_stuck(u@, i as int, out@);
                        }
                        return (None, Ghost((cost + (j - i) + cp + cc + 1) as nat));
                    }
                    proof {
                        assert(p@[0] == u@[i as int]);
                        assert(p@[p@.len() - 1] == u@[j as int]);
                    }
                    let (is_er, Ghost(c2)) = entity_ref(&p);
                    proof {
                        ce = c2;
                    }
                    if is_er {
                        let (o2, Ghost(c3)) = copy_span(&p, 0, p.len());
                        proof {
                            ce = c2 + c3;
                            assert(o2@ =~= p@);
                        }
                        proof {
                            assert(ce <= 6 * p@.len() + 18);
                        }
                        o2
                    } else {
                        proof {
                            assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() implies !#[trigger] rt_item()(u@.subrange(i as int, kk), oo) by {
                                if rt_item()(u@.subrange(i as int, kk), oo) {
                                    lemma_rt_piece(u@.subrange(i as int, kk), oo);
                                    assert(u@.subrange(i as int, kk) == p@);
                                }
                            }
                            lemma_rt_stuck(u@, i as int, out@);
                        }
                        return (None, Ghost((cost + (j - i) + cp + cc + c2 + 1) as nat));
                    }
                },
            };
            proof {
                let tt = p@;
                assert(tt == u@.subrange(i as int, j + 1));
                if legal.is_some() {
                    assert(legal_char_ref()(tt));
                    assert(o@ =~= seq![char_ref_value(tt) as u32]);
                    assert(rt_item()(tt, o@));
                } else {
                    assert(o@ =~= tt);
                    assert(!p_char_ref()(tt));
                    assert(rt_item()(tt, o@));
                }
                assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() && #[trigger] rt_item()(u@.subrange(i as int, kk), oo) implies kk == j + 1 && oo == o@ by {
                    lemma_rt_piece(u@.subrange(i as int, kk), oo);
                }
                lemma_rt_step(u@, i as int, j + 1, out@, o@);
            }
            let mut q: usize = 0;
            let ghost out0 = out@;
            while q < o.len()
                invariant
                    q <= o@.len(),
                    out@ == out0 + o@.subrange(0, q as int),
                decreases o@.len() - q,
            {
                out.push(o[q]);
                q += 1;
                proof {
                    assert(out0 + o@.subrange(0, q as int) =~= (out0 + o@.subrange(0, q - 1)).push(o@[q - 1]));
                }
            }
            proof {
                assert(o@.subrange(0, o@.len() as int) =~= o@);
                assert(o@.len() <= j + 1 - i);
                cost = (cost + (j - i) + cp + cc + ce + 16 + 5 * o@.len() + 1) as nat;
            }
            i = j + 1;
        } else if x != 0x25 && x <= 0x10FFFF && pruvo_spec::interp::chars::is_char(x) {
            proof {
                let tt = u@.subrange(i as int, i + 1);
                assert(tt =~= seq![x]);
                assert(class(ev_char())(tt));
                assert(rt_item()(tt, tt));
                assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() && #[trigger] rt_item()(u@.subrange(i as int, kk), oo) implies kk == i + 1 && oo == tt by {
                    let t2 = u@.subrange(i as int, kk);
                    lemma_rt_piece(t2, oo);
                    assert(t2[0] == x);
                }
                lemma_rt_step(u@, i as int, i + 1, out@, tt);
                assert(out@.push(x) =~= out@ + tt);
                cost = cost + 5;
            }
            out.push(x);
            i += 1;
        } else {
            proof {
                assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() implies !#[trigger] rt_item()(u@.subrange(i as int, kk), oo) by {
                    if rt_item()(u@.subrange(i as int, kk), oo) {
                        let t2 = u@.subrange(i as int, kk);
                        lemma_rt_piece(t2, oo);
                        assert(t2[0] == x);
                    }
                }
                lemma_rt_stuck(u@, i as int, out@);
            }
            return (None, Ghost(cost + 1));
        }
    }
    proof {
        assert(u@.subrange(0, u@.len() as int) =~= u@);
        assert forall|r: Seq<u32>| #[trigger] in_t_star(rt_item(), u@, r) implies r == out@ by {
            let rest = r.subrange(out@.len() as int, r.len() as int);
            assert(u@.subrange(u@.len() as int, u@.len() as int).len() == 0);
            assert(rest.len() == 0);
            assert(r =~= r.subrange(0, out@.len() as int));
        }
    }
    (Some(out), Ghost(cost))
}

} // verus!
