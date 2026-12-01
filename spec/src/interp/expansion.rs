//! Checkers for entity expansion (`spec/src/expansion.rs`, decision 0006).
//!
//! So far: the replacement text of an entity value (§4.5), computed by a scanner and proven
//! to be the only one `replacement_text` relates the value to (`replacement_text_of`).

#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::common::p_entity_value;
#[cfg(verus_only)]
use crate::expansion::*;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::chars::is_char;
use crate::interp::common::is_entity_value;
#[cfg(verus_only)]
use crate::interp::grammar::lemma_delimited;
#[cfg(verus_only)]
use crate::interp::names::lemma_name_grammar;
use crate::interp::references::{is_entity_ref, legal_char_of_ref};
#[cfg(verus_only)]
use crate::interp::references::{lemma_reference_shape, ref_shape};
#[cfg(verus_only)]
use crate::interp::traced::{lemma_t_star_append, lemma_t_star_first};
#[cfg(verus_only)]
use crate::names::{p_name_grammar, p_name_start_char};
#[cfg(verus_only)]
use crate::references::{char_ref_value, p_char_ref, p_entity_ref, p_reference};
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- The pieces of a replacement text --------------------------------------------------------

/// A [66] `CharRef` is not a [68] `EntityRef`: its `#` is not a `NameStartChar`.
proof fn lemma_char_ref_not_entity_ref(t: Seq<u32>)
    requires
        p_char_ref()(t),
    ensures
        !p_entity_ref()(t),
{
    reveal_strlit("&");
    reveal_strlit("&#");
    reveal_strlit("&#x");
    reveal_strlit(";");
    assert(str("&") =~= seq![0x26u32]);
    assert(str("&#") =~= seq![0x26u32, 0x23]);
    assert(str("&#x") =~= seq![0x26u32, 0x23, 0x78]);
    assert(str(";") =~= seq![0x3Bu32]);
    lemma_delimited(str("&#"), plus(class(crate::prolog::digit())), str(";"), t);
    lemma_delimited(str("&#x"), plus(class(crate::references::hex_digit())), str(";"), t);
    assert(t.subrange(0, 2)[1] == t[1]);
    assert(t[1] == 0x23) by {
        if t.len() >= 3 && t.subrange(0, 3) == str("&#x") {
            assert(t.subrange(0, 3)[1] == t[1]);
        }
    }
    if p_entity_ref()(t) {
        lemma_delimited(str("&"), p_name_grammar(), str(";"), t);
        let name = t.subrange(1, t.len() - 1);
        lemma_name_grammar(name);
        assert(name[0] == t[1]);
        assert(!p_name_start_char(0x23u32));
    }
}

/// A [66] `CharRef` is not a [68] `EntityRef` (for other modules).
pub proof fn lemma_char_ref_not_entity_ref_pub(t: Seq<u32>)
    requires
        p_char_ref()(t),
    ensures
        !p_entity_ref()(t),
{
    lemma_char_ref_not_entity_ref(t);
}

/// What a piece of a replacement text can be: a single character other than `&`, or a
/// reference ending at its first `;`, which is either a legal `CharRef` standing for its
/// character or an `EntityRef` standing for itself.
proof fn lemma_rt_piece(t: Seq<u32>, o: Seq<u32>)
    requires
        rt_item()(t, o),
    ensures
        t.len() > 0,
        t[0] != 0x26 ==> t.len() == 1 && ev_char()(t[0]) && o == t,
        t[0] == 0x26 ==> ref_shape(t, 0x26) && ((legal_char_ref()(t) && o == seq![char_ref_value(t) as u32])
            || (!p_char_ref()(t) && p_entity_ref()(t) && o == t)),
{
    let a1 = t_lang(class(ev_char()), copy());
    let a2 = t_lang(legal_char_ref(), char_of_ref());
    let a3 = t_lang(p_entity_ref(), copy());
    assert(rt_item() == t_alt(a1, t_alt(a2, a3)));
    if a1(t, o) {
        assert(o == t);
    } else if a2(t, o) {
        assert(p_reference()(t));
        lemma_reference_shape(t);
        assert(o == seq![char_ref_value(t) as u32]);
    } else {
        assert(a3(t, o));
        assert(o == t);
        assert(p_reference()(t));
        lemma_reference_shape(t);
        if p_char_ref()(t) {
            lemma_char_ref_not_entity_ref(t);
        }
    }
}

// --- The scanner -----------------------------------------------------------------------------

/// Every first piece of the rest of `u` from `i` ends at `k` and emits `o`.
pub open spec fn rt_first_is(u: Seq<u32>, i: int, k: int, o: Seq<u32>) -> bool {
    forall|kk: int, oo: Seq<u32>|
        i < kk <= u.len() && #[trigger] rt_item()(u.subrange(i, kk), oo) ==> kk == k && oo == o
}

/// What the scanner knows after `i` characters of `u`, having emitted `out`: that prefix gives
/// `out`, and every trace of `u` starts with `out` and continues with a trace of the rest.
pub open spec fn rt_scanned(u: Seq<u32>, i: int, out: Seq<u32>) -> bool {
    &&& 0 <= i <= u.len()
    &&& in_t_star(rt_item(), u.subrange(0, i), out)
    &&& forall|r: Seq<u32>|
        #[trigger] in_t_star(rt_item(), u, r) ==> out.len() <= r.len() && r.subrange(0, out.len() as int) == out
            && in_t_star(rt_item(), u.subrange(i, u.len() as int), r.subrange(out.len() as int, r.len() as int))
}

/// One step of the scanner, for one trace `r` of `u`.
proof fn lemma_rt_step_trace(u: Seq<u32>, i: int, k: int, out: Seq<u32>, o: Seq<u32>, r: Seq<u32>)
    requires
        rt_scanned(u, i, out),
        i < k <= u.len(),
        rt_first_is(u, i, k, o),
        in_t_star(rt_item(), u, r),
    ensures
        (out + o).len() <= r.len(),
        r.subrange(0, (out + o).len() as int) == out + o,
        in_t_star(rt_item(), u.subrange(k, u.len() as int), r.subrange((out + o).len() as int, r.len() as int)),
{
    let rr = r.subrange(out.len() as int, r.len() as int);
    let (kk, oo) = lemma_t_star_first(rt_item(), u, i, rr);
    assert(kk == k && oo == o);
    assert(r.subrange(0, (out + o).len() as int) =~= r.subrange(0, out.len() as int) + rr.subrange(0, o.len() as int));
    assert(rr.subrange(o.len() as int, rr.len() as int) =~= r.subrange((out + o).len() as int, r.len() as int));
}

/// One step of the scanner: the only piece at `i` ends at `k` and emits `o`.
proof fn lemma_rt_step(u: Seq<u32>, i: int, k: int, out: Seq<u32>, o: Seq<u32>)
    requires
        rt_scanned(u, i, out),
        i < k <= u.len(),
        rt_item()(u.subrange(i, k), o),
        rt_first_is(u, i, k, o),
    ensures
        rt_scanned(u, k, out + o),
{
    lemma_t_star_append(rt_item(), u.subrange(0, i), out, u.subrange(i, k), o);
    assert(u.subrange(0, i) + u.subrange(i, k) =~= u.subrange(0, k));
    assert forall|r: Seq<u32>| #[trigger] in_t_star(rt_item(), u, r) implies (out + o).len() <= r.len() && r.subrange(
        0,
        (out + o).len() as int,
    ) == out + o && in_t_star(
        rt_item(),
        u.subrange(k, u.len() as int),
        r.subrange((out + o).len() as int, r.len() as int),
    ) by {
        lemma_rt_step_trace(u, i, k, out, o, r);
    }
}

/// No trace of `u` exists when no piece starts at `i`.
proof fn lemma_rt_stuck(u: Seq<u32>, i: int, out: Seq<u32>)
    requires
        rt_scanned(u, i, out),
        i < u.len(),
        forall|kk: int, oo: Seq<u32>| i < kk <= u.len() ==> !#[trigger] rt_item()(u.subrange(i, kk), oo),
    ensures
        forall|r: Seq<u32>| !#[trigger] in_t_star(rt_item(), u, r),
{
    assert forall|r: Seq<u32>| !#[trigger] in_t_star(rt_item(), u, r) by {
        if in_t_star(rt_item(), u, r) {
            let rr = r.subrange(out.len() as int, r.len() as int);
            let (kk, oo) = lemma_t_star_first(rt_item(), u, i, rr);
        }
    }
}

/// `[^%&]`, a `Char`: `ev_char`.
fn is_ev_char(c: u32) -> (r: bool)
    ensures
        r == ev_char()(c),
{
    c != 0x25 && c != 0x26 && is_char(c)
}

/// Executable: the replacement text `u` (the inside of an entity value) stands for, item by
/// item (`rt_item`), if any. It is the only one.
pub fn rt_scan(u: &[u32]) -> (res: Option<Vec<u32>>)
    ensures
        forall|r: Seq<u32>| #[trigger] in_t_star(rt_item(), u@, r) <==> (res.is_some() && res.unwrap()@ == r),
{
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 0;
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
            rt_scanned(u@, i as int, out@),
        decreases u@.len() - i,
    {
        let c = u[i];
        if c == 0x26 {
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
            // Every piece at `i` is a reference ending at the first `;` after `i`.
            proof {
                assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() && #[trigger] rt_item()(u@.subrange(i as int, kk), oo) implies kk == j + 1 && j < u@.len() by {
                    let t = u@.subrange(i as int, kk);
                    lemma_rt_piece(t, oo);
                    assert(t[0] == u@[i as int]);
                    assert(t[t.len() - 1] == u@[kk - 1]);
                    if kk - 1 < j {
                        assert(u@[kk - 1] != 0x3B);
                    }
                    if kk - 1 > j {
                        assert(t[j - i] == u@[j as int]);
                    }
                }
            }
            if j == u.len() {
                proof {
                    lemma_rt_stuck(u@, i as int, out@);
                }
                return None;
            }
            let p = slice_subrange(u, i, j + 1);
            let o: Vec<u32> = match legal_char_of_ref(p) {
                Some(ch) => vec![ch],
                None => {
                    if is_entity_ref(p) {
                        let mut o = Vec::new();
                        let mut q: usize = 0;
                        while q < p.len()
                            invariant
                                q <= p@.len(),
                                o@ == p@.subrange(0, q as int),
                            decreases p@.len() - q,
                        {
                            o.push(p[q]);
                            q += 1;
                        }
                        proof {
                            assert(p@.subrange(0, p@.len() as int) =~= p@);
                        }
                        o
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
                        return None;
                    }
                },
            };
            proof {
                let t = p@;
                assert(t == u@.subrange(i as int, j + 1));
                assert(t[0] == 0x26);
                if legal_char_ref()(t) {
                    lemma_char_ref_not_entity_ref(t);
                    assert(o@ =~= seq![char_ref_value(t) as u32]);
                    assert(rt_item()(t, o@));
                } else {
                    assert(o@ =~= t);
                    assert(rt_item()(t, o@));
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
            }
            i = j + 1;
        } else if is_ev_char(c) {
            proof {
                let t = u@.subrange(i as int, i + 1);
                assert(t =~= seq![c]);
                assert(class(ev_char())(t));
                assert(rt_item()(t, t));
                assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() && #[trigger] rt_item()(u@.subrange(i as int, kk), oo) implies kk == i + 1 && oo == t by {
                    let tt = u@.subrange(i as int, kk);
                    lemma_rt_piece(tt, oo);
                    assert(tt[0] == c);
                }
                lemma_rt_step(u@, i as int, i + 1, out@, t);
                assert(out@.push(c) =~= out@ + t);
            }
            out.push(c);
            i += 1;
        } else {
            proof {
                assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() implies !#[trigger] rt_item()(u@.subrange(i as int, kk), oo) by {
                    if rt_item()(u@.subrange(i as int, kk), oo) {
                        let tt = u@.subrange(i as int, kk);
                        lemma_rt_piece(tt, oo);
                        assert(tt[0] == c);
                    }
                }
                lemma_rt_stuck(u@, i as int, out@);
            }
            return None;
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
    Some(out)
}

/// Executable: the replacement text of the entity value `v` (§4.5), if it has one, which is
/// then the only one.
pub fn replacement_text_of(v: &[u32]) -> (res: Option<Vec<u32>>)
    ensures
        forall|r: Seq<u32>| #[trigger] replacement_text(v@, r) <==> (res.is_some() && res.unwrap()@ == r),
{
    if v.len() < 2 || !is_entity_value(v) {
        return None;
    }
    let u = slice_subrange(v, 1, v.len() - 1);
    let res = rt_scan(u);
    proof {
        assert(u@ == v@.subrange(1, v@.len() - 1));
        assert forall|r: Seq<u32>| #[trigger] replacement_text(v@, r) <==> (res.is_some() && res.unwrap()@ == r) by {
            assert(replacement_text(v@, r) == in_t_star(rt_item(), u@, r));
        }
    }
    res
}

} // verus!
