//! Attribute values with their references expanded (decision 0018, step 6: the tree), as
//! `normalize::att_value_norm` reads them: each character other than `&` appended as `att_char`
//! appends it, each [66] `CharRef` to a legal character as that character, and each [68]
//! `EntityRef` as its replacement text read the same way, or as a predefined entity's character
//! when the DTD as read does not declare it (§3.3.3, steps 1 to 3). The text is read over the
//! parser's tables of the DTD as read (`rgraph::names_ok`, `gerts::rt_ok`) and written into one
//! buffer, so each character of an expansion is copied once whatever its depth.
//!
//! The functions mirror `interp::normalize::norm_text` and its `ref_piece`, at the same depths
//! (`interp::normalize::nl_at`), with a cost: a rate per character of the text and of every
//! replacement text read (`sz`).

use crate::badnames::Names;
#[cfg(verus_only)]
use crate::gerts::rt_ok;
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::rgraph::{names_ok, tab_ok};
#[cfg(verus_only)]
use crate::sortnames::clog;
#[cfg(verus_only)]
use pruvo_spec::entities::{ge_declared_in, predefined_entity};
#[cfg(verus_only)]
use pruvo_spec::expansion::{
    att_text_char, char_of_ref, legal_char_ref, predefined_char, ref_name, rt_of,
};
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_spec::interp::normalize::{
    agree, item_l, lemma_first_char, lemma_first_ref, lemma_nl_agree, lemma_no_semicolon,
    lemma_piece_l, lemma_piece_s, lemma_ref_piece, nl_at, nl_with,
};
#[cfg(verus_only)]
use pruvo_spec::interp::traced::*;
#[cfg(verus_only)]
use pruvo_spec::interp::unique::atoms_ok;
#[cfg(verus_only)]
use pruvo_spec::normalize::{att_char, norm_leaf};
#[cfg(verus_only)]
use pruvo_spec::references::{char_ref_value, p_char_ref, p_entity_ref};
#[cfg(verus_only)]
use pruvo_spec::traced::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// The tables a value is read over: the names bound in the DTD as read `x`, their entries, and
/// the entries' replacement texts.
pub open spec fn nctx(nl: &Names, ids: Seq<usize>, g: &GeTab, rts: Seq<Option<Vec<u32>>>, x: Seq<u32>, bs: Seq<int>) -> bool {
    &&& names_ok(nl, ids, g, x)
    &&& tab_ok(g, x)
    &&& atoms_ok(x, bs)
    &&& rts.len() == g.gnm@.len()
    &&& g.gnm@.len() < usize::MAX / 2
    &&& forall|i: int| 0 <= i < rts.len() ==> #[trigger] rt_ok(rts, g, x, i)
}

/// The rate of reading, per character of a text and of the replacement texts it reads, with `kn`
/// names bound.
pub open spec fn nrate(kn: nat) -> nat {
    3 * clog(kn) + 20
}

/// The character of the predefined entity `n` (§4.6), if it is one: `amp`, `lt`, `gt`, `apos` or
/// `quot`. No loop: at most four characters are compared.
fn predef_x(n: &[u32]) -> (r: Option<u32>)
    ensures
        r is Some == predefined_entity(n@),
        r is Some ==> r->Some_0 == predefined_char(n@),
{
    proof {
        reveal_strlit("amp");
        reveal_strlit("lt");
        reveal_strlit("gt");
        reveal_strlit("apos");
        reveal_strlit("quot");
    }
    let l = n.len();
    if l == 2 && n[1] == 0x74 && n[0] == 0x6C {
        proof {
            assert(n@ =~= str("lt"));
        }
        Some(0x3C)
    } else if l == 2 && n[1] == 0x74 && n[0] == 0x67 {
        proof {
            assert(n@ =~= str("gt"));
        }
        Some(0x3E)
    } else if l == 3 && n[0] == 0x61 && n[1] == 0x6D && n[2] == 0x70 {
        proof {
            assert(n@ =~= str("amp"));
        }
        Some(0x26)
    } else if l == 4 && n[0] == 0x61 && n[1] == 0x70 && n[2] == 0x6F && n[3] == 0x73 {
        proof {
            assert(n@ =~= str("apos"));
            assert(n@ != str("amp") && n@ != str("lt") && n@ != str("gt"));
        }
        Some(0x27)
    } else if l == 4 && n[0] == 0x71 && n[1] == 0x75 && n[2] == 0x6F && n[3] == 0x74 {
        proof {
            assert(n@ =~= str("quot"));
            assert(n@ != str("amp") && n@ != str("lt") && n@ != str("gt") && n@ != str("apos"));
        }
        Some(0x22)
    } else {
        proof {
            if predefined_entity(n@) {
                if n@ == str("amp") {
                    assert(n@[0] == 0x61 && n@[1] == 0x6D && n@[2] == 0x70);
                } else if n@ == str("lt") {
                    assert(n@[0] == 0x6C && n@[1] == 0x74);
                } else if n@ == str("gt") {
                    assert(n@[0] == 0x67 && n@[1] == 0x74);
                } else if n@ == str("apos") {
                    assert(n@[0] == 0x61 && n@[1] == 0x70 && n@[2] == 0x6F && n@[3] == 0x73);
                } else {
                    assert(n@[0] == 0x71 && n@[1] == 0x75 && n@[2] == 0x6F && n@[3] == 0x74);
                }
            }
        }
        None
    }
}

/// Whether `t` is a [68] `EntityRef`, given that it starts with `&` and ends at its first `;`.
/// A copy of its name and the name's scan: at most `3 * |t| + 3` steps.
fn entity_ref_x(t: &[u32]) -> (r: (bool, Ghost<nat>))
    requires
        t@.len() >= 2,
        t@[0] == 0x26,
        t@[t@.len() - 1] == 0x3B,
    ensures
        r.0 == p_entity_ref()(t@),
        r.1@ <= 3 * t@.len() + 3,
{
    let n = t.len();
    proof {
        reveal_strlit("&");
        reveal_strlit(";");
        assert(str("&") =~= seq![0x26u32]);
        assert(str(";") =~= seq![0x3Bu32]);
        pruvo_spec::interp::grammar::lemma_delimited(str("&"), pruvo_spec::names::p_name_grammar(), str(";"), t@);
        assert(t@.subrange(0, 1) =~= str("&"));
        assert(t@.subrange(n - 1, n as int) =~= str(";"));
    }
    let name = slice_subrange(t, 1, n - 1);
    let (e, Ghost(c)) = crate::lex::rec_name(name, 0);
    proof {
        assert(name@ =~= t@.subrange(1, n - 1));
        assert(name@.subrange(0, name@.len() as int) =~= name@);
        assert(c <= 2 * name@.len() + 2);
    }
    match e {
        Some(j) => {
            if j == name.len() {
                (true, Ghost((c + n + 1) as nat))
            } else {
                proof {
                    assert(!pruvo_spec::names::p_name_grammar()(name@)) by {
                        pruvo_spec::interp::names::lemma_name_grammar(name@);
                        if pruvo_spec::names::p_name_grammar()(name@) {
                            assert(pruvo_spec::names::p_name_char(name@[j as int]));
                        }
                    }
                }
                (false, Ghost((c + n + 1) as nat))
            }
        },
        None => {
            proof {
                assert(!pruvo_spec::names::p_name_grammar()(name@.subrange(0, name@.len() as int)));
            }
            (false, Ghost((c + n + 1) as nat))
        },
    }
}

/// The text `out` holds `pre` and then `o`.
pub open spec fn appended(out: Seq<u32>, pre: Seq<u32>, o: Seq<u32>) -> bool {
    out == pre + o
}

/// **What the reference `t` appends, as a piece of `item_l(nl_at(x, f))`**, if anything
/// (`interp::normalize::ref_piece`): its replacement text read at depth `f - 1`, a predefined
/// entity's character, or a legal `CharRef`'s character. `r.1` is the length of the replacement
/// texts read, at every depth; the cost is a rate per character of `t` and of those texts.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
#[allow(clippy::too_many_arguments)]
pub fn ref_into(
    t: &[u32],
    f: usize,
    out: &mut Vec<u32>,
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    rts: &[Option<Vec<u32>>],
    Ghost(x): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
) -> (r: (bool, Ghost<nat>, Ghost<nat>))
    requires
        nctx(nl, ids@, g, rts@, x, bs),
        t@.len() >= 2,
        t@[0] == 0x26,
        t@[t@.len() - 1] == 0x3B,
    ensures
        r.0 ==> exists|o: Seq<u32>| #[trigger] item_l(nl_at(x, f as nat))(t@, o) && appended(final(out)@, old(out)@, o),
        !r.0 ==> forall|oo: Seq<u32>| !#[trigger] item_l(nl_at(x, f as nat))(t@, oo),
        r.2@ <= (nrate(nl.v@.len() as nat) - 6) * t@.len() + nrate(nl.v@.len() as nat) * r.1@,
    decreases f, 0nat,
{
    let ghost inner = nl_at(x, f as nat);
    let ghost a = item_l(inner);
    let ghost kn = nl.v@.len() as nat;
    let ghost lg = clog(kn);
    let n = t.len();
    let (er, Ghost(c0)) = entity_ref_x(t);
    proof {
        assert((nrate(kn) - 6) * n >= 3 * (lg + 1) * n + 11 * n) by (nonlinear_arith)
            requires
                nrate(kn) == 3 * lg + 20,
                n >= 0,
        ;
        assert(nrate(kn) * 0 == 0);
    }
    if er {
        let ghost name = ref_name(t@);
        if f == 0 {
            proof {
                assert forall|oo: Seq<u32>| !#[trigger] a(t@, oo) by {
                    assert(!inner(ref_name(t@), oo));
                    if a(t@, oo) {
                        lemma_piece_l(inner, inner, t@, oo);
                        lemma_piece_s(inner, t@, oo);
                    }
                }
            }
            return (false, Ghost(0), Ghost(c0 + 1));
        }
        let ghost f1 = (f - 1) as nat;
        proof {
            assert(inner == nl_with(x, nl_at(x, f1)));
            reveal(names_ok);
        }
        let (fp, Ghost(c1)) = crate::entdecl::find_pos(nl.u.as_slice(), nl.v.as_slice(), nl.s.as_slice(), t, 1, n - 1);
        proof {
            assert(t@.subrange(1, n - 1) == name);
            assert((lg + 1) * (n - 2 + 4) <= 3 * (lg + 1) * n) by (nonlinear_arith)
                requires
                    n >= 2,
            ;
        }
        match fp {
            Some(xi) => {
                proof {
                    assert(crate::gerts::ids_ok(nl.u@, nl.v@, ids@, g));
                }
                let j = ids[xi];
                proof {
                    assert(g.gnm@[j as int] == name);
                    assert(rt_ok(rts@, g, x, j as int));
                }
                match &rts[j] {
                    Some(rr) => {
                        proof {
                            crate::rgraph::lemma_rt_of(rts@, g, x, bs, j as int, rr@);
                            assert(rt_of(x, name, rr@));
                        }
                        let ghost o0 = out@;
                        let (ok, Ghost(sz), Ghost(c2)) = norm_into(rr.as_slice(), f - 1, out, nl, ids, g, rts, Ghost(x), Ghost(bs));
                        proof {
                            if ok {
                                let o = choose|o: Seq<u32>| #[trigger] in_t_star(item_l(nl_at(x, f1)), rr@, o) && appended(out@, o0, o);
                                assert(inner(name, o));
                                assert(norm_leaf(inner)(t@, o));
                                assert(a(t@, o));
                            } else {
                                assert forall|oo: Seq<u32>| !#[trigger] a(t@, oo) by {
                                    if a(t@, oo) {
                                        lemma_piece_l(inner, inner, t@, oo);
                                        lemma_piece_s(inner, t@, oo);
                                        assert(inner(name, oo));
                                        let r2 = choose|r2: Seq<u32>| rt_of(x, name, r2) && in_t_star(item_l(nl_at(x, f1)), r2, oo);
                                        pruvo_spec::interp::entities::lemma_rt_of_unique(x, name, rr@, r2);
                                    }
                                }
                            }
                            assert(c2 <= nrate(kn) * (rr@.len() + sz) + 1);
                            assert(nrate(kn) * (rr@.len() + sz) == nrate(kn) * (rr@.len() + sz) as nat) by (nonlinear_arith);
                        }
                        (ok, Ghost((rr@.len() + sz) as nat), Ghost(c0 + c1 + c2 + 2))
                    },
                    None => {
                        proof {
                            assert forall|r2: Seq<u32>| !rt_of(x, name, r2) by {
                                crate::rgraph::lemma_rt_of(rts@, g, x, bs, j as int, r2);
                            }
                            reveal(tab_ok);
                            assert(crate::gebinds::ge_declares(x, name));
                            crate::oosa::lemma_declared_in(x, bs, name);
                            assert forall|oo: Seq<u32>| !#[trigger] a(t@, oo) by {
                                if a(t@, oo) {
                                    lemma_piece_l(inner, inner, t@, oo);
                                    lemma_piece_s(inner, t@, oo);
                                    assert(inner(name, oo));
                                }
                            }
                        }
                        (false, Ghost(0), Ghost(c0 + c1 + 2))
                    },
                }
            },
            None => {
                proof {
                    assert(!crate::gebinds::ge_declares(x, name));
                    crate::measures::lemma_no_rt(x, bs, name);
                    crate::oosa::lemma_declared_in(x, bs, name);
                }
                let nm = slice_subrange(t, 1, n - 1);
                proof {
                    assert(nm@ =~= name);
                }
                match predef_x(nm) {
                    Some(pc) => {
                        let ghost o0 = out@;
                        out.push(pc);
                        proof {
                            assert(out@ =~= o0 + seq![pc]);
                            assert(inner(name, seq![pc]));
                            assert(norm_leaf(inner)(t@, seq![pc]));
                            assert(a(t@, seq![pc]));
                            assert(appended(out@, o0, seq![pc]));
                        }
                        (true, Ghost(0), Ghost(c0 + c1 + n as nat + 3))
                    },
                    None => {
                        proof {
                            assert forall|oo: Seq<u32>| !#[trigger] a(t@, oo) by {
                                if a(t@, oo) {
                                    lemma_piece_l(inner, inner, t@, oo);
                                    lemma_piece_s(inner, t@, oo);
                                    assert(inner(name, oo));
                                }
                            }
                        }
                        (false, Ghost(0), Ghost(c0 + c1 + n as nat + 2))
                    },
                }
            },
        }
    } else {
        let (_isc, ch, Ghost(c1)) = crate::charref::char_ref(t);
        match ch {
            Some(ch) => {
                let ghost o0 = out@;
                out.push(ch);
                proof {
                    assert(out@ =~= o0 + seq![ch]);
                    assert(char_ref_value(t@) == ch as int);
                    assert(char_of_ref()(t@) == seq![ch]);
                    assert(legal_char_ref()(t@));
                    assert(a(t@, seq![ch]));
                    assert(appended(out@, o0, seq![ch]));
                }
                (true, Ghost(0), Ghost(c0 + c1 + 2))
            },
            None => {
                proof {
                    assert forall|oo: Seq<u32>| !#[trigger] a(t@, oo) by {
                        if a(t@, oo) {
                            lemma_piece_l(inner, inner, t@, oo);
                            lemma_piece_s(inner, t@, oo);
                        }
                    }
                }
                (false, Ghost(0), Ghost(c0 + c1 + 1))
            },
        }
    }
}

/// **The text `u` read with `item_l(nl_at(x, f))`, appended to `out`**, if it has a trace
/// (`interp::normalize::norm_text`): its characters as `att_char` appends them, and each
/// reference as `ref_into` reads it. `r.1` is the length of the replacement texts read, at every
/// depth; at most `nrate` steps per character of `u` and of those texts, and one.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
#[allow(clippy::too_many_arguments)]
pub fn norm_into(
    u: &[u32],
    f: usize,
    out: &mut Vec<u32>,
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    rts: &[Option<Vec<u32>>],
    Ghost(x): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
) -> (r: (bool, Ghost<nat>, Ghost<nat>))
    requires
        nctx(nl, ids@, g, rts@, x, bs),
    ensures
        r.0 ==> exists|o: Seq<u32>| #[trigger] in_t_star(item_l(nl_at(x, f as nat)), u@, o) && appended(final(out)@, old(out)@, o),
        !r.0 ==> forall|o: Seq<u32>| !#[trigger] in_t_star(item_l(nl_at(x, f as nat)), u@, o),
        r.2@ <= nrate(nl.v@.len() as nat) * (u@.len() + r.1@) + 1,
    decreases f, 1nat,
{
    let ghost inner = nl_at(x, f as nat);
    let ghost a = item_l(inner);
    let ghost kn = nl.v@.len() as nat;
    let ghost rate = nrate(kn) as int;
    let ghost pre = out@;
    proof {
        lemma_nl_agree(x, f as nat);
        lemma_t_scan_start(a, u@);
        assert(out@.subrange(pre.len() as int, out@.len() as int) =~= Seq::<u32>::empty());
    }
    let mut i: usize = 0;
    let ghost mut sz: nat = 0;
    let ghost mut cost: int = 1;
    while i < u.len()
        invariant
            nctx(nl, ids@, g, rts@, x, bs),
            inner == nl_at(x, f as nat),
            a == item_l(inner),
            agree(inner, inner),
            kn == nl.v@.len(),
            rate == nrate(kn),
            i <= u@.len(),
            out@.len() >= pre.len(),
            out@.subrange(0, pre.len() as int) == pre,
            t_scanned(a, u@, i as int, out@.subrange(pre.len() as int, out@.len() as int)),
            0 <= cost <= rate * (i + sz) + 1,
        decreases u@.len() - i,
    {
        let ghost acc = out@.subrange(pre.len() as int, out@.len() as int);
        proof {
            assert(rate * (i + sz) <= rate * (u@.len() + sz)) by (nonlinear_arith)
                requires
                    i <= u@.len(),
                    rate >= 0,
            ;
        }
        if u[i] != 0x26 {
            let ch = u[i];
            proof {
                lemma_first_char(inner, u@, i as int);
            }
            if !(pruvo_spec::interp::chars::is_char(ch) && ch != 0x3C) {
                proof {
                    lemma_t_scan_stuck(a, u@, i as int, acc);
                }
                return (false, Ghost(sz), Ghost(cost as nat));
            }
            let e: u32 = if ch == 0x20 || ch == 0x0D || ch == 0x0A || ch == 0x09 {
                0x20
            } else {
                ch
            };
            proof {
                let tt = u@.subrange(i as int, i + 1);
                assert(tt[0] == ch);
                assert(class(att_text_char())(tt));
                assert(att_char()(tt) == seq![e]);
                assert(a(tt, seq![e]));
                lemma_t_scan_step(a, u@, i as int, i + 1, acc, seq![e]);
            }
            out.push(e);
            proof {
                assert(out@.subrange(pre.len() as int, out@.len() as int) =~= acc + seq![e]);
                assert(out@.subrange(0, pre.len() as int) =~= pre);
                assert(rate * (i + 1 + sz) == rate * (i + sz) + rate) by (nonlinear_arith);
                cost = cost + 2;
            }
            i += 1;
        } else {
            let mut j: usize = i + 1;
            while j < u.len() && u[j] != 0x3B
                invariant
                    i < j <= u@.len(),
                    forall|q: int| i < q < j ==> u@[q] != 0x3B,
                decreases u@.len() - j,
            {
                j += 1;
            }
            if j >= u.len() {
                proof {
                    lemma_no_semicolon(inner, u@, i as int);
                    lemma_t_scan_stuck(a, u@, i as int, acc);
                }
                return (false, Ghost(sz), Ghost(cost as nat));
            }
            let t = slice_subrange(u, i, j + 1);
            proof {
                assert(t@ =~= u@.subrange(i as int, j + 1));
                lemma_first_ref(inner, u@, i as int, j as int);
            }
            let ghost o0 = out@;
            let (ok, Ghost(st), Ghost(cr)) = ref_into(t, f, out, nl, ids, g, rts, Ghost(x), Ghost(bs));
            if !ok {
                proof {
                    assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() implies !#[trigger] a(u@.subrange(i as int, kk), oo) by {
                        if a(u@.subrange(i as int, kk), oo) {
                            assert(kk == j + 1);
                        }
                    }
                    lemma_t_scan_stuck(a, u@, i as int, acc);
                }
                return (false, Ghost(sz), Ghost(cost as nat));
            }
            proof {
                let o = choose|o: Seq<u32>| #[trigger] a(t@, o) && appended(out@, o0, o);
                assert(t@[0] == u@[i as int]);
                assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() && #[trigger] a(u@.subrange(i as int, kk), oo) implies kk == j + 1
                    && oo == o by {
                    lemma_ref_piece(inner, t@, o, oo);
                }
                lemma_t_scan_step(a, u@, i as int, j + 1, acc, o);
                assert(out@.subrange(pre.len() as int, out@.len() as int) =~= acc + o);
                assert(out@.subrange(0, pre.len() as int) =~= pre);
                let l = j + 1 - i;
                assert(cr <= (rate - 6) * l + rate * st);
                assert(rate * (j + 1 + sz + st) == rate * (i + sz) + rate * l + rate * st) by (nonlinear_arith)
                    requires
                        l == j + 1 - i,
                ;
                assert((rate - 6) * l + 2 * l <= rate * l) by (nonlinear_arith)
                    requires
                        rate >= 20,
                        l >= 1,
                ;
                cost = cost + (j - i) + l + cr + 1;
                sz = sz + st;
            }
            i = j + 1;
        }
    }
    proof {
        let acc = out@.subrange(pre.len() as int, out@.len() as int);
        lemma_t_scan_done(a, u@, acc);
        assert(out@ =~= pre + acc);
    }
    (true, Ghost(sz), Ghost(cost as nat))
}

} // verus!
