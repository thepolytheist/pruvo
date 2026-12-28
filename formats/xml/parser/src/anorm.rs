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
use pruvo_xml_spec::entities::{ge_declared_in, predefined_entity};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{
    att_text_char, char_of_ref, legal_char_ref, predefined_char, ref_name, rt_of,
};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::normalize::{
    agree, item_l, lemma_first_char, lemma_first_ref, lemma_nl_agree, lemma_no_semicolon,
    lemma_piece_l, lemma_piece_s, lemma_ref_piece, nl_at, nl_with,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::{Sc, scan};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::traced::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::atoms_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::normalize::{att_char, norm_leaf};
#[cfg(verus_only)]
use pruvo_xml_spec::references::{char_ref_value, p_char_ref, p_entity_ref};
#[cfg(verus_only)]
use pruvo_xml_spec::traced::*;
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
pub fn predef_x(n: &[u32]) -> (r: Option<u32>)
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
pub fn entity_ref_x(t: &[u32]) -> (r: (bool, Ghost<nat>))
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
        pruvo_xml_spec::interp::grammar::lemma_delimited(str("&"), pruvo_xml_spec::names::p_name_grammar(), str(";"), t@);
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
                    assert(!pruvo_xml_spec::names::p_name_grammar()(name@)) by {
                        pruvo_xml_spec::interp::names::lemma_name_grammar(name@);
                        if pruvo_xml_spec::names::p_name_grammar()(name@) {
                            assert(pruvo_xml_spec::names::p_name_char(name@[j as int]));
                        }
                    }
                }
                (false, Ghost((c + n + 1) as nat))
            }
        },
        None => {
            proof {
                assert(!pruvo_xml_spec::names::p_name_grammar()(name@.subrange(0, name@.len() as int)));
            }
            (false, Ghost((c + n + 1) as nat))
        },
    }
}

/// The text `out` holds `pre` and then `o`.
pub open spec fn appended(out: Seq<u32>, pre: Seq<u32>, o: Seq<u32>) -> bool {
    out == pre + o
}

/// A reference in a trace: `(in an attribute value, name)`.
pub type RefT = (bool, Seq<u32>);

/// The references a read reads, with a measure of each.
pub type RMeas = (Seq<RefT>, Seq<(nat, nat, nat)>);

/// One piece of `expansion::att_text_t` traced to its references (`rt_refs(true, ..)`).
pub open spec fn bpiece() -> Traced<RefT> {
    t_alt(
        t_lang(class(att_text_char()), pruvo_xml_spec::expansion::nothing()),
        pruvo_xml_spec::expansion::reference_t(pruvo_xml_spec::expansion::nothing(), pruvo_xml_spec::expansion::name_leaf(true)),
    )
}

/// `ms` holds a measure of each reference of `ns` at depth `f` over `x` (`expansion::measure_at`).
pub open spec fn mfor(x: Seq<u32>, f: nat, ns: Seq<RefT>, ms: Seq<(nat, nat, nat)>) -> bool {
    &&& ms.len() == ns.len()
    &&& forall|k: int| 0 <= k < ns.len() ==> pruvo_xml_spec::expansion::measure_at(x, f)(ns[k].0, ns[k].1, #[trigger] ms[k])
}

/// What a read reports of its references: their trace, a measure of each, and that the measures'
/// sizes add up to `sz`.
pub open spec fn rmeas(x: Seq<u32>, f: nat, ns: Seq<RefT>, ms: Seq<(nat, nat, nat)>, sz: nat) -> bool {
    &&& mfor(x, f, ns, ms)
    &&& pruvo_xml_spec::expansion::combine_measures(ms).2 == sz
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
) -> (r: (bool, Ghost<nat>, Ghost<nat>, Ghost<RMeas>))
    requires
        nctx(nl, ids@, g, rts@, x, bs),
        t@.len() >= 2,
        t@[0] == 0x26,
        t@[t@.len() - 1] == 0x3B,
    ensures
        r.0 ==> exists|o: Seq<u32>| #[trigger] item_l(nl_at(x, f as nat))(t@, o) && appended(final(out)@, old(out)@, o),
        !r.0 ==> forall|oo: Seq<u32>| !#[trigger] item_l(nl_at(x, f as nat))(t@, oo),
        r.0 ==> final(out)@.len() <= old(out)@.len() + t@.len() + r.1@,
        r.0 ==> bpiece()(t@, r.3@.0) && rmeas(x, f as nat, r.3@.0, r.3@.1, r.1@),
        r.2@ <= (nrate(nl.v@.len() as nat) - 6) * t@.len() + nrate(nl.v@.len() as nat) * r.1@,
        f == 0 ==> r.1@ == 0,
        crate::readle::le_meas(x, crate::readle::arefs(t@), r.1@),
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
            return (false, Ghost(0), Ghost(c0 + 1), Ghost((Seq::empty(), Seq::empty())));
        }
        let ghost f1 = (f - 1) as nat;
        proof {
            assert(inner == nl_with(x, nl_at(x, f1)));
            reveal(names_ok);
        }
        let (fp, Ghost(c1)) = crate::nameidx::find_name(nl, t, 1, n - 1);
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
                        let (ok, Ghost(sz), Ghost(c2), Ghost(nm2)) = norm_into(rr.as_slice(), f - 1, out, nl, ids, g, rts, Ghost(x), Ghost(bs));
                        let ghost m1 = pruvo_xml_spec::expansion::combine_measures(nm2.1);
                        let ghost mm: (nat, nat, nat) = (m1.0 + 1, m1.1 + 1, m1.2 + rr@.len());
                        proof {
                            if ok {
                                assert(pruvo_xml_spec::expansion::rt_refs(true, rr@, nm2.0));
                                assert(pruvo_xml_spec::expansion::measures_of(pruvo_xml_spec::expansion::measure_at(x, f1), nm2.0, m1));
                                assert(pruvo_xml_spec::expansion::measure_at(x, f as nat) == pruvo_xml_spec::expansion::measure_with(
                                    x,
                                    pruvo_xml_spec::expansion::measure_at(x, f1),
                                ));
                                assert(pruvo_xml_spec::expansion::measure_at(x, f as nat)(true, name, mm));
                                assert(pruvo_xml_spec::expansion::name_leaf(true)(t@, seq![(true, name)]));
                                assert(bpiece()(t@, seq![(true, name)]));
                                assert(pruvo_xml_spec::expansion::combine_measures(seq![mm]) == mm) by {
                                    reveal_with_fuel(pruvo_xml_spec::expansion::combine_measures, 2);
                                }
                            }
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
                                        pruvo_xml_spec::interp::entities::lemma_rt_of_unique(x, name, rr@, r2);
                                    }
                                }
                            }
                            assert(c2 <= nrate(kn) * (rr@.len() + sz) + 1);
                            crate::readle::lemma_ref_le(x, t@, rr@, sz);
                            assert(nrate(kn) * (rr@.len() + sz) == nrate(kn) * (rr@.len() + sz) as nat) by (nonlinear_arith);
                        }
                        (ok, Ghost((rr@.len() + sz) as nat), Ghost(c0 + c1 + c2 + 2), Ghost((seq![(true, name)], seq![mm])))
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
                        (false, Ghost(0), Ghost(c0 + c1 + 2), Ghost((Seq::empty(), Seq::empty())))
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
                            assert(pruvo_xml_spec::expansion::measure_at(x, f as nat)(true, name, (0nat, 0nat, 0nat)));
                            assert(pruvo_xml_spec::expansion::name_leaf(true)(t@, seq![(true, name)]));
                            assert(bpiece()(t@, seq![(true, name)]));
                            assert(pruvo_xml_spec::expansion::combine_measures(seq![(0nat, 0nat, 0nat)]) == (0nat, 0nat, 0nat)) by {
                                reveal_with_fuel(pruvo_xml_spec::expansion::combine_measures, 2);
                            }
                        }
                        (true, Ghost(0), Ghost(c0 + c1 + n as nat + 3), Ghost((seq![(true, name)], seq![(0nat, 0nat, 0nat)])))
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
                        (false, Ghost(0), Ghost(c0 + c1 + n as nat + 2), Ghost((Seq::empty(), Seq::empty())))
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
                    assert(bpiece()(t@, Seq::<RefT>::empty()));
                    assert(pruvo_xml_spec::expansion::combine_measures(Seq::<(nat, nat, nat)>::empty()) == (0nat, 0nat, 0nat));
                }
                (true, Ghost(0), Ghost(c0 + c1 + 2), Ghost((Seq::empty(), Seq::empty())))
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
                (false, Ghost(0), Ghost(c0 + c1 + 1), Ghost((Seq::empty(), Seq::empty())))
            },
        }
    }
}

/// One reference `u[i..=j]` read, `st` long with its replacement texts, keeps `norm_into`'s cost
/// within its rate: the `;` searched for, the copy of the reference, its read and one more.
proof fn lemma_norm_cost(rate: int, n: int, i: int, j: int, sz: int, st: int, cr: int, cost: int)
    requires
        rate >= 20,
        0 <= i < j < n,
        0 <= sz,
        0 <= st,
        cost <= rate * (i + sz) + 1 + (n - i),
        cr <= (rate - 6) * (j + 1 - i) + rate * st,
    ensures
        cost + (j - i) + (j + 1 - i) + cr + 1 <= rate * (j + 1 + (sz + st)) + 1 + (n - (j + 1)),
        cost + (j - i) + (j + 1 - i) + cr + 1 <= rate * (n + (sz + st)) + 1,
{
    let l = j + 1 - i;
    let r = n - (j + 1);
    assert(rate * (j + 1 + (sz + st)) == rate * (i + sz) + rate * l + rate * st) by (nonlinear_arith)
        requires
            l == j + 1 - i,
    ;
    assert(rate * l == (rate - 6) * l + 6 * l) by (nonlinear_arith);
    assert(rate * (n + (sz + st)) == rate * (j + 1 + (sz + st)) + rate * r) by (nonlinear_arith)
        requires
            r == n - (j + 1),
    ;
    assert(rate * r >= r) by (nonlinear_arith)
        requires
            rate >= 20,
            r >= 0,
    ;
}

/// **The text `u` read with `item_l(nl_at(x, f))`, appended to `out`**, if it has a trace
/// (`interp::normalize::norm_text`): its characters as `att_char` appends them, and each
/// reference as `ref_into` reads it. `r.1` is the length of the replacement texts read, at every
/// depth; at most `nrate` steps per character of `u` and of those texts, and one. Room for `u` is
/// made at once, unless it starts with a reference: that text then makes its own.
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
) -> (r: (bool, Ghost<nat>, Ghost<nat>, Ghost<RMeas>))
    requires
        nctx(nl, ids@, g, rts@, x, bs),
    ensures
        r.0 ==> exists|o: Seq<u32>| #[trigger] in_t_star(item_l(nl_at(x, f as nat)), u@, o) && appended(final(out)@, old(out)@, o),
        !r.0 ==> forall|o: Seq<u32>| !#[trigger] in_t_star(item_l(nl_at(x, f as nat)), u@, o),
        r.0 ==> final(out)@.len() <= old(out)@.len() + u@.len() + r.1@,
        r.0 ==> in_t_star(bpiece(), u@, r.3@.0) && rmeas(x, f as nat, r.3@.0, r.3@.1, r.1@),
        r.2@ <= nrate(nl.v@.len() as nat) * (u@.len() + r.1@) + 1,
        f == 0 ==> r.1@ == 0,
        crate::readle::le_meas(x, crate::readle::arefs(u@), r.1@),
    decreases f, 1nat,
{
    hide(crate::readle::le_meas);
    hide(scan);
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
    if !u.is_empty() && u[0] != 0x26 {
        out.reserve(u.len());
    }
    let mut i: usize = 0;
    let ghost mut sz: nat = 0;
    // The room made: a step per character.
    let ghost mut cost: int = 1 + u@.len() as int;
    let ghost mut rns: Seq<RefT> = Seq::empty();
    let ghost mut rms: Seq<(nat, nat, nat)> = Seq::empty();
    proof {
        assert(u@.subrange(0, 0) =~= Seq::<u32>::empty());
        assert(pruvo_xml_spec::expansion::combine_measures(rms) == (0nat, 0nat, 0nat));
        crate::readle::lemma_arefs_start(x, u@);
    }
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
            out@.len() <= pre.len() + i + sz,
            t_scanned(a, u@, i as int, out@.subrange(pre.len() as int, out@.len() as int)),
            0 <= cost <= rate * (i + sz) + 1 + (u@.len() - i),
            in_t_star(bpiece(), u@.subrange(0, i as int), rns),
            rmeas(x, f as nat, rns, rms, sz),
            f == 0 ==> sz == 0,
            scan(false, Sc::Atx, u@.subrange(0, i as int)).0 == Sc::Atx,
            crate::readle::le_meas(x, crate::readle::arefs(u@.subrange(0, i as int)), sz),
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
            if !(pruvo_xml_spec::interp::chars::is_char(ch) && ch != 0x3C) {
                proof {
                    lemma_t_scan_stuck(a, u@, i as int, acc);
                    crate::readle::lemma_le_meas_upto(x, u@, i as int, sz);
                    assert(rate * (i + sz) + 1 + (u@.len() - i) <= rate * (u@.len() + sz)) by (nonlinear_arith)
                        requires
                            i < u@.len(),
                            rate >= 20,
                    ;
                }
                return (false, Ghost(sz), Ghost((cost + 1) as nat), Ghost((rns, rms)));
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
                cost = cost + 3;
                let tt = u@.subrange(i as int, i + 1);
                assert(class(att_text_char())(tt));
                assert(bpiece()(tt, Seq::<RefT>::empty()));
                pruvo_xml_spec::interp::traced::lemma_t_star_append(bpiece(), u@.subrange(0, i as int), rns, tt, Seq::<RefT>::empty());
                crate::readle::lemma_arefs_char(u@, i as int);
                assert(u@.subrange(0, i as int) + tt =~= u@.subrange(0, i + 1));
                assert(rns + Seq::<RefT>::empty() =~= rns);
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
                    crate::readle::lemma_le_meas_upto(x, u@, i as int, sz);
                    assert(rate * (i + sz) + 2 * (j - i) + 1 <= rate * (u@.len() + sz)) by (nonlinear_arith)
                        requires
                            i < j,
                            j == u@.len(),
                            rate >= 20,
                    ;
                }
                return (false, Ghost(sz), Ghost((cost + (j - i) + 1) as nat), Ghost((rns, rms)));
            }
            let t = slice_subrange(u, i, j + 1);
            proof {
                assert(t@ =~= u@.subrange(i as int, j + 1));
                lemma_first_ref(inner, u@, i as int, j as int);
            }
            let ghost o0 = out@;
            let (ok, Ghost(st), Ghost(cr), Ghost(tm)) = ref_into(t, f, out, nl, ids, g, rts, Ghost(x), Ghost(bs));
            if !ok {
                proof {
                    assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() implies !#[trigger] a(u@.subrange(i as int, kk), oo) by {
                        if a(u@.subrange(i as int, kk), oo) {
                            assert(kk == j + 1);
                        }
                    }
                    lemma_t_scan_stuck(a, u@, i as int, acc);
                    crate::readle::lemma_arefs_ref(u@, i as int, j as int);
                    crate::readle::lemma_le_meas_cat(x, crate::readle::arefs(u@.subrange(0, i as int)), crate::readle::arefs(t@), sz, st);
                    crate::readle::lemma_le_meas_upto(x, u@, j + 1, sz + st);
                    lemma_norm_cost(rate, u@.len() as int, i as int, j as int, sz as int, st as int, cr as int, cost);
                }
                return (false, Ghost(sz + st), Ghost((cost + (j - i) + (j + 1 - i) + cr + 1) as nat), Ghost((rns, rms)));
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
                lemma_norm_cost(rate, u@.len() as int, i as int, j as int, sz as int, st as int, cr as int, cost);
                let l = j + 1 - i;
                cost = cost + (j - i) + l + cr + 1;
                pruvo_xml_spec::interp::traced::lemma_t_star_append(bpiece(), u@.subrange(0, i as int), rns, t@, tm.0);
                crate::readle::lemma_arefs_ref(u@, i as int, j as int);
                crate::readle::lemma_le_meas_cat(x, crate::readle::arefs(u@.subrange(0, i as int)), crate::readle::arefs(t@), sz, st);
                assert(u@.subrange(0, i as int) + t@ =~= u@.subrange(0, j + 1));
                crate::treesum::lemma_combine_cat(rms, tm.1);
                let rms2 = rms + tm.1;
                assert forall|k: int| 0 <= k < (rns + tm.0).len() implies pruvo_xml_spec::expansion::measure_at(x, f as nat)(
                    (rns + tm.0)[k].0,
                    (rns + tm.0)[k].1,
                    #[trigger] rms2[k],
                ) by {
                    if k < rns.len() {
                        assert(rms2[k] == rms[k]);
                    } else {
                        assert(rms2[k] == tm.1[k - rns.len()]);
                    }
                }
                rns = rns + tm.0;
                rms = rms2;
                sz = sz + st;
            }
            i = j + 1;
        }
    }
    proof {
        let acc = out@.subrange(pre.len() as int, out@.len() as int);
        lemma_t_scan_done(a, u@, acc);
        assert(out@ =~= pre + acc);
        assert(u@.subrange(0, u@.len() as int) =~= u@);
    }
    (true, Ghost(sz), Ghost(cost as nat), Ghost((rns, rms)))
}

/// `normalize::att_collapse` (§3.3.3, last paragraph), with at most `3 * |o| + 1` steps.
pub fn collapse_x(o: &[u32]) -> (r: (Vec<u32>, Ghost<nat>))
    ensures
        r.0@ == pruvo_xml_spec::normalize::att_collapse(o@),
        r.1@ <= 3 * o@.len() + 1,
{
    let mut out: Vec<u32> = Vec::new();
    let mut started = false;
    let mut gap = false;
    let mut i: usize = 0;
    proof {
        assert(o@.subrange(0, o@.len() as int) =~= o@);
        assert(out@ + pruvo_xml_spec::normalize::collapse_from(o@, false, false) =~= pruvo_xml_spec::normalize::att_collapse(o@));
    }
    while i < o.len()
        invariant
            i <= o@.len(),
            out@ + pruvo_xml_spec::normalize::collapse_from(o@.subrange(i as int, o@.len() as int), started, gap)
                == pruvo_xml_spec::normalize::att_collapse(o@),
        decreases o@.len() - i,
    {
        let ghost o0 = out@;
        proof {
            pruvo_xml_spec::interp::normalize::lemma_collapse_step(o@, i as int, started, gap);
        }
        if o[i] == 0x20 {
            gap = started;
        } else {
            if gap {
                out.push(0x20);
            }
            out.push(o[i]);
            started = true;
            gap = false;
        }
        i += 1;
        proof {
            if o@[i - 1] != 0x20 {
                if o0.len() + 2 == out@.len() {
                    assert(out@ =~= o0 + seq![0x20u32] + seq![o@[i - 1]]);
                } else {
                    assert(out@ =~= o0 + Seq::<u32>::empty() + seq![o@[i - 1]]);
                }
            }
        }
        assert(out@ + pruvo_xml_spec::normalize::collapse_from(o@.subrange(i as int, o@.len() as int), started, gap)
            =~= pruvo_xml_spec::normalize::att_collapse(o@));
    }
    proof {
        assert(out@ =~= out@ + pruvo_xml_spec::normalize::collapse_from(o@.subrange(i as int, o@.len() as int), started, gap));
    }
    (out, Ghost((3 * o@.len() + 1) as nat))
}

/// The names that can be read over `x` (`interp::treefuel::can_norm`): the table's, then the five
/// predefined ones.
pub open spec fn all_names(g: &GeTab) -> Seq<Seq<u32>> {
    g.gnm@ + seq![str("amp"), str("lt"), str("gt"), str("apos"), str("quot")]
}

/// The depth the parser reads values at: enough for any value (`lemma_att_value_builder`).
pub open spec fn fa_of(g: &GeTab) -> nat {
    (g.gnm@.len() + 5) as nat
}

/// `all_names` covers the names that can be read over `x`.
pub proof fn lemma_covers(nl: &Names, ids: Seq<usize>, g: &GeTab, rts: Seq<Option<Vec<u32>>>, x: Seq<u32>, bs: Seq<int>)
    requires
        nctx(nl, ids, g, rts, x, bs),
    ensures
        pruvo_xml_spec::interp::treefuel::covers_x(x, all_names(g)),
        all_names(g).len() == fa_of(g),
{
    let all = all_names(g);
    assert forall|n: Seq<u32>| #[trigger] pruvo_xml_spec::interp::treefuel::can_norm(x, n) implies all.contains(n) by {
        if exists|r: Seq<u32>| rt_of(x, n, r) {
            if !crate::gebinds::ge_declares(x, n) {
                crate::measures::lemma_no_rt(x, bs, n);
            }
            reveal(tab_ok);
            let j = choose|j: int| 0 <= j < g.gnm@.len() && g.gnm@[j] == n;
            assert(all[j] == n);
        } else {
            assert(predefined_entity(n));
            let k = g.gnm@.len() as int;
            if n == str("amp") {
                assert(all[k] == n);
            } else if n == str("lt") {
                assert(all[k + 1] == n);
            } else if n == str("gt") {
                assert(all[k + 2] == n);
            } else if n == str("apos") {
                assert(all[k + 3] == n);
            } else {
                assert(all[k + 4] == n);
            }
        }
    }
}

/// What normalizing the value `v` may cost: its copy, its reading, and the collapse.
pub open spec fn an_cost(kn: nat, l: int, sz: int) -> int {
    (nrate(kn) + 4) * (l + sz) + 4
}

/// **The normalized value of the [10] `AttValue` `v` of an attribute of declared type `ty`**
/// (`normalize::att_norm`, §3.3.3), read over the tables of `x`: `None` exactly when it has none.
/// `r.1` is the length of the replacement texts read.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
pub fn att_norm_x(
    cdata: bool,
    v: &[u32],
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    rts: &[Option<Vec<u32>>],
    Ghost(ty): Ghost<Seq<u32>>,
    Ghost(x): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
) -> (r: (Option<Vec<u32>>, Ghost<nat>, Ghost<nat>, Ghost<RMeas>))
    requires
        nctx(nl, ids@, g, rts@, x, bs),
        cdata == (ty == str("CDATA")),
        pruvo_xml_spec::common::p_att_value()(v@),
        v@.len() >= 2,
    ensures
        r.0 is None ==> forall|o: Seq<u32>| !#[trigger] pruvo_xml_spec::normalize::att_norm(x, ty, v@, o),
        r.0 matches Some(o) ==> pruvo_xml_spec::normalize::att_norm(x, ty, v@, o@),
        r.0 matches Some(o) ==> forall|o2: Seq<u32>| #[trigger] pruvo_xml_spec::normalize::att_norm(x, ty, v@, o2) ==> o2 == o@,
        r.2@ <= an_cost(nl.v@.len() as nat, v@.len() as int, r.1@ as int),
        r.0 is Some ==> in_t_star(bpiece(), v@.subrange(1, v@.len() - 1), r.3@.0) && rmeas(x, fa_of(g), r.3@.0, r.3@.1, r.1@),
        crate::readle::le_meas(x, crate::readle::arefs(v@.subrange(1, v@.len() - 1)), r.1@),
{
    let ghost kn = nl.v@.len() as nat;
    let fa = g.gk.len() + 5;
    proof {
        reveal(nctx);
        assert(g.gk@.len() == g.gnm@.len()) by {
            reveal(tab_ok);
        }
        assert(fa == fa_of(g));
        lemma_covers(nl, ids@, g, rts@, x, bs);
    }
    let inside = slice_subrange(v, 1, v.len() - 1);
    // `norm_into` makes the room.
    let mut u: Vec<u32> = Vec::new();
    let (ok, Ghost(sz), Ghost(c1), Ghost(nm)) = norm_into(inside, fa, &mut u, nl, ids, g, rts, Ghost(x), Ghost(bs));
    proof {
        assert(inside@ =~= v@.subrange(1, v@.len() - 1));
        assert(nrate(kn) * (inside@.len() + sz) <= nrate(kn) * (v@.len() + sz)) by (nonlinear_arith)
            requires
                inside@.len() <= v@.len(),
        ;
    }
    if !ok {
        proof {
            assert forall|o: Seq<u32>| !#[trigger] pruvo_xml_spec::normalize::att_norm(x, ty, v@, o) by {
                if pruvo_xml_spec::normalize::att_norm(x, ty, v@, o) {
                    let u2 = choose|u2: Seq<u32>| #[trigger] pruvo_xml_spec::normalize::att_value_norm(x, v@, u2) && o == if ty == str("CDATA") {
                        u2
                    } else {
                        pruvo_xml_spec::normalize::att_collapse(u2)
                    };
                    pruvo_xml_spec::interp::treefuel::lemma_att_value_builder(x, all_names(g), fa as nat, v@, u2);
                    assert(in_t_star(item_l(nl_at(x, fa as nat)), inside@, u2));
                }
            }
            assert(c1 <= nrate(kn) * (v@.len() + sz) + 1);
            assert(nrate(kn) * (v@.len() + sz) + 4 * (v@.len() + sz) == (nrate(kn) + 4) * (v@.len() + sz)) by (nonlinear_arith);
        }
        return (None, Ghost(sz), Ghost(v@.len() as nat + c1 + 1), Ghost(nm));
    }
    proof {
        let w = choose|w: Seq<u32>| #[trigger] in_t_star(item_l(nl_at(x, fa as nat)), inside@, w) && appended(u@, Seq::<u32>::empty(), w);
        assert(u@ =~= w);
        assert(pruvo_xml_spec::interp::normalize::att_value_norm_l(x, fa as nat, v@, u@));
        pruvo_xml_spec::interp::normalize::lemma_att_value_norm_l_sub(x, fa as nat, v@, u@);
    }
    let ghost lu = u@.len();
    let (o, Ghost(c2)) = if cdata {
        (u, Ghost(0nat))
    } else {
        collapse_x(u.as_slice())
    };
    proof {
        assert(pruvo_xml_spec::normalize::att_norm(x, ty, v@, o@));
        assert forall|o2: Seq<u32>| #[trigger] pruvo_xml_spec::normalize::att_norm(x, ty, v@, o2) implies o2 == o@ by {
            pruvo_xml_spec::interp::normalize::lemma_att_norm_unique(x, ty, v@, o2, o@);
        }
        assert(lu <= v@.len() + sz);
        assert(c2 <= 3 * v@.len() + 3 * sz + 1);
        assert(nrate(kn) * (v@.len() + sz) + 4 * (v@.len() + sz) == (nrate(kn) + 4) * (v@.len() + sz)) by (nonlinear_arith);
    }
    (Some(o), Ghost(sz), Ghost(v@.len() as nat + c1 + c2 + 1), Ghost(nm))
}


// --- Values without entity references ------------------------------------------------------------

/// A piece of an [10] `AttValue` between its quotes, traced to its entity references, with `cl` the
/// characters it allows unescaped.
pub open spec fn vpiece(cl: spec_fn(u32) -> bool) -> Traced<RefT> {
    t_alt(
        t_lang(class(cl), pruvo_xml_spec::expansion::nothing()),
        pruvo_xml_spec::expansion::reference_t(pruvo_xml_spec::expansion::nothing(), pruvo_xml_spec::expansion::name_leaf(true)),
    )
}

/// A [66] `CharRef` starts with `&#`, so it is no [68] `EntityRef`.
pub proof fn lemma_char_ref_hash(t: Seq<u32>)
    requires
        p_char_ref()(t),
    ensures
        t.len() >= 3,
        t[0] == 0x26,
        t[1] == 0x23,
        !p_entity_ref()(t),
{
    pruvo_xml_spec::interp::references::lemma_reference_shape(t);
    reveal_strlit("&#");
    reveal_strlit("&#x");
    reveal_strlit(";");
    pruvo_xml_spec::interp::grammar::lemma_delimited(str("&#"), plus(class(pruvo_xml_spec::prolog::digit())), str(";"), t);
    pruvo_xml_spec::interp::grammar::lemma_delimited(str("&#x"), plus(class(pruvo_xml_spec::references::hex_digit())), str(";"), t);
    assert(str("&#") =~= seq![0x26u32, 0x23]);
    assert(str("&#x") =~= seq![0x26u32, 0x23, 0x78]);
    if cat(lit(str("&#")), cat(plus(class(pruvo_xml_spec::prolog::digit())), lit(str(";"))))(t) {
        assert(t.subrange(0, 2)[1] == t[1]);
    } else {
        assert(t.subrange(0, 3)[1] == t[1]);
    }
    pruvo_xml_spec::interp::refscan::lemma_ref_mid(t);
}

/// **A text whose pieces read no entity reference reads the same under any names**: each of its
/// pieces is a character or a [66] `CharRef`.
proof fn lemma_plain_items(
    cl: spec_fn(u32) -> bool,
    i1: spec_fn(Seq<u32>, Seq<u32>) -> bool,
    i2: spec_fn(Seq<u32>, Seq<u32>) -> bool,
    u: Seq<u32>,
    o: Seq<u32>,
)
    requires
        forall|c: u32| #[trigger] cl(c) ==> c != 0x26,
        in_t_star(vpiece(cl), u, Seq::<RefT>::empty()),
        in_t_star(item_l(i1), u, o),
    ensures
        in_t_star(item_l(i2), u, o),
    decreases u.len(),
{
    if u.len() > 0 {
        let (k1, j1) = choose|k1: int, j1: int|
            1 <= k1 <= u.len() && 0 <= j1 <= o.len() && #[trigger] item_l(i1)(u.subrange(0, k1), o.subrange(0, j1)) && in_t_star(
                item_l(i1),
                u.subrange(k1, u.len() as int),
                o.subrange(j1, o.len() as int),
            );
        let e = Seq::<RefT>::empty();
        let (k2, j2) = choose|k2: int, j2: int|
            1 <= k2 <= u.len() && 0 <= j2 <= e.len() && #[trigger] vpiece(cl)(u.subrange(0, k2), e.subrange(0, j2)) && in_t_star(
                vpiece(cl),
                u.subrange(k2, u.len() as int),
                e.subrange(j2, e.len() as int),
            );
        let t1 = u.subrange(0, k1);
        let o1 = o.subrange(0, j1);
        let t2 = u.subrange(0, k2);
        assert(j2 == 0);
        assert(e.subrange(0, j2) =~= e);
        assert(e.subrange(j2, e.len() as int) =~= e);
        // The reference piece is a `CharRef`: an `EntityRef` would emit its name.
        if pruvo_xml_spec::expansion::name_leaf(true)(t2, e) {
            assert(e.len() == 1);
        }
        assert(t2[0] == u[0]);
        assert(t1[0] == u[0]);
        if u[0] != 0x26 {
            lemma_first_char(i1, u, 0);
            if p_char_ref()(t2) {
                lemma_char_ref_hash(t2);
            }
            assert(class(cl)(t2));
            assert(k2 == 1);
            assert(k1 == 1);
            assert(t1 =~= u.subrange(0, 1));
            assert(class(att_text_char())(t1));
            assert(item_l(i2)(t1, o1));
        } else {
            assert(!cl(u[0]));
            assert(p_char_ref()(t2));
            lemma_char_ref_hash(t2);
            assert(pruvo_xml_spec::references::p_reference()(t2));
            pruvo_xml_spec::interp::references::lemma_reference_shape(t2);
            assert forall|q: int| 0 < q < k2 - 1 implies u[q] != 0x3B by {
                assert(t2[q] == u[q]);
            }
            assert(t2[k2 - 1] == u[k2 - 1]);
            lemma_first_ref(i1, u, 0, k2 - 1);
            assert(k1 == k2);
            assert(t1 == t2);
            lemma_piece_l(i1, i1, t1, o1);
            lemma_piece_s(i1, t1, o1);
            assert(legal_char_ref()(t1));
            assert(item_l(i2)(t1, o1));
        }
        lemma_plain_items(cl, i1, i2, u.subrange(k1, u.len() as int), o.subrange(j1, o.len() as int));
        assert(item_l(i2)(u.subrange(0, k1), o.subrange(0, j1)));
    }
}

/// An [10] `AttValue` traced to no entity reference: between its quotes, pieces of the kind its
/// quote allows, none an `EntityRef`.
proof fn lemma_value_pieces(v: Seq<u32>) -> (cl: spec_fn(u32) -> bool)
    requires
        pruvo_xml_spec::expansion::att_value_t(
            pruvo_xml_spec::expansion::nothing(),
            pruvo_xml_spec::expansion::nothing(),
            pruvo_xml_spec::expansion::name_leaf(true),
        )(v, Seq::<RefT>::empty()),
    ensures
        v.len() >= 2,
        cl == pruvo_xml_spec::common::att_value_char_dquote() || cl == pruvo_xml_spec::common::att_value_char_squote(),
        forall|c: u32| #[trigger] cl(c) ==> c != 0x26,
        in_t_star(vpiece(cl), v.subrange(1, v.len() - 1), Seq::<RefT>::empty()),
{
    reveal_strlit("\"");
    reveal_strlit("'");
    let em = Seq::<RefT>::empty();
    let p = pruvo_xml_spec::expansion::nothing::<RefT>();
    let dq = pruvo_xml_spec::common::att_value_char_dquote();
    let sq = pruvo_xml_spec::common::att_value_char_squote();
    let side = |q: Seq<u32>, c: spec_fn(u32) -> bool| t_cat(t_lang(lit(q), p), t_cat(t_star(vpiece(c)), t_lang(lit(q), p)));
    assert(side(str("\""), dq)(v, em) || side(str("'"), sq)(v, em));
    let (q, c) = if side(str("\""), dq)(v, em) {
        (str("\""), dq)
    } else {
        (str("'"), sq)
    };
    assert(side(q, c)(v, em));
    assert(q.len() == 1);
    let (i, j) = choose|i: int, j: int|
        0 <= i <= v.len() && 0 <= j <= em.len() && t_lang(lit(q), p)(v.subrange(0, i), em.subrange(0, j)) && t_cat(
            t_star(vpiece(c)),
            t_lang(lit(q), p),
        )(v.subrange(i, v.len() as int), em.subrange(j, em.len() as int));
    assert(i == 1);
    assert(j == 0);
    let r = v.subrange(1, v.len() as int);
    assert(em.subrange(j, em.len() as int) =~= em);
    let (i2, j2) = choose|i2: int, j2: int|
        0 <= i2 <= r.len() && 0 <= j2 <= em.len() && t_star(vpiece(c))(r.subrange(0, i2), em.subrange(0, j2)) && t_lang(lit(q), p)(
            r.subrange(i2, r.len() as int),
            em.subrange(j2, em.len() as int),
        );
    assert(r.len() - i2 == 1);
    assert(j2 == 0);
    assert(em.subrange(0, j2) =~= em);
    assert(r.subrange(0, i2) =~= v.subrange(1, v.len() - 1));
    c
}

/// **An [10] `AttValue` that references no entity normalizes the same over any declarations**: as
/// its pieces read under any names.
pub proof fn lemma_plain_norm(y: Seq<u32>, e: spec_fn(Seq<u32>, Seq<u32>) -> bool, v: Seq<u32>, w: Seq<u32>)
    requires
        forall|n: Seq<u32>, t: Seq<u32>| !#[trigger] e(n, t),
        pruvo_xml_spec::expansion::att_value_t(
            pruvo_xml_spec::expansion::nothing(),
            pruvo_xml_spec::expansion::nothing(),
            pruvo_xml_spec::expansion::name_leaf(true),
        )(v, Seq::<RefT>::empty()),
        pruvo_xml_spec::common::p_att_value()(v),
    ensures
        v.len() >= 2,
        pruvo_xml_spec::normalize::att_value_norm(y, v, w) == in_t_star(item_l(e), v.subrange(1, v.len() - 1), w),
{
    let cl = lemma_value_pieces(v);
    let u = v.subrange(1, v.len() - 1);
    if pruvo_xml_spec::normalize::att_value_norm(y, v, w) {
        let f = choose|f: nat| #[trigger] t_star(pruvo_xml_spec::normalize::att_item(pruvo_xml_spec::normalize::norm_at(y, f)))(u, w);
        lemma_plain_items(cl, pruvo_xml_spec::normalize::norm_at(y, f), e, u, w);
    }
    if in_t_star(item_l(e), u, w) {
        pruvo_xml_spec::interp::normalize::lemma_items_mono(e, pruvo_xml_spec::normalize::norm_at(y, 0));
        assert(t_star(pruvo_xml_spec::normalize::att_item(pruvo_xml_spec::normalize::norm_at(y, 0)))(u, w));
    }
}


/// **The normalized value of an [10] `AttValue` `v` that references no entity**, over any
/// declarations `y` (`normalize::att_norm`): its pieces read at depth 0, where no name has a text,
/// over any tables. `None` exactly when it has none.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
pub fn att_norm_plain(
    cdata: bool,
    v: &[u32],
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    rts: &[Option<Vec<u32>>],
    Ghost(ty): Ghost<Seq<u32>>,
    Ghost(x): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(y): Ghost<Seq<u32>>,
) -> (r: (Option<Vec<u32>>, Ghost<nat>))
    requires
        nctx(nl, ids@, g, rts@, x, bs),
        cdata == (ty == str("CDATA")),
        pruvo_xml_spec::common::p_att_value()(v@),
        pruvo_xml_spec::expansion::att_value_t(
            pruvo_xml_spec::expansion::nothing(),
            pruvo_xml_spec::expansion::nothing(),
            pruvo_xml_spec::expansion::name_leaf(true),
        )(v@, Seq::<RefT>::empty()),
    ensures
        r.0 is None ==> forall|o: Seq<u32>| !#[trigger] pruvo_xml_spec::normalize::att_norm(y, ty, v@, o),
        r.0 matches Some(o) ==> pruvo_xml_spec::normalize::att_norm(y, ty, v@, o@),
        r.0 matches Some(o) ==> forall|o2: Seq<u32>| #[trigger] pruvo_xml_spec::normalize::att_norm(y, ty, v@, o2) ==> o2 == o@,
        r.1@ <= an_cost(nl.v@.len() as nat, v@.len() as int, 0),
{
    let ghost kn = nl.v@.len() as nat;
    let ghost e = nl_at(x, 0);
    proof {
        lemma_value_pieces(v@);
        assert forall|n: Seq<u32>, t: Seq<u32>| !#[trigger] e(n, t) by {}
    }
    let inside = slice_subrange(v, 1, v.len() - 1);
    // `norm_into` makes the room.
    let mut u: Vec<u32> = Vec::new();
    let (ok, Ghost(sz), Ghost(c1), Ghost(_nm)) = norm_into(inside, 0, &mut u, nl, ids, g, rts, Ghost(x), Ghost(bs));
    proof {
        assert(inside@ =~= v@.subrange(1, v@.len() - 1));
        assert(sz == 0);
        assert(nrate(kn) * (inside@.len() + 0) <= nrate(kn) * (v@.len() + 0)) by (nonlinear_arith)
            requires
                inside@.len() <= v@.len(),
        ;
        assert(nrate(kn) * v@.len() + 4 * v@.len() == (nrate(kn) + 4) * (v@.len() + 0)) by (nonlinear_arith);
    }
    if !ok {
        proof {
            assert forall|o: Seq<u32>| !#[trigger] pruvo_xml_spec::normalize::att_norm(y, ty, v@, o) by {
                if pruvo_xml_spec::normalize::att_norm(y, ty, v@, o) {
                    let u2 = choose|u2: Seq<u32>| #[trigger] pruvo_xml_spec::normalize::att_value_norm(y, v@, u2) && o == if ty == str("CDATA") {
                        u2
                    } else {
                        pruvo_xml_spec::normalize::att_collapse(u2)
                    };
                    lemma_plain_norm(y, e, v@, u2);
                    assert(in_t_star(item_l(e), inside@, u2));
                }
            }
        }
        return (None, Ghost(v@.len() as nat + c1 + 1));
    }
    proof {
        let w = choose|w: Seq<u32>| #[trigger] in_t_star(item_l(e), inside@, w) && appended(u@, Seq::<u32>::empty(), w);
        assert(u@ =~= w);
        lemma_plain_norm(y, e, v@, u@);
    }
    let ghost lu = u@.len();
    let (o, Ghost(c2)) = if cdata {
        (u, Ghost(0nat))
    } else {
        collapse_x(u.as_slice())
    };
    proof {
        assert(pruvo_xml_spec::normalize::att_value_norm(y, v@, u@));
        assert(pruvo_xml_spec::normalize::att_norm(y, ty, v@, o@));
        assert forall|o2: Seq<u32>| #[trigger] pruvo_xml_spec::normalize::att_norm(y, ty, v@, o2) implies o2 == o@ by {
            pruvo_xml_spec::interp::normalize::lemma_att_norm_unique(y, ty, v@, o2, o@);
        }
        assert(lu <= v@.len());
        assert(c2 <= 3 * v@.len() + 1);
    }
    (Some(o), Ghost(v@.len() as nat + c1 + c2 + 1))
}

} // verus!
