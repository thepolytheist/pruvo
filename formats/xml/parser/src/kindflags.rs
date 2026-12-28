//! The kind of each entry of Bind's table (decision 0018, step 5d; decision 0020): a flag per
//! entry, set when the DTD as read binds the entry's name in a kind (unparsed, or external), from
//! the sorted list of the names bound in that kind (`badnames::bad_names`). One lookup in the list
//! of bound names (`gerts::ge_names`) per name of the kind. Parsed Entity and No External Entity
//! References on the references the search reaches read these flags (`namechecks`).

#[cfg(verus_only)]
use crate::atts::att_name;
use crate::badnames::Names;
#[cfg(verus_only)]
use crate::bind::NONE;
use crate::entdecl::find_pos;
#[cfg(verus_only)]
use crate::entdecl::in_list;
#[cfg(verus_only)]
use crate::gebinds::{ge_bound, ge_declares};
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::rgraph::{names_ok, tab_ok};
#[cfg(verus_only)]
use crate::sortnames::{clog, w1, wrange};
use pruvo_xml_spec::grammar::Lang;
use vstd::prelude::*;

verus! {

/// A name bound in some kind is bound.
proof fn lemma_bound_declares(pre: Seq<u32>, n: Seq<u32>, def: Lang)
    requires
        ge_bound(pre, n, def),
    ensures
        ge_declares(pre, n),
{
}

/// The flags of the entries of `g` whose name the DTD as read `pre` binds in `def`: `res.0[j]` is
/// `ge_bound(pre, gnm[j], def)`. Each flag's iteration and push, then a lookup per name of `bad`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(unused_variables, clippy::single_match)]
pub fn kind_flags(
    bad: &Names,
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    Ghost(pre): Ghost<Seq<u32>>,
    Ghost(def): Ghost<Lang>,
) -> (res: (Vec<bool>, Ghost<nat>))
    requires
        tab_ok(g, pre),
        names_ok(nl, ids@, g, pre),
        crate::badnames::names_ok(bad, pre, def),
    ensures
        res.0@.len() == g.gnm@.len(),
        forall|j: int| 0 <= j < g.gnm@.len() ==> #[trigger] res.0@[j] == ge_bound(pre, g.gnm@[j], def),
        res.1@ <= 2 * g.gnm@.len() + 2 * (clog(nl.v@.len() as nat) + 1) * wrange(bad.v@, 0, bad.v@.len() as int) + 2 * bad.v@.len()
            + 1,
{
    let n = g.gk.len();
    let mut f: Vec<bool> = Vec::new();
    let mut j: usize = 0;
    while j < n
        invariant
            n == g.gk@.len() == g.gnm@.len(),
            j <= n,
            f@ =~= Seq::new(j as nat, |_i: int| false),
        decreases n - j,
    {
        f.push(false);
        j += 1;
    }
    let ghost lg = clog(nl.v@.len() as nat);
    let ghost mut cost: int = 2 * n;
    let mut x: usize = 0;
    while x < bad.v.len()
        invariant
            tab_ok(g, pre),
            names_ok(nl, ids@, g, pre),
            crate::badnames::names_ok(bad, pre, def),
            n == g.gk@.len() == g.gnm@.len(),
            f@.len() == n,
            x <= bad.v@.len(),
            lg == clog(nl.v@.len() as nat),
            forall|j2: int| 0 <= j2 < n && #[trigger] f@[j2] ==> ge_bound(pre, g.gnm@[j2], def),
            forall|y: int, j2: int|
                0 <= y < x && 0 <= j2 < n && #[trigger] att_name(bad.u@, bad.v@[y]) == #[trigger] g.gnm@[j2] ==> f@[j2],
            0 <= cost <= 2 * n + 2 * (lg + 1) * wrange(bad.v@, 0, x as int) + 2 * x,
        decreases bad.v@.len() - x,
    {
        let a = bad.v[x];
        let ghost nm = att_name(bad.u@, bad.v@[x as int]);
        proof {
            assert(a.start <= a.name_end <= bad.u@.len());
            assert(in_list(bad.u@, bad.v@, nm));
            assert(ge_bound(pre, nm, def));
            lemma_bound_declares(pre, nm, def);
            assert(in_list(nl.u@, nl.v@, nm));
        }
        let (p, Ghost(c1)) = find_pos(nl.u.as_slice(), nl.v.as_slice(), nl.s.as_slice(), bad.u.as_slice(), a.start, a.name_end);
        let ghost f0 = f@;
        match p {
            Some(q) => {
                let e = ids[q];
                proof {
                    assert(att_name(nl.u@, nl.v@[q as int]) == g.gnm@[e as int]);
                    assert(g.gnm@[e as int] == nm);
                }
                f.set(e, true);
                proof {
                    assert forall|y: int, j2: int|
                        0 <= y < x + 1 && 0 <= j2 < n && #[trigger] att_name(bad.u@, bad.v@[y]) == #[trigger] g.gnm@[j2] implies f@[j2] by {
                        if y == x {
                            assert(g.gnm@[j2] == g.gnm@[e as int]);
                            assert(j2 == e);
                        } else {
                            assert(f0[j2]);
                        }
                    }
                }
            },
            None => {
                proof {
                    assert(false);
                }
            },
        }
        proof {
            let l = a.name_end - a.start;
            assert(w1(bad.v@, x as int) == l + 2);
            assert(wrange(bad.v@, 0, x + 1) == wrange(bad.v@, 0, x as int) + w1(bad.v@, x as int));
            assert(c1 <= (lg + 1) * (l + 4) + 1);
            assert((lg + 1) * (l + 4) <= 2 * (lg + 1) * (l + 2)) by (nonlinear_arith)
                requires
                    lg >= 0,
                    l >= 0,
            ;
            assert(2 * (lg + 1) * wrange(bad.v@, 0, x as int) + 2 * (lg + 1) * (l + 2) == 2 * (lg + 1) * wrange(bad.v@, 0, x + 1))
                by (nonlinear_arith)
                requires
                    wrange(bad.v@, 0, x + 1) == wrange(bad.v@, 0, x as int) + l + 2,
            ;
            cost = cost + c1 + 1;
        }
        x += 1;
    }
    proof {
        assert forall|j2: int| 0 <= j2 < n implies #[trigger] f@[j2] == ge_bound(pre, g.gnm@[j2], def) by {
            if ge_bound(pre, g.gnm@[j2], def) {
                assert(in_list(bad.u@, bad.v@, g.gnm@[j2]));
                let y = choose|y: int| 0 <= y < bad.v@.len() && #[trigger] att_name(bad.u@, bad.v@[y]) == g.gnm@[j2];
            }
        }
    }
    (f, Ghost((cost + 1) as nat))
}

} // verus!
