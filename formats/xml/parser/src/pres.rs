//! The entity a reference in content reads (decision 0018, step 6: the tree; `tree::nodes_with`):
//! its replacement text in the DTD as read, or, for a predefined entity the DTD does not declare,
//! its character, or nothing.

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
use pruvo_xml_spec::expansion::{predefined_char, ref_name, rt_of};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::references::p_entity_ref;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// What a reference reads: the replacement text of entry `j`, a predefined character, or nothing.
pub enum Look {
    Rt(usize),
    Pre(u32),
    Bad,
}

/// What `look` finds for the name `n` over `x`, with the replacement texts `rts`.
pub open spec fn look_ok(r: Look, rts: Seq<Option<Vec<u32>>>, x: Seq<u32>, n: Seq<u32>) -> bool {
    match r {
        Look::Rt(j) => j < rts.len() && rts[j as int] is Some && rt_of(x, n, rts[j as int]->Some_0@),
        Look::Pre(c) => (forall|r: Seq<u32>| !rt_of(x, n, r)) && predefined_entity(n) && !ge_declared_in(x, n) && c
            == predefined_char(n),
        Look::Bad => (forall|r: Seq<u32>| !rt_of(x, n, r)) && !(predefined_entity(n) && !ge_declared_in(x, n)),
    }
}

/// **The entity the [68] `EntityRef` `t` reads** over the DTD as read `x`. At most
/// `(clog(kn) + 2) * (|t| + 4) + 2` steps, with `kn` names bound; none for the search when `pre`
/// holds the lookup of `t`'s name.
#[allow(unused_variables, clippy::too_many_arguments)]
pub fn look(t: &[u32], pre: Option<Option<usize>>, nl: &Names, ids: &[usize], g: &GeTab, rts: &[Option<Vec<u32>>], Ghost(x): Ghost<Seq<u32>>, Ghost(bs): Ghost<Seq<int>>) -> (r: (
    Look,
    Ghost<nat>,
))
    requires
        crate::anorm::nctx(nl, ids@, g, rts@, x, bs),
        p_entity_ref()(t@),
        pre matches Some(v) ==> crate::dwalk::lk_ok(nl, t@.subrange(1, t@.len() - 1), v),
    ensures
        look_ok(r.0, rts@, x, ref_name(t@)),
        r.1@ <= (clog(nl.v@.len() as nat) + 2) * (t@.len() + 4) + 2,
{
    let ghost name = ref_name(t@);
    let ghost lg = clog(nl.v@.len() as nat);
    proof {
        reveal(crate::anorm::nctx);
        reveal(names_ok);
        reveal_strlit("&");
        reveal_strlit(";");
        pruvo_xml_spec::interp::grammar::lemma_delimited(str("&"), pruvo_xml_spec::names::p_name_grammar(), str(";"), t@);
    }
    let n = t.len();
    // The lookup made for this event's text, where `pre` has it (`evlk::ev_lks`).
    let (fp, Ghost(c1)) = match pre {
        Some(v) => (v, Ghost(0nat)),
        None => crate::entdecl::find_pos(nl.u.as_slice(), nl.v.as_slice(), nl.s.as_slice(), t, 1, n - 1),
    };
    proof {
        assert(t@.subrange(1, n - 1) == name);
        assert((lg + 1) * (n - 2 + 4) <= (lg + 1) * (n + 4)) by (nonlinear_arith)
            requires
                n >= 2,
        ;
        assert((lg + 2) * (n + 4) == (lg + 1) * (n + 4) + n + 4) by (nonlinear_arith);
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
                    }
                    (Look::Rt(j), Ghost(c1 + 1))
                },
                None => {
                    proof {
                        assert forall|r2: Seq<u32>| !rt_of(x, name, r2) by {
                            crate::rgraph::lemma_rt_of(rts@, g, x, bs, j as int, r2);
                        }
                        reveal(tab_ok);
                        assert(crate::gebinds::ge_declares(x, name));
                        crate::oosa::lemma_declared_in(x, bs, name);
                    }
                    (Look::Bad, Ghost(c1 + 1))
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
            match crate::anorm::predef_x(nm) {
                Some(pc) => (Look::Pre(pc), Ghost(c1 + 2)),
                None => (Look::Bad, Ghost(c1 + 2)),
            }
        },
    }
}

} // verus!
