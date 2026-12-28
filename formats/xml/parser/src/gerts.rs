//! The replacement texts of the general entities in the DTD as read (decision 0018, step 5d, for
//! expansion): for each general entity's binding declaration (`getab`), the replacement text of
//! its entity value (`expansion::rt_of`, XML 1.0 (Fifth Edition) §4.5), when it has one, computed
//! by `rtext::rt_at`.

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::att_name;
#[cfg(verus_only)]
use crate::badnames::before;
use crate::badnames::{Names, push_name, sort_list};
#[cfg(verus_only)]
use crate::bind::NONE;
use crate::bind::Tree;
#[cfg(verus_only)]
use crate::dtree::{info_ok, lens};
#[cfg(verus_only)]
use crate::entdecl::in_list;
#[cfg(verus_only)]
use crate::entkind::close_gt;
#[cfg(verus_only)]
use crate::entkind::{lemma_def_part, lemma_ed_first, lemma_ev_lt, lemma_run_at};
#[cfg(verus_only)]
use crate::gebinds::{ge_bound, ge_declares};
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::getab::{ge_ok, item_text};
use crate::lex::is_name_char;
use crate::lex::{rec_entity_value, run_end};
use crate::rtext::rt_at;
#[cfg(verus_only)]
use crate::sortnames::{sort_bound, sorted_perm, spans_ok, wrange};
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_entity_value, space};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{ge_decl_def, ge_decl_named};
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::p_entity_def;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{replacement_text, rt_item};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::names::{name_char, p_name_grammar};
#[cfg(verus_only)]
use pruvo_xml_spec::traced::in_t_star;
use vstd::prelude::*;

verus! {

/// The [73] `EntityDef` of the `GEDecl` `t[a..b]` named `n` starts at `p`: it ends at one place
/// followed by `S? '>'`, and the declaration has its `EntityDef` in a language exactly when that
/// part is in it.
pub open spec fn def_at(t: Seq<u32>, a: int, b: int, n: Seq<u32>, p: int) -> bool {
    exists|e: int|
        p < e < b && p_entity_def()(t.subrange(p, e)) && close_gt()(t.subrange(e, b)) && (forall|def: Lang|
            #[trigger] ge_decl_def(n, def)(t.subrange(a, b)) == def(t.subrange(p, e))) && (forall|f: int|
            p <= f <= b && #[trigger] p_entity_def()(t.subrange(p, f)) && close_gt()(t.subrange(f, b)) ==> f == e)
}

/// Where the name of the `GEDecl` `t[a..b]` named `n` is (`r.0..r.1`), and where its [73]
/// `EntityDef` starts (`r.2`): after `<!ENTITY`, white space, the name and white space. At most `2 * (b - a) + 3` steps.
#[allow(unused_variables)]
pub fn def_start(t: &[u32], a: usize, b: usize, Ghost(n): Ghost<Seq<u32>>) -> (r: (usize, usize, usize, Ghost<nat>))
    requires
        a < b <= t@.len(),
        p_name_grammar()(n),
        ge_decl_named(n)(t@.subrange(a as int, b as int)),
    ensures
        a < r.0 <= r.1 < r.2 < b,
        t@.subrange(r.0 as int, r.1 as int) == n,
        def_at(t@, a as int, b as int, n, r.2 as int),
        r.3@ <= 2 * (b - a) + 3,
{
    hide(ge_decl_named);
    hide(ge_decl_def);
    hide(p_entity_def);
    hide(close_gt);
    let ghost w = t@.subrange(a as int, b as int);
    let ghost r = lemma_def_part(w, n);
    proof {
        assert forall|y: int| 0 <= y < w.len() implies #[trigger] w[y] == t@[a + y] by {}
    }
    let (p0, Ghost(c0)) = run_end(t, a + 8, &is_space, Ghost(space()));
    proof {
        assert forall|y: int| a + 8 <= y < a + r.0 implies space()(#[trigger] t@[y]) by {
            assert(w[y - a] == t@[y]);
        }
        assert(w[r.0] == t@[a + r.0]);
        lemma_run_at(space(), t@, a + 8, p0 as int, a + r.0);
    }
    let (p1, Ghost(c1)) = run_end(t, p0, &is_name_char, Ghost(name_char()));
    proof {
        assert forall|y: int| p0 <= y < a + r.1 implies name_char()(#[trigger] t@[y]) by {
            assert(w[y - a] == t@[y]);
        }
        assert(w[r.1] == t@[a + r.1]);
        lemma_run_at(name_char(), t@, p0 as int, p1 as int, a + r.1);
        assert(t@.subrange(p0 as int, p1 as int) =~= w.subrange(r.0, r.1));
    }
    let (p2, Ghost(c2)) = run_end(t, p1, &is_space, Ghost(space()));
    proof {
        assert forall|y: int| p1 <= y < a + r.2 implies space()(#[trigger] t@[y]) by {
            assert(w[y - a] == t@[y]);
        }
        assert(w[r.2] == t@[a + r.2]);
        lemma_run_at(space(), t@, p1 as int, p2 as int, a + r.2);
        let e = a + r.3;
        assert(w.subrange(r.2, r.3) =~= t@.subrange(p2 as int, e));
        assert(w.subrange(r.3, w.len() as int) =~= t@.subrange(e, b as int));
        assert forall|f: int|
            p2 <= f <= b && #[trigger] p_entity_def()(t@.subrange(p2 as int, f)) && close_gt()(t@.subrange(f, b as int)) implies f
            == e by {
            assert(w.subrange(r.2, f - a) =~= t@.subrange(p2 as int, f));
            assert(w.subrange(f - a, w.len() as int) =~= t@.subrange(f, b as int));
        }
        assert(def_at(t@, a as int, b as int, n, p2 as int));
    }
    (p0, p1, p2, Ghost(c0 + c1 + c2))
}

/// The [73] `EntityDef`s with replacement text `r`: entity values whose characters between the
/// quotes give `r` (`expansion::replacement_text`), as `expansion::rt_of` reads them.
pub open spec fn rt_def(r: Seq<u32>) -> Lang {
    |d: Seq<u32>| replacement_text(d, r)
}

/// The replacement text of the `GEDecl` `t[a..b]` named `n`, when its `EntityDef` is an entity
/// value that has one (`ge_decl_def(n, |d| replacement_text(d, r))`), and where its name is. At most `75 * (b - a) + 60`
/// steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub fn def_rt(t: &[u32], a: usize, b: usize, Ghost(n): Ghost<Seq<u32>>) -> (r: (Option<Vec<u32>>, usize, usize, Ghost<nat>))
    requires
        a < b <= t@.len(),
        p_name_grammar()(n),
        ge_decl_named(n)(t@.subrange(a as int, b as int)),
    ensures
        forall|o: Seq<u32>|
            #[trigger] ge_decl_def(n, rt_def(o))(t@.subrange(a as int, b as int)) == (r.0 is Some
                && r.0->Some_0@ == o),
        a < r.1 <= r.2 < b,
        t@.subrange(r.1 as int, r.2 as int) == n,
        r.0 is Some ==> r.0->Some_0@.len() + 1 <= b - a,
        r.3@ <= 75 * (b - a) + 60,
{
    hide(ge_decl_named);
    hide(ge_decl_def);
    hide(p_entity_def);
    hide(p_entity_value);
    hide(close_gt);
    hide(in_t_star);
    let (n0, n1, p, Ghost(c0)) = def_start(t, a, b, Ghost(n));
    let ghost e = choose|e: int|
        p < e < b && p_entity_def()(t@.subrange(p as int, e)) && close_gt()(t@.subrange(e, b as int)) && (forall|def: Lang|
            #[trigger] ge_decl_def(n, def)(t@.subrange(a as int, b as int)) == def(t@.subrange(p as int, e))) && (forall|f: int|
            p <= f <= b && #[trigger] p_entity_def()(t@.subrange(p as int, f)) && close_gt()(t@.subrange(f, b as int)) ==> f == e);
    let ghost d = t@.subrange(p as int, e);
    proof {
        lemma_ed_first(d);
        assert(d[0] == t@[p as int]);
        assert forall|o: Seq<u32>|
            #[trigger] ge_decl_def(n, rt_def(o))(t@.subrange(a as int, b as int)) == replacement_text(
                d,
                o,
            ) by {}
    }
    let ch = t[p];
    if ch == 0x22 || ch == 0x27 {
        let (ev, Ghost(c1)) = rec_entity_value(t, p);
        let f = match ev {
            Some(f) => f,
            None => {
                proof {
                    assert(p_entity_value()(t@.subrange(p as int, e)));
                    assert(false);
                }
                return (None, n0, n1, Ghost(0));
            },
        };
        proof {
            assert(p_entity_value()(d));
            assert(f == e);
            lemma_ev_lt(d);
        }
        let (o, Ghost(c2)) = rt_at(t, p + 1, f - 1);
        proof {
            assert(d.subrange(1, d.len() - 1) =~= t@.subrange(p + 1, f - 1));
            assert forall|o2: Seq<u32>| #[trigger] replacement_text(d, o2) == (o is Some && o->Some_0@ == o2) by {
                assert(in_t_star(rt_item(), t@.subrange(p + 1, f - 1), o2) == (o is Some && o->Some_0@ == o2));
            }
            if o is Some {
                assert(replacement_text(d, o->Some_0@));
                pruvo_xml_spec::interp::fuel::lemma_rt_len(d, o->Some_0@);
            }
        }
        (o, n0, n1, Ghost(c0 + c1 + c2 + 1))
    } else {
        proof {
            assert(!p_entity_value()(d));
        }
        (None, n0, n1, Ghost(c0 + 1))
    }
}

// --- The table --------------------------------------------------------------------------------------

/// A table of empty entries sums to nothing.
proof fn lemma_rw_none(a: Seq<Option<Vec<u32>>>, n: int)
    requires
        0 <= n <= a.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] a[i] is None,
    ensures
        crate::rgraph::rw(a, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_rw_none(a, n - 1);
    }
}

/// Filling an empty entry adds its text's length and one to the table's sum, if it is a text.
proof fn lemma_rw_set(a: Seq<Option<Vec<u32>>>, i: int, v: Option<Vec<u32>>, n: int)
    requires
        0 <= i < a.len(),
        0 <= n <= a.len(),
        a[i] is None,
    ensures
        crate::rgraph::rw(a.update(i, v), n) == crate::rgraph::rw(a, n) + if i < n {
            match v {
                Some(r) => r@.len() + 1,
                None => 0,
            }
        } else {
            0
        },
    decreases n,
{
    if n > 0 {
        lemma_rw_set(a, i, v, n - 1);
    }
}

/// Entry `i` of the table `rts` is the replacement text that `pre` binds to the general entity
/// `g.gnm[i]`, if any (`ge_bound(pre, n, rt_def(o))`).
pub open spec fn rt_ok(rts: Seq<Option<Vec<u32>>>, g: &GeTab, pre: Seq<u32>, i: int) -> bool {
    forall|o: Seq<u32>| #[trigger] ge_bound(pre, g.gnm@[i], rt_def(o)) == (rts[i] is Some && rts[i]->Some_0@ == o)
}

/// The table so far, before item `q` of node `k`: the entries whose binding declaration comes
/// before are right, the others empty.
pub open spec fn rts_at(rts: Seq<Option<Vec<u32>>>, g: &GeTab, pre: Seq<u32>, k: int, q: int) -> bool {
    &&& rts.len() == g.gnm@.len()
    &&& forall|i: int|
        0 <= i < rts.len() ==> if g.gk@[i] != NONE && before(g, i, k, q) {
            rt_ok(rts, g, pre, i)
        } else {
            #[trigger] rts[i] is None
        }
}

/// An entry whose binding declaration is not an entity value with a replacement text binds none.
pub proof fn lemma_no_rt(g: &GeTab, pre: Seq<u32>, i: int, tr: &Tree, tv: Seq<Seq<u32>>)
    requires
        ge_ok(tr, g, pre, tv),
        0 <= i < g.gnm@.len(),
        g.gk@[i] == NONE,
    ensures
        forall|o: Seq<u32>| !#[trigger] ge_bound(pre, g.gnm@[i], rt_def(o)),
{
    assert forall|o: Seq<u32>| !#[trigger] ge_bound(pre, g.gnm@[i], rt_def(o)) by {
        if ge_bound(pre, g.gnm@[i], rt_def(o)) {
            assert(ge_declares(pre, g.gnm@[i]));
        }
    }
}

/// The replacement texts that the table `g` binds, by entry: one pass over the items of the tree,
/// which reads the replacement text of each binding declaration (`def_rt`).
/// One more item of node `k` read: the table is right before the next.
#[verifier::spinoff_prover]
proof fn lemma_rts_step(g: &GeTab, pre: Seq<u32>, r0: Seq<Option<Vec<u32>>>, r1: Seq<Option<Vec<u32>>>, k: int, q: int, hit: bool, i: int)
    requires
        rts_at(r0, g, pre, k, q),
        0 <= k < NONE,
        r1.len() == r0.len(),
        forall|i2: int| 0 <= i2 < g.gnm@.len() && #[trigger] g.gk@[i2] == k && g.gq@[i2] == q ==> hit && i2 == i,
        hit ==> 0 <= i < r1.len() && g.gk@[i] == k && g.gq@[i] == q && rt_ok(r1, g, pre, i),
        forall|i2: int| 0 <= i2 < r1.len() && !(hit && i2 == i) ==> #[trigger] r1[i2] == r0[i2],
    ensures
        rts_at(r1, g, pre, k, q + 1),
{
    hide(ge_bound);
    assert forall|i2: int| 0 <= i2 < r1.len() implies if g.gk@[i2] != NONE && before(g, i2, k, q + 1) {
        rt_ok(r1, g, pre, i2)
    } else {
        #[trigger] r1[i2] is None
    } by {
        if hit && i2 == i {
            assert(before(g, i2, k, q + 1));
        } else {
            assert(r1[i2] == r0[i2]);
            if g.gk@[i2] != NONE && before(g, i2, k, q + 1) {
                assert(before(g, i2, k, q));
                assert(rt_ok(r0, g, pre, i2));
                assert forall|o: Seq<u32>| #[trigger] ge_bound(pre, g.gnm@[i2], rt_def(o)) == (r1[i2] is Some && r1[i2]->Some_0@ == o) by {
                    assert(ge_bound(pre, g.gnm@[i2], rt_def(o)) == (r0[i2] is Some && r0[i2]->Some_0@ == o));
                }
            } else {
                assert(!(g.gk@[i2] != NONE && before(g, i2, k, q)));
            }
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
#[allow(unused_variables, unused_assignments)]
pub fn ge_rts(tr: &Tree, g: &GeTab, Ghost(pre): Ghost<Seq<u32>>, Ghost(tv): Ghost<Seq<Seq<u32>>>) -> (r: (Vec<Option<Vec<u32>>>, Ghost<nat>))
    requires
        ge_ok(tr, g, pre, tv),
        tr.texts@.len() == tv.len(),
        forall|k: int| 0 <= k < tv.len() ==> #[trigger] tr.texts@[k]@ == tv[k],
        forall|k: int| 0 <= k < tv.len() ==> info_ok(tv[k], #[trigger] tr.infos@[k], tv),
    ensures
        r.0@.len() == g.gnm@.len(),
        forall|i: int| 0 <= i < g.gnm@.len() ==> rt_ok(r.0@, g, pre, i),
        r.1@ <= 136 * lens(tv) + tv.len() + 2 * g.gnm@.len() + 2,
        crate::rgraph::rw(r.0@, r.0@.len() as int) <= lens(tv),
{
    hide(ge_ok);
    hide(ge_bound);
    hide(rt_ok);
    hide(crate::rgraph::rw);
    proof {
        reveal(ge_ok);
        assert(tr.infos@.len() == tv.len() && tr.gids@.len() == tv.len());
        assert(forall|k: int| 0 <= k < tv.len() ==> (#[trigger] tr.gids@[k])@.len() == tr.infos@[k].items@.len());
    }
    let glen = g.gk.len();
    let mut rts: Vec<Option<Vec<u32>>> = Vec::new();
    let mut z: usize = 0;
    proof {
        reveal(ge_ok);
    }
    while z < glen
        invariant
            z <= glen,
            glen == g.gk@.len() == g.gnm@.len(),
            rts@.len() == z,
            forall|i: int| 0 <= i < z ==> #[trigger] rts@[i] is None,
        decreases glen - z,
    {
        rts.push(None);
        z += 1;
    }
    let ghost mut cost: nat = 2 * glen as nat;
    let nk = tr.texts.len();
    let mut k: usize = 0;
    proof {
        assert(tv.subrange(0, 0).len() == 0);
        lemma_rw_none(rts@, rts@.len() as int);
        assert(rts_at(rts@, g, pre, 0, 0)) by {
            assert forall|i: int| 0 <= i < rts@.len() implies !(g.gk@[i] != NONE && before(g, i, 0, 0)) by {}
        }
    }
    while k < nk
        invariant
            ge_ok(tr, g, pre, tv),
            nk == tv.len() == tr.texts@.len(),
            forall|k: int| 0 <= k < tv.len() ==> #[trigger] tr.texts@[k]@ == tv[k],
            forall|k: int| 0 <= k < tv.len() ==> info_ok(tv[k], #[trigger] tr.infos@[k], tv),
            tr.infos@.len() == tv.len() && tr.gids@.len() == tv.len(),
            forall|k: int| 0 <= k < tv.len() ==> (#[trigger] tr.gids@[k])@.len() == tr.infos@[k].items@.len(),
            glen == g.gk@.len() == g.gnm@.len(),
            k <= nk,
            rts_at(rts@, g, pre, k as int, 0),
            cost <= 136 * lens(tv.subrange(0, k as int)) + k + 2 * glen,
            crate::rgraph::rw(rts@, rts@.len() as int) <= lens(tv.subrange(0, k as int)),
        decreases nk - k,
    {
        let t = tr.texts[k].as_slice();
        let items = &tr.infos[k].items;
        let gids = &tr.gids[k];
        let ni = items.len();
        let ghost base = lens(tv.subrange(0, k as int));
        let ghost mut pos: int = 0;
        let ghost mut ck: nat = 0;
        proof {
            assert(info_ok(tv[k as int], tr.infos@[k as int], tv));
            assert(gids@.len() == ni);
        }
        let mut q: usize = 0;
        while q < ni
            invariant
                ge_ok(tr, g, pre, tv),
                nk == tv.len() == tr.texts@.len(),
                forall|k: int| 0 <= k < tv.len() ==> #[trigger] tr.texts@[k]@ == tv[k],
                forall|k: int| 0 <= k < tv.len() ==> info_ok(tv[k], #[trigger] tr.infos@[k], tv),
                tr.infos@.len() == tv.len() && tr.gids@.len() == tv.len(),
                forall|k: int| 0 <= k < tv.len() ==> (#[trigger] tr.gids@[k])@.len() == tr.infos@[k].items@.len(),
                glen == g.gk@.len() == g.gnm@.len(),
                k < nk,
                t@ == tv[k as int],
                items@ == tr.infos@[k as int].items@,
                gids@ == tr.gids@[k as int]@,
                ni == items@.len() == gids@.len(),
                q <= ni,
                0 <= pos <= t@.len(),
                q < ni ==> items@[q as int].start == pos,
                q == ni && ni > 0 ==> pos == t@.len(),
                rts_at(rts@, g, pre, k as int, q as int),
                crate::rgraph::rw(rts@, rts@.len() as int) <= base + pos,
                ck <= 136 * pos,
            decreases ni - q,
        {
            let it = items[q];
            let ghost len = it.end - it.start;
            let ghost r0 = rts@;
            proof {
                assert(crate::skeleton::item_ok(t@, it));
                reveal(ge_ok);
            }
            let mut hit = false;
            let mut i: usize = 0;
            if let Some(j) = gids[q] {
                i = j;
                hit = g.gk[j] == k && g.gq[j] == q;
            }
            proof {
                if !hit {
                    assert forall|i2: int| 0 <= i2 < g.gnm@.len() implies !(#[trigger] g.gk@[i2] == k && g.gq@[i2] == q) by {
                        if g.gk@[i2] == k && g.gq@[i2] == q {
                            assert(tr.gids@[k as int]@[q as int] == Some(i2 as usize));
                        }
                    }
                }
            }
            let ghost mut cq: nat = 1;
            if hit {
                let ghost n = g.gnm@[i as int];
                proof {
                    assert(item_text(tr.infos@, tv, k as int, q as int) == t@.subrange(it.start as int, it.end as int));
                    assert(forall|def: Lang| #[trigger] ge_bound(pre, n, def) == ge_decl_def(n, def)(item_text(tr.infos@, tv, k as int, q as int)));
                }
                let (o, _n0, _n1, Ghost(c1)) = def_rt(t, it.start, it.end, Ghost(n));
                proof {
                    assert(r0[i as int] is None) by {
                        if r0[i as int] is Some {
                            assert(g.gk@[i as int] != NONE && before(g, i as int, k as int, q as int));
                            assert(false);
                        }
                    }
                    lemma_rw_set(r0, i as int, o, r0.len() as int);
                }
                rts.set(i, o);
                proof {
                    cq = c1 + 1;
                    assert(rt_ok(rts@, g, pre, i as int)) by {
                        reveal(rt_ok);
                        assert forall|o2: Seq<u32>| #[trigger] ge_bound(pre, g.gnm@[i as int], rt_def(o2)) == (rts@[i as int] is Some
                            && rts@[i as int]->Some_0@ == o2) by {
                            assert(ge_bound(pre, n, rt_def(o2)) == ge_decl_def(n, rt_def(o2))(t@.subrange(it.start as int, it.end as int)));
                        }
                    }
                }
            }
            proof {
                assert(forall|i2: int|
                    0 <= i2 < g.gnm@.len() && #[trigger] g.gk@[i2] == k && g.gq@[i2] == q ==> hit && i2 == i) by {
                    assert forall|i2: int| 0 <= i2 < g.gnm@.len() && #[trigger] g.gk@[i2] == k && g.gq@[i2] == q implies hit && i2
                        == i by {
                        reveal(ge_ok);
                        assert(tr.gids@[k as int]@[q as int] == Some(i2 as usize));
                    }
                }
                lemma_rts_step(g, pre, r0, rts@, k as int, q as int, hit, i as int);
                ck = ck + cq;
                pos = it.end as int;
            }
            q += 1;
        }
        proof {
            assert(rts_at(rts@, g, pre, k + 1, 0)) by {
                assert forall|i2: int| 0 <= i2 < rts@.len() && g.gk@[i2] != NONE implies before(g, i2, k + 1, 0) == before(
                    g,
                    i2,
                    k as int,
                    ni as int,
                ) by {
                    reveal(ge_ok);
                    assert(g.gk@[i2] < tv.len());
                    assert(g.gq@[i2] < tr.gids@[g.gk@[i2] as int]@.len());
                }
            }
            assert(tv.subrange(0, k + 1).drop_last() =~= tv.subrange(0, k as int));
            assert(lens(tv.subrange(0, k + 1)) == base + tv[k as int].len());
            cost = cost + ck + 1;
        }
        k += 1;
    }
    proof {
        assert(tv.subrange(0, nk as int) =~= tv);
        assert forall|i: int| 0 <= i < g.gnm@.len() implies rt_ok(rts@, g, pre, i) by {
            reveal(ge_ok);
            if g.gk@[i] != NONE {
                assert(g.gk@[i] < tv.len());
                assert(before(g, i, nk as int, 0));
            } else {
                lemma_no_rt(g, pre, i, tr, tv);
                reveal(rt_ok);
            }
        }
    }
    (rts, Ghost(cost + 1))
}

// --- The names, sorted ----------------------------------------------------------------------------

/// The names bound by the entries of `g` whose binding declaration comes before item `q` of node
/// `k`.
pub open spec fn bound_before(g: &GeTab, k: int, q: int, n: Seq<u32>) -> bool {
    exists|i: int| 0 <= i < g.gnm@.len() && #[trigger] g.gk@[i] != NONE && before(g, i, k, q) && g.gnm@[i] == n
}

/// The list `v` of names in `u`, with `ids` the entry of each: the entries are of `g`, and bound.
pub open spec fn ids_ok(u: Seq<u32>, v: Seq<Att>, ids: Seq<usize>, g: &GeTab) -> bool {
    &&& ids.len() == v.len()
    &&& forall|x: int|
        0 <= x < v.len() ==> (#[trigger] ids[x]) < g.gnm@.len() && g.gk@[ids[x] as int] != NONE && att_name(u, v[x])
            == g.gnm@[ids[x] as int]
}

/// The names bound in the DTD as read, sorted, each with its entry of `g`.
pub struct GeNames {
    pub names: Names,
    pub ids: Vec<usize>,
}

/// The names the table `g` binds (`ge_declares`), sorted, each with its entry: one pass over the
/// items of the tree, which reads the name of each binding declaration (`def_start`), then a sort.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
#[allow(unused_variables, unused_assignments)]
pub fn ge_names(tr: &Tree, g: &GeTab, Ghost(pre): Ghost<Seq<u32>>, Ghost(tv): Ghost<Seq<Seq<u32>>>) -> (r: (GeNames, Ghost<nat>))
    requires
        ge_ok(tr, g, pre, tv),
        tr.texts@.len() == tv.len(),
        forall|k: int| 0 <= k < tv.len() ==> #[trigger] tr.texts@[k]@ == tv[k],
        forall|k: int| 0 <= k < tv.len() ==> info_ok(tv[k], #[trigger] tr.infos@[k], tv),
    ensures
        sorted_perm(r.0.names.u@, r.0.names.v@, r.0.names.s@, 0, r.0.names.v@.len() as int),
        spans_ok(r.0.names.u@, r.0.names.v@, 0, r.0.names.v@.len() as int),
        forall|n: Seq<u32>| #[trigger] in_list(r.0.names.u@, r.0.names.v@, n) == ge_declares(pre, n),
        ids_ok(r.0.names.u@, r.0.names.v@, r.0.ids@, g),
        r.0.names.v@.len() <= lens(tv),
        r.1@ <= 12 * lens(tv) + tv.len() + sort_bound(3 * lens(tv), lens(tv)) + 2,
{
    hide(ge_ok);
    hide(ge_bound);
    hide(wrange);
    proof {
        reveal(ge_ok);
        assert(tr.infos@.len() == tv.len() && tr.gids@.len() == tv.len());
        assert(forall|k: int| 0 <= k < tv.len() ==> (#[trigger] tr.gids@[k])@.len() == tr.infos@[k].items@.len());
    }
    let mut u: Vec<u32> = Vec::new();
    let mut v: Vec<Att> = Vec::new();
    let mut ids: Vec<usize> = Vec::new();
    let ghost mut cost: nat = 0;
    let glen = g.gk.len();
    let nk = tr.texts.len();
    let mut k: usize = 0;
    proof {
        reveal(ge_ok);
        assert(tv.subrange(0, 0).len() == 0);
        reveal(wrange);
    }
    while k < nk
        invariant
            ge_ok(tr, g, pre, tv),
            nk == tv.len() == tr.texts@.len(),
            forall|k: int| 0 <= k < tv.len() ==> #[trigger] tr.texts@[k]@ == tv[k],
            forall|k: int| 0 <= k < tv.len() ==> info_ok(tv[k], #[trigger] tr.infos@[k], tv),
            tr.infos@.len() == tv.len() && tr.gids@.len() == tv.len(),
            forall|k: int| 0 <= k < tv.len() ==> (#[trigger] tr.gids@[k])@.len() == tr.infos@[k].items@.len(),
            glen == g.gk@.len() == g.gnm@.len(),
            k <= nk,
            spans_ok(u@, v@, 0, v@.len() as int),
            forall|n: Seq<u32>| #[trigger] in_list(u@, v@, n) == bound_before(g, k as int, 0, n),
            ids_ok(u@, v@, ids@, g),
            wrange(v@, 0, v@.len() as int) <= 3 * lens(tv.subrange(0, k as int)),
            v@.len() <= lens(tv.subrange(0, k as int)),
            cost <= 12 * lens(tv.subrange(0, k as int)) + k,
        decreases nk - k,
    {
        let t = tr.texts[k].as_slice();
        let items = &tr.infos[k].items;
        let gids = &tr.gids[k];
        let ni = items.len();
        let ghost base = lens(tv.subrange(0, k as int));
        let ghost mut pos: int = 0;
        let ghost mut ck: nat = 0;
        let ghost w0 = wrange(v@, 0, v@.len() as int);
        let ghost n0 = v@.len();
        proof {
            assert(info_ok(tv[k as int], tr.infos@[k as int], tv));
            assert(gids@.len() == ni);
        }
        let mut q: usize = 0;
        while q < ni
            invariant
                ge_ok(tr, g, pre, tv),
                nk == tv.len() == tr.texts@.len(),
                forall|k: int| 0 <= k < tv.len() ==> #[trigger] tr.texts@[k]@ == tv[k],
                forall|k: int| 0 <= k < tv.len() ==> info_ok(tv[k], #[trigger] tr.infos@[k], tv),
                tr.infos@.len() == tv.len() && tr.gids@.len() == tv.len(),
                forall|k: int| 0 <= k < tv.len() ==> (#[trigger] tr.gids@[k])@.len() == tr.infos@[k].items@.len(),
                glen == g.gk@.len() == g.gnm@.len(),
                k < nk,
                t@ == tv[k as int],
                items@ == tr.infos@[k as int].items@,
                gids@ == tr.gids@[k as int]@,
                ni == items@.len() == gids@.len(),
                q <= ni,
                0 <= pos <= t@.len(),
                q < ni ==> items@[q as int].start == pos,
                q == ni && ni > 0 ==> pos == t@.len(),
                spans_ok(u@, v@, 0, v@.len() as int),
                forall|n: Seq<u32>| #[trigger] in_list(u@, v@, n) == bound_before(g, k as int, q as int, n),
                ids_ok(u@, v@, ids@, g),
                wrange(v@, 0, v@.len() as int) <= w0 + 3 * pos,
                v@.len() <= n0 + pos,
                ck <= 12 * pos,
            decreases ni - q,
        {
            let it = items[q];
            let ghost len = it.end - it.start;
            let ghost (u0, v0) = (u@, v@);
            proof {
                assert(crate::skeleton::item_ok(t@, it));
                reveal(ge_ok);
            }
            let mut hit = false;
            let mut i: usize = 0;
            if let Some(j) = gids[q] {
                i = j;
                hit = g.gk[j] == k && g.gq[j] == q;
            }
            proof {
                if !hit {
                    assert forall|i2: int| 0 <= i2 < g.gnm@.len() implies !(#[trigger] g.gk@[i2] == k && g.gq@[i2] == q) by {
                        if g.gk@[i2] == k && g.gq@[i2] == q {
                            assert(tr.gids@[k as int]@[q as int] == Some(i2 as usize));
                        }
                    }
                }
            }
            let ghost mut cq: nat = 1;
            if hit {
                let ghost n = g.gnm@[i as int];
                proof {
                    assert(item_text(tr.infos@, tv, k as int, q as int) == t@.subrange(it.start as int, it.end as int));
                }
                let (n0, n1, _p, Ghost(c1)) = def_start(t, it.start, it.end, Ghost(n));
                let Ghost(c2) = push_name(&mut u, &mut v, t, n0, n1);
                ids.push(i);
                proof {
                    crate::badnames::lemma_pushed(u0, v0, u@, v@, n);
                    assert(ids_ok(u@, v@, ids@, g)) by {
                        assert forall|x: int| 0 <= x < v@.len() implies (#[trigger] ids@[x]) < g.gnm@.len() && g.gk@[ids@[x] as int] != NONE
                            && att_name(u@, v@[x]) == g.gnm@[ids@[x] as int] by {
                            if x < v0.len() {
                                assert(u@.subrange(v0[x].start as int, v0[x].name_end as int) =~= u0.subrange(
                                    v0[x].start as int,
                                    v0[x].name_end as int,
                                ));
                            } else {
                                assert(att_name(u@, v@[x]) =~= n);
                            }
                        }
                    }
                    cq = c1 + c2 + 2;
                }
            }
            proof {
                assert forall|n: Seq<u32>| #[trigger] in_list(u@, v@, n) == bound_before(g, k as int, q + 1, n) by {
                    if bound_before(g, k as int, q + 1, n) {
                        let i2 = choose|i2: int| 0 <= i2 < g.gnm@.len() && #[trigger] g.gk@[i2] != NONE && before(g, i2, k as int, q + 1) && g.gnm@[i2] == n;
                        if !before(g, i2, k as int, q as int) {
                            assert(g.gk@[i2] == k && g.gq@[i2] == q);
                            assert(tr.gids@[k as int]@[q as int] == Some(i2 as usize));
                            assert(hit && i2 == i);
                        } else {
                            assert(bound_before(g, k as int, q as int, n));
                        }
                    }
                    if bound_before(g, k as int, q as int, n) {
                        let i2 = choose|i2: int| 0 <= i2 < g.gnm@.len() && #[trigger] g.gk@[i2] != NONE && before(g, i2, k as int, q as int) && g.gnm@[i2] == n;
                        assert(before(g, i2, k as int, q + 1));
                    }
                    if hit && n == g.gnm@[i as int] {
                        assert(g.gk@[i as int] != NONE);
                        assert(before(g, i as int, k as int, q + 1));
                    }
                }
                ck = ck + cq;
                pos = it.end as int;
            }
            q += 1;
        }
        proof {
            assert forall|n: Seq<u32>| #[trigger] bound_before(g, k + 1, 0, n) == bound_before(g, k as int, ni as int, n) by {
                reveal(ge_ok);
                if bound_before(g, k + 1, 0, n) {
                    let i2 = choose|i2: int| 0 <= i2 < g.gnm@.len() && #[trigger] g.gk@[i2] != NONE && before(g, i2, k + 1, 0) && g.gnm@[i2] == n;
                    assert(g.gq@[i2] < tr.gids@[g.gk@[i2] as int]@.len());
                    assert(before(g, i2, k as int, ni as int));
                }
                if bound_before(g, k as int, ni as int, n) {
                    let i2 = choose|i2: int| 0 <= i2 < g.gnm@.len() && #[trigger] g.gk@[i2] != NONE && before(g, i2, k as int, ni as int) && g.gnm@[i2] == n;
                    assert(before(g, i2, k + 1, 0));
                }
            }
            assert(tv.subrange(0, k + 1).drop_last() =~= tv.subrange(0, k as int));
            assert(lens(tv.subrange(0, k + 1)) == base + tv[k as int].len());
            cost = cost + ck + 1;
        }
        k += 1;
    }
    proof {
        assert(tv.subrange(0, nk as int) =~= tv);
        assert forall|n: Seq<u32>| #[trigger] bound_before(g, nk as int, 0, n) == ge_declares(pre, n) by {
            reveal(ge_ok);
            if ge_declares(pre, n) {
                let i = choose|i: int| 0 <= i < g.gnm@.len() && g.gnm@[i] == n;
                assert(g.gk@[i] != NONE);
                assert(g.gk@[i] < tv.len());
                assert(before(g, i, nk as int, 0));
            }
        }
        crate::peids::lemma_sort_bound_mono(wrange(v@, 0, v@.len() as int), v@.len() as nat, 3 * lens(tv), lens(tv));
    }
    let (names, Ghost(c3)) = sort_list(u, v);
    (GeNames { names, ids }, Ghost(cost + c3 + 1))
}

} // verus!
