//! The runs of [27] `Misc` in the prolog for the recognize stage (decision 0018, step 3c-4). What
//! follows a run (a `doctypedecl` or the document element) starts with `<` and then neither `?`
//! nor `!-`, so the run reads every comment, processing instruction and white space it can, and
//! every match of `Misc* Z` passes through where it stops, whatever such `Z` follows.

#[cfg(verus_only)]
use crate::decls::lemma_s_span;
#[cfg(verus_only)]
use crate::doctype::lemma_md_heads;
#[cfg(verus_only)]
use crate::lex::cost_ok;
use crate::lex::{rec_comment, rec_pi, run_end};
#[cfg(verus_only)]
use crate::seq::*;
use crate::skeleton::{Item, Part};
#[cfg(verus_only)]
use crate::skeleton::{item_ok, items_tile, lemma_items_push, misc_kind, part_lang};
#[cfg(verus_only)]
use pruvo_xml_spec::comment::p_comment;
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use pruvo_xml_spec::pi::p_pi;
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::p_misc;
use vstd::prelude::*;

verus! {

/// A language whose strings start like no `Misc`: with `<` and then neither `?` nor `!-`.
pub open spec fn after_misc(z: Lang) -> bool {
    forall|w: Seq<u32>| #[trigger] z(w) ==> w.len() >= 3 && w[0] == 0x3C && w[1] != 0x3F && !(w[1] == 0x21 && w[2]
        == 0x2D)
}

/// Where a `Misc` starts: `<!-` for a comment, `<?` for a PI, white space for `S`, which then is
/// all white space.
pub proof fn lemma_misc_at(t: Seq<u32>, j: int, x: int)
    requires
        0 <= j <= x <= t.len(),
        p_misc()(t.subrange(j, x)),
    ensures
        j < x,
        p_comment()(t.subrange(j, x)) ==> j + 2 < t.len() && t[j] == 0x3C && t[j + 1] == 0x21 && t[j + 2] == 0x2D,
        p_pi()(t.subrange(j, x)) ==> j + 1 < t.len() && t[j] == 0x3C && t[j + 1] == 0x3F,
        p_s()(t.subrange(j, x)) ==> forall|q: int| j <= q < x ==> space()(#[trigger] t[q]),
        p_comment()(t.subrange(j, x)) || p_pi()(t.subrange(j, x)) || p_s()(t.subrange(j, x)),
{
    lemma_md_heads(t, j, x);
    let y = t.subrange(j, x);
    reveal_strlit("<!--");
    reveal_strlit("<?");
    if p_comment()(y) {
        let b = choose|b: Lang| p_comment() == cat(lit(str("<!--")), b);
        lemma_cat_lit(str("<!--"), b, t, j, x);
    }
    if p_pi()(y) {
        let b = choose|b: Lang| p_pi() == cat(lit(str("<?")), b);
        lemma_cat_lit(str("<?"), b, t, j, x);
    }
    if p_s()(y) {
        lemma_plus_class(space(), y);
        assert forall|q: int| j <= q < x implies space()(#[trigger] t[q]) by {
            assert(y[q - j] == t[q]);
        }
    }
}

/// A `Z` that starts like no `Misc` does not start at a `Misc`'s first character.
proof fn lemma_z_none(z: Lang, t: Seq<u32>, j: int)
    requires
        after_misc(z),
        0 <= j <= t.len(),
        j < t.len() && (space()(t[j]) || (j + 1 < t.len() && t[j] == 0x3C && t[j + 1] == 0x3F) || (j + 2 < t.len()
            && t[j] == 0x3C && t[j + 1] == 0x21 && t[j + 2] == 0x2D)),
    ensures
        ends_none(z, t, j),
{
    assert forall|x: int| j <= x <= t.len() implies !#[trigger] z(t.subrange(j, x)) by {
        if z(t.subrange(j, x)) {
            assert(t.subrange(j, x)[0] == t[j]);
            assert(t.subrange(j, x)[1] == t[j + 1]);
            assert(t.subrange(j, x)[2] == t[j + 2]);
        }
    }
}

/// The run of `Misc` from `k`: it ends at `m`, and for every `Z` that starts like no `Misc`,
/// `Misc* Z` from `k` is `Z` from `m`. The items of the run are its pieces, in order.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn rec_misc_run(t: &[u32], k: usize) -> (r: (usize, Vec<Item>, Ghost<nat>))
    requires
        k <= t@.len(),
    ensures
        k <= r.0 <= t@.len(),
        in_star(p_misc(), t@.subrange(k as int, r.0 as int)),
        forall|z: Lang, e: int|
            after_misc(z) && k <= e <= t@.len() ==> #[trigger] star_then(p_misc(), z)(t@.subrange(k as int, e)) == (r.0
                <= e && z(t@.subrange(r.0 as int, e))),
        forall|e: int| k <= e <= t@.len() && #[trigger] in_star(p_misc(), t@.subrange(k as int, e)) ==> e <= r.0,
        items_tile(t@, r.1@, k as int, r.0 as int, misc_kind()),
        r.2@ <= 17 * (r.0 - k) + 5 * (t@.len() - r.0) + 25,
{
    let mut j = k;
    let mut v: Vec<Item> = Vec::new();
    // The vector's growth: 16 up front, and 4 for each push.
    let ghost mut cost: nat = 16;
    proof {
        lemma_star_pass_start(p_misc(), t@, k as int);
        assert forall|z: Lang| after_misc(z) implies #[trigger] star_inv(p_misc(), z, t@, k as int, k as int) by {
            lemma_star_start(p_misc(), z, t@, k as int);
        }
    }
    loop
        invariant
            k <= j <= t@.len(),
            in_star(p_misc(), t@.subrange(k as int, j as int)),
            forall|z: Lang| after_misc(z) ==> #[trigger] star_inv(p_misc(), z, t@, k as int, j as int),
            star_pass(p_misc(), t@, k as int, j as int),
            items_tile(t@, v@, k as int, j as int, misc_kind()),
            cost <= 17 * (j - k) + 16,
        decreases t@.len() - j,
    {
        let n = t.len();
        // Each round charges one step for itself and one for the `is_space` test.
        if j < n && is_space(t[j]) {
            let (a, Ghost(ca)) = run_end(t, j, &is_space, Ghost(space()));
            proof {
                lemma_s_span(t@, j as int, a as int);
                assert(p_misc()(t@.subrange(j as int, a as int)));
                assert forall|r: int, x: int| j <= r < a && r <= x <= t@.len() && #[trigger] p_misc()(t@.subrange(r, x))
                    implies x <= a by {
                    lemma_misc_at(t@, r, x);
                    if x > a {
                        if p_s()(t@.subrange(r, x)) {
                            assert(space()(t@[a as int]));
                        }
                    }
                }
                assert forall|z: Lang| after_misc(z) implies #[trigger] star_inv(p_misc(), z, t@, k as int, a as int) by {
                    assert(star_inv(p_misc(), z, t@, k as int, j as int));
                    assert forall|w: Seq<u32>| #[trigger] z(w) implies w.len() >= 1 && !space()(w[0]) by {
                    }
                    lemma_star_advance_run(p_misc(), z, space(), t@, k as int, j as int, a as int);
                }
                lemma_star_append_run(t@, k as int, j as int, a as int);
                lemma_star_pass_run(p_misc(), t@, k as int, j as int, a as int);
                let it = Item { kind: Part::S, start: j, end: a };
                assert(part_lang(it.kind) == p_s());
                lemma_items_push(t@, v@, k as int, j as int, it, misc_kind());
                cost = cost + ca + 6;
            }
            v.push(Item { kind: Part::S, start: j, end: a });
            j = a;
        } else {
            let pi_here = j < n && n - j >= 2 && t[j] == 0x3C && t[j + 1] == 0x3F;
            let cm_here = j < n && n - j >= 3 && t[j] == 0x3C && t[j + 1] == 0x21 && t[j + 2] == 0x2D;
            let (rp, Ghost(cp)) = if pi_here {
                rec_pi(t, j)
            } else if cm_here {
                rec_comment(t, j)
            } else {
                (None, Ghost(0nat))
            };
            proof {
                // Only the one form can start here.
                assert forall|x: int| j <= x <= t@.len() implies #[trigger] p_misc()(t@.subrange(j as int, x)) == (if pi_here {
                    p_pi()(t@.subrange(j as int, x))
                } else if cm_here {
                    p_comment()(t@.subrange(j as int, x))
                } else {
                    false
                }) by {
                    if p_misc()(t@.subrange(j as int, x)) {
                        lemma_misc_at(t@, j as int, x);
                        if p_s()(t@.subrange(j as int, x)) {
                            assert(space()(t@[j as int]));
                        }
                    }
                    lemma_md_heads(t@, j as int, x);
                }
            }
            match rp {
                Some(p) => {
                    proof {
                        assert(p_misc()(t@.subrange(j as int, p as int)));
                        lemma_misc_at(t@, j as int, p as int);
                        assert forall|z: Lang| after_misc(z) implies #[trigger] star_inv(
                            p_misc(),
                            z,
                            t@,
                            k as int,
                            p as int,
                        ) by {
                            assert(star_inv(p_misc(), z, t@, k as int, j as int));
                            lemma_z_none(z, t@, j as int);
                            lemma_star_advance(p_misc(), z, t@, k as int, j as int, p as int);
                        }
                        lemma_star_append_one(t@, k as int, j as int, p as int);
                        lemma_star_pass_one(p_misc(), t@, k as int, j as int, p as int);
                        let it = Item { kind: if pi_here { Part::PI } else { Part::Comment }, start: j, end: p };
                        assert(item_ok(t@, it));
                        lemma_items_push(t@, v@, k as int, j as int, it, misc_kind());
                        cost = cost + cp + 6;
                    }
                    v.push(Item { kind: if pi_here { Part::PI } else { Part::Comment }, start: j, end: p });
                    j = p;
                },
                None => {
                    proof {
                        assert forall|z: Lang, e: int| after_misc(z) && k <= e <= t@.len() implies #[trigger] star_then(
                            p_misc(),
                            z,
                        )(t@.subrange(k as int, e)) == (j <= e && z(t@.subrange(j as int, e))) by {
                            assert(star_inv(p_misc(), z, t@, k as int, j as int));
                            if star_then(p_misc(), z)(t@.subrange(k as int, e)) {
                                let p2 = lemma_star_split(p_misc(), z, t@, j as int, e);
                            }
                            if j <= e && z(t@.subrange(j as int, e)) {
                                let y = t@.subrange(k as int, e);
                                assert(y.subrange(0, j - k) =~= t@.subrange(k as int, j as int));
                                assert(y.subrange(j - k, y.len() as int) =~= t@.subrange(j as int, e));
                            }
                        }
                    }
                    proof {
                        assert forall|e: int| k <= e <= t@.len() && #[trigger] in_star(p_misc(), t@.subrange(k as int, e))
                            implies e <= j by {
                            if e > j {
                                let p2 = lemma_in_star_first(p_misc(), t@, j as int, e);
                            }
                        }
                    }
                    return (j, v, Ghost(cost + cp + 2));
                },
            }
        }
    }
}

/// The run grows by a white-space piece.
proof fn lemma_star_append_run(t: Seq<u32>, k: int, j: int, a: int)
    requires
        0 <= k <= j < a <= t.len(),
        in_star(p_misc(), t.subrange(k, j)),
        p_misc()(t.subrange(j, a)),
    ensures
        in_star(p_misc(), t.subrange(k, a)),
{
    pruvo_xml_spec::interp::ends::lemma_star_append(p_misc(), t.subrange(k, j), t.subrange(j, a));
    assert(t.subrange(k, j) + t.subrange(j, a) =~= t.subrange(k, a));
}

/// The run grows by a comment or a PI.
proof fn lemma_star_append_one(t: Seq<u32>, k: int, j: int, p: int)
    requires
        0 <= k <= j <= p <= t.len(),
        in_star(p_misc(), t.subrange(k, j)),
        p_misc()(t.subrange(j, p)),
    ensures
        in_star(p_misc(), t.subrange(k, p)),
{
    lemma_misc_at(t, j, p);
    lemma_star_append_run(t, k, j, p);
}

} // verus!
