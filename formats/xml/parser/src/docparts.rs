//! **The comments and processing instructions of a run of [27] `Misc`** (XML 1.0 (Fifth Edition)
//! §2.8; decision 0012, point 6): the document model's `Misc` values of a run, from the skeleton's
//! items, read through the run's one trace as nodes (`docmodel::misc_t`), as
//! `interp::docmodel::misc_ok` states them. The scan of `interp::traced` follows the trace item by
//! item, white space character by character (as `nsmisc::misc_pis` does).

use crate::skeleton::{Item, Part};
#[cfg(verus_only)]
use crate::skeleton::{items_tile, misc_kind};
#[cfg(verus_only)]
use pruvo_xml_spec::docmodel::{misc_t, miscs_of};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::docmodel::MiscX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::docmodel::{misc_ok, miscs_xv};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::traced::{lemma_t_scan_start, t_scanned};
#[cfg(verus_only)]
use pruvo_xml_spec::model::Misc;
#[cfg(verus_only)]
use pruvo_xml_spec::traced::*;
use pruvo_xml_spec::tree::RawNode;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{comment_leaf, pi_parts};
use vstd::prelude::*;

verus! {

/// The `Misc` values with one more.
proof fn lemma_miscs_push(v: Seq<MiscX>, x: MiscX)
    ensures
        miscs_xv(v.push(x)) == miscs_xv(v).push(pruvo_xml_spec::interp::docmodel::misc_xv(x)),
{
    assert(miscs_xv(v.push(x)) =~= miscs_xv(v).push(pruvo_xml_spec::interp::docmodel::misc_xv(x)));
}

/// The nodes with more, as `Misc` values.
proof fn lemma_miscs_of_cat(a: Seq<RawNode>, b: Seq<RawNode>)
    ensures
        miscs_of(a + b) == miscs_of(a) + miscs_of(b),
{
    assert(miscs_of(a + b) =~= miscs_of(a) + miscs_of(b));
}

/// **The comments and PIs of the run of `Misc` `t[a..b]`**, over the items `v` that tile it: its
/// one trace as nodes, and their `Misc` values. At most `50 * (b - a) + 1` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub fn misc_values(t: &[u32], v: &[Item], Ghost(a): Ghost<int>, Ghost(b): Ghost<int>) -> (r: (Vec<MiscX>, Ghost<Seq<RawNode>>, Ghost<nat>))
    requires
        0 <= a <= b <= t@.len(),
        items_tile(t@, v@, a, b, misc_kind()),
    ensures
        in_t_star(misc_t(), t@.subrange(a, b), r.1@),
        forall|o: Seq<RawNode>| #[trigger] in_t_star(misc_t(), t@.subrange(a, b), o) ==> o == r.1@,
        miscs_xv(r.0@) == miscs_of(r.1@),
        misc_ok(t@.subrange(a, b), r.0@),
        r.2@ <= 50 * (b - a) + 1,
        r.0@.len() <= b - a,
{
    hide(miscs_of);
    hide(t_scanned);
    hide(items_tile);
    hide(in_t_star);
    let ghost u = t@.subrange(a, b);
    let mut q: usize = 0;
    let mut vals: Vec<MiscX> = Vec::new();
    let ghost mut out: Seq<RawNode> = Seq::empty();
    let ghost mut pos: int = a;
    let ghost mut cost: nat = 0;
    proof {
        lemma_t_scan_start(misc_t(), u);
        reveal(miscs_of);
        assert(miscs_of(out) =~= Seq::<Misc>::empty());
        assert(miscs_xv(vals@) =~= Seq::<Misc>::empty());
    }
    proof {
        if v@.len() > 0 {
            crate::nsmisc::lemma_item_at(t@, v@, a, b, 0);
        } else {
            reveal(items_tile);
        }
    }
    while q < v.len()
        invariant
            u == t@.subrange(a, b),
            0 <= a <= pos <= b <= t@.len(),
            items_tile(t@, v@, a, b, misc_kind()),
            q <= v@.len(),
            q < v@.len() ==> v@[q as int].start == pos,
            q == v@.len() ==> pos == b,
            t_scanned(misc_t(), u, pos - a, out),
            miscs_xv(vals@) == miscs_of(out),
            cost <= 50 * (pos - a),
            vals@.len() <= pos - a,
        decreases v@.len() - q,
    {
        let it = v[q];
        let ghost v0 = vals@;
        proof {
            crate::nsmisc::lemma_item_at(t@, v@, a, b, q as int);
            assert(it.start as int == pos);
            assert(u.subrange(it.start - a, it.end - a) =~= t@.subrange(it.start as int, it.end as int));
        }
        match it.kind {
            Part::S => {
                let Ghost(cs) = crate::nsmisc::scan_space(t, it.start, it.end, Ghost(a), Ghost(b), Ghost(out));
                proof {
                    cost = cost + cs + 1;
                }
            },
            Part::Comment => {
                let ghost x0 = t@.subrange(it.start as int, it.end as int);
                proof {
                    reveal_strlit("<!--");
                    reveal_strlit("-->");
                    pruvo_xml_spec::interp::grammar::lemma_delimited(str("<!--"), star(pruvo_xml_spec::comment::comment_piece()), str("-->"), x0);
                }
                let (c, Ghost(c1)) = crate::rtext::copy_span(t, it.start + 4, it.end - 3);
                vals.push(MiscX::Comment(c));
                proof {
                    let s1 = u.subrange(it.start - a, it.end - a);
                    assert(c@ =~= x0.subrange(4, x0.len() - 3));
                    pruvo_xml_spec::interp::docmodel::lemma_misc_comment(u, it.start - a, it.end - a);
                    pruvo_xml_spec::interp::traced::lemma_t_scan_step(misc_t(), u, it.start - a, it.end - a, out, comment_leaf()(s1));
                    lemma_miscs_of_cat(out, comment_leaf()(s1));
                    reveal(miscs_of);
                    assert(miscs_of(comment_leaf()(s1)) =~= seq![Misc::Comment(c@)]);
                    lemma_miscs_push(v0, MiscX::Comment(c));
                    assert(miscs_xv(vals@) =~= miscs_of(out + comment_leaf()(s1)));
                    out = out + comment_leaf()(s1);
                    cost = cost + c1 + 2;
                }
            },
            _ => {
                proof {
                    assert(misc_kind()(it.kind));
                    assert(it.kind == Part::PI);
                }
                let (i0, i1, Ghost(c1)) = crate::pleaf::pi_split(t, it.start, it.end);
                let (tg, Ghost(c2)) = crate::rtext::copy_span(t, it.start + 2, i0);
                let (dt, Ghost(c3)) = crate::rtext::copy_span(t, i1, it.end - 2);
                proof {
                    assert(tg@ =~= t@.subrange(it.start + 2, i0 as int));
                    assert(dt@ =~= t@.subrange(i1 as int, it.end - 2));
                }
                let ghost (tgv, dtv) = (tg@, dt@);
                vals.push(MiscX::Pi(tg, dt));
                proof {
                    let s1 = u.subrange(it.start - a, it.end - a);
                    let o = seq![RawNode::Pi(tgv, dtv)];
                    pruvo_xml_spec::interp::docmodel::lemma_misc_pi(u, it.start - a, it.end - a, tgv, dtv);
                    pruvo_xml_spec::interp::traced::lemma_t_scan_step(misc_t(), u, it.start - a, it.end - a, out, o);
                    lemma_miscs_of_cat(out, o);
                    reveal(miscs_of);
                    assert(miscs_of(o) =~= seq![Misc::ProcessingInstruction { target: tgv, data: dtv }]);
                    lemma_miscs_push(v0, vals@.last());
                    assert(vals@ =~= v0.push(vals@.last()));
                    assert(miscs_xv(vals@) =~= miscs_of(out + o));
                    out = out + o;
                    cost = cost + c1 + c2 + c3 + 2;
                }
            },
        }
        proof {
            pos = it.end as int;
        }
        q += 1;
    }
    proof {
        assert(u.len() == b - a);
        if v@.len() == 0 {
            reveal(items_tile);
        }
        pruvo_xml_spec::interp::traced::lemma_t_scan_done(misc_t(), u, out);
        reveal(misc_ok);
    }
    (vals, Ghost(out), Ghost(cost + 1))
}

} // verus!
