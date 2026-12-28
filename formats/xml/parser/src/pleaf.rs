//! The leaves of the raw tree (decision 0018, step 6: the tree; `tree::pi_leaf`, `comment_leaf`,
//! `cdata_leaf`, `char_leaf`): what a [16] `PI`, a [15] `Comment`, a [18] `CDSect` or a [66]
//! `CharRef` the parser found adds to the tree's event buffer (`ptree::run_ok`).

#[cfg(verus_only)]
use pruvo_xml_spec::cdata::p_cd_sect;
#[cfg(verus_only)]
use pruvo_xml_spec::comment::p_comment;
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::legal_char_ref;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::build::EventX;
use pruvo_xml_spec::interp::content::Event;
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_char;
#[cfg(verus_only)]
use pruvo_xml_spec::pi::{p_pi, p_pi_target, pi_content};
use pruvo_xml_spec::tree::RawNode;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{cdata_leaf, char_leaf, comment_leaf, pi_leaf, pi_parts};
use vstd::prelude::*;

verus! {

/// **The target and content of the [16] `PI` `t[s..e]`** (`tree::pi_parts`): the run of name
/// characters after `<?`, then, after the run of white space, the rest up to `?>`. At most
/// `2 * (e - s) + 4` steps.
pub fn pi_split(t: &[u32], s: usize, e: usize) -> (r: (usize, usize, Ghost<nat>))
    requires
        s <= e <= t@.len(),
        p_pi()(t@.subrange(s as int, e as int)),
    ensures
        s + 2 <= r.0 <= r.1 <= e - 2,
        pi_parts(t@.subrange(s as int, e as int), t@.subrange(s + 2, r.0 as int), t@.subrange(r.1 as int, e - 2)),
        r.2@ <= 2 * (e - s) + 4,
{
    let ghost x = t@.subrange(s as int, e as int);
    proof {
        pruvo_xml_spec::interp::docmodel::lemma_pi_has_parts(x);
        reveal_strlit("<?");
        reveal_strlit("?>");
        pruvo_xml_spec::interp::grammar::lemma_delimited(str("<?"), cat(p_pi_target(), opt(cat(p_s(), pi_content()))), str("?>"), x);
    }
    let end = e - 2;
    let mut i = s + 2;
    while i < end && crate::lex::is_name_char(t[i])
        invariant
            s + 2 <= i <= end,
            end == e - 2,
            e <= t@.len(),
            forall|q: int| s + 2 <= q < i ==> p_name_char(#[trigger] t@[q]),
        decreases end - i,
    {
        i += 1;
    }
    let mut j = i;
    while j < end && pruvo_xml_spec::interp::common::is_space(t[j])
        invariant
            i <= j <= end,
            end == e - 2,
            e <= t@.len(),
            forall|q: int| i <= q < j ==> space()(#[trigger] t@[q]),
        decreases end - j,
    {
        j += 1;
    }
    proof {
        let (t2, c2) = choose|t2: Seq<u32>, c2: Seq<u32>| #[trigger] pi_parts(x, t2, c2);
        let (i2, j2) = choose|i2: int, j2: int|
            #![trigger x.subrange(2, i2), x.subrange(j2, x.len() - 2)]
            2 <= i2 <= j2 <= x.len() - 2 && t2 == x.subrange(2, i2) && c2 == x.subrange(j2, x.len() - 2) && p_pi_target()(t2) && ((i2 == j2 && j2
                == x.len() - 2) || (p_s()(x.subrange(i2, j2)) && pi_content()(c2) && (j2 == x.len() - 2 || !space()(x[j2]))));
        pruvo_xml_spec::interp::tree::lemma_target_chars(t2);
        let ii = i - s;
        let jj = j - s;
        assert forall|q: int| 2 <= q < i2 implies p_name_char(#[trigger] x[q]) && !space()(x[q]) by {
            assert(x[q] == t2[q - 2]);
        }
        let case1 = i2 == j2 && j2 == x.len() - 2;
        if !case1 {
            pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), x.subrange(i2, j2));
            assert(x.subrange(i2, j2)[0] == x[i2]);
            assert forall|q: int| i2 <= q < j2 implies space()(#[trigger] x[q]) by {
                assert(x.subrange(i2, j2)[q - i2] == x[q]);
            }
        }
        if i2 > ii {
            assert(p_name_char(x[ii]));
            assert(x[ii] == t@[i as int]);
        }
        if i2 < ii {
            assert(x[i2] == t@[s + i2]);
            assert(p_name_char(x[i2]));
        }
        assert(i2 == ii);
        if !case1 {
            if j2 < jj {
                assert(x[j2] == t@[s + j2]);
                assert(space()(x[j2]));
            }
            if j2 > jj {
                assert(x[jj] == t@[j as int]);
                assert(space()(x[jj]));
            }
        } else {
            if jj < j2 {
                assert(x[jj] == t@[j as int]);
                assert(!p_name_char(x[jj]) || jj < i2);
            }
        }
        assert(j2 == jj) by {
            if case1 {
                if jj < j2 {
                    assert(x[jj] == t@[j as int]);
                    assert(space()(x[jj]));
                    pruvo_xml_spec::interp::tree::lemma_target_chars(t2);
                    assert(i2 == jj);
                }
            }
        }
        assert(t2 =~= t@.subrange(s + 2, i as int));
        assert(c2 =~= t@.subrange(j as int, e - 2));
    }
    (i, j, Ghost((2 * (e - s) + 4) as nat))
}


/// **A [16] `PI` node**: its target and content. At most `6 * (e - s) + 40` steps.
#[allow(clippy::type_complexity)]
pub fn emit_pi(out: &mut Vec<EventX>, t: &[u32], s: usize, e: usize, Ghost(pre): Ghost<Seq<Event>>, Ghost(acc): Ghost<Seq<RawNode>>) -> (r: (
    Ghost<RawNode>,
    Ghost<nat>,
))
    requires
        s <= e <= t@.len(),
        p_pi()(t@.subrange(s as int, e as int)),
        crate::ptree::run_ok(old(out)@, pre, acc),
    ensures
        pi_leaf()(t@.subrange(s as int, e as int), seq![r.0@]),
        crate::ptree::run_ok(final(out)@, pre, acc.push(r.0@)),
        r.1@ <= 6 * (e - s) + 40,        crate::ptree::svw(pruvo_xml_spec::interp::build::evs(final(out)@)) == crate::ptree::svw(pruvo_xml_spec::interp::build::evs(old(out)@)),
{
    let (i, j, Ghost(c0)) = pi_split(t, s, e);
    let (tg, Ghost(c1)) = crate::rtext::copy_span(t, s + 2, i);
    let (ct, Ghost(c2)) = crate::rtext::copy_span(t, j, e - 2);
    let ghost x = RawNode::Pi(tg@, ct@);
    proof {
        assert(pi_leaf()(t@.subrange(s as int, e as int), seq![x]));
    }
    crate::ptree::emit_leaf(out, EventX::Pi(tg, ct), Ghost(pre), Ghost(acc), Ghost(x));
    (Ghost(x), Ghost(c0 + c1 + c2 + 1))
}

/// **A [15] `Comment` node**: what is between `<!--` and `-->`. At most `2 * (e - s) + 20` steps.
#[allow(clippy::type_complexity)]
pub fn emit_comment(out: &mut Vec<EventX>, t: &[u32], s: usize, e: usize, Ghost(pre): Ghost<Seq<Event>>, Ghost(acc): Ghost<Seq<RawNode>>) -> (r: (
    Ghost<RawNode>,
    Ghost<nat>,
))
    requires
        s <= e <= t@.len(),
        p_comment()(t@.subrange(s as int, e as int)),
        crate::ptree::run_ok(old(out)@, pre, acc),
    ensures
        comment_leaf()(t@.subrange(s as int, e as int)) == seq![r.0@],
        crate::ptree::run_ok(final(out)@, pre, acc.push(r.0@)),
        r.1@ <= 4 * (e - s) + 20,        crate::ptree::svw(pruvo_xml_spec::interp::build::evs(final(out)@)) == crate::ptree::svw(pruvo_xml_spec::interp::build::evs(old(out)@)),
{
    let ghost x0 = t@.subrange(s as int, e as int);
    proof {
        reveal_strlit("<!--");
        reveal_strlit("-->");
        pruvo_xml_spec::interp::grammar::lemma_delimited(str("<!--"), star(pruvo_xml_spec::comment::comment_piece()), str("-->"), x0);
    }
    let (c, Ghost(c1)) = crate::rtext::copy_span(t, s + 4, e - 3);
    let ghost x = RawNode::Comment(c@);
    proof {
        assert(c@ =~= x0.subrange(4, x0.len() - 3));
    }
    crate::ptree::emit_leaf(out, EventX::Comment(c), Ghost(pre), Ghost(acc), Ghost(x));
    (Ghost(x), Ghost(c1 + 1))
}

/// **A [18] `CDSect`'s text**: what is between `<![CDATA[` and `]]>`. At most `2 * (e - s) + 4` steps.
pub fn emit_cdata(out: &mut Vec<EventX>, t: &[u32], s: usize, e: usize, pl: usize, Ghost(pre): Ghost<Seq<Event>>, Ghost(acc): Ghost<Seq<RawNode>>) -> (r: (
    Ghost<RawNode>,
    Ghost<nat>,
))
    requires
        s <= e <= t@.len(),
        p_cd_sect()(t@.subrange(s as int, e as int)),
        crate::ptree::run_ok(old(out)@, pre, acc),
        pl == pre.len(),
    ensures
        cdata_leaf()(t@.subrange(s as int, e as int)) == seq![r.0@],
        crate::ptree::run_ok(final(out)@, pre, acc.push(r.0@)),
        r.1@ <= 2 * (e - s) + 16,        crate::ptree::svw(pruvo_xml_spec::interp::build::evs(final(out)@)) == crate::ptree::svw(pruvo_xml_spec::interp::build::evs(old(out)@)),
{
    let ghost x0 = t@.subrange(s as int, e as int);
    proof {
        reveal_strlit("<![CDATA[");
        reveal_strlit("]]>");
        pruvo_xml_spec::interp::grammar::lemma_delimited(str("<![CDATA["), pruvo_xml_spec::cdata::p_cdata(), str("]]>"), x0);
    }
    let c = crate::ptree::emit_text(out, t, s + 9, e - 3, pl, Ghost(pre), Ghost(acc));
    proof {
        assert(t@.subrange(s + 9, e - 3) =~= x0.subrange(9, x0.len() - 3));
    }
    (Ghost(RawNode::Text(t@.subrange(s + 9, e - 3))), c)
}

/// **A [66] `CharRef`'s character**, when it refers to a legal one; `None` otherwise, when the
/// reference stands for nothing in the tree. At most `2 * (e - s) + 26` steps.
#[allow(clippy::type_complexity)]
pub fn emit_charref(out: &mut Vec<EventX>, t: &[u32], s: usize, e: usize, pl: usize, Ghost(pre): Ghost<Seq<Event>>, Ghost(acc): Ghost<Seq<RawNode>>) -> (r: (
    Option<Ghost<RawNode>>,
    Ghost<nat>,
))
    requires
        s <= e <= t@.len(),
        crate::ptree::run_ok(old(out)@, pre, acc),
        pl == pre.len(),
    ensures
        r.0 is None ==> !legal_char_ref()(t@.subrange(s as int, e as int)) && final(out)@ == old(out)@,
        r.0 matches Some(x) ==> legal_char_ref()(t@.subrange(s as int, e as int)) && char_leaf()(t@.subrange(s as int, e as int)) == seq![x@]
            && crate::ptree::run_ok(final(out)@, pre, acc.push(x@)),
        r.1@ <= 2 * (e - s) + 42,        crate::ptree::svw(pruvo_xml_spec::interp::build::evs(final(out)@)) == crate::ptree::svw(pruvo_xml_spec::interp::build::evs(old(out)@)),
{
    let p = vstd::slice::slice_subrange(t, s, e);
    let (_is, ch, Ghost(c0)) = crate::charref::char_ref(p);
    match ch {
        Some(c) => {
            let v: [u32; 1] = [c];
            let ghost x = RawNode::Text(seq![c]);
            proof {
                assert(p@ == t@.subrange(s as int, e as int));
                assert(v@ =~= seq![c]);
                assert(v@.subrange(0, 1) =~= seq![c]);
                assert(char_leaf()(p@) == seq![x]);
            }
            let Ghost(c1) = crate::ptree::emit_text(out, &v, 0, 1, pl, Ghost(pre), Ghost(acc));
            (Some(Ghost(x)), Ghost(c0 + c1 + 2))
        },
        None => {
            proof {
                assert(p@ == t@.subrange(s as int, e as int));
            }
            (None, Ghost(c0 + 1))
        },
    }
}

} // verus!
