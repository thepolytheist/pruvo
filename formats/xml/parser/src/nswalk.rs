//! The names of the document element's entity references as [4] `NCName`s (Namespaces in XML 1.0
//! (Third Edition) §7, decision 0011, point 2; decision 0018, step 6b): `element_in(names_of(NCName))`
//! over the element as written, by the walk of `entwalk::names_walk` with each name checked
//! (`nc_name_at`, `value_names`) instead of looked up.

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::{atts_tile, bd, lemma_att_at, lemma_bd_mono};
use crate::element::Kind;
#[cfg(verus_only)]
use crate::element::{Event, event_ok, kind_lang, tags_atts, tiles};
#[cfg(verus_only)]
use crate::entdecl::lemma_value_at;
#[cfg(verus_only)]
use crate::entwalk::{
    at_d, ein, lemma_d_root, lemma_ein_element_in, lemma_event_ref, lemma_walk_end,
    lemma_walk_fail, lemma_walk_out, lemma_walk_step, ref_ok,
};
use crate::nsdecl::value_names;
use crate::nsname::nc_name_at;
use crate::skeleton::Body;
#[cfg(verus_only)]
use crate::skeleton::body_ok;
#[cfg(verus_only)]
use crate::tags::tag_parts;
#[cfg(verus_only)]
use crate::typematch::{lemma_ev_at, lemma_event_tag, lemma_first_tag, lemma_tiles_nonempty};
#[cfg(verus_only)]
use crate::uniqueatt::{is_tag, lemma_ev_parts, lemma_rate_add, lemma_spans, mulc, next_n};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{attribute_in, element_in};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::common::{value_char, value_piece};
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::ns_p_nc_name;
#[cfg(verus_only)]
use pruvo_xml_spec::nsnames::names_of;
#[cfg(verus_only)]
use pruvo_xml_spec::references::{p_char_ref, p_entity_ref, p_reference};
use vstd::prelude::*;

verus! {

/// The names `NCName`, as a name predicate.
pub open spec fn ncn() -> spec_fn(Seq<u32>) -> bool {
    names_of(ns_p_nc_name())
}

/// `ncn` is `names_of(NCName)`, which the spec's `dtd_ncnames` names.
pub proof fn lemma_ncn()
    ensures
        ncn() == names_of(ns_p_nc_name()),
{
}

/// **The attributes `va[lo..hi]` of a tag, with their references' names [4] `NCName`s**: each
/// value's references (`value_names`). At most `7 * (bd - m) + 1` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
// `m` is read only by the contract and the proof, which normal builds erase.
#[allow(unused_variables)]
pub fn atts_nc_ok(t: &[u32], va: &[Att], lo: usize, hi: usize, m: usize) -> (r: (bool, Ghost<nat>))
    requires
        atts_tile(t@, va@, lo as int, hi as int, m as int),
        lo <= hi <= va@.len(),
        m <= t@.len(),
        bd(va@, lo as int, m as int, hi as int) <= t@.len(),
    ensures
        r.0 == forall|z: int| lo <= z < hi ==> #[trigger] attribute_in(ncn())(t@.subrange(va@[z].start as int, va@[z].end as int)),
        r.1@ <= 7 * (bd(va@, lo as int, m as int, hi as int) - m) + 1,
{
    hide(attribute_in);
    hide(atts_tile);
    hide(value_char);
    let ghost ok = ncn();
    let mut z = lo;
    let ghost mut cost: nat = 0;
    proof {
        lemma_bd_mono(t@, va@, lo as int, hi as int, m as int, lo as int, hi as int);
        assert(bd(va@, lo as int, m as int, lo as int) == m);
    }
    while z < hi
        invariant
            atts_tile(t@, va@, lo as int, hi as int, m as int),
            bd(va@, lo as int, m as int, hi as int) <= t@.len(),
            lo <= z <= hi,
            ok == ncn(),
            forall|z2: int| lo <= z2 < z ==> #[trigger] attribute_in(ok)(t@.subrange(va@[z2].start as int, va@[z2].end as int)),
            m <= bd(va@, lo as int, m as int, z as int) <= bd(va@, lo as int, m as int, hi as int),
            cost <= 7 * (bd(va@, lo as int, m as int, z as int) - m),
        decreases hi - z,
    {
        proof {
            lemma_bd_mono(t@, va@, lo as int, hi as int, m as int, z as int + 1, hi as int);
            lemma_att_at(t@, va@, lo as int, hi as int, m as int, z as int);
        }
        let a = va[z];
        let ghost b = bd(va@, lo as int, m as int, z as int);
        let mut k = a.start;
        while k < a.end && t[k] != 0x22 && t[k] != 0x27
            invariant
                a.start <= k <= a.end <= t@.len(),
                forall|q: int| a.start <= q < k ==> !crate::entdecl::is_quote(#[trigger] t@[q]),
            decreases a.end - k,
        {
            k += 1;
        }
        proof {
            lemma_value_at(t@, va@, lo as int, hi as int, m as int, z as int, k as int, ok);
            assert(value_piece(false, value_char(false, t@[k as int])) == alt(class(value_char(false, t@[k as int])), p_reference()));
        }
        let (good, Ghost(c1)) = value_names(t, k + 1, a.end - 1, Ghost(value_char(false, t@[k as int])));
        proof {
            let add = (k - a.start + 1) + c1 + 2;
            assert(add <= 7 * (a.end - b)) by (nonlinear_arith)
                requires
                    add == (k - a.start + 1) + c1 + 2,
                    c1 <= 5 * (a.end - 1 - (k + 1)) + 1,
                    b < a.start,
                    a.start + 4 <= a.end,
                    a.start <= k,
                    k + 2 <= a.end,
            ;
        }
        if !good {
            return (false, Ghost(cost + (k - a.start + 1) as nat + c1 + 2));
        }
        proof {
            cost = cost + (k - a.start + 1) as nat + c1 + 2;
        }
        z += 1;
    }
    (true, Ghost(cost + 1))
}

/// An entity reference event's name is a `Name`.
proof fn lemma_ref_name(t: Seq<u32>, ev: Event)
    requires
        event_ok(t, ev),
        ev.kind == Kind::Ref,
        ev.start + 1 < t.len(),
        t[ev.start + 1] != 0x23,
    ensures
        ev.start + 1 <= ev.end - 1,
        p_name_grammar()(t.subrange(ev.start + 1, ev.end - 1)),
{
    reveal(event_ok);
    let w = t.subrange(ev.start as int, ev.end as int);
    assert(kind_lang(ev.kind) == p_reference());
    reveal_strlit("&");
    reveal_strlit("&#");
    reveal_strlit("&#x");
    reveal_strlit(";");
    assert(str("&") =~= seq![0x26u32]);
    assert(str(";") =~= seq![0x3Bu32]);
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    crate::seq::lemma_cat_lit(str("&#"), cat(plus(class(pruvo_xml_spec::prolog::digit())), lit(str(";"))), w, 0, n);
    crate::seq::lemma_cat_lit(str("&#x"), cat(plus(class(pruvo_xml_spec::references::hex_digit())), lit(str(";"))), w, 0, n);
    assert(w[1] == t[ev.start + 1]);
    if 2 <= n {
        assert(w.subrange(0, 2)[1] == w[1]);
    }
    if 3 <= n {
        assert(w.subrange(0, 3)[1] == w[1]);
    }
    assert(p_entity_ref()(w));
    crate::nsdecl::lemma_named_parts(0x26, p_name_grammar(), w);
    assert(w.subrange(1, w.len() - 1) =~= t.subrange(ev.start + 1, ev.end - 1));
}

/// **The document element's references with their names [4] `NCName`s**
/// (`element_in(names_of(NCName))`): the walk of `names_walk`, with each tag's attribute values
/// (`atts_nc_ok`) and each entity reference's name (`nc_name_at`) checked. At most 20 steps per
/// character of the element, plus 21.
#[verifier::spinoff_prover]
#[verifier::rlimit(600)]
pub fn nc_walk(t: &[u32], b: &Body) -> (r: (bool, Ghost<nat>))
    requires
        body_ok(t@, *b),
    ensures
        r.0 == element_in(ncn())(t@.subrange(b.el_start as int, b.el_end as int)),
        r.1@ <= mulc(20, b.el_end - b.el_start) + 21,
{
    hide(mulc);
    hide(at_d);
    hide(tiles);
    hide(event_ok);
    hide(ein);
    hide(tags_atts);
    hide(tag_parts);
    hide(attribute_in);
    let ghost okc = ncn();
    let ghost oka = ncn();
    let ghost i = b.el_start;
    let ghost j = b.el_end;
    let ghost a: nat = 20;
    let evs = &b.events;
    let atts = b.atts.as_slice();
    let n = evs.len();
    proof {
        lemma_ein_element_in(ncn());
        crate::document::lemma_element_head(t@.subrange(i as int, j as int));
        lemma_tiles_nonempty(t@, evs@, i as int, j as int);
    }
    let e0 = evs[0];
    proof {
        lemma_ev_at(t@, evs@, i as int, j as int, 0);
        lemma_first_tag(t@, e0, j as int);
        lemma_ev_parts(t@, evs@, b.atts@, 0);
        reveal(tag_parts);
        lemma_spans(t@, b.atts@, e0.att_lo as int, e0.att_hi as int, e0.name_end as int);
        lemma_bd_mono(t@, b.atts@, e0.att_lo as int, e0.att_hi as int, e0.name_end as int, e0.att_lo as int, e0.att_hi as int);
    }
    let (d0, Ghost(c0)) = atts_nc_ok(t, atts, e0.att_lo, e0.att_hi, e0.name_end);
    proof {
        lemma_tag_cost20(e0.start as int, e0.name_end as int, bd(b.atts@, e0.att_lo as int, e0.name_end as int, e0.att_hi as int), e0.end as int, c0);
        lemma_event_tag(t@, e0);
        lemma_d_root(okc, oka, t@, i as int, e0.end as int, e0.name_end as int, e0.kind == Kind::EmptyTag, b.atts@, e0.att_lo as int, e0.att_hi as int);
        if e0.end < j {
            lemma_rate_add(a, i as int, e0.end as int, j as int, (c0 + 10) as nat, 0);
        }
    }
    if !d0 {
        proof {
            lemma_walk_fail(okc, oka, t@, i as int, e0.end as int, if e0.kind == Kind::EmptyTag { 0 } else { 1 }, j as int);
        }
        return (false, Ghost(c0 + 1));
    }
    let mut depth: usize = match e0.kind {
        Kind::STag => 1,
        _ => 0,
    };
    let ghost mut cost: nat = c0 + 10;
    let mut q: usize = 1;
    let ghost mut k = e0.end;
    loop
        invariant
            evs@ == b.events@,
            atts@ == b.atts@,
            n == evs@.len(),
            i == b.el_start,
            j == b.el_end,
            j <= t@.len(),
            okc == ncn(),
            oka == ncn(),
            ein(okc, oka) == element_in(ncn()),
            a == 20,
            tiles(t@, evs@, i as int, j as int),
            tags_atts(t@, evs@, atts@),
            1 <= q <= n,
            depth <= q,
            k == evs@[q - 1].end,
            i < k <= j,
            at_d(okc, oka, t@, i as int, true, k as int, depth as nat),
            cost <= mulc(a, k - i),
        decreases n - q,
    {
        proof {
            lemma_ev_at(t@, evs@, i as int, j as int, (q - 1) as int);
        }
        if q == n {
            proof {
                lemma_walk_end(okc, oka, t@, i as int, j as int, depth as nat);
            }
            return (depth == 0, Ghost(cost + 1));
        }
        let ev = evs[q];
        proof {
            lemma_ev_at(t@, evs@, i as int, j as int, q as int);
            lemma_rate_add(a, i as int, k as int, ev.end as int, cost, 0);
            if ev.end < j {
                lemma_rate_add(a, i as int, ev.end as int, j as int, 0, 0);
            }
        }
        if depth == 0 {
            proof {
                lemma_walk_out(okc, oka, t@, i as int, k as int, j as int);
            }
            return (false, Ghost(cost + 1));
        }
        let ghost c1: nat;
        match ev.kind {
            Kind::STag | Kind::EmptyTag => {
                proof {
                    lemma_ev_parts(t@, evs@, atts@, q as int);
                    reveal(tag_parts);
                    lemma_spans(t@, atts@, ev.att_lo as int, ev.att_hi as int, ev.name_end as int);
                    lemma_bd_mono(t@, atts@, ev.att_lo as int, ev.att_hi as int, ev.name_end as int, ev.att_lo as int, ev.att_hi as int);
                }
                let (d, Ghost(cd)) = atts_nc_ok(t, atts, ev.att_lo, ev.att_hi, ev.name_end);
                proof {
                    lemma_tag_cost20(ev.start as int, ev.name_end as int, bd(atts@, ev.att_lo as int, ev.name_end as int, ev.att_hi as int), ev.end as int, cd);
                    lemma_walk_step(okc, oka, t@, i as int, ev, depth as nat, atts@);
                    lemma_rate_add(a, i as int, k as int, ev.end as int, cost, cd + 10);
                }
                if !d {
                    proof {
                        lemma_walk_fail(okc, oka, t@, i as int, ev.end as int, next_n(ev, depth as nat), j as int);
                    }
                    return (false, Ghost(cost + cd + 1));
                }
                if let Kind::STag = ev.kind {
                    depth += 1;
                }
                proof {
                    c1 = cd + 10;
                }
            },
            Kind::ETag => {
                proof {
                    lemma_walk_step(okc, oka, t@, i as int, ev, depth as nat, atts@);
                    c1 = 10;
                    lemma_rate_add(a, i as int, k as int, ev.end as int, cost, 0);
                }
                depth -= 1;
            },
            Kind::Ref => {
                proof {
                    reveal(event_ok);
                    lemma_event_ref(okc, oka, t@, ev);
                    lemma_walk_step(okc, oka, t@, i as int, ev, depth as nat, atts@);
                }
                let good = if t[ev.start + 1] == 0x23 {
                    proof {
                        lemma_ref_cost20(ev.start as int, ev.end as int, 0);
                        c1 = 10;
                    }
                    true
                } else {
                    proof {
                        lemma_ref_name(t@, ev);
                    }
                    let (nc, Ghost(cf)) = nc_name_at(t, ev.start + 1, ev.end - 1);
                    proof {
                        lemma_ref_cost20(ev.start as int, ev.end as int, cf);
                        c1 = cf + 10;
                    }
                    nc
                };
                proof {
                    assert(good == ref_ok(okc, t@, ev));
                    lemma_rate_add(a, i as int, k as int, ev.end as int, cost, c1);
                }
                if !good {
                    proof {
                        lemma_walk_fail(okc, oka, t@, i as int, ev.end as int, depth as nat, j as int);
                    }
                    return (false, Ghost(cost + c1));
                }
            },
            _ => {
                proof {
                    lemma_walk_step(okc, oka, t@, i as int, ev, depth as nat, atts@);
                    c1 = 10;
                    lemma_rate_add(a, i as int, k as int, ev.end as int, cost, 0);
                }
            },
        }
        proof {
            cost = cost + c1;
            k = ev.end;
        }
        q += 1;
    }
}

/// A tag's check, and a step of the walk, fit 20 steps per character of the tag.
proof fn lemma_tag_cost20(k: int, ne: int, bh: int, j: int, c: nat)
    requires
        k + 1 < ne <= bh <= j,
        c <= 7 * (bh - ne) + 1,
    ensures
        c + 10 <= mulc(20, j - k),
{
    reveal(mulc);
}

/// A reference's check, and a step of the walk, fit 20 steps per character of the reference.
proof fn lemma_ref_cost20(k: int, p: int, c: nat)
    requires
        k + 3 <= p,
        c <= p - k,
    ensures
        c + 10 <= mulc(20, p - k),
{
    reveal(mulc);
}

} // verus!
