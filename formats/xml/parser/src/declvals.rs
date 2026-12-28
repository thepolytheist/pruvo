//! **The XML declaration's values** (XML 1.0 (Fifth Edition) §2.8, §2.9, §4.3.3; decision 0012,
//! point 6): the version, the declared encoding and the standalone value of a [23] `XMLDecl`, as
//! the document model gives them (`docmodel::xml_decl_of`), the only ones. It follows
//! `interp::docmodel::xml_decl_values`, whose loops report no cost, and reuses its lemmas; each
//! scan reads a part of the declaration once.

use crate::decl::{first_nonspace_at, second_quote};
#[cfg(verus_only)]
use pruvo_xml_spec::docmodel::{first_quote, quoted_value, xml_decl_of};
#[cfg(verus_only)]
use pruvo_xml_spec::encoding::p_encoding_decl;
use pruvo_xml_spec::grammar::Lang;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::docmodel::XmlDeclX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::docmodel::{decl_ok, decl_positions, decl_v, decl_values_at};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::prolog_layout::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::xml_decl::{decl_end, decl_tail_enc, decl_tail_sd};
#[cfg(verus_only)]
use pruvo_xml_spec::model::XmlDeclaration;
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::{p_sd_decl, p_version_info, p_xml_decl};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Where an optional part `A` with the quote shape, starting (after white space) with `ch`, ends in
/// `A? B`, when no `B` string starts with `ch`: the only split of `y`. At most `3 * y.len() + 3`
/// steps.
fn opt_part_end(y: &[u32], ch: u32, Ghost(a): Ghost<Lang>, Ghost(b): Ghost<Lang>) -> (r: (usize, Ghost<nat>))
    requires
        forall|z: Seq<u32>| #[trigger] a(z) ==> quote_shape(z) && fns_char_is(z, ch),
        forall|z: Seq<u32>| #[trigger] b(z) ==> !fns_char_is(z, ch),
    ensures
        r.0 <= y@.len(),
        forall|i: int| 0 <= i <= y@.len() && #[trigger] opt(a)(y@.subrange(0, i)) && b(y@.subrange(i, y@.len() as int)) ==> i == r.0,
        r.1@ <= 3 * y@.len() + 3,
{
    let (f, Ghost(c0)) = first_nonspace_at(y);
    if !(f < y.len() && y[f] == ch) {
        proof {
            assert forall|i: int| 0 <= i <= y@.len() && #[trigger] opt(a)(y@.subrange(0, i)) && b(y@.subrange(i, y@.len() as int)) implies i == 0 by {
                if i > 0 {
                    lemma_fns_prefix(y@, i, ch);
                }
            }
        }
        return (0, Ghost(c0 + 1));
    }
    let (sq, Ghost(c1)) = second_quote(y);
    match sq {
        Some(q) => {
            proof {
                assert forall|i: int| 0 <= i <= y@.len() && #[trigger] opt(a)(y@.subrange(0, i)) && b(y@.subrange(i, y@.len() as int)) implies i == q + 1 by {
                    if i > 0 {
                        lemma_quote_shape_unique(y@, i, q + 1);
                    } else {
                        assert(y@.subrange(0, y@.len() as int) =~= y@);
                    }
                }
            }
            (q + 1, Ghost(c0 + c1 + 1))
        },
        None => {
            proof {
                assert forall|i: int| 0 <= i <= y@.len() && #[trigger] opt(a)(y@.subrange(0, i)) && b(y@.subrange(i, y@.len() as int)) implies i == 0 by {
                    if i > 0 {
                        lemma_qcount_prefix(y@, i);
                    } else {
                        assert(y@.subrange(0, y@.len() as int) =~= y@);
                    }
                }
            }
            (0, Ghost(c0 + c1 + 1))
        },
    }
}

/// `docmodel::quoted_value` of `a`, which has a quote before its last character: the text between
/// its first quote and its last character. At most `5 * a.len() + 20` steps.
fn quoted_value_c(a: &[u32]) -> (r: (Vec<u32>, Ghost<nat>))
    requires
        a@.len() >= 1,
        exists|j: int| 0 <= j < a@.len() - 1 && is_quote(#[trigger] a@[j]),
    ensures
        r.0@ == quoted_value(a@),
        r.1@ <= 5 * a@.len() + 20,
{
    let mut f: usize = 0;
    while f < a.len() && !(a[f] == 0x27 || a[f] == 0x22)
        invariant
            f <= a@.len(),
            forall|j: int| 0 <= j < f ==> !is_quote(#[trigger] a@[j]),
        decreases a@.len() - f,
    {
        f += 1;
    }
    proof {
        pruvo_xml_spec::interp::docmodel::lemma_first_quote(a@, f as int);
        let j = choose|j: int| 0 <= j < a@.len() - 1 && is_quote(#[trigger] a@[j]);
        assert(f <= j);
    }
    let (v, Ghost(c)) = crate::rtext::copy_span(a, f + 1, a.len() - 1);
    (v, Ghost((c + f + 2) as nat))
}

/// **The values of the [23] `XMLDecl` `s`** (`docmodel::xml_decl_of`), the only ones
/// (`interp::docmodel::decl_ok`). At most `30 * s.len() + 100` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn decl_values(s: &[u32]) -> (r: (XmlDeclX, Ghost<nat>))
    requires
        p_xml_decl()(s@),
    ensures
        decl_ok(s@, r.0),
        r.1@ <= 30 * s@.len() + 100,
{
    hide(xml_decl_of);
    hide(p_version_info);
    hide(p_encoding_decl);
    hide(p_sd_decl);
    hide(decl_positions);
    hide(decl_values_at);
    proof {
        reveal_strlit("<?xml");
        pruvo_xml_spec::interp::grammar::lemma_cat_lit_left(str("<?xml"), cat(p_version_info(), decl_tail_enc()), s@);
        pruvo_xml_spec::interp::docmodel::lemma_tail_firsts();
    }
    let rest = slice_subrange(s, 5, s.len());
    let (sq, Ghost(c0)) = second_quote(rest);
    let ka = match sq {
        Some(q) => q + 1,
        None => {
            proof {
                lemma_cat_quoted_none(p_version_info(), decl_tail_enc(), rest@);
            }
            return (XmlDeclX { version: Vec::new(), encoding: None, standalone: None }, Ghost(c0 + 1));
        },
    };
    let r1 = slice_subrange(rest, ka, rest.len());
    let (kb, Ghost(c1)) = opt_part_end(r1, 0x65, Ghost(p_encoding_decl()), Ghost(decl_tail_sd()));
    let r2 = slice_subrange(r1, kb, r1.len());
    let (kc, Ghost(c2)) = opt_part_end(r2, 0x73, Ghost(p_sd_decl()), Ghost(decl_end()));
    proof {
        reveal(decl_positions);
        assert(rest@ == s@.subrange(5, s@.len() as int));
        assert(r1@ == rest@.subrange(ka as int, rest@.len() as int));
        assert(r2@ == r1@.subrange(kb as int, r1@.len() as int));
        assert(s@.subrange(0, 5) =~= str("<?xml"));
        assert(decl_positions(s@, ka as int, kb as int, kc as int));
        pruvo_xml_spec::interp::docmodel::lemma_decl_reader(s@, ka as int, kb as int, kc as int);
    }
    let av = slice_subrange(s, 5, 5 + ka);
    proof {
        let j = choose|j: int| 0 <= j < ka - 1 && is_quote(#[trigger] s@[5 + j]);
        assert(av@[j] == s@[5 + j]);
    }
    let (version, Ghost(c3)) = quoted_value_c(av);
    let (encoding, Ghost(c4)) = if kb == 0 {
        (None, Ghost(0nat))
    } else {
        let bv = slice_subrange(s, 5 + ka, 5 + ka + kb);
        proof {
            let j = choose|j: int| 0 <= j < kb - 1 && is_quote(#[trigger] s@[5 + ka + j]);
            assert(bv@[j] == s@[5 + ka + j]);
        }
        let (e, Ghost(c)) = quoted_value_c(bv);
        (Some(e), Ghost(c))
    };
    let (standalone, Ghost(c5)) = if kc == 0 {
        (None, Ghost(0nat))
    } else {
        let cv = slice_subrange(s, 5 + ka + kb, 5 + ka + kb + kc);
        proof {
            let j = choose|j: int| 0 <= j < kc - 1 && is_quote(#[trigger] s@[5 + ka + kb + j]);
            assert(cv@[j] == s@[5 + ka + kb + j]);
        }
        let (v, Ghost(c)) = quoted_value_c(cv);
        let yes = v.len() == 3 && v[0] == 0x79 && v[1] == 0x65 && v[2] == 0x73;
        proof {
            reveal_strlit("yes");
            if yes {
                assert(v@ =~= str("yes"));
            } else if v@ == str("yes") {
                assert(v@[0] == 0x79 && v@[1] == 0x65 && v@[2] == 0x73);
            }
        }
        (Some(yes), Ghost(c + 1))
    };
    let r = XmlDeclX { version, encoding, standalone };
    proof {
        reveal(decl_values_at);
        reveal(decl_ok);
        let rr = s@.subrange(5, s@.len() as int);
        assert(rr.subrange(0, ka as int) =~= av@);
        if kb > 0 {
            assert(rr.subrange(ka as int, ka + kb) =~= s@.subrange(5 + ka, 5 + ka + kb));
        }
        if kc > 0 {
            assert(rr.subrange(ka + kb, ka + kb + kc) =~= s@.subrange(5 + ka + kb, 5 + ka + kb + kc));
        }
        assert(decl_v(r) == decl_values_at(s@, ka as int, kb as int, kc as int));
    }
    (r, Ghost(c0 + c1 + c2 + c3 + c4 + c5 + 1))
}

} // verus!
