//! Character references (decision 0018, step 5, for Bind): whether a reference is a [66]
//! `CharRef`, and the character it refers to when WFC Legal Character (§4.1) holds, in one pass
//! over its characters.

#[cfg(verus_only)]
use pruvo_xml_spec::chars::p_char;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::chars::is_char;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::{lemma_delimited, lemma_plus_class};
use pruvo_xml_spec::interp::references::{CODE_LIMIT, hex_digit_code};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::references::{
    lemma_decimal_value_nonneg, lemma_hex_value_nonneg, lemma_saturate, min_int,
};
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::digit;
#[cfg(verus_only)]
use pruvo_xml_spec::references::*;
use vstd::prelude::*;

verus! {

/// The characters `p[a..b]` are all in `c`.
pub open spec fn all_of(p: Seq<u32>, a: int, b: int, c: spec_fn(u32) -> bool) -> bool {
    forall|i: int| a <= i < b ==> c(#[trigger] p[i])
}

/// The value of the digits `p[a..b]` in base 10 (or 16 when `hex`), saturated at `CODE_LIMIT`, when
/// they are all digits of that base. At most `2 * (b - a) + 1` steps: each digit is one loop
/// iteration and, in base 16, one call of the leaf `hex_digit_code`.
fn digits_value(p: &[u32], a: usize, b: usize, hex: bool) -> (r: (Option<u32>, Ghost<nat>))
    requires
        a <= b <= p@.len(),
    ensures
        r.0 is Some == all_of(p@, a as int, b as int, if hex { hex_digit() } else { digit() }),
        r.0 is Some && !hex ==> r.0->Some_0 as int == min_int(decimal_value(p@.subrange(a as int, b as int)), CODE_LIMIT as int),
        r.0 is Some && hex ==> r.0->Some_0 as int == min_int(hex_value(p@.subrange(a as int, b as int)), CODE_LIMIT as int),
        r.1@ <= 2 * (b - a) + 1,
{
    let ghost c = if hex { hex_digit() } else { digit() };
    let mut acc: u32 = 0;
    let mut i: usize = a;
    while i < b
        invariant
            a <= i <= b <= p@.len(),
            c == (if hex { hex_digit() } else { digit() }),
            all_of(p@, a as int, i as int, c),
            acc <= CODE_LIMIT,
            !hex ==> acc as int == min_int(decimal_value(p@.subrange(a as int, i as int)), CODE_LIMIT as int),
            hex ==> acc as int == min_int(hex_value(p@.subrange(a as int, i as int)), CODE_LIMIT as int),
        decreases b - i,
    {
        let x = p[i];
        let ok = if hex {
            (0x30 <= x && x <= 0x39) || (0x61 <= x && x <= 0x66) || (0x41 <= x && x <= 0x46)
        } else {
            0x30 <= x && x <= 0x39
        };
        if !ok {
            return (None, Ghost((2 * (i - a) + 1) as nat));
        }
        let d: u32 = if hex {
            hex_digit_code(x)
        } else {
            x - 0x30
        };
        let base: u32 = if hex {
            16
        } else {
            10
        };
        let t = acc * base + d;
        proof {
            let prefix = p@.subrange(a as int, i as int);
            let next = p@.subrange(a as int, i + 1);
            assert(next.drop_last() =~= prefix);
            assert(next.last() == p@[i as int]);
            if hex {
                assert forall|j: int| 0 <= j < prefix.len() implies hex_digit()(#[trigger] prefix[j]) by {
                    assert(prefix[j] == p@[a + j]);
                }
                lemma_hex_value_nonneg(prefix);
                lemma_saturate(hex_value(prefix), d as int, 16, CODE_LIMIT as int);
            } else {
                assert forall|j: int| 0 <= j < prefix.len() implies digit()(#[trigger] prefix[j]) by {
                    assert(prefix[j] == p@[a + j]);
                }
                lemma_decimal_value_nonneg(prefix);
                lemma_saturate(decimal_value(prefix), d as int, 10, CODE_LIMIT as int);
            }
        }
        acc = if t > CODE_LIMIT {
            CODE_LIMIT
        } else {
            t
        };
        i += 1;
    }
    (Some(acc), Ghost((2 * (b - a) + 1) as nat))
}

/// Whether `p` is a [66] `CharRef` (`r.0`), and, when it is one to a legal character (WFC Legal
/// Character, §4.1), that character (`r.1`). At most `2 * p.len() + 2` steps: the digits, and one
/// step for the leaf `is_char`.
pub fn char_ref(p: &[u32]) -> (r: (bool, Option<u32>, Ghost<nat>))
    ensures
        r.0 == p_char_ref()(p@),
        r.1 is Some == (r.0 && wfc_legal_character(p@)),
        r.1 is Some ==> r.1->Some_0 as int == char_ref_value(p@),
        r.2@ <= 2 * p@.len() + 2,
{
    proof {
        reveal_strlit("&#");
        reveal_strlit("&#x");
        reveal_strlit(";");
        assert(str("&#") =~= seq![0x26u32, 0x23]);
        assert(str("&#x") =~= seq![0x26u32, 0x23, 0x78]);
        assert(str(";") =~= seq![0x3Bu32]);
        lemma_delimited(str("&#"), plus(class(digit())), str(";"), p@);
        lemma_delimited(str("&#x"), plus(class(hex_digit())), str(";"), p@);
    }
    let n = p.len();
    if n < 4 || p[0] != 0x26 || p[1] != 0x23 || p[n - 1] != 0x3B {
        proof {
            if n >= 2 {
                assert(p@.subrange(0, 2)[0] == p@[0] && p@.subrange(0, 2)[1] == p@[1]);
            }
            if n >= 3 {
                assert(p@.subrange(0, 3)[0] == p@[0] && p@.subrange(0, 3)[1] == p@[1]);
            }
            if n >= 1 {
                assert(p@.subrange(n - 1, n as int)[0] == p@[n - 1]);
            }
        }
        return (false, None, Ghost(1));
    }
    proof {
        assert(p@.subrange(0, 2) =~= seq![0x26u32, 0x23]);
        assert(p@.subrange(n - 1, n as int) =~= seq![0x3Bu32]);
        if p@[2] == 0x78 {
            assert(p@.subrange(0, 3) =~= seq![0x26u32, 0x23, 0x78]);
        } else {
            assert(p@.subrange(0, 3)[2] == p@[2]);
        }
        lemma_plus_class(digit(), p@.subrange(2, n - 1));
        assert(p@.subrange(2, n - 1)[0] == p@[2]);
    }
    let hex = p[2] == 0x78;
    if hex && n < 5 {
        proof {
            lemma_plus_class(hex_digit(), p@.subrange(3, n - 1));
        }
        return (false, None, Ghost(1));
    }
    let a: usize = if hex {
        3
    } else {
        2
    };
    let (v, Ghost(c)) = digits_value(p, a, n - 1, hex);
    proof {
        let ds = p@.subrange(a as int, n - 1);
        assert forall|i: int| 0 <= i < ds.len() implies ds[i] == p@[a + i] by {}
        if hex {
            lemma_plus_class(hex_digit(), ds);
            if v.is_some() {
                assert forall|i: int| 0 <= i < ds.len() implies hex_digit()(#[trigger] ds[i]) by {
                    assert(ds[i] == p@[a + i]);
                }
            } else {
                let i = choose|i: int| a <= i < n - 1 && !hex_digit()(#[trigger] p@[i]);
                assert(ds[i - a] == p@[i]);
            }
        } else {
            lemma_plus_class(digit(), ds);
            if v.is_some() {
                assert forall|i: int| 0 <= i < ds.len() implies digit()(#[trigger] ds[i]) by {
                    assert(ds[i] == p@[a + i]);
                }
            } else {
                let i = choose|i: int| a <= i < n - 1 && !digit()(#[trigger] p@[i]);
                assert(ds[i - a] == p@[i]);
            }
        }
    }
    match v {
        None => (false, None, Ghost(c + 1)),
        Some(x) => {
            if x <= 0x10FFFF && is_char(x) {
                (true, Some(x), Ghost(c + 2))
            } else {
                (true, None, Ghost(c + 2))
            }
        },
    }
}

} // verus!
