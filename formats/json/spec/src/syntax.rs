//! The JSON grammar, RFC 8259 §2 to §7: one function per ABNF rule, named after it.
//!
//! The rules are written with the combinators of `pruvo_core::grammar`. In the RFC's notation
//! (RFC 5234), `A B` is `cat`, `A / B` is `alt`, `[ A ]` is `opt`, `*A` is `star`, `1*A` is `plus`,
//! and `%x5B` is the one character U+005B, `ch(0x5B)` here.
//!
//! A `value` contains values. As in XML's content particles (decision 0004), each rule that does
//! takes the inner `value` as a parameter, `value_at(d)` is the values nested at most `d` deep, and
//! `p_value` is their union. `interp::value::lemma_value_fixpoint` proves that `p_value` satisfies
//! the rule as the RFC writes it.

#[cfg(verus_only)]
use pruvo_core::grammar::*;
use vstd::prelude::*;

verus! {

/// `%xNN`: the one character `c`.
pub open spec fn ch(c: u32) -> Lang {
    lit(seq![c])
}

// --- §2 JSON Grammar ------------------------------------------------------------------------------

/// `ws`, RFC 8259 §2.
///
/// `ws = *( %x20 / %x09 / %x0A / %x0D )`: space, horizontal tab, line feed, carriage return.
pub open spec fn p_ws() -> Lang {
    star(alt(ch(0x20), alt(ch(0x09), alt(ch(0x0A), ch(0x0D)))))
}

/// `begin-array`, RFC 8259 §2: `ws %x5B ws`, `[`.
pub open spec fn p_begin_array() -> Lang {
    cat(p_ws(), cat(ch(0x5B), p_ws()))
}

/// `begin-object`, RFC 8259 §2: `ws %x7B ws`, `{`.
pub open spec fn p_begin_object() -> Lang {
    cat(p_ws(), cat(ch(0x7B), p_ws()))
}

/// `end-array`, RFC 8259 §2: `ws %x5D ws`, `]`.
pub open spec fn p_end_array() -> Lang {
    cat(p_ws(), cat(ch(0x5D), p_ws()))
}

/// `end-object`, RFC 8259 §2: `ws %x7D ws`, `}`.
pub open spec fn p_end_object() -> Lang {
    cat(p_ws(), cat(ch(0x7D), p_ws()))
}

/// `name-separator`, RFC 8259 §2: `ws %x3A ws`, `:`.
pub open spec fn p_name_separator() -> Lang {
    cat(p_ws(), cat(ch(0x3A), p_ws()))
}

/// `value-separator`, RFC 8259 §2: `ws %x2C ws`, `,`.
pub open spec fn p_value_separator() -> Lang {
    cat(p_ws(), cat(ch(0x2C), p_ws()))
}

// --- §3 Values: the literal names -----------------------------------------------------------------

/// `false`, RFC 8259 §3: `%x66.61.6c.73.65`, lowercase only.
pub open spec fn p_false() -> Lang {
    lit(seq![0x66, 0x61, 0x6C, 0x73, 0x65])
}

/// `null`, RFC 8259 §3: `%x6e.75.6c.6c`, lowercase only.
pub open spec fn p_null() -> Lang {
    lit(seq![0x6E, 0x75, 0x6C, 0x6C])
}

/// `true`, RFC 8259 §3: `%x74.72.75.65`, lowercase only.
pub open spec fn p_true() -> Lang {
    lit(seq![0x74, 0x72, 0x75, 0x65])
}

// --- §6 Numbers -----------------------------------------------------------------------------------

/// `DIGIT`, RFC 5234 appendix B.1: `%x30-39`.
pub open spec fn p_digit() -> Lang {
    class(|c: u32| 0x30 <= c <= 0x39)
}

/// `digit1-9`, RFC 8259 §6: `%x31-39`.
pub open spec fn p_digit1_9() -> Lang {
    class(|c: u32| 0x31 <= c <= 0x39)
}

/// `exp`, RFC 8259 §6: `e [ minus / plus ] 1*DIGIT`, where `e` is `%x65 / %x45`, `minus` is `%x2D`
/// and `plus` is `%x2B`.
pub open spec fn p_exp() -> Lang {
    cat(alt(ch(0x65), ch(0x45)), cat(opt(alt(ch(0x2D), ch(0x2B))), plus(p_digit())))
}

/// `frac`, RFC 8259 §6: `decimal-point 1*DIGIT`, where `decimal-point` is `%x2E`.
pub open spec fn p_frac() -> Lang {
    cat(ch(0x2E), plus(p_digit()))
}

/// `int`, RFC 8259 §6: `zero / ( digit1-9 *DIGIT )`, where `zero` is `%x30`.
pub open spec fn p_int() -> Lang {
    alt(ch(0x30), cat(p_digit1_9(), star(p_digit())))
}

/// `number`, RFC 8259 §6: `[ minus ] int [ frac ] [ exp ]`.
pub open spec fn p_number() -> Lang {
    cat(opt(ch(0x2D)), cat(p_int(), cat(opt(p_frac()), opt(p_exp()))))
}

// --- §7 Strings -----------------------------------------------------------------------------------

/// `unescaped`, RFC 8259 §7: `%x20-21 / %x23-5B / %x5D-10FFFF`, as published
/// (`formats/json/ledger/0001.md`).
pub open spec fn p_unescaped() -> Lang {
    class(|c: u32| 0x20 <= c <= 0x21 || 0x23 <= c <= 0x5B || 0x5D <= c <= 0x10FFFF)
}

/// `HEXDIG`, RFC 5234 appendix B.1: `DIGIT / "A" / "B" / "C" / "D" / "E" / "F"`. ABNF's quoted
/// strings ignore case, and RFC 8259 §7 says that the letters can be uppercase or lowercase.
pub open spec fn p_hexdig() -> Lang {
    class(|c: u32| 0x30 <= c <= 0x39 || 0x41 <= c <= 0x46 || 0x61 <= c <= 0x66)
}

/// `char`, RFC 8259 §7:
///
/// `char = unescaped / escape ( %x22 / %x5C / %x2F / %x62 / %x66 / %x6E / %x72 / %x74 /
/// %x75 4HEXDIG )`, where `escape` is `%x5C`, `\`.
pub open spec fn p_char() -> Lang {
    alt(
        p_unescaped(),
        cat(
            ch(0x5C),
            alt(
                ch(0x22),
                alt(
                    ch(0x5C),
                    alt(
                        ch(0x2F),
                        alt(
                            ch(0x62),
                            alt(
                                ch(0x66),
                                alt(
                                    ch(0x6E),
                                    alt(
                                        ch(0x72),
                                        alt(
                                            ch(0x74),
                                            cat(
                                                ch(0x75),
                                                cat(p_hexdig(), cat(p_hexdig(), cat(p_hexdig(), p_hexdig()))),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )
}

/// `string`, RFC 8259 §7: `quotation-mark *char quotation-mark`, where `quotation-mark` is `%x22`.
pub open spec fn p_string() -> Lang {
    cat(ch(0x22), cat(star(p_char()), ch(0x22)))
}

// --- §3 to §5 Values, objects and arrays ----------------------------------------------------------

/// `member`, RFC 8259 §4, with the inner `value` as a parameter: `string name-separator value`.
pub open spec fn member_with(value: Lang) -> Lang {
    cat(p_string(), cat(p_name_separator(), value))
}

/// `object`, RFC 8259 §4, with the inner `value` as a parameter:
///
/// `begin-object [ member *( value-separator member ) ] end-object`.
pub open spec fn object_with(value: Lang) -> Lang {
    cat(
        p_begin_object(),
        cat(
            opt(cat(member_with(value), star(cat(p_value_separator(), member_with(value))))),
            p_end_object(),
        ),
    )
}

/// `array`, RFC 8259 §5, with the inner `value` as a parameter:
///
/// `begin-array [ value *( value-separator value ) ] end-array`.
pub open spec fn array_with(value: Lang) -> Lang {
    cat(p_begin_array(), cat(opt(cat(value, star(cat(p_value_separator(), value)))), p_end_array()))
}

/// `value`, RFC 8259 §3, with the inner `value` as a parameter:
///
/// `false / null / true / object / array / number / string`.
pub open spec fn value_with(value: Lang) -> Lang {
    alt(
        p_false(),
        alt(
            p_null(),
            alt(
                p_true(),
                alt(object_with(value), alt(array_with(value), alt(p_number(), p_string()))),
            ),
        ),
    )
}

/// The values nested at most `d` deep: none at depth 0, and `value` with `value_at(d)` for its inner
/// `value` at depth `d + 1`.
pub open spec fn value_at(d: nat) -> Lang
    decreases d,
{
    if d == 0 {
        |s: Seq<u32>| false
    } else {
        value_with(value_at((d - 1) as nat))
    }
}

/// `value`, RFC 8259 §3, nested to any depth.
pub open spec fn p_value() -> Lang {
    |s: Seq<u32>| exists|d: nat| #[trigger] value_at(d)(s)
}

/// `JSON-text`, RFC 8259 §2: `ws value ws`.
pub open spec fn p_json_text() -> Lang {
    cat(p_ws(), cat(p_value(), p_ws()))
}

} // verus!
