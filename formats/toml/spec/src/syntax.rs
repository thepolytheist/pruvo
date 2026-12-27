//! The TOML grammar, `toml.abnf` of TOML 1.1.0: one function per ABNF rule, named after it.
//!
//! The rules are written with the combinators of `pruvo_core::grammar`. In the grammar's notation
//! (RFC 5234), `A B` is `cat`, `A / B` is `alt`, `[ A ]` is `opt`, `*A` is `star`, `1*A` is `plus`,
//! `2A` is `A A`, and `%x5B` is the one character U+005B, `ch(0x5B)` here. A letter in quotation marks,
//! such as `"e"`, matches either case, which RFC 5234 §2.3 says; one written `%x65` does not. A rule
//! that only names one character is given in the comment of the rule that uses it.
//!
//! A `val` contains `val`s. As in JSON's values and XML's content particles (decision 0004), each rule
//! that does takes the inner `val` as a parameter, `val_at(d)` is the values nested at most `d` deep,
//! and `p_val` is their union. `array-values` and `inline-table-keyvals` contain themselves, once per
//! item, and are written the same way, by the number of items. `interp::document::lemma_val_fixpoint`
//! proves that `p_val` satisfies the rule as the grammar writes it.

#[cfg(verus_only)]
use pruvo_core::grammar::*;
use vstd::prelude::*;

verus! {

/// `%xNN`: the one character `c`.
pub open spec fn ch(c: u32) -> Lang {
    lit(seq![c])
}

// --- Whitespace, newline, comment -----------------------------------------------------------------

/// `wschar = %x20 / %x09`: space, horizontal tab.
pub open spec fn p_wschar() -> Lang {
    alt(ch(0x20), ch(0x09))
}

/// `ws = *wschar`.
pub open spec fn p_ws() -> Lang {
    star(p_wschar())
}

/// `newline = %x0A / %x0D.0A`: LF, CRLF.
pub open spec fn p_newline() -> Lang {
    alt(ch(0x0A), lit(seq![0x0D, 0x0A]))
}

/// The characters of `non-ascii = %x80-D7FF / %xE000-10FFFF`.
pub open spec fn non_ascii(c: u32) -> bool {
    0x80 <= c <= 0xD7FF || 0xE000 <= c <= 0x10FFFF
}

/// `non-eol = %x09 / %x20-7E / non-ascii`.
pub open spec fn p_non_eol() -> Lang {
    class(|c: u32| c == 0x09 || 0x20 <= c <= 0x7E || non_ascii(c))
}

/// `comment = comment-start-symbol *non-eol`, where `comment-start-symbol` is `%x23`, `#`.
pub open spec fn p_comment() -> Lang {
    cat(ch(0x23), star(p_non_eol()))
}

/// `ws-comment-newline = *( wschar / [ comment ] newline )`.
pub open spec fn p_ws_comment_newline() -> Lang {
    star(alt(p_wschar(), cat(opt(p_comment()), p_newline())))
}

// --- Built-in terms -------------------------------------------------------------------------------

/// `ALPHA = %x41-5A / %x61-7A`.
pub open spec fn p_alpha() -> Lang {
    class(|c: u32| 0x41 <= c <= 0x5A || 0x61 <= c <= 0x7A)
}

/// `DIGIT = %x30-39`.
pub open spec fn p_digit() -> Lang {
    class(|c: u32| 0x30 <= c <= 0x39)
}

/// `HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"`, the letters in either case.
pub open spec fn p_hexdig() -> Lang {
    class(|c: u32| 0x30 <= c <= 0x39 || 0x41 <= c <= 0x46 || 0x61 <= c <= 0x66)
}

/// `2DIGIT`.
pub open spec fn p_2digit() -> Lang {
    cat(p_digit(), p_digit())
}

/// `2HEXDIG`.
pub open spec fn p_2hexdig() -> Lang {
    cat(p_hexdig(), p_hexdig())
}

/// `4HEXDIG`.
pub open spec fn p_4hexdig() -> Lang {
    cat(p_2hexdig(), p_2hexdig())
}

/// `8HEXDIG`.
pub open spec fn p_8hexdig() -> Lang {
    cat(p_4hexdig(), p_4hexdig())
}

// --- Basic strings --------------------------------------------------------------------------------

/// `basic-unescaped = wschar / %x21 / %x23-5B / %x5D-7E / non-ascii`.
pub open spec fn p_basic_unescaped() -> Lang {
    alt(
        p_wschar(),
        class(|c: u32| c == 0x21 || 0x23 <= c <= 0x5B || 0x5D <= c <= 0x7E || non_ascii(c)),
    )
}

/// `escape-seq-char = %x22 / %x5C / %x62 / %x65 / %x66 / %x6E / %x72 / %x74 / %x78 2HEXDIG /
/// %x75 4HEXDIG / %x55 8HEXDIG`: `"`, `\`, `b`, `e`, `f`, `n`, `r`, `t`, `xHH`, `uHHHH`, `UHHHHHHHH`.
pub open spec fn p_escape_seq_char() -> Lang {
    alt(
        class(
            |c: u32|
                c == 0x22 || c == 0x5C || c == 0x62 || c == 0x65 || c == 0x66 || c == 0x6E || c == 0x72
                    || c == 0x74,
        ),
        alt(
            cat(ch(0x78), p_2hexdig()),
            alt(cat(ch(0x75), p_4hexdig()), cat(ch(0x55), p_8hexdig())),
        ),
    )
}

/// `escaped = escape escape-seq-char`, where `escape` is `%x5C`, `\`.
pub open spec fn p_escaped() -> Lang {
    cat(ch(0x5C), p_escape_seq_char())
}

/// `basic-char = basic-unescaped / escaped`.
pub open spec fn p_basic_char() -> Lang {
    alt(p_basic_unescaped(), p_escaped())
}

/// `basic-string = quotation-mark *basic-char quotation-mark`, where `quotation-mark` is `%x22`, `"`.
pub open spec fn p_basic_string() -> Lang {
    cat(ch(0x22), cat(star(p_basic_char()), ch(0x22)))
}

// --- Multi-line basic strings ---------------------------------------------------------------------

/// `ml-basic-string-delim = 3quotation-mark`.
pub open spec fn p_ml_basic_string_delim() -> Lang {
    lit(seq![0x22, 0x22, 0x22])
}

/// `mlb-escaped-nl = escape ws newline *( wschar / newline )`.
pub open spec fn p_mlb_escaped_nl() -> Lang {
    cat(ch(0x5C), cat(p_ws(), cat(p_newline(), star(alt(p_wschar(), p_newline())))))
}

/// `mlb-content = basic-char / newline / mlb-escaped-nl`.
pub open spec fn p_mlb_content() -> Lang {
    alt(p_basic_char(), alt(p_newline(), p_mlb_escaped_nl()))
}

/// `mlb-quotes = 1*2quotation-mark`.
pub open spec fn p_mlb_quotes() -> Lang {
    alt(ch(0x22), lit(seq![0x22, 0x22]))
}

/// `ml-basic-body = *mlb-content *( mlb-quotes 1*mlb-content ) [ mlb-quotes ]`.
pub open spec fn p_ml_basic_body() -> Lang {
    cat(
        star(p_mlb_content()),
        cat(star(cat(p_mlb_quotes(), plus(p_mlb_content()))), opt(p_mlb_quotes())),
    )
}

/// `ml-basic-string = ml-basic-string-delim [ newline ] ml-basic-body ml-basic-string-delim`.
pub open spec fn p_ml_basic_string() -> Lang {
    cat(
        p_ml_basic_string_delim(),
        cat(opt(p_newline()), cat(p_ml_basic_body(), p_ml_basic_string_delim())),
    )
}

// --- Literal strings ------------------------------------------------------------------------------

/// `literal-char = %x09 / %x20-26 / %x28-7E / non-ascii`.
pub open spec fn p_literal_char() -> Lang {
    class(|c: u32| c == 0x09 || 0x20 <= c <= 0x26 || 0x28 <= c <= 0x7E || non_ascii(c))
}

/// `literal-string = apostrophe *literal-char apostrophe`, where `apostrophe` is `%x27`, `'`.
pub open spec fn p_literal_string() -> Lang {
    cat(ch(0x27), cat(star(p_literal_char()), ch(0x27)))
}

// --- Multi-line literal strings -------------------------------------------------------------------

/// `ml-literal-string-delim = 3apostrophe`.
pub open spec fn p_ml_literal_string_delim() -> Lang {
    lit(seq![0x27, 0x27, 0x27])
}

/// `mll-content = literal-char / newline`.
pub open spec fn p_mll_content() -> Lang {
    alt(p_literal_char(), p_newline())
}

/// `mll-quotes = 1*2apostrophe`.
pub open spec fn p_mll_quotes() -> Lang {
    alt(ch(0x27), lit(seq![0x27, 0x27]))
}

/// `ml-literal-body = *mll-content *( mll-quotes 1*mll-content ) [ mll-quotes ]`.
pub open spec fn p_ml_literal_body() -> Lang {
    cat(
        star(p_mll_content()),
        cat(star(cat(p_mll_quotes(), plus(p_mll_content()))), opt(p_mll_quotes())),
    )
}

/// `ml-literal-string = ml-literal-string-delim [ newline ] ml-literal-body
/// ml-literal-string-delim`.
pub open spec fn p_ml_literal_string() -> Lang {
    cat(
        p_ml_literal_string_delim(),
        cat(opt(p_newline()), cat(p_ml_literal_body(), p_ml_literal_string_delim())),
    )
}

/// `string = ml-basic-string / basic-string / ml-literal-string / literal-string`.
pub open spec fn p_string() -> Lang {
    alt(p_ml_basic_string(), alt(p_basic_string(), alt(p_ml_literal_string(), p_literal_string())))
}

// --- Keys -----------------------------------------------------------------------------------------

/// `unquoted-key = 1*( ALPHA / DIGIT / %x2D / %x5F )`: letters, digits, `-` and `_`.
pub open spec fn p_unquoted_key() -> Lang {
    plus(alt(p_alpha(), alt(p_digit(), alt(ch(0x2D), ch(0x5F)))))
}

/// `quoted-key = basic-string / literal-string`.
pub open spec fn p_quoted_key() -> Lang {
    alt(p_basic_string(), p_literal_string())
}

/// `simple-key = quoted-key / unquoted-key`.
pub open spec fn p_simple_key() -> Lang {
    alt(p_quoted_key(), p_unquoted_key())
}

/// `dot-sep = ws %x2E ws`, `.`.
pub open spec fn p_dot_sep() -> Lang {
    cat(p_ws(), cat(ch(0x2E), p_ws()))
}

/// `dotted-key = simple-key 1*( dot-sep simple-key )`.
pub open spec fn p_dotted_key() -> Lang {
    cat(p_simple_key(), plus(cat(p_dot_sep(), p_simple_key())))
}

/// `key = simple-key / dotted-key`.
pub open spec fn p_key() -> Lang {
    alt(p_simple_key(), p_dotted_key())
}

/// `keyval-sep = ws %x3D ws`, `=`.
pub open spec fn p_keyval_sep() -> Lang {
    cat(p_ws(), cat(ch(0x3D), p_ws()))
}

// --- Integers -------------------------------------------------------------------------------------

/// `[ minus / plus ]`, where `minus` is `%x2D`, `-`, and `plus` is `%x2B`, `+`.
pub open spec fn p_sign() -> Lang {
    opt(alt(ch(0x2D), ch(0x2B)))
}

/// `*( a / underscore a )`, where `underscore` is `%x5F`, `_`: the rest of a number's digits.
pub open spec fn more_digits(a: Lang) -> Lang {
    star(alt(a, cat(ch(0x5F), a)))
}

/// `digit1-9 = %x31-39`.
pub open spec fn p_digit1_9() -> Lang {
    class(|c: u32| 0x31 <= c <= 0x39)
}

/// `digit0-7 = %x30-37`.
pub open spec fn p_digit0_7() -> Lang {
    class(|c: u32| 0x30 <= c <= 0x37)
}

/// `digit0-1 = %x30-31`.
pub open spec fn p_digit0_1() -> Lang {
    class(|c: u32| 0x30 <= c <= 0x31)
}

/// `unsigned-dec-int = DIGIT / digit1-9 1*( DIGIT / underscore DIGIT )`.
pub open spec fn p_unsigned_dec_int() -> Lang {
    alt(p_digit(), cat(p_digit1_9(), plus(alt(p_digit(), cat(ch(0x5F), p_digit())))))
}

/// `dec-int = [ minus / plus ] unsigned-dec-int`.
pub open spec fn p_dec_int() -> Lang {
    cat(p_sign(), p_unsigned_dec_int())
}

/// `hex-int = hex-prefix HEXDIG *( HEXDIG / underscore HEXDIG )`, where `hex-prefix` is `%x30.78`,
/// `0x`.
pub open spec fn p_hex_int() -> Lang {
    cat(lit(seq![0x30, 0x78]), cat(p_hexdig(), more_digits(p_hexdig())))
}

/// `oct-int = oct-prefix digit0-7 *( digit0-7 / underscore digit0-7 )`, where `oct-prefix` is
/// `%x30.6F`, `0o`.
pub open spec fn p_oct_int() -> Lang {
    cat(lit(seq![0x30, 0x6F]), cat(p_digit0_7(), more_digits(p_digit0_7())))
}

/// `bin-int = bin-prefix digit0-1 *( digit0-1 / underscore digit0-1 )`, where `bin-prefix` is
/// `%x30.62`, `0b`.
pub open spec fn p_bin_int() -> Lang {
    cat(lit(seq![0x30, 0x62]), cat(p_digit0_1(), more_digits(p_digit0_1())))
}

/// `integer = dec-int / hex-int / oct-int / bin-int`.
pub open spec fn p_integer() -> Lang {
    alt(p_dec_int(), alt(p_hex_int(), alt(p_oct_int(), p_bin_int())))
}

// --- Floats ---------------------------------------------------------------------------------------

/// `zero-prefixable-int = DIGIT *( DIGIT / underscore DIGIT )`.
pub open spec fn p_zero_prefixable_int() -> Lang {
    cat(p_digit(), more_digits(p_digit()))
}

/// `frac = decimal-point zero-prefixable-int`, where `decimal-point` is `%x2E`, `.`.
pub open spec fn p_frac() -> Lang {
    cat(ch(0x2E), p_zero_prefixable_int())
}

/// `exp = "e" float-exp-part`, the letter in either case, and `float-exp-part = [ minus / plus ]
/// zero-prefixable-int`.
pub open spec fn p_exp() -> Lang {
    cat(alt(ch(0x65), ch(0x45)), cat(p_sign(), p_zero_prefixable_int()))
}

/// `special-float = [ minus / plus ] ( inf / nan )`, where `inf` is `%x69.6E.66` and `nan` is
/// `%x6E.61.6E`, lowercase only.
pub open spec fn p_special_float() -> Lang {
    cat(p_sign(), alt(lit(seq![0x69, 0x6E, 0x66]), lit(seq![0x6E, 0x61, 0x6E])))
}

/// `float = float-int-part ( exp / frac [ exp ] ) / special-float`, where `float-int-part` is
/// `dec-int`.
pub open spec fn p_float() -> Lang {
    alt(cat(p_dec_int(), alt(p_exp(), cat(p_frac(), opt(p_exp())))), p_special_float())
}

// --- Booleans -------------------------------------------------------------------------------------

/// `true = %x74.72.75.65`, lowercase only.
pub open spec fn p_true() -> Lang {
    lit(seq![0x74, 0x72, 0x75, 0x65])
}

/// `false = %x66.61.6C.73.65`, lowercase only.
pub open spec fn p_false() -> Lang {
    lit(seq![0x66, 0x61, 0x6C, 0x73, 0x65])
}

/// `boolean = true / false`.
pub open spec fn p_boolean() -> Lang {
    alt(p_true(), p_false())
}

// --- Dates and times ------------------------------------------------------------------------------

/// `full-date = date-fullyear "-" date-month "-" date-mday`, where `date-fullyear` is `4DIGIT` and the
/// other two are `2DIGIT`.
pub open spec fn p_full_date() -> Lang {
    cat(
        cat(p_2digit(), p_2digit()),
        cat(ch(0x2D), cat(p_2digit(), cat(ch(0x2D), p_2digit()))),
    )
}

/// `time-delim = "T" / %x20`: `T`, `t` or a space.
pub open spec fn p_time_delim() -> Lang {
    alt(ch(0x54), alt(ch(0x74), ch(0x20)))
}

/// `time-secfrac = "." 1*DIGIT`.
pub open spec fn p_time_secfrac() -> Lang {
    cat(ch(0x2E), plus(p_digit()))
}

/// `partial-time = time-hour ":" time-minute [ ":" time-second [ time-secfrac ] ]`, where `time-hour`,
/// `time-minute` and `time-second` are `2DIGIT`.
pub open spec fn p_partial_time() -> Lang {
    cat(
        p_2digit(),
        cat(
            ch(0x3A),
            cat(p_2digit(), opt(cat(ch(0x3A), cat(p_2digit(), opt(p_time_secfrac()))))),
        ),
    )
}

/// `time-numoffset = ( "+" / "-" ) time-hour ":" time-minute`.
pub open spec fn p_time_numoffset() -> Lang {
    cat(alt(ch(0x2B), ch(0x2D)), cat(p_2digit(), cat(ch(0x3A), p_2digit())))
}

/// `time-offset = "Z" / time-numoffset`: `Z` or `z`, or a number.
pub open spec fn p_time_offset() -> Lang {
    alt(alt(ch(0x5A), ch(0x7A)), p_time_numoffset())
}

/// `full-time = partial-time time-offset`.
pub open spec fn p_full_time() -> Lang {
    cat(p_partial_time(), p_time_offset())
}

/// `offset-date-time = full-date time-delim full-time`.
pub open spec fn p_offset_date_time() -> Lang {
    cat(p_full_date(), cat(p_time_delim(), p_full_time()))
}

/// `local-date-time = full-date time-delim partial-time`.
pub open spec fn p_local_date_time() -> Lang {
    cat(p_full_date(), cat(p_time_delim(), p_partial_time()))
}

/// `date-time = offset-date-time / local-date-time / local-date / local-time`, where `local-date` is
/// `full-date` and `local-time` is `partial-time`.
pub open spec fn p_date_time() -> Lang {
    alt(p_offset_date_time(), alt(p_local_date_time(), alt(p_full_date(), p_partial_time())))
}

// --- Arrays, inline tables and values -------------------------------------------------------------

/// `keyval = key keyval-sep val`, with the inner `val` as a parameter.
pub open spec fn keyval_with(val: Lang) -> Lang {
    cat(p_key(), cat(p_keyval_sep(), val))
}

/// `array-values` with at most `n` values, and the inner `val` as a parameter:
///
/// `ws-comment-newline val ws-comment-newline array-sep array-values /
/// ws-comment-newline val ws-comment-newline [ array-sep ]`, where `array-sep` is `%x2C`, `,`.
pub open spec fn array_values_at(val: Lang, n: nat) -> Lang
    decreases n,
{
    if n == 0 {
        |s: Seq<u32>| false
    } else {
        let array_values = array_values_at(val, (n - 1) as nat);
        let wcn = p_ws_comment_newline();
        alt(
            cat(wcn, cat(val, cat(wcn, cat(ch(0x2C), array_values)))),
            cat(wcn, cat(val, cat(wcn, opt(ch(0x2C))))),
        )
    }
}

/// `array-values`, with any number of values.
pub open spec fn array_values_with(val: Lang) -> Lang {
    |s: Seq<u32>| exists|n: nat| #[trigger] array_values_at(val, n)(s)
}

/// `array = array-open [ array-values ] ws-comment-newline array-close`, where `array-open` is `%x5B`,
/// `[`, and `array-close` is `%x5D`, `]`.
pub open spec fn array_with(val: Lang) -> Lang {
    cat(ch(0x5B), cat(opt(array_values_with(val)), cat(p_ws_comment_newline(), ch(0x5D))))
}

/// `inline-table-keyvals` with at most `n` pairs, and the inner `val` as a parameter:
///
/// `ws-comment-newline keyval ws-comment-newline inline-table-sep inline-table-keyvals /
/// ws-comment-newline keyval ws-comment-newline [ inline-table-sep ]`, where `inline-table-sep` is
/// `%x2C`, `,`.
pub open spec fn inline_table_keyvals_at(val: Lang, n: nat) -> Lang
    decreases n,
{
    if n == 0 {
        |s: Seq<u32>| false
    } else {
        let inline_table_keyvals = inline_table_keyvals_at(val, (n - 1) as nat);
        let wcn = p_ws_comment_newline();
        alt(
            cat(wcn, cat(keyval_with(val), cat(wcn, cat(ch(0x2C), inline_table_keyvals)))),
            cat(wcn, cat(keyval_with(val), cat(wcn, opt(ch(0x2C))))),
        )
    }
}

/// `inline-table-keyvals`, with any number of pairs.
pub open spec fn inline_table_keyvals_with(val: Lang) -> Lang {
    |s: Seq<u32>| exists|n: nat| #[trigger] inline_table_keyvals_at(val, n)(s)
}

/// `inline-table = inline-table-open [ inline-table-keyvals ] ws-comment-newline inline-table-close`,
/// where `inline-table-open` is `%x7B`, `{`, and `inline-table-close` is `%x7D`, `}`.
pub open spec fn inline_table_with(val: Lang) -> Lang {
    cat(ch(0x7B), cat(opt(inline_table_keyvals_with(val)), cat(p_ws_comment_newline(), ch(0x7D))))
}

/// `val = string / boolean / array / inline-table / date-time / float / integer`, with the inner `val`
/// as a parameter.
pub open spec fn val_with(val: Lang) -> Lang {
    alt(
        p_string(),
        alt(
            p_boolean(),
            alt(
                array_with(val),
                alt(inline_table_with(val), alt(p_date_time(), alt(p_float(), p_integer()))),
            ),
        ),
    )
}

/// The values nested at most `d` deep: none at depth 0, and `val` with `val_at(d)` for its inner `val`
/// at depth `d + 1`.
pub open spec fn val_at(d: nat) -> Lang
    decreases d,
{
    if d == 0 {
        |s: Seq<u32>| false
    } else {
        val_with(val_at((d - 1) as nat))
    }
}

/// `val`, nested to any depth.
pub open spec fn p_val() -> Lang {
    |s: Seq<u32>| exists|d: nat| #[trigger] val_at(d)(s)
}

/// `keyval = key keyval-sep val`.
pub open spec fn p_keyval() -> Lang {
    keyval_with(p_val())
}

// --- Tables and the document ----------------------------------------------------------------------

/// `std-table = std-table-open key std-table-close`, where `std-table-open` is `%x5B ws`, `[`, and
/// `std-table-close` is `ws %x5D`, `]`.
pub open spec fn p_std_table() -> Lang {
    cat(cat(ch(0x5B), p_ws()), cat(p_key(), cat(p_ws(), ch(0x5D))))
}

/// `array-table = array-table-open key array-table-close`, where `array-table-open` is `%x5B.5B ws`,
/// `[[`, and `array-table-close` is `ws %x5D.5D`, `]]`.
pub open spec fn p_array_table() -> Lang {
    cat(cat(lit(seq![0x5B, 0x5B]), p_ws()), cat(p_key(), cat(p_ws(), lit(seq![0x5D, 0x5D]))))
}

/// `table = std-table / array-table`.
pub open spec fn p_table() -> Lang {
    alt(p_std_table(), p_array_table())
}

/// `expression = ws [ comment ] / ws keyval ws [ comment ] / ws table ws [ comment ]`.
pub open spec fn p_expression() -> Lang {
    alt(
        cat(p_ws(), opt(p_comment())),
        alt(
            cat(p_ws(), cat(p_keyval(), cat(p_ws(), opt(p_comment())))),
            cat(p_ws(), cat(p_table(), cat(p_ws(), opt(p_comment())))),
        ),
    )
}

/// `toml = expression *( newline expression )`.
pub open spec fn p_toml() -> Lang {
    cat(p_expression(), star(cat(p_newline(), p_expression())))
}

} // verus!
