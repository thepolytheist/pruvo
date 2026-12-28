# TOML traceability

Each rule of TOML 1.1.0 (`toml.abnf` and the sections of `toml.md`), the spec function that encodes it
and its rule ID. Update this file in the same PR as any change to the spec. The modules are those of
`formats/toml/spec/src/`. The proofs about them are in `interp/document.rs` and `interp/table.rs`, and the
worked examples in `interp/examples.rs`. The parser, `pruvo-toml`, is proven to give
`outcome::spec_result` for every input.

| Source | Rule | Spec function | Rule ID |
|---|---|---|---|
| `toml.abnf` | `toml`, `expression` | `syntax`: `p_toml`, `p_expression` | `TOML-TEXT` |
| `toml.abnf` | `ws`, `wschar`, `newline`, `comment`, `non-ascii`, `non-eol`, `ws-comment-newline` | `syntax`: `p_ws`, `p_wschar`, `p_newline`, `p_comment`, `non_ascii`, `p_non_eol`, `p_ws_comment_newline` | `TOML-TEXT` |
| `toml.abnf` | `keyval`, `key`, `simple-key`, `unquoted-key`, `quoted-key`, `dotted-key`, `dot-sep`, `keyval-sep` | `syntax`: `keyval_with`, `p_keyval`, `p_key`, `p_simple_key`, `p_unquoted_key`, `p_quoted_key`, `p_dotted_key`, `p_dot_sep`, `p_keyval_sep` | `TOML-TEXT` |
| `toml.abnf` | `string`, `basic-string`, `basic-char`, `basic-unescaped`, `escaped`, `escape-seq-char` | `syntax`: `p_string`, `p_basic_string`, `p_basic_char`, `p_basic_unescaped`, `p_escaped`, `p_escape_seq_char` | `TOML-TEXT` |
| `toml.abnf` | `ml-basic-string`, `ml-basic-body`, `mlb-content`, `mlb-quotes`, `mlb-escaped-nl` | `syntax`: `p_ml_basic_string`, `p_ml_basic_string_delim`, `p_ml_basic_body`, `p_mlb_content`, `p_mlb_quotes`, `p_mlb_escaped_nl` | `TOML-TEXT` |
| `toml.abnf` | `literal-string`, `literal-char`, `ml-literal-string`, `ml-literal-body`, `mll-content`, `mll-quotes` | `syntax`: `p_literal_string`, `p_literal_char`, `p_ml_literal_string`, `p_ml_literal_string_delim`, `p_ml_literal_body`, `p_mll_content`, `p_mll_quotes` | `TOML-TEXT` |
| `toml.abnf` | `integer`, `dec-int`, `unsigned-dec-int`, `hex-int`, `oct-int`, `bin-int` and their digits | `syntax`: `p_integer`, `p_dec_int`, `p_unsigned_dec_int`, `p_hex_int`, `p_oct_int`, `p_bin_int`, `p_sign`, `more_digits`, `p_digit1_9`, `p_digit0_7`, `p_digit0_1` | `TOML-TEXT` |
| `toml.abnf` | `float`, `frac`, `zero-prefixable-int`, `exp`, `special-float` | `syntax`: `p_float`, `p_frac`, `p_zero_prefixable_int`, `p_exp`, `p_special_float` | `TOML-TEXT` |
| `toml.abnf` | `boolean`, `true`, `false` | `syntax`: `p_boolean`, `p_true`, `p_false` | `TOML-TEXT` |
| `toml.abnf` | `date-time` and its parts | `syntax`: `p_date_time`, `p_offset_date_time`, `p_local_date_time`, `p_full_date`, `p_time_delim`, `p_partial_time`, `p_time_secfrac`, `p_full_time`, `p_time_offset`, `p_time_numoffset` | `TOML-TEXT` |
| `toml.abnf` | `val`, `array`, `array-values`, `inline-table`, `inline-table-keyvals` | `syntax`: `val_with`, `val_at`, `p_val`, `array_with`, `array_values_at`, `array_values_with`, `inline_table_with`, `inline_table_keyvals_at`, `inline_table_keyvals_with` | `TOML-TEXT` |
| `toml.abnf` | `table`, `std-table`, `array-table` | `syntax`: `p_table`, `p_std_table`, `p_array_table` | `TOML-TEXT` |
| `toml.abnf` | `ALPHA`, `DIGIT`, `HEXDIG` and their repetitions | `syntax`: `p_alpha`, `p_digit`, `p_hexdig`, `p_2digit`, `p_2hexdig`, `p_4hexdig`, `p_8hexdig` | `TOML-TEXT` |
| "Preliminaries"; Unicode §3.9, Table 3-7 | The text is UTF-8 | `pruvo_core::utf8::utf8_decode` | `TOML-ILLEGAL-BYTE-SEQUENCE` |
| `toml.abnf`; [ledger 0002](../ledger/0002.md) | A leading byte order mark | `outcome::spec_result` | `TOML-BYTE-ORDER-MARK` |
| "String" | Escapes, trimming, line ends | `scalar`: `string`, `unescaped`, `without_first_newline`, `short_escape`, `escape_digits` | n/a |
| "String" | Escape codes are Unicode scalar values | `outcome`: `escapes_ok`, `scalar_value` | `TOML-ESCAPE` |
| "Integer" | An integer's exact value | `scalar::integer`, `digits` | n/a |
| "Float" | A float's exact value | `scalar::float` | n/a |
| "Offset Date-Time" to "Local Time" | A date-time's parts | `scalar`: `date_time`, `date`, `time`, `offset` | n/a |
| RFC 3339 §5.6, §5.7 and appendix C; [ledger 0003](../ledger/0003.md) | The date, time and offset exist | `outcome::date_times_ok`; `scalar`: `date_time_exists`, `date_exists`, `time_exists`, `offset_exists`, `days_in_month`, `leap_year` | `TOML-DATE-TIME` |
| "Keys", "Array", "Inline Table" | What a text writes | `document`: `document_text`, `expression_text`, `keyval_text`, `key_text`, `simple_key_text`, `val_text`, `vals_text`, `keyvals_text`; `scalar::scalar_text` | n/a |
| "Keys", "Table", "Inline Table"; [ledger 0001](../ledger/0001.md) | Which keys may follow which | `table`: `add_key`, `add_key_at`, `add_keyvals`, `val_value` | `TOML-KEY` |
| "Table", "Array of Tables" | Which headers may follow which | `table::header` | `TOML-TABLE` |
| "Key/Value Pair" to "Array of Tables" | The document's value | `table`: `document_value`, `read`, `table_value` | n/a |
| [Record 0001](0001-scope.md), section 2 | A limit on nesting | `table::depth`, `outcome::spec_result` | `LIMIT-NESTING-DEPTH` |

Left out: "Filename Extension" and "MIME Type", which set no rule for a parser.
