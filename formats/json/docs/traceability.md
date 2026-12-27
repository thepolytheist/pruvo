# JSON traceability

Each rule of RFC 8259 and RFC 7493 in scope, the spec function that encodes it and its rule ID.
Update this file in the same PR as any change to the spec. The modules are those of
`formats/json/spec/src/`. The proofs about them are in `interp/value.rs`, and the worked
examples in `interp/examples.rs`.

The parser (`formats/json/parser/`) is proven to give the outcome of `outcome::spec_result`, so it
implements every row with a `JSON-` or `LIMIT-` rule ID, and its `strict::strict` to give
`strict::strict_violation`, the `IJSON-` rows. `parser/tests/parse.rs` and `parser/tests/strict.rs`
have a test named after each ID, `parser/tests/suite.rs` runs JSONTestSuite, and
`fuzz/run.py` compares the parser and the strict profile with independent ones.

| Source | Rule | Spec function | Rule ID |
|---|---|---|---|
| RFC 8259 §2 | `ws` | `syntax`: `p_ws` | `JSON-TEXT` |
| RFC 8259 §2 | the six structural characters | `syntax`: `p_begin_array`, `p_begin_object`, `p_end_array`, `p_end_object`, `p_name_separator`, `p_value_separator` | `JSON-TEXT` |
| RFC 8259 §2 | `JSON-text` | `syntax`: `p_json_text` | `JSON-TEXT` |
| RFC 8259 §3 | `false`, `null`, `true` | `syntax`: `p_false`, `p_null`, `p_true` | `JSON-TEXT` |
| RFC 8259 §3 | `value` | `syntax`: `value_with`, `value_at`, `p_value` | `JSON-TEXT` |
| RFC 8259 §4 | `object`, `member` | `syntax`: `object_with`, `member_with` | `JSON-TEXT` |
| RFC 8259 §5 | `array` | `syntax`: `array_with` | `JSON-TEXT` |
| RFC 8259 §6; RFC 5234 B.1 | `number`, `int`, `frac`, `exp`, `digit1-9`, `DIGIT` | `syntax`: `p_number`, `p_int`, `p_frac`, `p_exp`, `p_digit1_9`, `p_digit` | `JSON-TEXT` |
| RFC 8259 §7; RFC 5234 B.1 | `string`, `char`, `unescaped`, `HEXDIG` | `syntax`: `p_string`, `p_char`, `p_unescaped`, `p_hexdig` | `JSON-TEXT` |
| RFC 8259 §8.1; Unicode §3.9, Table 3-7 | The text is UTF-8 | `pruvo_core::utf8::utf8_decode` | `JSON-ILLEGAL-BYTE-SEQUENCE` |
| RFC 8259 §8.1 | A leading byte order mark | `outcome::spec_result` | `JSON-BYTE-ORDER-MARK` |
| RFC 8259 §3 to §5 | What a text stands for | `value::text_of`, `values_text`, `members_text`, `member_text`, `json_text_of` | n/a |
| RFC 8259 §6 | A number's exact value | `value::decimal` | n/a |
| RFC 8259 §7, §8.2 | Escapes, surrogate pairs, lone surrogates | `value::decoded`, `string_text` | n/a |
| RFC 8259 §9 | A limit on nesting | `value::depth`, `outcome::spec_result` | `LIMIT-NESTING-DEPTH` |
| RFC 7493 §2.1 | No surrogates in names and strings | `strict::strings_free_of`, `surrogate` | `IJSON-NO-SURROGATES` |
| RFC 7493 §2.1; Unicode §23.7 | No noncharacters in names and strings | `strict::strings_free_of`, `noncharacter` | `IJSON-NO-NONCHARACTERS` |
| RFC 7493 §2.3 | Names in an object are unique | `strict::unique_names`, `distinct_names` | `IJSON-UNIQUE-NAMES` |

Left out: §8.3's advice on comparing names and §10 on generators, which set no rule for a parser,
and RFC 7493 §2.2 on numbers, a SHOULD NOT for senders.
