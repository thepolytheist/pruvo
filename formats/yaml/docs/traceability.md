# YAML traceability

Each production of YAML 1.2.2 (`spec.md`, `[1]` to `[211]`) and each rule that only its text states, the spec
function that encodes it and its rule ID. Update this file in the same PR as any change to the spec. The
modules are those of `formats/yaml/spec/src/`. The proofs about them are in `interp/recursion.rs`, and the worked
examples in `interp/examples.rs`. The parser, `pruvo-yaml`, is proven to give `outcome::spec_result` for every
input.

A production's function is named after it: `p_<name>`, `is_<name>` for one character, `<name>_with` if it takes the
production nested in it as a parameter. [4] to [21] and [41] each name one character, and are written where they
are used, as `ch('-')`. [42] to [58] are the lines of `chars::short_escape`.

| Source | Productions | Spec functions | Rule ID |
|---|---|---|---|
| §5.1 to §5.5 | [1] to [34] | `chars`: `is_c_printable`, `is_nb_json`, `is_c_byte_order_mark`, `is_c_indicator`, `is_c_flow_indicator`, `is_b_line_feed`, `is_b_carriage_return`, `is_b_char`, `is_nb_char`, `p_b_break`, `p_b_as_line_feed`, `p_b_non_content`, `is_s_space`, `is_s_tab`, `is_s_white`, `is_ns_char` | `YAML-STREAM` |
| §5.6 | [35] to [40] | `chars`: `is_ns_dec_digit`, `is_ns_hex_digit`, `is_ns_ascii_letter`, `is_ns_word_char`, `p_ns_uri_char`, `p_ns_tag_char` | `YAML-STREAM` |
| §5.7 | [41] to [62] | `chars`: `short_escape`, `p_ns_esc_8_bit`, `p_ns_esc_16_bit`, `p_ns_esc_32_bit`, `p_c_ns_esc_char` | `YAML-STREAM` |
| §6.1 to §6.5 | [63] to [74] | `structures`: `p_s_indent`, `p_s_indent_less_than`, `p_s_indent_less_or_equal`, `p_s_separate_in_line`, `p_s_line_prefix`, `p_s_block_line_prefix`, `p_s_flow_line_prefix`, `p_l_empty`, `p_b_l_trimmed`, `p_b_as_space`, `p_b_l_folded`, `p_s_flow_folded` | `YAML-STREAM` |
| §6.6, §6.7 | [75] to [81] | `structures`: `p_c_nb_comment_text`, `p_b_comment`, `p_s_b_comment`, `p_l_comment`, `p_s_l_comments`, `p_s_separate`, `p_s_separate_lines` | `YAML-STREAM` |
| §6.8 | [82] to [95] | `structures`: `p_l_directive`, `p_ns_reserved_directive`, `p_ns_directive_name`, `p_ns_directive_parameter`, `p_ns_yaml_directive`, `p_ns_yaml_version`, `p_ns_tag_directive`, `p_c_tag_handle`, `p_c_primary_tag_handle`, `p_c_secondary_tag_handle`, `p_c_named_tag_handle`, `p_ns_tag_prefix`, `p_c_ns_local_tag_prefix`, `p_ns_global_tag_prefix` | `YAML-STREAM` |
| §6.9 | [96] to [103] | `structures`: `p_c_ns_properties`, `p_c_ns_tag_property`, `p_c_verbatim_tag`, `p_c_ns_shorthand_tag`, `p_c_non_specific_tag`, `p_c_ns_anchor_property`, `is_ns_anchor_char`, `p_ns_anchor_name` | `YAML-STREAM` |
| §7.1, §7.2 | [104] to [106] | `flow`: `p_c_ns_alias_node`, `p_e_scalar`, `p_e_node` | `YAML-STREAM` |
| §7.3.1 | [107] to [116] | `flow`: `p_nb_double_char`, `p_ns_double_char`, `p_c_double_quoted`, `p_nb_double_text`, `p_nb_double_one_line`, `p_s_double_escaped`, `p_s_double_break`, `p_nb_ns_double_in_line`, `s_double_next_line_with`, `p_s_double_next_line`, `p_nb_double_multi_line` | `YAML-STREAM` |
| §7.3.2 | [117] to [125] | `flow`: `p_c_quoted_quote`, `p_nb_single_char`, `p_ns_single_char`, `p_c_single_quoted`, `p_nb_single_text`, `p_nb_single_one_line`, `p_nb_ns_single_in_line`, `s_single_next_line_with`, `p_s_single_next_line`, `p_nb_single_multi_line` | `YAML-STREAM` |
| §7.3.3 | [126] to [135] | `flow`: `p_ns_plain_first`, `is_ns_plain_safe`, `is_ns_plain_safe_out`, `is_ns_plain_safe_in`, `p_ns_plain_char`, `p_ns_plain`, `p_nb_ns_plain_in_line`, `p_ns_plain_one_line`, `p_s_ns_plain_next_line`, `p_ns_plain_multi_line` | `YAML-STREAM` |
| §7.4 | [136] to [155] | `flow`: `in_flow_with`, `c_flow_sequence_with`, `flow_entries_with`, `ns_s_flow_seq_entries_with`, `ns_flow_seq_entry_with`, `c_flow_mapping_with`, `ns_s_flow_map_entries_with`, `ns_flow_map_entry_with`, `ns_flow_map_explicit_entry_with`, `ns_flow_map_implicit_entry_with`, `ns_flow_map_yaml_key_entry_with`, `c_ns_flow_map_empty_key_entry_with`, `c_ns_flow_map_separate_value_with`, `c_ns_flow_map_json_key_entry_with`, `c_ns_flow_map_adjacent_value_with`, `ns_flow_pair_with`, `ns_flow_pair_entry_with`, `ns_flow_pair_yaml_key_entry_with`, `c_ns_flow_pair_json_key_entry_with`, `p_ns_s_implicit_yaml_key`, `c_s_implicit_json_key_with` | `YAML-STREAM` |
| §7.5 | [156] to [161] | `flow`: `p_ns_flow_yaml_content`, `c_flow_json_content_with`, `p_c_flow_json_content`, `ns_flow_content_with`, `p_ns_flow_yaml_node`, `c_flow_json_node_with`, `ns_flow_node_with`, `p_ns_flow_node` | `YAML-STREAM` |
| §8.1.1 | [162] to [169] | `block`: `p_c_b_block_header`, `p_c_indentation_indicator`, `p_c_chomping_indicator`, `p_b_chomped_last`, `p_l_chomped_empty`, `p_l_strip_empty`, `p_l_keep_empty`, `p_l_trail_comments` | `YAML-STREAM` |
| §8.1.2 | [170] to [173] | `block`: `p_c_l_literal`, `p_l_nb_literal_text`, `p_b_nb_literal_next`, `p_l_literal_content` | `YAML-STREAM` |
| §8.1.3 | [174] to [182] | `block`: `p_c_l_folded`, `p_s_nb_folded_text`, `p_l_nb_folded_lines`, `p_s_nb_spaced_text`, `p_b_l_spaced`, `p_l_nb_spaced_lines`, `p_l_nb_same_lines`, `p_l_nb_diff_lines`, `p_l_folded_content` | `YAML-STREAM` |
| §8.2.1 | [183] to [186] | `block`: `l_block_sequence_with`, `c_l_block_seq_entry_with`, `s_l_block_indented_with`, `p_s_l_block_indented`, `ns_l_compact_sequence_with` | `YAML-STREAM` |
| §8.2.2 | [187] to [195] | `block`: `l_block_mapping_with`, `ns_l_block_map_entry_with`, `c_l_block_map_explicit_entry_with`, `c_l_block_map_explicit_key_with`, `l_block_map_explicit_value_with`, `ns_l_block_map_implicit_entry_with`, `p_ns_s_block_map_implicit_key`, `c_l_block_map_implicit_value_with`, `ns_l_compact_mapping_with` | `YAML-STREAM` |
| §8.2.3 | [196] to [201] | `block`: `s_l_block_node_with`, `p_s_l_block_node`, `p_s_l_flow_in_block`, `s_l_block_in_block_with`, `p_s_l_block_scalar`, `s_l_block_collection_with`, `seq_space_with` | `YAML-STREAM` |
| §9.1 | [202] to [209] | `stream`: `p_l_document_prefix`, `p_c_directives_end`, `p_c_document_end`, `p_l_document_suffix`, `p_c_forbidden`, `p_l_bare_document`, `p_l_explicit_document`, `p_l_directive_document` | `YAML-STREAM` |
| §9.2 | [210] to [211] | `stream`: `p_l_any_document`, `p_l_yaml_stream` | `YAML-STREAM` |

| Source | Rule | Spec function | Rule ID |
|---|---|---|---|
| §5.2 | The encodings, and how they are told apart | `encoding`: `decode`, `detect`, `utf16_first`, `utf32_first`; `pruvo_core::utf8::utf8_decode` | `YAML-ILLEGAL-BYTE-SEQUENCE` |
| §4.1; [ledger 0004](../ledger/0004.md) | `<start-of-line>` | `chars`: `starts_line`, `start_of_line` | `YAML-STREAM` |
| §8.1.1.1; ledgers [0001](../ledger/0001.md), [0006](../ledger/0006.md) | The content indentation level | `block`: `detected_indent`, `content_indent`, `block_scalar`, `block_scalar_rest` | `YAML-STREAM` |
| Comment in [154] and [155] | A key on one line has at most 1024 characters | `flow::at_most_1024` | `YAML-STREAM` |
| Comment in [207] | A document stops at `---` or `...` | `stream::p_l_bare_document` | `YAML-STREAM` |
| [Record 0001](0001-scope.md), section 3; ledgers [0007](../ledger/0007.md), [0008](../ledger/0008.md) | The lookaheads that leave one reading | Each function whose comment says "Added" | `YAML-STREAM` |
| §3.2.2 | What a text writes | `stream::writes`; `tree`, whose functions make a node of what its parts emit | n/a |
| §5.7 | An escape is a Unicode scalar value, with surrogates in pairs | `compose::escapes_ok`; `tree::joined`; `encoding::scalar_value` | `YAML-ESCAPE` |
| §6.8.1, §6.8.2 | Repeated directives, and the version | `compose`: `directives_ok`, `directives_clash` | `YAML-DIRECTIVE` |
| §6.8.2, §6.9.1 | Tag handles, shorthands and verbatim tags | `compose`: `resolve_tag`, `tag_prefix`, `uri_bytes`, `is_tag`, `resolve` | `YAML-TAG` |
| §7.1 | An alias has an anchor before it | `compose`: `aliases_ok`, `anchors_after` | `YAML-ALIAS` |
| [Record 0001](0001-scope.md), section 4 | A limit on nesting | `compose::depth`, `outcome::spec_result` | `LIMIT-NESTING-DEPTH` |

The rules on values, the second milestone. The loader, `load::load`, is proven to follow them ([record
0005](0005-values-theorems.md)).

| Source | Rule | Spec function | Rule ID |
|---|---|---|---|
| §10.3.2, the table | Which plain scalars are null, booleans, integers and floats | `value`: `core_null`, `core_true`, `core_false`, `core_int_10`, `core_int_8`, `core_int_16`, `core_float_number`, `core_infinity`, `core_nan`, `plain_value` | n/a |
| §3.3.2, §10.1.2 | `!`, and nodes without a tag | `value`: `scalar_value_of`, `collection_tag` | n/a |
| §3.3.3, §10.1.1, §10.2.1; [ledger 0035](../ledger/0035.md) | A tag of the Core schema is on a node of its kind and a text that it allows. Others are kept | `value`: `is_core_tag`, `scalar_value_of`, `collection_tag`; `load::tags_fit` | `YAML-TAG-CONTENT` |
| §10.2.1.3, §10.2.1.4 | The number that a text stands for, and the canonical forms | `value`: `int_value`, `mantissa`, `power_of_ten`, `same_scaled`, `same_float` | n/a |
| §3.2.1.3 | Equality, and unique keys | `value`: `same_value`, `distinct_keys`, `unique_keys` | `YAML-DUPLICATE-KEY` |
| §3.2.2.2, §7.1 | What an alias copies | `load`: `latest`, `load_node`, `load_document` | n/a |
| [Record 0004](0004-values-scope.md), section 4; [ledger 0034](../ledger/0034.md) | An alias is not inside the node that it names | `load::load_node` | `YAML-CYCLE` |
| [Record 0004](0004-values-scope.md), section 4 | A limit on nesting, for values | `value::nesting`, `load::load_documents` | `LIMIT-NESTING-DEPTH` |
| [Record 0004](0004-values-scope.md), section 4 | A limit on what aliases copy | `value::size`, `load::copied_in` | `LIMIT-EXPANSION` |
| [Record 0004](0004-values-scope.md), section 5 | A limit on the digits of integers in keys | `value::key_digits_ok` | `LIMIT-INTEGER-DIGITS` |

Left out: the Failsafe and JSON schemas (§10.1, §10.2), but for the tags and forms that the Core schema takes from
them.
