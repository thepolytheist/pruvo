# Traceability matrix

Maps each W3C section and production or constraint to the spec function that encodes it,
its rule ID, the proven checker, and the tests that exercise it (plan §4, step 8). Update
this file in the same PR as any spec change.

| W3C section | Production / constraint | Spec function | Rule ID | Checker (`interp`) | Tests |
|---|---|---|---|---|---|
| XML 1.0 5e §2.1 | [1] `document` | `document::p_document` | n/a | `interp::document::is_document` | `spec/tests/element_full.rs`; `oracle/spike/content_diff.py` |
| XML 1.0 5e §2.2 | [2] `Char` | `chars::p_char` | n/a | `is_char` | `spec/tests/chars.rs` |
| XML 1.0 5e §2.3 | [3] `S` | `common::p_s` | n/a | `interp::common::is_s` | `spec/tests/syntax.rs` |
| XML 1.0 5e §2.3 | [4] `NameStartChar` | `names::p_name_start_char` | n/a | `is_name_start_char` | `spec/tests/names.rs`; `oracle/spike/name_diff.py` |
| XML 1.0 5e §2.3 | [4a] `NameChar` | `names::p_name_char` | n/a | `is_name_char` | `spec/tests/names.rs`; `oracle/spike/name_diff.py` |
| XML 1.0 5e §2.3 | [5] `Name` | `names::p_name`; combinator form `p_name_grammar` (proven equal: `lemma_name_grammar`) | n/a | `is_name` | `spec/tests/names.rs`; `oracle/spike/name_diff.py` |
| XML 1.0 5e §2.3 | [6] `Names` | `names::p_names` | n/a | `interp::names::is_names` | `spec/tests/attlist.rs` |
| XML 1.0 5e §2.3 | [7] `Nmtoken` | `common::p_nmtoken` | n/a | `interp::common::is_nmtoken` | `spec/tests/syntax.rs` |
| XML 1.0 5e §2.3 | [8] `Nmtokens` | `common::p_nmtokens` | n/a | `interp::common::is_nmtokens` | `spec/tests/attlist.rs` |
| XML 1.0 5e §2.3 | [9] `EntityValue` | `common::p_entity_value` | n/a | `interp::common::is_entity_value` | `spec/tests/values.rs`; `oracle/spike/value_diff.py` |
| XML 1.0 5e §2.3 | [10] `AttValue` | `common::p_att_value` | n/a | `interp::common::is_att_value` | `spec/tests/values.rs`; `oracle/spike/value_diff.py` |
| XML 1.0 5e §2.3 | [11] `SystemLiteral` | `common::p_system_literal` | n/a | `interp::common::is_system_literal` | `spec/tests/syntax.rs` |
| XML 1.0 5e §2.3 | [12] `PubidLiteral` | `common::p_pubid_literal` | n/a | `interp::common::is_pubid_literal` | `spec/tests/syntax.rs` |
| XML 1.0 5e §2.3 | [13] `PubidChar` | `common::p_pubid_char` | n/a | `interp::common::is_pubid_char` | `spec/tests/syntax.rs` |
| XML 1.0 5e §2.4 | [14] `CharData` | `chardata::p_char_data` | n/a | `interp::chardata::is_char_data` | `spec/tests/syntax.rs` |
| XML 1.0 5e §2.5 | [15] `Comment` | `comment::p_comment` | n/a | `interp::comment::is_comment` | `spec/tests/syntax.rs`; `oracle/spike/syntax_diff.py` |
| XML 1.0 5e §2.6 | [16] `PI` | `pi::p_pi` | n/a | `interp::pi::is_pi` | `spec/tests/pi.rs`; `oracle/spike/pi_diff.py` |
| XML 1.0 5e §2.6 | [17] `PITarget` | `pi::p_pi_target` | n/a | `interp::pi::is_pi_target` | `spec/tests/pi.rs`; `oracle/spike/pi_diff.py` |
| XML 1.0 5e §2.7 | [18] `CDSect` | `cdata::p_cd_sect` | n/a | `interp::cdata::is_cd_sect` | `spec/tests/syntax.rs`; `oracle/spike/syntax_diff.py` |
| XML 1.0 5e §2.7 | [19] `CDStart` | `cdata::p_cd_start` | n/a | `interp::cdata::is_cd_start` | `spec/tests/syntax.rs` |
| XML 1.0 5e §2.7 | [20] `CData` | `cdata::p_cdata` | n/a | `interp::cdata::is_cdata` | `spec/tests/syntax.rs` |
| XML 1.0 5e §2.7 | [21] `CDEnd` | `cdata::p_cd_end` | n/a | `interp::cdata::is_cd_end` | `spec/tests/syntax.rs` |
| XML 1.0 5e §2.8 | [23] `XMLDecl` | `prolog::p_xml_decl` | n/a | `interp::xml_decl::is_xml_decl` | `spec/tests/xml_decl.rs`; `oracle/spike/xml_decl_diff.py` |
| XML 1.0 5e §2.8 | [24] `VersionInfo` | `prolog::p_version_info` | n/a | `interp::xml_decl::is_version_info` | `spec/tests/xml_decl.rs` |
| XML 1.0 5e §2.8 | [25] `Eq` | `prolog::p_eq` | n/a | `interp::xml_decl::is_eq` | `spec/tests/xml_decl.rs` |
| XML 1.0 5e §2.8 | [26] `VersionNum` | `prolog::p_version_num`; combinator form `p_version_num_grammar` (proven equal) | n/a | `interp::prolog::is_version_num` | `spec/tests/prolog.rs` |
| XML 1.0 5e §2.8 | [27] `Misc` | `prolog::p_misc` | n/a | `interp::xml_decl::is_misc` | `spec/tests/xml_decl.rs` |
| XML 1.0 5e §2.9 | [32] `SDDecl` | `prolog::p_sd_decl` | n/a | `interp::xml_decl::is_sd_decl` | `spec/tests/xml_decl.rs` |
| XML 1.0 5e §2.8 | [22] `prolog` | `prolog::p_prolog` | n/a | `interp::prolog::is_prolog` | `spec/tests/dtd.rs`; `oracle/spike/dtd_diff.py` |
| XML 1.0 5e §2.8 | [28] `doctypedecl` | `dtd::p_doctypedecl` | n/a | `interp::dtd::is_doctypedecl` | `spec/tests/dtd.rs`; `oracle/spike/dtd_diff.py` |
| XML 1.0 5e §2.8 | [28a] `DeclSep` | `dtd::p_decl_sep` | n/a | `interp::dtd::is_decl_sep` | `spec/tests/dtd.rs`; `oracle/spike/dtd_diff.py` |
| XML 1.0 5e §2.8 | [28b] `intSubset` | `dtd::p_int_subset`; verdict `spec_int_subset_result` | `P-28B-INTSUBSET` | `interp::dtd::is_int_subset`, `check_int_subset` | `spec/tests/dtd.rs`; `oracle/spike/dtd_diff.py` |
| XML 1.0 5e §2.8 | [29] `markupdecl` | `dtd::p_markupdecl` | n/a | `interp::dtd::is_markupdecl` | `spec/tests/dtd.rs`; `oracle/spike/dtd_diff.py` |
| XML 1.0 5e §2.8 | [30] `extSubset`, [31] `extSubsetDecl` | out of scope for v1 (external DTD) | | | |
| XML 1.0 5e §2.8 | WFC: PEs in Internal Subset | `dtd::wfc_pes_in_internal_subset`, `spec_int_subset_result` | `WFC-PES-IN-INTERNAL-SUBSET` | `interp::dtd::check_int_subset` | `spec/tests/dtd.rs`; `oracle/spike/dtd_diff.py`; ledger 0006 |
| XML 1.0 5e §2.8, §4.4.8, §5.1 | Internal parameter entities read in the internal subset (the DTD as read) | `params::read_text`, `read_item`, `dtd_read`, binding by `pe_binds` / `pe_rt_of` at the first position `pe_first` (decision 0007, PR 2a; ledger 0014) | n/a | `interp::params::dtd_read_x` (fuel `x.len()`, never exhausted: `interp::fuel::lemma_dtd_read_fuel`) | `spec/tests/params.rs`; `oracle/spike/pe_diff.py`; ledgers 0017 to 0020 |
| XML 1.0 5e §4.4.8, §5.1 | The internal subset read with the expansion budget: the first event in document order, a reading failure or a limit exceeded (decision 0008) | `params::read_item_b`, `read_text_b`, `dtd_read_b`, `measure_inc`, `first_over` (decision 0008) | `WFC-ENTITY-DECLARED`, `WFC-NO-RECURSION`, `WFC-PE-BETWEEN-DECLARATIONS`; limits `EntityExpansionDepth`, `EntityExpansionCount`, `EntityExpansionSize` | `interp::params::dtd_read_bx` (agrees with `dtd_read` unless at a limit: `lemma_dtd_read_b`; same result under any budget its measure fits: `lemma_dtd_read_b_budget`) | `spec/tests/params.rs` |
| XML 1.0 5e §4.2, §4.5 | The binding declaration of a parameter entity among the declarations read so far, and its replacement text | `params::pe_binds`, `pe_first`, `pe_rt_of`, `pe_rt` (decision 0007; ledger 0014) | n/a | `interp::params::pe_lookup` | `spec/tests/params.rs` |
| XML 1.0 5e §2.8 | The items of [28b] `intSubset` in the reading: the shortest first item whose rest is still `wfc_pes_in_internal_subset` | `params::item`, `item_split`, `first_item` (decision 0007) | n/a | `interp::params::suf_table`, `first_item_at`, `first_item_of` | `spec/tests/params.rs` |
| XML 1.0 5e §2.8 | WFC: PE Between Declarations (replacement text of an included parameter entity) | `params::read_item` (`Read::Fail`), against `dtd::wfc_pes_in_internal_subset` (decision 0007) | `WFC-PE-BETWEEN-DECLARATIONS` | `interp::params::dtd_read_x` (fuel `x.len()`, never exhausted: `interp::fuel::lemma_dtd_read_fuel`) | `spec/tests/params.rs`; `oracle/spike/pe_diff.py`; ledgers 0017 to 0020 |
| XML 1.0 5e §4.1 | WFC: No Recursion and Entity Declared for parameter entities | `params::read_item` (`Read::Fail`: a parameter entity on the inclusion stack; with `standalone='yes'`, an undeclared reference in the internal subset itself) (decision 0007) | `WFC-NO-RECURSION`, `WFC-ENTITY-DECLARED` | `interp::params::dtd_read_x` (fuel `x.len()`, never exhausted: `interp::fuel::lemma_dtd_read_fuel`) | `spec/tests/params.rs`; `oracle/spike/pe_diff.py`; ledgers 0017 to 0020 |
| XML 1.0 5e §2.8 | WFC: PE Between Declarations, External Subset | PE Between Declarations: see its row for included parameter entities (decision 0007). External Subset: out of scope for v1, which reads no external subset | | | |
| XML 1.0 5e §3.2 | [45] `elementdecl` | `element_decl::p_element_decl` | n/a | `interp::element_decl::is_element_decl` | `spec/tests/element_decl.rs`; `oracle/spike/element_diff.py` |
| XML 1.0 5e §3.2 | [46] `contentspec` | `element_decl::p_content_spec` | n/a | `interp::element_decl::is_content_spec` | `spec/tests/element_decl.rs`; `oracle/spike/element_diff.py` |
| XML 1.0 5e §3.2.1 | [47] `children` | `element_decl::p_children` | n/a | `interp::element_decl::is_children` | `spec/tests/element_decl.rs`; `oracle/spike/element_diff.py` |
| XML 1.0 5e §3.2.1 | [48] `cp` | `element_decl::p_cp` (by nesting depth, decision 0004; fixpoint proven: `lemma_cp_fixpoint`) | n/a | `interp::element_decl::is_cp` | `spec/tests/element_decl.rs`; `oracle/spike/element_diff.py` |
| XML 1.0 5e §3.2.1 | [49] `choice` | `element_decl::p_choice` | n/a | `interp::element_decl::is_choice` | `spec/tests/element_decl.rs`; `oracle/spike/element_diff.py` |
| XML 1.0 5e §3.2.1 | [50] `seq` | `element_decl::p_seq` | n/a | `interp::element_decl::is_seq` | `spec/tests/element_decl.rs`; `oracle/spike/element_diff.py` |
| XML 1.0 5e §3.2.2 | [51] `Mixed` | `element_decl::p_mixed` | n/a | `interp::element_decl::is_mixed` | `spec/tests/element_decl.rs`; `oracle/spike/element_diff.py` |
| XML 1.0 5e §3.3 | [52] `AttlistDecl` | `attlist::p_attlist_decl` | n/a | `interp::attlist::is_attlist_decl` | `spec/tests/attlist.rs`; `oracle/spike/attlist_diff.py` |
| XML 1.0 5e §3.3 | [53] `AttDef` | `attlist::p_att_def` | n/a | `interp::attlist::is_att_def` | `spec/tests/attlist.rs`; `oracle/spike/attlist_diff.py` |
| XML 1.0 5e §3.3.1 | [54] `AttType` | `attlist::p_att_type` | n/a | `interp::attlist::is_att_type` | `spec/tests/attlist.rs`; `oracle/spike/attlist_diff.py` |
| XML 1.0 5e §3.3.1 | [55] `StringType` | `attlist::p_string_type` | n/a | `interp::attlist::is_string_type` | `spec/tests/attlist.rs`; `oracle/spike/attlist_diff.py` |
| XML 1.0 5e §3.3.1 | [56] `TokenizedType` | `attlist::p_tokenized_type` | n/a | `interp::attlist::is_tokenized_type` | `spec/tests/attlist.rs`; `oracle/spike/attlist_diff.py` |
| XML 1.0 5e §3.3.1 | [57] `EnumeratedType` | `attlist::p_enumerated_type` | n/a | `interp::attlist::is_enumerated_type` | `spec/tests/attlist.rs`; `oracle/spike/attlist_diff.py` |
| XML 1.0 5e §3.3.1 | [58] `NotationType` | `attlist::p_notation_type` | n/a | `interp::attlist::is_notation_type` | `spec/tests/attlist.rs`; `oracle/spike/attlist_diff.py` |
| XML 1.0 5e §3.3.1 | [59] `Enumeration` | `attlist::p_enumeration` | n/a | `interp::attlist::is_enumeration` | `spec/tests/attlist.rs`; `oracle/spike/attlist_diff.py` |
| XML 1.0 5e §3.3.2 | [60] `DefaultDecl` | `attlist::p_default_decl` | n/a | `interp::attlist::is_default_decl` | `spec/tests/attlist.rs`; `oracle/spike/attlist_diff.py` |
| XML 1.0 5e §3.3.2 | WFC: No < in Attribute Values, No External Entity References (on [60] default values) | not yet: decision 0009 (default values as roots of `reachable`, bound where declared). Their references: `expansion::attlist_default_refs` (checker `interp::refscan::attlist_default_refs_of`). The declarations of the DTD as read, with their binding prefixes: `params::dtd_roots` (`roots_item`, `roots_text`; checker `interp::params::dtd_roots_x`) | | | |
| XML 1.0 5e §4.1 | [66] `CharRef` | `references::p_char_ref`; value: `char_ref_value` | `P-66-CHARREF` | `interp::references::is_char_ref`, `check_char_ref` | `spec/tests/references.rs`; `oracle/spike/charref_diff.py` |
| XML 1.0 5e §4.1 | WFC: Legal Character | `references::wfc_legal_character`, `spec_char_ref_result` | `WFC-LEGAL-CHARACTER` | `interp::references::check_char_ref` | `spec/tests/references.rs`; `oracle/spike/charref_diff.py` |
| XML 1.0 5e §4.1 | [67] `Reference` | `references::p_reference` | n/a | `interp::references::is_reference` | `spec/tests/references.rs` |
| XML 1.0 5e §4.1 | [68] `EntityRef` | `references::p_entity_ref` | n/a | `interp::references::is_entity_ref` | `spec/tests/references.rs` |
| XML 1.0 5e §4.1 | [69] `PEReference` | `references::p_pe_reference` | n/a | `interp::references::is_pe_reference` | `spec/tests/references.rs` |
| XML 1.0 5e §4.1 | WFC: Entity Declared (references in the document element) | `entities::wfc_entity_declared` on `element_in(declared_names(x))` (decision 0005; fixpoint proven: `lemma_element_in_fixpoint`), `spec_entity_declared_result` | `P-1-DOCUMENT`, `WFC-ENTITY-DECLARED` | `interp::entities::is_entity_declared`, `check_entity_declared` | `spec/tests/entities.rs`; `oracle/spike/content_diff.py` |
| XML 1.0 5e §4.1, §4.4 | WFC: Entity Declared (every reference reached, through replacement texts too) | `expansion::entities_declared` over `reachable_declaring` (decision 0006, PR 4a), in `spec_expansion_result` (ledger 0013) | `WFC-ENTITY-DECLARED` | `interp::entities::check_entity_refs`, `check_expansion` (over `interp::refgraph`, constraints 5 to 7 of `expansion_first_broken`; `lemma_constraint_declared`, `lemma_reach_ok`) | `spec/tests/expansion.rs`; `oracle/spike/content_diff.py` |
| XML 1.0 5e §4.1 | WFC: Entity Declared (attribute-list default values) | not yet: decision 0009 (declared before the `AttlistDecl`, outside parameter entities; the subset's own declarations before each: the `own` of `params::dtd_roots`). References reached through replacement texts: see the row for every reference reached | | | |
| XML 1.0 5e §4.1 | WFC: Parsed Entity (references in the document element) | `entities::wfc_parsed_entity` on `element_in(not_bound(dtd_text(s, x), unparsed_def()))`, binding by `ge_binds` over the DTD as read (ledger 0015), with each declaration's `EntityDef` through `entity_def_and` (decision 0005, step 2), `spec_parsed_entity_result` | `P-1-DOCUMENT`, `WFC-PARSED-ENTITY` | `interp::entities::is_parsed_entity`, `check_parsed_entity` | `spec/tests/entities.rs`; `oracle/spike/content_diff.py`; ledger 0009 |
| XML 1.0 5e §4.1, §4.4 | WFC: Parsed Entity (every reference reached, through replacement texts too) | `expansion::entities_parsed` over `reachable` (decision 0006, PR 4a), in `spec_expansion_result` (ledger 0013) | `WFC-PARSED-ENTITY` | `interp::entities::check_entity_refs`, `check_expansion` (over `interp::refgraph`, constraints 5 to 7 of `expansion_first_broken`; `lemma_constraint_declared`, `lemma_reach_ok`) | `spec/tests/expansion.rs`; `oracle/spike/content_diff.py` |
| XML 1.0 5e §4.1 | WFC: No Recursion (entities referenced directly or indirectly from the document element) | `expansion::wfc_no_recursion` over the reference graph `ref_edge`/`ref_path` and `reachable` (decision 0006) | `WFC-NO-RECURSION` | `interp::entities::check_expansion_constraints` (over `interp::refgraph`; `expansion_first_broken`, proven per rule: `lemma_reach_ok`, `lemma_x_ok`) | `spec/tests/expansion.rs`; `oracle/spike/content_diff.py` |
| XML 1.0 5e §4.1 | WFC: In DTD | holds by the grammar: outside the DTD only [67] `Reference` is recognized, and none is a [69] `PEReference` (decision 0007) | n/a (no rejection names it) | proof `interp::params::lemma_in_dtd` | n/a |
| XML 1.0 5e §4.1 | WFC: Legal Character (character references in the entity values of the internal subset) | `expansion::entities_legal_characters` with `int_subset_legal_chars` and `entity_value_legal` (ledgers 0010, 0011) | `WFC-LEGAL-CHARACTER` | `interp::entities::check_expansion_constraints` (per subset: `interp::expansion::is_int_subset_legal_chars`; `expansion_first_broken`, proven by `lemma_constraint_x`) | `spec/tests/expansion.rs`; `oracle/spike/content_diff.py`; ledger 0011 |
| XML 1.0 5e §4.1 | WFC: Legal Character (character references in attribute-list default values) | not yet a constraint: the grammar `expansion::attlist_decl_legal` (with `att_value_legal`, `default_decl_legal`, `att_def_legal`) is defined; decision 0009 PR 3 puts it into `markupdecl_legal_chars` | | `interp::expansion::is_attlist_decl_legal`, `is_int_subset_legal_chars_a` | `spec/tests/expansion.rs` |
| XML 1.0 5e §4.3.2 | Well-formed internal parsed entity (replacement text matches [43] `content`) | `expansion::entities_content` (decision 0006) | `P-43-CONTENT` | `interp::entities::check_expansion_constraints` (over `interp::refgraph`; `expansion_first_broken`, proven per rule: `lemma_reach_ok`, `lemma_x_ok`) | `spec/tests/expansion.rs`; `oracle/spike/content_diff.py` |
| XML 1.0 5e §4.5 | Replacement text of an internal entity | `expansion::replacement_text` with `rt_item` (`CharRef` items restricted to legal characters, ledger 0010) | n/a | `interp::expansion::replacement_text_of` | `spec/tests/expansion.rs` |
| XML 1.0 5e §4.4 | The references of an element and of replacement texts (traced [39], [43], [10]) | `expansion::element_refs`, `rt_refs` on the traced grammar of `traced.rs` (decision 0006) | n/a | `interp::refscan::element_refs_of`, `rt_refs_of` (uniqueness: `lemma_refs_scan`) | `spec/tests/expansion.rs` |
| XML 1.0 5e §4.2, §4.5 | The replacement text of each internal entity a subset binds | `expansion::rt_of` (decision 0006) | n/a | `interp::entities::internal_entities_of` | `spec/tests/expansion.rs` |
| XML 1.0 5e §2.8, §4.1, §5.1 | Entities bind and expand over the DTD as read; the reading's failures in the verdict | `expansion::doc_split` over `params::dtd_text` and `doc_standalone`, `expansion::dtd_fails` in `spec_expansion_result` (ledger 0015) | `WFC-ENTITY-DECLARED`, `WFC-NO-RECURSION`, `WFC-PE-BETWEEN-DECLARATIONS` | `interp::entities::check_expansion` (`dtd_events` with `interp::params::dtd_read_bx`, the budgeted reading of decision 0008, ledger 0016) | `spec/tests/expansion.rs`, `spec/tests/entities.rs` (`dtd_as_read`); `oracle/spike/pe_diff.py`; ledgers 0017 to 0020 |
| XML 1.0 5e §4.4.8, §5.1 | The expansion budget covers the reading of the DTD: its first event decides, and its measure joins the document element's (decision 0008) | `expansion::dtd_fails`, `dtd_limit`, `dtd_measure`, `combine_doc`, `doc_measures`, `spec_expansion_result`, amended `t4a_statement` (ledger 0016) | `WFC-ENTITY-DECLARED`, `WFC-NO-RECURSION`, `WFC-PE-BETWEEN-DECLARATIONS`; limits | `interp::entities::check_expansion` (`dtd_events`, `x_limits` with `bsub`); T4a: `interp::t4a::lemma_t4a` | `spec/tests/expansion.rs` (`dtd_budget`); `oracle/spike/pe_diff.py`; ledgers 0017 to 0020 |
| XML 1.0 5e §4.4 | Expansion of entity references | `expansion::exp_at`, `doc_expansion`, on the traced grammar of `traced.rs` (decision 0006) | n/a | not yet as text: the expansion is specified and its existence and length are proven (T4a); an executable expansion comes with the tree output (plan §4, steps 6 and 7) | `spec/tests/expansion.rs` (the verdict and measures, through `check_expansion`) |
| Plan §4 step 4, §6.2 T4 | Expansion budget; T4a statement | `expansion::Budget`, `DEFAULT_BUDGET`, `doc_measures`, `spec_expansion_result`, `t4a_statement` (decision 0006; part 2 amended by decision 0008, ledger 0016) | `ResourceLimit(Limit)` | `interp::entities::check_expansion` (`spec_expansion_result`; measures by `interp::measure::split_limits`); `DEFAULT_BUDGET`; T4a proven: `interp::t4a::lemma_t4a` (simulation lemmas in `interp::simtrace`) | `spec/tests/expansion.rs`; `oracle/spike/budget_survey.py` |
| XML 1.0 5e §4.2 | [70] `EntityDecl` | `entity_decl::p_entity_decl` | n/a | `interp::entity_decl::is_entity_decl` | `spec/tests/decls.rs`; `oracle/spike/decl_diff.py` |
| XML 1.0 5e §4.2 | [71] `GEDecl` | `entity_decl::p_ge_decl` | n/a | `interp::entity_decl::is_ge_decl` | `spec/tests/decls.rs`; `oracle/spike/decl_diff.py` |
| XML 1.0 5e §4.2 | [72] `PEDecl` | `entity_decl::p_pe_decl` | n/a | `interp::entity_decl::is_pe_decl` | `spec/tests/decls.rs`; `oracle/spike/decl_diff.py` |
| XML 1.0 5e §4.2 | [73] `EntityDef` | `entity_decl::p_entity_def` | n/a | `interp::entity_decl::is_entity_def` | `spec/tests/decls.rs`; `oracle/spike/decl_diff.py` |
| XML 1.0 5e §4.2 | [74] `PEDef` | `entity_decl::p_pe_def` | n/a | `interp::entity_decl::is_pe_def` | `spec/tests/decls.rs`; `oracle/spike/decl_diff.py` |
| XML 1.0 5e §4.2.2 | [75] `ExternalID` | `entity_decl::p_external_id` | n/a | `interp::entity_decl::is_external_id` | `spec/tests/decls.rs`; `oracle/spike/decl_diff.py` |
| XML 1.0 5e §4.2.2 | [76] `NDataDecl` | `entity_decl::p_ndata_decl` | n/a | `interp::entity_decl::is_ndata_decl` | `spec/tests/decls.rs`; `oracle/spike/decl_diff.py` |
| XML 1.0 5e §4.3.3 | [80] `EncodingDecl` | `encoding::p_encoding_decl` | n/a | `interp::xml_decl::is_encoding_decl` | `spec/tests/xml_decl.rs` |
| XML 1.0 5e §4.3.3 | [81] `EncName` | `encoding::p_enc_name`; combinator form `p_enc_name_grammar` (proven equal) | n/a | `interp::encoding::is_enc_name` | `spec/tests/prolog.rs` |
| XML 1.0 5e §4.7 | [82] `NotationDecl` | `notation::p_notation_decl` | n/a | `interp::notation::is_notation_decl` | `spec/tests/decls.rs`; `oracle/spike/decl_diff.py` |
| XML 1.0 5e §4.7 | [83] `PublicID` | `notation::p_public_id` | n/a | `interp::notation::is_public_id` | `spec/tests/decls.rs`; `oracle/spike/decl_diff.py` |
| XML 1.0 5e §3 | [39] `element` | `element::p_element` (by nesting depth, decision 0004; fixpoint proven: `lemma_element_fixpoint`) | n/a | `interp::element::is_element` | `spec/tests/element_full.rs`; `oracle/spike/content_diff.py` |
| XML 1.0 5e §3.1 | [40] `STag` | `element::p_stag` | n/a | `interp::element::is_stag` | `spec/tests/element_full.rs`; `oracle/spike/content_diff.py` |
| XML 1.0 5e §3.1 | [41] `Attribute` | `element::p_attribute` | n/a | `interp::element::is_attribute` | `spec/tests/element_full.rs`; `oracle/spike/content_diff.py` |
| XML 1.0 5e §3.1 | [42] `ETag` | `element::p_etag` | n/a | `interp::element::is_etag` | `spec/tests/element_full.rs`; `oracle/spike/content_diff.py` |
| XML 1.0 5e §3.1 | [43] `content` | `element::p_content` | n/a | `interp::element::is_content` | `spec/tests/element_full.rs`; `oracle/spike/content_diff.py` |
| XML 1.0 5e §3.1 | [44] `EmptyElemTag` | `element::p_empty_elem_tag` | n/a | `interp::element::is_empty_elem_tag` | `spec/tests/element_full.rs`; `oracle/spike/content_diff.py` |
| XML 1.0 5e §3 | WFC: Element Type Match | `element::wfc_element_type_match` (by nesting depth, decision 0004; fixpoint proven: `lemma_element_match_fixpoint`), `spec_element_result` | `P-39-ELEMENT`, `WFC-ELEMENT-TYPE-MATCH` | `interp::element::check_element`, `is_element_type_match`; `interp::document::is_document_type_match` | `spec/tests/element_full.rs`; `oracle/spike/content_diff.py` |
| XML 1.0 5e §3.1 | WFC: Unique Att Spec | `element::wfc_unique_att_spec` on `attributes_unique` (by nesting depth, decision 0004; fixpoint proven: `lemma_unique_att_spec_fixpoint`), `spec_unique_att_spec_result` | `P-39-ELEMENT`, `WFC-UNIQUE-ATT-SPEC` | `interp::element::check_unique_att_spec`, `is_unique_att_spec`; `interp::document::is_document_unique_att_spec` | `spec/tests/element_full.rs`; `oracle/spike/content_diff.py` |
| XML 1.0 5e §3.1 | WFC: No External Entity References (direct references in the document element's attribute values) | `entities::wfc_no_external_entity_references` on `element_att_in(not_bound(dtd_text(s, x), external_def()))` (decision 0005, step 2; ledger 0015), `spec_no_external_entity_references_result` | `P-1-DOCUMENT`, `WFC-NO-EXTERNAL-ENTITY-REFERENCES` | `interp::entities::is_no_external_entity_references`, `check_no_external_entity_references` | `spec/tests/entities.rs`; `oracle/spike/content_diff.py`; ledger 0009 |
| XML 1.0 5e §3.1 | WFC: No External Entity References (direct and indirect references in attribute values) | `expansion::entities_att_no_external` over `reachable` (decision 0006, PR 4a), in `spec_expansion_result` (ledger 0013) | `WFC-NO-EXTERNAL-ENTITY-REFERENCES` | `interp::entities::check_entity_refs`, `check_expansion` (over `interp::refgraph`, constraints 5 to 7 of `expansion_first_broken`; `lemma_constraint_declared`, `lemma_reach_ok`) | `spec/tests/expansion.rs`; `oracle/spike/content_diff.py` |
| XML 1.0 5e §3.1 | WFC: No `<` in Attribute Values (direct references in the document element's attribute values) | `entities::wfc_no_lt_in_attribute_values` on `element_att_in(not_bound(dtd_text(s, x), entity_value_lt()))` (decision 0005, step 2; ledger 0015), `spec_no_lt_in_attribute_values_result` | `P-1-DOCUMENT`, `WFC-NO-LT-IN-ATTRIBUTE-VALUES` | `interp::entities::is_no_lt_in_attribute_values`, `check_no_lt_in_attribute_values` | `spec/tests/entities.rs`; `oracle/spike/content_diff.py`; ledger 0008; ledger 0009 |
| XML 1.0 5e §3.1 | WFC: No `<` in Attribute Values (indirect references) | `expansion::entities_att_no_lt` (decision 0006) | `WFC-NO-LT-IN-ATTRIBUTE-VALUES` | `interp::entities::check_expansion_constraints` (over `interp::refgraph`; `expansion_first_broken`, proven per rule: `lemma_reach_ok`, `lemma_x_ok`) | `spec/tests/expansion.rs`; `oracle/spike/content_diff.py` |
| XML 1.0 5e §3.3.3, §4.4.5 | Replacement text referenced in an attribute value is text [10] `AttValue` allows | `expansion::entities_att_text` (decision 0006) | `P-10-ATTVALUE` | `interp::entities::check_expansion_constraints` (over `interp::refgraph`; `expansion_first_broken`, proven per rule: `lemma_reach_ok`, `lemma_x_ok`) | `spec/tests/expansion.rs`; `oracle/spike/content_diff.py` |
| XML 1.0 5e §3.1 | WFC: No External Entity References (indirect references) | see the row for direct and indirect references in attribute values (decision 0006, PR 4) | | | |

## Data model

The result type a parse produces (`spec/src/model.rs`, decision 0002). These are types and
shape invariants, not grammar rules, so they have no rule IDs.

| Source | Model item | Spec | Proofs (`interp/model.rs`) |
|---|---|---|---|
| Infoset §2.1, XML 1.0 [1] | Document information item | `model::Document`, `document_children`, `inv_document` | examples |
| XML 1.0 [23], [26], [32], [81]; Infoset §2.1 | XML declaration, as values | `model::XmlDeclaration`, `inv_xml_declaration` | examples |
| Infoset §2.2 | Element information item | `model::Element`, `model::Name` | examples |
| Infoset §2.3 | Attribute information item | `model::Attribute` | n/a |
| Infoset §2.4, §2.7 | PI and comment items | `model::Misc` | examples |
| Infoset §2.6 | Character items, as maximal text runs | `model::Node::Text`, `inv_node`, `inv_children` | `lemma_inv_children_iff`, examples |
| Infoset §2.11 | Namespace information items | `model::NamespaceBinding` | n/a |
| Plan §4 step 4, §6.1 | Parse outcome and resource limits | `model::Outcome`, `model::Limit` | n/a |

Productions are written with the grammar combinators in `spec/src/grammar.rs`
(decision 0003). Rule IDs are defined in `spec/src/rules.rs`. Spec functions live in the top-level modules
of `spec/src/`; checkers and proofs in `spec/src/interp/`.
