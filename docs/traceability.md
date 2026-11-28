# Traceability matrix

Maps each W3C section and production or constraint to the spec function that encodes it,
its rule ID, the proven checker, and the tests that exercise it (plan §4, step 8). Update
this file in the same PR as any spec change.

| W3C section | Production / constraint | Spec function | Rule ID | Checker (`interp`) | Tests |
|---|---|---|---|---|---|
| XML 1.0 5e §2.2 | [2] `Char` | `chars::p_char` | n/a | `is_char` | `spec/tests/chars.rs` |
| XML 1.0 5e §2.3 | [4] `NameStartChar` | `names::p_name_start_char` | n/a | `is_name_start_char` | `spec/tests/names.rs`; `oracle/spike/name_diff.py` |
| XML 1.0 5e §2.3 | [4a] `NameChar` | `names::p_name_char` | n/a | `is_name_char` | `spec/tests/names.rs`; `oracle/spike/name_diff.py` |
| XML 1.0 5e §2.3 | [5] `Name` | `names::p_name` | n/a | `is_name` | `spec/tests/names.rs`; `oracle/spike/name_diff.py` |
| XML 1.0 5e §2.8 | [26] `VersionNum` | `prolog::p_version_num` | n/a | `interp::prolog::is_version_num` | `spec/tests/prolog.rs` |
| XML 1.0 5e §4.3.3 | [81] `EncName` | `encoding::p_enc_name` | n/a | `interp::encoding::is_enc_name` | `spec/tests/prolog.rs` |
| XML 1.0 5e §3 | [39] `element`, spike fragment `"<" Name ">" "</" Name ">"` only | `element::p_bare_element` | `P-39-ELEMENT` | `check_bare_element` | `spec/tests/element.rs` |
| XML 1.0 5e §3 | WFC: Element Type Match | `element::wfc_element_type_match` | `WFC-ELEMENT-TYPE-MATCH` | `check_bare_element` | `spec/tests/element.rs` |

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

Rule IDs are defined in `spec/src/rules.rs`. Spec functions live in the top-level modules
of `spec/src/`; checkers and proofs in `spec/src/interp/`.
