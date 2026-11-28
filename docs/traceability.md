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
| XML 1.0 5e §3 | [39] `element`, spike fragment `"<" Name ">" "</" Name ">"` only | `element::p_bare_element` | `P-39-ELEMENT` | `check_bare_element` | `spec/tests/element.rs` |
| XML 1.0 5e §3 | WFC: Element Type Match | `element::wfc_element_type_match` | `WFC-ELEMENT-TYPE-MATCH` | `check_bare_element` | `spec/tests/element.rs` |

Rule IDs are defined in `spec/src/rules.rs`. Spec functions live in the top-level modules
of `spec/src/`; checkers and proofs in `spec/src/interp/`.
