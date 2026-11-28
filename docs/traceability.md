# Traceability matrix

Maps each W3C section and production or constraint to the spec function that encodes it,
its rule ID, and the tests that exercise it (plan §4, step 8). Update this file in the same
PR as any spec change.

| W3C section | Production / constraint | Spec function | Rule ID | Tests |
|---|---|---|---|---|
| XML 1.0 5e §2.2 | [2] `Char` | `pruvo_spec::chars::p_char` (exec: `is_char`) | n/a (production) | `spec/tests/chars.rs` |
