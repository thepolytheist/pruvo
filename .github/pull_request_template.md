## What and why

<!-- What does this change, and why? Link issues, ledger entries or decision records. -->

## Kind of change

- [ ] Spec change (existing definitions in `spec/src/`, `formats/json/spec/src/`, or `grammar.rs` and `utf8.rs` in `core/src/`): links a ledger entry; other changes are only `spec/src/interp/` and `core/src/interp/` checkers and lemmas following the new definition
- [ ] New spec items with their first checker and proof: changes no existing definition
- [ ] Proofs / parser (`parser/`): changes no spec
- [ ] Pin bump (`PINS.md` and every place the pin is used)
- [ ] Harness, tooling, CI or docs

## Checklist

- [ ] `cargo fmt --all --check`, `cargo clippy --workspace --all-targets -- -D warnings` and `cargo test --workspace` pass
- [ ] `cargo verus verify --workspace` passes (if `core/`, `spec/`, `parser/` or `formats/` changed)
- [ ] `docs/traceability.md` updated (if a production or constraint changed)
- [ ] `README.md` updated (if a directory or format was added, or the roadmap moved)
- [ ] `ELI5.md` guides of the parts changed checked, and refreshed if out of date
- [ ] No new `assume`, `admit()` or `#[verifier::external_body]`, or each one is listed and justified below
- [ ] Human review: needed / not needed. <!-- Keep one, and say why. Always "needed" for new or changed spec definitions or theorem statements: name the files to check and the text to check them against. The reviewer ticks the box. -->
