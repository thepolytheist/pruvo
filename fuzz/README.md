# fuzz

Differential fuzzing (plan §5.2), not started. Planned generators:

- **Grammar-based:** documents generated from the spec's own productions, biased toward
  entity nesting, attribute normalization, namespace scoping, CDATA boundaries and encoding
  declarations.
- **Mutation-based:** cargo-fuzz (libFuzzer) seeded with the W3C suite.

Every disagreement between the spec and the reference parsers in `oracle/docker/` is
minimized and filed as a candidate entry in `ledger/`.

cargo-fuzz needs a nightly toolchain, so this directory will be its own crate outside the
workspace.
