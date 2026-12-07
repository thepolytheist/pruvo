# fuzz

Differential fuzzing (plan §5.2): documents the spec and the three reference parsers
(`oracle/docker/`) are all given, and every disagreement minimized and written up for triage.

## Grammar-based (`grammar/`)

- `gen.py` writes documents from XML 1.0's and Namespaces' productions, seeded, weighted toward
  entities, attribute types and defaults, namespace declarations, CDATA, character references,
  line ends and PI targets. 30% of documents get one small textual corruption.
- `workers.py` keeps the spec (`oracle/examples/suite_check.rs`) and each image's `pruvo-canon`
  running for the whole session and asks them one document at a time, with a time limit per
  answer (the contract of `oracle/spike/canon_diff.py`).
- `run.py` generates, compares, and for each disagreement minimizes the document (whole markup
  units, then characters) while keeping its pattern and the spec's verdict, clusters it, and
  writes one candidate ledger entry per cluster under the output directory (`fuzz/out/` by
  default, not committed). Each run replaces that directory whole, once its results are complete,
  so it never mixes candidates from two runs. A person triages candidates into `ledger/`; nothing is filed there
  automatically.

```bash
cargo build --release -p pruvo-oracle --example suite_check
docker build -t pruvo-oracle-libxml2 oracle/docker/libxml2   # likewise expat, xerces-c
python3 fuzz/grammar/run.py --seed 7 --count 2000           # results in fuzz/out/
```

The results of each campaign are in `docs/conformance.md`.

## Mutation-based (not started)

cargo-fuzz (libFuzzer) seeded with the W3C suite. cargo-fuzz needs a nightly toolchain, so it
will be its own crate outside the workspace.
