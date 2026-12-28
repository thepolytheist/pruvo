<!-- eli5:generated commit=c96b8e7 -->
# The oracle (conformance harness)

This folder is where Pruvo's answers get compared against the outside world: the official W3C test suite and three widely used XML parsers.

## Where it fits

- Up one level: [project overview](../../../ELI5.md).
- It runs the verified checkers from [`formats/xml/spec/src/interp/`](../spec/src/interp/ELI5.md), and
  nothing else of Pruvo's.
- Its findings go to [`formats/xml/ledger/`](../ledger/README.md): each disagreement gets a file and one
  classification, such as "our spec is wrong" or "the other library is wrong".
- [`formats/xml/docs/conformance.md`](../docs/conformance.md) records the latest W3C-suite results.
- The human-written [README](README.md) explains how to build and run the reference parsers.

## What's inside

- `docker/`: one Dockerfile each for libxml2, expat and Xerces-C, built from pinned,
  checksum-checked sources and always run with networking off. Each image also builds a small
  program, `pruvo-canon` (`canon.c`, or `canon.cpp` for Xerces-C), that reads documents and
  answers "rejected" or "accepted, and here is its canonical form", so all three parsers
  answer in the same shape as the spec. CI (`.github/workflows/oracle.yml`) builds them and
  checks that each accepts a good document, rejects a bad one, and that `pruvo-canon` answers
  as it should.
- `examples/`: small Rust programs. Most read documents on stdin and print Pruvo's verdict by
  calling the verified checkers. For example, `suite_check.rs` runs the full sequence of
  document checks used for the W3C suite, and prints the canonical form of an accepted
  document. `rule_ids.rs` prints every rule ID, from the compiled spec. A few do other jobs: `billion_laughs.rs` measures
  entity-expansion attacks against the budget, and the `*_classes.rs` programs print which
  code points the checkers accept in a given position, for the spikes to compare.
- `spike/`: Python scripts that drive comparisons. `xmlts_run.py` runs the W3C suite.
  `canon_diff.py` gives the same documents to the spec and the three `pruvo-canon` programs
  and groups the cases where their verdicts or canonical forms differ. The
  `*_diff.py` scripts each focus on one area (parameter entities, attribute values,
  PIs, ...): they generate documents, ask Pruvo and the Docker parsers, and print the
  disagreements.
- `src/lib.rs`: the future Rust harness. It is empty; the spikes do the job for now.

## Bridges

**Python scripts → Pruvo:** a script starts an example with
`cargo run --release -p pruvo-xml-oracle --example <name>` and sends one document per line. The
input format differs by example, and each example's top-of-file comment states it. For
instance, `suite_check` takes the document's bytes in hexadecimal, so the spec's own encoding
layer (decision 0014) decides what they encode. `pe_check` takes the text itself, with tabs and
newlines written as `\t` and `\n`, then a tab and the internal subset, or `-` if there is none. The example replies with `ok`, the ID of the first
rule broken, or `limit` when the document is over the expansion budget (`DEFAULT_BUDGET`).
`suite_check` also has `unsupported`, a tab and a rule ID, for a document v1 does not read: the
scripts count it apart, because it is no verdict (decision 0031).
`suite_check` follows `ok` with a tab and the document's canonical form as hexadecimal code
points, which `xmlts_run.py` compares with the test's output file (decision 0013).

**Python scripts → reference parsers:** documents go into `docker run --network none`
containers (`xmllint` for libxml2, `xmlwf` for expat). The answer
is "rejected" when the exit status is non-zero or the output contains an `error` diagnostic,
and "accepted" otherwise. Ledger entries 0001 and 0002 explain why diagnostics count.
`canon_diff.py` instead talks to each image's `pruvo-canon`: hexadecimal bytes in, one line per
document out, `ok` with the canonical form or `reject` with a message. There too an error
diagnostic rejects and a warning does not.

**Translation done outside the proofs:** `xmlts_run.py`, `canon_diff.py` and the fuzzer send
the documents' bytes as they are, and the spec decodes them. The other spikes write their own
documents as text and give the examples characters; that code is not verified, so a
disagreement there can come from it rather than from the spec.

## Gotchas

- The `*_diff.py` spikes compare accept/reject only. `canon_diff.py` also compares the
  canonical forms of accepted documents, and so does the W3C suite run against its output
  files (decision 0013). The one known output-file difference is ledger 0033. Ledger entries 0034 and 0035 are
  not output-file differences: they record how expat and libxml2 handle a CR from an entity.
- Each parser runs with chosen flags (for example `xmlwf -p`, so that expat reads parameter
  entities). Some disagreements are only defaults. The ledger classifies those as `CONFIG`.
- Some W3C tests are skipped on purpose and reported separately: XML 1.1, other editions,
  external entities. The rules are in `spike/xmlts_run.py`'s header. A document in an encoding v1
  does not read is not skipped: the spec answers `unsupported`, with
  `OUT-OF-SCOPE-ENCODING`, and the run counts it apart.
