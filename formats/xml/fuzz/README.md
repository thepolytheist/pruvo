# fuzz

Differential fuzzing (plan §5.2): documents the spec and the three reference parsers
(`formats/xml/oracle/docker/`) are all given, and every disagreement minimized and written up for triage.

## Grammar-based (`grammar/`)

- `gen.py` writes documents from XML 1.0's and Namespaces' productions, seeded, weighted toward
  entities, attribute types and defaults, namespace declarations, CDATA, character references,
  line ends and PI targets. 30% of documents get one small textual corruption.
- `workers.py` keeps the spec (`formats/xml/oracle/examples/suite_check.rs`) and each image's `pruvo-canon`
  running for the whole session and asks them one document at a time, with a time limit per
  answer (the contract of `formats/xml/oracle/spike/canon_diff.py`).
- `run.py` generates, compares, and for each disagreement minimizes the document (whole markup
  units, then characters) while keeping its pattern and the spec's verdict, clusters it, and
  writes one candidate ledger entry per cluster under the output directory (`formats/xml/fuzz/out/` by
  default, not committed). Each run replaces that directory whole, once its results are complete,
  so it never mixes candidates from two runs. A document on which any tool times out or crashes
  is clustered as such and reported without minimizing, whatever the spec's verdict; otherwise
  one over the spec's expansion budget is only counted, as the spec gives no verdict to compare.
  A person triages candidates into `formats/xml/ledger/`; nothing is filed there
  automatically.

```bash
cargo build --release -p pruvo-xml-oracle --example suite_check
docker build -t pruvo-oracle-libxml2 formats/xml/oracle/docker/libxml2   # likewise expat, xerces-c
python3 formats/xml/fuzz/grammar/run.py --seed 7 --count 2000           # results in formats/xml/fuzz/out/
```

The results of each campaign are in `formats/xml/docs/conformance.md`.

## Mutation-based (`mutation/`)

libFuzzer (cargo-fuzz) seeded with the W3C suite, in two stages:

1. **Coverage-guided fuzzing of the spec alone.** The target `bytes`
   (`mutation/fuzz_targets/bytes.rs`) runs the spec's whole-document checker from bytes,
   `interp::outcome::bytes_result`, and the canonical form of an accepted document. The checkers
   are proven equal to the spec and free of panics and overflow, so a crash is a fault outside
   the proofs (the stack, memory, the trusted toolchain), and a timeout is a document the
   checker is too slow on. libFuzzer keeps every input that reaches new code: that corpus is the
   output.
2. **Differential replay of the corpus.** `grammar/run.py --corpus DIR` gives each corpus file
   to the spec and the three reference parsers, with the same minimizing, clustering and
   candidate ledger entries as the grammar-based run.

The crate is outside the workspace, with its own pinned nightly toolchain
(`mutation/rust-toolchain.toml`, recorded in `PINS.md`), because cargo-fuzz needs nightly.
`mutation/seed.py` writes the W3C suite's in-scope documents into the corpus;
`mutation/xml.dict` gives libFuzzer XML's markup and keywords. The corpus, crash artifacts and
build are not committed.

```bash
cargo install cargo-fuzz --version 0.13.2 --locked
scripts/fetch-xmlts.sh
cargo build --release -p pruvo-xml-oracle --example suite_check
python3 formats/xml/fuzz/mutation/seed.py --limit 1        # corpus/bytes; seeds slower than 1 s to corpus/slow
cd formats/xml/fuzz/mutation
cargo fuzz run --fuzz-dir . -s none -O bytes corpus/bytes -- -dict=xml.dict -max_len=2048 \
    -timeout=10 -rss_limit_mb=4096 -max_total_time=3600 -fork=3 -ignore_timeouts=1 \
    -ignore_crashes=1 -ignore_ooms=1
cd ../../../..
python3 formats/xml/fuzz/grammar/run.py --corpus formats/xml/fuzz/mutation/corpus/bytes --out formats/xml/fuzz/out-mutation
```

The target is built without a sanitizer (`-s none`): `pruvo-xml-spec` forbids `unsafe`, so
AddressSanitizer finds nothing the Rust checks miss, and it slows each run several times. Fork
mode (`-fork=3`) runs three workers and keeps going after a timeout or crash, which a plain run
would stop at. `--limit` sets aside the seeds the checker is slow on (11 of 1,723 at 1 s, as of
2026-12-08), because libFuzzer also stops loading seeds at the first one over its `-timeout`; see
*Known limits* below.

A crash or timeout is written to `mutation/artifacts/bytes/`; `cargo fuzz run --fuzz-dir .
bytes <file>` reproduces it.

### The C entry points (`capi`)

The target `capi` (`mutation/fuzz_targets/capi.rs`) fuzzes the FFI shim (`formats/xml/ffi/`, decision 0023),
the trusted `unsafe` code the proofs do not reach (plan §7, step 6). Each input's first byte picks
parser options (one of them refused), the rest is the document: `xmlReadMemory` parses it, every
node of the tree is read through the C structs and the accessors, whose strings are freed with
`xmlFree`, and `xmlFreeDoc` frees the tree. It runs under AddressSanitizer (cargo-fuzz's default),
which is the point here: a crash is a memory error in the shim, a leak a tree or string not freed.
The target also asserts the error contract: a null document always comes with a last error, never
`XML_ERR_INTERNAL_ERROR`, and a refused option is `XML_ERR_ARGUMENT`.

Seed it from the `bytes` corpus with an options byte in front of each input
(`corpus/capi`), then:

```bash
cd formats/xml/fuzz/mutation
cargo fuzz run --fuzz-dir . -O capi corpus/capi -- -dict=xml.dict -max_len=4096 -timeout=10 \
    -max_total_time=3600
```

A crash, leak or timeout is written to `mutation/artifacts/capi/`.

### The preload library (`preload`)

The target `preload` (`mutation/fuzz_targets/preload.rs`) fuzzes `libpruvo_preload` (`formats/xml/preload/`,
decision 0024): the replay into libxml2, the element handlers, the push buffer and the encoding
conversion.
- **How it is built.** It links `pruvo-xml-preload` into the fuzzer and the pinned shared libxml2
  after it, with the fuzzer's functions exported (`mutation/build.rs`), so libxml2 calls the
  preload's `xmlSAX2StartElementNs` as it would under `LD_PRELOAD`. It needs
  `scripts/fetch-libxml2.sh` first, or `PRUVO_LIBXML2_LIB` naming another build.
- **The input.** The first byte picks how the document is read: from memory, through
  `xmlCtxtReadIO`, or pushed in chunks of a size it also picks. The second picks the options and
  a caller-named encoding (UTF-16LE, ISO-8859-1 or UTF-32BE).
- **What it checks:**
  - the tree's links;
  - every `ns` is the innermost declaration of its prefix;
  - the context's node stack is empty afterwards;
  - where libxml2's own parser also accepts the bytes, every element's and attribute's name,
    prefix and namespace name are the same as libxml2's. Inputs with a `%` byte are left out:
    after an unread external parameter entity the verified parser applies no further
    declarations (XML 1.0 §5.1), and libxml2 does.

Seed it like `capi`, with two bytes in front of each input (`corpus/preload`), then:

```bash
cd formats/xml/fuzz/mutation
cargo fuzz run --fuzz-dir . -O preload corpus/preload -- -dict=xml.dict -max_len=4096 \
    -timeout=10 -max_total_time=600
```

#### In CI: ClusterFuzzLite

ClusterFuzzLite runs `capi` and `preload` in CI (`.github/workflows/cflite.yml`).
- **The image.** `.clusterfuzzlite/Dockerfile` starts from the OSS-Fuzz Rust builder, pinned by
  digest in `PINS.md`. It fetches the pinned W3C suite and builds the pinned libxml2.
- **The build.** `.clusterfuzzlite/build.sh` installs this crate's pinned nightly and builds the
  targets under AddressSanitizer, with `xml.dict` as their dictionary. It copies libxml2 next to
  `preload`, which finds it there at run time.
- **The seed corpora** come from the suite's documents up to 4 KiB outside XML 1.1. For `capi`,
  each is behind the options bytes 0x06 and 0x0f. For `preload`, each is behind four pairs of
  bytes for reading mode, options and encoding.

- On a pull request that changes `formats/xml/spec/`, `formats/xml/parser/`, `formats/xml/ffi/`, `formats/xml/preload/`, `formats/xml/fuzz/mutation/` or the build, it
  fuzzes for ten minutes (`code-change` mode); a crash, leak or timeout fails the check, and the
  input is attached to the run as an artifact.
- Every day at 03:43 UTC, and on demand (`workflow_dispatch`), it fuzzes for an hour (`batch`
  mode), and keeps the corpus between runs as a workflow artifact.

The `bytes` target is not run there: some inputs take seconds on the checker's slow paths (below),
which ClusterFuzzLite would report as timeouts. To try the build locally, with Docker:

```bash
docker build -t pruvo-cflite -f .clusterfuzzlite/Dockerfile .
docker run --rm -e SANITIZER=address -e FUZZING_ENGINE=libfuzzer -e FUZZING_LANGUAGE=rust \
    -e ARCHITECTURE=x86_64 -v "$PWD/out:/out" pruvo-cflite compile
```

### Known limits

The checker is slow on some documents. Its content-particle tables ([48]) are now built window
by window between `>`s (decision 0004, follow-up on windows), which brought `ibm54v01.xml`
(1,857 bytes) from 388 s under libFuzzer to under 4 s. The attribute lookups of the tree now read
the DTD once per document rather than once per attribute, and `PrefixedName` is matched in one
pass, which brought `ibm05v04.xml` (7,755 bytes) from three minutes to 24 s. What remains is the
matcher's quadratic cost on long runs of name characters, such as a long processing instruction:
11 seeds take 1 to 24 s. `seed.py --limit` keeps such seeds out of the corpus,
and `-max_len=2048` with `-timeout=10` keeps mutated inputs in reach. The results of each
campaign are in [formats/xml/docs/conformance.md](../docs/conformance.md).

A campaign does not survive a restart of the machine it runs on: libFuzzer and its workers stop
with it, and nothing restarts them. The corpus survives, so a campaign is best run in chunks
(`-max_total_time`) that each resume from the corpus. In fork mode (`-fork=N`) each worker job
fuzzes into a temporary corpus, and the parent merges a job's new inputs into the corpus when
the job ends. A job runs for at most 300 s. When `-max_total_time` is reached, the parent merges
the job that ended last, stops the others without merging them, and removes its temporary
directory, so even a clean end of a chunk loses what the other `N - 1` jobs found in their last
few minutes; with chunks of about two hours this is a few percent of the work. The job
directories are under `/tmp/libFuzzerTemp.FuzzWithFork<pid>.dir/C<job>/`. After a restart, if
`/tmp` survived, merge what they hold before the next chunk:

```bash
cargo fuzz run --fuzz-dir formats/xml/fuzz/mutation -s none -O bytes formats/xml/fuzz/mutation/corpus/bytes \
  <dir holding the C*/ files> -- -merge=1 -timeout=10
```

`-merge=1` keeps only inputs that add coverage. If `/tmp` did not survive, the restart loses what
the running jobs had found; nothing merged before is lost. A chunk's log shows elapsed time
(`time:` in its last lines). With `-fork=N`, its CPU time is about `N` times that, as
[formats/xml/docs/conformance.md](../docs/conformance.md) counts it. Count only the time the chunks ran, not
the time they were started for.
