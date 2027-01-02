<!-- eli5:generated commit=2fda889 -->
# Pruvo

Pruvo is a method for turning a standard written in prose into a precise description a computer can check, and for proving that a parser follows it.

## Where it fits

The method itself is written down in [`docs/method/`](docs/method/README.md). Everything else here is that method
applied to real formats, or what they share. So far the formats are XML, JSON, TOML, YAML, HTML and CBOR, each in its own
directory in `formats/`, and the code they share is in `core/`. Each one ends up with a description of its
standard that anyone can run, so that "is this document correct, and what does it mean?" has one answer.

XML came first and has the most parts, so this guide uses it to show how the pieces connect. They are built in
layers, each checked against the one before. All of them live in `formats/xml/`:

- **The spec** ([`formats/xml/spec/src/`](formats/xml/spec/src/ELI5.md)) writes the XML 1.0 rules down in Verus, a
  Rust dialect whose proofs a computer checks. This is the part everyone has to trust, so a
  human reviews every change to it against the W3C text.
- **The checkers** ([`formats/xml/spec/src/interp/`](formats/xml/spec/src/interp/ELI5.md)) are ordinary Rust
  functions that answer the spec's questions for an actual input. Each one is proven to give
  exactly the spec's answer, so you can run the spec like a program.
- **The oracle** ([`formats/xml/oracle/`](formats/xml/oracle/ELI5.md)) runs those checkers against the official W3C
  test suite and against three widely used parsers (libxml2, expat, Xerces-C). Every
  disagreement is written up in [`formats/xml/ledger/`](formats/xml/ledger/README.md) and given a cause.
- **The parser** (`formats/xml/parser/`) is the fast version, proven to give the spec's answer for every
  input within its size limits ([decision 0022](formats/xml/docs/0022-parse-sizes.md)) and to do no
  more work than a stated bound. The next section walks through it.
- **The ways in** let ordinary programs use the parser. No proof covers this code, so it is kept
  small and tested against the real libxml2:
  - `formats/xml/ffi/` is a C interface that looks like libxml2's ([`formats/xml/ffi/README.md`](formats/xml/ffi/README.md)). C
    programs call `xmlReadMemory` and get libxml2's own structs back. Every call goes through a
    gate (`formats/xml/ffi/core/src/entry.rs`) that refuses inputs over the size limits.
  - `formats/xml/preload/` is for programs that need all of libxml2, such as lxml. Loaded with `LD_PRELOAD`,
    it takes over the functions that read an XML document and hands libxml2 the verified parser's
    answer, from which libxml2 builds its tree. HTML still goes to libxml2's own parser.
  - `formats/xml/cli/` is `pruvo-xmllint`, a command line that takes xmllint's options and uses no libxml2 at
    all. It writes the document back out or names the rule it breaks.

The other formats have the same core: a spec, something proven to follow it, a comparison with other parsers, and a
ledger. [What's inside](#whats-inside) says what each one has.

In XML, data flows one way: a document's bytes go in, and the answer comes out as the document's content,
the ID of the exact rule that was broken (see `formats/xml/spec/src/rules.rs`), or "over the resource limit".
The spec's whole answer is `spec_bytes_result` (`formats/xml/spec/src/outcome.rs`). Its checker is
`bytes_result`, and the parser's version is `parse` (`formats/xml/parser/src/parse.rs`).

## How the XML parser works

The parser reads the whole document in memory and works in stages
([decision 0018](formats/xml/docs/0018-parser-architecture.md)). `formats/xml/parser/src/parse.rs` runs them in
order:

1. **Decode** (`decode.rs`, `decl.rs`): bytes become characters.
2. **Normalize** (`normalize.rs`): every kind of line end becomes a single line feed.
3. **Recognize** (`document.rs`): decide whether the text has the shape of an XML document. If so,
   keep a *skeleton* (`skeleton.rs`), a list of where each piece sits, so that later stages
   need not parse the text again.
4. **Check** (`cascade.rs`): go through the rules in the spec's order and stop at the first one
   broken. This is where the document's own declarations are read (*Bind*, `bind.rs`) and entities
   are followed. Entities can refer to each other, so the parser builds a graph of which refers to
   which (`rgraph.rs`) and measures what expanding them would cost before it copies anything. That
   is how a small file that expands to gigabytes is refused early.
5. **Build the tree** (`ptstage.rs`), then check and resolve namespaces (`nsx.rs`, `nsproc.rs`).

Nesting is kept on a list the parser manages itself where depth could be an attacker's choice
(`bindstack.rs`, `pwalk.rs`), so deep nesting there cannot run the program out of stack. Each
file's top comment says what it proves, and the `formats/xml/parser/` row of [`formats/xml/AGENTS.md`](formats/xml/AGENTS.md) lists
them all.

## What's inside

- `core/`: the `pruvo-core` crate, what every format shares: the grammar notation the rules are
  written in (`src/grammar.rs`), a second form of it whose rules can also look at the text around them, for
  YAML (`src/context.rs`), a way to describe step-by-step algorithms, for HTML (`src/machine.rs`), how UTF-8 bytes become characters (`src/utf8.rs`), all trusted
  like the spec, and the generic matcher and lemmas that
  checkers are built from (`src/interp/`). `pruvo-xml-spec` passes them on under its own paths.
- `formats/xml/`: XML, laid out like every other format, with more ways in:
  - `spec/`: the `pruvo-xml-spec` crate. Definitions and checkers in `src/`, example-based tests
    in `tests/`.
  - `oracle/`: the comparison harness and the Docker builds of the other parsers.
  - `ledger/`: one file per disagreement between the spec, the test suite and the other
    parsers, each with exactly one classification.
  - `bench/`: the documents and the small C program that `scripts/bench.sh` uses to time Pruvo
    against libxml2. The results are in [`formats/xml/docs/bench.md`](formats/xml/docs/bench.md).
  - `fuzz/`: differential fuzzing. A generator writes random documents from the XML grammar, the
    spec and the three reference parsers each answer, and every disagreement is shrunk and
    written up for a person to triage into the ledger ([`formats/xml/fuzz/README.md`](formats/xml/fuzz/README.md)). A
    second fuzzer, libFuzzer, mutates the W3C suite's documents to find inputs that reach new code
    in the spec's checker (and any that crash it or take too long); those inputs then go through
    the same comparison. The same fuzzer also feeds documents to the C interface under AddressSanitizer,
    looking for memory errors no proof rules out there, and does the same for the
    preload library, checking its trees' names against libxml2's own; ClusterFuzzLite runs both in CI, on each pull request that touches code it reaches and for an hour every day
    (`.clusterfuzzlite/`).
  - `parser/`: the verified parser (above). What is proven about it is stated in
    `src/theorems.rs` ([decision 0017](formats/xml/docs/0017-phase3-theorems.md)).
  - `ffi/`, `preload/` and `cli/`: the ways in (above).
  - `docs/`: XML's own decision records, the conformance, lxml and benchmark reports, and
    [`traceability.md`](formats/xml/docs/traceability.md), which maps each W3C rule to the code that
    encodes it.
- `formats/json/`, `formats/toml/`, `formats/yaml/` and `formats/html/`: the formats after XML. First JSON: what it covers
  ([`0001-scope.md`](formats/json/docs/0001-scope.md)), its rules in `json/spec/`, and in
  `json/parser/` a JSON parser and a stricter check (I-JSON), both proven to follow them.
  `json/fuzz/` gives the same texts to that parser and three others and compares what they read.
  Then TOML: its rules in `toml/spec/`, and in `toml/parser/` a parser proven to follow them
  ([`0002-theorems.md`](formats/toml/docs/0002-theorems.md)). `toml/fuzz/` compares it with four other parsers.
  Then YAML: its rules in `yaml/spec/`, and in `yaml/parser/` a parser proven to follow them
  ([`0002-theorems.md`](formats/yaml/docs/0002-theorems.md)), and a loader that turns the text into values such as
  numbers and lists ([`0005`](formats/yaml/docs/0005-values-theorems.md)). `yaml/fuzz/`
  compares them with six other parsers, which often disagree with each other too; the ledger says why.
  Then HTML: `html/spec/` has the rules for cutting a page into tags and text, written as the
  standard writes them, step by step, and `html/parser/` has a program that does it, proven to follow them
  ([`0002-theorems.md`](formats/html/docs/0002-theorems.md)). The rules for building the page's tree from the
  pieces are written too, and `html/parser/` has a program for them that is proven to build exactly that tree
  ([`0004`](formats/html/docs/0004-tree-theorems.md)). It is also proven how much work it does at most, and how large the tree can get.
  `html/fuzz/` compares both with four other programs that do the same.
- `formats/cbor/`: CBOR, a compact binary relative of JSON, is the newest format. Its rules are in `cbor/spec/`, with a
  small program that applies them and is proven to do so exactly ([`0002-theorems.md`](formats/cbor/docs/0002-theorems.md)).
  That program is for checking other people's parsers, and `cbor/fuzz/` does so with five of them; the ledger says where
  and why they differ. Whether to build one here is still open
  ([`0001-scope.md`](formats/cbor/docs/0001-scope.md)).
- `formats/msgpack/`: MessagePack, another compact relative of JSON, is only proposed so far. Its one file says what
  would be specified and proven ([`0001-scope.md`](formats/msgpack/docs/0001-scope.md)).
- `docs/`: [`plan.md`](docs/plan.md) (the plan, its gates and the theorems),
  [`method/`](docs/method/README.md) (a guide to doing this for another standard, with templates),
  [`parser-checks/`](docs/parser-checks/README.md) (how to check somebody else's TOML, JSON or CBOR parser, and
  the results), and `decisions/`, the numbered design records that several formats share. A record about one format
  is in that format's `docs/`. XML's share one numbering with these, so the code can cite
  "decision 0012" wherever it is.
- `src/`: the `pruvo` crate, which only re-exports the spec for now.
- `tests/`: checks on the repository itself. `pins.rs` fails if a pinned version or
  checksum differs from [`PINS.md`](PINS.md). `layout.rs` fails if a directory is missing
  from the README's layout table or from this guide.
- `scripts/`: installers for the pinned Verus, test suites (W3C, JSON, TOML and YAML), libxml2 and
  JSON's, TOML's and YAML's reference parsers; the lxml demo, which
  runs lxml's own tests on the verified parser and writes [`formats/xml/docs/lxml.md`](formats/xml/docs/lxml.md); the
  benchmarks; the agent-readiness check; the parser's crate checks (`check-parser.sh`);
  a count of spec and proof lines (`proof-lines.py`); the check of an outside parser against Pruvo's
  (`check-outside-parser.py`); and the claims and release scripts (next line).
- **Claims and releases** ([decision 0034](docs/decisions/0034-claims-and-releases.md)): each format with a proven
  parser has a `claims.json`, a list for programs of what is proven, what is trusted and what can go wrong.
  `scripts/claims.py` fails if it no longer matches the theorems. `scripts/release.py` packs one format's
  source so that anyone can check its proofs again, and `scripts/block.py` writes its entry for the Bricsen registry.
  `scripts/ledger_page.py` makes one web page of every format's ledger, which `.github/workflows/ledger.yml` publishes.

## Gotchas

- `cargo build` and `cargo test` don't check the proofs. Only `cargo verus verify` does
  (see [`AGENTS.md`](AGENTS.md) for the commands). Code can compile and still be unproven.
- Proof-only items (`spec fn`, `proof fn`) disappear from normal builds. That is why so many
  imports carry `#[cfg(verus_only)]`.
- A document can be well-formed XML and still be refused: the expansion budget and the size limits
  are separate answers from "not well-formed". So is "unsupported": Pruvo met something it does
  not read, and says nothing about whether the document is well-formed.
- For where the plan stands, see the roadmap in [`README.md`](README.md).
- Pruvo only checks well-formedness; it does not validate against a DTD. A document that
  breaks a DTD's validity rules but is well-formed is accepted. Some features are out of
  scope: external entities and XML 1.1, for example. For those, the plan is a defined
  rejection with a named rule rather than a guess. The rule for a reference the tree
  cannot read, such as one to an external entity, is already specified and checked
  (`OUT-OF-SCOPE-UNREAD-ENTITY`, an "unsupported" answer).
