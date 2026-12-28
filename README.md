# Pruvo

[![CI](https://github.com/thepolytheist/pruvo/actions/workflows/ci.yml/badge.svg)](https://github.com/thepolytheist/pruvo/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![agent ready](https://masonemery.com/ready/thepolytheist/pruvo/badge.svg)](https://masonemery.com/ready/thepolytheist/pruvo)

**A formally specified, machine-checked XML parser in Rust, and a repeatable method for building trustworthy specifications.**

> **Status:** The XML spec is complete for the v1 scope, and the Rust parser is proven to give
> the spec's outcome for every input within its size limits
> ([decision 0022](docs/decisions/0022-parse-sizes.md)), with its work bounded. On the W3C
> conformance suite, every in-scope verdict and canonical output agrees or is explained in the
> [ledger](ledger/README.md) ([docs/conformance.md](docs/conformance.md)).
>
> The parser can be used from the command line ([Try it](#try-it)), through a libxml2-compatible
> C interface ([ffi/README.md](ffi/README.md)), and under an unmodified lxml
> ([docs/lxml.md](docs/lxml.md)). Current work is speed: the target is within 2× of libxml2 on
> every benchmark, and it is not there yet ([docs/bench.md](docs/bench.md)).
>
> JSON, the second format, has a spec and a parser proven to give the spec's outcome for every
> input, in linear work, and a proven check for its strict profile, I-JSON
> ([theorems](formats/json/docs/0002-theorems.md)). It agrees with three independent parsers on
> millions of texts, or the [ledger](formats/json/ledger/README.md) says why not
> ([fuzzing](formats/json/fuzz/README.md)). See the [roadmap](#roadmap) for what is done and what
> is left.

## Why

AI agents have made code and proofs cheap. The scarce part is a specification you can trust. Pruvo shows a repeatable way to produce one, using XML 1.0 + Namespaces as the test case, and then proves a Rust parser correct against it.

## Goals

The project is proven out when all four of these exist and hold together:

1. **An executable formal spec** of XML 1.0 (Fifth Edition) + Namespaces in XML 1.0 (Third Edition), written in [Verus](https://github.com/verus-lang/verus), that anyone can run as an oracle.
2. **A public validation ledger** showing the spec agrees with the W3C XML Conformance Test Suite and with libxml2, expat and Xerces-C under differential fuzzing, with every disagreement classified.
3. **A Rust parser with machine-checked proofs** of memory safety, no panics, termination, bounded resource use, and functional equivalence to the spec.
4. **A drop-in demo**: a libxml2-compatible C API subset that runs a real downstream test suite (target: lxml).

The method itself (workflow + tooling) is being written up in the [method guide](docs/method/README.md) and has been applied to two more formats, JSON and TOML, to test whether it generalizes.

## Scope (v1)

This is the scope for XML. JSON's is in its own [scope record](formats/json/docs/0001-scope.md).

**In scope**
- XML 1.0 Fifth Edition well-formedness, non-validating processing
- Internal DTD subset: entity declarations, attribute defaults and normalization
- General and parameter entity expansion (internal), character references
- Namespaces in XML 1.0 (Third Edition)
- UTF-8 and UTF-16 (BOM / declaration detection)
- Output: an Infoset-subset tree plus a canonical serialization

**Out of scope** (roadmap): DTD validation, external entities and external DTDs (rejected by default, which is also the XXE-safe posture), XML 1.1, XInclude, XPath, XSLT, schemas, HTML, legacy encodings, full libxml2 API parity.

Anything out of scope produces a **defined, spec-level rejection**, never undefined behavior.

## Repository layout

XML's files are at the root for now. Each later format has its own directory under `formats/`
([decision 0016](docs/decisions/0016-format-roadmap.md)).

| Directory | Contents |
|---|---|
| `core/` | What the formats share: grammar combinators, with and without the text around a match, UTF-8 decoding, the generic matcher and its lemmas |
| `spec/` | XML's Verus spec, with an executable checker proven equal to it |
| `parser/` | XML's verified parser (`#![forbid(unsafe_code)]`) |
| `ffi/` | Unverified C ABI shim (libxml2-compatible subset) |
| `preload/` | `LD_PRELOAD` library that puts the verified parser under a stock libxml2 (the lxml demo) |
| `cli/` | `pruvo-xmllint`, an xmllint-compatible command line |
| `formats/json/` | JSON (RFC 8259): its spec, verified parser, differential fuzzing, decision records and ledger |
| `formats/toml/` | TOML 1.1.0, the third format: its spec, verified parser, differential fuzzing, decision records and ledger |
| `formats/yaml/` | YAML 1.2.2, the fourth format: its spec, what its parser must prove, decision records and ledger; no parser yet |
| `oracle/` | Conformance harness + Docker images for libxml2 / expat / Xerces-C |
| `ledger/` | XML's classified disagreement records |
| `fuzz/` | XML's grammar- and mutation-based differential fuzzing |
| `bench/` | Benchmarks against libxml2 |
| `docs/` | Plan, method guide, traceability matrix, decision records, and the conformance, lxml and benchmark reports |
| `scripts/` | Pinned installers for Verus, libxml2 and the W3C, JSON and TOML test suites, and JSON's and TOML's reference parsers; the lxml demo, benchmarks and repository checks |
| `src/` | The `pruvo` facade crate, which re-exports the XML spec |
| `tests/` | Repository-wide checks: pins, and this table |

Every external version and checksum (W3C documents, test suite, Verus, Rust, reference
libraries, CI actions) is pinned in [PINS.md](PINS.md).

## Try it

`pruvo-xmllint` parses with the verified parser and takes xmllint's options; those out of
v1's scope are refused ([decision 0025](docs/decisions/0025-xmllint-cli.md)).

```bash
cargo install --git https://github.com/thepolytheist/pruvo pruvo-cli
pruvo-xmllint doc.xml            # writes doc.xml back as xmllint --noent --nocdata --dropdtd does
pruvo-xmllint --noout doc.xml    # only checks it; a rejection names the rule it breaks
```

## Development

Requirements: [rustup](https://rustup.rs) (it installs the pinned Rust 1.100.0 from
`rust-toolchain.toml`), and for verification an x86_64 Linux machine. Docker is only needed
for the reference parsers.

```bash
git config core.hooksPath .githooks                  # pre-commit: fmt, clippy, pins test
cargo test --workspace                               # unit and repo-wide tests
cargo clippy --workspace --all-targets -- -D warnings
scripts/install-verus.sh                             # pinned Verus into .verus/
export PATH="$PWD/.verus/verus-x86-linux:$PATH"
cargo verus verify --workspace                       # check all proofs
scripts/fetch-xmlts.sh                               # W3C test suite into oracle/xmlts/
```

See [CONTRIBUTING.md](CONTRIBUTING.md) for the PR rules, [AGENTS.md](AGENTS.md) for the
full command list and the rules for changing the spec, and [oracle/README.md](oracle/README.md)
for running libxml2, expat and Xerces-C.

## Roadmap

Weeks are the plan's estimates ([docs/plan.md](docs/plan.md)).

| Week | Milestone | Status |
|---|---|---|
| 1 | G0: proof stack decided, references pinned, CI green | Done |
| 5 | G1: executable spec complete for v1 scope | Done |
| ~10 | **M2 (G2): spec + validation ledger published** | The suite run, fuzzing campaigns and ledger are in this repository; the ledger site and report are not published yet |
| ~20 | G3: verified parser (soundness + completeness against the spec) | Done, with exact error agreement and a proven work bound |
| ~26 | G4: drop-in demo, benchmarks, continuous fuzzing | In progress: the [lxml demo](docs/lxml.md), [benchmarks](docs/bench.md) and continuous fuzzing are running; the 2× speed target is not met |
| ~30 | Method guide + second format | JSON's [first milestone](formats/json/docs/0001-scope.md) reached: spec, proven parser, strict profile, conformance suite, differential fuzzing and the [effort beside XML's](formats/json/docs/0003-effort.md). The [method guide](docs/method/README.md) is written, with [templates](docs/method/templates/README.md) |

After JSON came TOML, whose [first milestone](formats/toml/docs/0001-scope.md) is reached too: spec,
proven parser, conformance suite, differential fuzzing and [effort](formats/toml/docs/0003-effort.md).
Next is YAML (under way: its [spec and theorem statements](formats/yaml/docs/0002-theorems.md) are
written, its parser is not), then HTML
([decision 0016](docs/decisions/0016-format-roadmap.md)).

## Open decisions

- [x] Proof stack: Verus ([decision 0001](docs/decisions/0001-proof-stack.md))
- [x] Error agreement for v1: exact, the same rule ID as the spec ([decision 0017](docs/decisions/0017-phase3-theorems.md))
- [x] Second format: JSON ([decision 0016](docs/decisions/0016-format-roadmap.md))
- [x] Third format: TOML 1.1.0, then YAML 1.2.2 ([decision 0016](docs/decisions/0016-format-roadmap.md))
- [x] License: MIT

## License

[MIT](LICENSE).
