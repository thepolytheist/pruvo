# Pruvo

[![CI](https://github.com/thepolytheist/pruvo/actions/workflows/ci.yml/badge.svg)](https://github.com/thepolytheist/pruvo/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![agent ready](https://masonemery.com/ready/thepolytheist/pruvo/badge.svg)](https://masonemery.com/ready/thepolytheist/pruvo)

**A formally specified, machine-checked XML parser in Rust, and a repeatable method for building trustworthy specifications.**

> **Status:** Phase 1 (the executable spec) is done for the v1 scope: XML 1.0 and Namespaces
> well-formedness, entity expansion with a resource budget, normalization, the document model
> and its canonical form, each with a checker proven equal to it in
> [Verus](docs/decisions/0001-proof-stack.md). The spec reads a document from its bytes:
> detection, UTF-8 and UTF-16 decoding, and the encoding declaration's agreement with the bytes
> ([decision 0014](docs/decisions/0014-encoding-layer.md)); the conformance run passes it bytes, and
> [ledger 0026](ledger/0026.md) is closed. Phase 2 has started: on the W3C conformance
> suite, every in-scope verdict and canonical output agrees or is explained in the
> [ledger](ledger/README.md) ([docs/conformance.md](docs/conformance.md)). The verified parser
> (Phase 3, [decision 0018](docs/decisions/0018-parser-architecture.md)) is proven to give the
> spec's outcome for any input within its size limits, with its work bounded, and it can be
> tried from the command line ([Try it](#try-it)). The full plan is in
> [docs/plan.md](docs/plan.md).

## Why

AI agents have made code and proofs cheap. The scarce part is a specification you can trust. Pruvo shows a repeatable way to produce one, using XML 1.0 + Namespaces as the test case, and then proves a Rust parser correct against it.

## Goals

The project is proven out when all four of these exist and hold together:

1. **An executable formal spec** of XML 1.0 (Fifth Edition) + Namespaces in XML 1.0 (Third Edition), written in [Verus](https://github.com/verus-lang/verus), that anyone can run as an oracle.
2. **A public validation ledger** showing the spec agrees with the W3C XML Conformance Test Suite and with libxml2, expat and Xerces-C under differential fuzzing, with every disagreement classified.
3. **A Rust parser with machine-checked proofs** of memory safety, no panics, termination, bounded resource use, and functional equivalence to the spec.
4. **A drop-in demo**: a libxml2-compatible C API subset that runs a real downstream test suite (target: lxml).

The method itself (workflow + tooling) will be documented and applied to a second format to show it generalizes.

## Scope (v1)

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

| Directory | Contents |
|---|---|
| `spec/` | Verus spec + executable reference interpreter |
| `parser/` | Verified implementation (`#![forbid(unsafe_code)]`) |
| `ffi/` | Unverified C ABI shim (libxml2-compatible subset) |
| `preload/` | `LD_PRELOAD` library that puts the verified parser under a stock libxml2 (the lxml demo) |
| `cli/` | `pruvo-xmllint`, an xmllint-compatible command line |
| `oracle/` | Conformance harness + Docker images for libxml2 / expat / Xerces-C |
| `ledger/` | Classified disagreement records |
| `fuzz/` | Grammar- and mutation-based differential fuzzing |
| `docs/` | Plan, traceability matrix, decision records, method guide |
| `scripts/` | Pinned installers for Verus and the W3C test suite; readiness check |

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

| Week | Milestone |
|---|---|
| 1 | G0: proof stack decided, references pinned, CI green |
| 5 | G1: executable spec complete for v1 scope |
| ~10 | **M2: spec + validation ledger published** |
| ~20 | G3: verified parser (soundness + completeness against the spec) |
| ~26 | G4: drop-in demo, benchmarks, continuous fuzzing |
| ~30 | Method guide + second format |

## Open decisions

- [x] Proof stack: Verus ([decision 0001](docs/decisions/0001-proof-stack.md))
- [ ] Error-agreement strength for v1: same rule ID, or reject-only?
- [ ] Second format (JSON, TOML 1.0, or a URI subset)
- [x] License: MIT

## License

[MIT](LICENSE).
