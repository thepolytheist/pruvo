# Pruvo

[![CI](https://github.com/thepolytheist/pruvo/actions/workflows/ci.yml/badge.svg)](https://github.com/thepolytheist/pruvo/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![agent ready](https://masonemery.com/ready/thepolytheist/pruvo/badge.svg)](https://masonemery.com/ready/thepolytheist/pruvo)

**A formally specified, machine-checked XML parser in Rust, and a repeatable method for building trustworthy specifications.**

> **Status:** The XML spec is complete for the v1 scope, and the Rust parser is proven to give
> the spec's outcome for every input within its size limits
> ([decision 0022](formats/xml/docs/0022-parse-sizes.md)), with its work bounded. On the W3C
> conformance suite, every in-scope verdict and canonical output agrees or is explained in the
> [ledger](formats/xml/ledger/README.md) ([formats/xml/docs/conformance.md](formats/xml/docs/conformance.md)).
>
> The parser can be used from the command line ([Try it](#try-it)), through a libxml2-compatible
> C interface ([formats/xml/ffi/README.md](formats/xml/ffi/README.md)), and under an unmodified lxml
> ([formats/xml/docs/lxml.md](formats/xml/docs/lxml.md)). It is within 2× of libxml2's time on every benchmark, the
> plan's speed target ([formats/xml/docs/bench.md](formats/xml/docs/bench.md)).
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

The method itself (workflow + tooling) is being written up in the [method guide](docs/method/README.md) and has been applied to three more formats, JSON, TOML and YAML, to test whether it generalizes.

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

Each format has its own directory under `formats/`, with the same shape
([decision 0016](docs/decisions/0016-format-roadmap.md)).

| Directory | Contents |
|---|---|
| `core/` | What the formats share: grammar combinators, with and without the text around a match, algorithms written as machines, UTF-8 decoding, the generic matcher and its lemmas |
| `formats/xml/` | XML 1.0 and Namespaces, the first format: its spec (`spec/`), verified parser (`parser/`), decision records and reports (`docs/`), ledger and fuzzing, and what only XML has: the libxml2-compatible C interface (`ffi/`), the `LD_PRELOAD` library behind the lxml demo (`preload/`), `pruvo-xmllint` (`cli/`), the reference parsers and conformance harness (`oracle/`), and benchmarks (`bench/`) |
| `formats/json/` | JSON (RFC 8259), the second format: its spec, verified parser, differential fuzzing, decision records and ledger |
| `formats/toml/` | TOML 1.1.0, the third format: its spec, verified parser, differential fuzzing, decision records and ledger |
| `formats/yaml/` | YAML 1.2.2, the fourth format: its spec, verified parser, differential fuzzing, decision records and ledger |
| `formats/html/` | HTML (the WHATWG standard), the fifth format: its scope, the spec of its tokenizer and tree builder, the verified parser, differential fuzzing, decision records and ledger |
| `formats/cbor/` | CBOR (RFC 8949), the sixth format and the first binary one: its spec, with a proven checker that runs it, fuzzing, decision records and ledger. It has no parser |
| `docs/` | Plan, method guide, the decision records that formats share, and the shape of the claims files (`claims.schema.json`), and [checks of outside parsers](docs/parser-checks/README.md) (`parser-checks/`) |
| `scripts/` | Pinned installers for Verus, libxml2 and the W3C, JSON, TOML, YAML and HTML test suites, and the other formats' reference parsers; the lxml demo, benchmarks, release archives, the ledger's web page, repository checks, and the check of an outside parser against Pruvo's |
| `src/` | The `pruvo` facade crate, which re-exports the XML spec |
| `tests/` | Repository-wide checks: pins, and this table |

Every external version and checksum (W3C documents, test suite, Verus, Rust, reference
libraries, CI actions) is pinned in [PINS.md](PINS.md).

## Try it

`pruvo-xmllint` parses with the verified parser and takes xmllint's options; those out of
v1's scope are refused ([decision 0025](formats/xml/docs/0025-xmllint-cli.md)).

```bash
cargo install --git https://github.com/thepolytheist/pruvo pruvo-xml-cli
pruvo-xmllint doc.xml            # writes doc.xml back as xmllint --noent --nocdata --dropdtd does
pruvo-xmllint --noout doc.xml    # only checks it; a rejection names the rule it breaks
```

## Use a parser in Rust

The JSON, TOML, YAML, XML and HTML parsers have [releases](https://github.com/thepolytheist/pruvo/releases), all of them
pre-releases. Pin one by its tag, `<format>-v<version>`:

```toml
pruvo-json = { git = "https://github.com/thepolytheist/pruvo", tag = "json-v0.1.1" }
```

Read the format's claims file first: [JSON](formats/json/claims.json), [TOML](formats/toml/claims.json),
[YAML](formats/yaml/claims.json), [XML](formats/xml/claims.json) or [HTML](formats/html/claims.json). It
says, for people and programs, what is proven of which function, what is trusted, and what can go wrong. A release is
a signed source archive of one format, whose proofs anyone can check again ([decision
0034](docs/decisions/0034-claims-and-releases.md)). No version is supported for production use yet
([SECURITY.md](SECURITY.md)).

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
scripts/fetch-xmlts.sh                               # W3C test suite into formats/xml/oracle/xmlts/
```

See [CONTRIBUTING.md](CONTRIBUTING.md) for the PR rules, [AGENTS.md](AGENTS.md) for the
full command list and the rules for changing the spec, and [formats/xml/oracle/README.md](formats/xml/oracle/README.md)
for running libxml2, expat and Xerces-C.

## Roadmap

Weeks are the plan's estimates ([docs/plan.md](docs/plan.md)).

| Week | Milestone | Status |
|---|---|---|
| 1 | G0: proof stack decided, references pinned, CI green | Done |
| 5 | G1: executable spec complete for v1 scope | Done |
| ~10 | **M2 (G2): spec + validation ledger published** | The suite run and fuzzing campaigns are in this repository, and every format's ledger is on [one page](https://thepolytheist.github.io/pruvo/ledger/); the report is not published yet |
| ~20 | G3: verified parser (soundness + completeness against the spec) | Done, with exact error agreement and a proven work bound |
| ~26 | G4: drop-in demo, benchmarks, continuous fuzzing | Done: the [lxml demo](formats/xml/docs/lxml.md) has documented results, every [benchmark](formats/xml/docs/bench.md) is within 2× of libxml2, and fuzzing runs daily |
| ~30 | Method guide + second format | JSON's [first milestone](formats/json/docs/0001-scope.md) reached: spec, proven parser, strict profile, conformance suite, differential fuzzing and the [effort beside XML's](formats/json/docs/0003-effort.md). The [method guide](docs/method/README.md) is written, with [templates](docs/method/templates/README.md) |

After JSON came TOML, whose [first milestone](formats/toml/docs/0001-scope.md) is reached too: spec,
proven parser, conformance suite, differential fuzzing and [effort](formats/toml/docs/0003-effort.md).
Then came YAML, whose [first milestone](formats/yaml/docs/0001-scope.md), reading a text, is reached as
well: spec, [proven parser](formats/yaml/docs/0002-theorems.md), the YAML test suite, differential
[fuzzing](formats/yaml/fuzz/README.md) and [effort](formats/yaml/docs/0003-effort.md). Its second
milestone, [values](formats/yaml/docs/0004-values-scope.md), is reached too, with a
[proven loader](formats/yaml/docs/0005-values-theorems.md). HTML is next, and its
[scope](formats/html/docs/0001-scope.md) is settled. It is an algorithm and not a grammar, so it is specified
as a [machine](docs/decisions/0033-algorithms-as-machines.md). The
[tokenizer](formats/html/docs/0002-theorems.md) is specified and proven, passes html5lib-tests, and is
[compared](formats/html/fuzz/README.md) with four others, which completes HTML's first milestone
([effort](formats/html/docs/0003-effort.md)). Its second milestone, the page's tree, is reached too: a
[parser proven](formats/html/docs/0004-tree-theorems.md) to give exactly the specified tree and errors, with
bounds on its work and on the tree's size, passes the Web Platform Tests and is
[compared](formats/html/fuzz/README.md#the-trees) with the same four
([effort](formats/html/docs/0005-effort.md)). Two
features [left for later](formats/html/docs/0006-patch-and-select-scope.md), patching with `<template for>` and
`<selectedcontent>`, are specified and proven as well
([decision 0016](docs/decisions/0016-format-roadmap.md)).

CBOR is the sixth format and the first binary one, and its first milestone is reached. Its [scope](formats/cbor/docs/0001-scope.md) is a
specification and a ledger of what other parsers do; whether to build a parser is left open. The specification is
written, its [theorems](formats/cbor/docs/0002-theorems.md) are proven, and a proven checker runs it. It is
[compared](formats/cbor/fuzz/README.md) with five other parsers, two of them verified, and the
[ledger](formats/cbor/ledger/README.md) explains every difference ([effort](formats/cbor/docs/0003-effort.md)).

## Open decisions

- [x] Proof stack: Verus ([decision 0001](docs/decisions/0001-proof-stack.md))
- [x] Error agreement for v1: exact, the same rule ID as the spec ([decision 0017](formats/xml/docs/0017-phase3-theorems.md))
- [x] Second format: JSON ([decision 0016](docs/decisions/0016-format-roadmap.md))
- [x] Third format: TOML 1.1.0, then YAML 1.2.2 ([decision 0016](docs/decisions/0016-format-roadmap.md))
- [x] Sixth format: CBOR, its specification first ([scope](formats/cbor/docs/0001-scope.md))
- [ ] Whether CBOR gets a parser
- [x] License: MIT

## License

[MIT](LICENSE).
