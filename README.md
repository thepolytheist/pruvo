# Pruvo

[![CI](https://github.com/thepolytheist/pruvo/actions/workflows/ci.yml/badge.svg)](https://github.com/thepolytheist/pruvo/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![agent ready](https://masonemery.com/ready/thepolytheist/pruvo/badge.svg)](https://masonemery.com/ready/thepolytheist/pruvo)

**A repeatable method for building specifications you can trust, and parsers proven against them.**

Pruvo is the method. The specifications and parsers in this repository are what it has been applied to
so far: XML first, then JSON, TOML, YAML, HTML and CBOR. To use it on a standard of your own, start with the
[method guide](docs/method/README.md) and its [templates](docs/method/templates/README.md).

> **Status:** The method guide is written, and nobody outside Pruvo has tried it yet. Six formats have gone
> through the method ([below](#what-it-has-been-applied-to)). See the [roadmap](#roadmap) for what is done
> and what is left.

## Why

AI agents have made code and proofs cheap. The scarce part is a specification you can trust: a proof shows that
code matches its specification, and nothing shows in the same way that the specification matches the standard.
Pruvo is a repeatable way to produce a specification that deserves the proof, and then to prove a parser
correct against it.

## The method

1. Fix the scope: which version of the standard, and what happens to everything else.
2. Write an executable specification in the standard's own shape, one definition for each rule.
3. Test it against things you did not write: the official test suite, independent parsers, and a fuzzer.
4. Explain every disagreement in a public ledger. The standard's text decides, not the majority.
5. Write down what will be proven, have a person review it, and freeze it.
6. Prove the code against the specification, and check that each proof can fail.
7. Say what is still trusted.

The [guide](docs/method/README.md) has the steps in full, each with real cases from the formats below. The
specifications and proofs here are written in [Verus](https://github.com/verus-lang/verus), but the guide
doesn't require you to know it.

## What it has been applied to

| Format | Standard | What exists | Scope |
|---|---|---|---|
| [XML](formats/xml/) | XML 1.0 (Fifth Edition), Namespaces in XML 1.0 (Third Edition) | Specification and proven parser | [Plan, section 2](docs/plan.md#2-scope) |
| [JSON](formats/json/) | RFC 8259 | Specification, proven parser, and a proven check for I-JSON | [Record](formats/json/docs/0001-scope.md) |
| [TOML](formats/toml/) | TOML 1.1.0 | Specification and proven parser | [Record](formats/toml/docs/0001-scope.md) |
| [YAML](formats/yaml/) | YAML 1.2.2 | Specification, proven parser, and a proven loader for its values | [Record](formats/yaml/docs/0001-scope.md) |
| [HTML](formats/html/) | The WHATWG standard, parsing | Specification and proven parser | [Record](formats/html/docs/0001-scope.md) |
| [CBOR](formats/cbor/) | RFC 8949 | Specification and a proven checker, no parser | [Record](formats/cbor/docs/0001-scope.md) |
| [MessagePack](formats/msgpack/) | `spec.md` of msgpack/msgpack | A proposed scope, nothing else yet | [Record](formats/msgpack/docs/0001-scope.md) |

Each proven parser gives the outcome its specification gives for every input within its stated limits, with its
work bounded. Anything out of a format's scope gets a defined answer, never undefined behavior. Every format
has a public [validation ledger](https://thepolytheist.github.io/pruvo/ledger/), which explains each
disagreement with the test suites and with other parsers.

XML was the test case the method was worked out on, so it has the most around it: a
[conformance report](formats/xml/docs/conformance.md) for the W3C suite, a
[libxml2-compatible C interface](formats/xml/ffi/README.md), a [demo](formats/xml/docs/lxml.md) under an
unmodified lxml, a [command line](#try-it), and [benchmarks](formats/xml/docs/bench.md) within 2× of libxml2's time.
The formats after it test whether the method carries over.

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
| `formats/msgpack/` | MessagePack, proposed as the seventh format: its scope record |
| `docs/` | Plan, method guide, the decision records that formats share, and the shape of the claims files (`claims.schema.json`), and [checks of outside parsers](docs/parser-checks/README.md) (`parser-checks/`) |
| `scripts/` | Pinned installers for Verus, libxml2 and the W3C, JSON, TOML, YAML and HTML test suites, and the other formats' reference parsers; the lxml demo, benchmarks, release archives, the ledger's web page, repository checks, and the check of an outside parser against Pruvo's |
| `src/` | The `pruvo` facade crate, which re-exports the XML spec |
| `tests/` | Repository-wide checks: pins, and this table |

Every external version and checksum (W3C documents, test suite, Verus, Rust, reference
libraries, CI actions) is pinned in [PINS.md](PINS.md).

## Try it

`pruvo-xmllint` parses XML with the verified parser and takes xmllint's options; those out of
XML's scope are refused ([decision 0025](formats/xml/docs/0025-xmllint-cli.md)).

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

The [plan](docs/plan.md) proves the method out on XML first, then packages it and applies it to more formats.
Gates G0 to G4 are XML's. Weeks are the plan's estimates.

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
[proven loader](formats/yaml/docs/0005-values-theorems.md). HTML came next, with its own
[scope](formats/html/docs/0001-scope.md). It is an algorithm and not a grammar, so it is specified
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

MessagePack is proposed as the seventh format. Its [scope](formats/msgpack/docs/0001-scope.md) asks for a specification
and a proven parser, whose bound on allocation would rule out a failure that several MessagePack decoders have had.

## Open decisions

- [x] Proof stack: Verus ([decision 0001](docs/decisions/0001-proof-stack.md))
- [x] Error agreement for v1: exact, the same rule ID as the spec ([decision 0017](formats/xml/docs/0017-phase3-theorems.md))
- [x] Second format: JSON ([decision 0016](docs/decisions/0016-format-roadmap.md))
- [x] Third format: TOML 1.1.0, then YAML 1.2.2 ([decision 0016](docs/decisions/0016-format-roadmap.md))
- [x] Sixth format: CBOR, its specification first ([scope](formats/cbor/docs/0001-scope.md))
- [ ] Whether CBOR gets a parser
- [ ] Seventh format: MessagePack, with a proven parser ([proposed scope](formats/msgpack/docs/0001-scope.md))
- [x] License: MIT

## License

[MIT](LICENSE).
