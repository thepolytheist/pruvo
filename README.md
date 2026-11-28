# Pruvo

**A formally specified, machine-checked XML parser in Rust, and a repeatable method for building trustworthy specifications.**

> **Status:** Planning / Phase 0. Nothing here is usable yet.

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

## Planned layout

| Directory | Contents |
|---|---|
| `spec/` | Verus spec + executable reference interpreter |
| `parser/` | Verified implementation (`#![forbid(unsafe_code)]`) |
| `ffi/` | Unverified C ABI shim (libxml2-compatible subset) |
| `oracle/` | Conformance harness + Docker images for libxml2 / expat / Xerces-C |
| `ledger/` | Classified disagreement records |
| `fuzz/` | Grammar- and mutation-based differential fuzzing |
| `docs/` | Traceability matrix, decision records, method guide |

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

- [ ] Verus vs. Lean 4 (decided after a week-1 spike)
- [ ] Error-agreement strength for v1: same rule ID, or reject-only?
- [ ] Second format (JSON, TOML 1.0, or a URI subset)
- [ ] License (likely MIT OR Apache-2.0)

## License

Not yet chosen. See open decisions above.
