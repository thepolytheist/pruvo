# 0016: The format roadmap after XML

- **Status:** Accepted 2026-12-27, amended the same day: the split is done in two parts, with JSON
  between them (section 2; both done), JSON has one verified implementation, JSON's edges are settled by its
  scope record ([formats/json 0001](../../formats/json/docs/0001-scope.md)), and the third
  format is TOML 1.1.0, with YAML 1.2.2 after it (section 1). The amendments are marked in the text.
- **Date:** 2026-12-09
- **Plan step:** Phase 5 (plan §8): package the method and apply it to more formats. Recorded
  now, while the XML spec is still being validated (Phase 2), so that the work before and during
  the XML parser (Phase 3) does not make the later formats harder.

## Context

Plan §8.3 asks for "a second, smaller format" (JSON, TOML or URIs) to show that the method
generalizes: the effort of the full pipeline the second time is the evidence. Beyond that
measurement, Pruvo's value grows with formats whose parsers disagree and whose disagreements
matter. Two such formats are larger than XML in different ways:

- **YAML 1.2.2** (2021-10-01) is a grammar, but its productions are parameterized by an
  indentation `n` and a context `c` (`s-indent(n)`, `l+block-mapping(n)`, ...), about 211 of
  them. Most deployed parsers implement YAML 1.1, so 1.1/1.2 differences are common. Aliases are
  YAML's billion-laughs attack. The yaml-test-suite gives expected event streams.
- **HTML** (WHATWG Living Standard) defines parsing as an algorithm, not a grammar: a tokenizer
  state machine (about 80 states) and tree construction (about 23 insertion modes, the adoption
  agency algorithm, foster parenting, foreign content). It never rejects: every input gives a
  tree and a list of parse errors. It has no versions, only dated snapshots. The html5lib-tests
  give expected trees, and divergence between parsers is a known source of sanitizer bypasses
  (mutation XSS).

Much of the repository is not XML-specific: the grammar combinators (`spec/src/grammar.rs`),
the matchers and their lemmas (`interp/ends.rs`, `interp/wends.rs`, `interp/grammar.rs`), the
depth and fixpoint machinery for recursive productions (`interp/depth.rs`, decision 0004), the
uniqueness proofs (`interp/unique.rs`), the budget patterns behind T4, the differential runner
and minimizer (`fuzz/grammar/`), the ledger schema and the review rules of `AGENTS.md`. But the
layout assumes one format: one `spec/` crate, one `Rule` enum, one data model, one oracle
contract (`accept + canonical tree | reject`), one ledger numbering.

## Decision

### 1. Order

1. **XML** to the end of Phase 3: the verified parser (T1–T7). Reached with #216. *Amended:* JSON
   starts now, beside the rest of Phase 4 (gate G4's 2× target), and does not wait for it.
2. **JSON** (RFC 8259) as the measured second format (plan §8.3): small, with a known suite
   (JSONTestSuite) and many reference parsers that disagree on the edges the RFC leaves open
   (duplicate names, number range, lone surrogates, a leading BOM). Its effort, measured against
   XML's, is the evidence the plan asks for. *Amended:* JSON is much smaller than XML, so a lower
   total alone shows little. What is recorded is pull requests, proof lines per grammar rule, and
   how much of the core was reused unchanged. XML's baseline is 131 merged pull requests for the
   spec and its validation (#3 to #133) and 74 for the parser (#144 to #217). The result is
   [JSON 0003](../../formats/json/docs/0003-effort.md).
3. **TOML 1.1.0 or YAML 1.2.2** as the third, chosen by a decision record at the end of JSON
   with these criteria: TOML is small and gives a third effort measurement; YAML is larger and of
   more use to the people who rely on Pruvo's ledger, and it tests the parameterized grammars of
   section 3.3. Whichever is not chosen stays on the roadmap.
   *Amended:* TOML 1.1.0 has replaced 1.0.0. The record also weighs what others have verified
   since: NASA JPL's [L4YAML](https://nasa-jpl.github.io/L4YAML/) states soundness and
   completeness for a YAML 1.2.2 parser in Lean.
   *Decided 2026-12-27 by Mason:* TOML first, then YAML. TOML can start on the core as it is, and
   its 107 grammar rules, against JSON's 22, test whether the lower effort holds for a larger
   format. YAML first needs section 3's items 3 and 9. TOML's scope is in
   [formats/toml 0001](../../formats/toml/docs/0001-scope.md).
   *Accepted 2026-12-28 (#295):* YAML's scope is in
   [formats/yaml 0001](../../formats/yaml/docs/0001-scope.md). It changes when items 3 and 9 are
   needed, as marked there.
4. **HTML** after that, as its own decision, once the algorithm layer of section 3.2 exists. It
   is the strongest test of the claim that Pruvo is a discipline and not a grammar toolkit,
   because it reuses the method and tooling more than the spec machinery.
   *Accepted 2026-12-29 (#312):* HTML's scope is in [formats/html 0001](../../formats/html/docs/0001-scope.md),
   before the algorithm layer, whose own record follows it. It changes items 2, 4 and 9 of section 3, as
   marked there.
5. *Accepted 2027-01-01 (#337):* **CBOR** (RFC 8949), the first binary format. Its scope is in
   [formats/cbor 0001](../../formats/cbor/docs/0001-scope.md). It is for a specification with a
   proven checker, and leaves the parser open, which departs from section 3's item 11.
6. *Proposed 2027-01-02:* **MessagePack**, the second binary format. Its scope is in
   [formats/msgpack 0001](../../formats/msgpack/docs/0001-scope.md). It is for a specification and a proven parser, without a
   separate checker, as item 11 says.

URIs (RFC 3986), named by plan §8.3, are not dropped; they stay a candidate for a small format
when one is needed.

### 2. Repository layout

One repository (a monorepo), reorganized in two parts (plan §8.2, "extract the reusable
tooling"). *Amended:* this record first had the whole split before JSON.

1. **Before JSON: the shared core only.** `spec/src/grammar.rs` and `spec/src/interp/`'s `ends.rs`,
   `wends.rs`, `grammar.rs` and `depth.rs` (2,958 lines) move to `pruvo-core`. `pruvo-spec`
   re-exports them under their old paths, so no import changes. Done on 2026-12-27, in `core/`
   at the root for now; it moves to `crates/` with part 2. Three proofs in `spec/src/interp/`
   went over their resource limit after the move and now have a solver run of their own, and one in
   the parser (`typematch::lemma_m_tag`) is split into smaller lemmas; expect more of these in
   part 2.
   JSON starts in `formats/json/`, and what else it shares (the general lemmas of
   `interp/unique.rs`) moves to the core when it uses it, as the definition of UTF-8 decoding did
   (`core/src/utf8.rs`).
2. **After gate G4: XML's own files**, to `formats/xml/`. The spec and the parser are about 197,000
   lines, and Phase 4's speed work changes them daily; moving them under it would only cause
   conflicts. Until then XML stays at the root of the repository.
   Done on 2026-12-28, after G4 was met: `spec/`, `parser/`, `ffi/`, `preload/`, `cli/`, `oracle/`,
   `ledger/`, `fuzz/` and `bench/` moved to `formats/xml/` as they were, and so did XML's reports,
   traceability matrix and own decision records, to `formats/xml/docs/`. The records kept their
   numbers, which the code cites, so the two directories share one sequence. 0001, 0003, 0004, 0015,
   this record and 0032 span formats and stay here. The crates took their names of section 4 in the
   pull request after it. `core/` has not moved to `crates/` yet.

The layout both parts lead to:

```
crates/pruvo-core/        combinators, Ends and the matchers, fixpoint/depth, budget patterns
crates/pruvo-algo/        the algorithm layer (section 3.2), when HTML needs it
crates/pruvo-harness/     catalog runner, differential runner, minimizer, ledger tooling
formats/xml/{spec,parser,ffi,oracle,ledger,fuzz,docs}
formats/json/...          the same shape for each format
docs/method/              the method guide (plan §8.1)
docs/decisions/           decisions that span formats; per-format ones under formats/<f>/docs
```

One repository rather than one per format: Verus requires one exact Rust toolchain, upgraded
together with it (`PINS.md`), and one CI checks that a change to the core leaves every format's
proofs green. `pruvo-core` may be published as its own crate once it stops changing, which the
second and third formats will show.

### 3. Refactoring required, and when

*Amended:* where an item says *at the split*, JSON gets its own form of it from the start, in
`formats/json/`, and XML's moves in the second part of the split. Item 1 is done (#141). The core
was also expected to need one change for JSON, since `interp/depth.rs` counts nesting by one marker
character (`<`) and JSON nests in two (`[` and `{`). It did not: JSON's nesting lemmas go through
its values ([JSON 0002](../../formats/json/docs/0002-theorems.md)).

These are the changes the later formats need. Each says when it has to happen; those marked
*before the split* are cheap now and expensive later.

1. **Finish decision 0015** (the windowed matcher) and remove the dense form (its step 3)
   *before the split*, so the core ships one matcher. The lesson of 0015 carries forward: each
   new format designs its checker's cost when its spec is drafted, not after fuzzing finds slow
   inputs.
2. **An algorithm layer** (`pruvo-algo`), *before HTML*: specs written as transition systems
   instead of grammars. A state type, a step function per state or insertion mode transcribed
   step for step from the standard, a run over the input with a termination measure, and the
   lemmas that let a parser refine it (a simulation between the parser's steps and the spec's,
   in place of `is_ends`). The grammar layer stays as it is; HTML's character references and
   JSON-like islands can still use it.
   *Accepted 2026-12-29 (#312):* the layer goes in `core/`, beside the grammar layer, and is first used by HTML's tokenizer.
   *Accepted 2026-12-29 (#314):* its design is [decision 0033](0033-algorithms-as-machines.md). The termination
   measure is in the proofs and not in the layer.
3. **Parameterized productions**, *before YAML*: spec functions with parameters already work
   (`cp_with(a)`, decision 0004), but the matcher's tables are per start position. YAML needs
   them per position and indentation (`n`), bounded by the input, with the cost designed for it.
   This extends the depth tables of decision 0004 and the windows of 0015; its own decision.
   *Amended 2026-12-28 (#295):* no tables, since YAML has one implementation (item 11). What the
   core lacked is combinators that see the text around a match ([decision
   0032](0032-grammars-in-context.md)).
4. **Generic outcomes**, *at the split*: `Rule` and the verdict type become per format. XML,
   JSON, TOML and YAML accept, reject with a rule ID, or stop at a resource limit (XML's
   `ResourceLimit(Limit)`, decisions 0006 and 0008). A limit is not a rejection: it says nothing
   about whether the input is well-formed, so the verdict type and the oracle contract keep it
   apart, and a reference parser's own limits are recorded as limits. HTML always produces a
   tree with a list of parse errors, so its T7 ("error agreement") is "the same errors", and
   out-of-scope features cannot be rejected; scope is cut by input class instead (for example,
   no `<template>`, no foreign content, at first).
   *Accepted 2026-12-29 (#312):* both are in scope from the start of the tree builder. HTML stops at a limit too, and
   what it leaves out gives `Unsupported`, as XML's does ([XML 0031](../../formats/xml/docs/0031-unsupported-outcome.md)).
5. **Generic oracle contract**, *at the split*: `input bytes → canonical output + errors`, with
   a canonical form per format: XML's (decision 0013), RFC 8785 (JCS) for JSON inputs that are
   I-JSON and whose numbers are all exactly representable as IEEE 754 binary64 (JCS writes every
   number as the binary64 value it rounds to, so `1e400`, which I-JSON discourages but allows, has
   no canonical form, and an integer beyond 2^53 that binary64 cannot hold, such as 2^53 + 1,
   would be compared after rounding, hiding real differences between parsers), the yaml-test-suite event stream for YAML, toml-test's JSON
   form for TOML, the html5lib tree dump for HTML. The Docker images and the runner take the
   format as a parameter. JSON's scope decision settles the inputs JCS cannot take: duplicate
   names and lone surrogates (not I-JSON) are rejected with a rule ID or kept by an extended
   canonical form (duplicates in input order, lone surrogates as `\uXXXX`); numbers that are not
   exactly binary64 are rejected with a rule ID or written in a lossless canonical form
   (normalized decimal text) instead of JCS's. *Amended:* settled by JSON's scope record: the base
   spec keeps duplicates, lone surrogates and exact numbers, since RFC 8259 §9 requires a parser to
   accept every text of the grammar, and a strict profile rejects the first two.
6. **Input layer**, *at the split*: decision 0014's detection and decoding become a
   format-neutral stage with per-format policy: XML's declaration agreement, YAML's UTF-8/16/32
   detection, JSON's UTF-8 only, HTML's input stream preprocessing (newline normalization, NUL
   handling) with encoding sniffing out of scope at first.
7. **Ledger per format**, *at the split*: `formats/<f>/ledger/NNNN.md`, numbered per format;
   the 55 XML entries move with their numbers and links rewritten. The classification set stays,
   with `IMPL-BUG:<impl>` covering browsers, and a version difference (YAML 1.1 against 1.2,
   an older WHATWG snapshot) classed as `CONFIG` with the version named.
8. **Pins per format**, *at the split*: each format pins its standard (a WHATWG commit for
   HTML), its test suite (JSONTestSuite, toml-test, yaml-test-suite, html5lib-tests by commit)
   and its reference implementations, all still checked by `tests/pins.rs`.
9. **Resource bounds as a pattern**, *before YAML*: the expansion budget of decisions 0006 and
   0008 and T4a become a reusable pattern in `pruvo-core`. YAML's aliases need the same theorem;
   HTML needs bounds on nesting and on the adoption agency's loops.
   *Amended 2026-12-28 (#295):* before YAML's second milestone. In its first, an alias stays a reference,
   so nothing expands. [YAML 0004](../../formats/yaml/docs/0004-values-scope.md), section 7, shares the
   statement of the bound and not its code (#309).
   *Accepted 2026-12-29 (#312):* HTML also needs a limit on the size of the tree, which can be quadratic in the input.
10. **Rules for agents per format**, *at the split*: `AGENTS.md` keeps the repository-wide rules
    (security boundary, ledger before spec changes, mutation checks, pins, ELI5 guides) and each
    format adds its own. "One `spec fn` per numbered production" is a grammar rule; HTML's is
    "one function per tokenizer state and insertion mode, transcribed step for step".

11. **One implementation per format** (*added by the amendment*). XML has a reference checker and a
    parser, each proven equal to the spec. The checker came first, as the oracle of Phase 2. A
    format small enough to be proven directly, JSON first, has one implementation that is both.

### 4. Names

The crates take the format in their names (`pruvo-xml-spec`, `pruvo-xml`, `pruvo-json-spec`,
...), and the C ABI shims keep theirs (`pruvo-xml-ffi` for libxml2 compatibility). The project
stays Pruvo; the XML parser is `pruvo-xml` ("pruvoxml" in prose).

Done on 2026-12-28 for XML's crates: `pruvo-xml-spec`, `pruvo-xml`, `pruvo-xml-ffi` and
`pruvo-xml-ffi-core`, `pruvo-xml-preload`, `pruvo-xml-cli` and `pruvo-xml-oracle`. The C library had the
name the parser's crate now takes, so it is `libpruvo_xml_ffi`, and C programs link it with
`-lpruvo_xml_ffi`. Its header is still `pruvo_xml.h`, and `libpruvo_preload` and the command
`pruvo-xmllint` keep their names.

## Alternatives considered

- **A repository per format**, sharing `pruvo-core` as a dependency. Cleaner boundaries, but
  every Verus and Rust upgrade has to move in lockstep across repositories, and a change to the
  core cannot be checked against every format in one CI run. Reconsidered once the core is
  stable and published.
- **The whole split before JSON**, as this record first had it. The layout would be even from the
  start, but it moves the files the speed work of gate G4 is changing.
- **Split now**, before the XML parser. The structure would be right earlier, but it moves the
  code the Phase 3 proofs are about to build on, and the core's real boundary is not known until
  a second format uses it.
- **YAML or HTML second.** More useful sooner, but neither is the "smaller format" the plan's
  measurement needs, and each needs refactoring (sections 3.2 and 3.3) that would be designed for
  one format instead of shown on two.
- **HTML as a grammar.** The WHATWG standard is an algorithm; recasting it as a grammar would be
  a reinterpretation that the ledger would then have to defend. Transcribing the algorithm keeps
  Pruvo's rule that the spec follows the standard's own form.

## Consequences

- Until XML's Phase 3 ends, new code in `spec/src/interp/` keeps XML out of the matcher and its
  lemmas, as it mostly does now, so that the split moves files rather than rewrites them.
- Each part of the split is its own set of PRs: moves first, behaviour unchanged, every proof
  and the W3C suite output identical, then the generic outcome, oracle and ledger changes.
- Each later format starts with its own scope decision record, like plan §2 for XML: the
  standard's version or snapshot, what is in scope, and the defined rejection (or, for HTML, the
  input class) for the rest.
- The third format is decided by a record at the end of JSON, and HTML by its own record once
  the algorithm layer has a design.
