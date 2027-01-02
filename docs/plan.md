# XML Parser Spec — Proof-Out Plan

*Step-by-step plan for proving out the specification-engineering approach on XML: implementation, verification, and post-development buy-in. Drafted 2026-11-27.*

> **Note (2027-01-02):** This is the original plan, kept as written apart from updates to what it links. It proves the
> method out on its first format, XML, which is why it reads like a plan for an XML parser. Pruvo is the
> method: see the [guide](method/README.md), and the [README](../README.md) for the formats it has been applied to since.

---

## 1. Thesis and what "proven out" means

**Thesis.** AI agents have made code and proofs cheap. The scarce part is a specification you can trust. This project shows a repeatable way to produce one, using XML 1.0 + Namespaces as the test case, and then proves a Rust parser correct against it.

**The project is proven out when all four of these exist and hold together:**

1. **An executable formal spec** of XML 1.0 (Fifth Edition) + Namespaces in XML 1.0 (Third Edition), written in Verus (Rust), that anyone can run as an oracle.
2. **A public validation ledger** showing the spec agrees with the W3C XML Conformance Test Suite and with libxml2 / expat / Xerces-C under differential fuzzing, with every disagreement classified.
3. **A parser in Rust with machine-checked proofs** of memory safety, no panics, termination, bounded resource use, and functional equivalence to the spec.
4. **A drop-in demo**: a libxml2-compatible C API subset that runs a real downstream test suite (target: lxml).

Plus the **reusable method** (documented workflow + tooling), applied to a second format to show it generalizes.

**Headline milestone (M2, ~week 10):** spec + validation ledger on the W3C suite. That milestone alone is publishable and is the first point to seek outside buy-in.

---

## 2. Scope

**In scope for v1**
- XML 1.0 Fifth Edition well-formedness, non-validating processing.
- Internal DTD subset parsing: entity declarations, attribute defaults/normalization as a non-validating processor must apply them.
- General and parameter entity expansion (internal entities), character references.
- Namespaces in XML 1.0 (Third Edition) — namespace well-formedness and name resolution.
- Encodings: UTF-8 and UTF-16 (with BOM / declaration detection). Others rejected with a defined error.
- Output: a tree (Infoset subset) plus a canonical serialization used for comparison.

**Explicitly out of scope for v1 (roadmap)**
- DTD validation (VCs), external entities and external DTD fetching (rejected by default — this is also the XXE-safe posture).
- XML 1.1, XInclude, XPath, XSLT, XML Schema, RelaxNG, HTML parser, catalogs, legacy encodings.
- Full libxml2 API parity.

Scope rule: anything out of scope must produce a **defined, spec-level rejection**, never undefined behavior.

---

## 3. Phase 0 — Setup and decisions (week 0–1)

| Step | Action | Output / gate |
|---|---|---|
| 0.1 | **IP check.** Confirm the employment agreement permits an open-source side project in this domain (XML parsing is unrelated to EV payments, but confirm in writing). | Written OK or a clear reading of the agreement |
| 0.2 | **Pick the proof stack.** Default: Verus (spec, proofs and implementation all in Rust; Vest proves the combinator approach works for parsers). Time-box a 3-day spike: write `Char`, `Name`, and one WFC in Verus. Fallback: Lean 4 for the spec + Aeneas-style extraction of the Rust implementation. | Decision record (`decisions/0001-proof-stack.md`) with spike results |
| 0.3 | **Pin all references.** XML 1.0 5th Ed, Namespaces 1.0 3rd Ed, W3C XML Conformance Test Suite 20130923, libxml2 2.15.x (exact tag), expat (tag), Xerces-C (tag), Rust toolchain and Verus commit. | `PINS.md`; reference impls built in Docker |
| 0.4 | **Repo skeleton.** `formats/xml/spec/` (Verus spec + executable reference interpreter), `formats/xml/parser/` (verified implementation), `formats/xml/ffi/` (unverified C ABI shim), `formats/xml/oracle/` (harness + Docker images for libxml2/expat/Xerces), `formats/xml/ledger/` (disagreement records), `formats/xml/fuzz/`, `docs/`. | CI runs `cargo verus verify` + tests on every push |
| 0.5 | **Recruit an advisor** from the Verus community (Zulip) or a formal-methods lab. Ask for ~1 hour every two weeks to review the spec structure and theorem statements — not the proofs. | Named advisor, or a documented fallback (public review threads) |
| 0.6 | **Contact the existing Rust reimplementations** (libxml-rs, xmloxide, rusty_xml). None ship proofs; position this as a spec + proof layer they could adopt, not a competitor. | Notes on each project's API surface and willingness to collaborate |

---

## 4. Phase 1 — The executable spec (weeks 1–5)

**Goal:** a spec that is readable by humans, executable as an oracle, and traceable to the W3C text line by line.

### Steps
1. **Define the data model.** A minimal Infoset: document, element (expanded name, ordered attributes, children), text (after normalization), PI, comment, namespace bindings. Write it as Verus `spec` types with no implementation concerns.
2. **Encode the grammar.** One spec function per numbered production in XML 1.0 and Namespaces. Name them after the production (`p_element`, `p_att_value`, …) so the mapping is mechanical.
3. **Encode every well-formedness constraint (WFC)** and namespace constraint as a separate predicate, tagged with a stable rule ID (e.g., `WFC-ELEMENT-TYPE-MATCH`, `NSC-PREFIX-DECLARED`). Reuse the rule-ID + traceability pattern: every rejection names the rule that failed.
4. **Specify entity expansion semantically**, not operationally: replacement text, recursion prohibition (`WFC-NO-RECURSION`), and a parameterized **expansion budget** as part of the spec's result type (`Ok(tree) | NotWellFormed(rule_id) | ResourceLimit(kind)`, with `Unsupported(rule_id)` since [decision 0031](../formats/xml/docs/0031-unsupported-outcome.md)). This is where billion-laughs safety becomes a theorem instead of a heuristic.
5. **Specify normalization**: line-end normalization, attribute-value normalization, character reference handling.
6. **Build the executable reference interpreter.** A straightforward, unoptimized `exec` implementation proven equal to the spec functions (or, if that's too slow to prove early, a direct executable transcription that is *tested* against the spec and proven later). This is the oracle for Phase 2.
7. **Define the canonical output form** — compatible with the canonical form used by the W3C suite's output tests — so trees from all implementations can be compared byte-for-byte.
8. **Write the traceability matrix** (`formats/xml/docs/traceability.md`): W3C section → production / WFC → spec function → rule ID → test IDs that exercise it.

### Rules for agent-assisted spec work
- Agents may *draft* spec functions; a human reviews every spec change against the W3C text. The spec is the trusted artifact — treat it like a security boundary.
- **Never let one change modify both the spec and a proof.** Spec changes are separate PRs with a ledger reference explaining why.
- Every spec function carries a doc comment quoting the section number it encodes (not the full text).

**Gate G1 (week 5):** every production and WFC in scope has a spec function + rule ID; reference interpreter parses the W3C suite end to end without crashing.

---

## 5. Phase 2 — Validating the spec: the ledger (weeks 4–10)

**Goal:** evidence that the spec says the right thing. This is the core contribution and the part most verification projects skip.

### 5.1 Conformance-suite run
1. Write a harness that reads the W3C suite's test catalog and runs each test through the reference interpreter.
2. Map test types to expected outcomes for a **non-validating** processor: `not-wf` → must reject; `valid` and `invalid` → must accept (validity is out of scope) and, where an output file exists, must match canonical output; `error` → record behavior, either outcome allowed.
3. Tag tests that depend on out-of-scope features (external entities, XML 1.1, unsupported encodings) as `out-of-scope` with the reason — they are reported, not hidden. An `Unsupported` outcome ([decision 0031](../formats/xml/docs/0031-unsupported-outcome.md)) is counted apart, neither an agreement nor a disagreement.
4. Target: **100% agreement on in-scope tests**, with every exception in the ledger.

### 5.2 Differential fuzzing
1. Containerize libxml2, expat, and Xerces-C behind one CLI contract: input bytes → `accept + canonical tree` or `reject`. Configure each for non-validating, no external entities, no network.
2. Generators:
   - **Grammar-based**: generate documents from the spec's own productions, biased toward edge cases (entity nesting, attribute normalization, namespace scoping, CDATA boundaries, encoding declarations).
   - **Mutation-based**: libFuzzer / cargo-fuzz seeded with the W3C suite.
3. Run spec vs. all three references. Any disagreement is minimized (delta-debugging) and filed automatically as a candidate ledger entry.
4. Cluster duplicates by (rule ID involved, implementations disagreeing, minimized-input shape).

### 5.3 Disagreement triage
Each ledger entry gets exactly one classification:

| Class | Meaning | Action |
|---|---|---|
| `SPEC-BUG` | Our spec is wrong | Fix spec (separate PR), add regression test |
| `IMPL-BUG:<lib>` | A reference library is wrong per the W3C text | Report upstream (responsibly, if security-relevant) |
| `STD-AMBIGUITY` | The W3C text supports more than one reading | Document both readings, choose one, cite errata/WG discussion if any |
| `SUITE-BUG` | The test suite's expectation is wrong | Document with justification |
| `CONFIG` | Difference from a library option/default, not semantics | Normalize harness config |
| `OUT-OF-SCOPE` | Involves an excluded feature | Record, defer |
| `SUPERSEDED` | A spec item is replaced by a fuller one (not a disagreement; ledger 0007) | Remove it in its own PR, keeping or retiring its rule IDs explicitly |

**Ledger entry schema** (`formats/xml/ledger/NNNN.md` or YAML): ID, minimized input (hex + escaped), each implementation's result, rule IDs involved, classification, W3C citation, rationale, reviewer, date, linked fix/upstream report.

**Metrics tracked in CI:** in-scope suite agreement %, production/WFC coverage (which rule IDs were exercised by suite + fuzzing), open vs. triaged disagreements by class, fuzzing hours since last new `SPEC-BUG`.

**Gate G2 / Milestone M2 (week ~10):** suite agreement on in-scope tests is 100% or fully explained; ≥ N CPU-days of differential fuzzing with no untriaged entries; every rule ID exercised at least once. **Publish:** ledger site + short technical report.

---

## 6. Phase 3 — The verified parser (weeks 8–20)

**Goal:** a production-quality parser proven to refine the spec.

### 6.1 Architecture
- **Decoder**: bytes → Unicode scalar values (UTF-8/16, BOM, encoding declaration).
- **Scanner**: line-end normalization, then a recognizer over the whole input (nothing is streamed; decision 0018).
- **Entity layer**: expansion with an explicit, proof-carrying budget (depth, total expanded size, count).
- **Tree builder**: namespace resolution, attribute normalization, WFC checks.
- Safe Rust only (`#![forbid(unsafe_code)]` in `formats/xml/parser/`).
- How the stages are built and proven, and in what order: [decision 0018](../formats/xml/docs/0018-parser-architecture.md) (accepted on 2026-12-11).

### 6.2 Theorems to prove (the verification matrix)

| # | Property | How it's proven / checked | Evidence |
|---|---|---|---|
| T1 | Memory safety | Safe Rust + Verus proof of no out-of-bounds/overflow | `cargo verus verify` clean |
| T2 | No panics | Verus: all `exec` paths proven panic-free (no unchecked indexing, arithmetic, `unwrap`) | Verification log |
| T3 | Termination | `decreases` clauses on every loop/recursion | Verification log |
| T4 | Bounded resources | Theorem: output size and work are ≤ f(input length, budget); entity expansion can't exceed budget | Named lemma + benchmark of billion-laughs inputs returning `ResourceLimit` |
| T5 | Soundness | If `parse(x) = Ok(t)` then `spec_parse(x) = Ok(t)` | Refinement theorem |
| T6 | Completeness | If `spec_parse(x) = Ok(t)` (within budget) then `parse(x) = Ok(t)` | Refinement theorem |
| T7 | Error agreement | If the spec rejects with rule R, the parser rejects (rule ID may be reported, equality optional for v1) | Theorem or documented weaker property |
| T8 | Spec ↔ reality | Not provable — established by the Phase 2 ledger | Ledger + continuous differential fuzzing |

T5 + T6 together are the headline: *for every input, not just tested ones, the parser's output equals the spec's.*

### 6.3 Proof engineering workflow
1. Write theorem statements first, review with the advisor, freeze them. The statements are in [decision 0017](../formats/xml/docs/0017-phase3-theorems.md) and `formats/xml/parser/src/theorems.rs`, accepted and frozen on 2026-12-10.
2. Agents generate invariants, lemmas, and proof bodies; CI is the judge. A proof counts only if Verus accepts it.
3. Track **proof health** in CI: verification time per module, resource-limit settings, flaky/brittle proofs. Budget: full verification under a fixed wall-clock limit so contributors can run it.
4. Keep a **proof-to-spec diff check**: any PR that touches `formats/xml/spec/` fails unless it links a ledger entry.
5. Re-run Phase 2 differential fuzzing against the *optimized parser* too — it should be impossible to disagree with the spec, so any disagreement indicates a TCB bug (Verus, rustc, harness).

### 6.4 Trusted computing base (publish this explicitly)
Verus, the Rust compiler, the spec itself (mitigated by the ledger), the FFI shim (unverified), the harness/canonicalizer, the OS/allocator. Being upfront about this is what makes formal-methods reviewers take the claims seriously.

**Gate G3 (week ~20):** T1–T6 verified in CI; T7 proven or scoped; parser passes the same ledger as the spec.

---

## 7. Phase 4 — Drop-in replacement and integration (weeks 18–26)

1. **C ABI subset** (`formats/xml/ffi/`): `xmlReadMemory`, `xmlReadFile`, `xmlParseDoc`, `xmlFreeDoc`, core tree traversal (`xmlDocGetRootElement`, node/attribute/namespace accessors), error reporting (`xmlGetLastError`), and the parser options relevant to v1. Unsupported options return a defined error. The interface, the tree it returns and how options and errors map: [decision 0023](../formats/xml/docs/0023-c-interface.md).
2. **ABI tests**: compile and run C programs against both libxml2 and this library; diff results.
3. **Downstream demo**: build lxml against the shim and run its test suite; publish pass/fail by category with explanations (most failures will be out-of-scope features — that's fine if documented). How lxml reaches the verified parser, unmodified and on the pinned libxml2, and how failures are categorized: [decision 0024](../formats/xml/docs/0024-lxml-demo.md).
4. **xmllint-compatible CLI** for the in-scope flags, so people can try it in one command.
5. **Performance**: benchmark against libxml2 on a standard corpus (large documents, many small documents, entity-heavy, namespace-heavy). Target: within 2× of libxml2 throughput for v1; publish the methodology and raw numbers.
6. **Continuous fuzzing**: apply to OSS-Fuzz (or run ClusterFuzzLite) covering the FFI boundary, where proofs don't reach.

**Gate G4 (week ~26):** lxml demo runs with documented results; benchmarks published, with every kind of document within 2× of libxml2 ([decision 0026](../formats/xml/docs/0026-benchmarks.md)); fuzzing running continuously.

---

## 8. Phase 5 — Package the method (weeks 24–30)

1. Write the **method guide**: spec drafting → traceability → oracle harness → differential fuzzing → triage → proof → refinement. Include the agent prompts/workflows, review rules, and ledger schema.
2. Extract the reusable tooling: catalog-driven conformance harness, multi-implementation differential runner, ledger tooling, canonicalizer interface.
3. **Apply it to a second, smaller format** (candidates: JSON per RFC 8259, TOML 1.0, or a well-defined subset of URI parsing per RFC 3986). Measure how long the full pipeline takes the second time. A big drop in effort is the evidence that this is a discipline, not a one-off. The order of formats after XML, and the refactoring the larger ones need, are in [decision 0016](decisions/0016-format-roadmap.md).

---

## 9. Timeline summary

| Week | Milestone | Gate |
|---|---|---|
| 1 | Stack decided, refs pinned, CI green | G0 |
| 5 | Executable spec complete for v1 scope | G1 |
| ~10 | **M2: Spec + validation ledger published** | G2 — first external buy-in push |
| ~20 | Verified parser (T1–T6) | G3 |
| ~26 | Drop-in demo, benchmarks, continuous fuzzing | G4 — second buy-in push |
| ~30 | Method guide + second format | Final write-up |

Assumes part-time work (~10–15 hrs/week). Weeks overlap deliberately: ledger work continues while proofs start.

---

## 10. Getting buy-in after development

### 10.1 Audiences and what each needs to see

| Audience | What convinces them | Primary artifact |
|---|---|---|
| Formal-methods researchers | Honest theorem statements, explicit TCB, novelty vs. binary-format verified parsers | Technical report, verification matrix |
| Rust / security community | Real bugs found, billion-laughs and XXE impossible by construction, safe defaults | Ledger, upstream bug reports, blog series |
| Downstream maintainers (lxml, language bindings, distros) | It works on their tests, performance is acceptable, someone will maintain it | lxml demo, benchmarks, governance doc |
| Existing Rust reimplementations | They can adopt the spec/ledger without rewriting | Spec crate + harness as standalone packages |
| Funders (e.g., Sovereign Tech Agency, OpenSSF Alpha-Omega, NLnet — confirm current programs) | Critical-infrastructure impact, sustainability plan, credible milestones already hit | Funding proposal built from M2/G4 evidence |
| Hiring managers / career | A shipped, verifiable, novel system and the judgment behind it | Write-up, talk, repo |

### 10.2 Step-by-step buy-in plan

1. **Socialize before launch (during Phases 1–2).** Share theorem statements and the ledger schema on the Verus Zulip and with the advisor. Early critique is cheap; it also means reviewers feel ownership of the result.
2. **Report upstream bugs first.** Every `IMPL-BUG` gets a clean report to libxml2/expat/Xerces maintainers, using coordinated disclosure for anything security-relevant. A track record of real, accepted bug reports is the strongest credibility signal the ledger can produce.
3. **Launch M2 (week ~10)** with three pieces: the ledger site, a short report ("What we learned specifying XML: N disagreements, how they were resolved"), and a blog post. Post where verification and Rust people read (Verus Zulip, Rust users forum, r/rust, Hacker News, lobste.rs).
4. **Launch G4 (week ~26)** with the full story: verified parser + lxml demo + benchmarks + TCB statement. Submit the technical report to arXiv; target a workshop or conference talk in verification, systems security, or Rust (pick venues with deadlines after G4).
5. **Make adoption cheap.** Ship as a crate and as a shared library with pkg-config and `xml2-config` compatibility; provide a one-line swap guide and an xmllint-compatible CLI. Offer specific downstream projects a PR that adds an optional backend, rather than asking them to switch.
6. **Publish a governance and sustainability plan.** libxml2's maintenance crisis came from one unpaid maintainer carrying everything; address that directly: maintainer commitments, a security policy, a release cadence, proof-maintenance cost per release, and the funding ask.
7. **Apply for funding** with evidence in hand (ledger stats, upstream bugs, demo), scoped to the roadmap: external entities, DTD validation, more of the libxml2 API, second-format generalization.
8. **Measure adoption.** Track crate downloads, downstream integrations (even optional backends), upstream bug acceptance, citations of the spec/ledger by other projects, and inbound contributors.

### 10.3 Anticipated objections

| Objection | Answer |
|---|---|
| "You proved it matches *your* spec — what if the spec is wrong?" | That's what the ledger is for: the spec was tested against the W3C suite and three independent implementations, with every disagreement public. |
| "Verification makes it slow." | Published benchmarks; proofs constrain correctness, not data structures. |
| "It doesn't do half of what libxml2 does." | v1 targets the untrusted-input core, where CVEs concentrate. Roadmap is explicit; unsupported features fail safely. |
| "Who maintains it in five years?" | Governance doc, funding plan, and the method itself lowers the cost of keeping proofs current. |
| "What's actually trusted?" | Published TCB; the unverified FFI shim is small and fuzzed continuously. |
| "There are already Rust rewrites." | None ship machine-checked proofs or a validated spec; this is a layer they can adopt. |

---

## 11. Risks and mitigations

| Risk | Likelihood | Mitigation |
|---|---|---|
| Verus can't express something cleanly (e.g., large mutually recursive grammar proofs blow up) | Medium | Week-1 spike; modularize proofs per production; fallback to Lean spec |
| Proof effort exceeds part-time capacity | High | M2 is valuable without proofs; prioritize T1–T4 before T5–T6 |
| Spec ambiguities stall progress | Medium | `STD-AMBIGUITY` class lets work proceed with a documented choice |
| Reference libraries disagree with each other constantly | Medium | Majority-vote is *not* the rule — the W3C text is; triage clusters keep volume manageable |
| Proof brittleness across Verus versions | Medium | Pin Verus; CI timing budgets; upgrade deliberately |
| Low adoption | High | Career and research value come from the write-up and method; adoption is upside |
| No advisor available | Medium | Public review of theorem statements; cite Vest/EverParse conventions |

---

## 12. Open decisions

- [x] Verus vs. Lean: Verus ([decision 0001](decisions/0001-proof-stack.md))
- [x] Error-agreement strength for v1 (T7): exact, the same rule ID ([decision 0017](../formats/xml/docs/0017-phase3-theorems.md))
- [x] Second format for Phase 5: JSON ([decision 0016](decisions/0016-format-roadmap.md))
- [x] Third format: TOML 1.1.0, then YAML 1.2.2 ([decision 0016](decisions/0016-format-roadmap.md))
- [x] License: MIT
- [x] Project name: Pruvo
