# AGENTS.md

Instructions for AI coding agents (and humans) working in this repository. `CLAUDE.md`
imports this file.

## What this project is

Pruvo is a method for building formal specifications that people can trust, and parsers proven against
them. The method guide ([docs/method/](docs/method/README.md)) is the core of the project. The formats are
what it has been applied to: executable specifications in Verus, most with a Rust parser proven to
refine them. XML 1.0 (Fifth Edition) + Namespaces in XML 1.0 (Third Edition) was the first.

**Describe it that way everywhere** (docs, crate descriptions, release notes, pages): Pruvo is never "an
XML spec and parser", and no one format stands for the project. Say "Pruvo's XML parser" for the part.

Each format is in `formats/`, and what they share is in `core/`. The full plan is in
[docs/plan.md](docs/plan.md). Pinned versions of everything external are in [PINS.md](PINS.md).

Status, for XML: Phase 1 (the executable spec, plan §4) is done for the v1 scope, now with the encoding layer
from bytes to characters ([decision 0014](formats/xml/docs/0014-encoding-layer.md),
`spec_bytes_result`), which closed [ledger 0026](formats/xml/ledger/0026.md). Phase 2 has started:
the W3C suite run (plan §5.1) compares verdicts and canonical outputs, every difference in the
ledger ([formats/xml/docs/conformance.md](formats/xml/docs/conformance.md)), and differential fuzzing (plan §5.2) has its
reference-parser contract, a grammar-based generator (`formats/xml/fuzz/grammar/`) and coverage-guided
mutation fuzzing of the spec seeded with the W3C suite (`formats/xml/fuzz/mutation/`).
Phase 3 is done ([decision 0018](formats/xml/docs/0018-parser-architecture.md)): `parse` is proven
to give `spec_bytes_result`'s outcome (T5 to T7) within T4b's work bound, for inputs and budgets
within decision 0022's limits. Phase 4 is done: the C interface, the lxml demo, the command
line, the benchmarks and continuous fuzzing exist, and gate G4 is met, the 2× speed target too
([decision 0026](formats/xml/docs/0026-benchmarks.md)). Phase 5 has started with JSON
([decision 0016](docs/decisions/0016-format-roadmap.md)): its spec, proven parser and strict
profile check, and differential fuzzing; so have TOML and YAML, but no profile. Milestone 1 of all three is done, and YAML's 2, its values. HTML's two are done: its tokenizer, and the tree; patching (`<template for>`) and `<selectedcontent>` are added.
Phase 0 is done; its outreach (steps 0.5 and 0.6) is under way. Proof stack: Verus ([decision
0001](docs/decisions/0001-proof-stack.md)). What XML's spec and parser cover, part by
part, is in [formats/xml/AGENTS.md](formats/xml/AGENTS.md): read it before working on XML.
CBOR, the sixth format, has its spec, theorems, a proven checker and differential fuzzing, which completes its milestone 1, and deliberately no parser ([scope](formats/cbor/docs/0001-scope.md)).
MessagePack is proposed as the seventh; only its [scope](formats/msgpack/docs/0001-scope.md) exists.

## Layout

| Path | What lives there | Verified by Verus? |
|---|---|---|
| `core/` (`pruvo-core`) | What the formats share (decision 0016): in `core/src/`, all **trusted like the spec**, the grammar combinators (`grammar.rs`), those that see the text around a match (`context.rs`), algorithms as machines (`machine.rs`, [decision 0033](docs/decisions/0033-algorithms-as-machines.md)) and UTF-8 decoding (`utf8.rs`), and the matcher and its lemmas in `core/src/interp/` (`ends.rs`, `wends.rs`, `depth.rs`, ...). `pruvo-xml-spec` re-exports them as `pruvo_xml_spec::grammar` and `pruvo_xml_spec::interp::*`. Nothing here depends on a format | yes |
| `formats/xml/spec/` (`pruvo-xml-spec`) | The executable spec of XML. **Trusted.** Definitions in `src/*.rs`; proven checkers in `src/interp/` | yes |
| `formats/xml/parser/` (`pruvo-xml`) | XML's verified parser, `parse::parse` | yes |
| `formats/xml/{ffi,preload,cli}/` | The ways in: a libxml2-compatible C interface, the `LD_PRELOAD` library, `pruvo-xmllint` | no (trusted, fuzzed, tested) |
| `formats/xml/{oracle,fuzz,bench}/` | Conformance harness and reference parsers, fuzzing, benchmarks | no |
| `src/`, `tests/` | `pruvo` facade crate; repo-wide tests: `tests/pins.rs` (pins) and `tests/layout.rs` (the README's layout table and the root `ELI5.md` name every directory) | no |
| `formats/json/spec/` (`pruvo-json-spec`) | The specification of JSON, RFC 8259, with a strict profile (RFC 7493). **Trusted**, like `formats/xml/spec/`: the grammar (`syntax.rs`), the values (`value.rs`), the outcome of any input (`outcome.rs`) and the profile (`strict.rs`). It has no checker: its parser is the one implementation | yes |
| `formats/json/parser/` (`pruvo-json`) | JSON's parser, `parse::parse`, proven to give `outcome::spec_result` for every input within linear work ([record 0002](formats/json/docs/0002-theorems.md)); `strict.rs` checks the strict profile on a parsed value | yes |
| `formats/*/fuzz/` | Each format's fuzzing (each has a README) | n/a |
| `formats/toml/spec/` (`pruvo-toml-spec`), `formats/toml/parser/` (`pruvo-toml`) | The same for TOML 1.1.0, with the table rule in `table.rs`; the parser is proven like JSON's ([record 0002](formats/toml/docs/0002-theorems.md)) | yes |
| `formats/yaml/spec/` (`pruvo-yaml-spec`), `formats/yaml/parser/` (`pruvo-yaml`) | The same for YAML 1.2.2, whose grammar is written with `core`'s `context.rs` and says by itself which documents a text writes; the parser's proof goes step by step over the grammar (`run.rs`, [record 0002](formats/yaml/docs/0002-theorems.md)); its loader, `load::load`, gives the values ([record 0005](formats/yaml/docs/0005-values-theorems.md)) | yes |
| `formats/html/spec/` (`pruvo-html-spec`), `formats/html/parser/` (`pruvo-html`) | HTML's tokenizer: the spec is a machine with one function per state, proven total, and the parser's states are proven to take its steps. The whole parser, `parse::parse`, gives the page's tree: its spec is proven total (`interp/whole.rs`) and the parser proven exact and bounded ([record 0004](formats/html/docs/0004-tree-theorems.md)) | yes |
| `formats/cbor/spec/` (`pruvo-cbor-spec`) | The specification of CBOR, RFC 8949: items and the bytes they are written as, one case per major type (`item.rs`), reading and the rule broken first (`read.rs`), validity and the deterministic form. **Trusted.** Its checker, `interp::outcome`, runs the spec and is no parser for callers ([record 0002](formats/cbor/docs/0002-theorems.md)) | yes |
| `formats/*/claims.json` | What is proven, trusted and limited, for programs ([decision 0034](docs/decisions/0034-claims-and-releases.md)); `docs/claims.schema.json` is its shape. `bricsen.json` beside it has what `scripts/block.py` adds for the Bricsen registry | checked by `scripts/claims.py` |
| `formats/*/docs/`, `formats/*/ledger/` | Each format's records, traceability and ledger ([decision 0016](docs/decisions/0016-format-roadmap.md)). The shared ones are in `docs/`; an XML record keeps the number it had there | n/a |
| `docs/` | Plan, method guide, the decision records that formats share (`docs/decisions/`), checks of outside parsers (`docs/parser-checks/`) | n/a |
| `scripts/` | Pinned installers and checks | n/a |

## Commands

The Rust toolchain (1.100.0) is pinned in `rust-toolchain.toml`; rustup installs it on first
use. Verus requires exactly this toolchain.

```bash
cargo build --workspace                 # build everything
cargo test --workspace                  # run all tests (fast; no Verus needed)
cargo clippy --workspace --all-targets -- -D warnings
cargo fmt --all                         # format (CI runs cargo fmt --all --check)
scripts/install-verus.sh                # install pinned Verus into .verus/ (x86_64 Linux)
export PATH="$PWD/.verus/verus-x86-linux:$PATH"
cargo verus focus -p pruvo-xml-spec         # fast loop: verify one crate, skip deps (~25 s)
cargo verus verify --workspace          # full check incl. vstd (~20 min; what CI runs on main)
scripts/fetch-xmlts.sh                  # the W3C test suite, into formats/xml/oracle/xmlts/
scripts/fetch-jsontestsuite.sh          # JSONTestSuite, into formats/json/JSONTestSuite/
scripts/fetch-toml-test.sh              # toml-test, into formats/toml/toml-test/
scripts/fetch-yaml-test-suite.sh        # YAML test suite, into formats/yaml/yaml-test-suite/
scripts/fetch-html5lib-tests.sh         # html5lib-tests, into formats/html/html5lib-tests/
scripts/fetch-wpt.sh                    # Web Platform Tests' tree tests, into formats/html/wpt/
scripts/fetch-json-refs.sh              # JSON's reference parsers; also fetch-{toml,yaml,html,cbor}-refs.sh
scripts/fetch-libxml2.sh                # pinned libxml2, built into formats/xml/ffi/libxml2/ (FFI tests)
scripts/lxml-demo.sh                    # lxml's test suite with and without the preload (Linux,
                                        # ~10 min the first time); writes formats/xml/docs/lxml.md
python3 formats/xml/oracle/spike/xmlts_run.py       # W3C suite verdicts (formats/xml/docs/conformance.md); --list for all
python3 formats/xml/fuzz/grammar/run.py --seed 7    # differential fuzzing: needs the oracle images and
                                        # cargo build --release -p pruvo-xml-oracle --example suite_check
python3 formats/xml/fuzz/mutation/seed.py --limit 1 # mutation fuzzing: seed, then see formats/xml/fuzz/README.md
                                        # (cargo fuzz run --fuzz-dir formats/xml/fuzz/mutation ...)
cargo run -q -p pruvo-xml-cli -- doc.xml    # pruvo-xmllint: parse doc.xml, write it as xmllint does
scripts/bench.sh                        # benchmarks against libxml2 (~10 min); writes formats/xml/docs/bench.md
scripts/agent-ready.sh                  # agent-readiness grade; must stay at 100/100
scripts/check-parser.sh                 # T1-T3 crate checks on formats/xml/parser/src (decision 0017);
                                        # for another format, give its parser/src
python3 scripts/check-outside-parser.py --help  # check any TOML, JSON or CBOR parser (docs/parser-checks/README.md)
python3 scripts/claims.py check         # claims files against the theorems; `write` refills them
python3 scripts/release.py json out/    # one format's release archive; release.yml publishes it
python3 scripts/ledger_page.py out/index.html  # every ledger as one web page; ledger.yml publishes it
docker build -t pruvo-oracle-libxml2 formats/xml/oracle/docker/libxml2   # likewise expat, xerces-c
```

Before you say a change is done, run `cargo fmt --all --check`, `cargo clippy` as above,
`cargo test --workspace`, and, if you touched `core/` or a format's spec or parser, `cargo verus verify
--workspace` (and, for a parser, `scripts/check-parser.sh`), and update the docs the change
makes wrong ([Keeping the docs current](#keeping-the-docs-current)). CI runs all of these plus `scripts/agent-ready.sh` on every push to `main`. On a
pull request it skips what the change cannot affect: format, lint and tests when only
documentation changed (Markdown, `docs/` and the formats' `docs/` and `ledger/`; `PINS.md`, `README.md`, the root `ELI5.md` and the directories
`tests/pins.rs` scans still run them), and Verus on
the crates the change cannot affect (`scripts/verus_ci.py`): a crate is verified if a file of it
other than Markdown changed, or one it depends on is verified, and all are if a shared manifest,
Cargo configuration, the toolchain file, the Verus installer, `ci.yml` or that script changed; a
moved file counts on both sides. There it also splits the XML parser's proofs by module between
four jobs, which leaves every proof's query as it is in a whole run; `main` verifies the whole
workspace in one run. ClusterFuzzLite (`.github/workflows/cflite.yml`, built by `.clusterfuzzlite/`) fuzzes the
`capi` and `preload` targets for ten minutes on a pull request that touches `core/` or
XML's `spec/`, `parser/`, `ffi/`, `preload/` or `fuzz/mutation/`, and for an hour every day. The lxml demo (`.github/workflows/lxml.yml`) runs `scripts/lxml-demo.sh` every Wednesday
and on demand, and fails when a new failure is untriaged or `formats/xml/docs/lxml.md` is out of date.

Enable the pre-commit hook once per clone: `git config core.hooksPath .githooks`.

## Rules for the spec (`formats/*/spec/` and `core/src/*.rs`)

The spec is a security boundary. Treat every change to it as one. The top-level modules of
`core/src/` (`grammar.rs`, `utf8.rs`, `context.rs`, `machine.rs`) are part of the formats' specs,
so these rules cover them too; `core/src/interp/` is held to the rules for `interp/`. They are
written for XML. The other formats follow them with their standard in place of the W3C text, and,
except CBOR, without checkers. Paths here (`spec/`, `parser/`, `ledger/`, `docs/traceability.md`) are in the format's
directory, `formats/<format>/`.

- One `spec fn` per numbered W3C production, named after it: `p_char`, `p_element`,
  `p_att_value`. Each well-formedness or namespace constraint is its own predicate with a
  stable rule ID such as `WFC-ELEMENT-TYPE-MATCH` or `NSC-PREFIX-DECLARED`. Every rejection
  must name the rule that failed.
- Every spec item has a doc comment citing the section and production number it encodes
  (for example `XML 1.0 (Fifth Edition) §2.2, production [2]`). Cite; do not paste long
  passages of the W3C text.
- Agents may draft spec functions, but a human reviews every spec change against the W3C
  text before it merges.
- **A PR that changes or removes an existing spec definition** links a ledger entry
  (`ledger/`) explaining why, and changes nothing else except the checkers and proofs in
  `spec/src/interp/` that must follow the new definition. Those checker updates exist only
  to match the changed definition; they never alter what any other definition says. The
  only other files it may touch are the docs that describe the change: `docs/traceability.md`
  and any `ELI5.md` guide the change makes wrong.
- **A definition is never changed to make a proof go through.** The ledger entry, not a
  failing proof, is the reason for every spec change.
- **New** spec items may land together with their first checker and proof, since neither
  builds without the other. Such a PR must not change any existing definition, and its new
  definitions still need human review.
- **Appending a rule ID is a new item**, not a change: adding a variant to `Rule` in
  `spec/src/rules.rs`, with its ID string in `Rule::id()`, needs no ledger entry. Renaming,
  renumbering, removing or reusing an existing variant or ID string is a change.
- Update `docs/traceability.md` when you add or change a production or constraint.
- Spec definitions (`spec fn`, rule IDs) live in the top-level modules of `spec/src/`.
  Checkers and proofs live in `spec/src/interp/`, mirroring the module names. A diff that
  touches only `interp/` cannot change what the spec says; keep it that way.
- Every checker states `ensures r == <spec fn>(...)`: equality, not just one direction.
- Write new productions with the grammar combinators in `core/src/grammar.rs` (`lit`,
  `class`, `cat`, `alt`, `minus`, `opt`, `star`, `plus`, `str`), transcribing the W3C text
  symbol for symbol ([decision 0003](docs/decisions/0003-grammar-encoding.md)). Per XML 1.0
  §6, a bracket class like `[^<&]` matches only `Char`s, so its predicate must require
  `p_char`. Build checkers with the generic matcher in `core/src/interp/wends.rs`: one ends
  function per production (`w_<name>`, returning `Ends`), transcribing it combinator for
  combinator (decision 0003, follow-up on the generic matcher; decision 0015). Contracts are
  stated with `is_ends` from `core/src/interp/ends.rs`. For leaves, prefer the linear forms
  (`w_star_class`, `w_plus_class`, `w_whole_from`, `w_cat_opt_class`) over `w_whole` and
  `w_star` of a class. Hand-written proofs, with the lemmas in
  `core/src/interp/grammar.rs`, are for productions the matcher cannot express.
- Write a recursive production by nesting depth ([decision
  0004](docs/decisions/0004-recursive-productions.md)): transcribe it with the recursive
  reference as a parameter (`cp_with(cp)`), define each depth (`cp_at`), take the union
  over depths (`p_cp`), and prove the union satisfies the production as written
  (`lemma_cp_fixpoint`).

## Rules for proofs and code

- `core/` and every format's spec and parser are `#![forbid(unsafe_code)]`. Keep it that way.
- In `formats/*/parser/` (T1 to T3, decision 0017): no `assume`, `admit`, `external_body`, `external` or
  `assume_specification`, no `exec_allows_no_decreases_clause`, and no `unwrap`, `expect`,
  `panic!` or `unreachable!`. `scripts/check-parser.sh` enforces this in CI; its allowlist is
  kept in decision 0017 and is empty.
- Every exec function in `formats/*/parser/` that loops, recurses or allocates, or calls one that does,
  returns a ghost cost with a bound in the sizes it reads (decision 0018, section 5): every loop
  iteration and recursive call adds at least one step, allocating or growing by `k` elements adds
  `k`, and a call adds its callee's cost. A leaf with no loop, recursion or allocation anywhere
  beneath it, in the parser or `interp/`, returns no cost and counts as one step where it is
  called. Reviewers check that every loop counts; that is the one part of T4b no proof covers.
- A proof counts only if `cargo verus verify` accepts it. Never weaken an `ensures`, add
  `assume`, `#[verifier::external_body]` or `admit()` to get verification green without
  calling it out explicitly in the PR description.
- Theorem statements (T1 to T7 in `docs/plan.md` §6.2) are written and reviewed before their
  proofs, then frozen. Changing a frozen statement needs a decision record.
- Imports of `spec fn` or `proof fn` items must be behind `#[cfg(verus_only)]`: Verus erases
  them from normal builds, so `cargo build`/`cargo test` fail otherwise, even though `cargo
  verus` passes. See the comment in `Cargo.toml`.
- Use `pub const`, not `spec const`: `spec const` expands to an `unsafe` block, which
  `#![forbid(unsafe_code)]` rejects. A plain `const` works in spec and exec code.
- `Seq::len()` is `nat`; cast with `as int` before index arithmetic.
- Write recursive predicates over trees as structural (mutual) recursion, not as a `forall`
  over children: with a recursive call under a quantifier, Verus cannot prove that a given
  tree *violates* the predicate. Then prove a readable quantified equivalent
  (`lemma_<name>_iff`) so reviewers need not read the recursion.
- Proofs about concrete trees need `reveal_with_fuel(f, n)`, where `n` counts nested
  unfoldings across all mutually recursive functions involved.
- Imports of *types* (structs, enums) are not erased; only `spec fn` and `proof fn` are.
  Do not put `#[cfg(verus_only)]` on a type import that exec code or a type uses.
- String literals in spec code (`str("<!--")`) need `reveal_strlit("<!--")` in every proof
  that uses their length or characters, including inside loops.
- A closure chosen by an `if` on a symbolic value (for example a `Lang` returned by
  `if pe { a } else { b }`) cannot be applied by the solver until you split on the
  condition: `if pe { assert(l == a) } else { assert(l == b) }`.
- Loops forget everything not in their invariant, even immutable `let ghost` bindings and
  the contracts of closures made before the loop. Use the defining expression inside the
  loop, or add the fact (for a closure, `wends_fn_at(&f, s, l)`) to the invariant.
- Verus checks overflow on every `+= 1`. In search loops bounded by `s.len() - t.len()`,
  stop at the last valid index rather than incrementing past it.
- Run full verifications one at a time (for example during mutation checks): many in one shell
  can exhaust the container's memory.
- After a proof passes, check that it can fail: Verus must reject a checker broken on purpose.
- Explicit `a <= c && c <= b` comparisons are preferred over `RangeInclusive::contains` in
  verified code; that clippy lint is allowed workspace-wide for this reason.

## Pull requests

Use the PR template for every format. Finish its item "Spec changes were reviewed by a human
against the W3C text:" (or the RFC) with "no spec change" or "needs your review" and what to check:
the latter for any new or changed spec definition or theorem statement. The reviewer ticks it.

## Pins

Every external version, commit and checksum must appear in `PINS.md`. `tests/pins.rs` fails
if a pin in `Cargo.toml`, `Cargo.lock`, `rust-toolchain.toml`, `scripts/`, `formats/xml/oracle/docker/` or
`.github/workflows/` is missing from `PINS.md`. Bump a pin in its own commit, everywhere it
appears, and upgrade Verus and Rust together.

## Keeping the docs current

A doc that is wrong is worse than no doc. If a change makes any of these wrong, or leaves them
behind, fix it in the same PR:

- `README.md`, the project's public summary, whenever a PR:
  - adds, removes or renames a top-level directory or a format under `formats/`: the layout table
    (`tests/layout.rs` fails if a directory is missing from it or a row has no directory);
  - makes roadmap progress, that is, finishes or starts a gate, a phase step of `docs/plan.md` or
    a format's milestone: the status note and the roadmap's status column;
  - settles an open decision: the README's list and `docs/plan.md` §12;
  - breaks a command or a link it shows.

  Keep it a summary: link to the generated reports, don't copy their numbers.
- `AGENTS.md`: the status paragraph under "What this project is", the layout table, and the commands.
  `formats/xml/AGENTS.md`: what is specified, and the row for the part you changed.
- The format's `docs/traceability.md`, for every production or constraint added or changed (see the rules
  for the spec).
- The format's `claims.json`, for a changed statement, contract, constant, limit or pinned tool: run
  `scripts/claims.py write`, then read the prose of each claim it changed again. Never publish a release
  unless the maintainer asks for it.
- The decision record the change carries out: its status, and an amendment where the work
  departed from it.
- The guides of the part changed: the READMEs of `formats/xml/ffi/` and `oracle/`, and of each
  format's `fuzz/` and `ledger/`.
- The `ELI5.md` guides. In every PR, check whether one needs a refresh: read the guide of each
  part the PR touches, and the root guide when a directory, a stage or the roadmap changes
  ([ELI5 guides](#eli5-guides)).
- Generated docs, in `formats/xml/docs/`: `conformance.md`, `lxml.md` and `bench.md` (with
  `bench.tsv`) are regenerated by their scripts, never edited by hand.

## ELI5 guides

The `ELI5.md` files (at the root, in `formats/xml/spec/src/`, `formats/xml/spec/src/interp/` and `formats/xml/oracle/`) are
plain-language maps for newcomers: what each part is for and how it connects to the rest. They
were written by the [eli5 skill](https://github.com/thepolytheist/eli5). The first line of
each is a marker, `<!-- eli5:generated commit=<sha> -->`, that records the commit the guide
describes.

- **Keep them true in the same PR**, for example on a module's role, how parts connect, a
  command, the oracle's input or verdict contract, or what is specified so far.
- **Prefer the skill's `refresh` mode** to editing by hand. It rewrites only the guides whose
  code (or whose callers named under "Where it fits") changed since the commit in the marker.
  When you edit by hand, keep the marker line, and set its commit to `git rev-parse --short
  HEAD` only after rechecking the whole guide against the code.
- **New subsystems.** A new top-level folder, or a confusing new part of `formats/xml/spec/src/interp/`,
  needs a guide (run the skill) or at least a line in its parent's "What's inside".
- **Same rules as the skill.** Claim only what the code shows. Link to the parent guide,
  don't restate it. Never overwrite an `ELI5.md` without the marker, because a human
  wrote it. The skill's `scripts/check.sh --eli5-only <repo>` checks links and markers.

## Out of scope for XML v1

External entities and external DTDs, DTD validation, XML 1.1, encodings other than UTF-8 and
UTF-16, XInclude, XPath, XSLT, schemas, HTML. Anything out of scope must produce a defined,
spec-level rejection, never undefined behavior. Do not add support for these without a
decision record.
