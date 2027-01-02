# Contributing to Pruvo

Pruvo is a method for building specifications you can trust and parsers proven against them, and the formats in
`formats/` are what it has been applied to. Trying the [method guide](docs/method/README.md) on a standard of
your own and telling us where it failed you is as useful as a change to the code.

Contributions are welcome from people and agents alike. Read [AGENTS.md](AGENTS.md) first:
it has the commands and the rules for the spec, proofs and pins. The plan is in
[docs/plan.md](docs/plan.md).

## Setup

```bash
git clone https://github.com/thepolytheist/pruvo && cd pruvo
git config core.hooksPath .githooks     # pre-commit: fmt, clippy, pins test
cargo test --workspace                  # installs the pinned Rust toolchain on first run
scripts/install-verus.sh && export PATH="$PWD/.verus/verus-x86-linux:$PATH"
cargo verus verify --workspace
```

## Pull requests

- Keep PRs to one kind of change. In particular, **a PR that changes an existing spec
  definition** must link an entry in the format's `ledger/` explaining why, and may otherwise only
  update the checkers in its `spec/src/interp/` to follow the new definition. New spec items may
  land with their first checker and proof, as long as no existing definition changes.
- Spec changes need a human review against the standard's text, even when an agent drafted them.
- Version and checksum bumps go in their own PR and update [PINS.md](PINS.md).
- CI must be green: format, clippy, tests, Verus verification, and an agent-ready score of
  100/100 (`scripts/agent-ready.sh`).
- Always finish the PR template's last checklist item, "Spec changes were reviewed by a human
  against the W3C text:" (or the RFC), with "no spec change", or "needs your review" and what to
  check. New or changed spec definitions and theorem statements always need it. The reviewer ticks
  the box. CI checks the item against the files changed (`scripts/check-pr-review.py`).
- Fill in the rest of the PR template, including whether any proof uses `assume`, `admit()` or
  `external_body`.

## Decisions

Significant choices (proof stack, theorem statements, scope changes) are recorded in
`docs/decisions/NNNN-title.md`, or in `formats/<format>/docs/` when they concern one format. Copy the format of an existing record.

## Reporting disagreements

If a spec, its official test suite and the reference parsers disagree on an input, open an
issue with the "Spec disagreement" template. Each one becomes a ledger entry; see the
README of the format's `ledger/`, such as [XML's](formats/xml/ledger/README.md).
