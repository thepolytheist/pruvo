# Contributing to Pruvo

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
  definition** must link a ledger entry in `ledger/` explaining why, and may otherwise only
  update the checkers in `spec/src/interp/` to follow the new definition. New spec items may
  land with their first checker and proof, as long as no existing definition changes.
- Spec changes need a human review against the W3C text, even when an agent drafted them.
- Version and checksum bumps go in their own PR and update [PINS.md](PINS.md).
- CI must be green: format, clippy, tests, Verus verification, and an agent-ready score of
  100/100 (`scripts/agent-ready.sh`).
- Start every PR description with the template's `**Needs human review: yes.**` or `no.` line and
  its reason, whatever the format. New or changed spec definitions and theorem statements are
  always `yes`. Tick "Human review is needed" to match the line, and leave "Human review is done"
  to the reviewer. CI checks this (`scripts/check-pr-review.py`), also against the files changed.
- Fill in the rest of the PR template, including whether any proof uses `assume`, `admit()` or
  `external_body`.

## Decisions

Significant choices (proof stack, theorem statements, scope changes) are recorded in
`docs/decisions/NNNN-title.md`. Copy the format of an existing record.

## Reporting disagreements

If the spec, the W3C test suite and the reference parsers disagree on an input, open an
issue with the "Spec disagreement" template. Each one becomes a ledger entry; see
[ledger/README.md](ledger/README.md).
