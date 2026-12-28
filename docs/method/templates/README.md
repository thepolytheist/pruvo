# Templates

Copy these into your own project and replace everything in [square brackets]. Each is short on purpose.
They come from the documents Pruvo uses, with the details of XML, JSON and TOML taken out.

| Template | What it is for | Chapter | A filled-in one from Pruvo |
|---|---|---|---|
| [New format checklist](new-format-checklist.md) | The whole order of work, from scope to publication | All | None |
| [Scope record](scope-record.md) | Which standard, and what happens to every input | [2](../02-fix-the-scope-first.md) | [TOML's](../../../formats/toml/docs/0001-scope.md) |
| [Traceability table](traceability.md) | Where each rule of the standard is encoded | [3](../03-write-it-in-the-standards-shape.md) | [TOML's](../../../formats/toml/docs/traceability.md) |
| [Ledger entry](ledger-entry.md) | One disagreement, explained | [5](../05-explain-every-disagreement.md) | [JSON ledger 0004](../../../formats/json/ledger/0004.md) |
| [Theorem record](theorem-record.md) | What will be proven, before it is | [6](../06-freeze-the-theorems-then-prove.md) | [TOML's](../../../formats/toml/docs/0002-theorems.md) |
| [Agent rules](agent-rules.md) | What agents may and may not do | [7](../07-make-proofs-able-to-fail.md), [8](../08-divide-the-work-between-agents-and-people.md) | [AGENTS.md](../../../AGENTS.md) |
| [Pull request](pull-request.md) | The request for human review, and a check behind it | [8](../08-divide-the-work-between-agents-and-people.md) | [Pruvo's](../../../.github/pull_request_template.md) |
| [Decision record](decision-record.md) | A choice, with the options not taken | [8](../08-divide-the-work-between-agents-and-people.md) | [Decision 0031](../../../formats/xml/docs/0031-unsupported-outcome.md) |

If you start with only two, take the scope record and the ledger entry. The others are of little use without
them.
