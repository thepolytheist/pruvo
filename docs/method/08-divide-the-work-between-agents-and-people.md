# 8. Divide the work between agents and people

Agents wrote nearly all of Pruvo's specification, code and proofs. One person decides what is right. That
only works if the person's attention goes where a machine can't check.

## Who does what

| Work | Agent | Person | What checks it |
|---|---|---|---|
| Scope and design decisions | Drafts, with options | Decides | The written record |
| Specification | Drafts, with citations | Reviews against the standard | Tests, other parsers, the ledger |
| Theorem statements | Drafts | Reviews, then they are frozen | Review only |
| Code | Writes | Need not read every line | The proofs |
| Proofs | Writes | Need not read every line | The proof tool |
| Ledger entries | Investigates and drafts | Approves | The standard's text |
| Unproven code around the parser | Writes | Reviews | Tests and fuzzing |

The size of each part shows why this matters. TOML's specification is about 1,200 lines, and the code and
proofs around it are about 12,500 ([TOML's effort record](../../formats/toml/docs/0003-effort.md)).
A person can read the first with the standard beside it. Nobody should have to read the second to trust
the result.

## Make the request for review impossible to miss

Pruvo got this wrong. JSON's whole specification was merged before the maintainer noticed that it needed
their review. The pull request looked like the others and all its checks were green. Its author, an agent,
had left the line about human review out of the checklist
([PR 266](https://github.com/thepolytheist/pruvo/pull/266)). The review material had to be put together after
the merge.

The repair had two parts ([PR 281](https://github.com/thepolytheist/pruvo/pull/281)):

- Every pull request now ends one checklist item with either "no spec change" or "needs your review" and
  what to check.
- A script compares that answer with the files changed. If trusted definitions changed and the answer
  doesn't ask for a review, the check fails.

The check has limits. It can't tell whether the person really read the definitions, and in Pruvo a failed
check does not block a merge.

## Write the rules where agents read them

An agent starts each task without the memory of the last one. Rules that live in a conversation are lost.
Pruvo keeps them in [AGENTS.md](../../AGENTS.md), which every agent reads first. The ones that did the most
work:

- A definition is never changed to make a proof pass.
- A change to a definition links a ledger entry and changes nothing else but the proofs that follow.
- Only a person marks a ledger entry as reviewed.
- Statements are frozen, and changing one needs a decision record.
- A proof counts only if the full check accepts it.
- Documentation that a change makes wrong is fixed in the same change.

Where a rule can be checked by a script, check it by a script too. Keep the file short enough to be read.
Pruvo's has a size limit in CI, so adding a rule often means shortening another.

## Record decisions with their alternatives

Each design choice has a short record: the context, the decision, and the options not taken. A later agent
can then see that an idea was already tried, and the person can review a page and not a transcript.

## Keep each review small and pointed

- Separate a change to the specification from everything else.
- Say which files to read, in which order, and what to check in each.
- Put choices to the person as choices, with a recommendation.
- Ask only when the answer matters. A person asked to approve everything will stop reading.

## What to do

- List what a person must approve, and keep it to scope, definitions, statements and ledger entries.
- Have CI compare the request for review with the files changed.
- Keep the agents' rules in the repository, short, and enforced by scripts where possible.
- When something slips through, add a check, and don't rely on a reminder.

Templates: [agent rules](templates/agent-rules.md), [pull request](templates/pull-request.md), [decision record](templates/decision-record.md)

Next: [Say what is still trusted](09-say-what-is-still-trusted.md)
