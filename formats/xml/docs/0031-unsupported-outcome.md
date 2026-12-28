# 0031: `Unsupported`, an outcome for documents v1 cannot judge

- **Status:** Accepted (thepolytheist, 2026-12-27). Carried out with
  [ledger 0067](../ledger/0067.md).
- **Date:** 2026-12-27
- **Plan step:** before results are published (gate G2, plan §5). Settles the open points of ledgers
  [0032](../ledger/0032.md) and [0055](../ledger/0055.md). Amends point 5 of [decision
  0012](0012-document-tree.md), point 6 of [decision 0014](0014-encoding-layer.md), and the statement
  of T7 in [decision 0017](0017-phase3-theorems.md).

## Context

`model::Outcome` has three values: `Accepted`, `NotWellFormed(rule)` and `ResourceLimit(limit)`. Two
rules are reported as `NotWellFormed` although neither is a well-formedness error:

- **`OUT-OF-SCOPE-UNREAD-ENTITY`:** the document reads an entity reference that has no replacement
  text here, because the entity is external or because it is undeclared where §4.1 makes that only a
  validity error. W3C test `rmt-e3e-13` is well-formed and gets this outcome (ledger 0032).
- **`OUT-OF-SCOPE-ENCODING`:** the document is in an encoding v1 does not read (ledger 0055). XML 1.0
  §4.3.3 makes that a fatal error for the processor. It does not make the document malformed.

Decisions 0012 and 0014 chose this to keep `Outcome` as it was, and decision 0012 already called a
separate value "more honest". The spec's claim is that `NotWellFormed` means what the W3C text means
by it, and these two cases are the exceptions.

## Decision

**1. A fourth outcome.** `Outcome::Unsupported(Rule)`, and `OutcomeX::Unsupported(Rule)` in the
checkers and the parser. It is a rejection: there is no document. AGENTS.md's rule that anything out
of scope gets a defined, spec-level rejection still holds.

**2. What it means: no verdict.** `Unsupported` does not say that the document is well-formed, or
that it is not. It says v1 stopped at something it does not read. It is not "well-formed but
unsupported", because later checks have not run: for an encoding, none of them; for an unread entity,
the limits on the tree and the four namespace constraints.

**3. Which rules.** Exactly the two `OUT-OF-SCOPE` rules, through one definition, so that no other
place decides it:

```rust
pub open spec fn rejected(r: Rule) -> Outcome {
    if r == Rule::OutOfScopeUnreadEntity || r == Rule::OutOfScopeEncoding {
        Outcome::Unsupported(r)
    } else {
        Outcome::NotWellFormed(r)
    }
}
```

`spec_bytes_result` returns `rejected(rule)` for an error of the encoding layer, and
`spec_document_result` returns `Outcome::Unsupported(Rule::OutOfScopeUnreadEntity)` at its step 3.

**4. The order of the checks does not change.** A document that breaks a rule checked earlier is
still `NotWellFormed` with that rule. The same documents are accepted, and the same rule or limit is
named for every other.

**5. The rule IDs do not change.** Both stay in `Rule`, with their strings. The doc comment of `Rule`
says that these two are not well-formedness rules.

**6. The theorems.**

| Statement | Change |
|---|---|
| T5 `t5_sound`, T6 `t6_complete` | None |
| T7 `t7_exact` | Its text does not change. `outcome_ok`, which it uses, gains the arm `OutcomeX::Unsupported(r) => o == Outcome::Unsupported(r)` |
| T7 `t7_classes` | One more conjunct: the parser returns `Unsupported` exactly when the spec does |
| T4a, T4b | None |

Both changes make the statements say more, not less: the parser must now also tell the two kinds of
rejection apart.

**7. What callers see.**

| Interface | Now | After |
|---|---|---|
| C interface and preload library | null document; `XML_ERR_UNDECLARED_ENTITY` or `XML_ERR_UNSUPPORTED_ENCODING`; message `pruvo: OUT-OF-SCOPE-...` | The same |
| `pruvo-xmllint` | `parser error : pruvo: OUT-OF-SCOPE-...`, xmllint's exit status for a document it cannot read | The same |
| W3C suite run | A rejection: counted as a disagreement on a `valid` or `invalid` test, and as an agreement on a `not-wf` one | Its own count, neither agreement nor disagreement, for every type of test |
| Differential runs | Compared as a rejection | Listed apart, as documents over the budget are |

In the suite run, `rmt-e3e-13` moves from the disagreements to the unsupported, and `rmt-ns10-006`,
an `error` test, from the rejected to the unsupported.

## Alternatives considered

- **Keep `NotWellFormed` and publish a note.** Nothing to prove, but the formal statement stays wrong
  for these documents, and the note has to go wherever a verdict does.
- **An enum of its own, `Unsupported(Feature)`.** Its type would rule out `Unsupported` with a
  well-formedness rule. It would also take two IDs out of `Rule`, which `rules.rs` promises never to
  do. `rejected` gives the same guarantee for what the spec returns.
- **`ResourceLimit` for both.** A limit depends on the caller's budget, and a larger one can lift it.
  No budget lifts these.
- **Check the namespace constraints before the unread entity,** so that `Unsupported` would say more.
  They read the tree, and this document has none.

## The PR

One PR, since `Outcome` and `OutcomeX` are matched without a wildcard in every crate that reads them:
the ledger entry; `model::Outcome`, `rejected`, `spec_document_result` and `spec_bytes_result`; the
checkers and `outcome_ok`; `t7_classes`; the parser and its proofs; the C interface, the preload
library, `pruvo-xmllint` and the harness; and the docs that describe the outcome (plan §4 and §5.1,
decisions 0012, 0014 and 0017, `formats/xml/docs/traceability.md`).

`formats/xml/docs/conformance.md` is regenerated from a suite run, not edited.

## Points to check in review

- That "no verdict" (point 2) is the meaning wanted for both cases.
- That an unsupported document counts as neither agreement nor disagreement in the suite run
  (point 7), including for a `not-wf` test.
- The two changes to frozen statements (point 6).
