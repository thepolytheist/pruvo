# Security policy

Pruvo is pre-release; no version is supported for production use yet.

## Reporting a vulnerability in Pruvo

Report privately through GitHub's private vulnerability reporting on this repository
(Security tab, "Report a vulnerability"). Please do not open a public issue.

Particularly relevant: any input on which the parser and the spec disagree, any panic,
unbounded resource use, or an out-of-scope feature (such as external entities) that is not
rejected. Since those properties are meant to be proven, a report also points at a gap in
the proofs or the trusted computing base.

## Bugs found in libxml2, expat or Xerces-C

Differential testing will find bugs in the reference implementations. Security-relevant ones
are reported to those projects under coordinated disclosure before any public ledger entry
describes them.
