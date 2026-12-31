# Security policy

Pruvo is pre-release; no version is supported for production use yet.

## Reporting a vulnerability in Pruvo

Report privately through GitHub's private vulnerability reporting on this repository
(Security tab, "Report a vulnerability"). Please do not open a public issue.

Particularly relevant: any input on which the parser and the spec disagree, any panic,
unbounded resource use, or an out-of-scope feature (such as external entities) that is not
rejected. Since those properties are meant to be proven, a report also points at a gap in
the proofs or the trusted computing base.

## Vulnerabilities found in other parsers

Pruvo compares its specs and parsers with other implementations of every format, and that finds
bugs in them. This policy covers every parser we test against, for every format, now and later.

- A bug that may matter for security is reported privately to the project's maintainers first,
  through the channel their own security policy names if they have one.
- Until they have had time to answer, nothing public here gives its details. The ledger may hold an
  entry that says only that a finding is withheld. The full entry follows later.
- Other bugs are not embargoed. The ledger describes them, and says whether they were reported.

If you find such a vulnerability with Pruvo, please report it to that project, and do not
describe it in a public issue here.
