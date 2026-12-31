# 0034: Claims files and signed releases

- **Status:** Accepted ([#319](https://github.com/thepolytheist/pruvo/pull/319)). The maintainer asked for claims files and
  signed GitHub releases on 2026-12-30.
- **Date:** 2026-12-31

## Context

The maintainer is building a registry of vetted libraries that coding agents can search. Each entry says what a
library is for, what is proven of it and what its limits are. Pruvo's parsers are candidates, but what is true of them is
spread over theorem files, records and READMEs that a program cannot read. And there is nothing to point at: no
crate has a version, and no release exists.

## Decision

### 1. A claims file for each format: `formats/<format>/claims.json`

It has the public functions and what a caller must make sure of, the claims, the trusted base, the limits, what was
tested, whether a person's check of the spec is on record, how to check the proofs again, and the versions of the tools.
Its shape is
[`docs/claims.schema.json`](../claims.schema.json).

- **A claim is about functions, not about a crate or a format.** XML shows why: its parser is proven, and the check of its
  sizes in front of it is not.
- **`proven`, `trusted` and `tested` are three words for three things**, and every package, function and claim has one.
- **Each claim lists what it trusts**, from the trusted base, so a fault in one part shows which claims it touches. Only a
  bound on work, for example, trusts the count of steps. A person decides these lists, and `check` only finds
  entries that do not exist or that no claim uses.
- **Each hazard says what the caller must do.**
- **The prose is written by a person or an agent. The Verus text beside it comes from the code.** `scripts/claims.py write`
  copies each theorem statement, contract and constant, and `check`, which CI runs, fails when one differs. So a
  statement cannot change without its claim showing up in the same pull request.
- **`check` also follows each claim to its proof**: the statement must be in the `ensures` of the function or lemma that the
  claim names, directly or through the statements it is made of. Verus checks that function.
- **What no script can check** is that the prose says what the statement says. That is for the reviewer.

HTML has a claims file for its tokenizer, the part that is proven. It says that tokens alone are not a safe way to
read a page. `release.yml` does not offer HTML until its tree builder is proven too.

### 2. A release for each format

`.github/workflows/release.yml` publishes one format at a time, as the tag `json-v0.1.0`, with five files:

| File | What it is |
|---|---|
| `pruvo-json-0.1.0.tar.gz` | The source of the parser, its spec and what they need, as a Cargo workspace of its own |
| `pruvo-json-0.1.0.claims.json` | The claims file |
| `block.yaml` | Its manifest for the [Bricsen](https://github.com/bricsen/bricsen) registry. `json-v0.1.0` has none |
| `pruvo-json-0.1.0.sha256` | The digests of the three above |
| `pruvo-json-0.1.0.sigstore.json` | The signature on those three, as a Sigstore bundle, to check them without GitHub's API. `json-v0.1.0` has none |

- **The archive can be proven again by whoever has it.** `scripts/release.py` takes the files of one commit and changes two:
  `Cargo.toml` and `Cargo.lock` name only what is in the archive. `cargo verus verify --workspace --locked` then checks every
  proof, `vstd`'s included, and the same commit always gives the same bytes.
- **The Bricsen manifest is written, never edited.** `scripts/block.py` makes it from the claims file and
  `formats/<format>/bricsen.json`, which has only what the registry adds: what the block is for, ids for the conditions, and
  which function each test ran. It names the commit and the archive's digest, so it is in neither. The maintainer asked
  for it on 2026-12-30. `scripts/check-block.sh` checks it with the registry's own checker before a release.
- **Every crate shares one version**, now 0.1.1. A release of any format takes the workspace's version, and a version
  is published once.
- **Every release is marked as a pre-release** while [SECURITY.md](../../SECURITY.md) supports no version for production.

### 3. What the signature says

The workflow signs these files with GitHub's artifact attestations, through Sigstore. The attestation is SLSA build
provenance: this workflow, in this repository, built these bytes from that commit. It is the publisher's word.

**It does not say that the proofs hold.** The workflow publishes only a commit of `main` on which CI passed, and CI verifies the
whole workspace there. But that is still this repository's word about itself. A second workflow here that signs "proven" would
add a second name and not a second party. Someone who needs more runs the proofs on the archive, and signs that
themselves.

### 4. Who publishes

A person starts the workflow on `main` and ticks `publish`. Without it, and on pull requests, it only builds and tests the
archives. A signature goes into a public log and cannot be withdrawn, and so a release is never a side effect of a merge.

## Alternatives considered

- **crates.io.** It refuses git dependencies, and `vstd` is pinned by git commit, the one Verus was built from. The
  package on crates.io with the same version number, `0.0.0-2026-11-22-0344`, differs from that commit in `pervasive.rs`,
  `std_specs/alloc.rs` and `std_specs/control_flow.rs`. The proofs would have to pass against the package, which is
  possible and is a decision of its own.
- **Claims generated from the theorems alone.** Verus text is exact, but says nothing about hazards, scope or what is
  trusted, which callers need most.
- **Comments in the code as the source of the prose.** One place less to edit, but trusted files would then change for
  the sake of wording.
- **One archive for all formats.** Someone who wants JSON would have to take XML's proofs, which take most of the time to
  verify.
- **A digest of the spec in the claims file.** It would change with every comment. The archive's digest covers the
  spec.

## Consequences

- A pull request that changes a frozen statement, a contract, a constant or a pinned tool must also run
  `scripts/claims.py write`, and its reviewer reads the claim again.
- A new format writes its claims file with its parser's proof.
- The claims files say that JSON's and TOML's specs have no recorded check of each definition by the maintainer, and
  that XML's has one in part. Once there is one, the field changes.
- A change to the schema that could break a reader raises `schema_version`.
