# 0028: Shared strings in the parser's model

- **Status:** Proposed
- **Date:** 2026-12-24
- **Plan step:** Phase 4, step 5 (plan §7), the 2× target of gate G4 ([decision
  0026](0026-benchmarks.md)); the stages after the cascade, PR 4 of [decision
  0027](0027-fused-pass.md).

## Context

1. **After decision 0027's PR 3, most of the parse is allocation.** Under callgrind, one
   `pruvo-xmllint --noout` run on the benchmark's large document takes 0.889 billion instructions;
   libxml2 takes 0.42 billion. Of the 0.889 billion:

   | Part | Instructions |
   |---|---|
   | `malloc`, 940,000 calls, about 12 per element | 145 million |
   | `free` | 85 million |
   | Dropping the model at the end | 82 million |
   | Namespace processing, `nsproc::ns_pass` | 208 million |
   | The tree walk, `pwalk::tree_walk` | 185 million |

   Inside namespace processing, `nsscope::scope_next` takes 86 million. Half of that copies
   namespace URIs, and the rest grows the lists that hold them. `qname_model` and `att_models`
   take about 65 million more, mostly copying names.
2. **The model copies what it could share.** The parser returns `interp::docmodel::DocumentX`,
   whose events are `interp::namespaces::MEventX`. Each start tag carries:
   - its name, as a `NameX` with its own copies of the namespace URI, prefix and local name;
   - its attributes and namespace declarations, each with the same copies;
   - every binding in scope at it, as a list of `(prefix, URI)` copies.

   Every element of a document with no namespace declarations has the same one binding in scope:
   `xml`, to its 36-character URI. So the parser allocates and frees that URI once per element.
   Nearly every element of any document has the same bindings in scope as its parent.
3. **What reads the model.** `ffi/core/src/tree.rs` builds the libxml2-shaped tree from
   `DocumentX`. It reads the names, attributes and declarations and ignores the bindings in scope.
   The preload library and `pruvo-xmllint` read that tree, not `DocumentX`. The theorems read
   `DocumentX` through `interp::outcome::outcome_ok`, which holds when
   `interp::docmodel::doc_ok` says that `DocumentX` stands for the spec's `model::Document`.

## Decision

1. **Tables of shared strings in `DocumentX`.** The model gains two tables, built during
   namespace processing:
   - `uris`: each namespace URI the document uses, once.
   - `scopes`: each distinct list of bindings in scope, once, as indices into `uris` with their
     prefixes.
2. **Events refer to the tables.**
   - A `NameX`'s namespace is an index into `uris`.
   - A start tag's bindings in scope are an index into `scopes`.
   - An element whose start tag declares no namespace has the scope of its parent, so the parser
     pushes no new entry.

   Local names, prefixes, attribute values, text, comments and processing instructions stay as
   they are. If a later profile shows their copies matter, a follow-up can share them the same
   way.
3. **The views follow the tables.** `name_v`, `mev_v`, `mevs` and `doc_ok` read through the
   tables, so a `DocumentX` still stands for exactly one `model::Document`. That document is the
   spec's.
   - Only definitions in `spec/src/interp/` and `parser/` change. Nothing in the spec's
     definitions does.
   - The statements of T5, T6 and T7 keep their text: `outcome_ok(chars_of(x), r,
     spec_bytes_result(x, b))`.
   - What changes is `outcome_ok`'s definition beneath them, which this record approves. It still
     says that `r` is the spec's outcome, now read through the tables.
4. **The cost bound is unchanged.** T4b charges the accepted document's size, `out`, measured on
   the spec's `model::Document`. The tables are no larger than that document, so the namespace
   stage still fits in the same bound.
5. **`pruvo-ffi-core` resolves the indices.** `tree.rs` looks names up in `uris` when it builds
   libxml2's tree. The C ABI, the preload library and `pruvo-xmllint` see no change.
6. **In what order.**
   - PR 1: this record.
   - PR 2: the tables and the views in `interp/`, namespace processing (`nsscope.rs`,
     `nsproc.rs`) and the document's model (`docmodelx.rs`) building them, the proofs that
     follow, and `tree.rs`.
   - PR 3: `docs/bench.md` regenerated, and the profile measured again to decide whether local
     names and the tree walk's copies need the same treatment.

## Alternatives considered

- **Smaller allocation fixes alone.** Sizing vectors up front and dropping temporary event lists
  early keep the model's shape. They save tens of millions of instructions, not the 200 million
  or so that the copies and their frees cost.
- **Reference-counted strings (`Rc<Vec<u32>>`).** These share without tables, but they still
  allocate one list per element for its bindings in scope. They also need `vstd` specifications
  for `Rc` in every function that touches the model.
- **Leave the bindings in scope out of the parser's model.** The spec's `model::Element` has
  them, so the parser must produce them. Removing them from the spec is a spec change with its own
  ledger entry, and nothing in the spec is wrong.

## Consequences

- `DocumentX` and `MEventX` change shape, and every function that builds or reads them changes
  with it: in `parser/`, `spec/src/interp/` and `ffi/core/src/tree.rs`. The tests that build
  models by hand (`ffi/tests/tree.rs`) change too.
- The model a caller holds is smaller, and freeing it is cheaper. Callers of `pruvo-ffi-core`
  read the same tree as before.
- AGENTS.md's layout rows for `parser/` and `ffi/` describe the tables when PR 2 lands.
