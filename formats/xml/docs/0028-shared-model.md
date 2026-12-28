# 0028: Shared strings in the parser's model

- **Status:** Accepted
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
3. **What reads the model.** `formats/xml/ffi/core/src/tree.rs` builds the libxml2-shaped tree from
   `DocumentX`. It reads the names, attributes and declarations and ignores the bindings in scope.
   The preload library and `pruvo-xmllint` read that tree, not `DocumentX`. The theorems read
   `DocumentX` through `interp::outcome::outcome_ok`, which holds when
   `interp::docmodel::doc_ok` says that `DocumentX` stands for the spec's `model::Document`.
4. **`vstd` specifies `Rc`.** Its view of an `Rc<T>` is the view of the `T` it holds.
   `Rc::new` and `clone` keep that view, and reading through the `Rc` gives the `T`. A probe
   module verified this on the pinned Verus. So a shared value reads exactly as a copy does, in
   every specification that views it.

## Decision

1. **The model shares through `Rc`.** Two fields of the exec model change type:
   - A start tag's bindings in scope, in `MEventX::Start`, become an `Rc<Vec<BX>>`.
   - A `NameX`'s namespace URI becomes an `Option<Rc<Vec<u32>>>`.
2. **The parser shares where it can.**
   - An element whose start tag declares no namespace takes a clone of its parent's bindings,
     with no new list.
   - Each namespace URI the document uses is held once, as in `nsx::ns_setup`'s table of names.
     Names take a clone of it.

   Local names, prefixes, attribute values, text, comments and processing instructions stay
   copies. If a later profile shows that they matter, they can be shared the same way.
3. **No view changes.** `name_v`, `nbs_v`, `mev_v`, `mevs`, `doc_ok` and `outcome_ok` keep their
   definitions, because an `Rc` views as what it holds. The spec does not change, and neither do
   T5, T6 and T7 or anything beneath them. The proofs about namespace processing state the same
   things. They only gain the step that a clone views as the value it was cloned from.
4. **The cost bound is unchanged.** A clone costs one step, where the copy it replaces cost its
   length. T4b charges the accepted document's size, `out`, on the spec's `model::Document`, so the
   namespace stage still fits in the same bound with room to spare.
5. **The readers change little.** `tree.rs` and the tests that build models by hand
   (`formats/xml/ffi/tests/tree.rs` and the parser's and spec's tests) read through the `Rc` or wrap values in
   one. The model is not sent between threads: the preload library and `pruvo-xmllint` build
   libxml2's tree from it on the thread that parsed. So `Rc` being `!Send` costs nothing.
6. **In what order.**
   - PR 1: this record.
   - PR 2: the two fields, namespace processing (`nsscope.rs`, `nsproc.rs`) and the interp checker
     that builds them, the proofs that follow, and the readers. Then the profile is measured
     again.
   - PR 3: `formats/xml/docs/bench.md` regenerated, and whether local names and the tree walk's copies need the
     same treatment.

## Alternatives considered

- **Tables of URIs and of scopes, indexed from the events.** These share as much, but the views
  must then read through the tables. That changes `doc_ok` and `outcome_ok` beneath the frozen
  statements of T5 to T7, and every proof about namespace processing. `Rc` shares without
  touching any of them.
- **Smaller allocation fixes alone.** Sizing vectors up front and dropping temporary event lists
  early keep the model's shape. They save tens of millions of instructions, not the 200 million
  or so that the copies and their frees cost.
- **Leave the bindings in scope out of the parser's model.** The spec's `model::Element` has
  them, so the parser must produce them. Removing them from the spec is a spec change with its own
  ledger entry, and nothing in the spec is wrong.

## Consequences

- `MEventX` and `NameX` change two field types. Code that builds them wraps values in an `Rc`;
  code that reads them is mostly unchanged, since `Rc` dereferences to the value.
- The model a caller holds is smaller, and freeing it is cheaper. Callers of `pruvo-xml-ffi-core`
  read the same tree as before.
- AGENTS.md's layout rows for `formats/xml/parser/` and `formats/xml/ffi/` describe the sharing when PR 2 lands.

## Amendments

- **PR 2.** As decided, with these details:
  - `interp::namespaces::ov` takes any string with a `Seq<u32>` view, held or shared, so
    `name_v` keeps its text.
  - The stack's bindings (`nsenv::Bx`) hold their namespace name in an `Rc`, so a name takes a
    clone of its binding's.
  - `ns_pass` keeps a stack of the open elements' bindings in scope (`ins_ok`). A tag that declares
    nothing clones its parent's, and its parent's places in scope, in place of `scope_next`.
  - The spec crate and the namespace proofs verified unchanged, apart from those two stacks'
    invariants.

  Under callgrind, the large document fell from 0.889 to 0.753 billion instructions, and
  namespace processing from 208 to 109 million. The ns document fell from 1.32 to 1.25 billion,
  and the entity document from 0.50 to 0.47 billion.
- **PR 3 folded into PR 2.** `formats/xml/docs/bench.md` and `formats/xml/docs/bench.tsv` are regenerated in PR 2. Whether
  local names and the tree walk's copies need the same treatment is left to a later profile: the
  cascade (261 million instructions on the large document) and the tree walk (186 million) now
  cost more than namespace processing.
