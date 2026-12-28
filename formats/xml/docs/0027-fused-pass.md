# 0027: A fused pass for documents without a document type declaration

- **Status:** Accepted 2026-12-24 (thepolytheist/pruvo#238). Amended 2026-12-24: item 1's dispatch
  is made by the fused pass itself, and item 7's PR 2 carries only the lemma (see item 7). Amended
  again in PR 3: the dispatch is in the staged cascade, after the recognizer, and PR 3 leaves out
  the checks a document without a `doctypedecl` cannot fail instead of writing a new grammar
  pass (see item 7). Item 7's PR 4 is superseded by decision 0028.
- **Date:** 2026-12-24
- **Plan step:** Phase 4, step 5 (plan §7), the 2× target of gate G4 ([decision
  0026](0026-benchmarks.md), item 6: "Closing the rest likely needs a fused single pass, proven
  equal to the spec, for documents with no general entities. That is a parser design change, with
  its own decision record, once these fixes have been measured.")

## Context

1. **The fixes of decision 0026, item 6, are measured.** thepolytheist/pruvo#234, #235, #236 and
   #237 scan the document element once, keep its roots and spans for the later stages, and size
   vectors up front. Under callgrind, one `pruvo-xmllint --noout` run fell as follows:

   | Document | Before | After |
   |---|---|---|
   | Large records | 1.42 billion instructions | 1.05 billion |
   | Namespace-heavy | 1.97 billion | 1.42 billion |
   | Entity-heavy | 0.66 billion | 0.50 billion |

   libxml2 needs about 0.42 billion for the first document and 0.46 billion for the second. The
   report (`formats/xml/docs/bench.md`) puts pruvo at 3.6 to 8.3 times libxml2's median time. No kind is
   within 2×.
2. **What is left is the staged design itself.** The parser follows the spec stage by stage
   (decision 0018). It decodes, normalizes line ends, then recognizes the document into a
   skeleton. It then runs the cascade of checks, walks the tree, and does namespace processing
   and the model, each a pass over text held as 32-bit code points or over the events.
   - For the large document, the profile spreads over these passes. No one function is above
     11% of the instructions.
   - Allocation is about a fifth of the run.
   - Further fixes of the kind already made save a few percent each.
3. **Most documents have no document type declaration.** That includes two of the benchmark's
   three generated kinds, most of the small batch, and much XML in use. Without one, much of the
   spec's cascade (`outcome::spec_document_result`) is settled before it starts:
   - There is no internal subset, and no general entity but the five predefined ones.
   - Expansion has nothing to read, and no default value exists.
   - `OUT-OF-SCOPE-UNREAD-ENTITY` cannot apply.
   - The DTD side of the namespace name rules is empty.

   What remains is:
   - the grammar of the document, rule [1];
   - Legal Character on the document element's character references;
   - Element Type Match and Unique Att Spec;
   - Entity Declared, for any reference to a name other than the five;
   - the tree side of the namespace name rules, which also reads the targets of the processing
     instructions before and after the document element;
   - the tree's limits;
   - the four namespace constraints;
   - the model.
   
   Every one of these reads the document once, from start to end: the `Misc` before the document
   element, the element, and the `Misc` after it.

## Decision

1. **A second path for documents without a document type declaration.**
   - **Dispatch.** `parse` first decodes and normalizes the text as now. It then finds the prolog.
     If the prolog holds no `doctypedecl`, the document goes to the fused pass; otherwise it goes
     to the staged path, unchanged. (Amended: the fused pass finds the prolog itself, as the first
     part of its one loop, and hands the document to the staged path when it meets a
     `doctypedecl`. The staged path finds the prolog inside its cascade, so a separate scan in
     `parse` would read the prolog twice.)
   - **Theorems.** The dispatch is part of `parse`, so T5, T6 and T7 keep their statements: `parse`
     still returns `outcome::spec_bytes_result`. T4b's work bound keeps its statement as well, and
     the fused pass must fit within it.
2. **The fused pass reads the document once.** It runs as one loop with an explicit stack, like the
   recognizer of decision 0018. The loop covers the `Misc` before the document element, the
   element, and the `Misc` after it. In that loop it does all of the following:
   - It recognizes the grammar.
   - It checks Element Type Match and Unique Att Spec, and Legal Character on character
     references.
   - It looks up every entity reference among the five predefined names.
   - It checks the names against `QName` and `NCName`. That includes the target of every
     processing instruction, in the `Misc` around the element as well as inside it (`<?p:q?><a/>`
     breaks `NS-P-4-NCNAME`).
   - It keeps the namespace scope and checks the four namespace constraints.
   - It counts the tree's measures.
   - It records the document's events as spans of the text.

   The model is built from those events only after the last check passes (item 5). The text and
   attribute values are copied once, into the model.
3. **Verdicts in the spec's order, not the document's.** The spec reports the first rule of its
   cascade that the document breaks, wherever in the document that is. For example, a grammar error
   late in the document outranks an Element Type Match error early in it. So the pass works like
   this:
   - It stops at the first grammar error, since rule [1] comes first.
   - For every other rule it keeps a flag and reads on.
   - At the end it reports the first flagged rule, in the cascade's order.

   The proof shows that each flag is the spec's constraint at the document's one split. That is
   what `splitok.rs` and `cascade.rs` do for the staged path.
4. **The proof reuses the staged path's lemmas.** Two pieces carry the argument:
   - A lemma states the spec's outcome for a document whose prolog has no `doctypedecl`, with the
     DTD-side terms set to what they are then:
     - an empty DTD as read;
     - no expansion;
     - nothing unread;
     - no default values.

     That lemma is proven once, from the definitions in `formats/xml/spec/src/`. It changes none of them.
   - The pass is then proven equal to that simplified outcome. Its parts reuse the existing
     recognizers and lemmas where they apply: the leaves, `tags.rs`, `nscheck.rs`, `nsproc.rs`
     and `docmodelx.rs`.
   - Nothing in `formats/xml/spec/` changes. The new spec-side lemmas, if any, go in `formats/xml/spec/src/interp/`.
5. **Cost.** T4b bounds the work by the input's size and, for an accepted document, the output's.
   It counts a rejected document's output as zero. The pass meets that in two parts:
   - **The loop is linear in the document's length**, times the logarithm that the namespace
     scope's lookups cost (decision 0018, section 5). It copies nothing whose size could exceed
     the input's. The events are spans, and the scope holds each declaration once, as `nsenv.rs`
     does.
   - **The model is built after acceptance.** Each element's model lists every binding in scope at
     it. So the model can be much larger than the input: an element with `k` bindings in scope and
     `m` children gives `m · k` copied bindings. That copying happens only after every flag is
     clear, and its cost is within the accepted output's size, `out`, as the staged path's
     namespace processing is. A document rejected late, after Element Type Match on its last tag,
     say, never pays for it.

   Every loop counts its steps, and the ghost cost is bounded the same way as elsewhere. The two
   parts fit inside T4b's bound, with `bind_work` and `ref_work` both zero for such a document.
6. **Not yet in scope.**
   - **Documents with a document type declaration** keep the staged path, entity-heavy ones
     included. A fused pass for those would also need expansion: reading each replacement text's
     events once and replaying them. That is a later record, once this one is measured.
   - **The text representation** (32-bit code points) is unchanged. Holding UTF-8 bytes instead
     would touch every recognizer and is not needed for the pass.
7. **In what order.**
   - PR 1: this record.
   - PR 2: the dispatch, and the lemma of item 4 for documents without a `doctypedecl`. The fused
     pass at first returns the staged path's result, so behavior is unchanged. (Amended: PR 2 is
     the lemma alone, `formats/xml/parser/src/nodtd.rs`: `nodtd_result` and `lemma_document_nodtd`. With the
     dispatch made by the fused pass, a fused entry that returned the staged result would only call
     the staged path, so the dispatch lands in PR 3 with the pass. Behavior is unchanged.)
   - PR 3: the pass's grammar and the XML 1.0 constraints, proven against the simplified cascade
     through the tree's limits. (Amended: the recognizer of decision 0018 stays, since its
     skeleton is what the stages after the cascade read. The cascade branches on the skeleton's
     `doctypedecl`. Without one it leaves out the kind walk, the checks of replacement texts,
     Element Type Match in replacement texts and the tree's limits, each proven to hold by the
     lemmas of `nodtd.rs`, and checks expansion with `ndx::nodtd_expansion`: Legal Character and
     Entity Declared on the document element's own references, with the same state and cost bound
     as `expansion_state`. Two exec speedups come with it: the reference scan skips the runs its
     state stays in (`rtrefs::skip_quiet`), and two attribute names are compared without
     sorting. On the large benchmark document the parse goes from 1.045 G to 0.889 G instructions,
     against libxml2's 0.42 G. The rest of the gap is after the cascade: the tree walk, namespace
     processing and the model, about 0.5 G, which PR 4 takes up. A single fused loop is still the
     route if those stages cannot be made fast enough apart.)
   - PR 4: the namespace constraints in the same loop, then the model built from its events after
     acceptance, and the switch-over, with `formats/xml/docs/bench.md` regenerated. (Amended: superseded by
     [decision 0028](0028-shared-model.md). After PR 3 the cost left is mostly allocation in the
     model, not the number of passes, so the stages after the cascade keep their loops and the
     model shares its strings through `Rc`. There is no switch-over: the cascade's branch of PR 3
     is the dispatch. Decision 0028's own PRs regenerate `formats/xml/docs/bench.md`.)
   - Follow-up after decision 0028: the cascade's branch also leaves out
     `OUT-OF-SCOPE-UNREAD-ENTITY`. Without a document type declaration, once expansion is within
     budget, every reference names a predefined entity (`nsoos::lemma_nd_oos`). For every
     document, Legal Character on the document element's character references first checks, in one
     pass, whether any `&` is followed by `#`, and runs the reference scan only if one is
     (`legal::lemma_scan_no_cr`).
   - Then, without a document type declaration, Entity Declared is read off expansion's own check
     of the document element's references, and the DTD side of the two namespace name rules is
     known to hold: the references all name predefined entities, whose names are NCNames. Both
     rest on `refsin::lemma_element_in_refs`: an element meets `entities::element_in(ok)` exactly
     when every name in its references (`expansion::element_refs`) is in `ok`.
   - Later, for every document: Entity Declared is read off expansion when the document is within
     budget, since expansion checks the same references (`xresult::lemma_declared_by_expansion`).
     A document that expansion rejects, or stops at a limit, is still walked for it, as the
     constraint comes first in the spec's order (`cascade::expand_x`).

## Alternatives considered

- **Keep making incremental fixes.** Each one left saves a few percent, and the profile has no
  single large target left on these documents.
  - Twenty such fixes might reach 2× on the large documents. Each adds proof work to the staged
    path, and none removes a pass.
  - Fixes of that kind still fit the entity-heavy documents, which this record leaves on the staged
    path.
- **A fused pass for every document.** Expansion, the reference graph and the default values make
  the general case much larger. Documents without a document type declaration are the common case
  and the simpler proof. They come first.
- **Relax the 2× target.** The plan sets it and decision 0026 kept it. This record is the route
  that decision named.

## Consequences

- From PR 3 on, two paths will exist in `formats/xml/parser/`, both proven to give `spec_bytes_result`. A bug
  in the dispatch cannot change the outcome, because the theorem covers `parse` whichever path it
  takes. Until then `parse` takes only the staged path.
- Once the dispatch lands, the differential fuzzers (`formats/xml/fuzz/`) and the W3C suite run will reach
  both paths with no change of their own.
  - Of the suite's documents, those with no document type declaration will take the new one.
  - The mutation corpus needs seeds of both kinds. It already has them.
- After the switch-over in PR 4, the benchmark's large and namespace-heavy kinds will measure the
  new path, and the entity-heavy kind the staged one. The report will say which path each kind
  takes.
- AGENTS.md's layout row for `formats/xml/parser/` and the ELI5 guides gain the new path when it lands, in
  PR 2 to PR 4.
