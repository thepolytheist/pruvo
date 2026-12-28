# 0029: The C tree built from the model, without a Rust tree between

- **Status:** Accepted (thepolytheist/pruvo#245). Carried out: PR 1, the walk with
  `tree::build` on it (thepolytheist/pruvo#246), and PR 2, `capi`'s sink (see the amendment
  below for what it measured).
- **Date:** 2026-12-26
- **Plan step:** Phase 4, step 5 (plan §7), the 2× target of gate G4 ([decision
  0026](0026-benchmarks.md)). Amends item 9 of [decision 0023](0023-c-interface.md).

## Context

1. **The 2× target is measured through the C interface.** Decision 0026 times `xmlReadMemory`
   then `xmlFreeDoc`, so everything after the verified parse counts: the tree built in safe Rust
   (`pruvo_xml_ffi_core::tree::build`), its move into `malloc`ed C structs (`capi::build::doc_to_c`)
   and the frees.
2. **A third of the C interface's work is after the parse.** Under callgrind, one parse of each
   benchmark document through `formats/xml/bench/readmem.c` (its `check` mode) at
   commit 39877e3 (thepolytheist/pruvo#244), in millions of instructions:

   | document | libxml2 | pruvo | `parse_checked` | `tree::build` | `doc_to_c` | model's drop | `xmlFreeDoc` |
   |---|---|---|---|---|---|---|---|
   | large | 396.7 | 1085.3 | 609.8 | 176.8 | 184.1 | 43.6 | 70.7 |
   | namespace-heavy | 429.2 | 1750.3 | 1063.3 | 248.2 | 237.7 | 130.9 | 69.8 |
   | entity-heavy | 123.6 | 555.6 | 425.7 | 50.6 | 47.0 | 11.5 | 20.4 |

3. **Most of that is allocation, and each string is allocated twice there.** `tree::build`
   turns each of the model's strings (`Vec<u32>`) into a `String` (`tree::chars`, 91 M of the
   large document's 177 M) and grows each element's child list; `doc_to_c` then copies each
   `String` into a `malloc`ed C string and drops the Rust tree (47 M on the large document). An
   ASCII fast path for `tree::chars` saved under 3 M: the cost is the allocations, not the
   encoding.
4. **Item 9 of decision 0023 asks for the Rust tree.** "The tree is built in safe Rust first
   (`formats/xml/ffi/src/tree.rs`, owned nodes) and only then moved into `malloc`ed C structs." Its reason
   is that the tree's logic (the namespace references, the defaulted attributes left out without
   `XML_PARSE_DTDATTR`, the checks on the model's invariants) stays out of `unsafe` code. That
   reason holds; the owned tree is one way to keep it, not the only one.
5. **The Rust tree has other users.** `pruvo-xmllint` writes it (decision 0025) and the preload
   library replays it as SAX2 events (decision 0024). They keep it.

## Decision

1. **One walk of the model, in safe Rust, with a sink.** `pruvo_xml_ffi_core::tree` gains a walk of
   a `DocumentX` that does all of `tree::build`'s work in the same order: the XML declaration's
   values, the `Misc` around the document element, each element's namespace declarations, its
   name's and its attributes' `NsRef`s from the scope, the attributes kept by `dtdattr`, and each
   text, comment and PI. It checks every invariant `tree::build` checks, with the same
   `TreeError`s, before it hands anything on. It calls a sink, a trait with one method per kind
   of node (start and end of an element, an attribute, a namespace declaration, text, comment,
   PI, the document's values, the first use of the `xml` namespace). Strings are passed borrowed
   as the model's code points, already checked to be characters, with their UTF-8 length.
2. **`tree::build` is that walk with a sink that builds the owned tree.** Its result does not
   change, so `pruvo-xmllint` and the preload library do not change, and the walk is tested
   through them as well as through the C interface.
3. **The C interface's sink allocates and links C structs, nothing else.** `capi` implements the
   sink: each method allocates its node with `calloc`, links it as `append` does today, and
   writes its strings' UTF-8 straight into one `malloc` of the length the walk gave, through a
   safe encoder in `pruvo_xml_ffi_core` (`encode_into(&[u32], &mut [u8])`) on a slice made from the
   allocation. The `xmlNs` of a `NsRef` is found as today, from the frames of the elements open.
   The `xml` namespace's `oldNs` is made at its first use. On an allocation failure or a
   `TreeError` the sink stops the walk and the partial document is freed with `xmlFreeDoc`, as
   now.
4. **Item 9 of decision 0023 reads, after this record:** "The tree's logic is safe Rust
   (`pruvo_xml_ffi_core::tree`): one walk of the model that checks it and resolves its namespace
   references, handing each node to a sink. `capi`'s sink only allocates, encodes into its
   allocations and links the C structs." The rest of item 9 (`unsafe` in `capi/` alone, a
   `SAFETY` comment on every `unsafe` block, `catch_unwind` at each entry point) stays.
5. **Nothing else of decision 0023 changes.** The mapping of item 2 is the same: the trees are
   compared as they are now, by the ABI tests against libxml2 (`formats/xml/ffi/tests/c_abi.rs`), with and
   without the preload library, and the `capi` fuzz target runs the new sink under
   AddressSanitizer.
6. **Two PRs.** PR 1: the walk and the sink trait in `pruvo_xml_ffi_core`, with `tree::build` on
   it, and a test that the old and the new `build` give equal trees over the W3C suite's
   accepted documents and the benchmark corpus. PR 2: `capi`'s sink, `doc_to_c` replaced, the
   numbers of context item 2 measured again, and `formats/xml/docs/bench.md` regenerated.

## Alternatives considered

- **Keep the Rust tree and cut its allocations** (reserving child lists, interning names).
  Each string would still be allocated twice, once as a `String` and once in C; the growth of
  child lists is a small part (context item 3).
- **Walk the model in `capi` directly.** The fastest and the shortest, but the namespace
  resolution, the `dtdattr` filter and the invariant checks would move into the module allowed
  `unsafe`, which item 9 of decision 0023 keeps small for review. The sink keeps them safe.
- **Encode the UTF-8 in the verified parser,** so the model holds bytes. The parser's model is
  the spec's `model::Document` of code points; changing it means new spec definitions and
  proofs (decision 0028 did that for sharing). Larger, and it does not remove the second copy.
- **Make the C structs point into one arena.** `xmlFreeDoc` and callers free nodes and strings
  one by one with `xmlFree` (decision 0023, item 8), so each needs an allocation of its own.

## Consequences

- On the large document the walk and the C build should cost about the C build's own
  allocations: about 200 M instructions fewer, about 885 M in all, 2.2 times libxml2. On the
  namespace-heavy document about 270 M fewer (3.4 times), on the entity-heavy one about 60 M
  fewer (4.0 times). The rest of the gap is in the verified parse, where speed work goes next;
  this record alone does not reach the target.
- `formats/xml/ffi/README.md`, `AGENTS.md`'s `formats/xml/ffi/` row and the root `ELI5.md` describe the walk and the
  sink in PR 2, and decision 0023's status line points here.
- The trusted code is about as large as now: the sink replaces `doc_to_c`'s walk of the owned
  tree, and `tree::build` becomes the second sink.

## Amendment (PR 2, measured)

Measured as context item 2 was, one parse of each benchmark document through `formats/xml/bench/readmem.c`
(`check`), in millions of instructions:

| document | libxml2 | before (commit 39877e3) | after PR 1 | after PR 2 | after / libxml2 |
|---|---|---|---|---|---|
| large | 396.7 | 1085.3 | 1096.6 | 934.0 | 2.35 |
| namespace-heavy | 429.2 | 1750.3 | 1724.8 | 1517.0 | 3.53 |
| entity-heavy | 123.6 | 555.6 | 558.4 | 517.6 | 4.19 |

The large document gains 151 M, not the 200 M estimated, because most of what is left
(225 M) is the C structs' own allocations, which libxml2 makes too: a `calloc` per node and
attribute, a `malloc` per string (each text node's and attribute value's `"text"` name among
them, which libxml2 shares as a constant and this shim, by item 8 of decision 0023, does not).
The encoding of ASCII strings into their allocations is a copy of the code points' low bytes.
`formats/xml/docs/bench.md` is regenerated at this PR's commit; its earlier run was at db8f6bb, before
thepolytheist/pruvo#242 to #246, so its change is not this record's alone.
