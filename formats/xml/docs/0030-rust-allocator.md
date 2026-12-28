# 0030: mimalloc as the Rust allocator of the C interface and the command line

- **Status:** Accepted (thepolytheist/pruvo#251). Carried out in one PR (see the amendment below).
- **Date:** 2026-12-26
- **Plan step:** Phase 4, step 5 (plan §7), the 2× target of gate G4 ([decision
  0026](0026-benchmarks.md)). Changes the allocator of the trusted base ([decision
  0017](0017-phase3-theorems.md), "The trusted base for Phase 3"; plan §6.4) for two of its users.

## Context

1. **The 2× target is still far on two of three documents.** Through the C interface
   (`formats/xml/bench/readmem.c`, `check`, one parse under callgrind) at thepolytheist/pruvo#250's head
   f5d48ab, in millions of instructions, and the median of `readmem time`'s runs:

   | document | libxml2 | pruvo | ratio | libxml2 wall | pruvo wall | ratio |
   |---|---|---|---|---|---|---|
   | large | 396.7 | 933.7 | 2.35 | 47.7 ms | 157.2 ms | 3.30 |
   | namespace-heavy | 429.2 | 1328.8 | 3.10 | 51.6 ms | 217.2 ms | 4.21 |
   | entity-heavy | 123.6 | 516.8 | 4.18 | 16.3 ms | 61.4 ms | 3.77 |

2. **A quarter to two fifths of the parse is glibc's `malloc` and `free`.** On the parse alone
   (`pruvo-xmllint --noout`), `_int_malloc`, `_int_free`, `malloc` and `free` take 25% of the
   large document's instructions and 37% of the namespace-heavy one's. The verified parser
   allocates a vector per string, per attribute list and per sort (decision 0018's stages each
   build their own tables), and the model holds one per name and value (decision 0028 shares
   what it can). Each verified cut of an allocation so far gave a few percent
   (thepolytheist/pruvo#248 to #250).
3. **The allocator is already trusted, and it is not the parser's.** The proofs say nothing about
   which allocator serves `Vec` and `Rc`: Rust's global allocator sits below them. Decision 0017
   lists "the allocator" in the trusted base; today that is glibc's.
4. **The C tree's memory must stay the C allocator's.** Item 8 of [decision
   0023](0023-c-interface.md) allocates every node and string of the returned tree with `malloc`
   so that a caller's `xmlFree` and `xmlFreeDoc` are right. A Rust global allocator does not
   touch those calls: `capi` calls `malloc` and `calloc` directly.
5. **Measured.** The same build with `mimalloc` 0.1.52 (`libmimalloc-sys` 0.1.49, mimalloc
   3.3.2, MIT licence) as `#[global_allocator]` of `libpruvo_xml_ffi`, default features, everything
   else unchanged:

   | document | instructions | ratio | wall | ratio |
   |---|---|---|---|---|
   | large | 810.4 | 2.04 | 113.3 ms | 2.38 |
   | namespace-heavy | 1048.6 | 2.44 | 136.7 ms | 2.65 |
   | entity-heavy | 487.2 | 3.94 | 60.0 ms | 3.68 |

   With its `secure` feature (guard pages, encoded free lists, randomized allocation), the gain
   is gone: 943.4, 1369.0 and 523.8 M instructions, 250.1, 204.5 and 67.1 ms. On the parse
   alone through `pruvo-xmllint`, the default build gives 542.1, 733.9 and 412.0 M against
   glibc's 649.3, 992.6 and 436.0 M.

## Decision

1. **`libpruvo_xml_ffi` and `pruvo-xmllint` use mimalloc for Rust's allocations,** behind a Cargo
   feature `mimalloc` of `pruvo-xml-ffi` and `pruvo-xml-cli`, on by default. Each crate declares
   `#[global_allocator] static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;` under
   `#[cfg(feature = "mimalloc")]`, which needs no `unsafe`. The default build is the one
   benchmarked and the one shipped.
2. **Without `secure`.** The `secure` feature costs more than it gains (context item 5). The
   memory it would guard is Rust's own, written by the verified parser and safe Rust; the C
   tree a caller can misuse stays in glibc's `malloc`.
3. **The C tree stays in `malloc`.** Nothing of item 8 of decision 0023 changes: `capi` keeps
   calling `malloc`, `calloc` and `free`, and the exported `xmlMalloc` and `xmlFree` stay glibc's.
   (Since decision 0023's amendment of 2026-12-27 on the document's blocks, the tree lives in blocks
   of Rust's allocator unless `XML_PARSE_NODICT` is given. What a caller may `xmlFree` stays
   glibc's.)
4. **Fuzzing builds keep the system allocator.** The `capi` and `preload` targets
   (`formats/xml/fuzz/mutation/`, `.clusterfuzzlite/`) build `pruvo-xml-ffi` with `default-features = false`, so
   AddressSanitizer still sees every allocation. The spec, the parser and `pruvo-xml-ffi-core` do
   not change, and neither does their testing.
5. **Not the preload library.** `libpruvo_preload` is loaded into other programs, often with
   `dlopen` (Python loads lxml's extension that way), where mimalloc needs its
   `local_dynamic_tls` build, and it hands its work to libxml2's own allocator. It keeps glibc's
   until it is measured on its own.
6. **Pinned.** `mimalloc` and `libmimalloc-sys`, their versions and the bundled mimalloc
   release are in `PINS.md`, and a bump is its own commit, as every pin is. `libmimalloc-sys`
   builds mimalloc's C sources with the `cc` crate, so building the shim now needs a C compiler,
   which its tests already do.
7. **The trusted base names it.** Decision 0017's "the allocator" becomes "the allocator
   (glibc's `malloc` for the parser's own tests and the preload library, mimalloc for
   `libpruvo_xml_ffi` and `pruvo-xmllint`)"; `formats/xml/ffi/README.md` and the `formats/xml/ffi/` and `formats/xml/cli/` rows of
   `AGENTS.md` say which allocator each artifact uses.
8. **One PR.** The two features, the pins, the fuzz builds' `default-features = false`, the docs
   of item 7, `formats/xml/docs/bench.md` regenerated, and this record's status set to accepted with the
   numbers measured again in an amendment.

## Alternatives considered

- **Keep glibc's `malloc` and cut allocations in the verified parser.** The way so far, and it
  goes on either way: each cut needs its proof and gave 2 to 6% (context item 2). It does not
  reach 2× soon on the namespace-heavy and entity-heavy documents.
- **jemalloc** (`tikv-jemallocator`). A larger C dependency, not measured here; mimalloc was
  measured and is the smaller of the two.
- **An arena in the parser,** freed at once when the parse ends. The proofs would have to carry
  it (every `Vec` of the stages becomes a slice of one region), a redesign of decision 0018's
  stages. Larger than this record, and it can still follow.
- **glibc's tunables** (`GLIBC_TUNABLES`, `mallopt`). Set per process, not by a library loaded
  into one, and they leave the cost per call.
- **mimalloc with `secure`.** Slower than glibc here (context item 5).

## Consequences

- With the parser as at f5d48ab, the large document comes to about 2.0 times libxml2 in
  instructions and 2.4 in wall time, the namespace-heavy one to 2.4 and 2.65, the entity-heavy
  one to 3.9 and 3.7. Gate G4's target is not reached by this record alone; the entity-heavy
  document's gap is in the verified parse (expansion's tables), where the work goes next.
- The trusted base grows by mimalloc's C sources, about 24,000 lines with its platform files, in
  two of the artifacts.
  A heap bug in mimalloc would be one in those artifacts, as one in glibc's `malloc` is today.
- The fuzz targets and the ABI tests run with different allocators: the fuzz targets with the
  system allocator under AddressSanitizer, the ABI tests and benchmarks with mimalloc, so both
  are exercised.
- A caller that links `libpruvo_xml_ffi` into a program with its own allocator is unaffected: Rust's
  global allocator is private to the library, and the memory it returns is `malloc`'s.

## Amendment (carried out, measured)

Measured as context item 1 was, one parse of each benchmark document through `formats/xml/bench/readmem.c`
(`check`) under callgrind, at the commit that carries out this record, in millions of
instructions:

| document | libxml2 | before (f5d48ab) | after | after / libxml2 |
|---|---|---|---|---|
| large | 396.7 | 933.7 | 810.4 | 2.04 |
| namespace-heavy | 429.2 | 1328.8 | 1048.6 | 2.44 |
| entity-heavy | 123.6 | 516.8 | 487.2 | 3.94 |

These are the numbers context item 5 measured. One departure from the decision: the benchmark's
`bench_parse` (`formats/xml/ffi/core/examples/`, the parse-alone column of `formats/xml/docs/bench.md`) also uses
mimalloc, through a dev-dependency of `pruvo-xml-ffi-core`, so that column stays the parse inside
`libpruvo_xml_ffi`; `pruvo-xml-ffi-core` itself and the preload library do not. `formats/xml/docs/bench.md` is
regenerated at this commit.

A correction to the consequences: Rust's global allocator is private to `libpruvo_xml_ffi` for a C
program that links it, but not for a Rust crate that depends on `pruvo-xml-ffi` as a Rust library. With
its default features that crate's whole program gets mimalloc, and one that declares its own
global allocator fails to link; it depends on `pruvo-xml-ffi` with `default-features = false`, as the
fuzz crate does (`formats/xml/ffi/README.md`).

On the entity-heavy document, 39% of the parse is one function, `entdecl::find_pos`, a binary
search of the entities' names called about 400,000 times for 40,000 references: each reference
is looked up about ten times, by seven stages (the reference graph, the measures, the walk's
summaries, Entity Declared twice, the unread-entity check and the tree walk). That, not allocation, is where the
entity-heavy document's gap is.
