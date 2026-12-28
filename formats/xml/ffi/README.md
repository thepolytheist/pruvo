# pruvo-xml-ffi

A libxml2-compatible C interface over the verified parser ([decision
0023](../docs/0023-c-interface.md)). This crate is outside the proofs: it is trusted,
kept small, and fuzzed. It builds `libpruvo_xml_ffi` (a shared and a static C library); C callers
compile against the pinned libxml2 2.15.4 headers and `include/pruvo_xml.h`, and link against it.

## What is here

The safe parts are in `core/` (`pruvo-xml-ffi-core`), which exports no C function, so that
`libpruvo_preload` ([decision 0024](../docs/0024-lxml-demo.md), `../preload/`) can use
them without exporting this library's functions over libxml2's. This crate re-exports them.

- `core/src/entry.rs`: the gate every entry point goes through. It refuses inputs and budgets beyond
  [decision 0022](../docs/0022-parse-sizes.md)'s limits, then calls the verified
  `parse`.
- `core/src/tree.rs`: the tree the C functions return, built in safe Rust from the parser's model:
  `walk` checks the model, resolves its namespace references and hands each node to a `Sink`
  (decision 0029), and `build` is the walk with a sink that builds the owned tree.
  `core/src/tree/tests.rs` checks that `build` gives the trees of the builder it replaced.
- `core/src/codes.rs`: the libxml2 error code of each spec rule (observed from libxml2, or chosen
  where libxml2 accepts the document or its code depends on where the grammar fails), and what
  each parser option means here: honored, accepted with nothing to do, or refused.
- `core/src/types.rs`: libxml2 2.15.4's structs and constants, the parser context's included.
- `src/capi/`: everything that touches C memory, and the only module allowed `unsafe` code: the
  entry points `xmlReadMemory`, `xmlReadFile`,
  `xmlParseDoc`, `pruvoReadMemoryBudget` and `xmlDocGetRootElement` (`read.rs`), the C tree built
  from the model by the sink of `tree::walk` that only allocates, encodes and links
  structs (`build.rs`, decision 0029), the blocks it lives in and the names its nodes share
  (`store.rs`, decision 0023's amendments), `xmlFreeDoc` (`free.rs`), `xmlGetLastError` and
  `xmlResetLastError` (`error.rs`), the allocator variables `xmlMalloc`, `xmlFree` and the rest
  (`alloc.rs`), and the accessors `xmlHasProp`, `xmlGetProp`, `xmlGetNsProp`,
  `xmlNodeGetContent`, `xmlSearchNs` and `xmlSearchNsByHref` (`access.rs`).
- `src/lib.rs`: Rust's allocator. With the default feature `mimalloc`, Rust's allocations in this
  library (the parser's and the walk's) are mimalloc's ([decision
  0030](../docs/0030-rust-allocator.md)); so are the blocks a C tree lives in,
  which only `xmlFreeDoc` frees, while every string an accessor returns is `malloc`'s, so a caller's
  `xmlFree` is right. The fuzz targets build it with
  `default-features = false`, on the system allocator, so AddressSanitizer sees every allocation;
  `libpruvo_preload` does not use it. A Rust crate that depends on `pruvo-xml-ffi` with its default
  features gets mimalloc as its whole program's allocator, and one that declares its own global
  allocator fails to link: such a crate depends on it with `default-features = false`.

## Tests

- `tests/entry.rs`, `tests/tree.rs`, `tests/codes.rs`, `tests/capi.rs`: the gate, the tree (against
  trees the pinned libxml2 builds), the error-code table (against the codes libxml2 reports), and
  the C functions called from Rust.
- `tests/layout.rs`: every struct field, struct size and constant against the pinned headers.
- `tests/c_abi.rs`: C programs. `tests/c/smoke.c` links against `libpruvo_xml_ffi`. `tests/c/dump.c`
  is built twice, against libxml2 and against the shim, and dumps each document's tree and the
  accessors' results for the W3C suite in scope and a few namespace documents of its own; the
  dumps must agree but for the differences below and two documents where libxml2 disagrees with
  the suite (ledgers 0035 and 0039). The libxml2 build, compiled with `-DDUMP_MODES`, runs
  again with `libpruvo_preload` preloaded (decision 0024, item 7), reading each document from its
  file, through `xmlCtxtReadIO`, and by the push parser in small chunks; each run is held to the
  same comparison, and its verdicts must be the shim's. `tests/c/preload_errors.c` checks what a rejection and a refusal
  leave on a parser context with the preload loaded, and `tests/c/preload_local.c` loads a library
  linked with libxml2 with `RTLD_LOCAL`, as Python loads lxml's extension, and checks that its
  parses still go through the preload. `tests/c/preload_mem.c` sets libxml2's allocator with
  `xmlMemSetup` and refers to `xmlFree`, and checks that the preload frees and grows libxml2's
  blocks with that allocator.

`scripts/fetch-libxml2.sh` fetches and builds the pinned libxml2 into `formats/xml/ffi/libxml2/`, and
`scripts/fetch-xmlts.sh` the W3C suite; without them those tests are skipped, unless
`PRUVO_REQUIRE_FFI_DEPS` is set, as CI sets it, and then they fail.

## How the tree differs from libxml2's

The tree is the one libxml2 2.15.4 builds with `XML_PARSE_NOENT | XML_PARSE_NOCDATA`, whatever
options the caller passes (decision 0023, item 3). Compared with libxml2's tree for the same
options:

- **No DTD node.** libxml2 puts an `XML_DTD_NODE` among the document's children and in
  `intSubset`; this tree has neither. So `xmlNodeGetContent` of the document does not include the
  DTD's entity values, and attribute defaults declared in the DTD are not found through
  `doc->intSubset`; with `XML_PARSE_DTDATTR` they are on the element, as in libxml2.
- **No external DTD subset.** With `XML_PARSE_DTDATTR`, libxml2 also reads the external DTD subset
  and applies its defaults; the shim never reads it (out of scope for v1).
- **No line numbers.** `line` is `0` on every node.
- **Empty PI data.** libxml2 gives `<?p?>` no content and `<?p ?>` the content `""`; the model does
  not tell them apart, and both get none.
- **The tree's memory is the document's.** Nodes, attributes and their strings live in large blocks
  that only `xmlFreeDoc` frees, so never pass one to `xmlFree`. With `XML_PARSE_NODICT` each is a
  `malloc`ed block of its own, which a caller may free and replace.
- **Shared names, but no dictionary.** Without `XML_PARSE_NODICT`, nodes with the same name usually
  share one string, but not always, so compare names as strings. `doc->dict` is null.
- **Without `XML_PARSE_NOENT` or `XML_PARSE_NOCDATA`**, libxml2 keeps entity reference and CDATA
  nodes; this tree never has them.

Running out of memory: a failed C allocation (a libxml2 struct or string) is reported as
`XML_ERR_NO_MEMORY`, after the partial document is freed with `xmlFreeDoc`, which allocates
nothing. The C path builds no Rust tree (decision 0029). The walk's own bookkeeping (its
namespace scope and the sink's stack of open elements) is in Rust, and a failed Rust allocation
there aborts the process, as in any Rust code (the cache of recent names is the exception: without
memory for it, names are only shared less); making those recoverable would need fallible
allocation in `core/src/tree.rs` and `src/capi/build.rs`.

Errors differ too: libxml2 reports namespace errors and keeps the document, where the spec
rejects it; the shim reports the libxml2 code with the spec's rule ID in `message` and `str1`.

## xmllint with the preload

`pruvo-xmllint` (`../cli/`, [decision 0025](../docs/0025-xmllint-cli.md)) is the
command line that needs no libxml2. The pinned xmllint itself can also run on the verified
parser, with `libpruvo_preload` loaded ahead of libxml2 (decision 0025, item 7):

```bash
scripts/fetch-libxml2.sh
cargo build --release -p pruvo-xml-preload
LD_LIBRARY_PATH=formats/xml/ffi/libxml2/lib LD_PRELOAD=$PWD/target/release/libpruvo_preload.so \
  formats/xml/ffi/libxml2/bin/xmllint doc.xml
```

What differs from xmllint on its own:

- **Only files go through it.** xmllint reads standard input (`-`) with `xmlCtxtReadFd` and
  `--memory` with `xmlCtxtParseDocument`, which the preload does not replace: those two run on
  libxml2's own parser, silently, with libxml2's output and messages. Use a file name, or
  `pruvo-xmllint`, which reads standard input with the verified parser.
- **The output is the model's, whatever the options.** The preload replays the verified
  parser's document, so entity references are expanded, CDATA sections are text, the document
  type declaration is not written, and a PI with no data is written `<?x?>`: plain `xmllint`
  writes what `--noent --nocdata --dropdtd` would. `pruvo-xmllint` writes the same.
- **A rejection names the spec's rule,** as `FILE:1: parser error : pruvo: RULE-ID`, with exit
  status 4 (1 with `--stream`, as xmllint's reader reports it).
- **Options the spec cannot honor are refused,** each with `pruvo: unsupported option` and the
  libxml2 option, and status 4: `--format` (it sets `XML_PARSE_NOBLANKS`), `--c14n` and
  `--dtdvalid` (`XML_PARSE_DTDLOAD`), `--valid` (`XML_PARSE_DTDVALID`), and the others
  `core/src/codes.rs` lists as refused.
- **`--stream`, `--noout`, `--output` and `--repeat`** work as in xmllint: they are xmllint's
  own, on top of the parse.
