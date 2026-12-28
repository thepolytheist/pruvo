# 0023: The C interface of the FFI shim

- **Status:** Accepted. Item 9 amended by [decision 0029](0029-c-tree-from-model.md): the C
  tree is built from one safe walk of the model, without the owned tree between. Items 4 and 8
  amended on 2026-12-27: the names of nodes and attributes are shared, and `XML_PARSE_NODICT` is
  honored (see [the amendment](#amendment-shared-names)).
- **Date:** 2026-12-22
- **Plan step:** Phase 4, step 1 (plan §7): the C ABI subset in `formats/xml/ffi/`. Its first part, the
  size-checking gate in front of `parse` (`formats/xml/ffi/src/entry.rs`, decision 0022), is merged; this
  record fixes the C functions and the tree they return, before any of them is written.

## Context

The plan's Phase 4 asks for a libxml2-compatible C ABI subset: `xmlReadMemory`, `xmlReadFile`,
`xmlParseDoc`, `xmlFreeDoc`, tree traversal (`xmlDocGetRootElement` and the node, attribute and
namespace accessors), error reporting (`xmlGetLastError`) and the v1 parser options, with
"unsupported options return a defined error". Step 2 compiles and runs C programs against both
libxml2 and this library and diffs the results; step 3 builds lxml against the shim.

Five facts shape the interface:

1. **libxml2's callers read its structs directly.** `xmlNode`, `xmlAttr`, `xmlNs` and `xmlDoc` are
   public in `include/libxml/tree.h`, and traversal is done by following `children`, `next`,
   `properties`, `nsDef` and `ns` fields, not by accessor calls. lxml does the same. An opaque
   handle would make the shim compatible with no existing caller.
2. **The verified parser returns a model, not a tree of nodes.** `parse` gives an `OutcomeX`:
   on acceptance a `DocumentX` with the XML declaration's values, the comments and PIs around the
   document element, and the document element as a sequence of model events (`MEventX`): start
   tags with namespace names, attributes (each marked `specified` or defaulted), namespace
   declarations and the bindings in scope, text with entities expanded and CDATA merged, comments
   and PIs. Strings are sequences of code points. The C tree is built from it, outside the proof.
3. **The model differs from libxml2's default tree.** Without `XML_PARSE_NOENT` libxml2 keeps
   entity reference nodes; without `XML_PARSE_NOCDATA` it keeps CDATA nodes; it records line
   numbers and builds a DTD node for the doctype. The spec's model has none of these: entities are
   expanded, CDATA is text, there are no positions and no DTD node (decisions 0002 and 0012).
4. **libxml2 has no expansion budget parameter.** Its limits are internal and relaxed by
   `XML_PARSE_HUGE`. `parse` takes a `Budget` (decision 0006) within decision 0022's limits.
5. **The shim is trusted code.** Its `unsafe` code, allocation and pointer handling are outside
   every proof (plan §6.4), so it must stay small, and the boundary is what continuous fuzzing
   covers (plan §7, step 6).

The pinned libxml2 is 2.15.4 (`PINS.md`). Every layout, constant and signature below is that
version's, read from its headers.

## Decision

1. **The public structs are libxml2 2.15.4's, field for field.** The shim defines `#[repr(C)]`
   Rust structs with the exact layouts of `struct _xmlDoc`, `_xmlNode`, `_xmlAttr` and `_xmlNs`
   from `tree.h`, the `xmlElementType` and `xmlNsType` values, and `struct _xmlError` from
   `xmlerror.h`. A test compiled against the pinned headers checks every field's offset and every
   struct's size (`offsetof`, `sizeof`) against the Rust definitions, so a layout cannot drift.
   Fields the shim never fills (`_private`, `psvi`, `extra`, `ids`, `refs`, `extSubset`,
   `intSubset`, `dict`, `atype`, `id`, `context`) are null or zero.

2. **The C tree is built from the model, and its mapping is fixed:**
   - The document is an `XML_DOCUMENT_NODE`. Its children, in order, are the comments and PIs
     before the document element, the document element, and those after it. `version` is the
     declaration's, or `"1.0"` without one, as libxml2 sets it; `encoding` is the declaration's or
     null; `standalone` is `1` for `yes`, `0` for `no`, `-2` for a declaration without it and `-1`
     without a declaration, as `tree.h` documents; `URL` is the caller's, copied.
   - Each element is an `XML_ELEMENT_NODE` whose `name` is the local name and whose `ns` points at
     the `xmlNs` of its namespace name and prefix. Each namespace declaration of the element is an
     `xmlNs` on its `nsDef` list, in document order. An element or attribute in the `xml`
     namespace points at one `xmlNs` for it on the document's `oldNs`, as libxml2 does.
   - Each attribute is an `xmlAttr` on `properties`, in the model's order, with `ns` as for
     elements and one `XML_TEXT_NODE` child holding the value. Defaulted attributes
     (`specified == false`) are on the list only with `XML_PARSE_DTDATTR`, where libxml2 adds them.
     Whether libxml2 applies a namespace declaration given as a default without `DTDATTR` is
     settled by the ABI tests against the pinned libxml2 before the mapping is written; the shim
     follows what they show.
   - Text, comments and PIs are `XML_TEXT_NODE`, `XML_COMMENT_NODE` and `XML_PI_NODE`, with the
     PI's target in `name` and its data in `content`. Text uses libxml2's fixed `name` `"text"`,
     comments `"comment"`.
   - `parent`, `last`, `prev` and `doc` are set on every node. `line` is `0`: the model has no
     positions.
   - Strings are UTF-8, NUL-terminated, converted from the model's code points. A string never
     holds a NUL (the spec's `Char` excludes it).

3. **What does not match libxml2's default tree, and how that is made visible.** The tree is
   always libxml2's tree with `XML_PARSE_NOENT | XML_PARSE_NOCDATA`: no entity reference nodes,
   no CDATA nodes. It has no DTD node (`intSubset` is null) and no line numbers. These are
   differences, not errors: a caller that passes options `0` gets the expanded tree. The ABI tests
   compare against libxml2 run with `NOENT | NOCDATA`, and the differences are documented in
   `formats/xml/ffi/README.md` and in the lxml results (plan §7, step 3).

4. **Options are honored, accepted as having nothing to do, or refused.** Every bit of the
   `options` argument falls in one class:
   - *Honored:* `XML_PARSE_DTDATTR` (defaulted attributes, item 2), `XML_PARSE_HUGE` (the budget,
     item 5), `XML_PARSE_NOENT` and `XML_PARSE_NOCDATA` (what the tree always is), and, as amended,
     `XML_PARSE_NODICT` (item 8).
   - *Accepted, nothing to do:* options about warnings, SAX, the network, XInclude
     nodes, catalogs or ID tables, none of which the shim has: `NOERROR`, `NOWARNING`,
     `PEDANTIC`, `SAX1`, `OLDSAX`, `NONET`, `NO_XXE`, `COMPACT`, `NOXINCNODE`,
     `NOBASEFIX`, `BIG_LINES`, `NO_SYS_CATALOG`, `SKIP_IDS`.
   - *Refused:* options that ask for behavior out of scope or a different tree: `RECOVER`,
     `DTDLOAD`, `DTDVALID`, `XINCLUDE`, `NOBLANKS`, `NSCLEAN`, `OLD10`, `IGNORE_ENC`, `UNZIP`,
     `CATALOG_PI`, and any bit libxml2 2.15.4 does not define. The call returns null and sets the
     last error to `XML_ERR_ARGUMENT` naming the option.

   An `encoding` argument other than null is refused the same way with
   `XML_ERR_UNSUPPORTED_ENCODING`: the spec detects the encoding from the bytes (decision 0014),
   and overriding it is out of scope.

5. **The budget is `DEFAULT_BUDGET`, or the largest with `XML_PARSE_HUGE`.** Without `HUGE` the
   shim parses with `DEFAULT_BUDGET` (depth 64, 100,000 expansions, 10,000,000 characters,
   decision 0006). With it, every field is `MAX_BUDGET` (2^24, decision 0022). A shim-only
   function, `pruvoReadMemoryBudget`, takes the three fields explicitly for callers that want
   another budget; it goes through the same gate.

6. **Every entry point goes through `entry::parse_checked`.** `xmlReadMemory` (whose `size` is an
   `int`), `xmlParseDoc` (NUL-terminated) and `xmlReadFile` (which reads at most
   `MAX_INPUT_LEN + 1` bytes, so an oversized file is refused without reading it all) pass their
   bytes and budget to the gate. `xmlParseDoc` looks for its terminating NUL in at most
   `MAX_INPUT_LEN + 1` bytes and refuses the input if none is there, so an oversized string is never
   read to its end. `SizeError::InputTooLong` and `BudgetTooLarge` set `XML_ERR_RESOURCE_LIMIT`
   naming the size or the budget field; `SizeError::UnsupportedPlatform`, which is not a limit,
   sets `XML_ERR_SYSTEM` with the message `"pruvo: a 64-bit platform is required\n"`. Null
   `buffer`, a negative `size` or a null `URL` where one is required set `XML_ERR_ARGUMENT`. Each returns null
   on any refusal, rejection or limit.

7. **Errors are libxml2 errors naming the spec's rule.** `xmlGetLastError` returns a pointer to a
   thread-local `xmlError`, as libxml2's does, overwritten by the next call on the thread and
   cleared by `xmlResetLastError`. For a rejection, `domain` is `XML_FROM_PARSER`
   (`XML_FROM_NAMESPACE` for a namespace rule), `level` is `XML_ERR_FATAL`, and `code` is the code libxml2 reports for the same violation, as the ABI tests
   observe it (for example `WFC-ELEMENT-TYPE-MATCH` and `XML_ERR_TAG_NAME_MISMATCH`,
   `WFC-ENTITY-DECLARED` and `XML_ERR_UNDECLARED_ENTITY`, `WFC-NO-RECURSION` and
   `XML_ERR_ENTITY_LOOP`). Some rules the spec checks are accepted by libxml2, so there is no code
   to observe (for example `NSC-RESERVED-PREFIXES-AND-NAMESPACE-NAMES` on
   `<!DOCTYPE a [<!ATTLIST a xmlns:xml CDATA 'u'>]><a/>`). Those get the closest code of the rule's
   family, chosen in the table and marked there as chosen rather than observed: a namespace rule an
   `XML_NS_ERR_` code with `domain` `XML_FROM_NAMESPACE` (here `XML_NS_ERR_XML_NAMESPACE`), any
   other rule an `XML_ERR_` code of the same production or constraint. `message` is
   `"pruvo: <RULE-ID>\n"` and `str1` the rule ID (`Rule::id()`), so the spec's exact rule (T7) reaches the caller whatever the code. A resource
   limit is `XML_ERR_RESOURCE_LIMIT` with the limit's name. The rule-to-code table is one
   function with an entry for every `Rule` variant, chosen explicitly, never by a default arm; a
   test fails when a variant is added without one.

8. **Memory is the C allocator's, and the shim frees what it builds.** Every node, string and
   `xmlNs` is allocated with `malloc`. The shim exports `xmlMalloc`, `xmlMallocAtomic`, `xmlRealloc`,
   `xmlFree` and `xmlMemStrdup` as the variables `xmlmemory.h` declares when
   `LIBXML_THREAD_ALLOC_ENABLED` is off, holding `malloc`, `malloc`, `realloc`, `free` and
   `strdup`, so a caller's `xmlFree` of a string the
   shim returned is correct. `xmlFreeDoc` frees the whole tree, iteratively, so a deep document
   cannot overflow the stack. No `xmlDict` is used. As amended, the tree lives in blocks that are the
   document's, with each name shared by the nodes that repeat it, unless `XML_PARSE_NODICT` is given.

9. **`unsafe` lives in one module.** `formats/xml/ffi/src/capi/` holds every `extern "C"` function, every
   `#[repr(C)]` struct and every raw pointer. The crate stays `#![deny(unsafe_code)]`, with
   `#[allow(unsafe_code)]` on that module alone; the module is
   `#![deny(unsafe_op_in_unsafe_fn, clippy::undocumented_unsafe_blocks)]`, so every `unsafe` block
   carries a `// SAFETY:` comment. The tree is built in safe Rust first (`formats/xml/ffi/src/tree.rs`, owned
   nodes) and only then moved into `malloc`ed C structs. A panic never crosses the boundary: each
   entry point runs under `catch_unwind` and reports `XML_ERR_INTERNAL_ERROR`.

10. **The library is a C library of its own name.** `pruvo-xml-ffi` builds a `cdylib` and a
    `staticlib` named `libpruvo_xml_ffi` (until 2026-12-28 `libpruvo_xml`), exporting the libxml2 symbols above. It does not install
    libxml2's headers or claim its soname; C callers compile against the pinned libxml2 headers
    and link against `libpruvo_xml_ffi`. A program cannot link both libraries.

11. **Scope of this record.** The functions of plan §7 step 1: `xmlReadMemory`, `xmlReadFile`,
    `xmlParseDoc`, `xmlFreeDoc`, `xmlDocGetRootElement`, `xmlGetLastError`, `xmlResetLastError`,
    the allocator variables, and the accessors whose result is a field the tree already holds
    (`xmlGetNsProp`, `xmlGetProp`, `xmlHasProp`, `xmlNodeGetContent`, `xmlSearchNsByHref`,
    `xmlSearchNs`). With no DTD node (item 3), `xmlGetProp`, `xmlGetNsProp` and `xmlHasProp`
    return null for an attribute that is not on the element even when an `ATTLIST` declares a
    default for it; libxml2 2.15.4 falls back to that declaration through `doc->intSubset`. With
    `XML_PARSE_DTDATTR` the default is on the element (item 2), and the results agree. The ABI tests
    include such a document, so the difference is checked, not assumed. lxml needs much more (dictionaries, XPath, serialization, SAX, tree editing);
    the functions it needs are listed, and each class decided, in a later record before step 3.

## Alternatives considered

- **Opaque handles and accessor functions only.** Safer, and the layout could change freely, but
  no libxml2 caller works with it (fact 1), so the ABI tests and the lxml demo would test nothing.
- **Mirror libxml2's default tree** (entity reference nodes, CDATA nodes, a DTD node, lines). That
  needs positions and the unexpanded structure, which the spec's model does not keep. Adding them
  would mean a second, unverified parse, or a new spec-level output. Out of scope for v1; the
  differences are documented instead (item 3).
- **Refuse options `0` because it asks for entity reference nodes.** Nearly every caller passes
  `0` or omits `NOENT`; refusing would make the shim unusable for the documents where the trees
  agree anyway (those without entity references or CDATA sections).
- **Ignore unknown or out-of-scope options** as libxml2 ignores some. A silently different tree is
  worse than an error the caller can see; the plan asks for a defined error.
- **Ship our own copy of libxml2's headers.** It would let the layouts drift from the pinned
  version unnoticed; compiling the layout test against the pinned headers catches that.
- **A libxml2 soname**, so the shim could replace libxml2 without relinking. Tempting for the lxml
  demo, but it would let programs load it believing it is libxml2, with the differences of item 3
  and the missing functions of item 11. Decided in the lxml record if needed.

## Consequences

- `formats/xml/ffi/` gains `src/tree.rs` (the safe tree built from `DocumentX`), `src/capi/` (structs,
  entry points, errors, allocator) and `tests/` with C programs built by `build.rs` or a script
  against the pinned libxml2 headers. Fetching those headers reuses the pinned tarball and its
  checksum from `PINS.md`; no new pin.
- The layout test (item 1), the option table (item 4) and the rule-to-code table (item 7) are
  tested exhaustively; the ABI tests (plan §7 step 2) diff C programs' output under libxml2 with
  `NOENT | NOCDATA` and under the shim, over the W3C suite's accepted documents.
- The fuzz targets of plan §7 step 6 call the C entry points, not only `parse`, so the trusted
  conversion and freeing code is fuzzed, under AddressSanitizer.
- `AGENTS.md`'s `formats/xml/ffi/` row and the root `ELI5.md` describe the C interface when it lands.
- A later record lists what lxml needs beyond item 11.

## Amendment: shared names

*2026-12-27.* Item 8 gave every node a name of its own, as libxml2 does with `XML_PARSE_NODICT`.
Most of the tree's allocations were then copies of a few names: on the benchmarks' `large-1m`,
about 99,000 of 148,000. By default libxml2 keeps each name once, in the document's dictionary, and
now the shim shares names too:

- The names of elements, attributes and PIs belong to the document. It keeps a list of them after
  its `xmlDoc` (`ShimDoc` in `formats/xml/ffi/src/capi/store.rs`), and `xmlFreeDoc` frees the list. The names
  `"text"` and `"comment"` are static, as in libxml2.
- A name is looked for among the last ones seen, one in each of 64 slots, and allocated again when it
  is not there. So two nodes with the same name may have different pointers, and a caller compares
  names as strings. libxml2's guarantee that equal names have equal pointers is not given.
- `doc->dict` stays null, as before, so a caller cannot ask whether a name is the document's.
- With `XML_PARSE_NODICT`, now honored, each node has a `malloc`ed name of its own, as before. A
  caller that frees or replaces a node's name must pass it, as it must with libxml2.
- Every other string, and every node and `xmlNs`, is still a block of its own.

The preload is not affected: its trees are libxml2's (decision 0024).

## Amendment: the tree in the document's blocks

*2026-12-27.* Item 8 made every node and string a `malloc`ed block. On the benchmarks' `large-10m`
that was the largest cost left: `malloc` and `free` took 38% of the time, and the time swung by a
third with the order in which `free` had left the blocks (sharing a few more strings made `large-10m` 30% faster and
`ns-10m` 35% slower, with the same number of instructions). So, by default:

- The tree's nodes, attributes, `xmlNs` and strings are carved in order out of a few blocks listed
  after the `xmlDoc` (`ShimDoc` and `Store` in `formats/xml/ffi/src/capi/store.rs`). The first block is 2 KB,
  each further one twice the size of the one before, up to 1 MB, and a long string has a block of its
  own. `xmlFreeDoc` frees the blocks and does not visit the tree.
- The blocks come from Rust's allocator (decision 0030), since only the shim frees them.
- A caller must not pass a node, or a string of one, to `xmlFree`. libxml2 already forbids it for
  names and some contents, which are its dictionary's; here it holds for the whole tree. The shim
  exports no function that unlinks, frees or edits a node.
- With `XML_PARSE_NODICT` every struct and string of the tree is a `malloc`ed block of its own, as
  before, and `xmlFreeDoc` walks the tree. A caller that frees or replaces one must pass it.
- The document, its `version`, `encoding` and `URL`, its `oldNs`, and every string an accessor
  returns are `malloc`ed blocks in both cases.
- Names are shared as in the amendment above, but a name's slot now depends on every character. The
  first and last characters and the length gave `name` and `note` one slot, and a document that
  alternates them allocated both every time.

AddressSanitizer does not see a write past one struct into the next inside a block. The `capi` fuzz
target passes `XML_PARSE_NODICT` in half of its runs, which writes the same structs and strings with
the same code, each in a block of its own.
