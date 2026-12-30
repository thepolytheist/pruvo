# 0024: The lxml demo

- **Status:** Accepted. Amended 2026-12-22: item 3 adds the element handlers; item 2 exports
  them; item 5 corrects `xmlCtxtResetPush`'s failure return. Amended 2026-12-23: item 4 ends
  every parse in `XML_PARSER_EOF`; item 5 reads a file through a context's resource loader
  instead of refusing it.
- **Date:** 2026-12-22
- **Plan step:** Phase 4, step 3 (plan §7): "build lxml against the shim and run its test suite;
  publish pass/fail by category with explanations". Decision 0023 (item 11 and its last
  alternative) left to this record what lxml needs beyond the C interface and how the shim reaches
  it.

## Context

The C interface of decision 0023 (`libpruvo_xml_ffi`) is a library of its own. It builds its own
tree, frees it with its own `xmlFreeDoc`, and exports 14 libxml2 functions. lxml needs much more.
A survey of lxml 6.2.1, the current release (sdist SHA-256
`6cb01e7459e7a99d0e446ef323ec4e2c50549407d606756d1ed5f3e0dc82b8c6`), found the following:

1. **lxml calls 301 distinct libxml2 and libxslt functions.** By module, its `.pyx` and `.pxi`
   sources make:
   - 535 calls into `tree` (editing, copying, serializing and dictionary functions);
   - 136 into `xmlparser`, 75 into `xslt`, 64 into `xpath` and 43 into `xmlerror`;
   - the rest into schemas, RELAX NG, Schematron, HTML, C14N, XInclude and URIs.

   Most of that is not parsing. Reimplementing it would mean rewriting libxml2 and libxslt, far
   outside plan §2's scope.
2. **lxml parses through a parser context, not `xmlReadMemory`.** `parser.pxi` creates a context
   with `xmlNewParserCtxt` and parses with `xmlCtxtReadMemory`, `xmlCtxtReadFile` or
   `xmlCtxtReadIO`. Its feed parser and `iterparse` use the push parser instead:
   `xmlCreatePushParserCtxt`, `xmlParseChunk` and `xmlCtxtResetPush`. HTML goes through
   `htmlCtxtRead*`.
3. **lxml listens to the context's SAX handler.** Target parsers, `iterparse` and the event
   collector save the context's `startElementNs`, `endElementNs`, `characters`, `cdataBlock`,
   `comment`, `processingInstruction`, `startDocument` and `internalSubset` callbacks, put their
   own in place, and call the saved ones from theirs. So libxml2's SAX2 handlers build the tree,
   and lxml sees every event on the way. Parse errors reach lxml's error log through the context's
   `sax->serror`. After a parse, lxml reads the context's `wellFormed`, `errNo`, `lastError` and
   `myDoc`.
4. **lxml's default options are `NOENT | NOCDATA | NONET | COMPACT | BIG_LINES`.** Decision 0023
   honors the first two and accepts the rest. lxml clears `NOENT` for `resolve_entities=False` and
   `NOCDATA` for `strip_cdata=False`. It adds `DTDLOAD`, `DTDVALID`, `NOBLANKS`, `RECOVER`,
   `HUGE` or `UNZIP` when asked.
5. **lxml passes a Python `str` with a forced encoding.** It gives libxml2 the string's internal
   buffer as `UTF-8` (ASCII only), `ISO-8859-1`, `UTF-16LE`/`BE` or `UTF-32LE`/`BE`, by the
   string's kind. It refuses a `str` that has an encoding declaration. Bytes are passed with no
   encoding unless the caller names one.
6. **lxml 6.2.1 builds against libxml2 2.15.4, this project's pin.** Its build script lists that
   tarball with the checksum in `PINS.md`. It needs libxslt as well; the script lists 1.1.45 and
   1.1.43.

## Decision

1. **lxml runs unmodified, on the pinned libxml2, with only parsing replaced.** Every libxml2 and
   libxslt function lxml calls stays libxml2's and libxslt's, except the parse entry points of
   item 2. Trees are libxml2's, built by libxml2's own SAX2 handlers in libxml2's own allocations
   and dictionaries. libxml2 frees, edits, queries and serializes them. What the demo shows is
   that the verified parser decides which documents are accepted and what the tree contains,
   under a real downstream test suite. It does not show that libxml2's tree code is verified;
   that code is lxml's own dependency, as it is today.

2. **A second library, `libpruvo_preload`, interposes the XML parse entry points.**
   - **The crate.** A new crate `formats/xml/preload/` (`pruvo-xml-preload`) builds a `cdylib` loaded with
     `LD_PRELOAD` ahead of a shared libxml2.
   - **What it exports:**
     - `xmlCtxtReadMemory`, `xmlCtxtReadFile` and `xmlCtxtReadIO`;
     - for the push parser, `xmlCreatePushParserCtxt`, `xmlParseChunk`, `xmlCtxtResetPush`,
       `xmlCtxtReset` and `xmlFreeParserCtxt` (item 4);
     - for other callers, the context-free `xmlReadMemory`, `xmlReadFile` and `xmlParseDoc`;
     - the element handlers `xmlSAX2StartElementNs` and `xmlSAX2EndElementNs` (item 3).

     It exports nothing else.
   - **What stays libxml2's:**
     - context creation: `xmlNewParserCtxt`, and `xmlCreatePushParserCtxt`, which the shim calls
       with no initial chunk (item 4);
     - the HTML parser and everything else.
   - **HTML contexts are passed through.** lxml's HTML feed parser calls the same
     `xmlCtxtResetPush`, `xmlParseChunk` and `xmlFreeParserCtxt` on an HTML context. A context is
     HTML when its `html` field is non-zero on entry. libxml2 2.15.4's HTML context constructors
     set it, and `xmlCtxtReset` keeps it. On such a context, every interposed function calls
     libxml2's own (found with `dlsym(RTLD_NEXT, ...)`) and does nothing else. The HTML parser is
     out of scope (fact 2), so this is not a fallback for XML.
   - **What it reuses from `pruvo-xml-ffi`:** the size gate (`entry::parse_checked`), the option
     classes and the rule-to-code table. Its `unsafe` code is confined to one module, as `capi/`
     is.
   - **No fallback.** It never calls libxml2's own parser. An input or option it cannot handle
     gets a defined error (item 5), so every accepted document in the demo was accepted by
     `parse`.

3. **The model is replayed as SAX2 events into the context's handler.** After `parse` accepts a
   document, the shim calls the context's `sax` callbacks in document order:
   - `startDocument`, with the context's `version`, `encoding` and `standalone` set from the XML
     declaration as libxml2 sets them;
   - for each element, `startElementNs` with:
     - the local name, prefix and namespace name interned in the context's dictionary;
     - its namespace declarations as prefix/URI pairs;
     - its attributes as libxml2's five-pointer entries, with defaulted ones last and counted in
       `nb_defaulted`, only with `DTDATTR` as decision 0023 item 2 decides;
   - `characters` for text, `comment`, `processingInstruction` and `endElementNs`;
   - `endDocument` last.

   The comments and PIs around the document element come before and after it.

   Whatever handler is installed sees these events: libxml2's SAX2 tree builder, or lxml's
   wrappers around it. So target parsers, `iterparse` and events work without a second path.

   **The element handlers (amendment).** libxml2's own `xmlSAX2StartElementNs` cannot build the
   elements of a replay. It finds the namespace of a prefix, including the default namespace, in
   a table that only libxml2's parser fills, through functions libxml2 does not export. Fed a
   replay, it would give every element whose prefix an ancestor declares a namespace with no URI,
   and warn that the prefix is undeclared. So the library also exports `xmlSAX2StartElementNs` and
   `xmlSAX2EndElementNs`:
   - **How they are reached.** libxml2 2.15.4 refers to its own SAX2 functions through its
     symbol table (`R_X86_64_GLOB_DAT` relocations), so with the library preloaded the default
     SAX2 handler of every context points at these, and lxml's wrappers call them.
   - **During a replay on a context,** the start handler builds the element as libxml2's does:
     - the node, with `xmlNewDocNode`;
     - its namespace declarations, with `xmlNewNs`;
     - its place under the context's current node;
     - the context's node stack, which lxml reads as `ctxt->node`, grown with libxml2's
       allocator.

     It then points the element and its attributes at the `xmlNs` the replay names: a
     declaration counted from the element towards the root, or the document's `xml` namespace.
     It creates the attributes with `xmlNewNsProp`. The end handler pops the node stack.
   - **On any other context** both call libxml2's own, found with `dlsym(RTLD_NEXT, ...)`. So
     libxml2's parser, which still parses HTML and whatever else lxml or libxslt hands it, is
     unaffected.
   - **What stays libxml2's:** text, comments, PIs, the document node and the tree functions
     themselves.

   The context is set up as for `NOENT | NOCDATA` (decision 0023 item 3), so values are taken as
   already expanded. Entity reference nodes, CDATA nodes and the DTD node never appear, and
   there are no line numbers. `startDocument`'s needs (`ctxt->input` and its filename) and those
   of the other callbacks are settled by the first implementation PR's tests against the pinned
   headers. The context struct's layout is checked against them like decision 0023's structs.

4. **The push parser buffers.** Each XML context the push parser uses has a buffer, in a table
   keyed by the context pointer.
   - **What fills it:**
     - `xmlParseChunk` appends its chunk;
     - `xmlCtxtResetPush` empties the buffer, then appends its own chunk. lxml passes the first
       bytes of a feed there (`parser.pxi`, `_FeedParser.feed`).
     - `xmlCreatePushParserCtxt` creates the context with libxml2's function and no chunk, then
       puts its initial chunk, if any, in the new buffer. lxml passes none.
   - **The input limit holds while buffering.** Before each append, the shim checks that the
     buffer and the chunk together are within decision 0022's input limit
     (`entry::MAX_INPUT_LEN`). If they are not, it appends nothing and reports
     `XML_ERR_RESOURCE_LIMIT` (item 5). Every later `xmlParseChunk` on that context then returns
     that code until it is reset.
   - **When it parses:** only when `xmlParseChunk` is called with `terminate` set.
   - **As libxml2's at its edges:** `xmlParseChunk` refuses a negative size, or a null chunk with
     a positive size, with `XML_ERR_ARGUMENT` before anything changes. Once a parse has stopped
     with an error, or by `xmlStopParser`, it returns that error until a reset. After the
     document is parsed, an empty terminating chunk keeps it and returns as before, and more
     content gets `XML_ERR_DOCUMENT_END`.
   - **The end of a parse.** Every parse, pushed or whole, accepted or refused, leaves the
     context's state (`instate`) at `XML_PARSER_EOF`, as libxml2's does at the end of a parse. libxml2's streaming reader
     (`xmlTextReader`, xmllint's `--stream`) pushes data until it sees that state. (Amended: the
     state was left as it was, and the reader never stopped.)
   - **What empties it:** `xmlCtxtReset` and `xmlFreeParserCtxt` drop the buffer, then call
     libxml2's own function.
   - **The cost:** `parse` needs the whole document, so `iterparse` and the feed parser give their
     events at the end of input rather than as it arrives. The order and content are the same;
     only timing and memory differ. Tests that depend on events arriving before the input ends
     are counted under item 6's "model" category.

5. **Errors and refusals go where lxml looks.**
   - **What a rejection sets:** the context's `wellFormed` (0), `errNo` and `lastError`. The code
     comes from decision 0023's rule table, the message is `pruvo: <RULE-ID>`, and `str1` is the
     rule ID.
   - **Where it is reported:** `sax->serror` if set, else the structured handler set by
     `xmlCtxtSetErrorHandler` or `xmlSetStructuredErrorFunc`.
   - **What the entry point returns:**
     - the functions that return a document return null, after freeing any partial document
       with libxml2's `xmlFreeDoc`;
     - `xmlParseChunk` returns the error code, which is non-zero, as libxml2's does;
     - `xmlCtxtResetPush` returns 1 when its chunk is over the limit, as libxml2 2.15.4's
       returns 1 on failure (amended: this read -1);
     - on success, the functions that return a document return it (non-null), and
       `xmlParseChunk` and `xmlCtxtResetPush` return 0.
   - **What is refused:** an option outside decision 0023's honored and accepted classes, which
     gets `XML_ERR_ARGUMENT`; lxml raises it as a parse error. That covers `load_dtd`,
     `dtd_validation`, `remove_blank_text`, `recover` and `decompress`.
     A handler that would get SAX1 element events from libxml2's parser (the `SAX1` option, a
     handler that is not a SAX2 one, or SAX1 element callbacks and no SAX2 ones) gets
     `XML_ERR_ARGUMENT`: the replay calls only the SAX2 element callbacks, and would otherwise
     skip the elements without a word. libxml2's own SAX1 tree builders, both of them, are the exception when the
     handler's SAX2 element callbacks are this library's own tree builders (as `xmlSAXVersion(h,
     2)` sets them), since the replay then builds the same tree; beside only the SAX1 builders
     (`xmlSAXVersion(h, 1)`) or a caller's own SAX2 callbacks the handler is refused too. lxml's handlers are SAX2 ones.
   - **A stop requested while reading.** A read callback of `xmlCtxtReadIO`, or of a loader's
     input, that calls `xmlStopParser` stops the call with that error and no document, as
     libxml2's parser would, even when the load then fails. A read callback that stopped is not
     called again.
   - **How a file is read.** As libxml2's own `xmlCtxtReadFile` does. On a context with a
     resource loader (`xmlCtxtSetResourceLoader`), the shim calls that loader for the main
     document, with the context's resource data (or the context itself) and the flags libxml2
     passes (`XML_INPUT_UNZIP`, and `XML_INPUT_NETWORK` unless `XML_PARSE_NONET`); a loader's
     refusal is reported as libxml2 reports it, an I/O error `failed to load "…": …` with the
     loader's code. libxml2 first looks the name up in the XML catalogs, which the shim does
     not, and it reports a file not found as a warning, which the shim reports as an error; the
     call returns no document either way. xmllint 2.15.4 sets such a loader. (Amended: a context
     with a resource loader was refused with `XML_ERR_ARGUMENT`.) Without one, the shim asks the
     process's external entity loader (`xmlGetExternalEntityLoader`) for the name, so a loader
     set with `xmlSetExternalEntityLoader` may refuse it or supply other bytes, and the default
     loader opens the file through the registered input callbacks. lxml 6.2.1 sets one around
     its parses. The shim reads the input it gets to its end, up to the input
     limit, and parses those bytes, under the input's own name as the document's URL, as
     libxml2 records it: a loader may resolve the name it was given to another. An input whose
     buffer converts an encoding is refused with
     `XML_ERR_UNSUPPORTED_ENCODING`. `xmlReadFile` reads standard input for the name `-`, as
     libxml2's does.
   - **IDs.** With `XML_PARSE_SKIP_IDS` (lxml's `collect_ids=False`), no ID is registered, as
     with libxml2's own parser.
   - **Forced encodings.** The caller names an encoding for its bytes in three cases: lxml's
     `str` (fact 5), the caller's own `encoding` argument, and a context reused with one. All
     three follow one rule:
     - **Passed unchanged:** `UTF-8`, and `UTF-16`, `UTF-16LE` or `UTF-16BE` when the bytes start
       with the matching byte order mark. The verified parser detects these itself, and checks
       any encoding declaration against them. Bytes named `UTF-8` that it would detect as
       another encoding (a UTF-16 byte order mark, or a NUL in the first four bytes) get
       `XML_ERR_INVALID_ENCODING`.
     - **The document's encoding:** a document read with a named encoding records that name as
       libxml2 2.15.4 does, over any declaration's: `UTF-8` for any of UTF-8's names, otherwise
       the name as given.
     - **Converted to UTF-8 first:**
       - `UTF-16LE` or `UTF-16BE` without a byte order mark, which is how lxml passes a `str` of
         two-byte characters. Without the mark, the verified parser would read `<` followed by
         a NUL as UTF-8 and reject a valid document.
       - `ISO-8859-1`, `UTF-32LE` and `UTF-32BE`.
     - **Refused after conversion:** a converted text that begins with an XML declaration
       carrying an encoding declaration gets `XML_ERR_UNSUPPORTED_ENCODING`. After conversion,
       the declaration no longer describes the bytes the verified parser reads. lxml never passes
       such a `str`, so only callers who name an encoding for such bytes see this.
     - **Refused outright:** any other named encoding gets `XML_ERR_UNSUPPORTED_ENCODING`.
     - **The input limit is on the bytes as given,** before any conversion. A file or IO read
       stops one byte past the limit, and conversion must not shrink what it kept back under
       it; and conversion of an input within the limit allocates at most twice the limit.
   - **The cost:** the conversion is trusted code outside the proof (plan §6.4). The record adds
     it to the shim's trusted base and to the fuzz target of item 7.

6. **The demo is lxml's own test suite, run twice and compared.**
   - **Pinned inputs:** a script, `scripts/lxml-demo.sh`, builds libxml2 2.15.4 as a shared
     library (reusing `scripts/fetch-libxml2.sh`), libxslt and lxml 6.2.1 from its sdist against
     them. The sdist's generated C means no Cython is needed. The lxml and libxslt versions and
     checksums, and the Python version, go in `PINS.md`.
   - **Two runs:** the script runs the sdist's `test.py` once plainly (the baseline) and once
     with `LD_PRELOAD=libpruvo_preload.so`.
     Both runs ignore installed Python packages (`-E -S`), since lxml adds tests for the optional
     ones it finds, such as BeautifulSoup.
   - **The report:** every test that passes in the baseline and fails with the shim is given one
     category, with its reason, in `formats/xml/docs/lxml.md`:
     - **out of scope:** the DTD loaded or validated, external entities, XInclude, encodings
       other than UTF-8 and UTF-16 given as bytes, `recover`, `remove_blank_text`;
     - **model:** entity reference nodes, CDATA nodes, the DTD node and `docinfo` fields read
       from it, line numbers and `sourceline`, events arriving before the input ends;
     - **shim gap:** something the shim could do and does not yet; each is fixed or listed;
     - **disagreement:** the verified parser decides differently from libxml2; each gets a ledger
       entry, as in Phase 2.
   - **What is not counted:** tests that fail in the baseline. HTML tests run on libxml2's HTML
     parser and are reported as not exercising the shim.

7. **Testing the shim itself, before lxml.**
   - **ABI comparison:** the C ABI comparison of decision 0023 runs again with `libpruvo_preload`
     preloaded over the shared libxml2. `dump.c` parses through `xmlCtxtReadMemory` and the push
     parser and dumps the tree libxml2's SAX2 builder made from the replay. That dump is compared
     with libxml2's own under the same options, over the same W3C documents and with the same
     allowances.
   - **Fuzzing:** a fuzz target calls the interposed entry points under AddressSanitizer, linked
     with the pinned libxml2, as `capi` does for `libpruvo_xml_ffi`. ClusterFuzzLite runs it with
     `capi`.

8. **Platform and CI.** The demo is Linux only (`LD_PRELOAD`); macOS's `DYLD_INSERT_LIBRARIES`
   is not supported. The lxml run is a scheduled and on-demand workflow, as `oracle.yml` is, not a
   check on every pull request. The ABI comparison of item 7 runs with the other FFI tests.

## Alternatives considered

- **A full drop-in libxml2.** It would mean implementing 301 functions, XPath and XSLT among
  them, which is a rewrite of libxml2 and libxslt. Out of scope.
- **Link lxml against `libpruvo_xml_ffi` (decision 0023) directly.** lxml would fail to link: it
  needs the context, dictionary, SAX, XPath and serialization functions, and `libpruvo_xml_ffi`'s
  trees are not libxml2's, so libxml2's `xmlFreeDoc` could not free them.
- **Patch lxml to call `pruvo` directly.** It would make the demo a claim about a fork, and the
  patch would need maintaining against every lxml release. The value of the demo is "unmodified
  lxml".
- **Build the tree with libxml2's tree API** (`xmlNewDocNode`, `xmlNewNsProp` and so on) instead
  of replaying SAX events. Target parsers, `iterparse` and the event collector see nothing that
  way (fact 3), so a large part of the suite would fail for a reason that says nothing about the
  parser.
- **Fall back to libxml2's parser for what the shim refuses.** More tests would pass, but a pass
  would no longer say which parser decided. Refusals are counted instead.
- **Rename libxml2's symbols in a static build** (`objcopy --redefine-sym`) rather than
  preloading. It is more fragile, ties the demo to one link layout, and changes the libxml2 build.
  Preloading leaves both stock builds untouched.
- **Incremental parsing for the push parser.** `parse` is whole-document by design (decision
  0018). An incremental verified parser is a separate project.

## Consequences

- The safe parts of `pruvo-xml-ffi` move to a crate of their own, `pruvo-xml-ffi-core` (`formats/xml/ffi/core/`): the
  size gate, the option classes and rule codes, the tree and libxml2's structs. `pruvo-xml-ffi`
  re-exports them. A `cdylib` exports every `#[no_mangle]` function of the crates it is built
  from, and Cargo unifies features across a workspace build, so a feature could not keep
  `libpruvo_xml_ffi`'s `xmlFreeDoc` out of `libpruvo_preload`. Only a crate without those functions
  can.

- A new workspace crate, `formats/xml/preload/`, with its own `unsafe` module, in the same place in the
  trusted computing base as `formats/xml/ffi/src/capi/`. `AGENTS.md`'s layout table and the root `ELI5.md`
  describe it when it lands.
- The layout test of decision 0023 grows to `xmlParserCtxt`, `xmlSAXHandler` and `xmlParserInput`
  where the shim reads or writes them.
- `PINS.md` gains lxml, libxslt and the Python version used for the demo.
- `formats/xml/docs/lxml.md` holds the categorized results, regenerated by the script and the workflow. Gate
  G4's "lxml demo runs with documented results" is met when it is complete.
- PRs, in order:
  1. this record;
  2. `formats/xml/preload/` with `xmlCtxtReadMemory`, the replay, errors and the ABI comparison;
  3. the file, IO and push entry points and the fuzz target;
  4. the demo script, pins, first results and `formats/xml/docs/lxml.md`;
  5. the scheduled workflow.
