<!-- eli5:generated commit=c96b8e7 -->
# Pruvo

Pruvo is a precise, machine-checked description of what XML 1.0 says, so that "is this XML document correct, and what does it mean?" has one answer anyone can run.

## Where it fits

The project is built in layers, and today only the first one has real code:

- **The spec** ([`spec/src/`](spec/src/ELI5.md)) writes the XML 1.0 rules down in Verus, a
  Rust dialect whose proofs a computer checks. This is the part everyone has to trust, so a
  human reviews every change to it against the W3C text.
- **The checkers** ([`spec/src/interp/`](spec/src/interp/ELI5.md)) are ordinary Rust
  functions that answer the spec's questions for an actual input. Each one is proven to give
  exactly the spec's answer, so you can run the spec like a program.
- **The oracle** ([`oracle/`](oracle/ELI5.md)) runs those checkers against the official W3C
  test suite and against three widely used parsers (libxml2, expat, Xerces-C). Every
  disagreement is written up in [`ledger/`](ledger/README.md) and given a cause.
- **Later layers**: `parser/` will hold a fast parser proven to agree with the spec, built in
  stages ([decision 0018](docs/decisions/0018-parser-architecture.md)). So far it holds the
  statements of what will be proven about it (`parser/src/theorems.rs`,
  [decision 0017](docs/decisions/0017-phase3-theorems.md)) and its first two stages: decoding the
  bytes (`parser/src/decode.rs`, `decl.rs`) and normalizing line ends (`parser/src/normalize.rs`),
  each proven equal to the spec with a linear cost. The third stage, recognizing the document's
  syntax, is under way: recognizers for the small pieces (`lex.rs`), tags (`tags.rs`), elements
  (`element.rs`, which also lists the element's tags, text and other pieces as *events*, the
  first part of the skeleton later stages read), the markup declarations (`decls.rs`, `attlist.rs`, `elemdecl.rs`, with the
  dispatch among them in `doctype.rs`), the document type declaration with its internal subset
  (`doctype.rs`), the XML declaration (`xmldecl.rs`), the comments, processing instructions and
  white space around them (`prolog.rs`), and the whole document (`document.rs`), proven to say
  yes exactly when the text is a document by rule [1]. When it is, it also hands back the
  document's *skeleton* (`skeleton.rs`): where each part of the text sits (the XML declaration,
  the comments, PIs and white space, the document type declaration with the pieces of its
  internal subset, and the element's events, with each tag's attributes), proven to split the
  text exactly as the spec does.
  The checks that come next use the skeleton so they need not parse the text again
  (`check.rs`); so far, the internal subset's rules and the rule that every end tag names its
  start tag (`typematch.rs`, which compares the tag names in the text at the spans the
  skeleton records), and the rule that no tag repeats an attribute name (`uniqueatt.rs`: for each
  start or empty-element tag of the document element as written, not the tags in replacement
  texts, it sorts the attribute names with a merge sort in `sortnames.rs` and compares
  neighbours),
  each proven equal to the spec's verdict. So is the rule that every entity reference names a
  declared entity: whether it applies is read off the prolog (`entexempt.rs`: no
  `standalone='yes'` and an external DTD or a parameter-entity reference make it not apply), and
  where it does, the subset's own entity declarations are collected (`entnames.rs`), sorted, and
  looked up for each reference in the document element's text and attribute values
  (`entdecl.rs`, `entwalk.rs`). The
  next stage, *Bind*
  ([decision 0019](docs/decisions/0019-bind-work.md)), reads the internal subset's parameter
  entities the way the spec does: it builds the *declaration tree* of their replacement texts
  (`dtree.rs`), numbers their names (`peids.rs`) and reads the subset (`bind.rs`), remembering
  each replacement text's reading so that it reads it again only when something that reading
  depends on has changed (`bindcache.rs`). Entities nested inside entities are read with a
  to-do list of frames it keeps itself (`bindstack.rs`), so deep nesting cannot run the program
  out of stack. It is proven to give the spec's outcome
  (`params::dtd_read`) within the work decision 0019 allows. As it reads, it notes where each
  general entity is first declared in the declarations it has read (`getab.rs`), which is the
  declaration that counts (`gebinds.rs`), for the entity rules checked after it. It sorts those
  declarations into the kinds the rules forbid in references (unparsed, external, and values with
  a `<`, `entkind.rs`) and lists the names of each kind (`badnames.rs`). Parsed Entity, No
  External Entity References and No `<` in Attribute Values are then checked against those lists
  (`kindwalk.rs`), by the same walk over the document element's references that checks Entity
  Declared. The internal subset is also read a second way, with the expansion budget: every
  inclusion of a parameter entity is read again and counted, and the reading stops at the first
  limit it exceeds (`readb.rs`, `readbm.rs`). If that reading fails or stops at a limit, that is the
  outcome of expansion (`dtdb.rs`), and the document's outcome unless a check that comes before
  expansion fails first (Element Type Match, for example). For expansion itself, each general
  entity's replacement text is found once, and its references once per context (in content and in
  an attribute value), so that they can be followed
  without expanding anything (`gerts.rs`, `rtrefs.rs`), and joined into a graph of which entity
  refers to which (`rgraph.rs`). A search of that graph from the document element's references
  (`docroots.rs`, `reach.rs`) finds every entity they lead to, and the replacement texts found are
  checked for four rules: legal character references, well-formed content where read in content,
  and no `<` and only attribute-value text where read in an attribute value (`rtchecks.rs`). The
  entities found are also checked against two lists of names: an entity bound to an unparsed
  entity may not be reached at all, and one bound to an external entity may not be reached in an
  attribute value, though it may be in content (`kindflags.rs`, `namechecks.rs`). Entity Declared
  follows the replacement texts of the internal subset's own declarations only, not those read
  from parameter entities, so a second table and graph are built from the subset as written
  (`rawbind.rs`, `rawtab.rs`), and the check reports whether every name reached is declared
  there or predefined (`declchecks.rs`). The rule itself applies only to some prologs (no
  external DTD and no parameter-entity reference, or `standalone='yes'`); that exemption is not
  applied there yet. No entity reached may lead back to itself: a cycle among the entities
  reached, found by one search (`cycles.rs`), or a path from an entity used in content to the same
  entity used in an attribute value, found by two searches per place where content switches to an
  attribute value (`norec.rs`). References in attribute-list default values are to be checked
  against the declarations before them: the parser lists those declarations in the DTD as read
  (`atroots.rs`), notes where each general entity is first declared (`gepos.rs`), and has the
  checks for one declaration, all but Entity Declared, over Bind's table cut down to the entities
  declared before it (`rootmask.rs`, `dfltchecks.rs`), and runs them over every declaration. For
  each check it gives one answer for the whole DTD: whether the references reached from every
  declaration's default values pass it, not which declarations fail (`dfltall.rs`). Entity Declared
  looks only at the internal subset's own declarations: the parser proves those are its own
  `AttlistDecl`s where the rule applies (`toproots.rs`), and checks each one against the subset's
  table as it builds it, when it reaches the declaration (`dfltdecl.rs`).
  For the expansion budget, the parser works out how deep, how many and how large the expansions
  of the references reached would be, without expanding them: each entity's measures from those
  of the entities it refers to, in an order where those come first (`measures.rs`). It does the
  same for each declaration's default values and combines them: the deepest depth, and the counts
  and sizes added up (`dfltmeas.rs`). Combining those, the same way, with the document element's
  and with what reading the internal subset cost tells it which limits the document goes over
  (`docmeas.rs`).
  It also checks that every character reference the document writes, in the document element
  and in each declaration's entity value and default values, is to a legal character
  (`legal.rs`, with a flag on the declaration recognizers), and the same for the whole internal
  subset, both as written and as read (`rtitems.rs`).
  A set of proofs then shows that the spec's eight entity rules, for the one way the document
  splits into prolog, subset and element, say exactly what those checks decide
  (`splitok.rs`). Running all of those checks on the tables the budgeted reading leaves behind
  then finds the first of the eight rules the document breaks (`xresult.rs`), and with the limits
  that gives the whole outcome of expanding the document's entities, the same answer the spec gives
  (`xoutcome.rs`). For a document within budget, the checks after expansion follow: end tags
  matching start tags inside the replacement texts read in content (`rtetm.rs`), the namespace
  name rules on the DTD (`nsstage.rs`) and on the tree's start tags and PI targets, read from the
  events of the document element and of each replacement text it reaches rather than from a built
  tree (`nstree.rs`, `nsmisc.rs`), and the rule for a reference the tree cannot read, whether
  reached in the element (`oosa.rs`) or through a default value a start tag receives (`oosb.rs`);
  `nsoos.rs` puts the last two together, proven to give the spec's answers. Then the tree's
  limits: the default values a start tag receives can expand entities too, so the tree can go over
  the budget even when expansion did not. Rather than build the tree, the parser measures each
  default value once (`dvmeas.rs`, `dvtab.rs`), sums them per element type and takes away the ones
  a tag specifies (`dtag.rs`), and walks each replacement text read in content once, after the
  ones it reads, in a topological order (`dwalk.rs`, `dents.rs`, with `treesum.rs` proving that
  this adds up to what the spec's expanded tree measures). `tlimits.rs` joins that with the
  document's own measures, which expansion hands on, proven to give the spec's `tree_exceeds`.
  `cascade.rs` runs all of these in the spec's order, from recognizing the document through the
  tree's limits, and stops at the first rule broken or limit exceeded, the same answer the spec
  gives. After it comes the tree itself. Each start tag's attributes are worked out as the spec
  gives them: the specified values normalized for their declared types, then the defaults the tag
  does not specify, in the order they bind (`tagall.rs` and the modules before it). The tree walk
  (`pwalk.rs`) then reads the document element's events, and each replacement text's when a
  reference reads one, into the events of one element node, keeping open elements and references
  on a stack rather than recursing (`pframe.rs`). It is proven to return only a tree the spec
  reads, and to find one whenever the spec reads the element within the reference depths the walk
  is given (`pcomp.rs` follows the spec's reading item by item and lines each item up with the
  event that starts it). It needs no step limit: a measure of what is left to read falls with every
  step, so it always ends. Once the cascade passes a document, the tree stage (`ptstage.rs`) builds
  the walk's tables from what expansion found and runs the walk, which is proven to return the
  document's tree (`ptdoc.rs`). The four namespace constraints are then checked in one pass over
  the tree's events (`nsx.rs`), keeping the bindings in scope on a stack with, for each prefix,
  where its innermost binding is, so that looking a prefix up is one step (`nsenv.rs`). A second
  pass with the same stack turns the events into the model's (`nsproc.rs`): each start tag's names
  in their namespaces, its declarations, and the bindings in scope at it, each tag's worked out from its
  parent's (`nsscope.rs`), so shadowed bindings are never looked at again. A tag that declares
  nothing shares its parent's bindings, and names share their namespace names, through `Rc`
  ([decision 0028](docs/decisions/0028-shared-model.md)). With the XML declaration's
  values (`declvals.rs`) and the comments and PIs around the document element (`docparts.rs`), that
  makes the document's model (`docmodelx.rs`). `docresult.rs` joins it all into the parser's
  outcome for a whole document, proven to be the spec's, given sizes (`stage_sizes_ok`) that hold
  for every input and budget within decision 0022's limits (`sizes.rs`). The entry point,
  `parse` (`parse.rs`), decodes the bytes, normalizes line ends and runs the document stage; it is
  proven to give the spec's outcome of the bytes and to take no more steps than T4b's work bound
  (`wcost.rs` adds up each stage's cost).
  Most of the recognizers are proven to find exactly where the
  spec's production ends. A few pieces that can end at more than one place (white space, a name,
  character data) are proven to find the longest run instead, and what follows them decides where
  they stop. `ffi/` is a C interface that looks like libxml2's ([`ffi/README.md`](ffi/README.md),
  decision 0023): C programs call `xmlReadMemory` and get libxml2's own structs back, built from
  the verified parser's answer. One walk of that answer in safe Rust (`ffi/core/src/tree.rs`)
  checks it and works out each name's namespace, handing each node to the C side, which only
  allocates and links the structs (decision 0029). Every call goes through a gate (`ffi/core/src/entry.rs`): the verified
  `parse` takes inputs and budget fields of at most 2^24 on a 64-bit platform (decision 0022), and
  the gate refuses anything else first. The tests compile C programs against the pinned libxml2
  (`scripts/fetch-libxml2.sh`) and check that they see the same trees as with libxml2, but for the
  documented differences: no DTD node, entities always expanded. `preload/` is the other way in,
  for programs that need all of libxml2, such as lxml (decision 0024): loaded with `LD_PRELOAD`,
  it takes over libxml2's functions that read an XML document, from memory, a file, IO callbacks
  or the push parser (which it buffers and parses whole at the end), so each such document is
  parsed by the verified parser and libxml2 builds its tree from the verified parser's answer,
  replayed as SAX events. HTML still goes to libxml2's own parser. `scripts/lxml-demo.sh` runs
  lxml's own test suite with and without it and sorts every test it makes fail into a category
  (out of scope, model, shim gap, disagreement) in `docs/lxml.md`. `cli/` is the way to try it
  by hand (decision 0025): `pruvo-xmllint`, a command line that takes xmllint's options and
  writes what xmllint writes, with no libxml2 at all. It checks each file with the verified
  parser and either writes the document back out or names the rule it breaks. Its tests run it
  and the pinned xmllint over the W3C suite and compare their output byte for byte. `bench/`
  measures speed against libxml2 (decision 0026): `scripts/bench.sh` times one small C program,
  linked once against each library, over a generated corpus and the suite's documents, and writes
  `docs/bench.md`.

Data flows one way: XML text goes into the checkers, and the answer comes out as "well-formed",
the ID of the exact rule that was broken (see `spec/src/rules.rs`), or "over the resource
limit". The whole-document result (`spec_document_result`) is specified, with the namespace
rules in it, and `interp/outcome.rs` checks it end to end (`document_result`): every rule in
order, by its own checker. The W3C suite harness (`oracle/`) still runs only the XML 1.0 rules,
so there a document with, for example, an undeclared prefix is still reported as well-formed.

## What's inside

- `core/`: the `pruvo-core` crate, what every format shares: the grammar notation the rules are
  written in (`src/grammar.rs`), how UTF-8 bytes become characters (`src/utf8.rs`), both trusted
  like the spec, and the generic matcher and lemmas that
  checkers are built from (`src/interp/`). `pruvo-spec` passes them on under its own paths.
- `spec/`: the `pruvo-spec` crate. Definitions and checkers in `src/`, example-based tests
  in `tests/`.
- `oracle/`: the comparison harness and the Docker builds of the other parsers.
- `ledger/`: one file per disagreement between the spec, the test suite and the other
  parsers, each with exactly one classification.
- `formats/`: the formats after XML. So far JSON: what it covers
  ([`0001-scope.md`](formats/json/docs/0001-scope.md)), its rules in `json/spec/`, and in
  `json/parser/` the statements its parser will have to prove. There is no JSON parser yet.
- `docs/`: [`plan.md`](docs/plan.md) (the roadmap and the theorems still to prove),
  `decisions/` (numbered design records that the code cites as "decision 0012"), and
  [`traceability.md`](docs/traceability.md), which maps each W3C rule to the code that
  encodes it.
- `src/lib.rs`: the `pruvo` crate, which only re-exports the spec for now.
- `tests/pins.rs`: fails if a pinned version or checksum differs from [`PINS.md`](PINS.md).
- `tests/readme.rs`: fails if a directory is missing from the README's layout table.
- `scripts/`: installers for the pinned Verus, W3C test suite and libxml2, the agent-readiness check, and
  the parser's crate checks for T1 to T3 (`check-parser.sh`).
- `fuzz/`: differential fuzzing. A generator writes random documents from the XML grammar, the
  spec and the three reference parsers each answer, and every disagreement is shrunk and
  written up for a person to triage into the ledger ([`fuzz/README.md`](fuzz/README.md)). A
  second fuzzer, libFuzzer, mutates the W3C suite's documents to find inputs that reach new code
  in the spec's checker (and any that crash it or take too long); those inputs then go through
  the same comparison. The same fuzzer also feeds documents to the C interface under AddressSanitizer,
  looking for memory errors in the one part of the code no proof covers, and does the same for the
  preload library, checking its trees' names against libxml2's own; ClusterFuzzLite runs both in CI, on each pull request that touches code it reaches and for an hour every day
  (`.clusterfuzzlite/`).
- `parser/`: the theorem statements for Phase 3, its first stages (decode and normalize), the
  recognizers of the third and the reading of the internal subset in Bind. `ffi/`: the C interface (`libpruvo_xml`).

## Gotchas

- `cargo build` and `cargo test` don't check the proofs. Only `cargo verus verify` does
  (see [`AGENTS.md`](AGENTS.md) for the commands). Code can compile and still be unproven.
- Proof-only items (`spec fn`, `proof fn`) disappear from normal builds. That is why so many
  imports carry `#[cfg(verus_only)]`.
- The spec is done for the v1 scope. It reads a document from its bytes, and an encoding
  declaration that contradicts them is rejected (decision 0014). The conformance run gives it the bytes
  as they are, which closed [ledger 0026](ledger/0026.md). The parser is
  not there yet either: `parser/` has its theorem statements, its first two stages (decoding and
  line-end normalization), part of the third (recognizing the syntax) and the reading of the
  internal subset in Bind (see "Later layers" above). The status lines in [`README.md`](README.md) and `AGENTS.md` say where the plan
  stands; `docs/traceability.md` lists what is specified.
- Pruvo only checks well-formedness; it does not validate against a DTD. A document that
  breaks a DTD's validity rules but is well-formed is accepted. Some features are out of
  scope: external entities and XML 1.1, for example. For those, the plan is a defined
  rejection with a named rule rather than a guess. The rule for a reference the tree
  cannot read, such as one to an external entity, is already specified and checked
  (`OUT-OF-SCOPE-UNREAD-ENTITY`).
