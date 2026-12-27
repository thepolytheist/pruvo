# AGENTS.md

Instructions for AI coding agents (and humans) working in this repository. `CLAUDE.md`
imports this file.

## What this project is

Pruvo is an executable formal specification of XML 1.0 (Fifth Edition) + Namespaces in XML
1.0 (Third Edition), written in Verus, plus a Rust parser proven to refine that spec. The
full plan is in [docs/plan.md](docs/plan.md). Pinned versions of everything external are in
[PINS.md](PINS.md).

Status: Phase 1 (the executable spec, plan §4) is done for the v1 scope, now with the encoding layer
from bytes to characters ([decision 0014](docs/decisions/0014-encoding-layer.md),
`spec_bytes_result`), which closed [ledger 0026](ledger/0026.md). Phase 2 has started:
the W3C suite run (plan §5.1) compares verdicts and canonical outputs, every difference in the
ledger ([docs/conformance.md](docs/conformance.md)), and differential fuzzing (plan §5.2) has its
reference-parser contract, a grammar-based generator (`fuzz/grammar/`) and coverage-guided
mutation fuzzing of the spec seeded with the W3C suite (`fuzz/mutation/`).
Phase 3 is done ([decision 0018](docs/decisions/0018-parser-architecture.md)): `parse` is proven
to give `spec_bytes_result`'s outcome (T5 to T7) within T4b's work bound, for inputs and budgets
within decision 0022's limits. Phase 4 is under way: the C interface, the lxml demo, the command
line, the benchmarks and continuous fuzzing exist, and gate G4 waits for the 2× speed target
([decision 0026](docs/decisions/0026-benchmarks.md)). Phase 5 has started with JSON
([decision 0016](docs/decisions/0016-format-roadmap.md)): its spec, and its parser and strict
profile check, proven equal to it; differential fuzzing and the effort record are left.
Phase 0 is done; its outreach (steps 0.5 and 0.6) is under way. Proof stack: Verus ([decision
0001](docs/decisions/0001-proof-stack.md)). Specified: the data model (`spec/src/model.rs`, [decision
0002](docs/decisions/0002-data-model.md)), productions [1]–[29],
[32], [39]–[60], [66]–[76], [80]–[83], `WFC-LEGAL-CHARACTER`,
`WFC-PES-IN-INTERNAL-SUBSET`, `WFC-ELEMENT-TYPE-MATCH`, `WFC-UNIQUE-ATT-SPEC`,
`WFC-ENTITY-DECLARED`, `WFC-PARSED-ENTITY`, `WFC-NO-EXTERNAL-ENTITY-REFERENCES` and
`WFC-NO-LT-IN-ATTRIBUTE-VALUES` (on the document element, direct references; [decision
0005](docs/decisions/0005-entity-declared.md)), and entity expansion with `WFC-NO-RECURSION`,
`P-43-CONTENT`, `P-10-ATTVALUE`, the expansion budget and the T4a statement ([decision
0006](docs/decisions/0006-entity-expansion.md); `spec_expansion_result` is checked, T4a is
proven; Entity Declared, Parsed Entity and No External Entity References also apply to
indirect references there, [ledger 0013](ledger/0013.md), and Element Type Match to the
replacement texts read in content, [ledger 0042](ledger/0042.md)). The references in attribute-list
default values are roots of these constraints, bound where declared, and their expansions count
in the budget ([decision 0009](docs/decisions/0009-default-values.md), ledgers
[0021](ledger/0021.md) and [0022](ledger/0022.md)). Line-end and attribute-value normalization, with declared types (`le_norm`, `att_norm`, `att_type_of`,
[decision 0012](docs/decisions/0012-document-tree.md)), and attribute defaults with the tree's
measures (`att_default_of`, `tree_measures`), and the raw tree (`doc_tree`) with
`OUT-OF-SCOPE-UNREAD-ENTITY` are specified. So are the Namespaces productions [1]–[4] and
[7]–[11], the four namespace constraints over the raw tree, the two name rules `NS-P-7-QNAME`
and `NS-P-4-NCNAME` over the tree, the DTD and the references (`spec/src/nsnames.rs`), and
namespace processing of its
elements into `model::Element`s (`spec/src/namespaces.rs`,
[decision 0011](docs/decisions/0011-namespaces.md)), and the document as a `model::Document`
(`spec/src/docmodel.rs`), and the outcome of a whole document, `spec_document_result`
(`spec/src/outcome.rs`, checked end to end by `interp::outcome::document_result`), and its
canonical form (`spec/src/canonical.rs`, [decision 0013](docs/decisions/0013-canonical-form.md)), and
the encoding layer: detection, UTF-8 and UTF-16 decoding, and the encoding declaration's agreement
with the bytes (`spec/src/encoding.rs`, `outcome::spec_bytes_result`, decision 0014).
See [docs/traceability.md](docs/traceability.md).

## Layout

| Path | What lives there | Verified by Verus? |
|---|---|---|
| `core/` (`pruvo-core`) | What the formats share (decision 0016): the grammar combinators in `core/src/grammar.rs` and UTF-8 decoding in `core/src/utf8.rs`, both **trusted like the spec**, and the matcher and its lemmas in `core/src/interp/` (`ends.rs`, `wends.rs`, `grammar.rs`, `depth.rs`). `pruvo-spec` re-exports them as `pruvo_spec::grammar` and `pruvo_spec::interp::*`. Nothing here depends on a format | yes |
| `spec/` (`pruvo-spec`) | The executable spec. **The trusted artifact.** Definitions in `spec/src/*.rs`; proven checkers in `spec/src/interp/` | yes |
| `parser/` (`pruvo-parser`) | The verified parser, by stages (decision 0018): so far the decode and normalize stages, the copies and searches they and the later stages make over runs of characters in blocks (`bulk.rs`), and the recognizer's leaves, tags, elements, the markup declarations, the document type declaration, the XML declaration, `Misc` and the whole document (rule [1] decided, with the skeleton), and the internal subset's rules, Element Type Match and Unique Att Spec read off the skeleton, Entity Declared (`entexempt.rs`, `entdecl.rs`, `entnames.rs`, `entwalk.rs`), and Bind's reading of the internal subset (`bind.rs`, `bindcache.rs`, `bindstack.rs` with an explicit stack), proven equal to `params::dtd_read` within `bind_work`, with the general entities' binding declarations in the DTD as read (`getab.rs`, `gebinds.rs`), their kinds and the names bound in each (`entkind.rs`, `badnames.rs`), and Parsed Entity, No External Entity References and No `<` in Attribute Values over them (`kindwalk.rs`, with the walk of `entwalk.rs`), and the budgeted reading of the internal subset (`readb.rs`, `readbm.rs`), proven equal to `params::dtd_read_b` within the budget's cost, whose first failure or limit decides the outcome of expansion (`dtdb.rs`), and expansion's first parts: the replacement texts and names of the general entities in the DTD as read (`gerts.rs`) and the references of a replacement text (`rtrefs.rs`), and the reference graph over them (`rgraph.rs`), proven to be `expansion::ref_edge`, its search from the document element's references (`docroots.rs`, which leaves out the scan for them when the element has no `&` and passes over the character data the recognizer found, `rtrefs::scan_ev`, and `reach.rs`), proven to reach what the spec reaches, with each of those references looked up once there (`rgraph::rs_ok`) and the lookups read by the unread-entity check, the measures, the summaries of the element's start tags (`dwalk`, through a cursor that takes a lookup only where its span is the event's name) and the tree walk (`evlk.rs`: a table of each text's lookups event by event, the document element's through the same cursor and each replacement text's made once for the entity, `pstep::lks_ok`), and Legal Character, `content`, No `<` in Attribute Values and the `AttValue` text on the replacement texts reached (`rtchecks.rs`), and Parsed Entity and No External Entity References on the entities reached (`kindflags.rs`, `namechecks.rs`), and Entity Declared over the graph of the subset's own declarations (`rawbind.rs`, `rawtab.rs`, `declchecks.rs`, with each of the element's references looked up once in that graph's names, or not again when they are the same list as the DTD as read's, `rgraph::same_names`), and No Recursion on the entities reached (`cycles.rs`, `norec.rs`), with T4b's `ref_work` term (decision 0020), and the default values' roots in the DTD as read, with where each general entity is first declared (`atroots.rs`, `gepos.rs`), and the seven constraints on each root's references, over Bind's table masked to the entities declared before it (`rootmask.rs`, `attonly.rs`, `dfltchecks.rs`), over every root in one pass (`dfltall.rs`), and Entity Declared on the internal subset's own default values (`toproots.rs`, `dfltdecl.rs`), and the measures of expansion, summarized node by node in a topological order (`measures.rs`), and those of the default values, root by root (`dfltmeas.rs`), and the limits the document exceeds (`docmeas.rs`), and Legal Character on the document element's character references and on each declaration's entity value and default values, and on a whole subset as written and as read (`legal.rs`, `rtitems::text_legal`, with the recognizers' legal flag), and the spec's eight entity constraints at the document's one split, proven to be those checks' predicates (`splitok.rs`), and the first of them the document breaks, from those checks over the budgeted reading's tables (`xresult.rs`), and the outcome of expansion, proven to be `expansion::spec_expansion_result` (`xoutcome.rs`), with its cost within a bound in the shape of T4b's (`xcost.rs`, `xr_bound`), and, after expansion, WFC Element Type Match in the replacement texts read in content, proven to be `tree::entities_element_type_match` (`rtetm.rs`), and the DTD side of the two namespace name rules, `nsnames::dtd_qnames` and `dtd_ncnames` at the document's one split (`nsstage.rs`): each kind of declaration with the names of a mode, given that it is XML 1.0's (`nsname.rs`, `nsdecl.rs`, `nselem.rs` with `elemdecl`'s content-model scan over a name mode, `nsatt.rs`), a run of them item by item, as written and as read (`nsdtd.rs`), and the document element's references (`nswalk.rs`), and `OUT-OF-SCOPE-UNREAD-ENTITY`: its first part, a reference reached from the document element that the tree cannot read, over the graph of the DTD as read (`oosa.rs`, proven equal to `interp::unread::unread_a`), and its second, a start tag that receives a default value reading such a reference (`oosb.rs`, proven equal to `interp::unread::unread_b`): the attribute definitions of each default-value root (`attdefs.rs`), the values that read an unread reference, by a search over the reversed graph (`rreach.rs`, `badvals.rs`, `oosbroot.rs`), the first binding of each element type and attribute name, grouped by sorting (`firstdef.rs`, `oosbtab.rs`), and each start tag of the document element and of the replacement texts it reaches in content against its element type's group (`oosbtag.rs`, `oosbwalk.rs`), and the tree side of the two namespace name rules, the start tags' names and the PI targets of those same start tags and texts (`nstree.rs`, `ownitems.rs`, `nametrace.rs`) and of the `Misc` around the document element (`nsmisc.rs`), with the rule, the namespace name rules of the whole document (`nsoos.rs`, proven equal to `outcome::ns_qnames`, `ns_ncnames` and `tree::out_of_scope_unread` for a document within budget), and the tree's limits, `outcome::tree_exceeds` without building the tree: each default value's measures (`dvrefs.rs`, `dvmeas.rs`), grouped by the first binding of each element type and attribute name (`dvtab.rs`), summed per element type less the attributes a start tag specifies (`dtag.rs`), each replacement text read in content walked once, in a topological order (`dwalk.rs`, `dents.rs`), proven to add up to the spec's expanded start tags (`treesum.rs`), and joined with the document's own measures that expansion hands on (`tlimits.rs`), and the cascade of all those checks in the spec's order, from rule [1] through the tree's limits, with the expansion stage's state handed on (`cascade.rs`, `xoutcome::expansion_state`, with Entity Declared read off expansion for a document within budget, `cascade::expand_x`; its stop is `spec_document_result`'s outcome whenever one of those rules or limits decides it), and the tree's first parts: each start tag's attributes as `tree::tag_attributes` gives them, specified values normalized for their declared types and defaults in the order they bind, or proof that it has none (`ttab.rs`, `anorm.rs`, `dnorm.rs`, `dntab.rs`, `tagparts.rs`, `dorder.rs`, `tagatts.rs`, `tagdflt.rs`, `tagall.rs`), and the tree walk, the document element's events and those of each replacement text it reads walked into the events of one element node with text merged, elements and references nesting on an explicit stack (`ptree.rs`, `pleaf.rs`, `ptrace.rs`, `pres.rs`, `pframe.rs`, `pstep.rs`, `ptag.rs`, `pref.rs`, `pwalk.rs`), proven sound, what it returns is a trace of `tree::tree_element_at`, and complete, it returns one whenever the document element reads as a tree in the interp builder's grammar at the walk's reference depths (`pcomp.rs`: each frame's rest of content, item by item, lined up with the events), and it ends without a step limit (`pwalk::pot` falls with every step), and the tree stage after the cascade: the walk's tables built from the expansion stage's state and the walk at a depth of references every name fits in, proven to return the document's tree, `tree::doc_tree`, which always exists there (`ptdoc.rs`, `ptstage.rs`), and the four namespace constraints over the tree's events in one pass, proven to be `interp::namespaces::ev_ok` of each and so `namespaces::nsc_violation` of the tree: a table of the declared prefixes and one of the namespace names, each name once (`nsptab.rs`), the second left empty when no start tag has two attributes whose names could share an expanded name, read off the names' ends (`nsapart.rs`), built once for a document and read by this pass and namespace processing (`nsx::ns_tables`, each pass starting its scope with `ns_state`), the scope as a stack with each prefix's innermost binding, so a lookup is one step (`nsenv.rs`), a tag's declarations bound as `decls_of` gives them (`nsq.rs`, `nstag.rs`), Reserved Prefixes, No Prefix Undeclaring and Prefix Declared at a tag (`nscheck.rs`), Attributes Unique by sorted keys of expanded names, on a tag with two attributes or more when that table was built (`nsuniq.rs`), the four at a tag (`nsstart.rs`) and over the events (`nsx.rs`), and namespace processing over the same events, which it takes so that their texts move to the model, proven to be `interp::namespaces::ns_out` and so the events of `namespaces::ns_root` of the tree: each start tag's name and attributes as model names, its declarations as model attributes, and the bindings in scope at it, the innermost of each prefix in order, each tag's from its parent's so that shadowed bindings are never looked at, and shared through `Rc` with its parent's when it declares nothing, as each name's namespace name, and each binding in scope's (`interp::namespaces::BS`), is with its binding's (decision 0028; `nsscope.rs`, `nsproc.rs`), and the document's model, proven to stand for `docmodel::doc_model`: the XML declaration's values (`declvals.rs`), the comments and PIs of each run of `Misc` from the skeleton's items (`docparts.rs`), and the document element after namespace processing (`docmodelx.rs`), and the outcome of a whole document from its normalized text, the cascade then the tree, the namespace constraints and the model, proven to be `outcome::spec_document_result` given the sizes the stages need (`docresult.rs`, `stage_sizes_ok`), and those sizes for every input and budget within the limits of decision 0022 (`sizes.rs`: Bind's declaration tree, the DTD as read, and the tree's weight from `interp::dweight::lemma_tree_weight`), and the whole parser from bytes, the decode stage, line-end normalization and the document stage in turn, proven to give `outcome::spec_bytes_result` (T5, T6 and T7) for an input and budget within those limits (`parse.rs`), and T4b, the parser's work bound, for the entry point `parse`, with `WORK_C = 2^22` (decision 0017): the decode and normalize stages' linear costs and the document stage's (`wcost::lemma_doc_le`), wherever the cascade stops, within `4,000,000 · (n0 + bind_work + ref_work + out) · (lg n0 + 1)`. Its parts: the cascade's cost and the tree's limits' within a constant times `(n0 + bind_work + ref_work) · (lg n0 + 1)`, as `xcost::xr_bound` is (`wcost.rs`, `lemma_cascade_le`), and the walk's tables (`lemma_tables_le`), with the default values' reads within every measure of their references, a read that stops partway included (`readle.rs`), so within `max_size` on a document within budget (`lemma_ssz_le`), and the namespace stages within the tree's weight, which counts element types, times a logarithm (`nswork.rs`), and the tree walk within `60000 · n0 · (lg n0 + 1)` (`lemma_walk_le`): a potential of twice the characters, ten per event and 100 times the weight of the references (each one's measure's count and size, `readle::mw`) still to read (`mpot.rs`, with each text's references event by event and each tag's as its attribute values', `wpot.rs`), that pays every step and every replacement text entered, and each start tag's cost within a rate per character and per unit of its references' weight, its defaults within what it adds to the output (`ptag::lemma_step_paid_le`, with `tagdflt` bounding a tag's group of defaults by those it gets and those it specifies), and, for the fused pass of decision 0027, the spec's outcome of a document without a `doctypedecl`: `nodtd_result`, the cascade with what an empty DTD settles taken out (Legal Character and Entity Declared on the document element's own references, no tree limit, no unread entity but a name other than the five), proven equal to `outcome::spec_document_result` (`nodtd.rs`), and the cascade's branch for such a document, which leaves out the checks it cannot fail (`cascade.rs`, with `nodtd::lemma_kinds_nodtd`, and `nsoos::ns_oos_nd` the unread-entity check and the DTD side of the name rules) and checks expansion on the document element's own references alone, with Entity Declared read off that check (`ndx.rs`, from `refsin::lemma_element_in_refs`: an element meets `element_in(ok)` exactly when every name in its references is in `ok`), and Legal Character's scan for character references left out of a document element with no `&#` (`legal::lemma_scan_no_cr`), looked for outside its longer runs of character data | yes |
| `ffi/` (`pruvo-ffi`, and `ffi/core/`, `pruvo-ffi-core`) | libxml2-compatible C ABI shim (decision 0023), built as `libpruvo_xml`. Its safe parts are in `pruvo-ffi-core`, shared with `preload/` and re-exported: the gate every entry point goes through, `entry::parse_checked`, which refuses inputs and budgets beyond decision 0022's limits, and 32-bit platforms, with a `SizeError` of its own and otherwise calls the verified `parse`; the tree built in safe Rust from the parser's model, by one walk of the model that checks it, resolves its namespace references and hands each node to a sink (`tree.rs`, decision 0029); each rule's libxml2 error code and the parser options' classes (`codes.rs`); and libxml2 2.15.4's structs, the parser context's included (`types.rs`). In `pruvo-ffi`'s `capi/`, the only module allowed `unsafe`, libxml2 2.15.4's structs, the sink of `tree::walk` that builds the C tree from the model, allocating, encoding and linking only (`build.rs`, decision 0029), `xmlReadMemory`, `xmlReadFile`, `xmlParseDoc`, `pruvoReadMemoryBudget`, `xmlFreeDoc`, `xmlGetLastError` and the accessors. Rust's allocations in `libpruvo_xml` are mimalloc's, behind the default feature `mimalloc`; the C tree stays `malloc`'s, and the fuzz targets turn the feature off (decision 0030). `tests/layout.rs` checks the structs against the pinned headers and `tests/c_abi.rs` compares C programs run against libxml2 and the shim (`scripts/fetch-libxml2.sh`); see `ffi/README.md` | no (trusted, fuzzed) |
| `preload/` (`pruvo-preload`) | `libpruvo_preload` (decision 0024), loaded with `LD_PRELOAD` ahead of a shared libxml2 so a libxml2 program such as lxml parses XML with the verified parser: `xmlCtxtReadMemory`, `xmlCtxtReadFile`, `xmlCtxtReadIO`, `xmlReadMemory`, `xmlReadFile`, `xmlParseDoc` and the push parser (`xmlCreatePushParserCtxt`, `xmlParseChunk` and `xmlCtxtResetPush`, which buffer the document within decision 0022's input limit and parse it whole at the end) replay an accepted document as SAX2 events into the context's handler (`plan.rs`, in safe Rust) or report the rejection on the context, and its own `xmlSAX2StartElementNs` and `xmlSAX2EndElementNs` build the elements of a replay, which libxml2's cannot (`sys.rs`, the only module allowed `unsafe`; libxml2 is looked up with `dlsym` in the `libxml2.so.16` already loaded, so it is found when loaded with `RTLD_LOCAL`, as Python loads lxml's extension). A caller-named encoding is passed on or converted to UTF-8 (`encoding.rs`). `ffi/tests/c_abi.rs` runs the ABI comparison again with it preloaded, reading each document from a file, through IO and by the push parser. `scripts/lxml-demo.sh` runs lxml's test suite with and without it and triages the difference in `docs/lxml.md` (from `docs/lxml-triage.tsv`) | no (trusted, fuzzed) |
| `cli/` (`pruvo-cli`) | `pruvo-xmllint` (decision 0025): an xmllint-compatible command line in safe Rust, with no libxml2. It reads each file through `pruvo-ffi-core`'s gate and writes `tree::build`'s tree as xmllint 2.15.4 writes it with `--noent --nocdata --dropdtd`; xmllint's options are honored, accepted with nothing to do, or refused (`options.rs`). Its allocator is mimalloc, behind the default feature `mimalloc` (decision 0030). `tests/xmllint.rs` compares its output with the pinned xmllint over the W3C suite, byte for byte once each listed allowance's own difference is undone, records what became of every suite document in `tests/xmllint-verdicts.txt`, and reads every output back as the same tree. The pinned xmllint can also run on the verified parser with the preload (`ffi/README.md`) | no (trusted, tested against xmllint) |
| `bench/` | The benchmarks against libxml2 (decision 0026): `gen.py` generates the corpus from a fixed seed, `readmem.c` times `xmlReadMemory` and `xmlFreeDoc` when linked against the pinned libxml2 and against `libpruvo_xml`, and `small.txt` fixes the W3C suite documents in the small batch. `ffi/core/examples/bench_parse.rs` times the verified parse alone. `scripts/bench.sh` runs them and writes `docs/bench.md` and `docs/bench.tsv` (`scripts/bench_report.py`), weekly in `.github/workflows/bench.yml`; not a CI gate | no |
| `oracle/` (`pruvo-oracle`) | Conformance harness; `oracle/docker/` builds libxml2, expat, Xerces-C | no |
| `src/`, `tests/` | `pruvo` facade crate; repo-wide tests: `tests/pins.rs` (pins) and `tests/layout.rs` (the README's layout table and the root `ELI5.md` name every directory) | no |
| `formats/json/spec/` (`pruvo-json-spec`) | The specification of JSON, RFC 8259, with a strict profile (RFC 7493). **Trusted**, like `spec/`: the grammar (`syntax.rs`), the values and their texts (`value.rs`), the outcome of any input (`outcome.rs`), the profile (`strict.rs`) and the rule IDs (`rules.rs`). `interp/` holds the proofs that the grammar and the values agree, and worked examples. It has no checker: JSON has one implementation, its parser (decision 0016) | yes |
| `formats/json/parser/` (`pruvo-json`) | JSON's parser, `parse::parse`, proven to give `outcome::spec_result` for every input within linear work ([record 0002](formats/json/docs/0002-theorems.md)). `utf8.rs`, `string.rs` and `number.rs` read the tokens and `parse.rs` is one loop with an explicit stack; `pos.rs`, `cont.rs`, `state.rs` and `unique.rs` are the proof, by what is left to read. `result.rs` and `theorems.rs` hold the result type and the frozen statements. `strict.rs` checks the strict profile on a parsed value, proven to give `strict::strict_violation`, with repeated names found by sorting (`names.rs`). `tests/suite.rs` runs JSONTestSuite (`scripts/fetch-jsontestsuite.sh`) | yes |
| `formats/json/docs/`, `formats/json/ledger/` | JSON's records, traceability and ledger. Formats after XML have one directory each ([decision 0016](docs/decisions/0016-format-roadmap.md)); XML stays at the root until gate G4 | n/a |
| `ledger/` | Disagreement records between spec, test suite and reference parsers | n/a |
| `fuzz/` | Differential fuzzing (Phase 2): `fuzz/grammar/` generates, compares, minimizes; `fuzz/mutation/` is a cargo-fuzz crate outside the workspace, on its own nightly, with a target over the spec (`bytes`) one over the FFI shim's C entry points under AddressSanitizer (`capi`), and one over the preload library's, linked with the pinned libxml2 and checked against libxml2's own parse (`preload`) | n/a |
| `docs/` | Plan, decision records (`docs/decisions/`), traceability matrix | n/a |
| `scripts/` | Pinned installers and checks | n/a |

## Commands

The Rust toolchain (1.100.0) is pinned in `rust-toolchain.toml`; rustup installs it on first
use. Verus requires exactly this toolchain.

```bash
cargo build --workspace                 # build everything
cargo test --workspace                  # run all tests (fast; no Verus needed)
cargo clippy --workspace --all-targets -- -D warnings
cargo fmt --all                         # format (CI runs cargo fmt --all --check)
scripts/install-verus.sh                # install pinned Verus into .verus/ (x86_64 Linux)
export PATH="$PWD/.verus/verus-x86-linux:$PATH"
cargo verus focus -p pruvo-spec         # fast loop: verify one crate, skip deps (~25 s)
cargo verus verify --workspace          # full check incl. vstd (~2 min; what CI runs)
scripts/fetch-xmlts.sh                  # fetch the pinned W3C test suite into oracle/xmlts/
scripts/fetch-jsontestsuite.sh          # fetch the pinned JSONTestSuite into formats/json/JSONTestSuite/
scripts/fetch-libxml2.sh                # pinned libxml2, built into ffi/libxml2/ (FFI tests)
scripts/lxml-demo.sh                    # lxml's test suite with and without the preload (Linux,
                                        # ~10 min the first time); writes docs/lxml.md
python3 oracle/spike/xmlts_run.py       # W3C suite verdicts (docs/conformance.md); --list for all
python3 fuzz/grammar/run.py --seed 7    # differential fuzzing: needs the oracle images and
                                        # cargo build --release -p pruvo-oracle --example suite_check
python3 fuzz/mutation/seed.py --limit 1 # mutation fuzzing: seed, then see fuzz/README.md
                                        # (cargo fuzz run --fuzz-dir fuzz/mutation ...)
cargo run -q -p pruvo-cli -- doc.xml    # pruvo-xmllint: parse doc.xml, write it as xmllint does
scripts/bench.sh                        # benchmarks against libxml2 (~10 min); writes docs/bench.md
scripts/agent-ready.sh                  # agent-readiness grade; must stay at 100/100
scripts/check-parser.sh                 # T1-T3 crate checks on parser/src (decision 0017);
                                        # give it formats/json/parser/src for JSON's
docker build -t pruvo-oracle-libxml2 oracle/docker/libxml2   # likewise expat, xerces-c
```

Before you say a change is done, run `cargo fmt --all --check`, `cargo clippy` as above,
`cargo test --workspace`, and, if you touched `core/`, `spec/`, `parser/` or `formats/`, `cargo verus verify
--workspace` (and, for `parser/`, `scripts/check-parser.sh`), and update the docs the change
makes wrong ([Keeping the docs current](#keeping-the-docs-current)). CI runs all of these plus `scripts/agent-ready.sh` on every push to `main`. On a
pull request it skips what the change cannot affect: format, lint and tests when only
documentation changed (Markdown, `docs/`, `ledger/`; `PINS.md`, `README.md`, the root `ELI5.md` and the directories
`tests/pins.rs` scans still run them), and Verus unless a workspace crate's Rust source, a
manifest, Cargo configuration, the toolchain file (either name), the Verus installer or
`ci.yml` changed (the `changes` job in `.github/workflows/ci.yml`; a moved file counts on both
sides). ClusterFuzzLite (`.github/workflows/cflite.yml`, built by `.clusterfuzzlite/`) fuzzes the
`capi` and `preload` targets for ten minutes on a pull request that touches `core/`, `spec/`, `parser/`,
`ffi/`, `preload/` or `fuzz/mutation/`, and for an hour every day. The lxml demo (`.github/workflows/lxml.yml`) runs `scripts/lxml-demo.sh` every Wednesday
and on demand, and fails when a new failure is untriaged or `docs/lxml.md` is out of date.

Enable the pre-commit hook once per clone: `git config core.hooksPath .githooks`.

## Rules for the spec (`spec/`, `formats/json/spec/`, and `grammar.rs` and `utf8.rs` in `core/src/`)

The spec is a security boundary. Treat every change to it as one. The grammar combinators in
`core/src/grammar.rs` and the UTF-8 decoding in `core/src/utf8.rs` are part of every format's spec,
so these rules cover them too; `core/src/interp/` is held to the rules for `spec/src/interp/`. They
also cover JSON's spec, with the RFC in place of the W3C text, `formats/json/ledger/` and
`formats/json/docs/traceability.md` in place of XML's, and no checkers.

- One `spec fn` per numbered W3C production, named after it: `p_char`, `p_element`,
  `p_att_value`. Each well-formedness or namespace constraint is its own predicate with a
  stable rule ID such as `WFC-ELEMENT-TYPE-MATCH` or `NSC-PREFIX-DECLARED`. Every rejection
  must name the rule that failed.
- Every spec item has a doc comment citing the section and production number it encodes
  (for example `XML 1.0 (Fifth Edition) §2.2, production [2]`). Cite; do not paste long
  passages of the W3C text.
- Agents may draft spec functions, but a human reviews every spec change against the W3C
  text before it merges.
- **A PR that changes or removes an existing spec definition** links a ledger entry
  (`ledger/`) explaining why, and changes nothing else except the checkers and proofs in
  `spec/src/interp/` that must follow the new definition. Those checker updates exist only
  to match the changed definition; they never alter what any other definition says. The
  only other files it may touch are the docs that describe the change: `docs/traceability.md`
  and any `ELI5.md` guide the change makes wrong.
- **A definition is never changed to make a proof go through.** The ledger entry, not a
  failing proof, is the reason for every spec change.
- **New** spec items may land together with their first checker and proof, since neither
  builds without the other. Such a PR must not change any existing definition, and its new
  definitions still need human review.
- **Appending a rule ID is a new item**, not a change: adding a variant to `Rule` in
  `spec/src/rules.rs`, with its ID string in `Rule::id()`, needs no ledger entry. Renaming,
  renumbering, removing or reusing an existing variant or ID string is a change.
- Update `docs/traceability.md` when you add or change a production or constraint.
- Spec definitions (`spec fn`, rule IDs) live in the top-level modules of `spec/src/`.
  Checkers and proofs live in `spec/src/interp/`, mirroring the module names. A diff that
  touches only `interp/` cannot change what the spec says; keep it that way.
- Every checker states `ensures r == <spec fn>(...)`: equality, not just one direction.
- Write new productions with the grammar combinators in `core/src/grammar.rs` (`lit`,
  `class`, `cat`, `alt`, `minus`, `opt`, `star`, `plus`, `str`), transcribing the W3C text
  symbol for symbol ([decision 0003](docs/decisions/0003-grammar-encoding.md)). Per XML 1.0
  §6, a bracket class like `[^<&]` matches only `Char`s, so its predicate must require
  `p_char`. Build checkers with the generic matcher in `core/src/interp/wends.rs`: one ends
  function per production (`w_<name>`, returning `Ends`), transcribing it combinator for
  combinator (decision 0003, follow-up on the generic matcher; decision 0015). Contracts are
  stated with `is_ends` from `core/src/interp/ends.rs`. For leaves, prefer the linear forms
  (`w_star_class`, `w_plus_class`, `w_whole_from`, `w_cat_opt_class`) over `w_whole` and
  `w_star` of a class. Hand-written proofs, with the lemmas in
  `core/src/interp/grammar.rs`, are for productions the matcher cannot express.
- Write a recursive production by nesting depth ([decision
  0004](docs/decisions/0004-recursive-productions.md)): transcribe it with the recursive
  reference as a parameter (`cp_with(cp)`), define each depth (`cp_at`), take the union
  over depths (`p_cp`), and prove the union satisfies the production as written
  (`lemma_cp_fixpoint`).

## Rules for proofs and code

- `core/`, `spec/`, `parser/` and JSON's two crates are `#![forbid(unsafe_code)]`. Keep it that way.
- In `parser/` and `formats/json/parser/` (T1 to T3, decision 0017): no `assume`, `admit`, `external_body`, `external` or
  `assume_specification`, no `exec_allows_no_decreases_clause`, and no `unwrap`, `expect`,
  `panic!` or `unreachable!`. `scripts/check-parser.sh` enforces this in CI; its allowlist is
  kept in decision 0017 and is empty.
- Every exec function in `parser/` or `formats/json/parser/` that loops, recurses or allocates, or calls one that does,
  returns a ghost cost with a bound in the sizes it reads (decision 0018, section 5): every loop
  iteration and recursive call adds at least one step, allocating or growing by `k` elements adds
  `k`, and a call adds its callee's cost. A leaf with no loop, recursion or allocation anywhere
  beneath it, in `parser/` or `interp/`, returns no cost and counts as one step where it is
  called. Reviewers check that every loop counts; that is the one part of T4b no proof covers.
- A proof counts only if `cargo verus verify` accepts it. Never weaken an `ensures`, add
  `assume`, `#[verifier::external_body]` or `admit()` to get verification green without
  calling it out explicitly in the PR description.
- Theorem statements (T1 to T7 in `docs/plan.md` §6.2) are written and reviewed before their
  proofs, then frozen. Changing a frozen statement needs a decision record.
- Imports of `spec fn` or `proof fn` items must be behind `#[cfg(verus_only)]`: Verus erases
  them from normal builds, so `cargo build`/`cargo test` fail otherwise, even though `cargo
  verus` passes. See the comment in `Cargo.toml`.
- Use `pub const`, not `spec const`: `spec const` expands to an `unsafe` block, which
  `#![forbid(unsafe_code)]` rejects. A plain `const` works in spec and exec code.
- `Seq::len()` is `nat`; cast with `as int` before index arithmetic.
- Write recursive predicates over trees as structural (mutual) recursion, not as a `forall`
  over children: with a recursive call under a quantifier, Verus cannot prove that a given
  tree *violates* the predicate. Then prove a readable quantified equivalent
  (`lemma_<name>_iff`) so reviewers need not read the recursion.
- Proofs about concrete trees need `reveal_with_fuel(f, n)`, where `n` counts nested
  unfoldings across all mutually recursive functions involved.
- Imports of *types* (structs, enums) are not erased; only `spec fn` and `proof fn` are.
  Do not put `#[cfg(verus_only)]` on a type import that exec code or a type uses.
- String literals in spec code (`str("<!--")`) need `reveal_strlit("<!--")` in every proof
  that uses their length or characters, including inside loops.
- A closure chosen by an `if` on a symbolic value (for example a `Lang` returned by
  `if pe { a } else { b }`) cannot be applied by the solver until you split on the
  condition: `if pe { assert(l == a) } else { assert(l == b) }`.
- Loops forget everything not in their invariant, even immutable `let ghost` bindings and
  the contracts of closures made before the loop. Use the defining expression inside the
  loop, or add the fact (for a closure, `wends_fn_at(&f, s, l)`) to the invariant.
- Verus checks overflow on every `+= 1`. In search loops bounded by `s.len() - t.len()`,
  stop at the last valid index rather than incrementing past it.
- Run full verifications one at a time (for example during mutation checks): many in a row in
  one shell can exhaust the container's memory.
- After a proof passes, check that it can fail: break the checker on purpose and confirm
  Verus rejects it. A proof that cannot fail is not checking anything.
- Explicit `a <= c && c <= b` comparisons are preferred over `RangeInclusive::contains` in
  verified code; that clippy lint is allowed workspace-wide for this reason.

## Pins

Every external version, commit and checksum must appear in `PINS.md`. `tests/pins.rs` fails
if a pin in `Cargo.toml`, `Cargo.lock`, `rust-toolchain.toml`, `scripts/`, `oracle/docker/` or
`.github/workflows/` is missing from `PINS.md`. Bump a pin in its own commit, everywhere it
appears, and upgrade Verus and Rust together.

## Keeping the docs current

A doc that is wrong is worse than no doc. If a change makes any of these wrong, or leaves them
behind, fix it in the same PR:

- `README.md`, the project's public summary, whenever a PR:
  - adds, removes or renames a top-level directory or a format under `formats/`: the layout table
    (`tests/layout.rs` fails if a directory is missing from it or a row has no directory);
  - makes roadmap progress, that is, finishes or starts a gate, a phase step of `docs/plan.md` or
    a format's milestone: the status note and the roadmap's status column;
  - settles an open decision: the README's list and `docs/plan.md` §12;
  - breaks a command or a link it shows.

  Keep it a summary: link to the generated reports instead of copying numbers that change.
- `AGENTS.md`: the status paragraph under "What this project is", the layout table's row for
  the part you changed, and the commands.
- `docs/traceability.md`, for every production or constraint added or changed (see the rules
  for the spec).
- The decision record the change carries out: its status, and an amendment where the work
  departed from it.
- The guides of the part changed: `ffi/README.md`, `fuzz/README.md`, `oracle/README.md`,
  `ledger/README.md`.
- The `ELI5.md` guides. In every PR, check whether one needs a refresh: read the guide of each
  part the PR touches, and the root guide when a directory, a stage or the roadmap changes
  ([ELI5 guides](#eli5-guides)).
- Generated docs: `docs/conformance.md`, `docs/lxml.md` and `docs/bench.md` (with
  `docs/bench.tsv`) are regenerated by their scripts, never edited by hand.

## ELI5 guides

The `ELI5.md` files (at the root, in `spec/src/`, `spec/src/interp/` and `oracle/`) are
plain-language maps for newcomers: what each part is for and how it connects to the rest. They
were written by the [eli5 skill](https://github.com/thepolytheist/eli5). The first line of
each is a marker, `<!-- eli5:generated commit=<sha> -->`, that records the commit the guide
describes.

- **Keep them true in the same PR.** If a change makes a guide wrong, fix the guide in the
  PR that makes the change. For example: a module's role, how parts connect, a command, the
  oracle's input or verdict contract, or what is specified so far. A guide that is wrong is
  worse than no guide.
- **Prefer the skill's `refresh` mode** to editing by hand. It rewrites only the guides whose
  code (or whose callers named under "Where it fits") changed since the commit in the marker.
  When you edit by hand, keep the marker line, and set its commit to `git rev-parse --short
  HEAD` only after rechecking the whole guide against the code.
- **New subsystems.** A new top-level folder, or a new part of `spec/src/interp/` that a
  newcomer would get lost in, needs a guide or at least a line in its parent's "What's
  inside". Run the skill to add one.
- **Same rules as the skill.** Claim only what the code shows. Link up to the parent guide
  instead of restating it. Never overwrite an `ELI5.md` without the marker, because a human
  wrote it. The skill's `scripts/check.sh --eli5-only <repo>` checks links and markers.

## Out of scope for v1

External entities and external DTDs, DTD validation, XML 1.1, encodings other than UTF-8 and
UTF-16, XInclude, XPath, XSLT, schemas, HTML. Anything out of scope must produce a defined,
spec-level rejection, never undefined behavior. Do not add support for these without a
decision record.
