# 0025: The xmllint-compatible command line

- **Status:** Accepted 2026-12-23. The native binary (item 1) was chosen over documenting only
  the preload route.
- **Date:** 2026-12-23
- **Plan step:** Phase 4, step 4 (plan §7): "xmllint-compatible CLI for the in-scope flags, so
  people can try it in one command". Plan §10, step 5 asks for the same CLI next to the one-line
  swap guide.

## Context

1. **Two routes reach the verified parser from a command line today, and neither is one
   command.**
   - The pinned xmllint 2.15.4 run with `LD_PRELOAD=libpruvo_preload.so` (decision 0024).
     After thepolytheist/pruvo#229, reading files and `--stream` work through it. On sample
     documents, the plain output, `--noent`, `--stream` and `--noout` are byte for byte
     libxml2's. But the preload depends on libxml2 2.15.4's struct layouts and runs only on
     Linux. A user needs that exact shared library, which few distributions ship yet, and our
     build of the preload.
   - `formats/xml/oracle/examples/suite_check.rs`, which prints verdicts and canonical forms as hexadecimal
     code points for the conformance harness. It is not meant for people.
2. **The model already holds everything xmllint writes by default, except the DTD.** A
   `model::Document` has the XML declaration's version, encoding and standalone values, the
   comments and PIs around the document element, and each element's name, prefix, namespace
   declarations, attributes (marked `specified` or defaulted) and children. Decision 0023 maps
   it to libxml2's tree with `XML_PARSE_NOENT | XML_PARSE_NOCDATA` and no DTD node. That tree is
   the one `xmllint --noent --nocdata --dropdtd` serializes.
3. **A rejection carries a rule, not a position.** `parse` returns `NotWellFormed(rule)` or
   `ResourceLimit(limit)`, with no line or column. xmllint's messages start with
   `file:line:` and quote the line in error.
4. **xmllint's interface.** xmllint 2.15.4 has 63 options. Its exit status is
   `XMLLINT_RETURN_OK` (0), `XMLLINT_ERR_UNCLASS` (1, including an unknown option), `ERR_DTD`
   (2), `ERR_VALID` (3), `ERR_RDFILE` (4, not well-formed or unreadable), `ERR_SCHEMACOMP` (5),
   `ERR_OUT` (6, output not written), `ERR_MEM` (9) and two XPath codes (10, 11). With several
   files, the status is that of the last file that failed.
5. **Serializing is new trusted code.** Writing a document out is outside the proofs, as the C
   shim is (plan §6.4). Its errors would be ours, not libxml2's.
6. **What a first comparison showed.** A prototype of item 1 was run against the pinned xmllint
   over the W3C suite. Its output was the same, byte for byte, for 1,817 of the 1,826 documents
   both accept. Of the other 9, 6 are a PI whose source has white space after its target and no
   data: xmllint writes `<?x ?>`, and the model, like the Infoset, keeps no such space. The other
   3 are libxml2's own disagreements with the suite's expected output, already in the ledger
   (0035 and 0039).

## Decision

1. **A native binary, `pruvo-xmllint`, in a new workspace crate `formats/xml/cli/` (`pruvo-xml-cli`).**
   - Safe Rust, `#![forbid(unsafe_code)]`, with no libxml2 at build or run time.
   - It runs on any 64-bit platform Rust supports; `entry::parse_checked` refuses 32-bit ones,
     as it does for the C shim.
   - It reads each input through `pruvo-xml-ffi-core`'s gate, `entry::parse_checked`, so decision
     0022's limits hold. It writes the tree that decision 0023's C functions are copied from,
     `pruvo-xml-ffi-core`'s `tree::build`, which is safe Rust. The serializer and the C shim then
     share one mapping from the model, already compared with libxml2's tree by the ABI tests.
   - One command installs it: `cargo install --git https://github.com/thepolytheist/pruvo
     pruvo-xml-cli`. One more runs it: `pruvo-xmllint doc.xml`.
   - The name keeps it from being taken for libxml2's xmllint, on a path that has both.
2. **Invocation.** `pruvo-xmllint [options] FILE...`, as xmllint's. `-` reads standard input.
   Each file is read to at most `MAX_INPUT_LEN + 1` bytes, so an oversized file is refused
   without being read to its end. Files are parsed and written in order.
3. **Every option is honored, accepted as having nothing to do, or refused,** as in decision
   0023's item 4.
   - *Honored:*
     - `--noout`: write nothing for an accepted document.
     - `--output FILE` (`-o`): write to `FILE`.
     - `--dtdattr`: also write defaulted attributes, which are left out otherwise, as libxml2
       leaves them out of its tree.
     - `--huge`: the budget is `MAX_BUDGET` in every field instead of `DEFAULT_BUDGET`, as
       decision 0023's item 5 has it.
     - `--timing` and `--repeat`, as xmllint's.
     - `--version`: prints pruvo's version and the xmllint version it follows (2.15.4).
     - `--stream`: read and check, write nothing, as xmllint's `--stream` without `--debug`,
       and exit with xmllint's status for a streamed document (item 5).
   - *Accepted, nothing to do,* because the output is already what they ask for, or because they
     govern something `pruvo-xmllint` does not have:
     - `--noent`, `--nocdata` and `--dropdtd`: the output never has entity references, CDATA
       sections or a DTD;
     - `--nonet`, `--nocatalogs`, `--nofixup-base-uris` and `--noxincludenode`: nothing is
       loaded but the input;
     - `--nowarning`, `--pedantic`, `--nodict`, `--nocompact`, `--memory`, `--push` and
       `--quiet` (which quiets only validation messages).
   - *Refused,* with exit status 1 and a message naming the option and this record:
     - the DTD loaded or validated: `--valid`, `--postvalid`, `--dtdvalid`, `--dtdvalidfpi`,
       `--loaddtd`, `--insert`, `--nodefdtd`;
     - schemas and XPath: `--relaxng`, `--schema`, `--schematron`, `--xpath`, `--xpath0`,
       `--pattern`;
     - XInclude, HTML and catalogs: `--xinclude`, `--html`, `--xmlout`, `--catalogs`, `--path`,
       `--load-trace`;
     - other trees or outputs: `--recover`, `--noblanks`, `--format`, `--nsclean`, `--c14n`,
       `--c14n11`,
       `--exc-c14n`, `--encode`, `--pretty`, `--compress`, `--oldxml10`, `--noenc`, `--copy`,
       `--debug`, `--shell`, `--walker`, `--sax`, `--sax1`, `--auto`, `--maxmem`,
       `--max-ampl`, `--strict-namespace`.

     `--format` is refused with `--noblanks`. xmllint's `--format` also turns on
     `XML_PARSE_NOBLANKS`, which drops blank text by a heuristic over the input: the character
     after the text, CDATA sections, the DTD's element declarations and `xml:space`. The model
     keeps none of those. Decisions 0023 and 0024 refuse `NOBLANKS` for the same reason. Indenting
     without dropping blanks would give output xmllint never writes. `--c14n` (Canonical XML) is
     not decision 0013's canonical form, so it is refused rather than approximated. A later record
     may add either.
   - *pruvo's own:* `--budget DEPTH,COUNT,SIZE` sets the expansion budget explicitly, as
     `pruvoReadMemoryBudget` does for C callers. It goes through the same gate.
   - *Unknown options* print the usage and exit with status 1, as xmllint's do.
4. **The output is `xmllint --noent --nocdata --dropdtd`'s, byte for byte.**
   - For an accepted document, `pruvo-xmllint` writes what libxml2 2.15.4's xmllint writes, with
     `--noent --nocdata --dropdtd` (and `--dtdattr` when given), for the same input. Without
     `--nocdata`, xmllint keeps CDATA sections, which the model does not. That is
     the XML declaration as libxml2 writes it, then the comments, PIs and document element with
     libxml2's escaping, empty-element form and namespace declarations.
   - The output's encoding is the one xmllint chooses for that document, which is within v1's
     UTF-8 and UTF-16.
   - **Where the output cannot be xmllint's.** Two kinds of document are excepted from the
     byte-for-byte promise, because what xmllint writes depends on something `pruvo-xmllint`
     does not have:
     - A PI with white space after its target and no data. xmllint writes `<?x ?>`; the model,
       like the Infoset, does not tell it from `<?x?>`, which both write as `<?x?>`.
     - With `--dtdattr`, a document that refers to an external DTD or declares an external
       parameter entity. xmllint's `--dtdattr` loads them and adds the attributes they default;
       `pruvo-xmllint` loads nothing but the input, so its output has only the attributes the
       internal subset defaults. It is not refused: the output is the document as the verified
       parser reads it.
     Where libxml2 itself disagrees with the W3C suite's expected output (ledgers 0035 and
     0039), `pruvo-xmllint` writes what the spec says, not what libxml2 writes.
   - The check is the test of item 6, not a reading of libxml2's source. Where the two disagree,
     the test decides.
5. **Errors and exit status.**
   - A rejected file prints one line to standard error: `FILE: parser error : pruvo: RULE-ID`,
     with the spec's rule ID (`Rule::id()`). The rule is how the user finds the reason, the
     same rule decision 0023 reports.
   - No line number or quoted line is printed, because the model has none (context fact 3). A
     made-up `:1:` would mislead.
   - A resource limit prints the limit's name, and a size refusal the gate's message.
   - A file that cannot be read prints `I/O error : failed to load "FILE": ` and the system's
     message.
   - The exit status is xmllint's: 0 when every file is accepted and written; 4 for a file not
     well-formed, over a limit or unreadable; 6 when output cannot be written; 1 for a bad
     invocation or a refused option. With `--stream`, a file not well-formed or over a limit
     gives 1, as xmllint's reader does, and an unreadable one still 4. With several files, it
     is the status of the last file that failed.
6. **How the serializer is checked.**
   - **Against libxml2.** A test runs the pinned xmllint (`scripts/fetch-libxml2.sh` keeps the
     `xmllint` it builds) and `pruvo-xmllint` over every W3C suite document that both accept,
     with and without `--dtdattr`. It compares their output byte for byte. As in
     the ABI tests, any allowance is listed in the test with its reason, and the test skips
     where libxml2 is not built. With `--dtdattr` it compares only documents that refer to no
     external DTD and declare no external parameter entity: xmllint's `--dtdattr` loads both,
     and `pruvo-xmllint` loads nothing but the input.
   - **Against the parser itself.** For every accepted document, the output parsed again by
     `parse` gives the same tree as the document written (`tree::build`, which holds the XML
     declaration's values, the comments and PIs around the document element and every node of
     it), up to what writing cannot keep:
     - an XML declaration is always written, so a document without one comes back with one,
       and with `standalone` left out;
     - without `--dtdattr`, defaulted attributes are not written, and the expected tree is
       built without them; with it, they are written, and come back as specified ones.
     The output can be longer than the input (character references for non-ASCII text when no
     encoding is declared, expanded entities), so the promise holds for an output within
     decision 0022's input limit; a longer one is refused, as `SizeError`, when read back.
     The tree is compared rather than decision 0013's canonical form, which leaves out comments
     and the XML declaration. A writer that drops a comment, or an attribute, fails the check.
     This runs over the W3C suite in the test above and as a fuzz target, `cli`, beside `capi`
     and `preload` in ClusterFuzzLite.
   - **Escaping.** Unit tests cover each character libxml2 escapes in text and in attribute
     values.
   - *Amended in PR 1, after review:* each allowance names its difference, which is undone on
     one side before the outputs are compared byte for byte, so any other difference still
     fails; and `formats/xml/cli/tests/xmllint-verdicts.txt` records, for each pass, what became of every
     suite document (compared, accepted by one tool, by neither, or not compared because it
     loads something), so a document that leaves the comparison is named.
7. **The preload route is documented, not replaced.** `formats/xml/ffi/README.md` says how to run the
   pinned xmllint with the preload, and what differs. It is the route for xmllint's own output
   on the options the preload accepts, for those with libxml2 2.15.4.
8. **In what order.**
   - PR 1: the crate, the gate, options, errors and exit status, the serializer, the comparison
     test and the round-trip check, with the README's "try it" section, the layout table and
     `ELI5.md`.
   - PR 2: the `cli` fuzz target in ClusterFuzzLite. (`formats/xml/ffi/README.md`'s account of the
     preload route, item 7, moved into PR 1.)

## Alternatives considered

- **Only the preload route.** It gives xmllint's own output for free, but it needs libxml2
  2.15.4 as a shared library, our preload and Linux. That is not one command for most people.
  It stays documented (item 7).
- **Build xmllint's source against `libpruvo_xml_ffi`.** xmllint calls far more of libxml2 than
  decision 0023's subset: the reader, XPath, the save module and the shell. It is the drop-in
  libxml2 decision 0024 ruled out.
- **Serialize from the model directly**, not from `tree::build`'s tree. That would repeat, in a
  second place, the mapping that tree already makes: which namespace declarations libxml2
  keeps, which `xmlNs` a name refers to, and where defaulted attributes go.
- **A command line of pruvo's own design** (JSON verdicts, rule descriptions, canonical form
  output). It is useful, but it is not what plan §7 asks for, and people trying the parser
  already know xmllint. `--budget` is the one extension, and others can follow under their own
  names.
- **Fake a line number** (`FILE:1:`), as the preload does where libxml2's formatter needs one.
  Tools that parse xmllint's messages would get a wrong position. A missing one is honest.

## Consequences

- A new workspace crate `formats/xml/cli/`, outside the proofs. `AGENTS.md`'s layout table and the root
  `ELI5.md` describe it when it lands, and `scripts/check-parser.sh` does not cover it.
- `scripts/fetch-libxml2.sh` also keeps the `xmllint` it builds, for item 6's test. That changes
  the script, not the pin.
- A third fuzz target, `cli`, joins ClusterFuzzLite's runs.
- `README.md` gains a "try it" section with the install command and an example.
- `pruvo-xmllint`'s output is a second serialization of the model, beside decision 0013's
  canonical form. The two have different jobs: the canonical form compares outcomes, and this
  one is for people and tools that read xmllint's output.
