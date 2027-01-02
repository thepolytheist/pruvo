<!-- eli5:generated commit=c96b8e7 -->
# The spec (`pruvo-xml-spec`)

This is the XML 1.0 standard rewritten as precise definitions a computer can check: the single source of truth that every other part of Pruvo's XML work is measured against.

## Where it fits

- Up one level: [project overview](../../../../ELI5.md).
- The checkers in [`interp/`](interp/ELI5.md) compute what these definitions say, and are
  proven to agree with them. The split is deliberate: a change that touches only `interp/`
  cannot change what the spec says, so reviewers can concentrate on the files here.
- The [`oracle`](../../oracle/ELI5.md) runs the checkers, never these definitions directly.
  The definitions are "spec functions", which describe answers but don't run.
- The parser (`formats/xml/parser/`) is proven to give these definitions' answer too.
- `formats/xml/spec/tests/` holds example-based tests that call the checkers (for instance
  `tests/tree.rs`). [`formats/xml/docs/traceability.md`](../../docs/traceability.md) maps each W3C
  production and constraint to the definition here that encodes it.

## What's inside

Most files are named after a section of the XML standard and hold one definition per
numbered production, such as `p_element` for production [39]:

- **Building blocks:** `grammar.rs` (now in [`core/`](../../../../core/src/grammar.rs), shared with
  later formats) and `traced.rs` (below), `chars.rs` and `names.rs` (the
  allowed characters and names), `namespaces.rs` (the names of the Namespaces standard: a
  name without a colon, and a name split into prefix and local part; and its four rules about
  which prefixes are declared where, checked over the document tree; which names must be
  qualified names or have no colon; and how the tree's
  elements become the final result's elements, with their names resolved to namespaces), and `nsnames.rs` (the DTD's
  declarations again, with their names as parameters, so the same grammar can require qualified
  names in one place and names without a colon in another), and `rules.rs`, the stable list of
  rule IDs. Every rejection names exactly one rule ID.
- **Input:** `encoding.rs` turns a document's bytes into characters (decision 0014): which
  encoding the first bytes name (a byte order mark, or the start of `<?` in UTF-16 without one),
  UTF-8 decoding (now in [`core/`](../../../../core/src/utf8.rs)) and UTF-16 decoding, the encoding the XML declaration names, and the three rules of
  `bytes_chars`: an encoding v1 does not read, a declaration that disagrees with the bytes (or is
  missing where UTF-16 without a byte order mark needs one), and bytes that do not decode in the
  detected encoding. It also holds the
  encoding declaration's grammar. `outcome.rs` starts from bytes with `spec_bytes_result`.
- **Syntax:** `document.rs`, `prolog.rs`, `dtd.rs`, `element.rs`, and the files for each kind of
  declaration and markup (`attlist.rs`, `entity_decl.rs`, `comment.rs`, `pi.rs`, `cdata.rs`, ...).
- **Meaning:** `entities.rs` (rules about entity references), `params.rs` (how the DTD inside
  the document is read, including parameter entities), `expansion.rs` (what references expand
  to, and the resource budget), `normalize.rs` and `defaults.rs` (attribute values and
  defaults), `tree.rs` (the document tree, and two rules about what entities bring into it: references it cannot read, and end tags that do not match in replacement texts), `docmodel.rs` (the whole document as the final result: the
  XML declaration's values, the comments and processing instructions around the root element,
  and the root element), `model.rs` (the final result types), and `outcome.rs` (`spec_document_result`: every rule in
  order, then the document, the spec's answer for a whole document).
- **Output:** `canonical.rs` (`canonical`: an accepted document written out in James Clark's
  canonical form, the form of the W3C suite's output files, so that trees from different parsers
  can be compared as text; decision 0013).
- `interp/`: the checkers and proofs.

## `grammar.rs` and `traced.rs`

These two files are the notation everything else is written in. `grammar.rs` gives the W3C
grammar notation as combinators: `lit`, `class`, `cat`, `alt`, `minus`, `opt`, `star` and
`plus`. So production [39] reads almost symbol for symbol like the standard.

`traced.rs` lifts the same combinators so that a match also produces a *trace*: a list of
the things its pieces emit. Pruvo uses traces whenever it needs more than yes or no:

- the entity references in a piece of text;
- the text after expansion;
- the nodes of the document tree.

## Gotchas

- **Recursive grammar rules are written by nesting depth.** An element can contain
  elements, so rules like it are defined in layers: `element_at(d)` is elements at most `d`
  levels deep, and `p_element` takes all depths (decision 0004).
- **"The DTD as read" is not the DTD as written.** Parameter entities can add declarations
  while the internal subset is read (`params.rs`). Most later rules look up declarations in
  the result (`dtd_text`, `dtd_roots`), not in the raw text.
- **Change discipline.** An existing definition changes only with a ledger entry explaining
  why, never to make a proof pass. The full rules are in [`AGENTS.md`](../../../../AGENTS.md).
- **Two entry points.** `outcome::spec_bytes_result` is the result for a document given as
  bytes; `outcome::spec_document_result` is the same for characters already decoded. Both give
  a `model::Outcome`: the document, the first broken rule, a resource limit, or `Unsupported`
  when v1 met something it does not read, which is no verdict (decision 0031). Their checkers are
  `interp::outcome::bytes_result` and `document_result`.
