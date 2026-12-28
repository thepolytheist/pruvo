# 0002: Data model

- **Status:** Accepted on merge
- **Date:** 2026-11-28
- **Plan step:** Phase 1, step 1 (plan §4)

## Context

The spec needs a result type: what a successful parse produces, and what an unsuccessful
one reports. The plan asks for "a minimal Infoset: document, element (expanded name,
ordered attributes, children), text (after normalization), PI, comment, namespace
bindings", written as Verus spec types with no implementation concerns, and a result type
`Ok(tree) | NotWellFormed(rule_id) | ResourceLimit(kind)`.

The basis is the XML Information Set (Second Edition), pinned in `PINS.md`. The model is in
`formats/xml/spec/src/model.rs`; proofs about it are in `formats/xml/spec/src/interp/model.rs`.

## Decision

| Type | Models | Notes |
|---|---|---|
| `Document` | Infoset §2.1, XML 1.0 [1] | `xml_declaration`, `misc_before_root`, `root`, `misc_after_root`. Exactly one root element, by construction. See choice 7 for how the [22] `prolog` maps onto these fields. |
| `XmlDeclaration` | XML 1.0 [23] `XMLDecl`; Infoset [version], [standalone] | `version` and `encoding` as written, constrained to [26] and [81] by `inv_xml_declaration`; `standalone: Option<bool>` |
| `Element` | Infoset §2.2 | `name`, `attributes`, `namespace_attributes`, `in_scope_namespaces`, `children` |
| `Name` | [namespace name], [local name], [prefix] | Shared by elements and attributes |
| `Attribute` | Infoset §2.3 | normalized `value`, `specified` |
| `NamespaceBinding` | Infoset §2.11 | `prefix: None` is the default namespace |
| `Node` | children of an element | `Element`, `Text`, `Misc` |
| `Misc` | Infoset §2.4, §2.7 | processing instruction (`target`, `data`) or comment |
| `Outcome` | plan §4 step 4 | `Accepted(Document)`, `NotWellFormed(Rule)`, `Unsupported(Rule)` (no verdict, [decision 0031](0031-unsupported-outcome.md)), `ResourceLimit(Limit)` |
| `Limit` | plan §6.1 | entity expansion depth, total size, count |

Design choices:

1. **Illegal shapes are unrepresentable where that is cheap.** A document has one root
   element because the type has one `root` field, not because a predicate says so. Text
   cannot appear outside the root because `prolog` and `epilog` hold `Misc`, not `Node`.
2. **The remaining shape rules are invariants** (`inv_node`, `inv_children`,
   `inv_document`): text nodes are non-empty, and no two text nodes are adjacent, so a text
   node is a maximal run of character data. These are what make two models of the same
   document *equal*, which differential testing against canonical output depends on.
3. **Text is merged.** Character references, entity references and CDATA sections all
   disappear into the surrounding text, as in the Infoset. No CDATA or entity-boundary
   information is kept.
4. **The model is not lexical, except for the XML declaration.** It does not say that names
   are `NCName`s, that text holds only `Char`s, or that attributes are unique. Those are
   grammar and constraint rules, each with its own rule ID, and a later theorem will state
   that every accepted document's model satisfies them. The XML declaration is different:
   its version and encoding name mean nothing except as [26] `VersionNum` and [81]
   `EncName`. So `inv_xml_declaration` requires them to match those productions, using the
   production spec functions themselves, so the grammar is not written out twice.
   (Verus has no refinement types for spec structs, and spelling `EncName` as a type would
   need an enum of every allowed letter, so an invariant does the job.)
5. **Attribute order is kept** (document order) although Infoset attributes are unordered,
   so output is deterministic. Comparing infosets must ignore it; that belongs to the
   canonical form (plan §4 step 7).
6. **Namespace declarations are kept apart** from other attributes, as in the Infoset
   ([namespace attributes]), and every element carries its full in-scope bindings,
   including the implicit `xml` prefix.
7. **The [22] `prolog` is split, following the Infoset.** `prolog ::= XMLDecl? Misc*
   (doctypedecl Misc*)?` is not one field. The `XMLDecl` becomes `xml_declaration`, as the
   Infoset turns it into document properties rather than children. The `doctypedecl` is
   omitted (see below), so the two `Misc*` runs merge into `misc_before_root`. The trailing
   `Misc*` of [1] is `misc_after_root`. Whitespace between them is dropped, as in the
   Infoset.

## Left out, and why

| Infoset property | Reason |
|---|---|
| §2.5 Unexpanded entity reference items | A v1 processor expands every internal entity; external ones are rejected |
| §2.8 Document type declaration item, §2.9 unparsed entities, §2.10 notations | Not needed for well-formedness or for the comparison output; revisit if the W3C suite's canonical output needs notations |
| Position of the document type declaration among the prolog's comments and PIs | Follows from omitting §2.8; the two `Misc*` runs of [22] are merged |
| [base URI], [character encoding scheme] | No external resources in v1; the declared encoding is kept in `XmlDeclaration` |
| [element content whitespace] | Only knowable with validation |
| [parent], [owner element], [references] | Derived from the tree; easy to compute, not part of a value-level model |
| [all declarations processed], [attribute type] | DTD-driven; revisit when the internal subset is specified (step 4) |

## Verus findings

- **Recursion through `Seq<Node>` works**, with termination checked automatically.
- **Write recursive predicates as structural (mutual) recursion, not as `forall` over
  children.** With a recursive call under a `forall`, Verus proves that good trees satisfy the
  predicate but cannot prove that a bad tree violates it, even with explicit hints. The
  structural version proves both.
- **Concrete examples need fuel**: `reveal_with_fuel(f, n)`, where `n` counts nested
  unfoldings across both mutually recursive functions. That is fine for small worked
  examples; real proofs about trees will use induction lemmas instead.
- **For reviewability, prove the readable form.** `lemma_inv_children_iff` proves that the
  recursive `inv_children` is equivalent to the plain statement "every child is
  well-shaped and no two adjacent children are text". A reviewer can check that statement
  against this record instead of reading the recursion.

## Evidence

- 36 verification conditions verify, with no `assume`, `admit` or `external_body`.
- Worked examples: a well-shaped document verifies as well-shaped; empty text, adjacent text
  and a bad node deep inside the tree are each proven ill-shaped.
- Worked examples for the XML declaration: `1.0` and `1.10` with `UTF-8` accepted; `2.0`,
  `1.`, `1.x`, encoding `8bit` and `UTF 8` rejected; a document carrying a bad declaration
  is not well-shaped.
- Mutation check: dropping the adjacency rule and allowing empty text are each caught by
  failed proofs. Making `inv_node` stop recursing is caught at compile time (the examples'
  fuel settings no longer apply). Five more mutations of the declaration checkers and
  invariants (accepting `1.`, accepting `:` as a digit, rejecting `-` in `EncName`, and
  dropping either half of the declaration invariant) are each caught.
