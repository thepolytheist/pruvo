# 0007: Internal parameter entities, PE Between Declarations and In DTD

- **Status:** Proposed: the design is for review; definitions, checkers and proofs follow
- **Date:** 2026-12-02
- **Plan step:** Phase 1, step 4 (plan §4); step 4 of [decision 0005](0005-entity-declared.md)

## Context

Decision 0005 left its step 4: WFC PE Between Declarations (§2.8) and WFC In DTD (§4.1). Both
are about parameter entities, which the spec so far does not read: a `DeclSep` reference
`%p;` in the internal subset is grammar only. Yet decision 0005 (step 2) already counts the
declarations after such a reference, "like a processor that reads internal parameter entities,
which v1 will do in step 4" (ledger 0008). Reading them is this step.

The W3C text involved:

- §2.8, production [28a] `DeclSep` and **WFC PE Between Declarations**: "The replacement text
  of a parameter entity reference in a DeclSep MUST match the production extSubsetDecl."
- §2.8, **WFC PEs in Internal Subset**: in the internal subset, parameter-entity references
  must not occur within markup declarations. It "does not apply to references that occur in
  external parameter entities or to the external subset"; an internal parameter entity's
  replacement text is neither.
- §3.4: conditional sections occur only in the external subset and external parameter
  entities.
- §4.1, production [69] `PEReference` and **WFC In DTD**: "Parameter-entity references MUST
  NOT appear outside the DTD." WFC Entity Declared: "The declaration of a parameter entity
  MUST precede any reference to it", and where it applies, only declarations "that do not
  occur within the external subset or a parameter entity" count. WFC No Recursion covers
  parameter entities too.
- §4.4.8, **Included as PE**: a parameter-entity reference included in the DTD is replaced by
  its replacement text "enlarged by the attachment of one leading and one following space".
- §5.1: a non-validating processor that does not read a parameter entity "MUST NOT process
  entity declarations or attribute-list declarations encountered after" the reference.

## Decisions (by the user, before this step)

1. **Read internal parameter entities**, as libxml2 and `expat -p` do: the declarations in
   the replacement text of a `DeclSep` reference count, in document order, and that text must
   satisfy PE Between Declarations. (expat's default, which stops processing declarations at
   the first reference, is the `CONFIG` of ledger 0008.)
2. **One budget.** Parameter-entity expansions count against the same depth, count and size
   limits as general entities (decision 0006), so T4a bounds the whole document with one
   budget, and the outcome type does not change.

## Proposed encoding

**The DTD as read.** `dtd_read(x, f, y)`: the internal subset `x` read with its `DeclSep`
references to internal parameter entities included at most `f` deep gives the declarations
`y`. Written as a traced grammar (decision 0006): [28b] `intSubset` whose `DeclSep` leaf
emits, for `%p;`, `" " + t + " "` where `t` is the replacement text of `p` read the same way
(§4.4.8), and every other piece emits itself, except as §5.1 says below. The union over `f`
is the DTD as read, as for `exp_at`. It takes one more parameter, whether the document is
`standalone='yes'`, for the §5.1 cutoff.

- **Which declaration of `p`**: the first declaration of `p` in the DTD as read *before* the
  reference (§4.1: declared before referenced; §4.2: the first is binding). A parameter entity
  declared inside another's replacement text counts (libxml2 and `expat -p` agree).
- **A reference that is not read**: to an external parameter entity (v1 reads none), or to an
  undeclared one. Its text is empty. Per §5.1, the entity and attribute-list declarations
  after it are not processed, "since the entity may have contained overriding declarations",
  except with `standalone='yes'`, where they "MUST" be processed. The cutoff is part of the
  DTD as read: without `standalone='yes'`, an entity or attribute-list declaration after the
  first unread reference emits nothing, so nothing that reads the DTD as read (binding,
  replacement texts, the expansion) sees it. Where Entity Declared
  applies (`standalone='yes'`), an undeclared parameter entity referenced in the internal
  subset itself is `WFC-ENTITY-DECLARED`; a reference inside a parameter entity's replacement
  text is exempt (§4.1: "an entity reference that does not occur within the external subset
  or a parameter entity"), and elsewhere §4.1 makes it a validity constraint.

**PE Between Declarations** (new rule `WFC-PE-BETWEEN-DECLARATIONS`): the replacement text of
every parameter entity included in a `DeclSep` matches [28b] `intSubset` with WFC PEs in
Internal Subset, that is `wfc_pes_in_internal_subset` (`dtd.rs`): `extSubsetDecl` without conditional sections
(§3.4) and without references inside markup declarations (§2.8). Split declarations are
rejected by the space of §4.4.8.

**No Recursion** for parameter entities: no included parameter entity reaches itself through
`DeclSep` references in replacement texts (`WFC-NO-RECURSION`, as for general entities).

**In DTD**: [69] `PEReference` occurs only in the productions of the DTD, and in content `%`
is character data, so a `PEReference` outside the DTD is never recognized. In DTD therefore
holds of every document the grammar accepts. It is stated as a lemma (`lemma_in_dtd`), not as
a predicate that can fail; no rule ID is needed, since no rejection names it.

**The entities, over the DTD as read.** The definitions that bind and expand entities
(`ge_binds`, `rt_of`, the replacement texts) take the DTD as read in place of the internal
subset `x`, so a general entity declared in a parameter entity binds and expands. Legal
Character in entity values does not depend on the §5.1 cutoff: it keeps checking every entity
value in `x` itself, processed or not (ledger 0011), and also checks every declaration in the
replacement text of each included parameter entity. A declaration the cutoff omits is still
checked; it only provides no binding. Entity Declared keeps its own input: `declared_names(x)` stays over the
internal subset itself, whose own declarations are exactly those "that do not occur within the
external subset or a parameter entity" (§4.1), so a declaration found only inside a parameter
entity does not count for it. It applies only to `standalone='yes'` documents once the subset
has a parameter-entity reference (`prolog_exempt`).

**The budget.** Each included parameter-entity reference is one expansion one level deeper
than the reference that includes it, and copies its replacement text: the measures of the DTD
combine with those of the document element in `doc_measures` (deepest depth, summed counts
and sizes). The T4a statement does not change: its bound is on the document element's
expansion and on every measure, now including the DTD's.

## What the reference parsers do (libxml2 2.15.4 `--noent`, expat `-p`)

| Input (internal subset, element) | libxml2 | expat `-p` | Proposed |
|---|---|---|---|
| `<!ENTITY % p '<!ENTITY e "x">'> %p;`, `<d>&e;</d>` | accept | accept | accept |
| `<!ENTITY % p 'junk'> %p;` | reject | reject | reject (PE Between Declarations) |
| `<!ENTITY % p 'junk'>` (not referenced) | accept | accept | accept |
| `<!ENTITY % p '<!ENTITY e '> %p; "x">` | reject | reject | reject (split declaration) |
| `<!ENTITY % q '<!ENTITY e "x">'><!ENTITY % p '&#37;q;'> %p;`, `&e;` | accept | accept | accept |
| `<!ENTITY % p '&#37;p;'> %p;` | reject | reject | reject (No Recursion) |
| `<!ENTITY % p '<![INCLUDE[<!ENTITY e "x">]]>'> %p;` | reject | reject | reject (§3.4) |
| `%p; <!ENTITY % p '...'>` (referenced before declared) | accept (error message) | accept | accept: not read; later entity declarations not processed |
| `standalone='yes'`, `%u;` undeclared | reject | reject | reject (Entity Declared) |
| `<!ENTITY % p '<!ENTITY e "x">'> %p; <!ENTITY e '<b/>'>`, `&e;` | `x` | accept | `x` (first binding) |
| `standalone='yes'`, `e` declared only inside `%p;`, `&e;` | accept | reject | reject (§4.1: declaration in a parameter entity) |
| `%u; <!ENTITY e '<b>'>`, `&e;` | reject (reads `e`) | accept | accept (§5.1: `e` not processed; reference stays) |
| external `%x;` then `<!ENTITY e '<b>'>`, `&e;` | reject (reads `e`) | error (fetch) | accept (§5.1) |
| `<!ENTITY % p '<!ENTITY e "&#37;q;">'> %p;` | reject | accept | reject (PEs in Internal Subset) |
| `<!ENTITY % p '<!ENTITY e "&#38;#0;">'> %p;` | reject | reject | reject (Legal Character) |
| parameter entity declared inside another's replacement text, then referenced | accept | accept | accept |
| `<!ENTITY % b '&#37;a;&#37;a;'>` doubling chains | accept | accept | accept within budget, else `ResourceLimit` |

The rows where a parser differs from the W3C text become ledger entries when the harness covers
them: libxml2 on `standalone='yes'` with a declaration inside a parameter entity, and on
declarations after an unread reference (§5.1); expat on a reference inside an entity value
inside a replacement text.

## The PRs

1. This record, for review.
2. New items: parameter-entity replacement text, `dtd_read`, PE Between Declarations, No
   Recursion for parameter entities, the rule ID, `lemma_in_dtd`, with checkers and proofs.
3. A spec change with its ledger entry: the entity definitions over the DTD as read (§5.1
   included), the parameter-entity constraints in `spec_expansion_result`, the DTD's measures
   in `doc_measures`; T4a's proof updated, its statement unchanged.
4. Tests and the harness, with the ledger entries for the reference parsers.

## Follow-up: the reading is a stateful relation, not a traced grammar

The encoding above calls the DTD as read a traced grammar. It cannot be one: which declaration
a `%p;` uses depends on what was read before it, and a nested reference can trip the §5.1
cutoff for everything after it. A traced grammar's leaves see only their own text. So the
reading is a relation over the items of the text, carried left to right with a state, and
PE Between Declarations and No Recursion are the two ways it fails (decided with the user
before PR 2).

**The items.** A text is read as a sequence of items, each a markup declaration without
parameter-entity references inside it (`markupdecl_without_pe`, WFC PEs in Internal Subset),
an `S`, or a [69] `PEReference`: the items of `wfc_pes_in_internal_subset` (`dtd.rs`), which
keeps references between declarations and excludes them inside one. (`int_subset_without_pe`
in `entities.rs` is the reverse: no reference between declarations, but a reference inside an
entity value, as in `<!ENTITY e "%q;">`, still matches it; it is not the grammar here.)

**The state.** The text read so far `pre` (the declarations as read, in order), the cutoff
flag `cut` (an unread reference has been seen in a document that is not `standalone='yes'`),
and the stack of parameter entities being included.

**One item**, read in state `(pre, cut, stack)`:

- a markup declaration emits itself, or nothing if `cut` holds and it is an entity or
  attribute-list declaration (§5.1);
- an `S` emits itself;
- `%p;` where `p`'s binding declaration in `pre` (the first declaration of `p` there, §4.2)
  is internal with replacement text `r`:
  - if `p` is on the stack, the reading fails with `WFC-NO-RECURSION`;
  - else if `r` is not in `wfc_pes_in_internal_subset`, it fails with
    `WFC-PE-BETWEEN-DECLARATIONS`;
  - else `r` is read in state `(pre + " ", cut, stack + [p])`, and the item emits `" "`, what
    `r` emitted, and `" "` (§4.4.8), and leaves the state `(pre + that output, c, stack)`:
    the cutoff flag `c` that `r`'s reading ends with, and the incoming stack (`p` is on the
    stack only while `r` is read, so two references to `p` in a row are not recursion, and a
    reference to an enclosing entity from inside `r` is);
- any other `%p;` (undeclared before this point, or external) emits nothing and sets the
  cutoff unless the document is `standalone='yes'`.

A text's reading is its items' readings in order, each in the state the previous one leaves;
the first failure is the text's failure. The reading of the internal subset starts in state
`("", false, [])`. The relation takes a fuel bound on nesting depth, as `exp_at` does; since
the stack holds distinct declared names, a fuel larger than the number of parameter-entity
declarations read is never exhausted, and the outcome is the one at any such fuel.

**For the checker**, the items of a text in `wfc_pes_in_internal_subset` are unique (each markup
declaration ends at its own `>`, and the reading of `S` does not depend on how it is split),
so the relation is a function of the text and the state. PR 2 proves that and checks the
reading with an executable reader.

## Follow-up: the definitions (PR 2a)

`formats/xml/spec/src/params.rs` states the reading, for review before its checker (as decision 0006's
first PR did): `read_item` and `read_text` (mutually recursive, with fuel), `dtd_read` (the
outcome at the least fuel not exhausted), the binding `pe_binds` / `pe_rt_of`, and the new
rule `WFC-PE-BETWEEN-DECLARATIONS` (`Rule::WfcPeBetweenDeclarations`). No existing definition
changes. Two choices make the reading a function: a text splits at its shortest item whose
remainder is still `wfc_pes_in_internal_subset` (`first_item`), and the replacement text of
a binding declaration is chosen (`pe_rt`); PR 2b's checker proves both unique on the texts
it reads. The reading also names `WFC-ENTITY-DECLARED` for an undeclared reference in the
internal subset itself of a `standalone='yes'` document that the internal subset itself does
not declare before it (`own`: declarations inside parameter entities do not count, §2.9). In
DTD, the entity definitions over the DTD as read, and the budget follow as planned.

## Follow-up: the binding declaration is a position (ledger 0014)

`pe_binds` now takes the `PEDecl` named `n` at the least position of the declarations read so
far (`pe_decl_at`, `pe_first`), as §4.2's "first declaration encountered" says, instead of the
first one along a parse. The replacement text there is unique, so `pe_rt` is checkable without
a proof that the internal subset parses one way only.

PR 2b's first part checks it: `interp::params::pe_lookup` finds the least position by a table
of where whole declarations end, reads the `PEDef` there at positions fixed by the
declaration's start (`lemma_pdd_positions_unique`), and proves its result equal to
`pe_binds` and `pe_rt_of`, so `pe_rt` names the one replacement text.

PR 2b's second part checks the split of a text into items: `interp::params::suf_table`
computes, from the end, which suffixes of the text are `wfc_pes_in_internal_subset`, and
`first_item_at` returns the shortest item from a position whose rest is one of them, proven
equal to `first_item`. One table serves every remainder the reader visits.

PR 2b's third part checks the reading itself. `interp::params::read_text_x` and
`read_item_x` are proven equal to `read_text` and `read_item` at a given fuel. More fuel never
changes a reading that did not run out (`lemma_mono_text`), so the reading at any fuel that
does not run out is `dtd_read` (`lemma_dtd_read_at`). `dtd_read_x` reads with fuel `x.len()`.
That a fuel of `x.len()` never runs out, the bound this record states above, was proven later
(the follow-up on the bound, below). Since then `dtd_read_x` equals `dtd_read`. The reader has no expansion budget yet: the budget for parameter
entities comes with PR 3.

`lemma_in_dtd` (`interp::params`) completes PR 2's list. It proves that no [67] `Reference` is a
[69] `PEReference`, the only fact In DTD rests on, since [43] `content` and [10] `AttValue`
recognize only `Reference`.

## Follow-up: the bound on the reading's fuel

`dtd_read_x` reads with fuel `x.len()`. That this never runs out is proven in three steps (the
first two in one PR):

1. **Every [29] `markupdecl` ends at one place, whatever follows it**
   (`interp::unique::lemma_markupdecl_det`). The proof goes production by production. An
   element type declaration has no `>` but its last character. A comment has no `--` and a
   PI no `?>` before its end. Attribute-list, entity and notation declarations are built from
   combinator lemmas (`det2`: `cat`, `alt`, `opt`, `star`, runs of a character class,
   delimited literals).
2. **In a run of declarations and white space, the declarations' boundaries are the same
   however it is split** (`interp::unique::lemma_aligned`). White space can split into
   different `S` items without moving them. So the binding declaration that `pe_first` finds
   is one of the items the reader emitted.
3. **The count.** Each binding declaration the reading sees is an item of `x`, or an item of
   the replacement text of one it saw earlier, which is shorter. An internal parameter-entity
   declaration is at least 16 characters (`<!ENTITY % a ''>`). So there are at most
   `x.len() / 16` of them, fewer than `x.len()` when `x` is not empty (an empty `x` has no
   references). Fuel runs out only at a reference to an internal parameter entity with
   `x.len()` of them already on the inclusion stack. They are distinct, since No Recursion
   stops a repeat before it is pushed. That needs `x.len()` distinct declarations, more than
   there are. Fuel is checked before No Recursion, so the bound must be strict, and it is.

Step 3 is `interp::fuel::lemma_dtd_read_fuel`. `fam(x)` collects the internal
parameter-entity declarations among the items of `x` and, recursively, among the items of
their replacement texts. It has at most `x.len() / 16` members (`lemma_fam_card`:
`lemma_ipd_len` shows a declaration is at least 16 characters longer than its replacement
text). The reading keeps three invariants (`lemma_text_fuel`, `lemma_item_fuel`):
- its output is atoms whose internal declarations are in `fam(x)` (`good`);
- each parameter entity on the stack is declared by a distinct member of `fam(x)`
  (`stack_ok`), so the stack is no longer than `fam(x)` (`lemma_stack_card`);
- the fuel and the stack together exceed `fam(x)`.

The binding declaration of an included entity is an atom of the output (`lemma_binding_in`,
using step 2), so it is in `fam(x)`, and the family of its replacement text is inside
`fam(x)` (`lemma_fam_closed`). Fuel would run out only with an empty fuel, which needs a stack
longer than `fam(x)`: impossible. `dtd_read_x` now proves `rx_view(r) == dtd_read(sa, x)`
and never returns `Fuel`.


## Follow-up: PR 3 in two parts (ledger 0015)

PR 3 is split:

- **PR 3a** (ledger 0015): the entity definitions over the DTD as read. `doc_split(s, x, i, j)`
  carries in `x` the DTD as read, `params::dtd_text(s, x0)`, from the internal subset `x0` of
  the split `doc_split_raw(s, x0, i, j)`; `doc_standalone(s)` is the §5.1 flag. The reading's
  failures enter `spec_expansion_result` right after [1] `document` (`dtd_fails`, in the order
  Entity Declared, No Recursion, PE Between Declarations). Legal Character checks both the
  internal subset and the DTD as read; Entity Declared keeps the subset's own declarations
  and replacement texts (§4.1: references and declarations outside parameter entities). A
  subset that breaks PEs in Internal Subset is not read and stands for itself. The document-level Parsed Entity, No
  External Entity References and No < in Attribute Values bind names in `dtd_text(s, x)`. The
  checkers run `dtd_read_x` on each candidate subset (`interp::entities::dtd_text_of`). T4a's
  proof is updated; its statement is unchanged.
- **PR 3b**: parameter-entity inclusions count against the budget, with a reader that stops
  at the budget, and T4a's proof updated again.
  [Decision 0008](0008-budgeted-dtd-reading.md) gives its design: the budget applies while the
  DTD is read, which amends T4a part 2.

## Follow-up: the harness and the reference parsers (PR 4)

`formats/xml/oracle/spike/pe_diff.py` compares the verified checkers (`formats/xml/oracle/examples/pe_check.rs`:
[1] document, PEs in Internal Subset, the step-1 and step-2 rules, `check_expansion` with
`DEFAULT_BUDGET`) with libxml2 and expat `-p` on 2,322 documents built from this record's
table. The four kinds of disagreement are ledger entries:

- [0017](../ledger/0017.md), IMPL-BUG:libxml2: it processes declarations after an unread
  reference (§5.1).
- [0018](../ledger/0018.md), IMPL-BUG:libxml2: with `standalone='yes'`, it accepts an entity
  declared only inside a parameter entity.
- [0019](../ledger/0019.md), STD-AMBIGUITY: a parameter-entity reference inside an entity
  value in a replacement text. The spec rejects it; both parsers accept it.
- [0020](../ledger/0020.md), STD-AMBIGUITY: with `standalone='yes'`, a binding declaration
  from a parameter entity and another outside it. The spec and libxml2 accept; expat rejects.

The table above said libxml2 rejects the row of 0019. That was with `--noent`, which turns an
undeclared parameter entity into a non-fatal error; the harness runs libxml2 without it, like
the other harnesses. With `-p`, expat tries to load external entities, so documents with one
are compared with libxml2 only. Apart from the disagreements recorded in ledger entries 0017 to
0020, every document agrees with both parsers.

## Note: Entity Declared does not cover parameter entities (ledger 0063)

The context above quotes "The declaration of a parameter entity MUST precede any reference to it" as
part of WFC Entity Declared. In the Fifth Edition it is part of the validity constraint of that name
only, and [69] `PEReference` carries no WFC Entity Declared. Rejecting an undeclared parameter
entity in a `standalone='yes'` document was therefore a spec bug,
[ledger 0063](../ledger/0063.md), and the parts of this record that call for it no longer hold.

## Note: the rule an included replacement text breaks (ledger 0066)

This record reports every included replacement text that is not `wfc_pes_in_internal_subset` as PE
Between Declarations. Since [ledger 0066](../ledger/0066.md), a text that matches [28b]
`intSubset`, and so fails only for a reference within an entity value, is reported as
`WFC-PES-IN-INTERNAL-SUBSET` (`params::pe_text_rule`). The verdicts are the same.
