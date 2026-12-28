# 0018: The verified parser's architecture and proof strategy

- **Status:** Accepted (#144; accepted 2026-12-11). Its open questions and the open problem of
  Bind's bound stay open, to be settled in the steps that need them. Bind's bound: proposed in
  [decision 0019](0019-bind-work.md).
- **Date:** 2026-12-10
- **Plan step:** Phase 3 (plan §6.1 and §6.3): how the parser is built and proven, before any
  parser code. Decision 0017 fixed what is proven (the `parse` contract); this record fixes how.

## Context

Decision 0017 froze the entry point,
`parse(x: &[u8], b: Budget) -> (OutcomeX, Ghost<nat>)` with `ensures parse_contract(...)`: the
outcome is exactly the spec's (`outcome_ok` against `spec_bytes_result`, T5 to T7), with the same
rule on a rejection, and the ghost step count is within `work_bound` (T4b, about
`N log N` in the input, the budget and the output's size).

Three facts about the spec shape the parser:

1. **The spec's outcome is a fixed sequence of whole-document checks.** `spec_bytes_result`
   decodes (`bytes_chars`), then `spec_document_result` normalizes line ends and checks, in
   order: the grammar ([1]), the internal subset's rules, Element Type Match, Unique Att Spec,
   the four entity WFCs, expansion and its budget, Element Type Match in replacement texts, the
   two namespace name rules, unread entities, the tree's three limits, the namespace constraints,
   and only then builds the document. Exact T7 means the parser reports the *first* rule in this
   order that the document breaks, even when a later rule fails earlier in the input.
2. **The spec's checkers already follow this order, but have no cost bound.**
   `interp::outcome::bytes_result` is proven equal to the spec and is the template for the
   cascade. Its pieces are not written for speed. They recognize productions with the generic
   matcher of decisions 0003 and 0015, which is polynomial, and nothing states or proves their
   cost. After decision 0015, the W3C suite takes about 15 s and the slowest fuzzing seed
   (6 KB) about 2 s. That is fine for an oracle, and far from `N log N`.
3. **The proof tools for a fast recognizer exist.** `interp/unique.rs` has a determinism
   calculus over the grammar combinators: `det(l, f)` says that a match of `l` followed by
   something in `f` can end in only one place, with rules for `cat`, `alt`, `opt`, `star`, runs
   and literals. `interp/split.rs`, `build.rs` and `doctree.rs` use it to prove that a
   document's parts, events and tree are unique. These are proof functions, which a parser can
   call at no runtime cost.

## Decision

### 1. Stages

The parser works on the whole input in memory (`parse` receives `&[u8]`; nothing is streamed).
Each stage is a separate module of `formats/xml/parser/src/` with its own contract and cost bound:

| Stage | Input → output | Proven against |
|---|---|---|
| Decode | bytes → `Result<Vec<u32>, Rule>` | `encoding::bytes_chars` (decision 0014) |
| Normalize | characters → line ends normalized | `normalize::le_norm` |
| Recognize | text → a *skeleton* or `None` | `document::p_document` (both directions) |
| Bind | skeleton → the bindings of the DTD as read, without the budget (none when the reading fails) | the declarations bound in `params::dtd_text` (below) |
| Check A | skeleton + bindings → the first failing rule, if any | the subset's rules, Element Type Match, Unique Att Spec, the four entity WFCs |
| Read the DTD, expand | skeleton + budget → the DTD as read, then a rule, a limit or measures | `params::dtd_read_b` (decision 0008), `expansion::spec_expansion_result` |
| Check B | skeleton + DTD as read → the first failing rule, if any | `entities_element_type_match`, `ns_qnames`, `ns_ncnames`, `out_of_scope_unread` |
| Tree limits | skeleton + DTD + budget → a limit, if any | `tree_exceeds`, for depth, count and size in that order |
| Namespaces, build | skeleton + DTD → the first namespace constraint broken, or raw tree → document | `nsc_rule_of`, `tree::doc_tree`, `outcome::document_of` |
| Convert | document → `OutcomeX` | `interp::outcome::outcome_ok`, `interp::docmodel::doc_ok` |

**The DTD is read twice, in two different senses.** The four entity WFCs of Check A look names up
in `params::dtd_text`, the internal subset as read with its parameter entities included and
*without* the budget. That reading can be exponentially long: decision 0008's chain of `k`
parameter entities, each including the previous one twice, reads as `2^k` declarations. The
spec still reports these rules before any limit, so neither materializing that reading nor using
the budgeted one (which may stop at a limit first) is an option. Bind computes only what the WFCs
use: the *binding* of each name (its first declaration in the reading, §4.2) and whether the
reading fails, without expanding any text twice for nothing.

Reading each parameter entity once is not enough. Which parameter entities are declared grows
as the subset is read, and a reference to one not yet declared reads as nothing (§4.4.3, §5.1).
So a second inclusion of the same entity can read differently from the first. In

```xml
<?xml version="1.0" standalone="yes"?>
<!DOCTYPE r [ <!ENTITY % p "&#37;q;"> %p; <!ENTITY % q "<!ENTITY e SYSTEM 'x'>"> %p;
              <!ENTITY e "safe"> ]>
<r a="&e;"/>
```

the first `%p;` reads `%q;` as nothing, and the second reads it as the external declaration of
`e`. That makes it the first binding of `e`, so the spec reports No External Entity References
(found in review). What does stay true is narrower. Re-reading text whose parameter-entity
references all resolve as they did before binds nothing new, since every declaration it contains
already occurred earlier in the reading.

Nesting makes it harder. If `%p;` contains `%q;`, which was declared before the first `%p;`,
and `q` contains `%s;`, which was declared only between the two inclusions, then the second
`%p;` reaches a new binding through a reference, `%q;`, that resolved the same way both times
(also found in review). So Bind cannot skip a reference because it resolved before: it must
know whether anything *beneath* it resolves differently now. And it cannot simply re-walk
whatever still has an unresolved reference beneath it either. A reference that never resolves
would then be walked again at every inclusion above it, and the inclusions of a doubling chain
are exponentially many.

**What is open, and the plan for it (by the user, 2026-12-10).** The requirement is exact:
Bind computes the bindings and the outcome of `dtd_text` within the T4b bound. A polynomial
algorithm is known; an `N log N` one is not yet.

- **The polynomial algorithm.** A parameter entity, once declared, stays declared (§4.2: the
  first declaration binds). So the set of declared parameter entities only grows during the
  reading, and it changes at most `m` times, `m` being the number of parameter-entity
  declarations in the subset and the replacement texts. The reading's *state* is that set
  together with the §5.1 cutoff flag (`cut` in `params::read_item`), which also only goes one
  way, so the state changes at most `m + 1` times. Inside an entity, every reference resolves
  the same way as long as the state does not change. So re-including an entity in the same
  state as an earlier *successful* reading of it binds nothing new, declares nothing new, and
  succeeds again with the same cutoff flag. Bind caches, for each entity, the state of its last
  successful reading, and reads it again only in a new state. A failed reading is never reused:
  the first failure ends the whole reading. Two checks depend on more than the state, and Bind
  makes them on every reference, before it looks in the cache. One is Entity Declared for a
  reference at the top level of a standalone document (`pe_binds(own, …)`): the entity must be
  declared in the internal subset itself, not in a replacement text, so in
  `<!ENTITY % q '<!ENTITY &#37; p "<!--x-->"> &#37;p;'> %q;%p;` the nested `%p;` reads but the
  top-level one fails (found in review). The other is No Recursion against the entities being
  read (the stack). A cached success needs no recursion check beneath it: a reference beneath
  `p` to an entity on the stack would mean that entity reaches `p` and `p` reaches it, and
  references only gain resolutions as the state grows, so `p`'s own reading would have met the
  cycle and failed. Each entity is then read at most once per state, which gives at most
  `(m + 2) · S` steps, `S` being the size of the subset plus the replacement texts. Both examples
  above are handled: the second `%p;` comes in a new state, so it is read again, along with
  `q` beneath it.
- **First, try for `N log N`.** In step 5, look for a reading that re-reads only what depends on
  the newly declared names (as the examples show, through any depth of references that resolved
  before), with a proven `N log N` total.
- **If that fails, amend T4b (chosen fallback).** A decision record adds the term `(m + 2) · S`
  to `work_bound` (decision 0017) for the internal subset's parameter-entity structure, with the
  caching proof above. The rest of the bound stays `N log N`. The cost is that a hostile
  internal subset, with many parameter entities and forward references, can force quadratic
  work, and exact T7 means the budget cannot cut Bind short. Real DTDs do not have that shape.
  The parser's documentation will state the term.
- **A spec change only as the last resort.** Making undeclared parameter-entity references
  inside replacement texts a defined rejection would make Bind linear. But the spec would then
  reject documents that XML 1.0 and the reference parsers accept, and change proven code for
  what is only a cost problem. The user's rule is no spec changes except for bugs. This option
  stays recorded only in case even the polynomial bound fails to prove out.

In every case, Bind needs a proof in `interp/`, with no spec change, that its reading gives
`dtd_text`'s bindings and outcome.

The budgeted reading (`dtd_read_b`) comes later, for expansion, where the budget bounds its
cost.

The stages after Recognize run in exactly the order of `spec_document_result`, and each returns
at its first failure. Bind is the exception: it reports nothing. A reading that fails gives
`dtd_text` no declarations, and Check A runs with no bindings, as the spec does; the failure
itself is reported only by the budgeted reading, in `spec_expansion_result` (`dtd_fails`), and
only if the budgeted reading meets it before a limit: a limit reached first hides it (the `late`
document in `formats/xml/spec/tests/expansion.rs` reports the count limit under a budget of count 2). So in
`<!DOCTYPE r [<!ENTITY % p '&#37;p;'>%p;]><r></s>`, Element Type Match comes first, and No
Recursion is never reported (both found in review). The budget enters in two places, expansion and the tree's limits, and
results depend on it (the same document can be accepted under one budget and stop at a limit
under another), so the checks that come after expansion in the spec's order (Check B, the
tree's limits, the namespace constraints) run only after it: a document that exceeds the
expansion budget and also breaks a namespace name rule stops at the limit, as in the spec.

The **skeleton** is the recognizer's output, built in one pass over the text. It records the
spans of the XML declaration, the prolog's Misc items, the internal subset's declarations and
parameter-entity references, and the document element as a flat list of events. The events are
start tag (name and attribute spans), end tag, character data, reference, CDATA section,
comment and PI, each with its span. Every later stage reads the skeleton instead of
re-recognizing the text. That is what makes a cascade of a dozen whole-document checks cost a
dozen linear passes rather than a dozen parses.

The text is kept as `Vec<u32>`, the representation the spec's sequences use, so the
correspondence between the parser's indices and the spec's `Seq<u32>` positions is the identity.
A compact byte representation is a later optimization behind the same contracts.

### 2. Recognition: a deterministic recognizer proven with `det`

The recognizer is a hand-written recursive-descent recognizer, with one function per production
or group of productions. Each function's contract has the shape the matcher's leaves use,
specialized to determinism:

```text
fn rec_p(t: &[u32], i: usize, ...) -> (r: Option<usize>)
    ensures
        r == Some(j) ==> p(t@.subrange(i, j))                  // sound, and the end is one
                         && starts(f, t@, j),                  //   the follower can continue
        (exists|j| p(t@.subrange(i, j)) && starts(f, t@, j))   // complete, relative to
            ==> r is Some,                                      //   the follower f
        det(p, f),                                              // and the end is unique
```

Requiring `starts(f, t@, j)` of the returned end matters: for `opt("a")` followed by `"b"` on
`"ab"`, the end 0 matches `p` but cannot be continued, and the only end a caller can use is 1.
`det(p, f)` comes from `interp/unique.rs`, with lemmas added there as needed (new proof functions
in `interp/` change no spec definition). Together, the three clauses say that the recognizer
finds the one end a document can have, and finds none when there is none. The top-level function
proves `r is Some <==> p_document()(t)`, which decides rule [1] exactly. A production that is
not deterministic for its followers is handled at the place in the grammar where its follower
resolves it, as `split.rs` already does for the prolog, internal subset and document element.

Recursion over elements is by depth (decision 0004). The recognizer keeps an explicit stack of
open tags in a loop, with the depth as its measure, instead of recursing in exec code. Its
fixpoint lemma, that the events nest, is proven once against `element_at`.

### 3. Checking: the spec's order, over the skeleton

The checks run in the order of `spec_document_result`, split around the two stages that take the
budget (section 1): Check A, then the DTD as read and expansion, then Check B, then the tree's
limits, then the namespace constraints. Within and across the groups, the first failure is
returned. Each check is a linear (or `N log N`) pass over the skeleton, proven equal to its spec predicate *given
that all earlier checks passed*, which is exactly what the cascade allows it to assume. For
example:

- **Element Type Match:** a stack of start-tag names over the events.
- **Unique Att Spec:** per start tag, sort its attribute names and compare neighbours
  (`a log a` for `a` attributes).
- **Entity WFCs:** look up each reference's name in a table of the declarations, sorted once by
  name.

A predicate that the spec states over the text (for example `wfc_entity_declared()(t)`) is
connected to the skeleton by a lemma: the skeleton determines the text's unique derivation, so a
predicate over the derivation equals a predicate over the events. These lemmas are the bulk of
the proof work, and they are where the uniqueness results of `split.rs`, `build.rs` and
`doctree.rs` are reused.

### 4. Entities, the budget and the tree

These stages follow the spec's definitions and the checkers' algorithms, with the matcher-based
parts replaced by skeleton lookups:

- **Binding (before Check A):** the reading of section 1: an `N log N` algorithm if one is
  found, otherwise the cached reading with its `(m + 2) · S` bound and the T4b amendment.
- **Reading the DTD (for expansion):** parameter entities are expanded within the budget, as
  `params::dtd_read_b` defines it. The reading is iterative with an explicit fuel bounded by the budget, as
  `interp/fuel.rs` proves possible.
- **Expansion and measures:** the reference graph over the declarations
  (`interp/refgraph.rs`). Each entity's measures are computed once and combined bottom-up, never
  by expanding, so billion-laughs inputs cost their size, not their expansion (T4a, already
  proven).
- **Tree:** built from the events, with attribute values normalized and defaults applied
  (decision 0012). Namespace processing uses a scope stack.
- **Conversion:** writes `OutcomeX` at a cost linear in `out`, which T4b allows.

### 5. Cost: compositional ghost bounds

T4b's step counter is threaded *compositionally*. Every exec function returns a ghost cost
`c: nat` with its result, or has a ghost out-parameter, and ensures a bound in terms of the sizes
it reads, such as `c <= K · (j - i)` for a scan. A caller adds its callees' costs to its own
loop iterations, and `parse` proves the sum is within `work_bound`. Per-function bounds can be
checked locally, keep the final `N log N` argument a sum of known terms, and make a loop that
forgets to count visible in its own function's proof.

The honesty rule of decision 0017 becomes concrete. Every loop body and recursive call in
`formats/xml/parser/` adds at least one step, every allocation or growth of `k` elements adds `k`, and a
function adds the cost of everything it calls: the returned cost of a `formats/xml/parser/` function, or one
step for a constant-cost leaf (section 6), never one step for a call whose callees loop.

### 6. What is reused from `formats/xml/spec/`, and what is not

- **Reused freely:** every `spec fn` and `proof fn` of `pruvo-xml-spec`, including the `interp/`
  lemmas (determinism, uniqueness, fixpoints, fuel, T4a). They cost nothing at runtime and are
  already verified.
- **Not called:** `interp/` exec functions that loop, since they report no cost and their cost is
  not bounded. The parser may adapt their code (copy it into `formats/xml/parser/`, add costs, replace
  matcher calls with skeleton lookups). Proofs can usually be carried over because the contracts
  are the same.
- **Called:** `interp/` exec functions whose whole call graph has no loop, no recursion and no
  allocation (character classes such as `is_name_char`), with a cost of one step each. A
  function without a loop of its own that calls one that loops (for example
  `interp::comment::is_comment`, which calls the scan `is_comment_body`) is not in this class.

### 7. Order of work

Each step is one or more PRs, each verified, mutation-checked and measured, like the steps of
decision 0015:

1. **CI for T1 to T3** (decision 0017's crate checks) and the cost convention, with the decoder,
   proven equal to `bytes_chars` with a linear cost. The decoder is self-contained, and the
   matching spec is small (decision 0014).
2. Line-end normalization.
3. **The recognizer and the skeleton**, proven to decide rule [1]. This is the largest step, and
   the one most likely to need new lemmas in `interp/unique.rs`.
4. The checks of the internal subset and of the element (Element Type Match, Unique Att Spec).
5. Bind (section 1: try `N log N`, else the cached reading and the T4b amendment); the entity WFCs; the budgeted DTD as read,
   expansion and the budget.
6. The tree, namespace processing, the tree's limits and the namespace constraints.
7. `parse`: the cascade, the conversion to `OutcomeX`, the total cost and `WORK_C` (the one-time
   amendment of decision 0017), and differential fuzzing of the parser against the spec's checker
   (plan §6.3, step 5).

Each step until the last is also tested against the corresponding piece of `interp/` on the W3C
suite and the mutation corpus, so a gap between a stage and its spec shows up before the
stage's proof is finished.

## Alternatives considered

- **Use the spec's checkers as the parser.** They are already proven equal to the spec, but
  their cost is not bounded, and making the matcher `N log N` in general is a research problem.
  Rejected for the parser. They remain the oracle.
- **A streaming parser** (one pass, constant memory beyond the depth). Exact T7 makes it
  impossible without buffering: a rule that comes earlier in the spec's order can fail later in
  the input. The input is in memory anyway (`&[u8]`), so streaming buys nothing for the
  contract. It is possible later behind the same `parse`, as a decision record for Phase 4 if the
  FFI needs it.
- **A parser generator or combinator library with proofs** (Vest-style). This makes recognition
  easier, but the WFCs, the DTD and expansion are most of the work and are not grammar. A
  hand-written recognizer keeps one proof style across the stages, and reuses `unique.rs`, which
  was built for the same combinators.
- **A global ghost step counter** (`&mut Ghost<nat>`) instead of per-function costs. Simpler to
  thread, but every bound would then be a statement about a running total, and a loop that forgets
  to tick shows up only in the final sum. Rejected in favour of local bounds.
- **Bytes instead of `u32` characters inside the parser.** It needs less memory, but every
  index would need a mapping to the spec's character positions. Deferred: the contracts allow it
  later.

## Consequences

- `formats/xml/parser/src/` gains a module per stage (`decode.rs`, `normalize.rs`, `recognize.rs`,
  `skeleton.rs`, `check.rs`, `dtd.rs`, `expand.rs`, `tree.rs`, `convert.rs`) next to
  `theorems.rs`, and `lib.rs` exposes `parse` when step 7 lands.
- New lemmas go to `formats/xml/spec/src/interp/` (mostly `unique.rs`) when they are about the spec's
  grammar. The largest known one is not about the grammar: that Bind's incremental reading gives
  `dtd_text`'s bindings and outcome, which step 5 needs (section 1, open). They change no definition, so they need no ledger entry, but they are reviewed like any
  proof.
- The T1 to T3 checks of decision 0017 enter CI with step 1. The allowlist of trusted items stays
  empty.
- `interp/` stays the oracle. Once `parse` exists, differential fuzzing compares the two, and any
  disagreement is a bug in the trusted base (plan §6.3, step 5).
- Open questions for review:
  1. **Skeleton granularity:** is one flat event list for the document element enough, or should
     the internal subset have its own structured form (a list of declarations with their parsed
     fields) from the start? The draft records spans and parses declarations on demand.
  2. **Compositional costs:** do per-function ghost costs read well enough in practice, or does
     the threading clutter the code? Step 1 will show it on the decoder.
  3. **Adapting `interp/` code:** copying and adapting duplicates proven code. Should a shared
     form live in `formats/xml/spec/src/interp/` with a cost parameter instead? That would change `interp/`
     exec code, which is allowed, but it couples the oracle to the parser.
  4. **Bind's bound** (section 1): an `N log N` reading of the unbudgeted DTD is open. The
     fallback is settled (amend T4b with `(m + 2) · S`), and so is the last resort (a spec
     change).
