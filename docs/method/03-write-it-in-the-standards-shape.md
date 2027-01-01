# 3. Write it in the standard's own shape

A person has to check the specification against the standard. Write it so that they can do it side by
side, one rule at a time.

## One definition for each rule

The XML standard numbers its grammar rules. Pruvo has one definition for each rule in scope, named
after it, with a comment that cites it. This is the whole of rule [2]:

```rust
/// Production [2] `Char`, XML 1.0 (Fifth Edition) §2.2.
///
/// `Char ::= #x9 | #xA | #xD | [#x20-#xD7FF] | [#xE000-#xFFFD] | [#x10000-#x10FFFF]`
pub open spec fn p_char(c: u32) -> bool {
    c == 0x9 || c == 0xA || c == 0xD
        || (0x20 <= c && c <= 0xD7FF)
        || (0xE000 <= c && c <= 0xFFFD)
        || (0x10000 <= c && c <= 0x10FFFF)
}
```

## Transcribe, don't translate

Longer rules tempt you to restate them. XML's rule for comments is
`'<!--' ((Char - '-') | ('-' (Char - '-')))* '-->'`. You could write that as "the body has no double
hyphen and does not end in one". That may be right, but the reviewer now has to prove it to
themselves.

Pruvo uses a small library of grammar pieces that match the standard's notation: sequence, choice,
repetition and exclusion ([decision 0003](../decisions/0003-grammar-encoding.md)). A rule then reads
almost symbol for symbol like the original. This is JSON's rule for white space,
`ws = *( %x20 / %x09 / %x0A / %x0D )`:

```rust
pub open spec fn p_ws() -> Lang {
    star(alt(ch(0x20), alt(ch(0x09), alt(ch(0x0A), ch(0x0D)))))
}
```

If a restated form is easier to work with, write both and prove them equal. The reviewer
reads the transcription, and the proof carries the result over to the other.

## Rules written in prose

Some rules are not in the grammar at all. TOML explains when a table may be defined again in prose
and examples, spread over four sections. Pruvo wrote it as one rule about where each table came from
([TOML's scope record, section 3](../../formats/toml/docs/0001-scope.md)).

That is an interpretation, so it was tested before it was adopted. A short script of the rule and
four TOML parsers read 400,000 random documents. The script agreed with two of the parsers on every
verdict. The other two accepted some documents that the rule rejects, and the scope record says why
the text supports the rule. One step that the text never states is recorded as an ambiguity
([TOML ledger 0001](../../formats/toml/ledger/0001.md)).

## A binary format has no grammar

CBOR is a compact binary relative of JSON. Its standard, RFC 8949, describes bytes in prose and tables. There are no rules to
transcribe symbol for symbol, and a description of how to read the bytes would be full of positions and lengths, where
mistakes hide.

Pruvo describes the other direction, how each item is *written*. That takes one case for each of CBOR's eight
major types. An input is well-formed when it is what some item is written as
([CBOR's record 0002](../../formats/cbor/docs/0002-theorems.md)). Two things follow:

- **Prove what a grammar would have shown.** That no input stands for two items, and that none is the start of another, are
  now theorems. So is agreement with the pseudocode in the RFC's appendix, which was transcribed separately for this.
- **Keep the encoding apart from the value.** The number 1 can be written in five ways. Some rules are about the bytes,
  such as the shortest form, and others about the value, such as equal keys in a map. So the specification keeps how
  an item was written, and says separately when two items are equal.

## Give each constraint a stable ID

Each constraint outside the grammar gets its own definition and an ID, such as
`WFC-ELEMENT-TYPE-MATCH`. Every rejection names the rule that was broken. IDs let you:

- compare *why* two versions reject an input, and not only that they do;
- check that every rule has been exercised by some test;
- prove that the parser reports the right error, and not just an error.

## Keep a traceability table

One row per rule: the section of the standard, the definition, the ID, and the tests that exercise
it. Pruvo's is [traceability.md](../../formats/xml/docs/traceability.md).

The table is most useful for what it shows is missing. Rows marked as not yet covered led to
[ledger 0021](../../formats/xml/ledger/0021.md), where references inside default attribute values had escaped the
constraints on references.

## Keep the specification apart from its proofs

Put definitions and proofs in different files. A reviewer can then see from the list of changed files
whether a change can alter what the specification says. Pruvo's rule is strict about the reason for
such a change too: a definition is never changed to make a proof pass.

## What to do

- Write one definition per rule, in the standard's order, notation and names.
- Cite the section in each definition. Don't paste long passages of the text.
- Where you must interpret prose, state the interpretation in one place and test it early.
- Give every constraint a stable ID, and never reuse one.
- Update the traceability table in the same change as the definition.

Template: [traceability table](templates/traceability.md)

Next: [Test it against things you did not write](04-test-it-against-things-you-did-not-write.md)
