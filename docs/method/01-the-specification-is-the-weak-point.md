# 1. The specification is the weak point

A proof shows that code matches its specification. It says nothing about whether the specification
is right.

## A proven checker that was wrong

In December 2026, Pruvo's XML specification accepted this document:

```xml
<!DOCTYPE b [<!ENTITY e "<c></d>">]><b>&e;</b>
```

The entity `e` stands for `<c></d>`, an element whose end tag has the wrong name. XML forbids that.
libxml2, expat and Xerces-C all rejected the document. Pruvo read it as `<b><c></c></b>`.

Pruvo's checker had no bug in the usual sense. It was proven equal to the specification, and the
specification compared tag names only in the document as written, not in the text that entities
bring in. The proof held, and it was a proof of the wrong thing.

A fuzzer found it by comparing Pruvo with the three parsers
([ledger 0042](../../formats/xml/ledger/0042.md)). No test in the part of the W3C suite that Pruvo runs covers it.

## Agreement can be wrong too

Now the opposite case:

```xml
<?xml version='1.0' standalone='yes'?><!DOCTYPE d [%u;]><d/>
```

Pruvo rejected this document as not well-formed, and so did all three parsers. No comparison could
flag it. But the W3C text makes an undeclared `%u;` a *validity* error, which is a weaker
fault: the document is still well-formed. The rule that Pruvo had applied was in the first edition
of XML, and an erratum removed it in 2000.

It came to light when old ledger entries were reread against the text
([ledger 0063](../../formats/xml/ledger/0063.md)). Pruvo now accepts the document.

## Why this matters more with agents

Agents make code and proofs cheaper, and a proof checker can judge their proofs without trusting
them. Nothing judges a specification in the same way. An agent can write a definition that reads
well, proves easily and is wrong, and every proof built on it will pass.

So most of the care should go into the specification. The rest of this guide is about where to
spend it.

## What to do

- Treat the specification as the trusted part of the project. Protect it as you would
  security-critical code.
- When you say something is proven, say against what.
- Look for evidence about the specification from sources that do not share its mistakes: the
  standard's text, a test suite, independent implementations, and a person who reads the definitions.
- Don't rely on one of those sources alone. Each of the two faults above was invisible to at least one.

Next: [Fix the scope first](02-fix-the-scope-first.md)
