# HTML traceability

Each part of the HTML Standard that the spec covers (at the commit that [record 0001](0001-scope.md) pins), and
the function that encodes it. Update this file in the same PR as any change to the spec. The modules are those
of `formats/html/spec/src/`. The proof that the tokenizer is total is in `interp/total.rs`.

A state's function has the state's name, without "state" and with `_` for each space, hyphen and bracket. Its
number in §13.2.5 is in its doc comment, and `outcome::turn` lists all 84 in the standard's order.

| Source | What | Spec functions |
|---|---|---|
| Infra Standard §4.5 | Classes of characters | `chars` |
| Encoding Standard §6 | A byte order mark; the UTF-16 ones give `OUT-OF-SCOPE-ENCODING` | `input`: `decode`, `utf16_mark` |
| Encoding Standard §8.1.1 | UTF-8 with U+FFFD for what is ill-formed | `input`: `decode_from`, `ill_formed_len`, `may_follow`; `pruvo_core::utf8::utf8_first` |
| §13.2.3.5; Infra Standard §4.7 | Newlines | `input`: `preprocess`, `normalize_from` |
| §13.2.3.5; [ledger 0001](../ledger/0001.md) | Errors of the input stream | `input::input_error`, `tokenizer`: `Tokenizer::check` |
| §13.2.2 | The names of the errors | `errors::Error` |
| §13.2.5, before the states | Tokens, emitting, appropriate end tags, flushing a character reference; [ledger 0002](../ledger/0002.md) | `tokenizer` |
| §13.2.5.1 to §13.2.5.3, §13.2.5.5, §13.2.5.9 to §13.2.5.14 | Data, RCDATA, RAWTEXT, PLAINTEXT | `text` |
| §13.2.5.4, §13.2.5.15 to §13.2.5.31 | Script data | `script` |
| §13.2.5.6 to §13.2.5.8, §13.2.5.32 to §13.2.5.40 | Tags and attributes | `tag` |
| §13.2.5.41 to §13.2.5.52, §13.2.5.69 to §13.2.5.71 | Comments, markup declarations, CDATA sections | `comment` |
| §13.2.5.53 to §13.2.5.68 | DOCTYPEs | `doctype` |
| §13.2.5.72 to §13.2.5.76 | Processing instructions | `instruction` |
| §13.2.5.77 to §13.2.5.84 | Character references | `reference` |
| §13.5 | The names of character references | `entities` |
| §13.2.5; [record 0001](0001-scope.md), sections 3 and 4 | The run, the start and the outcome | `outcome`; `pruvo_core::machine` |

Not yet: tree construction (§13.2.4, §13.2.6) and fragments (§13.4), with the error
`non-void-html-element-start-tag-with-trailing-solidus`. Out of scope: the parser pause flag and stopping a
fragment parser, which only scripts and the sanitizer use.
