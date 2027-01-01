# HTML traceability

Each part of the HTML Standard that the spec covers (at the commit that [record 0001](0001-scope.md) pins), and
the function that encodes it. Update this file in the same PR as any change to the spec. The modules are those
of `formats/html/spec/src/`. The proofs that every input has an outcome are in `interp/total.rs` (the tokenizer)
and `interp/whole.rs` (the whole parser).

A state's function has the state's name, without "state" and with `_` for each space, hyphen and bracket. Its
number in §13.2.5 is in its doc comment, and `outcome::turn` lists all 84 in the standard's order. An insertion
mode's function is named the same way, and `document::by_mode` lists all 21.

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
| §13.2.6.1; DOM Standard, "insert", "append", "remove" | The nodes and how the tree changes | `tree` |
| §13.2.4.1 | The insertion mode, and resetting it | `builder`: `Mode`, `reset_mode` |
| §13.2.4.2 | The stack of open elements, its scopes and the special elements | `builder`: `has`, `Scope`, `special` |
| §13.2.4.3 | The list of active formatting elements | `builder`: `Entry`, `push_formatting`, `reconstruct` |
| §13.2.4.4 | The element pointers | `builder`: `Builder::head`, `Form` |
| §13.2.6, before §13.2.6.1 | The dispatcher; the error of a start tag with a trailing `/` | `document`: `for_html`, `dispatch`, `take_token` |
| §4.12.3; DOM Standard §4.13; xml-stylesheet (second edition) §3; XML 1.0 [2] to [4a], [66] | Patching: the name of a marker, which marker is meant, and the range up to its end | `marker` |
| §4.12.3; §13.2.6.4.4, the tags of `template`; §13.2.4.2, "resolve a parser context namespace"; [ledger 0043](../ledger/0043.md) to [0045](../ledger/0045.md) | Patching: where a template looks, preparing and ending the patch | `patch`, `builder`: `Patch` |
| §4.10.7, §4.10.10, §4.10.17; §8.1.7.3; DOM Standard §4.2.2, §4.2.3, §4.5; [ledger 0046](../ledger/0046.md) | `<selectedcontent>`: which option of a `<select>` is chosen, the steps when an `option` or a `selectedcontent` is inserted, moved, removed or finished, what is copied, and the microtasks that wait for a `</script>` or the end | `select`, `document`: `the_end` |
| §13.2.4.2, "parser namespace" | The namespace that decides how a token is read | `builder`: `current_namespace` |
| §13.2.6.1 | Creating and inserting nodes, foster parenting, attributes in SVG and MathML | `builder`, `foreign_names` |
| §13.2.6.2, §13.2.6.3 | Text elements; implied end tags | `builder` |
| §13.2.6.4.1 to §13.2.6.4.6, §13.2.6.4.8 | From "initial" to "after head", and "text" | `head`, `quirks` |
| §13.2.6.4.7 | "In body", and the adoption agency algorithm | `body`, `adoption` |
| §13.2.6.4.9 to §13.2.6.4.15 | Tables | `table` |
| §13.2.6.4.16 | "In template" | `template` |
| §13.2.6.4.17 to §13.2.6.4.21 | After the body, and framesets | `after` |
| §13.2.6.5 | SVG and MathML | `foreign`, `foreign_names` |
| §13.2.6, "parse error"; [record 0004](0004-tree-theorems.md), section 2 | The names of the tree builder's errors | `tree_errors` |
| §13.4 | Fragments | `document`: `Context`, `fragment_start` |
| [Record 0001](0001-scope.md), sections 3 and 4 | The run, the limits, the options and the outcome | `document` |

Out of scope: the parser pause flag and stopping a fragment parser, which only scripts and the sanitizer use, and
what [record 0001](0001-scope.md) lists.
