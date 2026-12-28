//! A YAML 1.2.2 parser proven to give the outcome of its spec, `pruvo-yaml-spec`, for every input
//! ([`parse::parse`]; the statements are in [`theorems`], `formats/yaml/docs/0002-theorems.md`), and a loader proven
//! to give the values that the spec says ([`load::load`]; [`load_theorems`], `formats/yaml/docs/0005-values-theorems.md`).
//!
//! What it runs:
//!
//! 1. [`decode`] turns the bytes into characters, and [`table`] notes for each position where the white
//!    space, the comments and the document around it end.
//! 2. [`mstream`] reads the stream line by line, [`mblock`] the block nodes and [`mflow`] the flow nodes, with
//!    a stack for each. [`chars`], [`lit`] and [`names`] read scalars, block scalars, properties and directives.
//!    They write a flat list of tokens ([`tok`]).
//! 3. [`checks`] and [`resolve`] apply the rules on escapes, directives, tags and aliases to the tokens, with
//!    the names sorted by [`rank`].
//! 4. [`build`] makes the documents of the tokens, within the depth limit.
//!
//! The loader goes on from the tokens of step 3:
//!
//! 1. [`types`] says what each scalar is under the Core schema, and [`numbers`] gives equal numbers one form.
//! 2. [`graph`] makes one cell ([`cells`]) for each node, with a stack. An alias is a link, so nothing is copied yet,
//!    and each cell knows how much its value would take.
//! 3. [`number`] numbers the cells so that equal values have the same number, which finds equal keys.
//! 4. [`unfold`] makes the values, once [`load`] has checked every rule and limit.
//!
//! What proves it:
//!
//! - [`run`] says what a text can still write by the rest of the grammar. The modules named after parts of
//!   the grammar, from [`blank`] to [`stream`], prove for each place what the next step is. [`goals`] and
//!   [`bgoals`] connect them to the stacks, and [`folds`] the rules on meaning to the tokens.
//! - [`walk`] says that a walk over tokens loads what the spec's recursion does, [`same`] that numbers are the same
//!   exactly when the values are, [`measure`] how large the nodes are that a text writes, and [`bounds`] what is so
//!   of every accepted input.
//! - [`one`], [`one_block`] and [`one_stream`] prove that no text writes two streams.
//!
//! No reader recurses, so nesting never uses Rust's call stack.

#![forbid(unsafe_code)]

pub mod after;
pub mod again;
pub mod bgoals;
pub mod blank;
pub mod block;
pub mod bounds;
pub mod build;
pub mod cells;
pub mod chars;
pub mod checks;
pub mod coll;
pub mod content;
pub mod decode;
pub mod directive;
pub mod document;
pub mod entry;
pub mod flow;
pub mod fold;
pub mod folded;
pub mod folds;
pub mod gap;
pub mod goals;
pub mod graph;
pub mod keys;
pub mod lines;
pub mod lit;
pub mod load;
pub mod load_theorems;
pub mod loaded;
pub mod mblock;
pub mod measure;
pub mod mflow;
pub mod mstream;
pub mod names;
pub mod node;
pub mod number;
pub mod numbers;
pub mod one;
pub mod one_block;
pub mod one_stream;
pub mod oneline;
pub mod parse;
pub mod plain;
pub mod props;
pub mod quoted;
pub mod quotes1;
pub mod rank;
pub mod resolve;
pub mod rest;
pub mod result;
pub mod run;
pub mod same;
pub mod scalars;
pub mod split;
pub mod stream;
pub mod table;
pub mod tags;
pub mod theorems;
pub mod tok;
pub mod types;
pub mod unfold;
pub mod walk;
pub mod word;
