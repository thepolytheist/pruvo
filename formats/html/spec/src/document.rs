//! What a parser must return, for any document and any fragment (`formats/html/docs/0001-scope.md`,
//! sections 3 and 4): the tokenizer and the tree builder as one machine.

#[cfg(verus_only)]
use crate::after::{
    after_after_body, after_after_frameset, after_body, after_frameset, in_frameset,
};
#[cfg(verus_only)]
use crate::body::in_body;
#[cfg(verus_only)]
use crate::builder::{Builder, Form, Mode, among, html_integration, mathml_text};
use crate::errors::Error;
#[cfg(verus_only)]
use crate::foreign::in_foreign_content;
#[cfg(verus_only)]
use crate::head::{after_head, before_head, before_html, in_head, in_head_noscript, initial, text};
#[cfg(verus_only)]
use crate::input::{decode, preprocess, utf16_mark};
use crate::outcome::Unsupported;
#[cfg(verus_only)]
use crate::outcome::{self, Content, Start};
use crate::quirks::Quirks;
#[cfg(verus_only)]
use crate::select::Selects;
#[cfg(verus_only)]
use crate::table::{
    in_caption, in_cell, in_column_group, in_row, in_table, in_table_body, in_table_text,
};
#[cfg(verus_only)]
use crate::template::in_template;
#[cfg(verus_only)]
use crate::tokenizer::{Token, Tokenizer};
use crate::tree::{Element, Node};
#[cfg(verus_only)]
use crate::tree::{Location, Namespace, NodeData, Nodes, html_in, names};
#[cfg(verus_only)]
use crate::tree_errors::Kind;
use crate::tree_errors::TreeError;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_core::machine::{Next, Step, outcome};
use vstd::prelude::*;

verus! {

/// "Process the token according to the rules given in the section corresponding to the current insertion
/// mode in HTML content."
pub open spec fn by_mode(b: Builder, t: Token) -> Builder {
    match b.mode {
        Mode::Initial => initial(b, t),
        Mode::BeforeHtml => before_html(b, t),
        Mode::BeforeHead => before_head(b, t),
        Mode::InHead => in_head(b, t),
        Mode::InHeadNoscript => in_head_noscript(b, t),
        Mode::AfterHead => after_head(b, t),
        Mode::InBody => in_body(b, t),
        Mode::Text => text(b, t),
        Mode::InTable => in_table(b, t),
        Mode::InTableText => in_table_text(b, t),
        Mode::InCaption => in_caption(b, t),
        Mode::InColumnGroup => in_column_group(b, t),
        Mode::InTableBody => in_table_body(b, t),
        Mode::InRow => in_row(b, t),
        Mode::InCell => in_cell(b, t),
        Mode::InTemplate => in_template(b, t),
        Mode::AfterBody => after_body(b, t),
        Mode::InFrameset => in_frameset(b, t),
        Mode::AfterFrameset => after_frameset(b, t),
        Mode::AfterAfterBody => after_after_body(b, t),
        Mode::AfterAfterFrameset => after_after_frameset(b, t),
    }
}

/// The token is for HTML content: one of the first eight cases of the tree construction dispatcher
/// (§13.2.6).
pub open spec fn for_html(b: Builder, t: Token) -> bool {
    match b.adjusted_current() {
        // "If the stack of open elements is empty"
        None => true,
        Some(e) => {
            // "If the adjusted current node's parser namespace is the HTML namespace"
            b.current_namespace() == Some(Namespace::Html) || match t {
                Token::StartTag(tag) => {
                    // "… a MathML text integration point and the token is a start tag whose tag name is
                    // neither "mglyph" nor "malignmark""
                    ||| mathml_text(e) && !among(tag, seq!["mglyph", "malignmark"])
                    // "… a MathML annotation-xml element and the token is a start tag whose tag name is
                    // "svg""
                    ||| e.namespace == Namespace::MathMl && e.name == str("annotation-xml") && tag.name
                        == str("svg")
                    // "… an HTML integration point and the token is a start tag"
                    ||| html_integration(e)
                },
                // "… a MathML text integration point", or "an HTML integration point, and the token is a
                // character token"
                Token::Character(_) => mathml_text(e) || html_integration(e),
                // "If the token is an end-of-file token"
                Token::EndOfFile => true,
                _ => false,
            }
        },
    }
}

/// The tree construction dispatcher (§13.2.6).
pub open spec fn dispatch(b: Builder, t: Token) -> Builder {
    if for_html(b, t) {
        by_mode(b, t)
    } else {
        in_foreign_content(b, t)
    }
}

/// "There is an adjusted current node and its parser namespace is not the HTML namespace" (§13.2.5.42):
/// what the tokenizer has to know.
pub open spec fn tell_tokenizer(b: Builder) -> Builder {
    let foreign = match b.current_namespace() {
        Some(ns) => ns != Namespace::Html,
        None => false,
    };
    Builder { tokenizer: Tokenizer { foreign, ..b.tokenizer }, ..b }
}

/// The tree builder takes the first token that the tokenizer has emitted. If it is to be processed again,
/// it is then the first token again.
pub open spec fn take_token(b: Builder) -> Builder {
    let t = b.tokenizer.emitted[0];
    let rest = b.tokenizer.emitted.subrange(1, b.tokenizer.emitted.len() as int);
    let c = Builder {
        tokenizer: Tokenizer { emitted: rest, ..b.tokenizer },
        skip_newline: false,
        acknowledged: false,
        again: None,
        ..b
    };
    if b.skip_newline && t == Token::Character(0xA) {
        c
    } else {
        let d = dispatch(c, t);
        tell_tokenizer(
            match d.again {
                Some(u) => Builder {
                    tokenizer: Tokenizer { emitted: seq![u] + d.tokenizer.emitted, ..d.tokenizer },
                    ..d
                },
                // "When a start tag token is emitted with its self-closing flag set, if the flag is not
                // acknowledged when it is processed by the tree construction stage, that is a
                // non-void-html-element-start-tag-with-trailing-solidus parse error" (§13.2.5).
                None => d.error_if(
                    t is StartTag && t->StartTag_0.self_closing && !d.acknowledged,
                    Kind::NonVoidHtmlElementStartTagWithTrailingSolidus,
                ),
            },
        )
    }
}

/// The limits that the caller sets. The standard allows them (§13.2.6).
pub struct Limits {
    /// How many elements may be open at once.
    pub nesting: nat,
    /// How large the nodes may be together ([`Nodes::size`]): one for each node and each attribute, and
    /// one for each character of a name, a value or a text.
    pub size: nat,
}

/// Which limit an input passes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    NestingDepth,
    TreeSize,
}

impl Limit {
    pub fn id(self) -> &'static str {
        match self {
            Limit::NestingDepth => "LIMIT-NESTING-DEPTH",
            Limit::TreeSize => "LIMIT-TREE-SIZE",
        }
    }
}

/// A parsed document or fragment.
pub struct Tree {
    /// All nodes that the parser created, in that order. A few of them may be outside the tree: those
    /// that the parser took out again.
    pub nodes: Seq<Node>,
    /// The node whose children are the result: for a document its `Document`, and for a fragment the
    /// `html` element that stands for the place where the fragment goes.
    pub root: nat,
    pub quirks: Quirks,
    /// The errors of the tokenizer, in order.
    pub errors: Seq<Error>,
    /// The errors of the tree builder, in order.
    pub tree_errors: Seq<TreeError>,
    /// The size of all nodes together.
    pub size: nat,
    /// The size of those that were made by copying an option into a `selectedcontent`. A few of these may be
    /// outside the tree too, where a later copy took their place.
    pub copied: nat,
    /// How often the steps for `select`, `option` and `selectedcontent` elements were taken
    /// ([`Selects::turns`]).
    pub turns: nat,
}

/// The outcome of an input. HTML rejects nothing.
pub enum Outcome {
    Tree(Tree),
    /// The input passes a limit.
    Limit(Limit),
    /// The input uses something that this parser leaves out, and whose effect on the tree it cannot give.
    Unsupported(Unsupported),
}

/// The tree in `b`.
pub open spec fn tree_of(b: Builder) -> Tree {
    Tree {
        nodes: b.nodes.at,
        root: if b.context is Some {
            1
        } else {
            0
        },
        quirks: b.quirks,
        errors: b.tokenizer.errors,
        tree_errors: b.errors,
        size: b.nodes.size,
        copied: b.selects.copied,
        turns: b.selects.turns,
    }
}

/// "Repeatedly pop the current node off the stack of open elements until it is empty", which finishes the
/// options that are still open (§13.2.7).
pub open spec fn pop_all(b: Builder) -> Builder
    decreases b.open.len() via pop_all_ends
{
    if b.open.len() == 0 {
        b
    } else {
        pop_all(b.pop())
    }
}

/// What the parser does once it stops parsing (§13.2.7). The input is taken to arrive at once, so no microtask
/// runs between the tokens, except where the standard asks for it.
pub open spec fn the_end(b: Builder) -> Builder {
    pop_all(b).checkpoint()
}

/// One step of the parser on the input `x`: the tree builder takes a token if there is one, and otherwise
/// the tokenizer takes one of its steps.
pub open spec fn parser_step(x: Seq<u32>, limits: Limits, b: Builder) -> Next<Builder, Outcome> {
    let c = if b.tokenizer.emitted.len() > 0 {
        take_token(b)
    } else {
        Builder { tokenizer: outcome::turn(x, b.tokenizer), ..b }
    };
    if c.broken || c.tokenizer.broken {
        Next::Broken
    } else if c.nodes.size > limits.size {
        Next::Done(Outcome::Limit(Limit::TreeSize))
    } else if c.open.len() > limits.nesting {
        Next::Done(Outcome::Limit(Limit::NestingDepth))
    } else if c.stopped {
        let d = the_end(c);
        if d.nodes.size > limits.size {
            Next::Done(Outcome::Limit(Limit::TreeSize))
        } else {
            Next::Done(Outcome::Tree(tree_of(d)))
        }
    } else {
        Next::Go(c)
    }
}

/// The parser running on `x`.
pub open spec fn machine(x: Seq<u32>, limits: Limits) -> Step<Builder, Outcome> {
    |b: Builder| parser_step(x, limits, b)
}

/// The parser before its first step, for a document.
pub open spec fn document_start(scripting: bool) -> Builder {
    Builder {
        tokenizer: outcome::initial(
            Start { content: Content::Data, last_start_tag: None, foreign: false },
        ),
        nodes: Nodes { at: Seq::empty(), size: 0 }.create(NodeData::Document),
        open: Seq::empty(),
        formatting: Seq::empty(),
        mode: Mode::Initial,
        original_mode: Mode::Initial,
        template_modes: Seq::empty(),
        patches: Seq::empty(),
        head: None,
        form: Form::Null,
        frameset_ok: true,
        foster_parenting: false,
        scripting,
        context: None,
        quirks: Quirks::No,
        table_characters: Seq::empty(),
        skip_newline: false,
        acknowledged: false,
        again: None,
        errors: Seq::empty(),
        stopped: false,
        selects: Selects {
            selected: Set::empty(),
            pending: Set::empty(),
            queue: Seq::empty(),
            copied: 0,
            turns: 0,
        },
        most: 0,
        broken: false,
    }
}

/// Where a fragment goes.
pub struct Context {
    /// The element that it goes into.
    pub element: Element,
    /// This element is in a `form` element, at any depth.
    pub in_form: bool,
    /// The mode of its document.
    pub quirks: Quirks,
}

/// What the text of a fragment is, by the element it goes into (§13.4, "initialize an HTML fragment
/// parser").
pub open spec fn fragment_content(e: Element, scripting: bool) -> Content {
    if html_in(e, names(seq!["title", "textarea"])) {
        Content::Rcdata
    } else if html_in(e, names(seq!["style", "xmp", "iframe", "noembed", "noframes"])) {
        Content::Rawtext
    } else if html_in(e, names(seq!["script"])) {
        Content::ScriptData
    } else if html_in(e, names(seq!["noscript"])) && scripting {
        Content::Rawtext
    } else if html_in(e, names(seq!["plaintext"])) {
        Content::Plaintext
    } else {
        Content::Data
    }
}

/// The parser before its first step, for a fragment (§13.4, "initialize an HTML fragment parser").
pub open spec fn fragment_start(context: Context, scripting: bool) -> Builder {
    let e = context.element;
    let b = document_start(scripting);
    let b = Builder {
        tokenizer: outcome::initial(
            Start { content: fragment_content(e, scripting), last_start_tag: None, foreign: false },
        ),
        context: Some(e),
        quirks: context.quirks,
        ..b
    };
    // "Let root be the result of creating an element given … "html" … Append root to tempDocument. Set up
    // parser's stack of open elements so that it contains just the single element root."
    let b = b.create_element(Namespace::Html, str("html"), Seq::empty());
    let b = Builder { nodes: b.nodes.insert(1, Location { parent: 0, before: None }), ..b }.push(1);
    let b = if html_in(e, names(seq!["template"])) {
        b.push_template_mode(Mode::InTemplate)
    } else {
        b
    };
    // "The nearest node to contextElement that is a form element (going straight up the ancestor chain,
    // and including the element itself …)".
    let form = if context.in_form || html_in(e, names(seq!["form"])) {
        Form::Outside
    } else {
        Form::Null
    };
    tell_tokenizer(Builder { form, ..b.reset_mode() })
}

/// What the parser needs to know besides the input.
pub struct Options {
    /// Scripting is on for the document, which changes how `noscript` is read. No script runs.
    pub scripting: bool,
    /// For a fragment, where it goes.
    pub fragment: Option<Context>,
    pub limits: Limits,
}

/// The parser before its first step.
pub open spec fn start(options: Options) -> Builder {
    Builder {
        most: options.limits.size,
        ..match options.fragment {
            Some(context) => fragment_start(context, options.scripting),
            None => document_start(options.scripting),
        }
    }
}

/// The outcome of the characters `x`. `None` would mean that the standard's algorithm never ends, or asks
/// for something that is not there. `interp::whole` proves that this does not happen.
pub open spec fn spec_characters(x: Seq<u32>, options: Options) -> Option<Outcome> {
    outcome(machine(preprocess(x), options.limits), start(options))
}

/// The outcome of the bytes `x`, which the caller says are UTF-8.
pub open spec fn spec_bytes(x: Seq<u8>, options: Options) -> Option<Outcome> {
    if utf16_mark(x) {
        Some(Outcome::Unsupported(Unsupported::Encoding))
    } else {
        spec_characters(decode(x), options)
    }
}

#[via_fn]
proof fn pop_all_ends(b: Builder) {
    b.pop_ends();
}

} // verus!
