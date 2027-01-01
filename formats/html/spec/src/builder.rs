//! The tree builder's memory, and each thing that an insertion mode can do to it (§13.2.4 and
//! §13.2.6.1 to §13.2.6.3). The insertion modes are in the modules after this one. They read like the
//! standard's text, because every phrase it repeats is a function here:
//!
//! | The standard | Here |
//! |---|---|
//! | "Parse error" for the token itself | `unexpected(t)` |
//! | "If the current node is not …, then this is a parse error" | `expect_current(…)` |
//! | "Insert an HTML element for the token" | `insert_html(tag)` |
//! | "… for a "head" start tag token with no attributes" | `insert_bare("head")` |
//! | "Has a p element in button scope" | `has(names(seq!["p"]), Scope::Button)` |
//! | "Generate implied end tags, except for li elements" | `implied_end_tags(names(seq!["li"]))` |
//! | "Pop the current node off the stack of open elements" | `pop()` |
//! | "Repeatedly pop … until a p element has been popped" | `pop_until(names(seq!["p"]))` |
//! | "Switch the insertion mode to X" | `switch(Mode::X)` |
//! | "Reprocess the token" | `reprocess(t)` |
//!
//! Where the standard speaks of something that is not there, such as "the current node" when no element
//! is open, the tree builder is `broken`. `interp::whole` proves that no input does this.
//!
//! What the standard does only for scripts, for its built-in sanitizer, for shadow roots and for form
//! controls is left out, as `formats/html/docs/0001-scope.md` says.

#[cfg(verus_only)]
use crate::foreign_names::adjusted;
use crate::quirks::Quirks;
#[cfg(verus_only)]
use crate::quirks::same_ignoring_case;
use crate::select::Selects;
#[cfg(verus_only)]
use crate::tokenizer::{State, Tag};
use crate::tokenizer::{Token, Tokenizer};
#[cfg(verus_only)]
use crate::tree::{AttributeNamespace, Location, NodeAttribute, NodeData, html_in, names, value};
use crate::tree::{Element, Namespace, Nodes};
use crate::tree_errors::TreeError;
#[cfg(verus_only)]
use crate::tree_errors::{Kind, Place};
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// The insertion modes (§13.2.4.1), in the order of §13.2.6.4.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Initial,
    BeforeHtml,
    BeforeHead,
    InHead,
    InHeadNoscript,
    AfterHead,
    InBody,
    Text,
    InTable,
    InTableText,
    InCaption,
    InColumnGroup,
    InTableBody,
    InRow,
    InCell,
    InTemplate,
    AfterBody,
    InFrameset,
    AfterFrameset,
    AfterAfterBody,
    AfterAfterFrameset,
}

/// An entry of the list of active formatting elements (§13.2.4.3). The standard keeps with each element
/// "the token for which it was created". The name and the attributes of a formatting element never
/// change, so the element itself has them.
pub enum Entry {
    Marker,
    Element(nat),
}

/// What patching adds to an open `template` element with a `for` attribute (§4.12.3).
pub struct Patch {
    /// The `template` element.
    pub template: nat,
    /// Its "insertion target": what is parsed into the template goes there.
    pub target: nat,
    /// Its "insertion start marker".
    pub start: nat,
    /// Its "insertion end marker".
    pub end: Option<nat>,
    /// Its "template content namespace".
    pub namespace: Namespace,
}

/// The form element pointer (§13.2.4.4).
pub enum Form {
    Null,
    /// For a fragment, a `form` element around the place where it goes. It is not in this tree.
    Outside,
    Element(nat),
}

/// The four scopes (§13.2.4.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scope {
    Default,
    ListItem,
    Button,
    Table,
}

/// The tree builder, with its tokenizer.
pub struct Builder {
    /// Its `emitted` are the tokens that the tree builder has still to process.
    pub tokenizer: Tokenizer,
    pub nodes: Nodes,
    /// The stack of open elements. The current node is the last.
    pub open: Seq<nat>,
    /// The list of active formatting elements.
    pub formatting: Seq<Entry>,
    pub mode: Mode,
    pub original_mode: Mode,
    /// The stack of template insertion modes.
    pub template_modes: Seq<Mode>,
    /// The templates that patch the tree, until their end tags. Every other `template` element has no
    /// insertion target, and its template content namespace is the HTML namespace.
    pub patches: Seq<Patch>,
    /// The head element pointer.
    pub head: Option<nat>,
    pub form: Form,
    pub frameset_ok: bool,
    pub foster_parenting: bool,
    /// "Parser scripting disabled" is false.
    pub scripting: bool,
    /// The fragment context element, which is not in this tree.
    pub context: Option<Element>,
    pub quirks: Quirks,
    /// The pending table character tokens.
    pub table_characters: Seq<u32>,
    /// "If the next token is a U+000A LINE FEED (LF) character token, then ignore that token".
    pub skip_newline: bool,
    /// The token's self-closing flag was acknowledged.
    pub acknowledged: bool,
    /// The token to process again.
    pub again: Option<Token>,
    pub errors: Seq<TreeError>,
    /// The parser has stopped parsing.
    pub stopped: bool,
    /// Which options are chosen, and which copies of them wait.
    pub selects: Selects,
    /// How large the nodes may be together ([`Limits::size`](crate::document::Limits)).
    pub most: nat,
    pub broken: bool,
}

/// "Special" (§13.2.4.2).
pub open spec fn special(e: Element) -> bool {
    match e.namespace {
        Namespace::Html => names(
            seq![
                "address", "applet", "area", "article", "aside", "base", "basefont", "bgsound",
                "blockquote", "body", "br", "button", "caption", "center", "col", "colgroup", "dd",
                "details", "dir", "div", "dl", "dt", "embed", "fieldset", "figcaption", "figure",
                "footer", "form", "frame", "frameset", "h1", "h2", "h3", "h4", "h5", "h6", "head",
                "header", "hgroup", "hr", "html", "iframe", "img", "input", "keygen", "li", "link",
                "listing", "main", "marquee", "menu", "meta", "nav", "noembed", "noframes",
                "noscript", "object", "ol", "p", "param", "plaintext", "pre", "script", "search",
                "section", "select", "source", "style", "summary", "table", "tbody", "td",
                "template", "textarea", "tfoot", "th", "thead", "title", "tr", "track", "ul", "wbr",
                "xmp",
            ],
        ).contains(e.name),
        _ => foreign_special(e),
    }
}

/// The special elements outside HTML, which also end most scopes.
pub open spec fn foreign_special(e: Element) -> bool {
    match e.namespace {
        Namespace::Html => false,
        Namespace::MathMl => names(seq!["mi", "mo", "mn", "ms", "mtext", "annotation-xml"]).contains(
            e.name,
        ),
        Namespace::Svg => names(seq!["foreignObject", "desc", "title"]).contains(e.name),
    }
}

/// `e` ends the scope `s`: it is one of its element types.
pub open spec fn ends_scope(s: Scope, e: Element) -> bool {
    let default = foreign_special(e) || html_in(
        e,
        names(
            seq![
                "applet", "caption", "html", "table", "td", "th", "marquee", "object", "select",
                "template",
            ],
        ),
    );
    match s {
        Scope::Default => default,
        Scope::ListItem => default || html_in(e, names(seq!["ol", "ul"])),
        Scope::Button => default || html_in(e, names(seq!["button"])),
        Scope::Table => html_in(e, names(seq!["html", "table", "template"])),
    }
}

/// The elements whose end tags are implied (§13.2.6.3).
pub open spec fn implied() -> Seq<Seq<u32>> {
    names(seq!["dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc"])
}

/// The elements whose end tags are implied "thoroughly".
pub open spec fn thoroughly_implied() -> Seq<Seq<u32>> {
    names(
        seq![
            "caption", "colgroup", "dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt",
            "rtc", "tbody", "td", "tfoot", "th", "thead", "tr",
        ],
    )
}

/// "A node is a MathML text integration point" (§13.2.6).
pub open spec fn mathml_text(e: Element) -> bool {
    e.namespace == Namespace::MathMl && names(seq!["mi", "mo", "mn", "ms", "mtext"]).contains(e.name)
}

/// "A node is an HTML integration point" (§13.2.6).
pub open spec fn html_integration(e: Element) -> bool {
    match e.namespace {
        Namespace::Html => false,
        Namespace::MathMl => e.name == str("annotation-xml") && match value(e.attributes, "encoding") {
            Some(v) => same_ignoring_case(v, str("text/html")) || same_ignoring_case(
                v,
                str("application/xhtml+xml"),
            ),
            None => false,
        },
        Namespace::Svg => names(seq!["foreignObject", "desc", "title"]).contains(e.name),
    }
}

/// One of the first `n` attributes of `b` has the namespace, name and value of `a`.
pub open spec fn has_attribute(b: Seq<NodeAttribute>, n: nat, a: NodeAttribute) -> bool
    decreases n,
{
    n != 0 && n <= b.len() && (b[n - 1] == a || has_attribute(b, (n - 1) as nat, a))
}

/// Each of the first `n` attributes of `a` is one of `b`'s.
pub open spec fn attributes_in(a: Seq<NodeAttribute>, n: nat, b: Seq<NodeAttribute>) -> bool
    decreases n,
{
    n == 0 || n > a.len() || (has_attribute(b, b.len(), a[n - 1]) && attributes_in(a, (n - 1) as nat, b))
}

/// "Have the same tag name, namespace, and attributes", in any order.
pub open spec fn same_element(a: Element, b: Element) -> bool {
    a.name == b.name && a.namespace == b.namespace && a.attributes.len() == b.attributes.len()
        && attributes_in(a.attributes, a.attributes.len(), b.attributes)
}

/// Where `x` is among the first `n` entries of `s`, looking from the end.
pub open spec fn entry_of(s: Seq<Entry>, n: nat, x: nat) -> Option<nat>
    decreases n,
{
    if n == 0 || n > s.len() {
        None
    } else if s[n - 1] == Entry::Element(x) {
        Some((n - 1) as nat)
    } else {
        entry_of(s, (n - 1) as nat, x)
    }
}

/// Where `x` is among the first `n` nodes of the stack `s`, looking from the end.
pub open spec fn open_at(s: Seq<nat>, n: nat, x: nat) -> Option<nat>
    decreases n,
{
    if n == 0 || n > s.len() {
        None
    } else if s[n - 1] == x {
        Some((n - 1) as nat)
    } else {
        open_at(s, (n - 1) as nat, x)
    }
}

/// The last of the first `n` of `s` that is for the template `id`.
pub open spec fn patch_of(s: Seq<Patch>, n: nat, id: nat) -> Option<Patch>
    decreases n,
{
    if n == 0 || n > s.len() {
        None
    } else if s[n - 1].template == id {
        Some(s[n - 1])
    } else {
        patch_of(s, (n - 1) as nat, id)
    }
}

/// A start tag token without attributes.
pub open spec fn bare(name: &'static str) -> Tag {
    Tag { name: str(name), self_closing: false, attributes: Seq::empty() }
}

/// The tag name of `tag` "is one of" `set`.
pub open spec fn among(tag: Tag, set: Seq<&'static str>) -> bool {
    names(set).contains(tag.name)
}

/// The start tags that belong in the head, which other insertion modes process "using the rules for the
/// "in head" insertion mode".
pub open spec fn head_elements() -> Seq<&'static str> {
    seq![
        "base", "basefont", "bgsound", "link", "meta", "noframes", "script", "style", "template",
        "title",
    ]
}

/// The value of the attribute `name` of a token.
pub open spec fn token_value(tag: Tag, name: &'static str) -> Option<Seq<u32>> {
    value(adjusted(Namespace::Html, tag.attributes), name)
}

impl Builder {
    // The parser itself.

    /// The standard asks for something that is not there.
    pub open spec fn fail(self) -> Builder {
        Builder { broken: true, ..self }
    }

    pub open spec fn switch(self, m: Mode) -> Builder {
        Builder { mode: m, ..self }
    }

    /// "Set the original insertion mode to the current insertion mode", and switch to `m`.
    pub open spec fn switch_for_now(self, m: Mode) -> Builder {
        Builder { original_mode: self.mode, mode: m, ..self }
    }

    /// "Switch the tokenizer to" the state `s`.
    pub open spec fn switch_tokenizer(self, s: State) -> Builder {
        Builder { tokenizer: self.tokenizer.switch(s), ..self }
    }

    /// "Reprocess the token": it goes through the tree construction dispatcher again.
    pub open spec fn reprocess(self, t: Token) -> Builder {
        Builder { again: Some(t), ..self }
    }

    /// "Stop parsing".
    pub open spec fn stop(self) -> Builder {
        Builder { stopped: true, ..self }
    }

    /// "Set the frameset-ok flag to "not ok"".
    pub open spec fn frameset_not_ok(self) -> Builder {
        Builder { frameset_ok: false, ..self }
    }

    /// "Acknowledge the token's self-closing flag, if it is set".
    pub open spec fn acknowledge(self) -> Builder {
        Builder { acknowledged: true, ..self }
    }

    // Errors.

    /// A parse error in the current insertion mode.
    pub open spec fn error(self, kind: Kind) -> Builder {
        Builder { errors: self.errors.push(TreeError { place: Place::Mode(self.mode), kind }), ..self }
    }

    pub open spec fn error_if(self, b: bool, kind: Kind) -> Builder {
        if b {
            self.error(kind)
        } else {
            self
        }
    }

    /// "Parse error", because of the token `t`, in foreign content.
    pub open spec fn unexpected_in_foreign(self, t: Token) -> Builder {
        Builder {
            errors: self.errors.push(TreeError { place: Place::ForeignContent, kind: Kind::of(t) }),
            ..self
        }
    }

    /// "Parse error", because of the token `t`.
    pub open spec fn unexpected(self, t: Token) -> Builder {
        self.error(Kind::of(t))
    }

    // The stack of open elements.

    /// `id` is open: it is on the stack.
    pub open spec fn is_open(self, id: nat) -> bool {
        open_at(self.open, self.open.len(), id) is Some
    }

    /// The current node is an HTML element with one of the names `set`.
    pub open spec fn current_is(self, set: Seq<Seq<u32>>) -> bool {
        self.open.len() > 0 && self.nodes.is_html(self.open.last(), set)
    }

    /// The adjusted current node: the fragment context element if only the root is open, and otherwise
    /// the current node.
    pub open spec fn adjusted_current(self) -> Option<Element> {
        if self.context is Some && self.open.len() == 1 {
            self.context
        } else if self.open.len() > 0 {
            self.nodes.element(self.open.last())
        } else {
            None
        }
    }

    /// How the node `id` patches the tree, if it is a `template` element that does.
    pub open spec fn patch(self, id: nat) -> Option<Patch> {
        if self.nodes.is_html(id, names(seq!["template"])) {
            patch_of(self.patches, self.patches.len(), id)
        } else {
            None
        }
    }

    /// The "parser namespace" (§13.2.4.2) of the adjusted current node: for a template, its template
    /// content namespace.
    pub open spec fn current_namespace(self) -> Option<Namespace> {
        match self.adjusted_current() {
            Some(e) => if self.context is Some && self.open.len() == 1 {
                Some(e.namespace)
            } else {
                match self.patch(self.open.last()) {
                    Some(p) => Some(p.namespace),
                    None => Some(e.namespace),
                }
            },
            None => None,
        }
    }

    /// The fragment context element is an HTML element with one of the names `set`.
    pub open spec fn context_is(self, set: Seq<Seq<u32>>) -> bool {
        match self.context {
            Some(e) => html_in(e, set),
            None => false,
        }
    }

    pub open spec fn push(self, id: nat) -> Builder {
        Builder { open: self.open.push(id), ..self }
    }

    /// "Pop the current node off the stack of open elements": "remove an element from the stack of open
    /// elements", and "finish parsing the children".
    pub open spec fn pop(self) -> Builder {
        if self.open.len() > 0 {
            Builder { open: self.open.drop_last(), ..self }.finish(self.open.last())
        } else {
            self.fail()
        }
    }

    /// "Pop the current node (which will be the … element)".
    pub open spec fn pop_the(self, name: &'static str) -> Builder {
        if self.current_is(names(seq![name])) {
            self.pop()
        } else {
            self.fail()
        }
    }

    /// "Remove an element from the stack of open elements given" `id`, if it is there.
    pub open spec fn close(self, id: nat) -> Builder {
        match open_at(self.open, self.open.len(), id) {
            Some(i) => Builder { open: self.open.remove(i as int), ..self }.finish(id),
            None => self,
        }
    }

    /// Popping leaves one open element less, so the loops that pop come to an end.
    pub(crate) proof fn pop_ends(self)
        ensures
            self.open.len() > 0 ==> self.pop().open.len() < self.open.len(),
    {
        if self.open.len() > 0 {
            crate::interp::copies::lemma_finish(Builder { open: self.open.drop_last(), ..self }, self.open.last());
        }
    }

    #[via_fn]
    proof fn pop_until_ends(self, set: Seq<Seq<u32>>) {
        self.pop_ends();
    }

    #[via_fn]
    proof fn pop_to_ends(self, n: nat) {
        self.pop_ends();
    }

    #[via_fn]
    proof fn clear_back_to_ends(self, set: Seq<Seq<u32>>) {
        self.pop_ends();
    }

    #[via_fn]
    proof fn pop_while_ends(self, set: Seq<Seq<u32>>, except: Seq<Seq<u32>>) {
        self.pop_ends();
    }

    /// "Repeatedly pop the current node off the stack of open elements until" an HTML element with one of
    /// the names `set` "has been popped".
    pub open spec fn pop_until(self, set: Seq<Seq<u32>>) -> Builder
        decreases self.open.len() via Self::pop_until_ends
    {
        if self.open.len() == 0 {
            self.fail()
        } else if self.current_is(set) {
            self.pop()
        } else {
            self.pop().pop_until(set)
        }
    }

    /// Pops nodes until only the first `n` are left.
    pub open spec fn pop_to(self, n: nat) -> Builder
        decreases self.open.len() via Self::pop_to_ends
    {
        if n > self.open.len() {
            self.fail()
        } else if n == self.open.len() {
            self
        } else {
            self.pop().pop_to(n)
        }
    }

    /// "Clear the stack back to a table context", and to a table body or row context: "while the current
    /// node is not" one of the names `set`, "pop the current node".
    pub open spec fn clear_back_to(self, set: Seq<Seq<u32>>) -> Builder
        decreases self.open.len() via Self::clear_back_to_ends
    {
        if self.open.len() == 0 {
            self.fail()
        } else if self.current_is(set) {
            self
        } else {
            self.pop().clear_back_to(set)
        }
    }

    /// "While the current node is" one of the names `set`, and none of `except`, "pop the current node".
    pub open spec fn pop_while(self, set: Seq<Seq<u32>>, except: Seq<Seq<u32>>) -> Builder
        decreases self.open.len() via Self::pop_while_ends
    {
        if self.open.len() > 0 && self.current_is(set) && !self.current_is(except) {
            self.pop().pop_while(set, except)
        } else {
            self
        }
    }

    /// "Generate implied end tags", "except for" the elements `except`.
    pub open spec fn implied_end_tags(self, except: Seq<Seq<u32>>) -> Builder {
        self.pop_while(implied(), except)
    }

    /// "If the current node is not" one of the elements `set`, "then this is a parse error".
    pub open spec fn expect_current(self, set: Seq<Seq<u32>>) -> Builder {
        self.error_if(!self.current_is(set), Kind::ElementNotClosed)
    }

    /// Among the first `n` nodes of the stack, the last that is one of the elements `set`, or that ends
    /// the scope `s`, is one of the elements `set`.
    pub open spec fn has_from(self, n: nat, set: Seq<Seq<u32>>, s: Scope) -> bool
        decreases n,
    {
        if n == 0 || n > self.open.len() {
            false
        } else {
            match self.nodes.element(self.open[n - 1]) {
                Some(e) => html_in(e, set) || (!ends_scope(s, e) && self.has_from(
                    (n - 1) as nat,
                    set,
                    s,
                )),
                None => false,
            }
        }
    }

    /// "The stack of open elements has" one of the elements `set` in the scope `s`.
    pub open spec fn has(self, set: Seq<Seq<u32>>, s: Scope) -> bool {
        self.has_from(self.open.len(), set, s)
    }

    /// The same for the node `id`.
    pub open spec fn has_node_from(self, n: nat, id: nat) -> bool
        decreases n,
    {
        if n == 0 || n > self.open.len() {
            false
        } else {
            self.open[n - 1] == id || match self.nodes.element(self.open[n - 1]) {
                Some(e) => !ends_scope(Scope::Default, e) && self.has_node_from((n - 1) as nat, id),
                None => false,
            }
        }
    }

    /// "The stack of open elements has" `id` "in scope".
    pub open spec fn has_node(self, id: nat) -> bool {
        self.has_node_from(self.open.len(), id)
    }

    /// Among the first `n` nodes of the stack, where the last is that is one of the elements `set`.
    pub open spec fn last_open(self, n: nat, set: Seq<Seq<u32>>) -> Option<nat>
        decreases n,
    {
        if n == 0 || n > self.open.len() {
            None
        } else if self.nodes.is_html(self.open[n - 1], set) {
            Some((n - 1) as nat)
        } else {
            self.last_open((n - 1) as nat, set)
        }
    }

    /// "There is a template element on the stack of open elements".
    pub open spec fn has_template(self) -> bool {
        self.last_open(self.open.len(), names(seq!["template"])) is Some
    }

    /// "An HTML parser is parsing template contents" (§13.2.4.4).
    pub open spec fn in_template_contents(self) -> bool {
        self.has_template() || self.context_is(names(seq!["template"]))
    }

    /// One of the first `n` nodes of the stack is none of the elements `set`.
    pub open spec fn other_open(self, n: nat, set: Seq<Seq<u32>>) -> bool
        decreases n,
    {
        n != 0 && n <= self.open.len() && (!self.nodes.is_html(self.open[n - 1], set)
            || self.other_open((n - 1) as nat, set))
    }

    /// "If the stack of open elements has a p element in button scope, then close a p element".
    pub open spec fn close_p_in_scope(self) -> Builder {
        if self.has(names(seq!["p"]), Scope::Button) {
            self.close_p()
        } else {
            self
        }
    }

    /// "Close a p element" (§13.2.6.4.7).
    pub open spec fn close_p(self) -> Builder {
        self.close_element(names(seq!["p"]), names(seq!["p"]))
    }

    /// The three steps that close an element in many places: "generate implied end tags", except for
    /// `except`; "if the current node is not" one of the elements `set`, "then this is a parse error";
    /// pop until one has been popped.
    pub open spec fn close_element(self, set: Seq<Seq<u32>>, except: Seq<Seq<u32>>) -> Builder {
        self.implied_end_tags(except).expect_current(set).pop_until(set)
    }

    // The insertion mode.

    /// "Reset the insertion mode appropriately" (§13.2.4.1), from the node `n - 1` of the stack down.
    pub open spec fn reset_from(self, n: nat) -> Builder
        decreases n,
    {
        if n == 0 || n > self.open.len() {
            self.fail()
        } else {
            let last = n == 1;
            let node = if last && self.context is Some {
                self.context
            } else {
                self.nodes.element(self.open[n - 1])
            };
            match node {
                None => self.fail(),
                Some(e) => if html_in(e, names(seq!["td", "th"])) && !last {
                    self.switch(Mode::InCell)
                } else if html_in(e, names(seq!["tr"])) {
                    self.switch(Mode::InRow)
                } else if html_in(e, names(seq!["tbody", "thead", "tfoot"])) {
                    self.switch(Mode::InTableBody)
                } else if html_in(e, names(seq!["caption"])) {
                    self.switch(Mode::InCaption)
                } else if html_in(e, names(seq!["colgroup"])) {
                    self.switch(Mode::InColumnGroup)
                } else if html_in(e, names(seq!["table"])) {
                    self.switch(Mode::InTable)
                } else if html_in(e, names(seq!["template"])) {
                    // "The current template insertion mode".
                    if self.template_modes.len() > 0 {
                        self.switch(self.template_modes.last())
                    } else {
                        self.fail()
                    }
                } else if html_in(e, names(seq!["head"])) && !last {
                    self.switch(Mode::InHead)
                } else if html_in(e, names(seq!["body"])) {
                    self.switch(Mode::InBody)
                } else if html_in(e, names(seq!["frameset"])) {
                    self.switch(Mode::InFrameset)
                } else if html_in(e, names(seq!["html"])) {
                    self.switch(
                        if self.head is None {
                            Mode::BeforeHead
                        } else {
                            Mode::AfterHead
                        },
                    )
                } else if last {
                    self.switch(Mode::InBody)
                } else {
                    self.reset_from((n - 1) as nat)
                },
            }
        }
    }

    pub open spec fn reset_mode(self) -> Builder {
        self.reset_from(self.open.len())
    }

    /// "Push" `m` "onto the stack of template insertion modes".
    pub open spec fn push_template_mode(self, m: Mode) -> Builder {
        Builder { template_modes: self.template_modes.push(m), ..self }
    }

    /// "Pop the current template insertion mode off the stack of template insertion modes".
    pub open spec fn pop_template_mode(self) -> Builder {
        if self.template_modes.len() > 0 {
            Builder { template_modes: self.template_modes.drop_last(), ..self }
        } else {
            self.fail()
        }
    }

    /// The steps that close a template, at its end tag and at the end of the file: "repeatedly pop the
    /// current node off the stack of open elements until a template element has been popped. Clear the
    /// list of active formatting elements up to the last marker. Pop the current template insertion mode
    /// off the stack of template insertion modes. Reset the insertion mode appropriately."
    pub open spec fn close_template(self) -> Builder {
        self.pop_until(names(seq!["template"])).clear_formatting().pop_template_mode().reset_mode()
    }

    // Creating and inserting nodes.

    /// "The appropriate place for inserting a node" (§13.2.6.1), with the target `target`.
    pub open spec fn place_for(self, target: nat) -> Option<Location> {
        if self.foster_parenting && self.nodes.is_html(
            target,
            names(seq!["table", "tbody", "tfoot", "thead", "tr"]),
        ) {
            match self.last_open(self.open.len(), names(seq!["template", "table"])) {
                // "Return (the first element in the stack of open elements (the html element), null)".
                None => if self.open.len() > 0 {
                    Some(Location { parent: self.open[0], before: None })
                } else {
                    None
                },
                Some(i) => {
                    let last = self.open[i as int];
                    if self.nodes.is_html(last, names(seq!["template"])) {
                        self.inside_of(last, None)
                    } else {
                        match self.nodes.parent(last) {
                            Some(p) => self.inside_of(p, Some(last)),
                            // "The element immediately above lastTemplateOrTable in the stack".
                            None => if i > 0 {
                                self.inside_of(self.open[i - 1], None)
                            } else {
                                None
                            },
                        }
                    }
                },
            }
        } else {
            self.inside_of(target, None)
        }
    }

    /// The last steps of the same algorithm: what goes into a `template` element goes into its contents, or,
    /// if it patches the tree, before its end marker, or to the end of its insertion target if it has no end
    /// marker, or none there any more.
    pub open spec fn inside_of(self, target: nat, before: Option<nat>) -> Option<Location> {
        if self.nodes.is_html(target, names(seq!["template"])) {
            match (self.patch(target), self.nodes.element(target)) {
                (Some(p), _) => Some(
                    Location {
                        parent: p.target,
                        before: match p.end {
                            Some(end) if self.nodes.parent(end) == Some(p.target) => Some(end),
                            _ => None,
                        },
                    },
                ),
                (None, Some(Element { content: Some(c), .. })) => Some(
                    Location { parent: c, before: None },
                ),
                _ => None,
            }
        } else {
            Some(Location { parent: target, before })
        }
    }

    /// The same, with no "override target": the target is the current node.
    pub open spec fn place(self) -> Option<Location> {
        if self.open.len() > 0 {
            self.place_for(self.open.last())
        } else {
            None
        }
    }

    /// "Create an element for a token" (§13.2.6.1). It is the node `nodes.at.len()`, from before. The
    /// contents of a `template` element are the node after it.
    pub open spec fn create_element(self, namespace: Namespace, name: Seq<u32>, a: Seq<NodeAttribute>) -> Builder {
        let id = self.nodes.at.len();
        let template = namespace == Namespace::Html && name == str("template");
        let e = Element {
            namespace,
            name,
            attributes: a,
            content: if template {
                Some(id + 1)
            } else {
                None
            },
        };
        let nodes = self.nodes.create(NodeData::Element(e));
        Builder {
            nodes: if template {
                nodes.create(NodeData::Fragment { host: id })
            } else {
                nodes
            },
            selects: self.selects.created(e, id),
            ..self
        }.error_if(wrong_namespace(e, a.len(), false), Kind::WrongNamespace).error_if(
            wrong_namespace(e, a.len(), true),
            Kind::WrongNamespace,
        )
    }

    /// "Insert an element at the adjusted insertion location" (§13.2.6.1), for the element `id`, which
    /// is new: it has no parent, and is an ancestor of nothing.
    pub open spec fn insert_element(self, id: nat, l: Option<Location>) -> Builder {
        match l {
            None => self.fail(),
            Some(l) => if self.nodes.full_document(l.parent) {
                self
            } else {
                self.insert_node(id, l)
            },
        }
    }

    /// Creates an element, inserts it at the appropriate place, and pushes it onto the stack.
    pub open spec fn insert(self, namespace: Namespace, name: Seq<u32>, a: Seq<NodeAttribute>) -> Builder {
        let id = self.nodes.at.len();
        self.create_element(namespace, name, a).insert_element(id, self.place()).push(id)
    }

    /// "Create an element for the token in the HTML namespace".
    pub open spec fn create_html(self, tag: Tag) -> Builder {
        self.create_element(Namespace::Html, tag.name, adjusted(Namespace::Html, tag.attributes))
    }

    /// "Insert an HTML element for the token". The element is the current node after this.
    pub open spec fn insert_html(self, tag: Tag) -> Builder {
        self.insert(Namespace::Html, tag.name, adjusted(Namespace::Html, tag.attributes))
    }

    /// "Insert an HTML element for a … start tag token with no attributes".
    pub open spec fn insert_bare(self, name: &'static str) -> Builder {
        self.insert_html(bare(name))
    }

    /// "Insert an HTML element for the token. Immediately pop the current node off the stack of open
    /// elements. Acknowledge the token's self-closing flag, if it is set."
    pub open spec fn insert_void(self, tag: Tag) -> Builder {
        self.insert_html(tag).pop().acknowledge()
    }

    /// "Insert a foreign element for the token, with" the namespace `ns`, after its attributes have been
    /// adjusted; and if the token is self-closing, "pop the current node" and "acknowledge".
    pub open spec fn insert_foreign(self, ns: Namespace, name: Seq<u32>, tag: Tag) -> Builder {
        let b = self.insert(ns, name, adjusted(ns, tag.attributes));
        if tag.self_closing {
            b.pop().acknowledge()
        } else {
            b
        }
    }

    /// "Insert a character" (§13.2.6.1).
    pub open spec fn insert_character(self, c: u32) -> Builder {
        match self.place() {
            // "The DOM will not let Document nodes have Text node children". The current node is an
            // element, so this is never one.
            Some(l) => Builder { nodes: self.nodes.insert_character(l, c), ..self },
            None => self.fail(),
        }
    }

    /// "Insert a comment", or a processing instruction, at `l`.
    pub open spec fn insert_misc(self, t: Token, l: Option<Location>) -> Builder {
        let id = self.nodes.at.len();
        match (t, l) {
            (Token::Comment(s), Some(l)) => Builder {
                nodes: self.nodes.create(NodeData::Comment(s)).insert(id, l),
                ..self
            },
            (Token::ProcessingInstruction { target, data }, Some(l)) => Builder {
                nodes: self.nodes.create(NodeData::ProcessingInstruction { target, data }).insert(id, l),
                ..self
            },
            _ => self.fail(),
        }
    }

    /// "Insert a comment", or a processing instruction.
    pub open spec fn insert_misc_here(self, t: Token) -> Builder {
        self.insert_misc(t, self.place())
    }

    /// "Insert a comment", or a processing instruction, "given (the Document object, null)".
    pub open spec fn insert_misc_in_document(self, t: Token) -> Builder {
        self.insert_misc(t, Some(Location { parent: 0, before: None }))
    }

    /// The generic raw text and RCDATA element parsing algorithms (§13.2.6.2), and the same steps for a
    /// `script`: the tokenizer reads what follows in the state `s`.
    pub open spec fn insert_text_element(self, tag: Tag, s: State) -> Builder {
        self.insert_html(tag).switch_tokenizer(s).switch_for_now(Mode::Text)
    }

    // The list of active formatting elements (§13.2.4.3).

    pub open spec fn insert_marker(self) -> Builder {
        Builder { formatting: self.formatting.push(Entry::Marker), ..self }
    }

    /// The places, among the first `n` entries and after the last marker there, of the elements that are
    /// the same as `e`.
    pub open spec fn same_entries(self, n: nat, e: Element) -> Seq<nat>
        decreases n,
    {
        if n == 0 || n > self.formatting.len() {
            Seq::empty()
        } else {
            match self.formatting[n - 1] {
                Entry::Marker => Seq::empty(),
                Entry::Element(x) => {
                    let s = self.same_entries((n - 1) as nat, e);
                    match self.nodes.element(x) {
                        Some(f) if same_element(f, e) => s.push((n - 1) as nat),
                        _ => s,
                    }
                },
            }
        }
    }

    /// "Push onto the list of active formatting elements" the current node, which was just inserted.
    pub open spec fn push_formatting(self) -> Builder {
        if self.open.len() == 0 {
            self.fail()
        } else {
            let id = self.open.last();
            match self.nodes.element(id) {
                None => self.fail(),
                Some(e) => {
                    let same = self.same_entries(self.formatting.len(), e);
                    let formatting = if same.len() >= 3 {
                        self.formatting.remove(same[0] as int)
                    } else {
                        self.formatting
                    };
                    Builder { formatting: formatting.push(Entry::Element(id)), ..self }
                },
            }
        }
    }

    /// Of the first `n` entries, how many come before the ones to reconstruct: up to and with the last
    /// that is a marker or is open.
    pub open spec fn settled(self, n: nat) -> nat
        decreases n,
    {
        if n == 0 || n > self.formatting.len() {
            0
        } else {
            match self.formatting[n - 1] {
                Entry::Marker => n,
                Entry::Element(x) => if self.is_open(x) {
                    n
                } else {
                    self.settled((n - 1) as nat)
                },
            }
        }
    }

    /// Creates the last `n` entries again: "insert an HTML element for the token for which the element
    /// entry was created", and "replace the entry".
    pub open spec fn reopen(self, n: nat) -> Builder
        decreases n,
    {
        if n == 0 {
            self
        } else if n > self.formatting.len() {
            self.fail()
        } else {
            let i = self.formatting.len() - n;
            match self.formatting[i] {
                Entry::Element(x) => match self.nodes.element(x) {
                    Some(e) => {
                        let id = self.nodes.at.len();
                        let b = self.insert(Namespace::Html, e.name, e.attributes);
                        Builder {
                            formatting: self.formatting.update(i, Entry::Element(id)),
                            ..b
                        }.reopen((n - 1) as nat)
                    },
                    None => self.fail(),
                },
                Entry::Marker => self.fail(),
            }
        }
    }

    /// "Reconstruct the active formatting elements".
    pub open spec fn reconstruct(self) -> Builder {
        self.reopen((self.formatting.len() - self.settled(self.formatting.len())) as nat)
    }

    /// "Clear the list of active formatting elements up to the last marker".
    pub open spec fn clear_formatting(self) -> Builder
        decreases self.formatting.len(),
    {
        if self.formatting.len() == 0 {
            self
        } else {
            let b = Builder { formatting: self.formatting.drop_last(), ..self };
            if self.formatting.last() is Marker {
                b
            } else {
                b.clear_formatting()
            }
        }
    }

    /// "Remove" `id` "from the list of active formatting elements", if it is there.
    pub open spec fn forget(self, id: nat) -> Builder {
        match entry_of(self.formatting, self.formatting.len(), id) {
            Some(i) => Builder { formatting: self.formatting.remove(i as int), ..self },
            None => self,
        }
    }

    /// Among the first `n` entries, the last element after the last marker that has the name `name`.
    pub open spec fn formatting_named(self, n: nat, name: Seq<u32>) -> Option<nat>
        decreases n,
    {
        if n == 0 || n > self.formatting.len() {
            None
        } else {
            match self.formatting[n - 1] {
                Entry::Marker => None,
                Entry::Element(x) => if self.nodes.is_html(x, seq![name]) {
                    Some(x)
                } else {
                    self.formatting_named((n - 1) as nat, name)
                },
            }
        }
    }
}

/// One of the first `n` attributes of `e` is, if not `xlink`, an `xmlns` attribute in the XMLNS namespace
/// "whose value is not exactly the same as the element's namespace", or, if `xlink`, an `xmlns:xlink`
/// attribute there "whose value is not the XLink Namespace".
pub open spec fn wrong_namespace(e: Element, n: nat, xlink: bool) -> bool
    decreases n,
{
    if n == 0 || n > e.attributes.len() {
        false
    } else {
        let a = e.attributes[n - 1];
        let (name, right) = if xlink {
            (str("xlink"), str("http://www.w3.org/1999/xlink"))
        } else {
            (
                str("xmlns"),
                match e.namespace {
                    Namespace::Html => str("http://www.w3.org/1999/xhtml"),
                    Namespace::MathMl => str("http://www.w3.org/1998/Math/MathML"),
                    Namespace::Svg => str("http://www.w3.org/2000/svg"),
                },
            )
        };
        (a.namespace == AttributeNamespace::Xmlns && a.name == name && a.value != right)
            || wrong_namespace(e, (n - 1) as nat, xlink)
    }
}

} // verus!
