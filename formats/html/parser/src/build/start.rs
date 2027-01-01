//! What the run does with the tree builder: starting it, giving it a token, and seeing whether it is done.

use super::*;
use crate::tree_result::{ContextX, LimitsX};
use pruvo_html_spec::document::Limit;
#[cfg(verus_only)]
use pruvo_html_spec::document::{self, Limits, Outcome};
use pruvo_html_spec::outcome::Content;

verus! {

/// Why the parser stops.
#[derive(Clone, Copy)]
pub enum Halt {
    Tree,
    Limit(Limit),
}

/// The outcome of a parser that stops at `b`. At the end of the input, `<selectedcontent>` may still be filled.
pub open spec fn halt_view(h: Halt, b: Builder, l: Limits) -> Outcome {
    match h {
        Halt::Tree => {
            let d = document::the_end(b);
            if d.nodes.size > l.size {
                Outcome::Limit(Limit::TreeSize)
            } else {
                Outcome::Tree(document::tree_of(d))
            }
        },
        Halt::Limit(l) => Outcome::Limit(l),
    }
}

pub open spec fn limits_view(l: LimitsX) -> Limits {
    Limits { nesting: l.max_nesting as nat, size: l.max_size as nat }
}

/// Whether the parser stops at `b`.
pub open spec fn halts(b: Builder, l: Limits) -> Option<Halt> {
    if b.nodes.size > l.size {
        Some(Halt::Limit(Limit::TreeSize))
    } else if b.open.len() > l.nesting {
        Some(Halt::Limit(Limit::NestingDepth))
    } else if b.stopped {
        Some(Halt::Tree)
    } else {
        None
    }
}

/// Resetting the insertion mode leaves the form element pointer.
proof fn lemma_reset_form(b: Builder, n: nat)
    ensures
        b.reset_from(n) == (Builder { mode: b.reset_from(n).mode, broken: b.reset_from(n).broken, ..b }),
    decreases n,
{
    if n > 0 {
        lemma_reset_form(b, (n - 1) as nat);
    }
}

/// Resetting the insertion mode does not look at the limit.
proof fn lemma_reset_most(b: Builder, c: Builder, n: nat)
    requires
        c == (Builder { most: c.most, ..b }),
    ensures
        c.reset_from(n) == (Builder { most: c.most, ..b.reset_from(n) }),
{
    lemma_reset_form(b, n);
    lemma_reset_form(c, n);
    lemma_reset_same(b, c, n);
}

proof fn lemma_reset_same(b: Builder, c: Builder, n: nat)
    requires
        c == (Builder { most: c.most, ..b }),
    ensures
        c.reset_from(n).mode == b.reset_from(n).mode,
        c.reset_from(n).broken == b.reset_from(n).broken,
    decreases n,
{
    hide(html_in);
    hide(names);
    if n > 0 {
        lemma_reset_same(b, c, (n - 1) as nat);
    }
}

/// A page with nothing in it is a tree.
proof fn lemma_one_node(n: Nodes)
    requires
        n.at.len() == 1,
        n.at[0].parent is None,
        n.at[0].children.len() == 0,
        n.at[0].data is Document,
    ensures
        forest(n),
{
    reveal(forest);
    assert(pruvo_html_spec::interp::kin::ranks(n, seq![0nat]));
}

/// The spec's `fragment_start`, up to the root element.
spec fn with_root(b: Builder) -> Builder {
    let b = b.create_element(Namespace::Html, str("html"), Seq::empty());
    Builder { nodes: b.nodes.insert(1, Location { parent: 0, before: None }), ..b }.push(1)
}

/// The spec's `fragment_start`, in the order in which `new_fragment` does it.
proof fn lemma_fragment_start(c: document::Context, scripting: bool, a: Builder, b: Builder)
    requires
        a == (Builder {
            tokenizer: pruvo_html_spec::outcome::initial(
                pruvo_html_spec::outcome::Start {
                    content: document::fragment_content(c.element, scripting),
                    last_start_tag: None,
                    foreign: false,
                },
            ),
            context: Some(c.element),
            quirks: c.quirks,
            most: a.most,
            ..document::document_start(scripting)
        }),
        ({
            let r = with_root(a);
            let r = if html_in(c.element, names(seq!["template"])) {
                r.push_template_mode(Mode::InTemplate)
            } else {
                r
            };
            let r = r.reset_mode();
            b == if c.in_form || html_in(c.element, names(seq!["form"])) {
                Builder { form: Form::Outside, ..r }
            } else {
                r
            }
        }),
    ensures
        b == (Builder { tokenizer: b.tokenizer, most: a.most, ..document::fragment_start(c, scripting) }),
{
    hide(Builder::reset_from);
    let r = with_root(a);
    let r = if html_in(c.element, names(seq!["template"])) {
        r.push_template_mode(Mode::InTemplate)
    } else {
        r
    };
    lemma_reset_form(r, r.open.len());
    assert(r.form == Form::Null);
    lemma_reset_most(Builder { most: 0, ..r }, r, r.open.len());
    let f = document::fragment_start(c, scripting);
    assert(b.form == f.form);
    assert(b.nodes == f.nodes);
}

/// Where the tokenizer is at the start.
pub proof fn lemma_start_tokenizer(o: document::Options)
    ensures
        ({
            let s = document::start(o);
            let content = match s.context {
                Some(e) => document::fragment_content(e, s.scripting),
                None => Content::Data,
            };
            let start = pruvo_html_spec::outcome::Start { content, last_start_tag: None, foreign: false };
            &&& s.tokenizer == (Tokenizer {
                foreign: s.current_namespace() matches Some(ns) && ns != Namespace::Html,
                ..pruvo_html_spec::outcome::initial(start)
            })
            &&& s.tokenizer.emitted == Seq::<Token>::empty()
            &&& !s.stopped
            &&& s.scripting == o.scripting
        }),
{
    hide(Builder::reset_from);
    hide(document::fragment_content);
    if let Some(c) = o.fragment {
        let a = Builder {
            tokenizer: pruvo_html_spec::outcome::initial(
                pruvo_html_spec::outcome::Start {
                    content: document::fragment_content(c.element, o.scripting),
                    last_start_tag: None,
                    foreign: false,
                },
            ),
            context: Some(c.element),
            quirks: c.quirks,
            ..document::document_start(o.scripting)
        };
        let r = with_root(a);
        let r = if html_in(c.element, names(seq!["template"])) {
            r.push_template_mode(Mode::InTemplate)
        } else {
            r
        };
        lemma_reset_form(r, r.open.len());
    }
}

impl Bld {
    pub fn halts(&self, l: &LimitsX) -> (r: Option<Halt>)
        requires
            self.inv(),
        ensures
            r == halts(self.v(), limits_view(*l)),
    {
        if self.is_over(l.max_size) {
            Some(Halt::Limit(Limit::TreeSize))
        } else if self.open.len() > l.max_nesting {
            Some(Halt::Limit(Limit::NestingDepth))
        } else if self.stopped {
            Some(Halt::Tree)
        } else {
            None
        }
    }

    /// Before a token is processed, where the tokenizer is `t`.
    pub fn begin(&mut self, t: Ghost<Tokenizer>)
        requires
            old(self).inv(),
        ensures
            final(self).v() == (Builder {
                tokenizer: t@,
                skip_newline: false,
                acknowledged: false,
                again: None,
                ..old(self).v()
            }),
            final(self).inv(),
            final(self).again is No,
            final(self).tokenizer == t,
            final(self).used() == old(self).used(),
    {
        self.skip_newline = false;
        self.acknowledged = false;
        self.again = Again::No;
        self.state = None;
        self.tokenizer = t;
    }

    /// The state that the tokenizer is to switch to.
    pub fn new_state(&self) -> (r: Option<State>)
        ensures
            self.v().tokenizer == match r {
                Some(s) => self.tokenizer@.switch(s),
                None => self.tokenizer@,
            },
    {
        self.state
    }

    /// The token is to be processed again, and as `img`.
    pub fn is_again(&self) -> (r: Option<bool>)
        ensures
            match r {
                None => self.again is No && self.v().again is None,
                Some(false) => self.again matches Again::Same(t) && self.v().again == Some(t@),
                Some(true) => self.again matches Again::Image(t) && self.v().again == Some(t@),
            },
    {
        match self.again {
            Again::No => None,
            Again::Same(_) => Some(false),
            Again::Image(_) => Some(true),
        }
    }

    pub fn is_acknowledged(&self) -> (r: bool)
        ensures
            r == self.v().acknowledged,
    {
        self.acknowledged
    }

    pub fn skips_newline(&self) -> (r: bool)
        ensures
            r == self.v().skip_newline,
    {
        self.skip_newline
    }

    /// The parser namespace of the adjusted current node is that of SVG or MathML.
    pub fn is_foreign(&mut self) -> (r: bool)
        requires
            old(self).inv(),
        ensures
            r == (old(self).v().current_namespace() matches Some(ns) && ns != Namespace::Html),
            did(*old(self), *final(self), old(self).v(), 1),
    {
        !matches!(self.current_namespace(), None | Some(Namespace::Html))
    }

    /// The tree builder before the first token of a document.
    #[allow(clippy::vec_init_then_push)]
    pub fn new(scripting: bool, most: usize) -> (b: Bld)
        ensures
            b.v() == (Builder { tokenizer: b.v().tokenizer, most: most as nat, ..document::document_start(scripting) }),
            b.state is None,
            b.inv(),
            b.used() <= 1,
    {
        let mut nodes = NodesX { at: Vec::new(), size: 0, over: false, full: Ghost(0) };
        proof {
            assert(nodes.v().at =~= Seq::empty());
        }
        let Ghost(c) = nodes.create(NodeDataX::Document);
        let mut opened: Vec<bool> = Vec::new();
        opened.push(false);
        let mut listed: Vec<bool> = Vec::new();
        listed.push(false);
        let mut selects = SelectsX::new();
        proof {
            assert(selects.inv(0));
        }
        let Ghost(d) = selects.grow(false);
        let ghost t: Tokenizer = arbitrary();
        let b = Bld {
            nodes,
            open: Vec::new(),
            aside: Vec::new(),
            formatting: Vec::new(),
            opened,
            listed,
            mode: Mode::Initial,
            original_mode: Mode::Initial,
            template_modes: Vec::new(),
            patches: Vec::new(),
            markers: Vec::new(),
            head: None,
            form: FormX::Null,
            frameset_ok: true,
            foster_parenting: false,
            scripting,
            context: None,
            quirks: Quirks::No,
            table_characters: Vec::new(),
            skip_newline: false,
            acknowledged: false,
            again: Again::No,
            errors: Vec::new(),
            stopped: false,
            selects,
            most,
            state: None,
            tokenizer: Ghost(t),
            broken: Ghost(false),
            cost: Ghost((c + d + 2) as nat),
            ops: Ghost(1),
        };
        proof {
            reveal(context_size);
            let v = b.v();
            assert(b.nodes.v().at[0].children.len() == 0);
            assert(b.nodes.v().at[0] == node_view(b.nodes.at@[0]));
            assert(v.open =~= Seq::empty());
            assert(v.formatting =~= Seq::empty());
            assert(v.template_modes =~= Seq::empty());
            assert(v.patches =~= Seq::empty());
            crate::patch::lemma_marked_none(b.nodes.v(), b.markers@);
            assert(v.table_characters =~= Seq::empty());
            assert(v.errors =~= Seq::empty());
            assert(b.stack() =~= Seq::empty());
            assert(elements(b.formatting@) =~= Seq::empty());
            assert(b.nodes.inv());
            assert(b.selects.inv(1));
            lemma_one_node(b.nodes.v());
            assert(brief(b.nodes.v(), b.ops@));
            assert(b.shaped());
            let u = b.unit() as int;
            assert(WORK_C * ((1 + b.selects.turns@) * u) >= WORK_C * u) by (nonlinear_arith)
                requires
                    u >= 1,
                    b.selects.turns@ >= 0,
                    WORK_C == 100_000,
            ;
            assert(c + d + 2 <= WORK_C * u);
            assert(b.priced());
        }
        b
    }

    /// The tree builder before the first token of a fragment.
    #[verifier::rlimit(60)]
    pub fn new_fragment(x: &ContextX, scripting: bool, most: usize) -> (b: Bld)
        ensures
            ({
                let c = document::Context {
                    element: Element {
                        namespace: x.namespace,
                        name: x.name@,
                        attributes: attributes_view(x.attributes@),
                        content: None,
                    },
                    in_form: x.in_form,
                    quirks: x.quirks,
                };
                b.v() == (Builder { tokenizer: b.v().tokenizer, most: most as nat, ..document::fragment_start(c, scripting) })
            }),
            b.inv(),
            b.used() <= 200 + attributes_size(attributes_view(x.attributes@)) + x.name@.len(),
    {
        hide(with_root);
        hide(Builder::reset_from);
        hide(document::fragment_start);
        hide(document::fragment_content);
        hide(pruvo_html_spec::outcome::initial);
        let mut b = Bld::new(scripting, most);
        let (name, Ghost(c)) = copy(&x.name);
        let (attributes, Ghost(d)) = copy_attributes(&x.attributes);
        let ghost z = attributes_size(attributes_view(x.attributes@));
        proof {
            let (k, u) = ((z + x.name@.len() + 1) as int, b.unit() as int);
            assert(c + d <= 20 * k);
            assert(WORK_C * (k * u) >= 20 * k) by (nonlinear_arith)
                requires
                    k >= 1,
                    u >= 1,
                    WORK_C == 100_000,
            ;
        }
        b.pay(Ghost((c + d) as nat), Ghost((z + x.name@.len() + 1) as nat));
        b.context = Some(ElementX { namespace: x.namespace, name, attributes, content: None });
        b.quirks = x.quirks;
        let ghost e = Element {
            namespace: x.namespace,
            name: x.name@,
            attributes: attributes_view(x.attributes@),
            content: None,
        };
        let ghost t = pruvo_html_spec::outcome::initial(
            pruvo_html_spec::outcome::Start {
                content: document::fragment_content(e, scripting),
                last_start_tag: None,
                foreign: false,
            },
        );
        b.tokenizer = Ghost(t);
        proof {
            reveal(context_size);
        }
        assert(b.v().context == Some(e));
        assert(b.v() == Builder { tokenizer: t, context: Some(e), quirks: x.quirks, most: most as nat, ..document::document_start(scripting) });
        let is_template = b.context_is(&Set::Words(words!["template"]));
        let is_form = b.context_is(&Set::Words(words!["form"]));
        assert(is_template == html_in(e, names(seq!["template"])));
        assert(is_form == html_in(e, names(seq!["form"])));
        let ghost b0 = b.v();
        b.insert_root();
        if is_template {
            b.push_template_mode(Mode::InTemplate);
        }
        b.reset_mode();
        if x.in_form || is_form {
            b.set_form(FormX::Outside);
        }
        proof {
            lemma_fragment_start(document::Context { element: e, in_form: x.in_form, quirks: x.quirks }, scripting, b0, b.v());
        }
        b
    }

    /// The tree, with the errors of the tokenizer `k`.
    pub fn finish(self, k: crate::tok::Tok) -> (r: crate::tree_result::TreeX)
        requires
            self.inv(),
            self.v().nodes.size <= usize::MAX,
        ensures
            crate::tree_result::tree_view(r) == document::tree_of(crate::run::whole(k, self, seq![])),
    {
        let root = if self.context.is_some() {
            1
        } else {
            0
        };
        crate::tree_result::TreeX {
            nodes: self.nodes.at,
            root,
            quirks: self.quirks,
            errors: k.errors,
            tree_errors: self.errors,
            size: self.nodes.size,
            copied: self.selects.copied,
            turns: self.selects.turns,
        }
    }

    /// What the text of the fragment is, by the element it goes into.
    pub fn content(&mut self) -> (r: Content)
        requires
            old(self).inv(),
        ensures
            r == match old(self).v().context {
                Some(e) => document::fragment_content(e, old(self).v().scripting),
                None => Content::Data,
            },
            did(*old(self), *final(self), old(self).v(), 6),
    {
        if self.context.is_none() {
            return Content::Data;
        }
        if self.context_is(&Set::Words(words!["title", "textarea"])) {
            Content::Rcdata
        } else if self.context_is(&Set::Words(words!["style", "xmp", "iframe", "noembed", "noframes"])) {
            Content::Rawtext
        } else if self.context_is(&Set::Words(words!["script"])) {
            Content::ScriptData
        } else if self.context_is(&Set::Words(words!["noscript"])) && self.scripting {
            Content::Rawtext
        } else if self.context_is(&Set::Words(words!["plaintext"])) {
            Content::Plaintext
        } else {
            Content::Data
        }
    }

    /// The `html` element that stands for the place where a fragment goes.
    fn insert_root(&mut self)
        requires
            old(self).inv(),
            old(self).v().nodes.at.len() == 1,
        ensures
            did(
                *old(self),
                *final(self),
                with_root(old(self).v()),
                2,
            ),
    {
        let (name, Ghost(c)) = word("html");
        let attributes: Vec<NodeAttributeX> = Vec::new();
        proof {
            reveal_strlit("html");
            assert(attributes_view(attributes@) =~= Seq::empty());
            self.lemma_fresh();
        }
        let Ghost(d) = self.new_element(Namespace::Html, name, attributes);
        proof {
            self.lemma_new_leaf(1, 0);
        }
        let Ghost(e) = self.link(1, LocationX { parent: 0, before: None });
        self.push(1);
        self.pay(Ghost(c + d + e), Ghost(1));
    }
}

} // verus!
