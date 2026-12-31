//! What the insertion modes ask about a tag or an element.

use super::*;
#[cfg(verus_only)]
use crate::adjust::token_attributes_size;
use crate::chars::{same, to_lowercase};
use crate::quirks::is_like;
#[cfg(verus_only)]
use crate::quirks::{doctype_size, string_size};
use crate::result::DoctypeX;
#[cfg(verus_only)]
use crate::tok::doctype_view;
use crate::token::TokX;
use crate::words::is_in;
#[cfg(verus_only)]
use pruvo_html_spec::body::hidden;
#[cfg(verus_only)]
use pruvo_html_spec::builder::{among, html_integration, mathml_text, token_value};
#[cfg(verus_only)]
use pruvo_html_spec::chars::lowercase;
#[cfg(verus_only)]
use pruvo_html_spec::foreign::{breaks_out, has_font_attribute, same_lowercase, takes_html};
#[cfg(verus_only)]
use pruvo_html_spec::quirks::{quirks, same_ignoring_case};
#[cfg(verus_only)]
use pruvo_html_spec::table::has_other;
#[cfg(verus_only)]
use pruvo_html_spec::tree::{value, value_of};

verus! {

/// Where the attribute `name` is on `tag`.
fn find_attribute(tag: &TagX, name: &'static str) -> (r: (Option<usize>, Ghost<nat>))
    ensures
        match r.0 {
            Some(i) => i < tag.attributes@.len() && token_value(tag_view(*tag), name) == Some(tag.attributes@[i as int].value@)
                && tag.attributes@[i as int].value@.len() <= tag_size(tag_view(*tag)),
            None => token_value(tag_view(*tag), name) is None,
        },
        r.1@ <= 2 * tag_size(tag_view(*tag)),
{
    let ghost a = tag_view(*tag).attributes;
    let ghost v = plain(tag.attributes@);
    let ghost n = str(name);
    proof {
        super::ops::lemma_html_size(a);
        assert(adjusted(Namespace::Html, a) =~= v);
        assert(a.take(0) =~= Seq::empty());
    }
    let mut i: usize = 0;
    let ghost mut cost: nat = 1;
    while i < tag.attributes.len()
        invariant
            i <= a.len(),
            a == tag_view(*tag).attributes,
            v == plain(tag.attributes@),
            n == str(name),
            value_of(v, i as nat, n) is None,
            cost <= 2 * token_attributes_size(a.take(i as int)) + 1,
            token_attributes_size(a.take(i as int)) <= token_attributes_size(a),
            token_value(tag_view(*tag), name) == value_of(v, v.len(), n),
        decreases a.len() - i,
    {
        proof {
            assert(a.take(i + 1).drop_last() =~= a.take(i as int));
            assert(a.take(i + 1).last() == a[i as int]);
            lemma_token_take(a, i + 1);
        }
        let (b, Ghost(c)) = crate::words::is(&tag.attributes[i].name, name);
        proof {
            cost = cost + c + 1;
        }
        if b {
            proof {
                lemma_value_first(v, i as nat, v.len(), n);
            }
            return (Some(i), Ghost(cost));
        }
        i += 1;
    }
    (None, Ghost(cost))
}

proof fn lemma_token_take(v: Seq<pruvo_html_spec::tokenizer::Attribute>, n: int)
    requires
        0 <= n <= v.len(),
    ensures
        token_attributes_size(v.take(n)) <= token_attributes_size(v),
    decreases v.len(),
{
    if n < v.len() {
        assert(v.drop_last().take(n) =~= v.take(n));
        lemma_token_take(v.drop_last(), n);
    } else {
        assert(v.take(n) =~= v);
    }
}

/// The spec's `mathml_text`.
fn is_mathml_text(e: &ElementX) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == mathml_text(element_view(*e)),
        r.1@ <= SET_C,
{
    match e.namespace {
        Namespace::MathMl => is_in(&e.name, words!["mi", "mo", "mn", "ms", "mtext"]),
        _ => (false, Ghost(0)),
    }
}

fn is_annotation(e: &ElementX) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == (e.namespace == Namespace::MathMl && e.name@ == str("annotation-xml")),
        r.1@ <= SET_C,
{
    match e.namespace {
        Namespace::MathMl => {
            let (r, c) = is_in(&e.name, words!["annotation-xml"]);
            assert(names(seq!["annotation-xml"])[0] == str("annotation-xml"));
            (r, c)
        },
        _ => (false, Ghost(0)),
    }
}

/// The spec's `html_integration`.
fn is_html_integration(e: &ElementX) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == html_integration(element_view(*e)),
        r.1@ <= 4000 + 10 * attributes_size(element_view(*e).attributes),
{
    match e.namespace {
        Namespace::Html => (false, Ghost(0)),
        Namespace::Svg => is_in(&e.name, words!["foreignObject", "desc", "title"]),
        Namespace::MathMl => {
            let (a, Ghost(c)) = is_annotation(e);
            if !a {
                return (false, Ghost(c));
            }
            let (name, Ghost(d)) = crate::words::word("encoding");
            proof {
                reveal_strlit("encoding");
            }
            let (i, Ghost(f)) = find_value(&e.attributes, &name);
            match i {
                None => (false, Ghost(c + d + f)),
                Some(i) => {
                    let v = &e.attributes[i].value;
                    proof {
                        lemma_value_size(element_view(*e).attributes, i as int);
                    }
                    let (x, Ghost(g)) = is_like(v, "text/html");
                    let (y, Ghost(h)) = is_like(v, "application/xhtml+xml");
                    (x || y, Ghost(c + d + f + g + h))
                },
            }
        },
    }
}

proof fn lemma_value_size(a: Seq<NodeAttribute>, i: int)
    requires
        0 <= i < a.len(),
    ensures
        a[i].value.len() <= attributes_size(a),
    decreases a.len(),
{
    if i < a.len() - 1 {
        lemma_value_size(a.drop_last(), i);
    }
}

/// What the attributes of a start tag say, which is found once for a token, however often it is processed.
#[derive(Clone, Copy)]
pub struct Known {
    /// For "font": it has an attribute "color", "face" or "size".
    pub font: bool,
    /// For "input": it is hidden.
    pub hidden: bool,
}

pub open spec fn known(t: Token, k: Known) -> bool {
    t matches Token::StartTag(tag) ==> {
        &&& tag.name == str("font") ==> k.font == has_font_attribute(tag.attributes, tag.attributes.len())
        &&& tag.name == str("input") ==> k.hidden == hidden(tag)
    }
}

impl Bld {
    /// Counts what a look at the tag took.
    fn pay_tag(&mut self, tag: &TagX, c: Ghost<nat>)
        requires
            old(self).inv(),
            c@ <= 10000 * tag_size(tag_view(*tag)),
        ensures
            did(*old(self), *final(self), old(self).v(), tag_size(tag_view(*tag)) as int),
    {
        proof {
            let (k, u) = (tag_size(tag_view(*tag)), self.unit());
            assert(10000 * k <= 20000 * (k * u)) by (nonlinear_arith)
                requires
                    k >= 1,
                    u >= 1,
            ;
        }
        self.pay(c, Ghost(tag_size(tag_view(*tag))));
    }

    /// The spec's `hidden`.
    pub fn hidden(&mut self, tag: &TagX) -> (r: bool)
        requires
            old(self).inv(),
        ensures
            r == hidden(tag_view(*tag)),
            did(*old(self), *final(self), old(self).v(), tag_size(tag_view(*tag)) as int),
    {
        let (i, Ghost(c)) = find_attribute(tag, "type");
        match i {
            None => {
                self.pay_tag(tag, Ghost(c));
                false
            },
            Some(i) => {
                let (r, Ghost(d)) = is_like(&tag.attributes[i].value, "hidden");
                self.pay_tag(tag, Ghost(c + d));
                r
            },
        }
    }

    /// The tag has an attribute "for" that is not empty.
    pub fn is_for(&mut self, tag: &TagX) -> (r: bool)
        requires
            old(self).inv(),
        ensures
            r == (token_value(tag_view(*tag), "for") matches Some(s) && s.len() > 0),
            did(*old(self), *final(self), old(self).v(), tag_size(tag_view(*tag)) as int),
    {
        let (i, Ghost(c)) = find_attribute(tag, "for");
        self.pay_tag(tag, Ghost(c));
        match i {
            None => false,
            Some(i) => tag.attributes[i].value.len() > 0,
        }
    }

    /// The spec's `breaks_out`, with what is known of the tag.
    pub fn breaks_out(&mut self, tag: &TagX, k: Known) -> (r: bool)
        requires
            old(self).inv(),
            known(Token::StartTag(tag_view(*tag)), k),
        ensures
            r == breaks_out(tag_view(*tag)),
            did(*old(self), *final(self), old(self).v(), 2),
    {
        if self.among(
            tag,
            words![
                "b", "big", "blockquote", "body", "br", "center", "code", "dd", "div", "dl", "dt", "em",
                "embed", "h1", "h2", "h3", "h4", "h5", "h6", "head", "hr", "i", "img", "li", "listing",
                "menu", "meta", "nobr", "ol", "p", "pre", "ruby", "s", "small", "span", "strong",
                "strike", "sub", "sup", "table", "tt", "u", "ul", "var",
            ],
        ) {
            return true;
        }
        self.named(tag, words!["font"]) && k.font
    }

    /// Looks at the attributes of a token for what [`Known`] says.
    pub fn know(&mut self, t: &TokX) -> (k: Known)
        requires
            old(self).inv(),
        ensures
            known(t.v(), k),
            did(*old(self), *final(self), old(self).v(), token_size(t.v()) + 2int),
    {
        let mut k = Known { font: false, hidden: false };
        if let TokX::StartTag(tag) = t {
            if self.named(tag, words!["font"]) {
                k.font = self.has_font_attribute(tag);
                proof {
                    super::lemma_input_font();
                }
            } else if self.named(tag, words!["input"]) {
                k.hidden = self.hidden(tag);
            }
        }
        k
    }

    fn has_font_attribute(&mut self, tag: &TagX) -> (r: bool)
        requires
            old(self).inv(),
        ensures
            r == has_font_attribute(tag_view(*tag).attributes, tag_view(*tag).attributes.len()),
            did(*old(self), *final(self), old(self).v(), tag_size(tag_view(*tag)) as int),
    {
        let ghost a = tag_view(*tag).attributes;
        let mut i = tag.attributes.len();
        let ghost mut cost: nat = 0;
        proof {
            lemma_token_len(a);
        }
        let t = words!["color", "face", "size"];
        while i > 0
            invariant_except_break
                has_font_attribute(a, a.len()) == has_font_attribute(a, i as nat),
            invariant
                i <= a.len(),
                a == tag_view(*tag).attributes,
                short(t@),
                t@ == seq!["color", "face", "size"],
                cost <= 2001 * (a.len() - i),
            ensures
                has_font_attribute(a, a.len()) == (i > 0),
                cost <= 2001 * (a.len() + 1),
            decreases i,
        {
            let (b, Ghost(c)) = is_in(&tag.attributes[i - 1].name, t);
            proof {
                if !b {
                    cost = cost + c + 1;
                }
            }
            if b {
                break;
            }
            i -= 1;
        }
        self.pay_tag(tag, Ghost(cost + 2001));
        i > 0
    }

    /// The spec's `takes_html`, of the element `id`, if there is one.
    pub fn takes_html(&mut self, id: usize) -> (r: Option<bool>)
        requires
            old(self).inv(),
        ensures
            match r {
                Some(b) => old(self).v().nodes.element(id as nat) matches Some(e) && b == takes_html(e),
                None => old(self).v().nodes.element(id as nat) is None,
            },
            did(*old(self), *final(self), old(self).v(), 1),
    {
        proof {
            self.lemma_attributes(id);
        }
        let (r, c) = self.is_taking_html(id);
        self.pay(c, Ghost(1));
        r
    }

    pub(super) fn is_taking_html(&self, id: usize) -> (r: (Option<bool>, Ghost<nat>))
        ensures
            match r.0 {
                Some(b) => self.v().nodes.element(id as nat) matches Some(e) && b == takes_html(e),
                None => self.v().nodes.element(id as nat) is None,
            },
            r.1@ <= 6000 + 10 * size_at(self.nodes.v().at, id as nat),
    {
        match self.nodes.element(id) {
            None => (None, Ghost(0)),
            Some(e) => {
                let (a, Ghost(c)) = is_mathml_text(e);
                let (b, Ghost(d)) = is_html_integration(e);
                let h = match e.namespace {
                    Namespace::Html => true,
                    _ => false,
                };
                (Some(a || b || h), Ghost(c + d))
            },
        }
    }

    /// The attributes of an open element are no larger than a unit.
    proof fn lemma_attributes(self, id: usize)
        requires
            self.shaped(),
        ensures
            self.nodes.v().element(id as nat) matches Some(e) ==> attributes_size(e.attributes) + e.name.len() < self.unit(),
            size_at(self.nodes.v().at, id as nat) <= self.unit(),
    {
        let n = self.nodes.v();
        if id < n.at.len() {
            lemma_sum_total(n.at, seq![id as nat]);
            assert(seq![id as nat].drop_last() =~= Seq::empty());
            reveal_with_fuel(sum, 2);
        }
    }

    /// `same_lowercase` of the element `id`, if there is one, and whether it is in HTML.
    pub fn same_lowercase(&mut self, id: usize, tag: &TagX) -> (r: Option<(bool, bool)>)
        requires
            old(self).inv(),
        ensures
            match r {
                Some(b) => old(self).v().nodes.element(id as nat) matches Some(e) && b.0 == same_lowercase(e, tag_view(*tag))
                    && b.1 == (e.namespace == Namespace::Html),
                None => old(self).v().nodes.element(id as nat) is None,
            },
            did(*old(self), *final(self), old(self).v(), 1),
    {
        proof {
            self.lemma_attributes(id);
        }
        let (r, c) = self.is_same_lowercase(id, tag);
        self.pay(c, Ghost(1));
        r
    }

    pub(super) fn is_same_lowercase(&self, id: usize, tag: &TagX) -> (r: (Option<(bool, bool)>, Ghost<nat>))
        ensures
            match r.0 {
                Some(b) => self.v().nodes.element(id as nat) matches Some(e) && b.0 == same_lowercase(e, tag_view(*tag))
                    && b.1 == (e.namespace == Namespace::Html) && r.1@ <= e.name.len() + 1,
                None => self.v().nodes.element(id as nat) is None && r.1@ == 0,
            },
            r.1@ <= tag.name@.len() + 1,
    {
        match self.nodes.element(id) {
            None => (None, Ghost(0)),
            Some(e) => {
                let h = match e.namespace {
                    Namespace::Html => true,
                    _ => false,
                };
                let ghost x = e.name@.map_values(|c: u32| lowercase(c));
                assert(same_lowercase(element_view(*e), tag_view(*tag)) == (x == tag.name@));
                assert(self.v().nodes.element(id as nat) == Some(element_view(*e)));
                if e.name.len() != tag.name.len() {
                    assert(x.len() != tag.name@.len());
                    return (Some((false, h)), Ghost(1));
                }
                let mut i: usize = 0;
                while i < e.name.len()
                    invariant
                        i <= e.name@.len(),
                        h == (e.namespace == Namespace::Html),
                        e.name@.len() == tag.name@.len(),
                        x == e.name@.map_values(|c: u32| lowercase(c)),
                        same_lowercase(element_view(*e), tag_view(*tag)) == (x == tag.name@),
                        self.v().nodes.element(id as nat) == Some(element_view(*e)),
                        forall|j: int| 0 <= j < i ==> x[j] == tag.name@[j],
                    decreases e.name@.len() - i,
                {
                    if to_lowercase(e.name[i]) != tag.name[i] {
                        assert(x[i as int] != tag.name@[i as int]);
                        return (Some((false, h)), Ghost(i as nat + 1));
                    }
                    i += 1;
                }
                assert(x =~= tag.name@);
                (Some((true, h)), Ghost(i as nat + 1))
            },
        }
    }

    /// The adjusted current node, for the dispatcher: whether it is in HTML, is a MathML text integration
    /// point, is an HTML integration point, or is an `annotation-xml` element of MathML.
    pub fn look(&mut self) -> (r: Option<(bool, bool, bool, bool)>)
        requires
            old(self).inv(),
            old(self).small_context(),
        ensures
            match r {
                Some(b) => old(self).v().adjusted_current() matches Some(e) && b.0 == (e.namespace == Namespace::Html)
                    && b.1 == mathml_text(e) && b.2 == html_integration(e) && b.3 == (e.namespace
                    == Namespace::MathMl && e.name == str("annotation-xml")),
                None => old(self).v().adjusted_current() is None,
            },
            did(*old(self), *final(self), old(self).v(), 1),
    {
        proof {
            self.lemma_adjusted();
        }
        let (r, c) = match self.adjusted_current() {
            None => (None, Ghost(0)),
            Some(e) => {
                let (a, Ghost(c)) = is_mathml_text(e);
                let (b, Ghost(d)) = is_html_integration(e);
                let (x, Ghost(f)) = is_annotation(e);
                let h = match e.namespace {
                    Namespace::Html => true,
                    _ => false,
                };
                (Some((h, a, b, x)), Ghost(c + d + f))
            },
        };
        self.pay(c, Ghost(1));
        r
    }

    /// The element that a fragment goes into is no larger than a unit.
    pub closed spec fn small_context(self) -> bool {
        self.v().context matches Some(e) ==> attributes_size(e.attributes) < self.unit()
    }

    proof fn lemma_adjusted(self)
        requires
            self.shaped(),
            self.small_context(),
        ensures
            self.v().adjusted_current() matches Some(e) ==> attributes_size(e.attributes) < self.unit(),
    {
        if self.open@.len() > 0 {
            self.lemma_attributes(self.open@.last());
        }
    }

    /// The pending table character tokens, and whether one of them is not ASCII whitespace.
    pub fn table_characters(&mut self) -> (r: (Vec<u32>, bool))
        requires
            old(self).inv(),
        ensures
            r.0@ == old(self).v().table_characters,
            r.1 == has_other(r.0@, r.0@.len()),
            did(*old(self), *final(self), old(self).v(), r.0@.len() + 1int),
    {
        let (s, Ghost(c)) = copy(&self.table_characters);
        let ghost n = s@.len();
        let mut i = s.len();
        while i > 0 && crate::chars::is_space(s[i - 1])
            invariant
                i <= s@.len(),
                has_other(s@, s@.len()) == has_other(s@, i as nat),
            decreases i,
        {
            i -= 1;
        }
        proof {
            let u = self.unit();
            assert(3 * n + 1 <= 20000 * ((n + 1) * u)) by (nonlinear_arith)
                requires
                    u >= 1,
                    n >= 0,
            ;
        }
        self.pay(Ghost(c + n + 1), Ghost(n + 1));
        (s, i > 0)
    }

    /// Sets the mode of the document by the DOCTYPE `d`.
    pub fn take_quirks(&mut self, d: &DoctypeX)
        requires
            old(self).inv(),
        ensures
            did(
                *old(self),
                *final(self),
                Builder { quirks: quirks(doctype_view(*d)), ..old(self).v() },
                doctype_size(doctype_view(*d)) + 1int,
            ),
    {
        let (q, Ghost(c)) = crate::quirks::find_quirks(d);
        self.quirks = q;
        proof {
            let (k, u) = (doctype_size(doctype_view(*d)) + 1, self.unit());
            assert(70 * (k + 2) <= 20000 * (k * u)) by (nonlinear_arith)
                requires
                    k >= 1,
                    u >= 1,
            ;
        }
        self.pay(Ghost(c), Ghost(doctype_size(doctype_view(*d)) + 1));
    }

    /// The DOCTYPE is the one that the standard asks for, for its error.
    pub fn is_right_doctype(&mut self, d: &DoctypeX) -> (r: bool)
        requires
            old(self).inv(),
        ensures
            ({
                let d = doctype_view(*d);
                r == (d.name == Some(str("html")) && d.public is None && (d.system is None || d.system == Some(
                    str("about:legacy-compat"),
                )))
            }),
            did(*old(self), *final(self), old(self).v(), 1),
    {
        proof {
            reveal_strlit("html");
            reveal_strlit("about:legacy-compat");
        }
        let (a, Ghost(c)) = match &d.name {
            Some(n) => crate::words::is(n, "html"),
            None => (false, Ghost(0)),
        };
        let (b, Ghost(e)) = match &d.system {
            Some(n) => crate::words::is(n, "about:legacy-compat"),
            None => (true, Ghost(0)),
        };
        self.pay_flat(Ghost(c + e), Ghost(0));
        a && d.public.is_none() && b
    }
}

proof fn lemma_token_len(a: Seq<pruvo_html_spec::tokenizer::Attribute>)
    ensures
        a.len() <= token_attributes_size(a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_token_len(a.drop_last());
    }
}

} // verus!
