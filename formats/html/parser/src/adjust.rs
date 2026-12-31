//! The names that change in SVG and MathML: `pruvo_html_spec::foreign_names`.

#[cfg(verus_only)]
use crate::nodes::attribute_view;
#[cfg(verus_only)]
use crate::result::tag_view;
use crate::result::{AttributeX, TagX};
#[cfg(verus_only)]
use crate::tree_result::attributes_view;
use crate::tree_result::NodeAttributeX;
use crate::words::{copy, is, word};
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_html_spec::foreign_names::{
    adjusted, foreign_attribute, mathml_attribute, renamed, svg_attribute, svg_element,
};
use pruvo_html_spec::foreign_names::{svg_attributes, svg_elements};
#[cfg(verus_only)]
use pruvo_html_spec::tokenizer::Attribute;
#[cfg(verus_only)]
use pruvo_html_spec::tree::{NodeAttribute, attributes_size};
use pruvo_html_spec::tree::{AttributeNamespace, Namespace};
use vstd::prelude::*;

verus! {

/// `name`, or what the table `t` has for it.
fn rename(t: &[(&'static str, &'static str)], name: &[u32]) -> (r: (Vec<u32>, Ghost<nat>))
    requires
        t@.len() <= 60,
    ensures
        r.0@ == renamed(t@, t@.len(), name@),
        r.1@ <= 70 * (name@.len() + 2) + 2 * r.0@.len(),
{
    let mut n = t.len();
    let ghost mut cost: nat = 0;
    while n > 0
        invariant
            n <= t@.len() <= 60,
            renamed(t@, t@.len(), name@) == renamed(t@, n as nat, name@),
            cost <= (t@.len() - n) * (name@.len() + 2),
        decreases n,
    {
        let (b, Ghost(c)) = is(name, t[n - 1].0);
        proof {
            cost = cost + c + 1;
            let (k, w) = (t@.len() - n, name@.len() + 2);
            assert((k + 1) * w == k * w + w) by (nonlinear_arith);
            assert((k + 1) * w <= 60 * w) by (nonlinear_arith)
                requires
                    k + 1 <= 60,
            ;
        }
        if b {
            let (r, Ghost(d)) = word(t[n - 1].1);
            return (r, Ghost(cost + d));
        }
        n -= 1;
    }
    assert(cost <= 60 * (name@.len() + 2)) by (nonlinear_arith)
        requires
            cost <= (t@.len() - n) * (name@.len() + 2),
            t@.len() - n <= 60,
    ;
    let (r, Ghost(d)) = copy(name);
    (r, Ghost(cost + d))
}

/// The name of an SVG element.
pub fn element_name(name: &[u32]) -> (r: (Vec<u32>, Ghost<nat>))
    ensures
        r.0@ == svg_element(name@),
        r.1@ <= 70 * (name@.len() + 2) + 2 * r.0@.len(),
{
    rename(svg_elements(), name)
}

/// "Adjust foreign attributes", for one name.
fn foreign(name: Vec<u32>) -> (r: (AttributeNamespace, Vec<u32>, Ghost<nat>))
    ensures
        (r.0, r.1@) == foreign_attribute(name@),
        r.2@ <= 160 + 2 * r.1@.len(),
        name@.len() <= r.1@.len() + 6,
{
    proof {
        lemma_foreign_length(name@);
    }
    let (b, Ghost(c1)) = is(&name, "xlink:actuate");
    if b {
        let (w, Ghost(d)) = word("actuate");
        return (AttributeNamespace::XLink, w, Ghost(c1 + d));
    }
    let (b, Ghost(c2)) = is(&name, "xlink:arcrole");
    if b {
        let (w, Ghost(d)) = word("arcrole");
        return (AttributeNamespace::XLink, w, Ghost(c1 + c2 + d));
    }
    let (b, Ghost(c3)) = is(&name, "xlink:href");
    if b {
        let (w, Ghost(d)) = word("href");
        return (AttributeNamespace::XLink, w, Ghost(c1 + c2 + c3 + d));
    }
    let (b, Ghost(c4)) = is(&name, "xlink:role");
    let ghost c = c1 + c2 + c3 + c4;
    if b {
        let (w, Ghost(d)) = word("role");
        return (AttributeNamespace::XLink, w, Ghost(c + d));
    }
    let (b, Ghost(c5)) = is(&name, "xlink:show");
    if b {
        let (w, Ghost(d)) = word("show");
        return (AttributeNamespace::XLink, w, Ghost(c + c5 + d));
    }
    let (b, Ghost(c6)) = is(&name, "xlink:title");
    if b {
        let (w, Ghost(d)) = word("title");
        return (AttributeNamespace::XLink, w, Ghost(c + c5 + c6 + d));
    }
    let (b, Ghost(c7)) = is(&name, "xlink:type");
    let ghost c = c + c5 + c6 + c7;
    if b {
        let (w, Ghost(d)) = word("type");
        return (AttributeNamespace::XLink, w, Ghost(c + d));
    }
    let (b, Ghost(c8)) = is(&name, "xml:lang");
    if b {
        let (w, Ghost(d)) = word("lang");
        return (AttributeNamespace::Xml, w, Ghost(c + c8 + d));
    }
    let (b, Ghost(c9)) = is(&name, "xml:space");
    if b {
        let (w, Ghost(d)) = word("space");
        return (AttributeNamespace::Xml, w, Ghost(c + c8 + c9 + d));
    }
    let (b, Ghost(c10)) = is(&name, "xmlns");
    let ghost c = c + c8 + c9 + c10;
    if b {
        let (w, Ghost(d)) = word("xmlns");
        return (AttributeNamespace::Xmlns, w, Ghost(c + d));
    }
    let (b, Ghost(c11)) = is(&name, "xmlns:xlink");
    if b {
        let (w, Ghost(d)) = word("xlink");
        return (AttributeNamespace::Xmlns, w, Ghost(c + c11 + d));
    }
    (AttributeNamespace::None, name, Ghost(c + c11))
}

/// The size of the attributes of a tag, as they are on the token.
pub open spec fn token_attributes_size(a: Seq<Attribute>) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        token_attributes_size(a.drop_last()) + 1 + a.last().name.len() + a.last().value.len()
    }
}

/// The size of a tag.
pub open spec fn tag_size(tag: pruvo_html_spec::tokenizer::Tag) -> nat {
    1 + tag.name.len() + token_attributes_size(tag.attributes)
}

/// The attributes of an element in the namespace `ns`, for a token with the attributes `a`.
pub fn adjust(ns: Namespace, tag: &TagX) -> (r: (Vec<NodeAttributeX>, Ghost<nat>))
    ensures
        attributes_view(r.0@) == adjusted(ns, tag_view(*tag).attributes),
        r.1@ <= 300 * (token_attributes_size(tag_view(*tag).attributes) + attributes_size(attributes_view(r.0@))) + 1,
{
    let a = &tag.attributes;
    let ghost v = tag_view(*tag).attributes;
    let mut r: Vec<NodeAttributeX> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = 1;
    while i < a.len()
        invariant
            a == tag.attributes,
            v == tag_view(*tag).attributes,
            i <= a@.len(),
            attributes_view(r@) =~= adjusted(ns, v).take(i as int),
            cost <= 300 * (token_attributes_size(v.take(i as int)) + attributes_size(attributes_view(r@))) + 1,
        decreases a@.len() - i,
    {
        let ghost x = v[i as int];
        assert(x == Attribute { name: a@[i as int].name@, value: a@[i as int].value@ });
        let (value, Ghost(c)) = copy(&a[i].value);
        let (namespace, name, Ghost(d)) = match ns {
            Namespace::Html => {
                let (n, d) = copy(&a[i].name);
                (AttributeNamespace::None, n, d)
            },
            Namespace::Svg => {
                let (n, Ghost(c)) = rename(svg_attributes(), &a[i].name);
                let (s, n, Ghost(d)) = foreign(n);
                (s, n, Ghost(c + d))
            },
            Namespace::MathMl => {
                let (b, Ghost(c)) = is(&a[i].name, "definitionurl");
                let (n, Ghost(d)) = if b {
                    word("definitionURL")
                } else {
                    copy(&a[i].name)
                };
                proof {
                    reveal_strlit("definitionurl");
                    reveal_strlit("definitionURL");
                }
                let (s, n, Ghost(e)) = foreign(n);
                (s, n, Ghost(c + d + e))
            },
        };
        let y = NodeAttributeX { namespace, name, value };
        proof {
            assert(attribute_view(y) == adjusted(ns, v)[i as int]);
            assert(v.take(i + 1).drop_last() =~= v.take(i as int));
            cost = cost + c + d + 1;
        }
        let ghost old = r@;
        r.push(y);
        proof {
            assert(attributes_view(r@) =~= attributes_view(old).push(attribute_view(y)));
            assert(attributes_view(r@).drop_last() =~= attributes_view(old));
        }
        i += 1;
    }
    assert(v.take(i as int) =~= v);
    (r, Ghost(cost))
}

/// The names that have a namespace are short, and lose their prefix.
proof fn lemma_foreign_length(name: Seq<u32>)
    ensures
        name.len() <= foreign_attribute(name).1.len() + 6,
        "xlink:actuate"@.len() + "xlink:arcrole"@.len() + "xlink:href"@.len() + "xlink:role"@.len()
            + "xlink:show"@.len() + "xlink:title"@.len() + "xlink:type"@.len() + "xml:lang"@.len()
            + "xml:space"@.len() + "xmlns"@.len() + "xmlns:xlink"@.len() <= 130,
{
    reveal_strlit("xlink:actuate");
    reveal_strlit("actuate");
    reveal_strlit("xlink:arcrole");
    reveal_strlit("arcrole");
    reveal_strlit("xlink:href");
    reveal_strlit("href");
    reveal_strlit("xlink:role");
    reveal_strlit("role");
    reveal_strlit("xlink:show");
    reveal_strlit("show");
    reveal_strlit("xlink:title");
    reveal_strlit("title");
    reveal_strlit("xlink:type");
    reveal_strlit("type");
    reveal_strlit("xml:lang");
    reveal_strlit("lang");
    reveal_strlit("xml:space");
    reveal_strlit("space");
    reveal_strlit("xmlns");
    reveal_strlit("xmlns:xlink");
    reveal_strlit("xlink");
}

} // verus!
