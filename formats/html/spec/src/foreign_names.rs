//! The names that lose their capitals in the tokenizer and get them back in SVG and MathML (§13.2.6.1 and
//! §13.2.6.5), and the attributes that have a namespace there (§13.2.6.1).

#[cfg(verus_only)]
use crate::tokenizer::Attribute;
#[cfg(verus_only)]
use crate::tree::{AttributeNamespace, Namespace, NodeAttribute};
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// §13.2.6.5: the tag name on the token, and the name of the SVG element.
#[rustfmt::skip]
pub(crate) const SVG_ELEMENTS: [(&str, &str); 37] = [
    ("altglyph", "altGlyph"),
    ("altglyphdef", "altGlyphDef"),
    ("altglyphitem", "altGlyphItem"),
    ("animatecolor", "animateColor"),
    ("animatemotion", "animateMotion"),
    ("animatetransform", "animateTransform"),
    ("clippath", "clipPath"),
    ("feblend", "feBlend"),
    ("fecolormatrix", "feColorMatrix"),
    ("fecomponenttransfer", "feComponentTransfer"),
    ("fecomposite", "feComposite"),
    ("feconvolvematrix", "feConvolveMatrix"),
    ("fediffuselighting", "feDiffuseLighting"),
    ("fedisplacementmap", "feDisplacementMap"),
    ("fedistantlight", "feDistantLight"),
    ("fedropshadow", "feDropShadow"),
    ("feflood", "feFlood"),
    ("fefunca", "feFuncA"),
    ("fefuncb", "feFuncB"),
    ("fefuncg", "feFuncG"),
    ("fefuncr", "feFuncR"),
    ("fegaussianblur", "feGaussianBlur"),
    ("feimage", "feImage"),
    ("femerge", "feMerge"),
    ("femergenode", "feMergeNode"),
    ("femorphology", "feMorphology"),
    ("feoffset", "feOffset"),
    ("fepointlight", "fePointLight"),
    ("fespecularlighting", "feSpecularLighting"),
    ("fespotlight", "feSpotLight"),
    ("fetile", "feTile"),
    ("feturbulence", "feTurbulence"),
    ("foreignobject", "foreignObject"),
    ("glyphref", "glyphRef"),
    ("lineargradient", "linearGradient"),
    ("radialgradient", "radialGradient"),
    ("textpath", "textPath"),
];

/// §13.2.6.1, "adjust SVG attributes": the attribute's name on the token, and on the element.
#[rustfmt::skip]
pub(crate) const SVG_ATTRIBUTES: [(&str, &str); 58] = [
    ("attributename", "attributeName"),
    ("attributetype", "attributeType"),
    ("basefrequency", "baseFrequency"),
    ("baseprofile", "baseProfile"),
    ("calcmode", "calcMode"),
    ("clippathunits", "clipPathUnits"),
    ("diffuseconstant", "diffuseConstant"),
    ("edgemode", "edgeMode"),
    ("filterunits", "filterUnits"),
    ("glyphref", "glyphRef"),
    ("gradienttransform", "gradientTransform"),
    ("gradientunits", "gradientUnits"),
    ("kernelmatrix", "kernelMatrix"),
    ("kernelunitlength", "kernelUnitLength"),
    ("keypoints", "keyPoints"),
    ("keysplines", "keySplines"),
    ("keytimes", "keyTimes"),
    ("lengthadjust", "lengthAdjust"),
    ("limitingconeangle", "limitingConeAngle"),
    ("markerheight", "markerHeight"),
    ("markerunits", "markerUnits"),
    ("markerwidth", "markerWidth"),
    ("maskcontentunits", "maskContentUnits"),
    ("maskunits", "maskUnits"),
    ("numoctaves", "numOctaves"),
    ("pathlength", "pathLength"),
    ("patterncontentunits", "patternContentUnits"),
    ("patterntransform", "patternTransform"),
    ("patternunits", "patternUnits"),
    ("pointsatx", "pointsAtX"),
    ("pointsaty", "pointsAtY"),
    ("pointsatz", "pointsAtZ"),
    ("preservealpha", "preserveAlpha"),
    ("preserveaspectratio", "preserveAspectRatio"),
    ("primitiveunits", "primitiveUnits"),
    ("refx", "refX"),
    ("refy", "refY"),
    ("repeatcount", "repeatCount"),
    ("repeatdur", "repeatDur"),
    ("requiredextensions", "requiredExtensions"),
    ("requiredfeatures", "requiredFeatures"),
    ("specularconstant", "specularConstant"),
    ("specularexponent", "specularExponent"),
    ("spreadmethod", "spreadMethod"),
    ("startoffset", "startOffset"),
    ("stddeviation", "stdDeviation"),
    ("stitchtiles", "stitchTiles"),
    ("surfacescale", "surfaceScale"),
    ("systemlanguage", "systemLanguage"),
    ("tablevalues", "tableValues"),
    ("targetx", "targetX"),
    ("targety", "targetY"),
    ("textlength", "textLength"),
    ("viewbox", "viewBox"),
    ("viewtarget", "viewTarget"),
    ("xchannelselector", "xChannelSelector"),
    ("ychannelselector", "yChannelSelector"),
    ("zoomandpan", "zoomAndPan"),
];

/// `name`, or what the first `n` rows of the table `t` have for it.
pub open spec fn renamed(t: Seq<(&'static str, &'static str)>, n: nat, name: Seq<u32>) -> Seq<u32>
    decreases n,
{
    if n == 0 || n > t.len() {
        name
    } else if name == str(t[n - 1].0) {
        str(t[n - 1].1)
    } else {
        renamed(t, (n - 1) as nat, name)
    }
}

/// The name of the SVG element for a start tag with the name `name`.
pub closed spec fn svg_element(name: Seq<u32>) -> Seq<u32> {
    renamed(SVG_ELEMENTS@, SVG_ELEMENTS@.len(), name)
}

/// The rows, for a parser.
pub fn svg_elements() -> (r: &'static [(&'static str, &'static str); 37])
    ensures
        forall|name: Seq<u32>| #[trigger] svg_element(name) == renamed(r@, r@.len(), name),
{
    &SVG_ELEMENTS
}

/// The rows, for a parser.
pub fn svg_attributes() -> (r: &'static [(&'static str, &'static str); 58])
    ensures
        forall|name: Seq<u32>| #[trigger] svg_attribute(name) == renamed(r@, r@.len(), name),
{
    &SVG_ATTRIBUTES
}

/// "Adjust SVG attributes", for one name.
pub closed spec fn svg_attribute(name: Seq<u32>) -> Seq<u32> {
    renamed(SVG_ATTRIBUTES@, SVG_ATTRIBUTES@.len(), name)
}

/// What the two functions are, for the proofs.
pub(crate) proof fn lemma_svg_rows(name: Seq<u32>)
    ensures
        svg_element(name) == renamed(SVG_ELEMENTS@, SVG_ELEMENTS@.len(), name),
        svg_attribute(name) == renamed(SVG_ATTRIBUTES@, SVG_ATTRIBUTES@.len(), name),
{
}

/// "Adjust MathML attributes", for one name.
pub open spec fn mathml_attribute(name: Seq<u32>) -> Seq<u32> {
    if name == str("definitionurl") {
        str("definitionURL")
    } else {
        name
    }
}

/// "Adjust foreign attributes", for one name: its namespace and its local name.
pub open spec fn foreign_attribute(name: Seq<u32>) -> (AttributeNamespace, Seq<u32>) {
    if name == str("xlink:actuate") {
        (AttributeNamespace::XLink, str("actuate"))
    } else if name == str("xlink:arcrole") {
        (AttributeNamespace::XLink, str("arcrole"))
    } else if name == str("xlink:href") {
        (AttributeNamespace::XLink, str("href"))
    } else if name == str("xlink:role") {
        (AttributeNamespace::XLink, str("role"))
    } else if name == str("xlink:show") {
        (AttributeNamespace::XLink, str("show"))
    } else if name == str("xlink:title") {
        (AttributeNamespace::XLink, str("title"))
    } else if name == str("xlink:type") {
        (AttributeNamespace::XLink, str("type"))
    } else if name == str("xml:lang") {
        (AttributeNamespace::Xml, str("lang"))
    } else if name == str("xml:space") {
        (AttributeNamespace::Xml, str("space"))
    } else if name == str("xmlns") {
        (AttributeNamespace::Xmlns, str("xmlns"))
    } else if name == str("xmlns:xlink") {
        (AttributeNamespace::Xmlns, str("xlink"))
    } else {
        (AttributeNamespace::None, name)
    }
}

/// The attributes of an element in the namespace `ns`, for a token with the attributes `a`: as they are
/// in HTML, and in SVG and MathML adjusted by the functions above.
pub open spec fn adjusted(ns: Namespace, a: Seq<Attribute>) -> Seq<NodeAttribute> {
    a.map_values(
        |x: Attribute|
            match ns {
                Namespace::Html => NodeAttribute {
                    namespace: AttributeNamespace::None,
                    name: x.name,
                    value: x.value,
                },
                Namespace::Svg => {
                    let (namespace, name) = foreign_attribute(svg_attribute(x.name));
                    NodeAttribute { namespace, name, value: x.value }
                },
                Namespace::MathMl => {
                    let (namespace, name) = foreign_attribute(mathml_attribute(x.name));
                    NodeAttribute { namespace, name, value: x.value }
                },
            },
    )
}

} // verus!
