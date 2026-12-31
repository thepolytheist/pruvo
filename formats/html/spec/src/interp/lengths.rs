//! The names that SVG and MathML change keep their length, or become shorter.

#[cfg(verus_only)]
use crate::foreign_names::*;
#[cfg(verus_only)]
use crate::tokenizer::Attribute;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// The two names of a row are as long.
pub open spec fn even(r: (&'static str, &'static str)) -> bool {
    str(r.0).len() == str(r.1).len()
}

proof fn lemma_svg_elements_0()
    ensures
        forall|i: int| 0 <= i < 10 ==> even(#[trigger] SVG_ELEMENTS@[i]),
{
    reveal_strlit("altglyph");
    reveal_strlit("altGlyph");
    assert(even(SVG_ELEMENTS@[0]));
    reveal_strlit("altglyphdef");
    reveal_strlit("altGlyphDef");
    assert(even(SVG_ELEMENTS@[1]));
    reveal_strlit("altglyphitem");
    reveal_strlit("altGlyphItem");
    assert(even(SVG_ELEMENTS@[2]));
    reveal_strlit("animatecolor");
    reveal_strlit("animateColor");
    assert(even(SVG_ELEMENTS@[3]));
    reveal_strlit("animatemotion");
    reveal_strlit("animateMotion");
    assert(even(SVG_ELEMENTS@[4]));
    reveal_strlit("animatetransform");
    reveal_strlit("animateTransform");
    assert(even(SVG_ELEMENTS@[5]));
    reveal_strlit("clippath");
    reveal_strlit("clipPath");
    assert(even(SVG_ELEMENTS@[6]));
    reveal_strlit("feblend");
    reveal_strlit("feBlend");
    assert(even(SVG_ELEMENTS@[7]));
    reveal_strlit("fecolormatrix");
    reveal_strlit("feColorMatrix");
    assert(even(SVG_ELEMENTS@[8]));
    reveal_strlit("fecomponenttransfer");
    reveal_strlit("feComponentTransfer");
    assert(even(SVG_ELEMENTS@[9]));
}

proof fn lemma_svg_elements_1()
    ensures
        forall|i: int| 10 <= i < 20 ==> even(#[trigger] SVG_ELEMENTS@[i]),
{
    reveal_strlit("fecomposite");
    reveal_strlit("feComposite");
    assert(even(SVG_ELEMENTS@[10]));
    reveal_strlit("feconvolvematrix");
    reveal_strlit("feConvolveMatrix");
    assert(even(SVG_ELEMENTS@[11]));
    reveal_strlit("fediffuselighting");
    reveal_strlit("feDiffuseLighting");
    assert(even(SVG_ELEMENTS@[12]));
    reveal_strlit("fedisplacementmap");
    reveal_strlit("feDisplacementMap");
    assert(even(SVG_ELEMENTS@[13]));
    reveal_strlit("fedistantlight");
    reveal_strlit("feDistantLight");
    assert(even(SVG_ELEMENTS@[14]));
    reveal_strlit("fedropshadow");
    reveal_strlit("feDropShadow");
    assert(even(SVG_ELEMENTS@[15]));
    reveal_strlit("feflood");
    reveal_strlit("feFlood");
    assert(even(SVG_ELEMENTS@[16]));
    reveal_strlit("fefunca");
    reveal_strlit("feFuncA");
    assert(even(SVG_ELEMENTS@[17]));
    reveal_strlit("fefuncb");
    reveal_strlit("feFuncB");
    assert(even(SVG_ELEMENTS@[18]));
    reveal_strlit("fefuncg");
    reveal_strlit("feFuncG");
    assert(even(SVG_ELEMENTS@[19]));
}

proof fn lemma_svg_elements_2()
    ensures
        forall|i: int| 20 <= i < 30 ==> even(#[trigger] SVG_ELEMENTS@[i]),
{
    reveal_strlit("fefuncr");
    reveal_strlit("feFuncR");
    assert(even(SVG_ELEMENTS@[20]));
    reveal_strlit("fegaussianblur");
    reveal_strlit("feGaussianBlur");
    assert(even(SVG_ELEMENTS@[21]));
    reveal_strlit("feimage");
    reveal_strlit("feImage");
    assert(even(SVG_ELEMENTS@[22]));
    reveal_strlit("femerge");
    reveal_strlit("feMerge");
    assert(even(SVG_ELEMENTS@[23]));
    reveal_strlit("femergenode");
    reveal_strlit("feMergeNode");
    assert(even(SVG_ELEMENTS@[24]));
    reveal_strlit("femorphology");
    reveal_strlit("feMorphology");
    assert(even(SVG_ELEMENTS@[25]));
    reveal_strlit("feoffset");
    reveal_strlit("feOffset");
    assert(even(SVG_ELEMENTS@[26]));
    reveal_strlit("fepointlight");
    reveal_strlit("fePointLight");
    assert(even(SVG_ELEMENTS@[27]));
    reveal_strlit("fespecularlighting");
    reveal_strlit("feSpecularLighting");
    assert(even(SVG_ELEMENTS@[28]));
    reveal_strlit("fespotlight");
    reveal_strlit("feSpotLight");
    assert(even(SVG_ELEMENTS@[29]));
}

proof fn lemma_svg_elements_3()
    ensures
        forall|i: int| 30 <= i < 37 ==> even(#[trigger] SVG_ELEMENTS@[i]),
{
    reveal_strlit("fetile");
    reveal_strlit("feTile");
    assert(even(SVG_ELEMENTS@[30]));
    reveal_strlit("feturbulence");
    reveal_strlit("feTurbulence");
    assert(even(SVG_ELEMENTS@[31]));
    reveal_strlit("foreignobject");
    reveal_strlit("foreignObject");
    assert(even(SVG_ELEMENTS@[32]));
    reveal_strlit("glyphref");
    reveal_strlit("glyphRef");
    assert(even(SVG_ELEMENTS@[33]));
    reveal_strlit("lineargradient");
    reveal_strlit("linearGradient");
    assert(even(SVG_ELEMENTS@[34]));
    reveal_strlit("radialgradient");
    reveal_strlit("radialGradient");
    assert(even(SVG_ELEMENTS@[35]));
    reveal_strlit("textpath");
    reveal_strlit("textPath");
    assert(even(SVG_ELEMENTS@[36]));
}

proof fn lemma_svg_elements()
    ensures
        forall|i: int| 0 <= i < SVG_ELEMENTS@.len() ==> even(#[trigger] SVG_ELEMENTS@[i]),
{
    lemma_svg_elements_0();
    lemma_svg_elements_1();
    lemma_svg_elements_2();
    lemma_svg_elements_3();
}

proof fn lemma_svg_attributes_0()
    ensures
        forall|i: int| 0 <= i < 10 ==> even(#[trigger] SVG_ATTRIBUTES@[i]),
{
    reveal_strlit("attributename");
    reveal_strlit("attributeName");
    assert(even(SVG_ATTRIBUTES@[0]));
    reveal_strlit("attributetype");
    reveal_strlit("attributeType");
    assert(even(SVG_ATTRIBUTES@[1]));
    reveal_strlit("basefrequency");
    reveal_strlit("baseFrequency");
    assert(even(SVG_ATTRIBUTES@[2]));
    reveal_strlit("baseprofile");
    reveal_strlit("baseProfile");
    assert(even(SVG_ATTRIBUTES@[3]));
    reveal_strlit("calcmode");
    reveal_strlit("calcMode");
    assert(even(SVG_ATTRIBUTES@[4]));
    reveal_strlit("clippathunits");
    reveal_strlit("clipPathUnits");
    assert(even(SVG_ATTRIBUTES@[5]));
    reveal_strlit("diffuseconstant");
    reveal_strlit("diffuseConstant");
    assert(even(SVG_ATTRIBUTES@[6]));
    reveal_strlit("edgemode");
    reveal_strlit("edgeMode");
    assert(even(SVG_ATTRIBUTES@[7]));
    reveal_strlit("filterunits");
    reveal_strlit("filterUnits");
    assert(even(SVG_ATTRIBUTES@[8]));
    reveal_strlit("glyphref");
    reveal_strlit("glyphRef");
    assert(even(SVG_ATTRIBUTES@[9]));
}

proof fn lemma_svg_attributes_1()
    ensures
        forall|i: int| 10 <= i < 20 ==> even(#[trigger] SVG_ATTRIBUTES@[i]),
{
    reveal_strlit("gradienttransform");
    reveal_strlit("gradientTransform");
    assert(even(SVG_ATTRIBUTES@[10]));
    reveal_strlit("gradientunits");
    reveal_strlit("gradientUnits");
    assert(even(SVG_ATTRIBUTES@[11]));
    reveal_strlit("kernelmatrix");
    reveal_strlit("kernelMatrix");
    assert(even(SVG_ATTRIBUTES@[12]));
    reveal_strlit("kernelunitlength");
    reveal_strlit("kernelUnitLength");
    assert(even(SVG_ATTRIBUTES@[13]));
    reveal_strlit("keypoints");
    reveal_strlit("keyPoints");
    assert(even(SVG_ATTRIBUTES@[14]));
    reveal_strlit("keysplines");
    reveal_strlit("keySplines");
    assert(even(SVG_ATTRIBUTES@[15]));
    reveal_strlit("keytimes");
    reveal_strlit("keyTimes");
    assert(even(SVG_ATTRIBUTES@[16]));
    reveal_strlit("lengthadjust");
    reveal_strlit("lengthAdjust");
    assert(even(SVG_ATTRIBUTES@[17]));
    reveal_strlit("limitingconeangle");
    reveal_strlit("limitingConeAngle");
    assert(even(SVG_ATTRIBUTES@[18]));
    reveal_strlit("markerheight");
    reveal_strlit("markerHeight");
    assert(even(SVG_ATTRIBUTES@[19]));
}

proof fn lemma_svg_attributes_2()
    ensures
        forall|i: int| 20 <= i < 30 ==> even(#[trigger] SVG_ATTRIBUTES@[i]),
{
    reveal_strlit("markerunits");
    reveal_strlit("markerUnits");
    assert(even(SVG_ATTRIBUTES@[20]));
    reveal_strlit("markerwidth");
    reveal_strlit("markerWidth");
    assert(even(SVG_ATTRIBUTES@[21]));
    reveal_strlit("maskcontentunits");
    reveal_strlit("maskContentUnits");
    assert(even(SVG_ATTRIBUTES@[22]));
    reveal_strlit("maskunits");
    reveal_strlit("maskUnits");
    assert(even(SVG_ATTRIBUTES@[23]));
    reveal_strlit("numoctaves");
    reveal_strlit("numOctaves");
    assert(even(SVG_ATTRIBUTES@[24]));
    reveal_strlit("pathlength");
    reveal_strlit("pathLength");
    assert(even(SVG_ATTRIBUTES@[25]));
    reveal_strlit("patterncontentunits");
    reveal_strlit("patternContentUnits");
    assert(even(SVG_ATTRIBUTES@[26]));
    reveal_strlit("patterntransform");
    reveal_strlit("patternTransform");
    assert(even(SVG_ATTRIBUTES@[27]));
    reveal_strlit("patternunits");
    reveal_strlit("patternUnits");
    assert(even(SVG_ATTRIBUTES@[28]));
    reveal_strlit("pointsatx");
    reveal_strlit("pointsAtX");
    assert(even(SVG_ATTRIBUTES@[29]));
}

proof fn lemma_svg_attributes_3()
    ensures
        forall|i: int| 30 <= i < 40 ==> even(#[trigger] SVG_ATTRIBUTES@[i]),
{
    reveal_strlit("pointsaty");
    reveal_strlit("pointsAtY");
    assert(even(SVG_ATTRIBUTES@[30]));
    reveal_strlit("pointsatz");
    reveal_strlit("pointsAtZ");
    assert(even(SVG_ATTRIBUTES@[31]));
    reveal_strlit("preservealpha");
    reveal_strlit("preserveAlpha");
    assert(even(SVG_ATTRIBUTES@[32]));
    reveal_strlit("preserveaspectratio");
    reveal_strlit("preserveAspectRatio");
    assert(even(SVG_ATTRIBUTES@[33]));
    reveal_strlit("primitiveunits");
    reveal_strlit("primitiveUnits");
    assert(even(SVG_ATTRIBUTES@[34]));
    reveal_strlit("refx");
    reveal_strlit("refX");
    assert(even(SVG_ATTRIBUTES@[35]));
    reveal_strlit("refy");
    reveal_strlit("refY");
    assert(even(SVG_ATTRIBUTES@[36]));
    reveal_strlit("repeatcount");
    reveal_strlit("repeatCount");
    assert(even(SVG_ATTRIBUTES@[37]));
    reveal_strlit("repeatdur");
    reveal_strlit("repeatDur");
    assert(even(SVG_ATTRIBUTES@[38]));
    reveal_strlit("requiredextensions");
    reveal_strlit("requiredExtensions");
    assert(even(SVG_ATTRIBUTES@[39]));
}

proof fn lemma_svg_attributes_4()
    ensures
        forall|i: int| 40 <= i < 50 ==> even(#[trigger] SVG_ATTRIBUTES@[i]),
{
    reveal_strlit("requiredfeatures");
    reveal_strlit("requiredFeatures");
    assert(even(SVG_ATTRIBUTES@[40]));
    reveal_strlit("specularconstant");
    reveal_strlit("specularConstant");
    assert(even(SVG_ATTRIBUTES@[41]));
    reveal_strlit("specularexponent");
    reveal_strlit("specularExponent");
    assert(even(SVG_ATTRIBUTES@[42]));
    reveal_strlit("spreadmethod");
    reveal_strlit("spreadMethod");
    assert(even(SVG_ATTRIBUTES@[43]));
    reveal_strlit("startoffset");
    reveal_strlit("startOffset");
    assert(even(SVG_ATTRIBUTES@[44]));
    reveal_strlit("stddeviation");
    reveal_strlit("stdDeviation");
    assert(even(SVG_ATTRIBUTES@[45]));
    reveal_strlit("stitchtiles");
    reveal_strlit("stitchTiles");
    assert(even(SVG_ATTRIBUTES@[46]));
    reveal_strlit("surfacescale");
    reveal_strlit("surfaceScale");
    assert(even(SVG_ATTRIBUTES@[47]));
    reveal_strlit("systemlanguage");
    reveal_strlit("systemLanguage");
    assert(even(SVG_ATTRIBUTES@[48]));
    reveal_strlit("tablevalues");
    reveal_strlit("tableValues");
    assert(even(SVG_ATTRIBUTES@[49]));
}

proof fn lemma_svg_attributes_5()
    ensures
        forall|i: int| 50 <= i < 58 ==> even(#[trigger] SVG_ATTRIBUTES@[i]),
{
    reveal_strlit("targetx");
    reveal_strlit("targetX");
    assert(even(SVG_ATTRIBUTES@[50]));
    reveal_strlit("targety");
    reveal_strlit("targetY");
    assert(even(SVG_ATTRIBUTES@[51]));
    reveal_strlit("textlength");
    reveal_strlit("textLength");
    assert(even(SVG_ATTRIBUTES@[52]));
    reveal_strlit("viewbox");
    reveal_strlit("viewBox");
    assert(even(SVG_ATTRIBUTES@[53]));
    reveal_strlit("viewtarget");
    reveal_strlit("viewTarget");
    assert(even(SVG_ATTRIBUTES@[54]));
    reveal_strlit("xchannelselector");
    reveal_strlit("xChannelSelector");
    assert(even(SVG_ATTRIBUTES@[55]));
    reveal_strlit("ychannelselector");
    reveal_strlit("yChannelSelector");
    assert(even(SVG_ATTRIBUTES@[56]));
    reveal_strlit("zoomandpan");
    reveal_strlit("zoomAndPan");
    assert(even(SVG_ATTRIBUTES@[57]));
}

proof fn lemma_svg_attributes()
    ensures
        forall|i: int| 0 <= i < SVG_ATTRIBUTES@.len() ==> even(#[trigger] SVG_ATTRIBUTES@[i]),
{
    lemma_svg_attributes_0();
    lemma_svg_attributes_1();
    lemma_svg_attributes_2();
    lemma_svg_attributes_3();
    lemma_svg_attributes_4();
    lemma_svg_attributes_5();
}

proof fn lemma_renamed(t: Seq<(&'static str, &'static str)>, n: nat, name: Seq<u32>)
    requires
        forall|i: int| 0 <= i < t.len() ==> even(#[trigger] t[i]),
    ensures
        renamed(t, n, name).len() == name.len(),
    decreases n,
{
    if n > 0 && n <= t.len() {
        assert(even(t[n - 1]));
        lemma_renamed(t, (n - 1) as nat, name);
    }
}

pub proof fn lemma_svg_length(name: Seq<u32>)
    ensures
        svg_element(name).len() == name.len(),
        svg_attribute(name).len() == name.len(),
{
    lemma_svg_rows(name);
    lemma_svg_elements();
    lemma_svg_attributes();
    lemma_renamed(SVG_ELEMENTS@, SVG_ELEMENTS@.len(), name);
    lemma_renamed(SVG_ATTRIBUTES@, SVG_ATTRIBUTES@.len(), name);
}

proof fn lemma_other_length(name: Seq<u32>)
    ensures
        mathml_attribute(name).len() == name.len(),
        foreign_attribute(name).1.len() <= name.len(),
{
    reveal_strlit("definitionurl");
    reveal_strlit("definitionURL");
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

/// The size of the attributes of a tag, as they are on the token.
pub open spec fn tag_attributes_size(a: Seq<Attribute>) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        tag_attributes_size(a.drop_last()) + 1 + a.last().name.len() + a.last().value.len()
    }
}

/// The attributes of an element are no larger than those of its token.
pub broadcast proof fn lemma_adjusted_size(ns: Namespace, a: Seq<Attribute>)
    ensures
        attributes_size(#[trigger] adjusted(ns, a)) <= tag_attributes_size(a),
        adjusted(ns, a).len() == a.len(),
    decreases a.len(),
{
    if a.len() > 0 {
        let x = a.last().name;
        lemma_adjusted_size(ns, a.drop_last());
        assert(adjusted(ns, a).drop_last() =~= adjusted(ns, a.drop_last()));
        lemma_svg_length(x);
        lemma_other_length(x);
        lemma_other_length(svg_attribute(x));
        lemma_other_length(mathml_attribute(x));
    }
}

} // verus!
