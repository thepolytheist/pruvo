//! The tree built from the parser's model (decision 0023, item 2), against what the pinned
//! libxml2 2.15.4 builds with `XML_PARSE_NOENT | XML_PARSE_NOCDATA` (and `XML_PARSE_DTDATTR`
//! where marked). The expected dumps were written from libxml2's trees, in the same format, with
//! the DTD node it adds dropped (item 3).

use pruvo_xml_ffi::entry::parse_checked;
use pruvo_xml_ffi::tree::{Doc, Element, Node, NsRef, TreeError, XML_NAMESPACE, build};
use pruvo_xml_spec::expansion::DEFAULT_BUDGET;
use pruvo_xml_spec::interp::outcome::OutcomeX;

fn tree(x: &str, dtdattr: bool) -> Doc {
    match parse_checked(x.as_bytes(), DEFAULT_BUDGET) {
        Ok(OutcomeX::Accepted(d)) => build(&d, dtdattr).expect("a tree"),
        _ => panic!("{x} is not accepted"),
    }
}

/// `{prefix|href}` of a reference, resolved through the elements from the root down to the one
/// holding the name.
fn ns(r: &Option<NsRef>, path: &[&Element]) -> String {
    match r {
        None => "-".into(),
        Some(NsRef::Xml) => format!("{{xml|{XML_NAMESPACE}}}"),
        Some(NsRef::Decl { up, index }) => {
            let d = &path[path.len() - 1 - up].ns_defs[*index];
            // The declaration is the innermost of its prefix: no nearer element declares it.
            for e in &path[path.len() - up..] {
                assert!(
                    e.ns_defs.iter().all(|n| n.prefix != d.prefix),
                    "not innermost"
                );
            }
            format!("{{{}|{}}}", d.prefix.as_deref().unwrap_or("(null)"), d.href)
        }
    }
}

fn dump_nodes<'a>(ns_: &'a [Node], depth: usize, path: &mut Vec<&'a Element>, out: &mut String) {
    for n in ns_ {
        let pad = "  ".repeat(depth);
        match n {
            Node::Element(e) => {
                path.push(e);
                out.push_str(&format!("{pad}1 {} ns={}", e.name, ns(&e.ns, path)));
                for d in &e.ns_defs {
                    let p = d.prefix.as_deref().unwrap_or("(null)");
                    out.push_str(&format!(" def={{{p}|{}}}", d.href));
                }
                for a in &e.attributes {
                    out.push_str(&format!(
                        " @{} ans={}=\"{}\"",
                        a.name,
                        ns(&a.ns, path),
                        a.value
                    ));
                }
                out.push('\n');
                dump_nodes(&e.children, depth + 1, path, out);
                path.pop();
            }
            Node::Text(t) => out.push_str(&format!("{pad}3 text [{t}]\n")),
            Node::Comment(c) => out.push_str(&format!("{pad}8 comment [{c}]\n")),
            Node::Pi(t, d) => out.push_str(&format!(
                "{pad}7 {t} [{}]\n",
                d.as_deref().unwrap_or("(null)")
            )),
        }
    }
}

fn dump(d: &Doc) -> String {
    let mut out = format!(
        "doc version={} encoding={} standalone={} oldNs={}\n",
        d.version,
        d.encoding.as_deref().unwrap_or("(null)"),
        d.standalone,
        if d.uses_xml_ns {
            format!("{{xml|{XML_NAMESPACE}}}")
        } else {
            "-".into()
        }
    );
    dump_nodes(&d.children, 1, &mut Vec::new(), &mut out);
    out
}

fn check(x: &str, dtdattr: bool, want: &str) {
    assert_eq!(dump(&tree(x, dtdattr)), want, "for {x}");
}

#[test]
fn a_bare_element() {
    check(
        "<a/>",
        false,
        "doc version=1.0 encoding=(null) standalone=-1 oldNs=-\n  1 a ns=-\n",
    );
}

#[test]
fn declaration_misc_text_cdata_and_pis() {
    check(
        "<?xml version='1.0' encoding='UTF-8' standalone='no'?><!--c--><a xmlns:q='urn:q'>\
         t&amp;<![CDATA[x]]>u<?pi d?></a><?z?>",
        false,
        "doc version=1.0 encoding=UTF-8 standalone=0 oldNs=-\n\
         \x20 8 comment [c]\n\
         \x20 1 a ns=- def={q|urn:q}\n\
         \x20   3 text [t&xu]\n\
         \x20   7 pi [d]\n\
         \x20 7 z [(null)]\n",
    );
    check(
        "<?xml version='1.0'?><a/>",
        false,
        "doc version=1.0 encoding=(null) standalone=-2 oldNs=-\n  1 a ns=-\n",
    );
    check(
        "<?xml version='1.0' standalone='yes'?><a/>",
        false,
        "doc version=1.0 encoding=(null) standalone=1 oldNs=-\n  1 a ns=-\n",
    );
}

#[test]
fn defaulted_declarations_always_defaulted_attributes_with_dtdattr() {
    let x = "<!DOCTYPE a [<!ATTLIST a xmlns CDATA 'urn:d' xmlns:p CDATA 'urn:p' p:x CDATA 'v' \
             y CDATA 'w'>]><a z='1'><p:b xml:lang='en'/></a>";
    let head = "doc version=1.0 encoding=(null) standalone=-1 \
                oldNs={xml|http://www.w3.org/XML/1998/namespace}\n";
    let inner =
        "    1 b ns={p|urn:p} @lang ans={xml|http://www.w3.org/XML/1998/namespace}=\"en\"\n";
    check(
        x,
        false,
        &format!(
            "{head}  1 a ns={{(null)|urn:d}} def={{(null)|urn:d}} def={{p|urn:p}} @z ans=-=\"1\"\n{inner}"
        ),
    );
    check(
        x,
        true,
        &format!(
            "{head}  1 a ns={{(null)|urn:d}} def={{(null)|urn:d}} def={{p|urn:p}} @z ans=-=\"1\" \
             @x ans={{p|urn:p}}=\"v\" @y ans=-=\"w\"\n{inner}"
        ),
    );
}

#[test]
fn specified_declarations_come_first_and_override_defaults() {
    let d = "<!DOCTYPE a [<!ATTLIST a xmlns:p CDATA 'urn:p'>]>";
    check(
        &format!("{d}<a xmlns:q='urn:q' xmlns:p='urn:o'/>"),
        false,
        "doc version=1.0 encoding=(null) standalone=-1 oldNs=-\n  1 a ns=- def={q|urn:q} def={p|urn:o}\n",
    );
    check(
        &format!("{d}<a xmlns:q='urn:q'/>"),
        false,
        "doc version=1.0 encoding=(null) standalone=-1 oldNs=-\n  1 a ns=- def={q|urn:q} def={p|urn:p}\n",
    );
}

#[test]
fn undeclaring_the_default_namespace() {
    check(
        "<?xml version='1.0'?><a xmlns='u'><b xmlns=''/></a>",
        false,
        "doc version=1.0 encoding=(null) standalone=-2 oldNs=-\n\
         \x20 1 a ns={(null)|u} def={(null)|u}\n\
         \x20   1 b ns=- def={(null)|}\n",
    );
}

#[test]
fn entities_are_expanded_and_text_merged() {
    check(
        "<!DOCTYPE a [<!ENTITY e '<b/>x'>]><a>1&e;2</a>",
        false,
        "doc version=1.0 encoding=(null) standalone=-1 oldNs=-\n\
         \x20 1 a ns=-\n\
         \x20   3 text [1]\n\
         \x20   1 b ns=-\n\
         \x20   3 text [x2]\n",
    );
}

#[test]
fn the_xml_prefix() {
    let head = "doc version=1.0 encoding=(null) standalone=-1 \
                oldNs={xml|http://www.w3.org/XML/1998/namespace}\n";
    check(
        "<a xml:lang='x'/>",
        false,
        &format!("{head}  1 a ns=- @lang ans={{xml|{XML_NAMESPACE}}}=\"x\"\n"),
    );
    check(
        "<a xmlns:xml='http://www.w3.org/XML/1998/namespace' xml:lang='x'><xml:b/></a>",
        false,
        &format!(
            "{head}  1 a ns=- @lang ans={{xml|{XML_NAMESPACE}}}=\"x\"\n    1 b ns={{xml|{XML_NAMESPACE}}}\n"
        ),
    );
}

#[test]
fn empty_comments_and_pis() {
    // libxml2 gives `<?p   ?>` the content "" and `<?z?>` none; the model cannot tell them apart
    // and the tree gives both none (a difference listed in formats/xml/ffi/README.md).
    check(
        "<a><!----><?z?></a>",
        false,
        "doc version=1.0 encoding=(null) standalone=-1 oldNs=-\n\
         \x20 1 a ns=-\n\
         \x20   8 comment []\n\
         \x20   7 z [(null)]\n",
    );
}

#[test]
fn the_innermost_declaration() {
    check(
        "<p:a xmlns:p='urn:1'><p:b xmlns:p='urn:2' p:c='1'><p:d/></p:b><p:e/></p:a>",
        false,
        "doc version=1.0 encoding=(null) standalone=-1 oldNs=-\n\
         \x20 1 a ns={p|urn:1} def={p|urn:1}\n\
         \x20   1 b ns={p|urn:2} def={p|urn:2} @c ans={p|urn:2}=\"1\"\n\
         \x20     1 d ns={p|urn:2}\n\
         \x20   1 e ns={p|urn:1}\n",
    );
}

#[test]
fn deep_documents_build_without_recursion() {
    let n = 100_000;
    let x = format!("{}{}", "<a>".repeat(n), "</a>".repeat(n));
    let b = pruvo_xml_spec::expansion::Budget {
        max_depth: 64,
        max_count: 100_000,
        max_size: 10_000_000,
    };
    let Ok(OutcomeX::Accepted(d)) = parse_checked(x.as_bytes(), b) else {
        panic!("not accepted")
    };
    let t = build(&d, false).expect("a tree");
    let mut depth = 0;
    let mut cur = &t.children[..];
    while let [Node::Element(e)] = cur {
        depth += 1;
        cur = &e.children;
    }
    assert_eq!(depth, n);
    drop(t); // iteratively: a recursive drop would overflow the stack here
}

#[test]
fn broken_models_are_errors() {
    use pruvo_xml_spec::interp::docmodel::DocumentX;
    use pruvo_xml_spec::interp::namespaces::MEventX;
    let doc = |root| DocumentX {
        xml_declaration: None,
        misc_before: vec![],
        root,
        misc_after: vec![],
    };
    assert_eq!(
        build(&doc(vec![MEventX::End]), false),
        Err(TreeError::Unbalanced)
    );
    assert_eq!(build(&doc(vec![]), false), Err(TreeError::Unbalanced));
    assert_eq!(
        build(&doc(vec![MEventX::Text(vec![0x41])]), false),
        Err(TreeError::Unbalanced)
    );
    let a = || pruvo_xml_spec::interp::namespaces::NameX {
        namespace: None,
        local: vec![0x61],
        prefix: None,
    };
    let start = || MEventX::Start(a(), vec![], vec![], std::rc::Rc::new(vec![]));
    assert_eq!(
        build(
            &doc(vec![start(), MEventX::Text(vec![0xD800]), MEventX::End]),
            false
        ),
        Err(TreeError::NotAChar(0xD800))
    );
    assert_eq!(
        build(
            &doc(vec![start(), MEventX::End, start(), MEventX::End]),
            false
        ),
        Err(TreeError::Unbalanced)
    );
    let undeclared = pruvo_xml_spec::interp::namespaces::NameX {
        namespace: Some(std::rc::Rc::new(vec![0x75])),
        local: vec![0x61],
        prefix: Some(vec![0x70]),
    };
    assert_eq!(
        build(
            &doc(vec![
                MEventX::Start(undeclared, vec![], vec![], std::rc::Rc::new(vec![])),
                MEventX::End
            ]),
            false
        ),
        Err(TreeError::Undeclared)
    );
}

#[test]
fn a_declaration_two_levels_up() {
    check(
        "<p:a xmlns:p='urn:1'><b xmlns:q='urn:q'><p:c q:d='1'/></b></p:a>",
        false,
        "doc version=1.0 encoding=(null) standalone=-1 oldNs=-\n\
         \x20 1 a ns={p|urn:1} def={p|urn:1}\n\
         \x20   1 b ns=- def={q|urn:q}\n\
         \x20     1 c ns={p|urn:1} @d ans={q|urn:q}=\"1\"\n",
    );
}

/// A deep document of prefixed names declared once at the root: each name's lookup is one step
/// (a scan of the ancestors would take 5·10^9 steps here).
#[test]
fn deep_prefixed_names_are_looked_up_in_one_step() {
    let n = 100_000;
    let x = format!(
        "<p:a xmlns:p='urn:x'>{}{}</p:a>",
        "<p:a p:b='1'>".repeat(n - 1),
        "</p:a>".repeat(n - 1)
    );
    let Ok(OutcomeX::Accepted(d)) = parse_checked(x.as_bytes(), DEFAULT_BUDGET) else {
        panic!("not accepted")
    };
    let start = std::time::Instant::now();
    let t = build(&d, false).expect("a tree");
    assert!(start.elapsed().as_secs() < 10, "{:?}", start.elapsed());
    let mut cur = &t.children[..];
    let mut depth = 0;
    while let [Node::Element(e)] = cur {
        assert_eq!(
            e.ns,
            Some(NsRef::Decl {
                up: depth,
                index: 0
            })
        );
        if depth > 0 {
            assert_eq!(
                e.attributes[0].ns,
                Some(NsRef::Decl {
                    up: depth,
                    index: 0
                })
            );
        }
        depth += 1;
        cur = &e.children;
    }
    assert_eq!(depth, n);
}
