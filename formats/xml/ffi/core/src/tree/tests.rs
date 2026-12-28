//! The walk against the builder it replaced (decision 0029, PR 1): `reference` is the old
//! `tree::build`, kept unchanged, and `build` must give the same tree, or the same error.

use super::*;
use crate::entry::parse_checked;
use pruvo_xml_spec::expansion::DEFAULT_BUDGET;
use pruvo_xml_spec::interp::outcome::OutcomeX;
use std::path::{Path, PathBuf};

mod reference {
    use super::super::*;

    /// A string from the model's code points.
    pub(super) fn chars(v: &[u32]) -> Result<String, TreeError> {
        // Sized up front: most text is ASCII, one byte per code point.
        let mut s = String::with_capacity(v.len());
        for &c in v {
            s.push(char::from_u32(c).ok_or(TreeError::NotAChar(c))?);
        }
        Ok(s)
    }

    fn opt_chars(v: &Option<Vec<u32>>) -> Result<Option<String>, TreeError> {
        v.as_deref().map(chars).transpose()
    }

    /// The tree of a document, keeping defaulted attributes only when `dtdattr`
    /// (`XML_PARSE_DTDATTR`).
    pub(super) fn build(d: &DocumentX, dtdattr: bool) -> Result<Doc, TreeError> {
        let (version, encoding, standalone) = match &d.xml_declaration {
            Some(XmlDeclX {
                version,
                encoding,
                standalone,
            }) => (
                chars(version)?,
                opt_chars(encoding)?,
                match standalone {
                    Some(true) => 1,
                    Some(false) => 0,
                    None => -2,
                },
            ),
            None => ("1.0".to_string(), None, -1),
        };
        let mut uses_xml_ns = false;
        let mut children = Vec::with_capacity(d.misc_before.len() + 1 + d.misc_after.len());
        for m in &d.misc_before {
            children.push(misc(m)?);
        }
        children.push(Node::Element(element(&d.root, dtdattr, &mut uses_xml_ns)?));
        for m in &d.misc_after {
            children.push(misc(m)?);
        }
        Ok(Doc {
            version,
            encoding,
            standalone,
            uses_xml_ns,
            children,
        })
    }

    fn misc(m: &MiscX) -> Result<Node, TreeError> {
        match m {
            MiscX::Comment(c) => Ok(Node::Comment(chars(c)?)),
            MiscX::Pi(t, d) => pi(t, d),
        }
    }

    fn pi(target: &[u32], data: &[u32]) -> Result<Node, TreeError> {
        let data = if data.is_empty() {
            None
        } else {
            Some(chars(data)?)
        };
        Ok(Node::Pi(chars(target)?, data))
    }

    /// The element of a balanced run of events, built with an explicit stack, so a deep document
    /// cannot overflow the call stack.
    fn element(evs: &[MEventX], dtdattr: bool, uses_xml: &mut bool) -> Result<Element, TreeError> {
        let mut stack: Vec<Element> = Vec::new();
        let mut scope = Scope::default();
        let mut done: Option<Element> = None;
        for e in evs {
            if done.is_some() {
                return Err(TreeError::Unbalanced);
            }
            match e {
                MEventX::Start(name, atts, decls, _in_scope) => {
                    let ns_defs = decls
                        .iter()
                        .filter_map(|a| ns_def(a).transpose())
                        .collect::<Result<Vec<_>, _>>()?;
                    let mut el = Element {
                        name: chars(&name.local)?,
                        ns: None,
                        ns_defs,
                        attributes: Vec::with_capacity(atts.len()),
                        children: Vec::new(),
                    };
                    let depth = stack.len();
                    scope.open(&el.ns_defs, depth);
                    el.ns = ns_ref(name, true, &scope, depth, uses_xml)?;
                    for a in atts.iter().filter(|a| dtdattr || a.specified) {
                        let ns = ns_ref(&a.name, false, &scope, depth, uses_xml)?;
                        el.attributes.push(Attr {
                            name: chars(&a.name.local)?,
                            ns,
                            value: chars(&a.value)?,
                            specified: a.specified,
                        });
                    }
                    stack.push(el);
                }
                MEventX::End => {
                    let el = stack.pop().ok_or(TreeError::Unbalanced)?;
                    scope.close(&el.ns_defs);
                    match stack.last_mut() {
                        Some(parent) => parent.children.push(Node::Element(el)),
                        None => done = Some(el),
                    }
                }
                MEventX::Text(t) => top(&mut stack)?.children.push(Node::Text(chars(t)?)),
                MEventX::Comment(c) => top(&mut stack)?.children.push(Node::Comment(chars(c)?)),
                MEventX::Pi(t, d) => {
                    let n = pi(t, d)?;
                    top(&mut stack)?.children.push(n)
                }
            }
        }
        done.ok_or(TreeError::Unbalanced)
    }

    fn top(stack: &mut [Element]) -> Result<&mut Element, TreeError> {
        stack.last_mut().ok_or(TreeError::Unbalanced)
    }

    /// The declaration a namespace attribute makes, or `None` for one of the `xml` prefix, which
    /// libxml2 leaves out of `nsDef`.
    fn ns_def(a: &AttributeX) -> Result<Option<NsDef>, TreeError> {
        let local = chars(&a.name.local)?;
        let prefix = match opt_chars(&a.name.prefix)?.as_deref() {
            None if local == "xmlns" => None,
            Some("xmlns") => Some(local),
            _ => return Err(TreeError::BadDeclaration),
        };
        if prefix.as_deref() == Some("xml") {
            return Ok(None);
        }
        Ok(Some(NsDef {
            prefix,
            href: chars(&a.value)?,
        }))
    }

    /// The namespace declarations in scope: for each prefix, the elements that declare it, innermost
    /// last, each as its depth and the declaration's index in its `ns_defs`. A lookup is one step, so
    /// a deep document's names cost no more than its shallow ones.
    #[derive(Default)]
    struct Scope {
        by_prefix: HashMap<Option<String>, Vec<(usize, usize)>>,
    }

    impl Scope {
        /// The declarations of the element at `depth`.
        fn open(&mut self, defs: &[NsDef], depth: usize) {
            for (index, d) in defs.iter().enumerate() {
                self.by_prefix
                    .entry(d.prefix.clone())
                    .or_default()
                    .push((depth, index));
            }
        }

        /// The end of the element whose declarations are `defs`: each prefix's innermost binding is
        /// the one it shadowed again.
        fn close(&mut self, defs: &[NsDef]) {
            for d in defs {
                if let Some(v) = self.by_prefix.get_mut(&d.prefix) {
                    v.pop();
                }
            }
        }
    }

    /// The `xmlNs` a name of the element at `depth` refers to. An element in a default namespace
    /// refers to the innermost default declaration; an unprefixed attribute never has one.
    fn ns_ref(
        n: &NameX,
        is_element: bool,
        scope: &Scope,
        depth: usize,
        uses_xml: &mut bool,
    ) -> Result<Option<NsRef>, TreeError> {
        let prefix = opt_chars(&n.prefix)?;
        if n.namespace.is_none() || (prefix.is_none() && !is_element) {
            return Ok(None);
        }
        if prefix.as_deref() == Some("xml") {
            *uses_xml = true;
            return Ok(Some(NsRef::Xml));
        }
        match scope.by_prefix.get(&prefix).and_then(|v| v.last()) {
            Some(&(at, index)) => Ok(Some(NsRef::Decl {
                up: depth - at,
                index,
            })),
            None => Err(TreeError::Undeclared),
        }
    }
}

/// The trees of `x` under both settings of `dtdattr`, by the walk and by the reference, when the
/// parser accepts it.
fn check(x: &[u8]) -> bool {
    let Ok(OutcomeX::Accepted(d)) = parse_checked(x, DEFAULT_BUDGET) else {
        return false;
    };
    for dtdattr in [false, true] {
        assert_eq!(build(&d, dtdattr), reference::build(&d, dtdattr));
    }
    true
}

#[test]
fn small_documents() {
    let docs: &[&str] = &[
        "<a/>",
        "<?xml version='1.0' encoding='UTF-8' standalone='yes'?><!--c--><?p d?><a>t<b/>&amp;<?q?></a><!--e-->",
        "<?xml version='1.0'?><a xmlns='u' xmlns:p='v'><p:b p:c='1' d='2' xml:lang='en'><c xmlns=''/></p:b></a>",
        "<a xmlns:xml='http://www.w3.org/XML/1998/namespace' xml:space='preserve'/>",
        "<!DOCTYPE a [<!ATTLIST a b CDATA 'x' xmlns:q CDATA 'w' q:c CDATA 'y'>]><a/>",
        "<!DOCTYPE a [<!ENTITY e '<b>&#233;</b>'>]><a>&e;&e;</a>",
        "<a xmlns:p='u'><p:b xmlns:p='v'><p:c/></p:b><p:d/></a>",
    ];
    for d in docs {
        assert!(check(d.as_bytes()), "not accepted: {d}");
    }
}

/// Fewer and more declarations in scope than the walk searches one by one, with prefixes bound
/// again and undone at the end of an element, before and after the walk turns to its map.
#[test]
fn many_namespaces() {
    for n in [1, 14, 15, 16, 17, 40] {
        let decls = |u: &str, step: usize| -> String {
            (0..n)
                .step_by(step)
                .map(|k| format!(" xmlns:p{k}='{u}{k}'"))
                .collect()
        };
        let uses = |tag: &str| -> String {
            (0..n)
                .map(|k| format!("<p{k}:{tag} p{k}:x='1' p{}:y='2'/>", n - 1 - k))
                .collect()
        };
        let x = format!(
            "<a xmlns='d'{}>{}<b xmlns='e'{}>{}<c xmlns=''{}>{}<d/></c>{}<d/></b>{}<d/></a>",
            decls("u", 1),
            uses("e"),
            decls("v", 2),
            uses("f"),
            decls("w", 3),
            uses("g"),
            uses("h"),
            uses("i"),
        );
        assert!(check(x.as_bytes()), "not accepted: {n} prefixes");
    }
}

#[test]
fn errors_match() {
    use pruvo_xml_spec::interp::namespaces::{AttributeX, MEventX, NameX};
    let name = |p: Option<&str>, l: &str| NameX {
        namespace: None,
        local: l.chars().map(u32::from).collect(),
        prefix: p.map(|p| p.chars().map(u32::from).collect()),
    };
    let doc = |root: Vec<MEventX>| DocumentX {
        xml_declaration: None,
        misc_before: Vec::new(),
        root,
        misc_after: Vec::new(),
    };
    let start =
        |n: NameX, decls: Vec<AttributeX>| MEventX::Start(n, Vec::new(), decls, Default::default());
    let cases = vec![
        doc(vec![]),
        doc(vec![MEventX::End]),
        doc(vec![MEventX::Text(vec![0x61])]),
        doc(vec![start(name(None, "a"), vec![])]),
        doc(vec![
            start(name(None, "a"), vec![]),
            MEventX::End,
            MEventX::End,
        ]),
        doc(vec![
            start(name(None, "a"), vec![]),
            MEventX::Text(vec![0xD800]),
            MEventX::End,
        ]),
        doc(vec![
            start(
                name(None, "a"),
                vec![AttributeX {
                    name: name(Some("p"), "q"),
                    value: vec![],
                    specified: true,
                }],
            ),
            MEventX::End,
        ]),
        doc(vec![
            start(
                NameX {
                    namespace: Some(Default::default()),
                    ..name(Some("p"), "a")
                },
                vec![],
            ),
            MEventX::End,
        ]),
        // An empty prefix is not the default namespace's absent one.
        doc(vec![
            start(
                NameX {
                    namespace: Some(Default::default()),
                    ..name(Some(""), "a")
                },
                vec![AttributeX {
                    name: name(None, "xmlns"),
                    value: vec![0x75],
                    specified: true,
                }],
            ),
            MEventX::End,
        ]),
        // A PI outside every element: its strings are checked first.
        doc(vec![MEventX::Pi(vec![0xD800], vec![])]),
        doc(vec![MEventX::Pi(vec![0x70], vec![0xD800])]),
    ];
    for d in &cases {
        for dtdattr in [false, true] {
            let (a, b) = (build(d, dtdattr), reference::build(d, dtdattr));
            assert_eq!(a, b);
            assert!(a.is_err());
        }
    }
}

fn files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            files(&p, out);
        } else if p.extension().is_some_and(|x| x == "xml") {
            out.push(p);
        }
    }
}

/// Every document of a directory, given by `PRUVO_TREE_CORPUS`, or else the W3C suite when it is
/// fetched (`scripts/fetch-xmlts.sh`).
#[test]
fn corpus() {
    let named = std::env::var_os("PRUVO_TREE_CORPUS");
    let dir = match &named {
        Some(d) => PathBuf::from(d),
        None => Path::new(env!("CARGO_MANIFEST_DIR")).join("../../oracle/xmlts"),
    };
    let mut fs = Vec::new();
    files(&dir, &mut fs);
    if fs.is_empty() {
        // A directory named on purpose must hold documents; only the default may be missing.
        assert!(
            named.is_none(),
            "PRUVO_TREE_CORPUS: no documents under {}",
            dir.display()
        );
        eprintln!("skipped: no documents under {}", dir.display());
        return;
    }
    let mut accepted = 0;
    for f in &fs {
        if std::fs::read(f).is_ok_and(|x| check(&x)) {
            accepted += 1;
        }
    }
    eprintln!("{accepted} of {} documents accepted and compared", fs.len());
    assert!(accepted > 0);
}

/// `encode_into` writes `to_owned_string`'s bytes, ASCII or not, and no more than fits.
#[test]
fn encoding() {
    for s in ["", "abc", "é", "aé€𝄞z", "\u{7F}\u{80}"] {
        let v: Vec<u32> = s.chars().map(u32::from).collect();
        let c = Chars::new(&v).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(c.utf8_len(), s.len());
        assert_eq!(c.to_owned_string(), s);
        let mut out = vec![0u8; s.len() + 2];
        assert_eq!(c.encode_into(&mut out), s.len());
        assert_eq!(&out[..s.len()], s.as_bytes());
        assert_eq!(&out[s.len()..], &[0, 0]);
        if !s.is_empty() {
            let mut short = vec![0u8; s.len() - 1];
            let n = c.encode_into(&mut short);
            assert!(n < s.len());
            assert_eq!(&short[..n], &s.as_bytes()[..n]);
        }
    }
    assert_eq!(
        Chars::new(&[0x61, 0xD800]),
        Err(TreeError::NotAChar(0xD800))
    );
}
