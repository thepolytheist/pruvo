//! The C functions (decision 0023, items 2 and 4 to 8), called from Rust: options, arguments,
//! errors, the tree in libxml2's structs, and freeing it.

#![allow(unsafe_code)]

use pruvo_xml_ffi::capi::alloc::{xmlFree, xmlMemStrdup};
use pruvo_xml_ffi::capi::error::{xmlGetLastError, xmlResetLastError};
use pruvo_xml_ffi::capi::free::xmlFreeDoc;
use pruvo_xml_ffi::capi::read::*;
use pruvo_xml_ffi::capi::types::*;
use pruvo_xml_ffi::codes;
use std::ffi::{CStr, CString};
use std::os::raw::{c_char, c_int};
use std::ptr::{null, null_mut};

fn read(x: &str, options: c_int) -> *mut xmlDoc {
    // SAFETY: the buffer is `x`, its length fits an `int`, and the other arguments are null.
    unsafe { xmlReadMemory(x.as_ptr().cast(), x.len() as c_int, null(), null(), options) }
}

/// The thread's last error: domain, code, message and `str1`.
fn last() -> Option<(c_int, c_int, String, Option<String>)> {
    let e = xmlGetLastError();
    if e.is_null() {
        return None;
    }
    // SAFETY: a non-null last error is valid until the next call on this thread.
    unsafe {
        let s = |p: *mut c_char| {
            (!p.is_null()).then(|| CStr::from_ptr(p).to_string_lossy().into_owned())
        };
        Some((
            (*e).domain,
            (*e).code,
            s((*e).message).unwrap_or_default(),
            s((*e).str1),
        ))
    }
}

fn s(p: *const xmlChar) -> Option<String> {
    // SAFETY: the shim's strings are null or NUL-terminated.
    (!p.is_null()).then(|| {
        unsafe { CStr::from_ptr(p.cast()) }
            .to_string_lossy()
            .into_owned()
    })
}

/// The names of `n`, its siblings, their attributes and those attributes' text nodes, and the same
/// of their children.
///
/// # Safety
/// `n` is null or a node of a document the shim returned.
unsafe fn names(mut n: *mut xmlNode, out: &mut Vec<*const xmlChar>) {
    while !n.is_null() {
        // SAFETY: the caller's contract; only elements have `properties`.
        unsafe {
            out.push((*n).name);
            if (*n).type_ == XML_ELEMENT_NODE {
                let mut a = (*n).properties;
                while !a.is_null() {
                    out.push((*a).name);
                    names((*a).children, out);
                    a = (*a).next;
                }
            }
            names((*n).children, out);
            n = (*n).next;
        }
    }
}

/// A repeated name is one string of the document's, and with `XML_PARSE_NODICT` each node has its
/// own (decision 0023, item 8). The names read the same either way, also when there are more of them
/// than the shim remembers at once.
#[test]
fn names_are_shared_without_nodict() {
    let many: String = (0..500)
        .map(|k| format!("<n{k} a{}='x'>t</n{k}><n{}/><é{k}/>", k % 70, k % 90))
        .collect();
    for x in [
        "<p id='1'>t<p id='2'>t</p><!--c--><?p d?><é/><é/></p>".to_string(),
        format!("<r>{many}</r>"),
    ] {
        let mut read_names = Vec::new();
        for options in [0, XML_PARSE_NODICT] {
            let d = read(&x, options);
            assert!(!d.is_null());
            let mut v = Vec::new();
            // SAFETY: `d` is the shim's, and freed once, after its last use.
            unsafe {
                names((*d).children, &mut v);
                read_names.push(v.iter().map(|&p| s(p)).collect::<Vec<_>>());
            }
            let mut distinct = v.clone();
            distinct.sort();
            distinct.dedup();
            if options == 0 {
                // Counted by kind, so that the static names cannot hide the loss of the others.
                let shares = |fixed: bool| {
                    let mut seen = std::collections::HashMap::new();
                    v.iter().any(|&p| {
                        let name = s(p).unwrap();
                        (name == "text" || name == "comment") == fixed
                            && seen.insert(name, p) == Some(p)
                    })
                };
                assert!(shares(true), "the static names are shared");
                assert!(shares(false), "the document's own names are shared");
            } else {
                assert_eq!(distinct.len(), v.len(), "every name is its node's own");
            }
            // SAFETY: as above.
            unsafe { xmlFreeDoc(d) };
        }
        assert_eq!(read_names[0], read_names[1]);
    }
}

/// The nodes from `n` on and what they hold, in document order, as text: each struct checked to be
/// aligned, and its links checked.
///
/// # Safety
/// `n` is null or a first child in a document the shim returned.
unsafe fn dump(mut n: *mut xmlNode, parent: *mut xmlNode, out: &mut Vec<String>) {
    let mut prev = null_mut();
    while !n.is_null() {
        assert!(n.is_aligned());
        // SAFETY: the caller's contract; only elements have `nsDef` and `properties`.
        unsafe {
            assert_eq!(((*n).parent, (*n).prev), (parent, prev));
            out.push(format!(
                "{} {:?} {:?}",
                (*n).type_,
                s((*n).name),
                s((*n).content)
            ));
            if (*n).type_ == XML_ELEMENT_NODE {
                let mut d = (*n).nsDef;
                while !d.is_null() {
                    assert!(d.is_aligned());
                    out.push(format!("ns {:?} {:?}", s((*d).prefix), s((*d).href)));
                    d = (*d).next;
                }
                let mut a = (*n).properties;
                while !a.is_null() {
                    assert!(a.is_aligned());
                    out.push(format!("att {:?}", s((*a).name)));
                    dump((*a).children, a.cast(), out);
                    a = (*a).next;
                }
            }
            dump((*n).children, n, out);
            prev = n;
            n = (*n).next;
        }
    }
}

/// The tree reads the same whether it lives in the document's blocks or, with `XML_PARSE_NODICT`,
/// in one block per struct and string (decision 0023, item 8): for strings of every length around
/// the first blocks' sizes, longer than any shared block, and between many small nodes.
#[test]
fn the_tree_is_the_same_in_shared_blocks() {
    let mut docs: Vec<String> = [0, 1, 400, 511, 512, 2015, 2016, 2047, 2048, 5000, 2 << 20]
        .iter()
        .map(|&n| {
            let t = "é".repeat(n / 2) + &"x".repeat(n % 2);
            format!("<a b='{t}'><c/>{t}<d xmlns:p='u{t}' p:q='1'>{t}</d><!--{t}--><?p {t}?></a>")
        })
        .collect();
    docs.push(format!(
        "<r xmlns='v'>{}</r>",
        (0..40_000)
            .map(|k| format!("<n i='{k}'>{}</n>", "y".repeat(k % 13)))
            .collect::<String>()
    ));
    for x in docs {
        let [shared, own] = [0, XML_PARSE_NODICT].map(|options| {
            let d = read(&x, options | XML_PARSE_HUGE);
            assert!(!d.is_null(), "{} bytes: {:?}", x.len(), last());
            let mut out = Vec::new();
            // SAFETY: `d` is the shim's, and freed once, after its last use.
            unsafe {
                dump((*d).children, d.cast(), &mut out);
                xmlFreeDoc(d);
            }
            out
        });
        assert!(shared == own, "the trees differ for {} bytes", x.len());
    }
}

/// With `XML_PARSE_NODICT` a caller may replace a node's name, freeing the old one.
#[test]
fn a_name_can_be_replaced_with_nodict() {
    let d = read("<a><b/></a>", XML_PARSE_NODICT);
    assert!(!d.is_null());
    // SAFETY: `d` is the shim's; the name is a `malloc`ed string of the node's own, replaced by
    // another, which `xmlFreeDoc` frees.
    unsafe {
        let root = (*d).children;
        xmlFree((*root).name.cast_mut().cast());
        (*root).name = xmlMemStrdup(c"new".as_ptr()).cast();
        assert_eq!(s((*root).name).as_deref(), Some("new"));
        xmlFreeDoc(d);
    }
}

/// Every option bit is honored, accepted or refused as decision 0023, item 4, lists them.
#[test]
fn options_are_classified() {
    let honored = [
        XML_PARSE_DTDATTR,
        XML_PARSE_HUGE,
        XML_PARSE_NOENT,
        XML_PARSE_NOCDATA,
        XML_PARSE_NODICT,
    ];
    let accepted = [
        XML_PARSE_NOERROR,
        XML_PARSE_NOWARNING,
        XML_PARSE_PEDANTIC,
        XML_PARSE_SAX1,
        XML_PARSE_OLDSAX,
        XML_PARSE_NONET,
        XML_PARSE_NO_XXE,
        XML_PARSE_COMPACT,
        XML_PARSE_NOXINCNODE,
        XML_PARSE_NOBASEFIX,
        XML_PARSE_BIG_LINES,
        XML_PARSE_NO_SYS_CATALOG,
        XML_PARSE_SKIP_IDS,
    ];
    let refused = [
        (XML_PARSE_RECOVER, "XML_PARSE_RECOVER"),
        (XML_PARSE_DTDLOAD, "XML_PARSE_DTDLOAD"),
        (XML_PARSE_DTDVALID, "XML_PARSE_DTDVALID"),
        (XML_PARSE_XINCLUDE, "XML_PARSE_XINCLUDE"),
        (XML_PARSE_NOBLANKS, "XML_PARSE_NOBLANKS"),
        (XML_PARSE_NSCLEAN, "XML_PARSE_NSCLEAN"),
        (XML_PARSE_OLD10, "XML_PARSE_OLD10"),
        (XML_PARSE_IGNORE_ENC, "XML_PARSE_IGNORE_ENC"),
        (XML_PARSE_UNZIP, "XML_PARSE_UNZIP"),
        (XML_PARSE_CATALOG_PI, "XML_PARSE_CATALOG_PI"),
    ];
    for bit in 0..32 {
        let o: c_int = 1 << bit;
        let d = read("<a/>", o);
        if honored.contains(&o) || accepted.contains(&o) {
            assert!(!d.is_null(), "option bit {bit} refused");
            assert_eq!(last(), None);
            // SAFETY: `d` is the shim's.
            unsafe { xmlFreeDoc(d) };
        } else {
            assert!(d.is_null(), "option bit {bit} accepted");
            let (dom, code, msg, _) = last().expect("an error");
            assert_eq!((dom, code), (XML_FROM_PARSER, XML_ERR_ARGUMENT));
            let name = refused
                .iter()
                .find(|(b, _)| *b == o)
                .map_or("an option libxml2 2.15.4 does not define", |(_, n)| n);
            assert_eq!(msg, format!("pruvo: unsupported option {name}\n"));
        }
    }
    assert_eq!(honored.len() + accepted.len() + refused.len(), 28);
    // The lowest refused bit is the one named.
    assert!(read("<a/>", XML_PARSE_NSCLEAN | XML_PARSE_RECOVER).is_null());
    assert!(last().unwrap().2.contains("XML_PARSE_RECOVER"));
}

#[test]
fn arguments_and_encoding_are_checked() {
    let enc = CString::new("UTF-8").unwrap();
    // SAFETY: a valid buffer, URL null, encoding a C string.
    let d = unsafe { xmlReadMemory(c"<a/>".as_ptr(), 4, null(), enc.as_ptr(), 0) };
    assert!(d.is_null());
    assert_eq!(last().unwrap().1, XML_ERR_UNSUPPORTED_ENCODING);
    // SAFETY: a null buffer is checked before it is read.
    let d = unsafe { xmlReadMemory(null(), 4, null(), null(), 0) };
    assert!(d.is_null());
    assert_eq!(last().unwrap().1, XML_ERR_ARGUMENT);
    // SAFETY: a negative size is checked before the buffer is read.
    let d = unsafe { xmlReadMemory(c"<a/>".as_ptr(), -1, null(), null(), 0) };
    assert!(d.is_null());
    assert_eq!(last().unwrap().1, XML_ERR_ARGUMENT);
    // SAFETY: null is checked.
    assert!(unsafe { xmlParseDoc(null()) }.is_null());
    assert_eq!(last().unwrap().1, XML_ERR_ARGUMENT);
    // SAFETY: null is checked.
    assert!(unsafe { xmlReadFile(null(), null(), 0) }.is_null());
    assert_eq!(last().unwrap().1, XML_ERR_ARGUMENT);
}

#[test]
fn a_rejection_names_its_rule() {
    assert!(read("<a></b>", 0).is_null());
    let (dom, code, msg, str1) = last().unwrap();
    assert_eq!((dom, code), (XML_FROM_PARSER, XML_ERR_TAG_NAME_MISMATCH));
    assert_eq!(msg, "pruvo: WFC-ELEMENT-TYPE-MATCH\n");
    assert_eq!(str1.as_deref(), Some("WFC-ELEMENT-TYPE-MATCH"));
    // SAFETY: the error is valid until the next call; its level is read once.
    assert_eq!(unsafe { (*xmlGetLastError()).level }, XML_ERR_FATAL);
    assert!(read("<p:a/>", 0).is_null());
    assert_eq!(
        last().unwrap().0..last().unwrap().1 + 1,
        XML_FROM_NAMESPACE..XML_NS_ERR_UNDEFINED_NAMESPACE + 1
    );
    xmlResetLastError();
    assert_eq!(last(), None);
}

#[test]
fn limits_and_the_budget() {
    let lol = "<!DOCTYPE a [<!ENTITY a '0123456789'><!ENTITY b '&a;&a;&a;&a;&a;&a;&a;&a;&a;&a;'>\
               <!ENTITY c '&b;&b;&b;&b;&b;&b;&b;&b;&b;&b;'><!ENTITY d '&c;&c;&c;&c;&c;&c;&c;&c;&c;&c;'>\
               <!ENTITY e '&d;&d;&d;&d;&d;&d;&d;&d;&d;&d;'><!ENTITY f '&e;&e;&e;&e;&e;&e;&e;&e;&e;&e;'>]>\
               <a>&f;</a>";
    assert!(read(lol, 0).is_null());
    let (dom, code, msg, _) = last().unwrap();
    assert_eq!((dom, code), (XML_FROM_PARSER, XML_ERR_RESOURCE_LIMIT));
    assert!(msg.contains("entity expansion count"), "{msg}");
    // With HUGE the budget is 2^24 for every field: 111,110 references and 1,000,000 characters.
    let d = read(lol, XML_PARSE_HUGE);
    assert!(!d.is_null());
    // SAFETY: `d` is the shim's.
    unsafe { xmlFreeDoc(d) };
    // An explicit budget.
    let budget = |c: u64| {
        // SAFETY: a valid buffer; the rest null.
        unsafe {
            pruvoReadMemoryBudget(
                lol.as_ptr().cast(),
                lol.len() as c_int,
                null(),
                null(),
                0,
                8,
                c,
                2_000_000,
            )
        }
    };
    let d = budget(200_000);
    assert!(!d.is_null());
    // SAFETY: `d` is the shim's.
    unsafe { xmlFreeDoc(d) };
    assert!(budget(1000).is_null());
    assert_eq!(last().unwrap().1, XML_ERR_RESOURCE_LIMIT);
    // A budget field beyond 2^24 is refused by the gate, not parsed.
    assert!(budget((1 << 24) + 1).is_null());
    let (_, code, msg, _) = last().unwrap();
    assert_eq!(code, XML_ERR_RESOURCE_LIMIT);
    assert!(msg.contains("max_count"), "{msg}");
}

#[test]
fn the_tree_in_libxml2s_structs() {
    let x = "<?xml version='1.0' encoding='UTF-8'?><!--c--><p:a xmlns:p='urn:p' xmlns='urn:d' \
             p:x='1' y='2' xml:lang='en'>t<b/><?pi d?></p:a>";
    let url = c"file:///doc.xml";
    // SAFETY: valid buffer and URL.
    let d = unsafe { xmlReadMemory(x.as_ptr().cast(), x.len() as c_int, url.as_ptr(), null(), 0) };
    assert!(!d.is_null());
    assert_eq!(last(), None);
    // SAFETY: `d` is a document the shim returned; every pointer followed is part of it.
    unsafe {
        assert_eq!((*d).type_, XML_DOCUMENT_NODE);
        assert_eq!((*d).doc, d);
        assert_eq!(s((*d).version).as_deref(), Some("1.0"));
        assert_eq!(s((*d).encoding).as_deref(), Some("UTF-8"));
        assert_eq!((*d).standalone, -2);
        assert_eq!(s((*d).URL).as_deref(), Some("file:///doc.xml"));
        assert!((*d).intSubset.is_null());
        let comment = (*d).children;
        assert_eq!((*comment).type_, XML_COMMENT_NODE);
        assert_eq!(s((*comment).content).as_deref(), Some("c"));
        assert_eq!((*comment).parent, d.cast());
        let a = xmlDocGetRootElement(d);
        assert_eq!((*comment).next, a);
        assert_eq!((*a).prev, comment);
        assert_eq!((*d).last, a);
        assert_eq!(s((*a).name).as_deref(), Some("a"));
        let p = (*a).nsDef;
        assert_eq!(s((*p).prefix).as_deref(), Some("p"));
        assert_eq!(s((*p).href).as_deref(), Some("urn:p"));
        let dflt = (*p).next;
        assert!((*dflt).prefix.is_null());
        assert!((*dflt).next.is_null());
        assert_eq!((*a).ns, p);
        let x1 = (*a).properties;
        assert_eq!(s((*x1).name).as_deref(), Some("x"));
        assert_eq!((*x1).ns, p);
        assert_eq!((*x1).parent, a);
        let v = (*x1).children;
        assert_eq!(((*v).type_, (*v).parent), (XML_TEXT_NODE, x1.cast()));
        assert_eq!(s((*v).content).as_deref(), Some("1"));
        let y = (*x1).next;
        assert!((*y).ns.is_null());
        assert_eq!((*y).prev, x1);
        let lang = (*y).next;
        assert_eq!((*lang).ns, (*d).oldNs);
        assert_eq!(s((*(*d).oldNs).prefix).as_deref(), Some("xml"));
        let t = (*a).children;
        assert_eq!(s((*t).name).as_deref(), Some("text"));
        assert_eq!(s((*t).content).as_deref(), Some("t"));
        let b = (*t).next;
        assert_eq!((*b).ns, dflt);
        assert_eq!((*b).parent, a);
        let pi = (*b).next;
        assert_eq!(
            ((*pi).type_, s((*pi).name), s((*pi).content)),
            (XML_PI_NODE, Some("pi".into()), Some("d".into()))
        );
        assert_eq!((*a).last, pi);
        assert!((*pi).next.is_null());
        xmlFreeDoc(d);
    }
}

#[test]
fn defaulted_attributes_need_dtdattr() {
    let x = "<!DOCTYPE a [<!ATTLIST a d CDATA 'v'>]><a/>";
    for (o, has) in [(0, false), (XML_PARSE_DTDATTR, true)] {
        let d = read(x, o);
        // SAFETY: `d` is the shim's.
        unsafe {
            assert_eq!(!(*xmlDocGetRootElement(d)).properties.is_null(), has);
            assert_eq!((*d).parseFlags, o);
            xmlFreeDoc(d);
        }
    }
}

#[test]
fn parse_doc_and_read_file() {
    let x = CString::new("<a>x</a>").unwrap();
    // SAFETY: a C string.
    let d = unsafe { xmlParseDoc(x.as_ptr().cast()) };
    assert!(!d.is_null());
    // SAFETY: `d` is the shim's.
    unsafe { xmlFreeDoc(d) };
    let dir = std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let f = dir.join("capi-read-file.xml");
    std::fs::write(&f, "<a/>").unwrap();
    let name = CString::new(f.to_str().unwrap()).unwrap();
    // SAFETY: a C string.
    let d = unsafe { xmlReadFile(name.as_ptr(), null(), 0) };
    assert!(!d.is_null());
    // SAFETY: `d` is the shim's.
    unsafe {
        assert_eq!(s((*d).URL).as_deref(), name.to_str().ok());
        xmlFreeDoc(d);
    }
    let missing = CString::new(dir.join("no-such-file.xml").to_str().unwrap()).unwrap();
    // SAFETY: a C string.
    assert!(unsafe { xmlReadFile(missing.as_ptr(), null(), 0) }.is_null());
    assert_eq!(last().unwrap().1, XML_ERR_SYSTEM);
}

#[test]
fn deep_documents_are_built_and_freed() {
    let n = 100_000;
    let x = format!("{}{}", "<a>".repeat(n), "</a>".repeat(n));
    let d = read(&x, 0);
    assert!(!d.is_null());
    // SAFETY: `d` is the shim's; each element has one child element but the last.
    unsafe {
        let mut e = xmlDocGetRootElement(d);
        let mut depth = 1;
        while !(*e).children.is_null() {
            e = (*e).children;
            depth += 1;
        }
        assert_eq!(depth, n);
        xmlFreeDoc(d);
    }
}

#[test]
fn errors_are_per_thread() {
    assert!(read("<a></b>", 0).is_null());
    std::thread::spawn(|| {
        assert_eq!(last(), None);
        assert!(read("<a/><b/>", 0).is_null());
        assert_eq!(last().unwrap().3.as_deref(), Some("P-1-DOCUMENT"));
    })
    .join()
    .unwrap();
    assert_eq!(last().unwrap().3.as_deref(), Some("WFC-ELEMENT-TYPE-MATCH"));
    // A success clears the last error.
    let d = read("<a/>", 0);
    assert_eq!(last(), None);
    // SAFETY: `d` is the shim's.
    unsafe { xmlFreeDoc(d) };
}

#[test]
fn the_allocator_variables() {
    // SAFETY: `xmlMemStrdup` copies a C string; `xmlFree` frees what it returns.
    unsafe {
        let p = xmlMemStrdup(c"abc".as_ptr());
        assert_eq!(CStr::from_ptr(p).to_str(), Ok("abc"));
        xmlFree(p.cast());
        xmlFreeDoc(null_mut());
    }
    assert!(root_of_null_is_null());
}

fn root_of_null_is_null() -> bool {
    // SAFETY: null is allowed.
    unsafe { xmlDocGetRootElement(null()) }.is_null()
}

#[test]
fn every_rule_code_is_in_its_family() {
    use pruvo_xml_spec::rules::Rule;
    let ns_rules = [
        Rule::NscReservedPrefixesAndNamespaceNames,
        Rule::NscPrefixDeclared,
        Rule::NscNoPrefixUndeclaring,
        Rule::NscAttributesUnique,
        Rule::NsP7QName,
        Rule::NsP4NcName,
    ];
    for r in ns_rules {
        let c = codes::rule_code(r);
        assert_eq!(c.domain, XML_FROM_NAMESPACE, "{}", r.id());
        assert!((200..300).contains(&c.code));
    }
    assert_eq!(codes::rule_code(Rule::P1Document).domain, XML_FROM_PARSER);
}
