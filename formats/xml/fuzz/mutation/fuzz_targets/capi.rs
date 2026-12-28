//! The FFI shim's C entry points on bytes from libFuzzer (decision 0023, Consequences; plan §7
//! step 6): the trusted code the proofs do not reach. Each input is parsed with
//! `xmlReadMemory`, under options taken from its first byte, and every node of the returned tree
//! is read through the C structs and the accessors (`xmlGetProp`, `xmlGetNsProp`, `xmlHasProp`,
//! `xmlNodeGetContent`, `xmlSearchNs`, `xmlSearchNsByHref`), whose strings are freed with
//! `xmlFree`; then `xmlFreeDoc`. Run under AddressSanitizer, a crash is a memory error in the
//! shim's `unsafe` code, a leak is a tree or string not freed, and a failed `assert!` an error
//! contract broken.
#![no_main]

use libfuzzer_sys::fuzz_target;
use pruvo_xml_ffi::capi::access::*;
use pruvo_xml_ffi::capi::alloc::xmlFree;
use pruvo_xml_ffi::capi::error::xmlGetLastError;
use pruvo_xml_ffi::capi::free::xmlFreeDoc;
use pruvo_xml_ffi::capi::read::{xmlDocGetRootElement, xmlReadMemory};
use pruvo_xml_ffi::capi::types::*;
use std::os::raw::c_int;
use std::ptr::null;

/// The options a first byte picks: each bit of it turns on one option, honored or accepted, and
/// bit 7 one that is refused.
const OPTIONS: [c_int; 8] = [
    XML_PARSE_DTDATTR,
    XML_PARSE_NOENT,
    XML_PARSE_NOCDATA,
    XML_PARSE_NOERROR,
    XML_PARSE_NONET,
    XML_PARSE_NODICT,
    XML_PARSE_PEDANTIC,
    XML_PARSE_RECOVER,
];

/// Frees a string an accessor returned.
///
/// # Safety
/// `s` is null or a string the shim returned to the caller.
unsafe fn take(s: *mut xmlChar) {
    if !s.is_null() {
        // SAFETY: the caller's contract; the shim's strings are freed with `xmlFree`.
        unsafe { xmlFree(s.cast()) };
    }
}

/// Reads every node of the tree under `first` the way a C caller does, without recursion, and
/// checks each node's `doc`, `parent` and `prev` links.
///
/// # Safety
/// `doc` is a document the shim returned, and `first` its first child.
unsafe fn walk(doc: *mut xmlDoc, first: *mut xmlNode) {
    // Each entry: a first child and the parent every one of its siblings must point at.
    let mut stack = vec![(first, doc.cast::<xmlNode>())];
    // SAFETY: every pointer followed is a link of the shim's tree.
    unsafe {
        while let Some((mut n, parent)) = stack.pop() {
            let mut prev: *mut xmlNode = std::ptr::null_mut();
            while !n.is_null() {
                assert_eq!((*n).doc, doc);
                assert_eq!((*n).parent, parent);
                assert_eq!((*n).prev, prev);
                take(xmlNodeGetContent(n));
                if (*n).type_ == XML_ELEMENT_NODE {
                    let mut a = (*n).properties;
                    while !a.is_null() {
                        assert_eq!((*a).parent, n);
                        let href = if (*a).ns.is_null() {
                            null()
                        } else {
                            (*(*a).ns).href
                        };
                        assert!(!xmlHasProp(n, (*a).name).is_null());
                        take(xmlGetProp(n, (*a).name));
                        take(xmlGetNsProp(n, (*a).name, href));
                        take(xmlNodeGetContent(a.cast()));
                        if !href.is_null() {
                            xmlSearchNsByHref(doc, a.cast(), href);
                        }
                        a = (*a).next;
                    }
                    let mut d = (*n).nsDef;
                    while !d.is_null() {
                        xmlSearchNs(doc, n, (*d).prefix);
                        xmlSearchNsByHref(doc, n, (*d).href);
                        d = (*d).next;
                    }
                    if !(*n).ns.is_null() {
                        assert!(!xmlSearchNs(doc, n, (*(*n).ns).prefix).is_null());
                    }
                    if !(*n).children.is_null() {
                        stack.push(((*n).children, n));
                    }
                }
                prev = n;
                n = (*n).next;
            }
        }
    }
}

fuzz_target!(|data: &[u8]| {
    let Some((&pick, doc)) = data.split_first() else {
        return;
    };
    let options = OPTIONS
        .iter()
        .enumerate()
        .filter(|(i, _)| pick & (1 << i) != 0)
        .fold(0, |o, (_, b)| o | b);
    let Ok(size) = c_int::try_from(doc.len()) else {
        return;
    };
    // SAFETY: the buffer is `doc`, of `size` bytes; URL and encoding are null.
    let d = unsafe { xmlReadMemory(doc.as_ptr().cast(), size, null(), null(), options) };
    let err = xmlGetLastError();
    if d.is_null() {
        // A refusal or rejection always says why.
        assert!(!err.is_null());
        // SAFETY: a non-null last error is valid until the next call on this thread.
        let code = unsafe { (*err).code };
        assert_ne!(
            code, XML_ERR_INTERNAL_ERROR,
            "an internal error: a broken invariant"
        );
        if options & XML_PARSE_RECOVER != 0 {
            assert_eq!(code, XML_ERR_ARGUMENT);
        }
        return;
    }
    assert!(err.is_null());
    // A refused option never gives a document.
    assert_eq!(
        options & XML_PARSE_RECOVER,
        0,
        "a refused option was accepted"
    );
    // SAFETY: `d` is the shim's document, walked once and freed once.
    unsafe {
        assert!(!xmlDocGetRootElement(d).is_null());
        take(xmlNodeGetContent(d.cast()));
        walk(d, (*d).children);
        xmlFreeDoc(d);
    }
});
