//! The preload library's entry points on bytes from libFuzzer (decision 0024, item 7): the
//! replay, the element handlers, the push buffer and the encoding conversion, all trusted code
//! the proofs do not reach.
//!
//! `pruvo-xml-preload` is linked into this binary, ahead of the pinned shared libxml2, with its
//! symbols exported (`build.rs`). So libxml2 calls this binary's `xmlSAX2StartElementNs` as the
//! preload library's would be called under `LD_PRELOAD`.
//!
//! Each input's first byte picks how it is read (memory, IO or push, and the push chunk size),
//! the second the options and the caller-named encoding. libxml2 builds the tree from the
//! replay. Then every node is walked, checking that:
//! - its links are consistent;
//! - an element's or attribute's `ns` is the innermost declaration of its prefix in scope, as
//!   libxml2's own `xmlSearchNs` finds it;
//! - the context's node stack is empty after the parse.
//!
//! The same bytes are also parsed by libxml2's own `xmlCtxtReadMemory`, found with
//! `dlsym(RTLD_NEXT)`. Where both accept, every element's and attribute's local name, prefix
//! and namespace name must be libxml2's, in the same order: that is what the element handlers
//! build, and where a wrong declaration would show. Inputs with a `%` byte are not compared:
//! after an external parameter entity it does not read, the verified parser applies no further
//! declarations (XML 1.0 §5.1), so no defaults or defaulted namespace declarations, and libxml2
//! still applies them, as the ABI test's `DTDATTR` run leaves out `not-sa` documents for.
//!
//! Run under AddressSanitizer, a crash is a memory error, a leak a node or buffer not freed, and
//! a failed `assert!` a broken invariant.
#![no_main]

use libfuzzer_sys::fuzz_target;
use pruvo_preload as _;
use pruvo_xml_ffi_core::types::*;
use std::os::raw::{c_char, c_int, c_void};
use std::ptr::{null, null_mut};

// libxml2, linked last (`build.rs`), so the functions below that `pruvo-xml-preload` defines
// resolve to its definitions, not libxml2's.
unsafe extern "C" {
    fn xmlNewParserCtxt() -> *mut xmlParserCtxt;
    fn xmlCtxtUseOptions(ctxt: *mut xmlParserCtxt, options: c_int) -> c_int;
    fn xmlFreeDoc(doc: *mut xmlDoc);
    fn xmlSearchNs(doc: *mut xmlDoc, node: *mut xmlNode, prefix: *const xmlChar) -> *mut xmlNs;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
}

type ReadMemory = unsafe extern "C" fn(
    *mut xmlParserCtxt,
    *const c_char,
    c_int,
    *const c_char,
    *const c_char,
    c_int,
) -> *mut xmlDoc;

/// libxml2's own `xmlCtxtReadMemory`, the next definition after this binary's.
fn libxml2_read() -> ReadMemory {
    static F: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    let p = *F.get_or_init(|| {
        // SAFETY: a NUL-terminated name; RTLD_NEXT is `(void *)-1` in glibc.
        let p = unsafe {
            dlsym(
                std::ptr::without_provenance_mut(usize::MAX),
                c"xmlCtxtReadMemory".as_ptr(),
            )
        };
        assert!(!p.is_null(), "libxml2's xmlCtxtReadMemory");
        p as usize
    });
    // SAFETY: the address of libxml2 2.15.4's `xmlCtxtReadMemory`.
    unsafe { std::mem::transmute::<usize, ReadMemory>(p) }
}

/// A C string as bytes, `None` for null.
///
/// # Safety
/// `p` is null or NUL-terminated.
unsafe fn bytes<'a>(p: *const xmlChar) -> Option<&'a [u8]> {
    // SAFETY: the caller's contract.
    (!p.is_null()).then(|| unsafe { std::ffi::CStr::from_ptr(p.cast()) }.to_bytes())
}

/// Every element and attribute of a tree in document order: `(local, prefix, namespace)`, an
/// attribute marked by a leading `@`.
///
/// # Safety
/// `doc` is a document libxml2 built.
unsafe fn names(doc: *mut xmlDoc) -> Vec<(Vec<u8>, Option<Vec<u8>>, Option<Vec<u8>>)> {
    let mut out = Vec::new();
    // SAFETY: every pointer followed is a link of libxml2's tree.
    unsafe {
        let ns_of = |ns: *mut xmlNs| {
            if ns.is_null() {
                (None, None)
            } else {
                (
                    bytes((*ns).prefix).map(<[u8]>::to_vec),
                    bytes((*ns).href).map(<[u8]>::to_vec),
                )
            }
        };
        let mut stack = vec![(*doc).children];
        while let Some(mut n) = stack.pop() {
            while !n.is_null() {
                if (*n).type_ == XML_ELEMENT_NODE {
                    let (p, h) = ns_of((*n).ns);
                    out.push((bytes((*n).name).unwrap_or_default().to_vec(), p, h));
                    let mut a = (*n).properties;
                    while !a.is_null() {
                        let (p, h) = ns_of((*a).ns);
                        let mut name = b"@".to_vec();
                        name.extend_from_slice(bytes((*a).name).unwrap_or_default());
                        out.push((name, p, h));
                        a = (*a).next;
                    }
                    if !(*n).children.is_null() {
                        // Its children before its next sibling: document order.
                        stack.push((*n).next);
                        n = (*n).children;
                        continue;
                    }
                }
                n = (*n).next;
            }
        }
    }
    out
}

// The preload library's functions, defined in this binary by `pruvo-xml-preload`.
unsafe extern "C" {
    fn xmlCtxtReadMemory(
        ctxt: *mut xmlParserCtxt,
        buffer: *const c_char,
        size: c_int,
        url: *const c_char,
        encoding: *const c_char,
        options: c_int,
    ) -> *mut xmlDoc;
    fn xmlCtxtReadIO(
        ctxt: *mut xmlParserCtxt,
        ioread: Option<unsafe extern "C" fn(*mut c_void, *mut c_char, c_int) -> c_int>,
        ioclose: Option<unsafe extern "C" fn(*mut c_void) -> c_int>,
        ioctx: *mut c_void,
        url: *const c_char,
        encoding: *const c_char,
        options: c_int,
    ) -> *mut xmlDoc;
    fn xmlCreatePushParserCtxt(
        sax: *mut xmlSAXHandler,
        user_data: *mut c_void,
        chunk: *const c_char,
        size: c_int,
        filename: *const c_char,
    ) -> *mut xmlParserCtxt;
    fn xmlCtxtResetPush(
        ctxt: *mut xmlParserCtxt,
        chunk: *const c_char,
        size: c_int,
        filename: *const c_char,
        encoding: *const c_char,
    ) -> c_int;
    fn xmlParseChunk(
        ctxt: *mut xmlParserCtxt,
        chunk: *const c_char,
        size: c_int,
        t: c_int,
    ) -> c_int;
    fn xmlFreeParserCtxt(ctxt: *mut xmlParserCtxt);
    fn xmlSAX2StartElementNs();
    fn xmlSAX2EndElementNs();
}

/// The options the second byte's low six bits pick, one bit each; the high two bits pick the
/// encoding.
const OPTIONS: [c_int; 6] = [
    XML_PARSE_DTDATTR,
    XML_PARSE_NOENT,
    XML_PARSE_NOCDATA,
    XML_PARSE_NOERROR,
    XML_PARSE_NODICT,
    XML_PARSE_RECOVER,
];

const ENCODINGS: [&std::ffi::CStr; 3] = [c"UTF-16LE", c"ISO-8859-1", c"UTF-32BE"];

/// An input read through `xmlCtxtReadIO`, `step` bytes at a time.
struct Io<'a> {
    rest: &'a [u8],
    step: usize,
}

unsafe extern "C" fn io_read(ctx: *mut c_void, buf: *mut c_char, len: c_int) -> c_int {
    // SAFETY: `ctx` is the `Io` the target passed; `buf` holds `len` bytes.
    unsafe {
        let io = &mut *ctx.cast::<Io<'_>>();
        let n = io.rest.len().min(io.step).min(len.max(0) as usize);
        std::ptr::copy_nonoverlapping(io.rest.as_ptr(), buf.cast(), n);
        io.rest = &io.rest[n..];
        n as c_int
    }
}

unsafe extern "C" fn io_close(_: *mut c_void) -> c_int {
    0
}

/// Checks every node under `first` and its siblings, without recursion.
///
/// # Safety
/// `doc` is a document libxml2 built, and `first` its first child.
unsafe fn walk(doc: *mut xmlDoc, first: *mut xmlNode) {
    let mut stack = vec![(first, doc.cast::<xmlNode>())];
    // SAFETY: every pointer followed is a link of libxml2's tree.
    unsafe {
        while let Some((mut n, parent)) = stack.pop() {
            let mut prev: *mut xmlNode = null_mut();
            while !n.is_null() {
                assert_eq!((*n).parent, parent);
                assert_eq!((*n).prev, prev);
                assert_eq!((*n).doc, doc);
                if (*n).type_ == XML_ELEMENT_NODE {
                    let ns = (*n).ns;
                    if !ns.is_null() {
                        assert_eq!(xmlSearchNs(doc, n, (*ns).prefix), ns, "element ns");
                    }
                    let mut a = (*n).properties;
                    while !a.is_null() {
                        assert_eq!((*a).parent, n);
                        let ans = (*a).ns;
                        if !ans.is_null() {
                            assert!(!(*ans).prefix.is_null(), "an attribute in a default ns");
                            assert_eq!(xmlSearchNs(doc, n, (*ans).prefix), ans, "attribute ns");
                        }
                        a = (*a).next;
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
    // Kept in the binary, so libxml2's default handler resolves to them.
    std::hint::black_box((
        xmlSAX2StartElementNs as *const () as usize,
        xmlSAX2EndElementNs as *const () as usize,
    ));
    let [how, opts, doc_bytes @ ..] = data else {
        return;
    };
    let mut options = 0;
    for (i, o) in OPTIONS.iter().enumerate() {
        if opts & (1 << i) != 0 {
            options |= o;
        }
    }
    let encoding = match opts >> 6 {
        0 => null(),
        e => ENCODINGS[usize::from(e) - 1].as_ptr(),
    };
    let size = doc_bytes.len() as c_int;
    let ptr = doc_bytes.as_ptr().cast::<c_char>();
    let step = usize::from(how >> 2) + 1;
    // SAFETY: every call gets a live context and buffers of the sizes passed.
    unsafe {
        let (ctxt, doc) = match how & 3 {
            0 | 1 => {
                let c = xmlNewParserCtxt();
                (
                    c,
                    xmlCtxtReadMemory(c, ptr, size, c"m.xml".as_ptr(), encoding, options),
                )
            }
            2 => {
                let c = xmlNewParserCtxt();
                let mut io = Io {
                    rest: doc_bytes,
                    step,
                };
                let d = xmlCtxtReadIO(
                    c,
                    Some(io_read),
                    Some(io_close),
                    (&raw mut io).cast(),
                    null(),
                    encoding,
                    options,
                );
                (c, d)
            }
            _ => {
                let c = xmlCreatePushParserCtxt(null_mut(), null_mut(), null(), 0, null());
                xmlCtxtUseOptions(c, options);
                let first = doc_bytes.len().min(4);
                let mut d = null_mut();
                if xmlCtxtResetPush(c, ptr, first as c_int, null(), encoding) == 0 {
                    for chunk in doc_bytes[first..].chunks(step) {
                        xmlParseChunk(c, chunk.as_ptr().cast(), chunk.len() as c_int, 0);
                    }
                    xmlParseChunk(c, null(), 0, 1);
                    d = (*c).myDoc;
                    (*c).myDoc = null_mut();
                    if !d.is_null() && (*c).wellFormed == 0 {
                        xmlFreeDoc(d);
                        d = null_mut();
                    }
                }
                (c, d)
            }
        };
        assert!(!ctxt.is_null());
        assert!(
            (*ctxt).node.is_null() && (*ctxt).nodeNr == 0,
            "node stack left"
        );
        if doc.is_null() {
            assert!((*ctxt).wellFormed == 0 && (*ctxt).errNo != 0);
        } else {
            assert_eq!(
                options & XML_PARSE_RECOVER,
                0,
                "a refused option was accepted"
            );
            walk(doc, (*doc).children);
            let lib_ctxt = xmlNewParserCtxt();
            let flags =
                options | XML_PARSE_NOENT | XML_PARSE_NOCDATA | XML_PARSE_NONET | XML_PARSE_NO_XXE;
            let theirs = libxml2_read()(lib_ctxt, ptr, size, null(), encoding, flags);
            if !theirs.is_null() {
                if !doc_bytes.contains(&b'%') {
                    assert!(names(doc) == names(theirs), "names differ from libxml2's");
                }
                xmlFreeDoc(theirs);
            }
            xmlFreeParserCtxt(lib_ctxt);
            xmlFreeDoc(doc);
        }
        xmlFreeParserCtxt(ctxt);
    }
});
