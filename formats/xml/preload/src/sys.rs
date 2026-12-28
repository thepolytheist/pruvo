#![deny(unsafe_op_in_unsafe_fn, clippy::undocumented_unsafe_blocks)]

//! The C side of the preload library (decision 0024, items 2, 3 and 5): the functions it exports
//! over libxml2's, the libxml2 functions it calls, and every raw pointer.
//!
//! libxml2 is not linked: every function the library calls is looked up once, when first
//! needed, with `dlsym`, in the libxml2 the process has already loaded, found by its soname with
//! `RTLD_NOLOAD`. A lookup in that handle searches libxml2 and its dependencies, not this library,
//! so it finds libxml2's own versions of the functions this library replaces. It finds libxml2
//! loaded with `RTLD_LOCAL` too, as Python loads an extension such as lxml's and its libraries;
//! the global search order would not. Without that soname loaded, the lookups fall back to
//! `RTLD_NEXT` and `RTLD_DEFAULT`, for a libxml2 linked under another name. So the library builds
//! and links without libxml2, and in a process without libxml2 every entry point fails cleanly.
//!
//! The element handlers. libxml2's `xmlSAX2StartElementNs` finds the namespace of a prefix in a
//! table only libxml2's own parser fills, so it cannot build the elements of a replay. This
//! library exports its own `xmlSAX2StartElementNs` and `xmlSAX2EndElementNs`. libxml2 installs
//! those as the default SAX2 handlers, through its symbol table. During a replay on a context,
//! they build the element with libxml2's tree functions and point it at the `xmlNs` the plan
//! names. On any other context they call libxml2's own.
//!
//! The push parser (decision 0024, item 4). Each XML push context's bytes are kept in a table
//! keyed by the context's address, within decision 0022's input limit, and parsed whole when the
//! last chunk comes. `xmlCtxtReset` and `xmlFreeParserCtxt` drop a context's entry. An HTML
//! context, one whose `html` field is set, goes to libxml2's own functions throughout.

#![allow(non_snake_case)] // libxml2's parameter names, such as `URL`

use crate::encoding::{self, EncodingError};
use crate::plan::{self, Event, Plan, QName, Start};
use pruvo_xml_ffi_core::codes::{self, Options};
use pruvo_xml_ffi_core::entry::{MAX_INPUT_LEN, SizeError, parse_checked};
use pruvo_xml_ffi_core::tree::{self, NsRef};
use pruvo_xml_ffi_core::types::*;
use pruvo_xml_spec::interp::outcome::OutcomeX;
use std::cell::RefCell;
use std::collections::HashMap;
use std::ffi::{CStr, CString};
use std::os::raw::{c_char, c_int, c_void};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::ptr::{null, null_mut};
use std::sync::{LazyLock, Mutex, OnceLock};

unsafe extern "C" {
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    fn dlopen(filename: *const c_char, flags: c_int) -> *mut c_void;
}

/// glibc's `RTLD_LAZY`.
const RTLD_LAZY: c_int = 1;
/// glibc's `RTLD_NOLOAD`: return a handle only to an object already loaded.
const RTLD_NOLOAD: c_int = 4;
/// The soname of libxml2 2.15.
const LIBXML2_SONAME: &CStr = c"libxml2.so.16";

/// glibc's `RTLD_NEXT`: the next object after this one in the search order.
fn rtld_next() -> *mut c_void {
    std::ptr::without_provenance_mut(usize::MAX)
}

/// glibc's `RTLD_DEFAULT`: the global search order.
const RTLD_DEFAULT: *mut c_void = null_mut();

type Realloc = unsafe extern "C" fn(*mut c_void, usize) -> *mut c_void;
type Free = unsafe extern "C" fn(*mut c_void);
type EntityLoader =
    unsafe extern "C" fn(*const c_char, *const c_char, *mut xmlParserCtxt) -> *mut xmlParserInput;
/// `xmlResourceLoader`: user data, URL, public ID, resource type, input flags, the input made.
type ResourceLoader = unsafe extern "C" fn(
    *mut c_void,
    *const c_char,
    *const c_char,
    c_int,
    c_int,
    *mut *mut xmlParserInput,
) -> c_int;
/// `xmlInputReadCallback`.
type InputRead = unsafe extern "C" fn(*mut c_void, *mut c_char, c_int) -> c_int;
/// `xmlInputCloseCallback`.
type InputClose = unsafe extern "C" fn(*mut c_void) -> c_int;
type GenericErrorFunc = unsafe extern "C" fn(*mut c_void, *const c_char, ...);

/// The libxml2 functions and variables this library uses.
struct Lib {
    new_doc_node: unsafe extern "C" fn(
        *mut xmlDoc,
        *mut xmlNs,
        *const xmlChar,
        *const xmlChar,
    ) -> *mut xmlNode,
    new_ns: unsafe extern "C" fn(*mut xmlNode, *const xmlChar, *const xmlChar) -> *mut xmlNs,
    new_ns_prop: unsafe extern "C" fn(
        *mut xmlNode,
        *mut xmlNs,
        *const xmlChar,
        *const xmlChar,
    ) -> *mut xmlAttr,
    add_child: unsafe extern "C" fn(*mut xmlNode, *mut xmlNode) -> *mut xmlNode,
    free_node: unsafe extern "C" fn(*mut xmlNode),
    /// The thread's node-registration callback, which libxml2 calls on each new node.
    register_node: unsafe extern "C" fn() -> *mut Option<unsafe extern "C" fn(*mut xmlNode)>,
    search_ns: unsafe extern "C" fn(*mut xmlDoc, *mut xmlNode, *const xmlChar) -> *mut xmlNs,
    strdup: unsafe extern "C" fn(*const xmlChar) -> *mut xmlChar,
    dict_lookup: unsafe extern "C" fn(*mut c_void, *const xmlChar, c_int) -> *const xmlChar,
    new_input_from_memory:
        unsafe extern "C" fn(*const c_char, *const c_void, usize, c_int) -> *mut xmlParserInput,
    push_input: unsafe extern "C" fn(*mut xmlParserCtxt, *mut xmlParserInput) -> c_int,
    pop_input: unsafe extern "C" fn(*mut xmlParserCtxt) -> *mut xmlParserInput,
    free_input: unsafe extern "C" fn(*mut xmlParserInput),
    ctxt_reset: unsafe extern "C" fn(*mut xmlParserCtxt),
    use_options: unsafe extern "C" fn(*mut xmlParserCtxt, c_int) -> c_int,
    get_document: unsafe extern "C" fn(*mut xmlParserCtxt) -> *mut xmlDoc,
    new_ctxt: unsafe extern "C" fn() -> *mut xmlParserCtxt,
    free_ctxt: unsafe extern "C" fn(*mut xmlParserCtxt),
    copy_error: unsafe extern "C" fn(*const xmlError, *mut xmlError) -> c_int,
    last_error: unsafe extern "C" fn() -> *mut xmlError,
    structured_error: unsafe extern "C" fn() -> *mut Option<xmlStructuredErrorFunc>,
    structured_error_ctx: unsafe extern "C" fn() -> *mut *mut c_void,
    generic_error: unsafe extern "C" fn() -> *mut Option<GenericErrorFunc>,
    generic_error_ctx: unsafe extern "C" fn() -> *mut *mut c_void,
    format_error: unsafe extern "C" fn(*const xmlError, Option<GenericErrorFunc>, *mut c_void),
    /// `xmlMemGet`: libxml2's allocator as `xmlMemSetup` last set it. libxml2 frees the
    /// context's node table and the strings it hands over with its own allocator, so this library
    /// grows and frees them with the same one. Read at each use, through the function rather than
    /// the `xmlFree` and `xmlRealloc` variables: in an executable that refers to those variables,
    /// they are copied into the executable, and only libxml2's own code sees which copy is live.
    mem_get: unsafe extern "C" fn(
        *mut Option<Free>,
        *mut *mut c_void,
        *mut Option<Realloc>,
        *mut *mut c_void,
    ) -> c_int,
    canonic_path: unsafe extern "C" fn(*const xmlChar) -> *mut xmlChar,
    get_entity_loader: unsafe extern "C" fn() -> Option<EntityLoader>,
    remove_id: unsafe extern "C" fn(*mut xmlDoc, *mut xmlAttr) -> c_int,
    /// libxml2's SAX1 tree builders, which build the same tree as the SAX2 ones.
    sax1_start: *mut c_void,
    sax1_end: *mut c_void,
    /// libxml2's own versions of the functions this library replaces.
    orig_start: startElementNsSAX2Func,
    orig_end: endElementNsSAX2Func,
    orig_ctxt_read_memory: unsafe extern "C" fn(
        *mut xmlParserCtxt,
        *const c_char,
        c_int,
        *const c_char,
        *const c_char,
        c_int,
    ) -> *mut xmlDoc,
    orig_ctxt_read_file: unsafe extern "C" fn(
        *mut xmlParserCtxt,
        *const c_char,
        *const c_char,
        c_int,
    ) -> *mut xmlDoc,
    orig_ctxt_read_io: unsafe extern "C" fn(
        *mut xmlParserCtxt,
        Option<InputRead>,
        Option<InputClose>,
        *mut c_void,
        *const c_char,
        *const c_char,
        c_int,
    ) -> *mut xmlDoc,
    orig_create_push: unsafe extern "C" fn(
        *mut xmlSAXHandler,
        *mut c_void,
        *const c_char,
        c_int,
        *const c_char,
    ) -> *mut xmlParserCtxt,
    orig_parse_chunk:
        unsafe extern "C" fn(*mut xmlParserCtxt, *const c_char, c_int, c_int) -> c_int,
    orig_reset_push: unsafe extern "C" fn(
        *mut xmlParserCtxt,
        *const c_char,
        c_int,
        *const c_char,
        *const c_char,
    ) -> c_int,
}

// SAFETY: every field is a function or the address of a process-wide variable of libxml2;
// sharing them between threads is what libxml2 itself does.
unsafe impl Send for Lib {}
// SAFETY: as for `Send`.
unsafe impl Sync for Lib {}

/// The address of `name`, looked up in `handle`.
fn sym(handle: *mut c_void, name: &CStr) -> Option<*mut c_void> {
    // SAFETY: `name` is NUL-terminated; `dlsym` only reads it.
    let p = unsafe { dlsym(handle, name.as_ptr()) };
    (!p.is_null()).then_some(p)
}

/// A looked-up address as a function pointer of type `F`.
///
/// # Safety
/// `F` is a function pointer type whose C signature is the looked-up function's.
unsafe fn as_fn<F: Copy>(p: *mut c_void) -> F {
    assert_eq!(size_of::<F>(), size_of::<*mut c_void>());
    // SAFETY: the caller's contract; the sizes are equal.
    unsafe { std::mem::transmute_copy(&p) }
}

/// The function `$name` in `$h`, as the type of the field it is assigned to.
macro_rules! f {
    ($h:expr, $name:literal) => {{
        let p = sym($h, $name)?;
        // SAFETY: `$name` is a libxml2 2.15.4 function whose C signature is the field's type.
        unsafe { as_fn(p) }
    }};
}

fn load() -> Option<Lib> {
    // SAFETY: the name is NUL-terminated; with `RTLD_NOLOAD` nothing is loaded or initialized, and
    // the handle, if any, keeps a library that was already loaded loaded.
    let h = unsafe { dlopen(LIBXML2_SONAME.as_ptr(), RTLD_LAZY | RTLD_NOLOAD) };
    let (d, n) = if h.is_null() {
        (RTLD_DEFAULT, rtld_next())
    } else {
        (h, h)
    };
    Some(Lib {
        new_doc_node: f!(d, c"xmlNewDocNode"),
        new_ns: f!(d, c"xmlNewNs"),
        new_ns_prop: f!(d, c"xmlNewNsProp"),
        add_child: f!(d, c"xmlAddChild"),
        free_node: f!(d, c"xmlFreeNode"),
        register_node: f!(d, c"__xmlRegisterNodeDefaultValue"),
        search_ns: f!(d, c"xmlSearchNs"),
        strdup: f!(d, c"xmlStrdup"),
        dict_lookup: f!(d, c"xmlDictLookup"),
        new_input_from_memory: f!(d, c"xmlNewInputFromMemory"),
        push_input: f!(d, c"xmlCtxtPushInput"),
        pop_input: f!(d, c"xmlCtxtPopInput"),
        free_input: f!(d, c"xmlFreeInputStream"),
        ctxt_reset: f!(n, c"xmlCtxtReset"),
        use_options: f!(d, c"xmlCtxtUseOptions"),
        get_document: f!(d, c"xmlCtxtGetDocument"),
        new_ctxt: f!(d, c"xmlNewParserCtxt"),
        free_ctxt: f!(n, c"xmlFreeParserCtxt"),
        copy_error: f!(d, c"xmlCopyError"),
        last_error: f!(d, c"__xmlLastError"),
        structured_error: f!(d, c"__xmlStructuredError"),
        structured_error_ctx: f!(d, c"__xmlStructuredErrorContext"),
        generic_error: f!(d, c"__xmlGenericError"),
        generic_error_ctx: f!(d, c"__xmlGenericErrorContext"),
        format_error: f!(d, c"xmlFormatError"),
        mem_get: f!(d, c"xmlMemGet"),
        canonic_path: f!(d, c"xmlCanonicPath"),
        get_entity_loader: f!(d, c"xmlGetExternalEntityLoader"),
        remove_id: f!(d, c"xmlRemoveID"),
        sax1_start: sym(d, c"xmlSAX2StartElement")?,
        sax1_end: sym(d, c"xmlSAX2EndElement")?,
        orig_start: f!(n, c"xmlSAX2StartElementNs"),
        orig_end: f!(n, c"xmlSAX2EndElementNs"),
        orig_ctxt_read_memory: f!(n, c"xmlCtxtReadMemory"),
        orig_ctxt_read_file: f!(n, c"xmlCtxtReadFile"),
        orig_ctxt_read_io: f!(n, c"xmlCtxtReadIO"),
        orig_create_push: f!(n, c"xmlCreatePushParserCtxt"),
        orig_parse_chunk: f!(n, c"xmlParseChunk"),
        orig_reset_push: f!(n, c"xmlCtxtResetPush"),
    })
}

impl Lib {
    /// libxml2's `xmlRealloc` as `xmlMemSetup` last set it.
    ///
    /// # Safety
    /// As `realloc`: `p` is null or a block of libxml2's allocator.
    unsafe fn realloc(&self, p: *mut c_void, size: usize) -> *mut c_void {
        let mut r: Option<Realloc> = None;
        // SAFETY: `xmlMemGet` writes the hooks it is given non-null pointers for; the others
        // may be null.
        unsafe { (self.mem_get)(null_mut(), null_mut(), &mut r, null_mut()) };
        match r {
            // SAFETY: the caller's contract.
            Some(r) => unsafe { r(p, size) },
            None => null_mut(),
        }
    }

    /// libxml2's `xmlFree` as `xmlMemSetup` last set it.
    ///
    /// # Safety
    /// As `free`: `p` is null or a block of libxml2's allocator, not used again.
    unsafe fn free(&self, p: *mut c_void) {
        let mut f: Option<Free> = None;
        // SAFETY: as in `realloc`.
        unsafe { (self.mem_get)(&mut f, null_mut(), null_mut(), null_mut()) };
        if let Some(f) = f {
            // SAFETY: the caller's contract.
            unsafe { f(p) }
        }
    }
}

/// libxml2, or `None` in a process without it.
fn lib() -> Option<&'static Lib> {
    static LIB: OnceLock<Option<Lib>> = OnceLock::new();
    LIB.get_or_init(load).as_ref()
}

// ---------------------------------------------------------------------------------------------
// Replays in progress

/// A replay in progress on one context.
struct Replay {
    ctxt: *mut xmlParserCtxt,
    /// The `nsDef`s of the elements the handlers built and have not closed, outermost first.
    frames: Vec<Vec<*mut xmlNs>>,
    /// The start the next `xmlSAX2StartElementNs` on this context builds.
    pending: Option<*const Start>,
}

thread_local! {
    /// The replays in progress on this thread, innermost last: a SAX callback may parse
    /// another document while one is replayed.
    static REPLAYS: RefCell<Vec<Replay>> = const { RefCell::new(Vec::new()) };
}

/// Runs `f` on the innermost replay of `ctxt`, if one is in progress.
fn with_replay<R>(ctxt: *mut xmlParserCtxt, f: impl FnOnce(&mut Replay) -> R) -> Option<R> {
    REPLAYS.with(|r| {
        r.borrow_mut()
            .iter_mut()
            .rev()
            .find(|x| x.ctxt == ctxt)
            .map(f)
    })
}

/// Removes the replay it was made for when dropped, even on a panic.
struct ReplayGuard(*mut xmlParserCtxt);

impl Drop for ReplayGuard {
    fn drop(&mut self) {
        REPLAYS.with(|r| {
            let mut r = r.borrow_mut();
            if let Some(i) = r.iter().rposition(|x| x.ctxt == self.0) {
                r.remove(i);
            }
        });
    }
}

// ---------------------------------------------------------------------------------------------
// The element handlers

/// `xmlSAX2StartElementNs`, as libxml2's default SAX2 handler calls it. During a replay on
/// `ctx`, builds the element the replay names (decision 0024, item 3); otherwise calls
/// libxml2's own.
///
/// # Safety
/// As for libxml2's: `ctx` is a parser context, and the pointer arguments are as SAX2 passes
/// them.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn xmlSAX2StartElementNs(
    ctx: *mut c_void,
    localname: *const xmlChar,
    prefix: *const xmlChar,
    URI: *const xmlChar,
    nb_namespaces: c_int,
    namespaces: *mut *const xmlChar,
    nb_attributes: c_int,
    nb_defaulted: c_int,
    attributes: *mut *const xmlChar,
) {
    let Some(l) = lib() else { return };
    let ctxt = ctx.cast::<xmlParserCtxt>();
    match with_replay(ctxt, |r| r.pending.take()).flatten() {
        // SAFETY: `pending` points at a `Start` of the plan being replayed, which outlives the
        // replay; `ctxt` is the context it is replayed on.
        Some(s) => unsafe { build_element(l, ctxt, &*s) },
        // SAFETY: the caller's contract is libxml2's.
        None => unsafe {
            (l.orig_start)(
                ctx,
                localname,
                prefix,
                URI,
                nb_namespaces,
                namespaces,
                nb_attributes,
                nb_defaulted,
                attributes,
            )
        },
    }
}

/// `xmlSAX2EndElementNs`: during a replay on `ctx`, closes the element the start built;
/// otherwise calls libxml2's own.
///
/// # Safety
/// As for libxml2's.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlSAX2EndElementNs(
    ctx: *mut c_void,
    localname: *const xmlChar,
    prefix: *const xmlChar,
    URI: *const xmlChar,
) {
    let Some(l) = lib() else { return };
    let ctxt = ctx.cast::<xmlParserCtxt>();
    if with_replay(ctxt, |r| r.frames.pop()).is_some() {
        // SAFETY: `ctxt` is the context of a replay in progress.
        unsafe {
            (*ctxt).nodemem = -1;
            node_pop(ctxt);
        }
    } else {
        // SAFETY: the caller's contract is libxml2's.
        unsafe { (l.orig_end)(ctx, localname, prefix, URI) }
    }
}

/// Builds the element of `s` as libxml2's `xmlSAX2StartElementNs` does: the node, its
/// namespace declarations, its place under the current node, the context's node stack, its
/// namespace and its attributes.
///
/// # Safety
/// `ctxt` is a context with a replay in progress.
unsafe fn build_element(l: &Lib, ctxt: *mut xmlParserCtxt, s: &Start) {
    // SAFETY: the caller's contract; every libxml2 call gets pointers it accepts.
    unsafe {
        let doc = (*ctxt).myDoc;
        if doc.is_null() {
            return;
        }
        let node = (l.new_doc_node)(doc, null_mut(), s.name.local.as_ptr().cast(), null());
        if node.is_null() {
            raise(
                l,
                ctxt,
                XML_FROM_PARSER,
                XML_ERR_NO_MEMORY,
                "out of memory",
                None,
            );
            return;
        }
        // `xmlNewNs` appends by walking the node's whole list, so for each call the list's head
        // is pointed at its tail and restored after: one step each, not a walk, so a wide
        // element costs linear time. It reads the list for nothing else, and calls no callback;
        // the duplicate prefix it looks for cannot occur (WFC Unique Att Spec).
        let mut defs: Vec<*mut xmlNs> = Vec::with_capacity(s.decls.len());
        for (p, h) in &s.decls {
            let p = p.as_ref().map_or(null(), |p| p.as_ptr().cast());
            let head = (*node).nsDef;
            if let Some(&tail) = defs.last() {
                (*node).nsDef = tail;
            }
            let ns = (l.new_ns)(node, h.as_ptr().cast(), p);
            if !head.is_null() {
                (*node).nsDef = head;
            }
            if ns.is_null() {
                (l.free_node)(node);
                raise(
                    l,
                    ctxt,
                    XML_FROM_PARSER,
                    XML_ERR_NO_MEMORY,
                    "out of memory",
                    None,
                );
                return;
            }
            defs.push(ns);
        }
        let parent = if (*ctxt).node.is_null() {
            doc.cast::<xmlNode>()
        } else {
            (*ctxt).node
        };
        (l.add_child)(parent, node);
        if !node_push(l, ctxt, node) {
            raise(
                l,
                ctxt,
                XML_FROM_PARSER,
                XML_ERR_NO_MEMORY,
                "out of memory",
                None,
            );
            return;
        }
        (*ctxt).nodemem = -1;
        let resolve = |name: &QName, ancestors: &[Vec<*mut xmlNs>]| -> *mut xmlNs {
            match name.ns {
                None => null_mut(),
                Some(NsRef::Xml) => (l.search_ns)(doc, node, c"xml".as_ptr().cast()),
                Some(NsRef::Decl { up: 0, index }) => {
                    defs.get(index).copied().unwrap_or(null_mut())
                }
                Some(NsRef::Decl { up, index }) => ancestors
                    .len()
                    .checked_sub(up)
                    .and_then(|i| ancestors.get(i))
                    .and_then(|f| f.get(index))
                    .copied()
                    .unwrap_or(null_mut()),
            }
        };
        let keep_defaulted = (*ctxt).loadsubset & XML_COMPLETE_ATTRS != 0;
        let attrs: Vec<_> = s
            .attrs
            .iter()
            .filter(|a| a.specified || keep_defaulted)
            .collect();
        // The `xmlNs` of each name, looked up while the replay table is borrowed; libxml2 is
        // called only after, so a callback that parses cannot find the table borrowed.
        let Some((el_ns, att_ns)) = with_replay(ctxt, |r| {
            let el = resolve(&s.name, &r.frames);
            let atts: Vec<_> = attrs.iter().map(|a| resolve(&a.name, &r.frames)).collect();
            r.frames.push(defs.clone());
            (el, atts)
        }) else {
            return;
        };
        // `xmlSearchNs` gives null for the `xml` prefix only when it cannot allocate the
        // document's `xml` namespace; the name would lose its namespace, so stop as for any
        // other allocation that fails.
        let is_xml = |n: &QName| matches!(n.ns, Some(NsRef::Xml));
        if (is_xml(&s.name) && el_ns.is_null())
            || attrs
                .iter()
                .zip(&att_ns)
                .any(|(a, ns)| is_xml(&a.name) && ns.is_null())
        {
            raise(
                l,
                ctxt,
                XML_FROM_PARSER,
                XML_ERR_NO_MEMORY,
                "out of memory",
                None,
            );
            return;
        }
        (*node).ns = el_ns;
        // `xmlNewNsProp` walks the whole list to append, so each call is shown the list from
        // its tail and the head is put back after: one step per attribute. A registration
        // callback is called with the new attribute before that, and may read the list, so
        // with one set every call is shown the whole list instead.
        let shortcut = (*(l.register_node)()).is_none();
        let skip_ids = (*ctxt).loadsubset & XML_SKIP_IDS != 0;
        let mut tail: *mut xmlAttr = null_mut();
        for (a, ns) in attrs.iter().zip(att_ns) {
            let head = (*node).properties;
            if shortcut && !tail.is_null() {
                (*node).properties = tail;
            }
            let at = (l.new_ns_prop)(
                node,
                ns,
                a.name.local.as_ptr().cast(),
                a.value.as_ptr().cast(),
            );
            if !head.is_null() {
                (*node).properties = head;
            }
            if at.is_null() {
                // The node is in the tree: `xmlCtxtGetDocument` frees it with the document,
                // which the error leaves not well-formed.
                raise(
                    l,
                    ctxt,
                    XML_FROM_PARSER,
                    XML_ERR_NO_MEMORY,
                    "out of memory",
                    None,
                );
                return;
            }
            // libxml2's `xmlNewNsProp` registers an ID whatever the context says; its own
            // parser does not when the caller asked it not to (lxml's `collect_ids=False`).
            if skip_ids && (*at).atype == XML_ATTRIBUTE_ID {
                (l.remove_id)(doc, at);
            }
            tail = at;
        }
    }
}

/// Pushes `node` on the context's node stack, as libxml2's `nodePush` does, growing the table
/// with libxml2's allocator. `false` when it cannot grow.
///
/// # Safety
/// `ctxt` is a parser context.
unsafe fn node_push(l: &Lib, ctxt: *mut xmlParserCtxt, node: *mut xmlNode) -> bool {
    // SAFETY: the caller's contract; the table holds `nodeMax` slots, `nodeNr` of them used.
    unsafe {
        let c = &mut *ctxt;
        if c.nodeNr >= c.nodeMax {
            let max = if c.nodeMax <= 0 {
                10
            } else {
                c.nodeMax.saturating_mul(2)
            };
            let Ok(bytes) = usize::try_from(max).map(|m| m * size_of::<*mut xmlNode>()) else {
                return false;
            };
            let p = l.realloc(c.nodeTab.cast(), bytes);
            if p.is_null() {
                return false;
            }
            c.nodeTab = p.cast();
            c.nodeMax = max;
        }
        *c.nodeTab.add(c.nodeNr as usize) = node;
        c.nodeNr += 1;
        c.node = node;
        true
    }
}

/// Pops the context's node stack, as libxml2's `nodePop` does.
///
/// # Safety
/// `ctxt` is a parser context.
unsafe fn node_pop(ctxt: *mut xmlParserCtxt) {
    // SAFETY: the caller's contract.
    unsafe {
        let c = &mut *ctxt;
        if c.nodeNr <= 0 {
            return;
        }
        c.nodeNr -= 1;
        *c.nodeTab.add(c.nodeNr as usize) = null_mut();
        c.node = if c.nodeNr > 0 {
            *c.nodeTab.add(c.nodeNr as usize - 1)
        } else {
            null_mut()
        };
    }
}

// ---------------------------------------------------------------------------------------------
// Errors

/// Reports a fatal error on `ctxt` as libxml2's parser does (decision 0024, item 5): the
/// context is no longer well-formed, its `errNo` and `lastError` are set, the thread's last
/// error too, and the handler libxml2 would call is called.
///
/// # Safety
/// `ctxt` is a parser context.
unsafe fn raise(
    l: &Lib,
    ctxt: *mut xmlParserCtxt,
    domain: c_int,
    code: c_int,
    message: &str,
    str1: Option<&str>,
) {
    let msg = CString::new(format!("{}\n", message.replace('\0', ""))).unwrap_or_default();
    let s1 = str1.and_then(|s| CString::new(s).ok());
    // SAFETY: the caller's contract; `copy_error` copies the strings, so `msg` and `s1` need
    // live only for this block.
    unsafe {
        let c = &mut *ctxt;
        c.wellFormed = 0;
        c.errNo = code;
        // A refusal ends the parse, which leaves nothing to parse.
        c.instate = XML_PARSER_EOF;
        c.nbErrors = c.nbErrors.saturating_add(1);
        c.disableSAX = if code == XML_ERR_RESOURCE_LIMIT { 2 } else { 1 };
        let file = if c.input.is_null() {
            null_mut()
        } else {
            (*c.input).filename.cast_mut()
        };
        let e = xmlError {
            domain,
            code,
            message: msg.as_ptr().cast_mut(),
            level: XML_ERR_FATAL,
            file,
            line: 0,
            str1: s1.as_ref().map_or(null_mut(), |s| s.as_ptr().cast_mut()),
            str2: null_mut(),
            str3: null_mut(),
            int1: 0,
            int2: 0,
            ctxt: ctxt.cast(),
            node: null_mut(),
        };
        (l.copy_error)(&e, &mut c.lastError);
        (l.copy_error)(&e, (l.last_error)());
        if c.options & XML_PARSE_NOERROR != 0 {
            return;
        }
        let to: *const xmlError = &c.lastError;
        if let Some(h) = c.errorHandler {
            h(c.errorCtxt, to);
        } else if !c.sax.is_null()
            && (*c.sax).initialized == XML_SAX2_MAGIC
            && let Some(h) = (*c.sax).serror
        {
            h(c.userData, to);
        } else if let Some(h) = *(l.structured_error)() {
            h(*(l.structured_error_ctx)(), to);
        } else {
            (l.format_error)(to, *(l.generic_error)(), *(l.generic_error_ctx)());
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The replay

/// A name interned in the context's dictionary, as libxml2's parser passes names to SAX2.
///
/// # Safety
/// `ctxt` is a parser context.
unsafe fn intern(l: &Lib, ctxt: *mut xmlParserCtxt, s: Option<&CString>) -> *const xmlChar {
    let Some(s) = s else { return null() };
    // SAFETY: the caller's contract; `s` is NUL-terminated.
    unsafe {
        let dict = (*ctxt).dict;
        if dict.is_null() {
            return s.as_ptr().cast();
        }
        let p = (l.dict_lookup)(dict, s.as_ptr().cast(), -1);
        if p.is_null() { s.as_ptr().cast() } else { p }
    }
}

/// Calls the context's SAX2 callbacks for `plan`, in document order (decision 0024, item 3).
///
/// # Safety
/// `ctxt` is a parser context, reset and with its input pushed.
unsafe fn replay(l: &Lib, ctxt: *mut xmlParserCtxt, plan: &Plan) {
    // SAFETY: the caller's contract; every pointer passed to a callback is a NUL-terminated
    // string of `plan`, or one the dictionary holds, alive for the call.
    unsafe {
        let c = ctxt;
        if let Some(v) = &plan.version {
            (*c).version = (l.strdup)(v.as_ptr().cast());
        }
        if let Some(e) = &plan.encoding {
            (*c).encoding = (l.strdup)(e.as_ptr().cast());
        }
        (*c).standalone = plan.standalone;
        REPLAYS.with(|r| {
            r.borrow_mut().push(Replay {
                ctxt,
                frames: Vec::new(),
                pending: None,
            })
        });
        let _guard = ReplayGuard(ctxt);
        let sax = (*c).sax;
        let ud = (*c).userData;
        let go = || !sax.is_null() && (*c).disableSAX == 0;
        if go()
            && let Some(f) = (*sax).startDocument
        {
            f(ud);
        }
        for ev in &plan.events {
            if !go() {
                break;
            }
            match ev {
                Event::Start(s) => {
                    let Some(f) = (*sax).startElementNs else {
                        continue;
                    };
                    let mut nss: Vec<*const xmlChar> = Vec::with_capacity(2 * s.decls.len());
                    for (p, h) in &s.decls {
                        nss.push(intern(l, c, p.as_ref()));
                        nss.push(intern(l, c, Some(h)));
                    }
                    let mut atts: Vec<*const xmlChar> = Vec::with_capacity(5 * s.attrs.len());
                    for a in &s.attrs {
                        let v = a.value.as_bytes();
                        atts.push(intern(l, c, Some(&a.name.local)));
                        atts.push(intern(l, c, a.name.prefix.as_ref()));
                        atts.push(intern(l, c, a.name.uri.as_ref()));
                        atts.push(v.as_ptr());
                        atts.push(v.as_ptr().add(v.len()));
                    }
                    with_replay(ctxt, |r| r.pending = Some(s as *const Start));
                    f(
                        ud,
                        intern(l, c, Some(&s.name.local)),
                        intern(l, c, s.name.prefix.as_ref()),
                        intern(l, c, s.name.uri.as_ref()),
                        s.decls.len() as c_int,
                        nss.as_mut_ptr(),
                        s.attrs.len() as c_int,
                        s.nb_defaulted as c_int,
                        atts.as_mut_ptr(),
                    );
                    with_replay(ctxt, |r| r.pending = None);
                }
                Event::End(n) => {
                    if let Some(f) = (*sax).endElementNs {
                        f(
                            ud,
                            intern(l, c, Some(&n.local)),
                            intern(l, c, n.prefix.as_ref()),
                            intern(l, c, n.uri.as_ref()),
                        );
                    }
                }
                Event::Text(t) => {
                    if let Some(f) = (*sax).characters {
                        for chunk in t.chunks(c_int::MAX as usize) {
                            f(ud, chunk.as_ptr(), chunk.len() as c_int);
                        }
                    }
                }
                Event::Comment(s) => {
                    if let Some(f) = (*sax).comment {
                        f(ud, s.as_ptr().cast());
                    }
                }
                Event::Pi(t, d) => {
                    if let Some(f) = (*sax).processingInstruction {
                        f(
                            ud,
                            t.as_ptr().cast(),
                            d.as_ref().map_or(null(), |d| d.as_ptr().cast()),
                        );
                    }
                }
            }
        }
        if go()
            && let Some(f) = (*sax).endDocument
        {
            f(ud);
        }
        // libxml2 sets the document's encoding from its input's flags, which a replay does not
        // have; the declaration's name is what it sets for a document read from memory.
        let d = (*c).myDoc;
        if !d.is_null()
            && (*d).encoding.is_null()
            && let Some(e) = &plan.encoding
        {
            (*d).encoding = (l.strdup)(e.as_ptr().cast());
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Parsing a document on a context

/// What to parse: the bytes, the URL (the input's file name, so the document's `URL`), the
/// caller's encoding argument and options.
struct Request<'a> {
    bytes: &'a [u8],
    url: *const c_char,
    encoding: Option<&'a CStr>,
    options: c_int,
}

/// Parses `req` on `ctxt` as libxml2's `xmlCtxtReadMemory` does: resets the context, applies
/// the options, pushes an input, and replays the verified parser's model or reports why there
/// is none. Returns the document or null.
///
/// # Safety
/// `ctxt` is an XML parser context; `req.url` is null or NUL-terminated.
unsafe fn read(l: &Lib, ctxt: *mut xmlParserCtxt, req: Request<'_>) -> *mut xmlDoc {
    // SAFETY: the caller's contract.
    unsafe {
        reset(l, ctxt);
        (l.use_options)(ctxt, req.options);
        if sax1_elements(l, ctxt) {
            raise(
                l,
                ctxt,
                XML_FROM_PARSER,
                XML_ERR_ARGUMENT,
                "pruvo: SAX1 element handlers are not supported; the preload replays SAX2 events",
                None,
            );
            return null_mut();
        }
        let input = (l.new_input_from_memory)(
            req.url,
            req.bytes.as_ptr().cast(),
            req.bytes.len(),
            XML_INPUT_BUF_STATIC,
        );
        if input.is_null() || (l.push_input)(ctxt, input) < 0 {
            if !input.is_null() {
                (l.free_input)(input);
            }
            raise(
                l,
                ctxt,
                XML_FROM_PARSER,
                XML_ERR_NO_MEMORY,
                "out of memory",
                None,
            );
            return null_mut();
        }
        let outcome = catch_unwind(AssertUnwindSafe(|| decide(&req)));
        match outcome {
            Ok(Ok((plan, _))) => {
                replay(l, ctxt, &plan);
                // A caller-named encoding is the one libxml2 records on the document, over any
                // declaration's.
                let d = (*ctxt).myDoc;
                if !d.is_null()
                    && let Some(n) = req.encoding
                    && let Ok(n) = CString::new(encoding::document_name(&n.to_string_lossy()))
                {
                    let e = (l.strdup)(n.as_ptr().cast());
                    if e.is_null() {
                        // Marks the context not well-formed, so the document is freed below.
                        raise(
                            l,
                            ctxt,
                            XML_FROM_PARSER,
                            XML_ERR_NO_MEMORY,
                            "out of memory",
                            None,
                        );
                    } else {
                        if !(*d).encoding.is_null() {
                            l.free((*d).encoding.cast());
                        }
                        (*d).encoding = e;
                    }
                }
            }
            Ok(Err(f)) => raise(l, ctxt, f.domain, f.code, &f.message, f.str1.as_deref()),
            Err(_) => raise(
                l,
                ctxt,
                XML_FROM_PARSER,
                XML_ERR_INTERNAL_ERROR,
                "pruvo: internal error",
                None,
            ),
        }
        // A replay stopped early (an error, or a handler that stopped the parser) leaves elements
        // on the node stack; they belong to the document, which is now the caller's or freed.
        for _ in 0..(*ctxt).nodeNr.max(0) {
            node_pop(ctxt);
        }
        let doc = (l.get_document)(ctxt);
        // Each pop lowers `inputNr` by one.
        for _ in 0..(*ctxt).inputNr.max(0) {
            (l.free_input)((l.pop_input)(ctxt));
        }
        // As at the end of libxml2's own parse, whole or pushed: nothing is left to parse. The
        // streaming reader (`xmlTextReader`) pushes data until it sees this, so without it the
        // reader never stops.
        (*ctxt).instate = XML_PARSER_EOF;
        doc
    }
}

/// A refusal or rejection, as reported on the context.
struct Failure {
    domain: c_int,
    code: c_int,
    message: String,
    str1: Option<String>,
}

fn failure(code: c_int, message: String) -> Failure {
    Failure {
        domain: XML_FROM_PARSER,
        code,
        message: format!("pruvo: {message}"),
        str1: None,
    }
}

/// The options, the encoding and the verified parser's outcome, in safe Rust: the plan to
/// replay, or why there is none.
fn decide(req: &Request<'_>) -> Result<(Plan, Options), Failure> {
    let o = codes::options(req.options).map_err(|bit| {
        failure(
            XML_ERR_ARGUMENT,
            format!("unsupported option {}", codes::option_name(bit)),
        )
    })?;
    // The limit is on the bytes as given, before any conversion: a read that stopped at the
    // limit must not pass because conversion shrank what it kept, and conversion of an input
    // within the limit allocates at most twice the limit.
    if req.bytes.len() > MAX_INPUT_LEN {
        return Err(failure(
            XML_ERR_RESOURCE_LIMIT,
            format!(
                "input of more than {MAX_INPUT_LEN} bytes; the verified parser takes at most that"
            ),
        ));
    }
    let name = req.encoding.map(|n| n.to_string_lossy());
    let bytes = encoding::prepare(req.bytes, name.as_deref()).map_err(|e| {
        let code = match e {
            EncodingError::Invalid(_) => XML_ERR_INVALID_ENCODING,
            _ => XML_ERR_UNSUPPORTED_ENCODING,
        };
        failure(code, e.to_string())
    })?;
    let doc = match parse_checked(&bytes, o.budget) {
        Err(e @ SizeError::UnsupportedPlatform) => {
            return Err(failure(XML_ERR_SYSTEM, e.to_string()));
        }
        Err(e) => return Err(failure(XML_ERR_RESOURCE_LIMIT, e.to_string())),
        Ok(OutcomeX::NotWellFormed(rule) | OutcomeX::Unsupported(rule)) => {
            let c = codes::rule_code(rule);
            let id = rule.id();
            return Err(Failure {
                domain: c.domain,
                code: c.code,
                message: format!("pruvo: {id}"),
                str1: Some(id.to_string()),
            });
        }
        Ok(OutcomeX::ResourceLimit(l)) => {
            return Err(failure(
                XML_ERR_RESOURCE_LIMIT,
                format!("the document exceeds the {} limit", codes::limit_name(l)),
            ));
        }
        Ok(OutcomeX::Accepted(d)) => d,
    };
    let t =
        tree::build(&doc, o.dtdattr).map_err(|e| failure(XML_ERR_INTERNAL_ERROR, e.to_string()))?;
    drop(doc);
    let p = plan::plan(&t).map_err(|e| failure(XML_ERR_INTERNAL_ERROR, e.to_string()))?;
    Ok((p, o))
}

/// Whether libxml2's parser would deliver this context's elements to SAX1 handlers the replay
/// cannot call: it uses SAX1 when the options ask for it, the handler is not a SAX2 one, or it
/// has SAX1 element handlers and no SAX2 ones (libxml2's `xmlDetectSAX2`). libxml2's own SAX1
/// tree builders are not counted when the handler's SAX2 element callbacks are this library's
/// own: the replay's SAX2 events then build the same tree.
///
/// # Safety
/// `ctxt` is a parser context with its options applied.
unsafe fn sax1_elements(l: &Lib, ctxt: *mut xmlParserCtxt) -> bool {
    // SAFETY: the caller's contract; `sax` is null or the context's handler.
    unsafe {
        let sax = (*ctxt).sax;
        if sax.is_null() {
            return false;
        }
        let h = &*sax;
        let sax2 = (*ctxt).options & XML_PARSE_SAX1 == 0
            && h.initialized == XML_SAX2_MAGIC
            && (h.startElementNs.is_some()
                || h.endElementNs.is_some()
                || (h.startElement.is_null() && h.endElement.is_null()));
        // The replay calls `startElementNs`: libxml2's own SAX1 builders are let through only
        // as a pair beside this library's SAX2 ones (as `xmlSAXVersion(h, 2)` sets them), or
        // when there are no element handlers at all, so that the replay builds the elements
        // libxml2's parser would. A pair with a null half is refused: libxml2 would skip that
        // half's calls.
        let builders = !l.sax1_start.is_null()
            && !l.sax1_end.is_null()
            && h.startElement == l.sax1_start
            && h.endElement == l.sax1_end;
        let none = h.startElement.is_null() && h.endElement.is_null();
        // The SAX2 callbacks must be this library's own tree builders (what
        // `xmlSAXVersion(h, 2)` installs, through libxml2's relocations), or absent beside no
        // SAX1 handlers at all: a caller's own SAX2 callbacks would not build the tree libxml2's
        // SAX1 builders would.
        let ours_start = h.startElementNs.map(|f| f as usize)
            == Some(xmlSAX2StartElementNs as *const () as usize);
        let ours_end =
            h.endElementNs.map(|f| f as usize) == Some(xmlSAX2EndElementNs as *const () as usize);
        let ns_none = h.startElementNs.is_none() && h.endElementNs.is_none();
        !sax2 && !((builders && ours_start && ours_end) || (none && ns_none))
    }
}

/// Why a document could not be loaded: an error to report, or `None` when the loader has
/// already reported one on the context.
type LoadError = Option<(c_int, c_int, String)>;

/// At most `MAX_INPUT_LEN + 1` bytes of the document `filename`, and the name of the input
/// they came from, loaded as libxml2's own
/// `xmlCtxtReadFile` loads it (`xmlLoadResource` for the main document): by the context's
/// resource loader if it has one, otherwise by the process's current external entity loader.
/// Either may refuse the name or supply other bytes; the default entity loader opens the file
/// through the registered input callbacks. Unlike libxml2, the name is not first looked up in
/// the XML catalogs before it goes to a resource loader.
///
/// # Safety
/// `ctxt` is a parser context, its options applied, and `filename` is NUL-terminated.
unsafe fn load_document(
    l: &Lib,
    ctxt: *mut xmlParserCtxt,
    filename: *const c_char,
) -> Result<(Vec<u8>, Option<CString>), LoadError> {
    let oom = || {
        Some((
            XML_FROM_PARSER,
            XML_ERR_NO_MEMORY,
            "out of memory".to_string(),
        ))
    };
    // SAFETY: the caller's contract; the canonical name and the input are each freed once.
    unsafe {
        let name = || CStr::from_ptr(filename).to_string_lossy().into_owned();
        let input = if !(*ctxt).resourceLoader.is_null() {
            // SAFETY: a non-null `resourceLoader` is an `xmlResourceLoader`, set by
            // `xmlCtxtSetResourceLoader`.
            let loader: ResourceLoader = std::mem::transmute((*ctxt).resourceLoader);
            let mut flags = 0;
            if (*ctxt).options & XML_PARSE_UNZIP != 0 {
                flags |= XML_INPUT_UNZIP;
            }
            if (*ctxt).options & XML_PARSE_NONET == 0 {
                flags |= XML_INPUT_NETWORK;
            }
            let data = if (*ctxt).resourceCtxt.is_null() {
                ctxt.cast()
            } else {
                (*ctxt).resourceCtxt
            };
            let mut input = null_mut();
            let code = loader(
                data,
                filename,
                null(),
                XML_RESOURCE_MAIN_DOCUMENT,
                flags,
                &mut input,
            );
            if code != XML_ERR_OK {
                if !input.is_null() {
                    (l.free_input)(input);
                }
                let n = name();
                return Err(Some((
                    XML_FROM_IO,
                    code,
                    format!("failed to load \"{n}\": {}", io_error_text(code)),
                )));
            }
            input
        } else {
            let Some(loader) = (l.get_entity_loader)() else {
                return Err(Some((
                    XML_FROM_IO,
                    XML_IO_LOAD_ERROR,
                    "pruvo: no external entity loader".to_string(),
                )));
            };
            let canon = (l.canonic_path)(filename.cast());
            if canon.is_null() {
                return Err(oom());
            }
            let input = loader(canon.cast(), null(), ctxt);
            l.free(canon.cast());
            input
        };
        if input.is_null() {
            return Err(if (*ctxt).errNo != 0 {
                None
            } else {
                Some((
                    XML_FROM_IO,
                    XML_IO_LOAD_ERROR,
                    format!("pruvo: cannot load {}", name()),
                ))
            });
        }
        // The document's URL is the input's own name, as libxml2's is: a loader may resolve the
        // name it was given to another.
        let name =
            (!(*input).filename.is_null()).then(|| CStr::from_ptr((*input).filename).to_owned());
        let bytes = drain(ctxt, input);
        (l.free_input)(input);
        bytes.map(|b| (b, name))
    }
}

/// libxml2's text for the I/O errors a loader gives for a file (`xmlErrString`).
fn io_error_text(code: c_int) -> String {
    match code {
        XML_IO_UNKNOWN => "Unknown IO error".into(),
        XML_IO_EACCES => "Permission denied".into(),
        XML_IO_EISDIR => "Is a directory".into(),
        XML_IO_ENAMETOOLONG => "Filename too long".into(),
        XML_IO_ENOENT => "No such file or directory".into(),
        XML_IO_ENOTDIR => "Not a directory".into(),
        XML_IO_NETWORK_ATTEMPT => "Attempt to load network entity".into(),
        _ => format!("I/O error {code}"),
    }
}

/// The bytes of `input`: those already in its buffer, then those its read callback gives, up to
/// `MAX_INPUT_LEN + 1` in all.
///
/// A read callback that stops the parse (`xmlStopParser`) is not called again.
///
/// # Safety
/// `ctxt` is a parser context, and `input` is a parser input not yet read from.
unsafe fn drain(
    ctxt: *mut xmlParserCtxt,
    input: *mut xmlParserInput,
) -> Result<Vec<u8>, LoadError> {
    // SAFETY: the caller's contract: `cur..end` is the input's buffered text, and the buffer's
    // callback reads into the memory it is given.
    unsafe {
        let mut v = Vec::new();
        let (cur, end) = ((*input).cur, (*input).end);
        if !cur.is_null() && end > cur {
            let n = usize::try_from(end.offset_from(cur)).unwrap_or(0);
            v.extend_from_slice(std::slice::from_raw_parts(cur, n.min(MAX_INPUT_LEN + 1)));
        }
        let buf = (*input).buf.cast::<xmlParserInputBuffer>();
        if buf.is_null() {
            return Ok(v);
        }
        if !(*buf).encoder.is_null() {
            // The buffer would hold converted text and the callback raw bytes.
            return Err(Some((
                XML_FROM_PARSER,
                XML_ERR_UNSUPPORTED_ENCODING,
                "pruvo: the loader's input converts its encoding".to_string(),
            )));
        }
        if let Some(read) = (*buf).readcallback {
            let mut chunk = vec![0u8; 1 << 16];
            while v.len() <= MAX_INPUT_LEN && (*ctxt).disableSAX == 0 {
                // At most one byte past the limit is ever read from the source.
                let want = (MAX_INPUT_LEN + 1 - v.len()).min(chunk.len());
                let len = c_int::try_from(want).unwrap_or(c_int::MAX);
                let n = read((*buf).context, chunk.as_mut_ptr().cast(), len);
                if n < 0 {
                    return Err(Some((
                        XML_FROM_IO,
                        XML_IO_LOAD_ERROR,
                        "pruvo: the document could not be read".to_string(),
                    )));
                }
                let n = usize::try_from(n).unwrap_or(0).min(want);
                if n == 0 {
                    break;
                }
                v.extend_from_slice(&chunk[..n]);
            }
        }
        Ok(v)
    }
}

/// At most `MAX_INPUT_LEN + 1` bytes of standard input.
fn read_stdin() -> std::io::Result<Vec<u8>> {
    use std::io::Read;
    let mut v = Vec::new();
    std::io::stdin()
        .lock()
        .take(MAX_INPUT_LEN as u64 + 1)
        .read_to_end(&mut v)?;
    Ok(v)
}

// ---------------------------------------------------------------------------------------------
// The exported entry points

/// `xmlDocPtr xmlCtxtReadMemory(xmlParserCtxtPtr ctxt, const char *buffer, int size, const char
/// *URL, const char *encoding, int options)`. An HTML context goes to libxml2's own.
///
/// # Safety
/// As for libxml2's: `ctxt` is null or a parser context, `buffer` points at `size` bytes, and
/// `URL` and `encoding` are null or NUL-terminated.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlCtxtReadMemory(
    ctxt: *mut xmlParserCtxt,
    buffer: *const c_char,
    size: c_int,
    URL: *const c_char,
    encoding: *const c_char,
    options: c_int,
) -> *mut xmlDoc {
    let Some(l) = lib() else { return null_mut() };
    // SAFETY: the caller's contract.
    unsafe {
        if ctxt.is_null() || size < 0 {
            return null_mut();
        }
        if (*ctxt).html != 0 {
            return (l.orig_ctxt_read_memory)(ctxt, buffer, size, URL, encoding, options);
        }
        let bytes: &[u8] = if buffer.is_null() {
            &[]
        } else {
            std::slice::from_raw_parts(buffer.cast(), size as usize)
        };
        read(
            l,
            ctxt,
            Request {
                bytes,
                url: URL,
                encoding: (!encoding.is_null()).then(|| CStr::from_ptr(encoding)),
                options,
            },
        )
    }
}

/// `xmlDocPtr xmlCtxtReadFile(xmlParserCtxtPtr ctxt, const char *filename, const char *encoding,
/// int options)`: the file name is the document's `URL`. A file that cannot be read sets
/// `XML_IO_LOAD_ERROR`. An HTML context goes to libxml2's own.
///
/// # Safety
/// As for libxml2's.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlCtxtReadFile(
    ctxt: *mut xmlParserCtxt,
    filename: *const c_char,
    encoding: *const c_char,
    options: c_int,
) -> *mut xmlDoc {
    let Some(l) = lib() else { return null_mut() };
    // SAFETY: the caller's contract.
    unsafe {
        if ctxt.is_null() {
            return null_mut();
        }
        if (*ctxt).html != 0 {
            return (l.orig_ctxt_read_file)(ctxt, filename, encoding, options);
        }
        if filename.is_null() {
            reset(l, ctxt);
            (l.use_options)(ctxt, options);
            raise(
                l,
                ctxt,
                XML_FROM_PARSER,
                XML_ERR_ARGUMENT,
                "pruvo: the file name is null",
                None,
            );
            return null_mut();
        }
        reset(l, ctxt);
        (l.use_options)(ctxt, options);
        let loaded = load_document(l, ctxt, filename);
        // A loader's callback stopped the parse (`xmlStopParser`): its error stands, whether
        // the load then succeeded or failed.
        if (*ctxt).disableSAX != 0 {
            (*ctxt).instate = XML_PARSER_EOF;
            return null_mut();
        }
        match loaded {
            Ok((bytes, name)) => read(
                l,
                ctxt,
                Request {
                    bytes: &bytes,
                    url: name.as_ref().map_or(filename, |n| n.as_ptr()),
                    encoding: (!encoding.is_null()).then(|| CStr::from_ptr(encoding)),
                    options,
                },
            ),
            Err(None) => {
                // libxml2 reported the failure on the context.
                (*ctxt).instate = XML_PARSER_EOF;
                null_mut()
            }
            Err(Some((domain, code, m))) => {
                raise(l, ctxt, domain, code, &m, None);
                null_mut()
            }
        }
    }
}

/// Runs `f` on a new context and frees it, as libxml2's context-free functions do.
///
/// # Safety
/// `f` is safe to call with a new XML parser context.
unsafe fn with_ctxt(f: impl FnOnce(&Lib, *mut xmlParserCtxt) -> *mut xmlDoc) -> *mut xmlDoc {
    let Some(l) = lib() else { return null_mut() };
    // SAFETY: the caller's contract; the context is freed once, after `f`.
    unsafe {
        let ctxt = (l.new_ctxt)();
        if ctxt.is_null() {
            return null_mut();
        }
        let d = f(l, ctxt);
        (l.free_ctxt)(ctxt);
        d
    }
}

/// `xmlDocPtr xmlReadMemory(const char *buffer, int size, const char *URL, const char *encoding,
/// int options)`.
///
/// # Safety
/// As for libxml2's.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlReadMemory(
    buffer: *const c_char,
    size: c_int,
    URL: *const c_char,
    encoding: *const c_char,
    options: c_int,
) -> *mut xmlDoc {
    // SAFETY: the caller's contract, passed on.
    unsafe { with_ctxt(|_, c| xmlCtxtReadMemory(c, buffer, size, URL, encoding, options)) }
}

/// `xmlDocPtr xmlReadFile(const char *filename, const char *encoding, int options)`.
///
/// # Safety
/// As for libxml2's.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlReadFile(
    filename: *const c_char,
    encoding: *const c_char,
    options: c_int,
) -> *mut xmlDoc {
    // libxml2 reads standard input for the name `-`, before any loader is asked.
    // SAFETY: `filename` is null or NUL-terminated (the caller's contract).
    let stdin = !filename.is_null() && unsafe { CStr::from_ptr(filename) }.to_bytes() == b"-";
    if !stdin {
        // SAFETY: the caller's contract, passed on.
        return unsafe { with_ctxt(|_, c| xmlCtxtReadFile(c, filename, encoding, options)) };
    }
    // SAFETY: the caller's contract; `c` is a new XML context.
    unsafe {
        with_ctxt(|l, c| match read_stdin() {
            Ok(bytes) => read(
                l,
                c,
                Request {
                    bytes: &bytes,
                    url: filename,
                    encoding: (!encoding.is_null()).then(|| CStr::from_ptr(encoding)),
                    options,
                },
            ),
            Err(e) => {
                (l.use_options)(c, options);
                let m = format!("pruvo: cannot read standard input: {e}");
                raise(l, c, XML_FROM_IO, XML_IO_LOAD_ERROR, &m, None);
                null_mut()
            }
        })
    }
}

/// `xmlDocPtr xmlParseDoc(const xmlChar *cur)`: a NUL-terminated string with options `0`. The
/// NUL is looked for in at most `MAX_INPUT_LEN + 1` bytes.
///
/// # Safety
/// As for libxml2's.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlParseDoc(cur: *const xmlChar) -> *mut xmlDoc {
    if cur.is_null() {
        return null_mut();
    }
    let mut n = 0usize;
    // SAFETY: the caller's contract: every byte up to the NUL is readable, and the loop stops at
    // the NUL or one past the limit.
    while n <= MAX_INPUT_LEN && unsafe { *cur.add(n) } != 0 {
        n += 1;
    }
    let Ok(size) = c_int::try_from(n) else {
        return null_mut();
    };
    // SAFETY: `n` bytes are readable.
    unsafe { xmlReadMemory(cur.cast(), size, null(), null(), 0) }
}

/// `xmlDocPtr xmlCtxtReadIO(xmlParserCtxtPtr ctxt, xmlInputReadCallback ioread,
/// xmlInputCloseCallback ioclose, void *ioctx, const char *URL, const char *encoding, int
/// options)`: reads at most `MAX_INPUT_LEN + 1` bytes through `ioread`, closes the input with
/// `ioclose` as libxml2 does, then parses them as `xmlCtxtReadMemory` does. A read error sets
/// `XML_IO_LOAD_ERROR`. An HTML context goes to libxml2's own.
///
/// # Safety
/// As for libxml2's: `ioread` and `ioclose` are null or callbacks over `ioctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlCtxtReadIO(
    ctxt: *mut xmlParserCtxt,
    ioread: Option<InputRead>,
    ioclose: Option<InputClose>,
    ioctx: *mut c_void,
    URL: *const c_char,
    encoding: *const c_char,
    options: c_int,
) -> *mut xmlDoc {
    let Some(l) = lib() else { return null_mut() };
    // SAFETY: the caller's contract; `ioread` writes at most the length it is given into the
    // buffer it is given.
    unsafe {
        if ctxt.is_null() {
            return null_mut();
        }
        if (*ctxt).html != 0 {
            return (l.orig_ctxt_read_io)(ctxt, ioread, ioclose, ioctx, URL, encoding, options);
        }
        // Reset first, as libxml2's does before reading: a stop a read callback requests
        // (`xmlStopParser`) then survives to the end of the call.
        reset(l, ctxt);
        (l.use_options)(ctxt, options);
        let mut bytes = Vec::new();
        let mut failed = ioread.is_none();
        if let Some(read) = ioread {
            let mut chunk = vec![0u8; 1 << 16];
            while bytes.len() <= MAX_INPUT_LEN {
                // At most one byte past the limit is ever read from the source.
                let want = (MAX_INPUT_LEN + 1 - bytes.len()).min(chunk.len());
                let n = read(ioctx, chunk.as_mut_ptr().cast(), want as c_int);
                let Ok(n) = usize::try_from(n) else {
                    failed = true;
                    break;
                };
                if n == 0 {
                    break;
                }
                bytes.extend_from_slice(&chunk[..n.min(want)]);
                // A callback that stopped the parse is not called again.
                if (*ctxt).disableSAX != 0 {
                    break;
                }
            }
        }
        if let Some(close) = ioclose {
            close(ioctx);
        }
        if (*ctxt).disableSAX != 0 {
            (*ctxt).instate = XML_PARSER_EOF;
            return null_mut();
        }
        if failed {
            reset(l, ctxt);
            (l.use_options)(ctxt, options);
            raise(
                l,
                ctxt,
                XML_FROM_IO,
                XML_IO_LOAD_ERROR,
                "pruvo: the input could not be read",
                None,
            );
            return null_mut();
        }
        read(
            l,
            ctxt,
            Request {
                bytes: &bytes,
                url: URL,
                encoding: (!encoding.is_null()).then(|| CStr::from_ptr(encoding)),
                options,
            },
        )
    }
}

// ---------------------------------------------------------------------------------------------
// The push parser (decision 0024, item 4)

/// What a push context has been given since it was created or reset.
#[derive(Default)]
struct Push {
    buf: Vec<u8>,
    /// The file name given at creation or reset: the document's `URL`.
    url: Option<CString>,
    /// The encoding given at reset.
    encoding: Option<CString>,
    /// The buffer went over the input limit: every later chunk is refused until a reset.
    over: bool,
    /// The document was parsed: as libxml2's parser at its end, an empty terminating chunk
    /// changes nothing and any more content is an error, until a reset.
    done: bool,
}

/// What appending a chunk did.
#[derive(PartialEq, Eq)]
enum Append {
    Ok,
    /// This chunk took the buffer over the limit.
    NowOver,
    /// An earlier chunk did.
    StillOver,
}

/// Drops the context's push state, then resets it with libxml2's own `xmlCtxtReset`: every
/// reset in this library goes through here, so a context reused for another read keeps no
/// buffer.
///
/// # Safety
/// `ctxt` is a parser context.
unsafe fn reset(l: &Lib, ctxt: *mut xmlParserCtxt) {
    with_push(|m| m.remove(&(ctxt as usize)));
    // SAFETY: the caller's contract.
    unsafe { (l.ctxt_reset)(ctxt) }
}

/// The buffers of the XML push contexts, by context address. A context can move between
/// threads, so the table is shared.
fn with_push<R>(f: impl FnOnce(&mut HashMap<usize, Push>) -> R) -> R {
    static PUSH: LazyLock<Mutex<HashMap<usize, Push>>> = LazyLock::new(Default::default);
    let mut g = PUSH.lock().unwrap_or_else(|e| e.into_inner());
    f(&mut g)
}

/// Appends `chunk` to the buffer of `ctxt`, unless the two together are over decision 0022's
/// input limit.
fn append(ctxt: *mut xmlParserCtxt, chunk: &[u8]) -> Append {
    with_push(|m| {
        let p = m.entry(ctxt as usize).or_default();
        if p.over {
            return Append::StillOver;
        }
        if p.buf.len().saturating_add(chunk.len()) > MAX_INPUT_LEN {
            p.over = true;
            p.buf = Vec::new();
            return Append::NowOver;
        }
        p.buf.extend_from_slice(chunk);
        Append::Ok
    })
}

/// Appends `chunk`, reporting `XML_ERR_RESOURCE_LIMIT` on the context the first time the buffer
/// goes over the limit. `false` when over.
///
/// # Safety
/// `ctxt` is a parser context.
unsafe fn append_or_raise(l: &Lib, ctxt: *mut xmlParserCtxt, chunk: &[u8]) -> bool {
    match append(ctxt, chunk) {
        Append::Ok => true,
        Append::StillOver => false,
        Append::NowOver => {
            let m = format!(
                "pruvo: input of more than {MAX_INPUT_LEN} bytes; the verified parser takes at most that"
            );
            // SAFETY: the caller's contract.
            unsafe { raise(l, ctxt, XML_FROM_PARSER, XML_ERR_RESOURCE_LIMIT, &m, None) };
            false
        }
    }
}

/// A chunk as a slice: empty when null or of size 0 or less.
///
/// # Safety
/// `chunk` is null or points at `size` readable bytes.
unsafe fn chunk_bytes<'a>(chunk: *const c_char, size: c_int) -> &'a [u8] {
    match usize::try_from(size) {
        Ok(n) if n > 0 && !chunk.is_null() => {
            // SAFETY: the caller's contract.
            unsafe { std::slice::from_raw_parts(chunk.cast(), n) }
        }
        _ => &[],
    }
}

/// A copy of a C string argument.
///
/// # Safety
/// `p` is null or NUL-terminated.
unsafe fn copy(p: *const c_char) -> Option<CString> {
    // SAFETY: the caller's contract.
    (!p.is_null()).then(|| unsafe { CStr::from_ptr(p) }.to_owned())
}

/// `xmlParserCtxtPtr xmlCreatePushParserCtxt(xmlSAXHandlerPtr sax, void *user_data, const char
/// *chunk, int size, const char *filename)`: libxml2's, given no chunk; the chunk, if any, is
/// the first of the context's buffer.
///
/// # Safety
/// As for libxml2's.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlCreatePushParserCtxt(
    sax: *mut xmlSAXHandler,
    user_data: *mut c_void,
    chunk: *const c_char,
    size: c_int,
    filename: *const c_char,
) -> *mut xmlParserCtxt {
    let Some(l) = lib() else { return null_mut() };
    // SAFETY: the caller's contract.
    unsafe {
        let ctxt = (l.orig_create_push)(sax, user_data, null(), 0, filename);
        if ctxt.is_null() {
            return ctxt;
        }
        let url = copy(filename);
        with_push(|m| {
            m.insert(
                ctxt as usize,
                Push {
                    url,
                    ..Push::default()
                },
            )
        });
        append_or_raise(l, ctxt, chunk_bytes(chunk, size));
        ctxt
    }
}

/// `int xmlCtxtResetPush(xmlParserCtxtPtr ctxt, const char *chunk, int size, const char
/// *filename, const char *encoding)`: resets the context and starts its buffer with `chunk`.
/// Returns 0, or 1 when the chunk is over the input limit, as libxml2's returns 1 on failure. An
/// HTML context goes to libxml2's own.
///
/// # Safety
/// As for libxml2's.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlCtxtResetPush(
    ctxt: *mut xmlParserCtxt,
    chunk: *const c_char,
    size: c_int,
    filename: *const c_char,
    encoding: *const c_char,
) -> c_int {
    let Some(l) = lib() else { return 1 };
    // SAFETY: the caller's contract.
    unsafe {
        if ctxt.is_null() {
            return 1;
        }
        if (*ctxt).html != 0 {
            return (l.orig_reset_push)(ctxt, chunk, size, filename, encoding);
        }
        reset(l, ctxt);
        let (url, enc) = (copy(filename), copy(encoding));
        with_push(|m| {
            m.insert(
                ctxt as usize,
                Push {
                    url,
                    encoding: enc,
                    ..Push::default()
                },
            )
        });
        if append_or_raise(l, ctxt, chunk_bytes(chunk, size)) {
            0
        } else {
            1
        }
    }
}

/// `int xmlParseChunk(xmlParserCtxtPtr ctxt, const char *chunk, int size, int terminate)`:
/// appends the chunk to the context's buffer; with `terminate`, parses the whole buffer as
/// `xmlCtxtReadMemory` does, with the context's options, and leaves the document in
/// `ctxt->myDoc`. Returns 0, or the error code. An HTML context goes to libxml2's own.
///
/// # Safety
/// As for libxml2's.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlParseChunk(
    ctxt: *mut xmlParserCtxt,
    chunk: *const c_char,
    size: c_int,
    terminate: c_int,
) -> c_int {
    let Some(l) = lib() else {
        return XML_ERR_INTERNAL_ERROR;
    };
    // SAFETY: the caller's contract.
    unsafe {
        if ctxt.is_null() {
            return XML_ERR_ARGUMENT;
        }
        if (*ctxt).html != 0 {
            return (l.orig_parse_chunk)(ctxt, chunk, size, terminate);
        }
        // As libxml2's: the arguments first, then a parse stopped by an error or by
        // `xmlStopParser` keeps its error until a reset.
        if size < 0 || (chunk.is_null() && size > 0) {
            return XML_ERR_ARGUMENT;
        }
        if (*ctxt).disableSAX != 0 {
            return (*ctxt).errNo;
        }
        if with_push(|m| m.get(&(ctxt as usize)).is_some_and(|p| p.done)) {
            if size > 0 {
                raise(
                    l,
                    ctxt,
                    XML_FROM_PARSER,
                    XML_ERR_DOCUMENT_END,
                    "pruvo: content after the end of the document",
                    None,
                );
                return (*ctxt).errNo;
            }
            return if (*ctxt).wellFormed != 0 {
                0
            } else {
                (*ctxt).errNo
            };
        }
        if !append_or_raise(l, ctxt, chunk_bytes(chunk, size)) {
            return XML_ERR_RESOURCE_LIMIT;
        }
        if terminate == 0 {
            return 0;
        }
        let Push {
            buf, url, encoding, ..
        } = with_push(|m| m.remove(&(ctxt as usize))).unwrap_or_default();
        let options = (*ctxt).options;
        let doc = read(
            l,
            ctxt,
            Request {
                bytes: &buf,
                url: url.as_ref().map_or(null(), |u| u.as_ptr()),
                encoding: encoding.as_deref(),
                options,
            },
        );
        (*ctxt).myDoc = doc;
        with_push(|m| {
            m.insert(
                ctxt as usize,
                Push {
                    done: true,
                    ..Push::default()
                },
            )
        });
        if (*ctxt).wellFormed != 0 {
            0
        } else {
            (*ctxt).errNo
        }
    }
}

/// `void xmlCtxtReset(xmlParserCtxtPtr ctxt)`: drops the context's push buffer, then calls
/// libxml2's own.
///
/// # Safety
/// As for libxml2's.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlCtxtReset(ctxt: *mut xmlParserCtxt) {
    let Some(l) = lib() else { return };
    // SAFETY: the caller's contract.
    unsafe { reset(l, ctxt) }
}

/// `void xmlFreeParserCtxt(xmlParserCtxtPtr ctxt)`: drops the context's push buffer, then calls
/// libxml2's own.
///
/// # Safety
/// As for libxml2's.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlFreeParserCtxt(ctxt: *mut xmlParserCtxt) {
    let Some(l) = lib() else { return };
    with_push(|m| m.remove(&(ctxt as usize)));
    // SAFETY: the caller's contract.
    unsafe { (l.free_ctxt)(ctxt) }
}
