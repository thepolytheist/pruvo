//! `xmlFreeDoc` (decision 0023, item 8): frees a document the shim returned, and everything in
//! it, by a walk over the tree's own links: no recursion, so a deep document cannot overflow the
//! call stack, and no allocation, so freeing works when memory is exhausted.

use super::libc;
use super::names::ShimDoc;
use super::types::*;
use std::os::raw::c_void;
use std::ptr::null_mut;

/// Frees `p` if it is not null.
///
/// # Safety
/// `p` is null or was allocated with `malloc` and is not used again.
unsafe fn release<T>(p: *const T) {
    if !p.is_null() {
        // SAFETY: the caller's contract.
        unsafe { libc::free(p.cast_mut().cast::<c_void>()) };
    }
}

/// Frees a list of `xmlNs`.
///
/// # Safety
/// `ns` is null or the first of a list the shim built, not used again.
unsafe fn free_ns_list(mut ns: *mut xmlNs) {
    while !ns.is_null() {
        // SAFETY: the caller's contract; `next` is read before `ns` is freed.
        unsafe {
            let next = (*ns).next;
            release((*ns).href);
            release((*ns).prefix);
            release(ns);
            ns = next;
        }
    }
}

/// Frees a node's own strings and the node, not its children. Its name and its attributes' are its
/// own only when `own_names`; otherwise they are the document's, freed with it, or static.
///
/// # Safety
/// `n` is a node the shim built, not used again, whose children are freed or kept elsewhere.
unsafe fn free_node_only(n: *mut xmlNode, own_names: bool) {
    // SAFETY: the caller's contract.
    unsafe {
        if own_names {
            release((*n).name);
        }
        release((*n).content);
        free_ns_list((*n).nsDef);
        let mut a = (*n).properties;
        while !a.is_null() {
            let next = (*a).next;
            let mut t = (*a).children;
            while !t.is_null() {
                let tn = (*t).next;
                if own_names {
                    release((*t).name);
                }
                release((*t).content);
                release(t);
                t = tn;
            }
            if own_names {
                release((*a).name);
            }
            release(a);
            a = next;
        }
        release(n);
    }
}

/// `void xmlFreeDoc(xmlDocPtr cur)`: frees a document returned by the shim's `xmlReadMemory`,
/// `xmlReadFile`, `xmlParseDoc` or `pruvoReadMemoryBudget`. Does nothing for null.
///
/// # Safety
/// `cur` is null, or a document the shim returned that has not been freed and whose tree the
/// caller has not changed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlFreeDoc(cur: *mut xmlDoc) {
    if cur.is_null() {
        return;
    }
    // SAFETY: the caller's contract: `cur` and every node reachable from it are the shim's. The
    // walk uses the tree's own links and allocates nothing: it goes down first children,
    // detaching each from its parent on the way, frees a node once it has no children left, then
    // moves to its next sibling or back up to its parent, whose children are by then all freed.
    // The document element's parent is the document, where the walk stops. Each node is freed
    // once, and no freed node is read.
    unsafe {
        let top: *mut xmlNode = cur.cast();
        // A document of the shim's is the first field of a `ShimDoc`.
        let whole: *mut ShimDoc = cur.cast();
        let own_names = !(*whole).shared;
        let mut n = (*cur).children;
        (*cur).children = null_mut();
        (*cur).last = null_mut();
        while !n.is_null() {
            let c = (*n).children;
            if !c.is_null() {
                (*n).children = null_mut();
                n = c;
                continue;
            }
            let next = (*n).next;
            let parent = (*n).parent;
            free_node_only(n, own_names);
            n = if !next.is_null() {
                next
            } else if parent == top {
                null_mut()
            } else {
                parent
            };
        }
        let mut s = (*whole).names;
        while !s.is_null() {
            let next = (*s).next;
            release((*s).text);
            release(s);
            s = next;
        }
        free_ns_list((*cur).oldNs);
        release((*cur).version);
        release((*cur).encoding);
        release((*cur).URL);
        release((*cur).name);
        release(cur);
    }
}
