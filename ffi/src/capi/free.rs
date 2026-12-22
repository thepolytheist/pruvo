//! `xmlFreeDoc` (decision 0023, item 8): frees a document the shim returned, and everything in
//! it, with an explicit stack, so a deep document cannot overflow the call stack.

use super::libc;
use super::types::*;
use std::os::raw::c_void;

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

/// Frees a node's own strings and the node, not its children.
///
/// # Safety
/// `n` is a node the shim built, not used again, whose children are freed or kept elsewhere.
unsafe fn free_node_only(n: *mut xmlNode) {
    // SAFETY: the caller's contract.
    unsafe {
        release((*n).name);
        release((*n).content);
        free_ns_list((*n).nsDef);
        let mut a = (*n).properties;
        while !a.is_null() {
            let next = (*a).next;
            let mut t = (*a).children;
            while !t.is_null() {
                let tn = (*t).next;
                release((*t).name);
                release((*t).content);
                release(t);
                t = tn;
            }
            release((*a).name);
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
    let mut stack: Vec<*mut xmlNode> = Vec::new();
    // SAFETY: the caller's contract: `cur` and every node reachable from it are the shim's, and
    // each is freed once, after its children are taken onto the stack.
    unsafe {
        let mut c = (*cur).children;
        while !c.is_null() {
            stack.push(c);
            c = (*c).next;
        }
        while let Some(n) = stack.pop() {
            let mut c = (*n).children;
            while !c.is_null() {
                stack.push(c);
                c = (*c).next;
            }
            free_node_only(n);
        }
        free_ns_list((*cur).oldNs);
        release((*cur).version);
        release((*cur).encoding);
        release((*cur).URL);
        release((*cur).name);
        release(cur);
    }
}
