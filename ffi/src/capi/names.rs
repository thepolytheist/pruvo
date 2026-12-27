//! The names of a document's nodes and attributes, each kept once (decision 0023, item 8): most
//! documents repeat a few names many times, and libxml2 keeps them once too, in the document's
//! dictionary. With `XML_PARSE_NODICT` each node has a `malloc`ed name of its own, as in libxml2.
//!
//! A shared name belongs to the document, which lists it in the fields that follow its `xmlDoc`
//! ([`ShimDoc`]); `xmlFreeDoc` frees the list, and leaves the nodes' names alone.

use super::build::{OutOfMemory, c_bytes_or, c_chars_or};
use super::libc;
use super::types::*;
use crate::tree::Chars;
use std::ffi::CStr;
use std::ptr::null_mut;

/// A document as the shim allocates it: libxml2's struct first, so a pointer to one is a pointer
/// to the other, then what `xmlFreeDoc` needs to know of its names.
#[repr(C)]
pub(super) struct ShimDoc {
    doc: xmlDoc,
    /// Whether the nodes' names are shared: the document's, or static.
    pub(super) shared: bool,
    /// The shared names, linked.
    pub(super) names: *mut SharedName,
}

/// A shared name in its document's list.
#[repr(C)]
pub(super) struct SharedName {
    pub(super) next: *mut SharedName,
    pub(super) text: *mut xmlChar,
}

/// How many recent names are looked at. A name that is not among them is allocated again, so the
/// number bounds only what is shared.
const SLOTS: usize = 64;

/// The names of a document being built.
pub(super) struct Names {
    doc: *mut ShimDoc,
    shared: bool,
    /// A name last seen for each slot: its code points and the shared copy. Its memory is asked for
    /// fallibly: without it, names are only allocated again, so it is empty when there was none.
    recent: Vec<(Vec<u32>, *mut xmlChar)>,
}

impl Names {
    /// The names of `doc`, which has none yet: shared, or each node's own.
    ///
    /// # Safety
    /// `doc` is a valid, zeroed `ShimDoc` that outlives the result, and only the result writes its
    /// fields after the `xmlDoc` while it lives.
    pub(super) unsafe fn new(doc: *mut ShimDoc, shared: bool) -> Names {
        // SAFETY: the caller's contract.
        unsafe { (*doc).shared = shared };
        let mut recent = Vec::new();
        if shared && recent.try_reserve_exact(SLOTS).is_ok() {
            recent.resize_with(SLOTS, || (Vec::new(), null_mut()));
        }
        Names {
            doc,
            shared,
            recent,
        }
    }

    /// A name that is the same in every document. It is static when names are shared; nothing
    /// writes to it or frees it.
    pub(super) fn fixed(&self, s: &'static CStr) -> Result<*mut xmlChar, OutOfMemory> {
        if self.shared {
            Ok(s.as_ptr().cast_mut().cast())
        } else {
            c_bytes_or(s.to_bytes())
        }
    }

    /// The name `c`.
    pub(super) fn model(&mut self, c: Chars<'_>) -> Result<*mut xmlChar, OutOfMemory> {
        let cps = c.code_points();
        let (Some(&first), Some(&last)) = (cps.first(), cps.last()) else {
            return self.keep(c);
        };
        if !self.shared {
            return c_chars_or(c);
        }
        let slot = (first as usize)
            .wrapping_add((last as usize).wrapping_mul(5))
            .wrapping_add(cps.len().wrapping_mul(17))
            % SLOTS;
        if let Some((seen, p)) = self.recent.get(slot)
            && seen == cps
        {
            return Ok(*p);
        }
        let p = self.keep(c)?;
        if let Some((seen, q)) = self.recent.get_mut(slot) {
            // Left empty, a slot matches no name.
            seen.clear();
            if seen.try_reserve(cps.len()).is_ok() {
                seen.extend_from_slice(cps);
                *q = p;
            }
        }
        Ok(p)
    }

    /// A new copy of `c`: the document's when names are shared, or the caller's node's.
    fn keep(&mut self, c: Chars<'_>) -> Result<*mut xmlChar, OutOfMemory> {
        let text = c_chars_or(c)?;
        if !self.shared {
            return Ok(text);
        }
        // SAFETY: `malloc` has no preconditions.
        let n: *mut SharedName = unsafe { libc::malloc(size_of::<SharedName>()) }.cast();
        if n.is_null() {
            // SAFETY: `text` is a fresh `malloc`ed block that nothing else refers to.
            unsafe { libc::free(text.cast()) };
            return Err(OutOfMemory);
        }
        // SAFETY: `n` is a fresh block of a `SharedName`'s size, aligned for any type; `doc` is
        // valid, by `new`'s contract.
        unsafe {
            n.write(SharedName {
                next: (*self.doc).names,
                text,
            });
            (*self.doc).names = n;
        }
        Ok(text)
    }
}
