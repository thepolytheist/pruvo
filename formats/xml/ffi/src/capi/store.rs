//! Where the nodes and strings of a C tree live (decision 0023, item 8).
//!
//! By default they are the document's: its nodes, attributes, namespace declarations and strings
//! are carved in order out of a few large blocks of Rust's allocator, listed in the fields that follow its
//! `xmlDoc` ([`ShimDoc`]), and `xmlFreeDoc` frees the blocks without visiting the tree. Each name
//! is kept once, as in libxml2's dictionary: most documents repeat a few names many times.
//!
//! With `XML_PARSE_NODICT` every struct and string is a `malloc`ed block of its own, so a caller
//! can free or replace one with `xmlFree`.
//!
//! The document itself, its `version`, `encoding` and `URL`, and its `oldNs` are always blocks of
//! their own.

use super::build::{OutOfMemory, c_bytes_or};
use super::libc;
use super::types::*;
use crate::tree::Chars;
use std::alloc::{Layout, alloc};
use std::ffi::CStr;
use std::ptr::null_mut;

/// A document as the shim allocates it: libxml2's struct first, so a pointer to one is a pointer
/// to the other, then what `xmlFreeDoc` needs to know of its memory.
#[repr(C)]
pub(super) struct ShimDoc {
    doc: xmlDoc,
    /// Whether the tree lives in `blocks`, rather than each struct and string in its own.
    pub(super) pooled: bool,
    /// The blocks the tree lives in, linked.
    pub(super) blocks: *mut Block,
}

/// The start of a block, and how it was allocated. What it holds follows, aligned as it is.
#[repr(C, align(16))]
pub(super) struct Block {
    pub(super) next: *mut Block,
    pub(super) layout: Layout,
}

/// What the first block holds, in bytes, so that it takes 2048 with its start. Each further block holds twice as much as the one before,
/// up to [`LAST_BLOCK`].
const FIRST_BLOCK: usize = 2048 - size_of::<Block>();
const LAST_BLOCK: usize = 1 << 20;

/// How many recent names are looked at. A name that is not among them is copied again, so the
/// number bounds only what is shared.
const SLOTS: usize = 64;

/// The slot a name is looked for in. Every code point counts, so that a document's few names
/// seldom share one.
fn slot(cps: &[u32]) -> usize {
    let h = cps.iter().fold(0u32, |h, &c| {
        (h ^ c).wrapping_mul(0x9e37_79b1).rotate_left(15)
    });
    h as usize % SLOTS
}

/// The memory of a document being built.
pub(super) struct Store {
    doc: *mut ShimDoc,
    pooled: bool,
    /// The free end of the block being filled, and its length; null and 0 before the first.
    at: *mut u8,
    left: usize,
    /// What the next block holds.
    next_block: usize,
    /// A name last seen for each slot: its code points and the document's copy, null while there
    /// is none. Its memory is asked for fallibly: without it, names are only copied again, so it is
    /// empty when there was none.
    recent: Vec<(Vec<u32>, *mut xmlChar)>,
}

impl Store {
    /// The memory of `doc`, which has none yet: `pooled` in its blocks, or each struct and string
    /// in its own.
    ///
    /// # Safety
    /// `doc` is a valid, zeroed `ShimDoc` that outlives the result, and only the result writes its
    /// fields after the `xmlDoc` while it lives.
    pub(super) unsafe fn new(doc: *mut ShimDoc, pooled: bool) -> Store {
        // SAFETY: the caller's contract.
        unsafe { (*doc).pooled = pooled };
        let mut recent = Vec::new();
        if pooled && recent.try_reserve_exact(SLOTS).is_ok() {
            recent.resize_with(SLOTS, || (Vec::new(), null_mut()));
        }
        Store {
            doc,
            pooled,
            at: null_mut(),
            left: 0,
            next_block: FIRST_BLOCK,
            recent,
        }
    }

    /// `n` fresh bytes, aligned to `align`, a power of two that divides a [`Block`]'s
    /// alignment, which `malloc`'s results have too.
    fn bytes(&mut self, n: usize, align: usize) -> Result<*mut u8, OutOfMemory> {
        if !self.pooled {
            // SAFETY: `malloc` has no preconditions.
            let p: *mut u8 = unsafe { libc::malloc(n) }.cast();
            return if p.is_null() { Err(OutOfMemory) } else { Ok(p) };
        }
        let pad = self.at.addr().wrapping_neg() % align;
        if n > self.left.saturating_sub(pad) {
            return self.bytes_in_new_block(n);
        }
        // SAFETY: `pad + n <= left`, and the block being filled has `left` bytes from `at` that
        // were not given out yet.
        let p = unsafe { self.at.add(pad) };
        // SAFETY: as above; the result is at most one past the block's end.
        self.at = unsafe { p.add(n) };
        self.left -= pad + n;
        Ok(p)
    }

    /// `n` fresh bytes at the start of a new block, aligned as a [`Block`] is. A request
    /// that would take much of a block gets one of its own, and the block being filled stays.
    #[cold]
    fn bytes_in_new_block(&mut self, n: usize) -> Result<*mut u8, OutOfMemory> {
        let alone = n > self.next_block / 4;
        let size = if alone { n } else { self.next_block };
        let whole = size_of::<Block>().checked_add(size).ok_or(OutOfMemory)?;
        let layout =
            Layout::from_size_align(whole, align_of::<Block>()).map_err(|_| OutOfMemory)?;
        // SAFETY: the layout's size is not 0.
        let b: *mut Block = unsafe { alloc(layout) }.cast();
        if b.is_null() {
            return Err(OutOfMemory);
        }
        // SAFETY: `b` is a fresh block of a `Block` and `size` bytes, aligned for a `Block`; `doc`
        // is valid, by `new`'s contract, and its list takes the block, for `xmlFreeDoc` to free.
        let p: *mut u8 = unsafe {
            b.write(Block {
                next: (*self.doc).blocks,
                layout,
            });
            (*self.doc).blocks = b;
            b.add(1).cast()
        };
        if !alone {
            // SAFETY: `n <= size`, the bytes that follow the `Block`.
            self.at = unsafe { p.add(n) };
            self.left = size - n;
            self.next_block = (self.next_block * 2).min(LAST_BLOCK);
        }
        Ok(p)
    }

    /// A zeroed `T`. Zero is a valid value of every libxml2 struct the shim builds: null pointers
    /// and zero integers.
    pub(super) fn zeroed<T>(&mut self) -> Result<*mut T, OutOfMemory> {
        const { assert!(align_of::<T>() <= align_of::<Block>()) };
        let p: *mut T = self.bytes(size_of::<T>(), align_of::<T>())?.cast();
        // SAFETY: `p` is `size_of::<T>()` fresh bytes, aligned for a `T`.
        unsafe { p.write_bytes(0, 1) };
        Ok(p)
    }

    /// A NUL-terminated UTF-8 encoding of `c`. The model's strings hold no NUL (the spec's `Char`
    /// excludes it).
    pub(super) fn chars(&mut self, c: Chars<'_>) -> Result<*mut xmlChar, OutOfMemory> {
        let p = self.bytes(c.utf8_len() + 1, 1)?;
        // SAFETY: `p` is `c.utf8_len() + 1` fresh bytes.
        unsafe { write_chars(p, c) };
        Ok(p)
    }

    /// A name that is the same in every document. It is static when names are shared; nothing
    /// writes to it or frees it.
    pub(super) fn fixed(&self, s: &'static CStr) -> Result<*mut xmlChar, OutOfMemory> {
        if self.pooled {
            Ok(s.as_ptr().cast_mut().cast())
        } else {
            c_bytes_or(s.to_bytes())
        }
    }

    /// The name `c`: the document's copy when it was among the recent ones.
    pub(super) fn name(&mut self, c: Chars<'_>) -> Result<*mut xmlChar, OutOfMemory> {
        if !self.pooled {
            return self.chars(c);
        }
        let cps = c.code_points();
        let slot = slot(cps);
        if let Some((seen, p)) = self.recent.get(slot)
            && !p.is_null()
            && seen == cps
        {
            return Ok(*p);
        }
        let p = self.chars(c)?;
        if let Some((seen, q)) = self.recent.get_mut(slot) {
            seen.clear();
            *q = null_mut();
            if seen.try_reserve(cps.len()).is_ok() {
                seen.extend_from_slice(cps);
                *q = p;
            }
        }
        Ok(p)
    }
}

/// Writes the UTF-8 encoding of `c` at `p`, and a NUL after it.
///
/// # Safety
/// `p` is valid for writes of `c.utf8_len() + 1` bytes, which nothing else refers to.
pub(super) unsafe fn write_chars(p: *mut u8, c: Chars<'_>) {
    let n = c.utf8_len();
    // SAFETY: the caller's contract; the first `n` bytes are zeroed, so initialized, before they
    // are made a slice that nothing else refers to while it lives.
    let out = unsafe {
        std::ptr::write_bytes(p, 0, n);
        std::slice::from_raw_parts_mut(p, n)
    };
    let written = c.encode_into(out);
    // SAFETY: `written <= n`, inside the block; `encode_into` wrote `n` bytes, since `out` is
    // `c.utf8_len()` long, so the string ends at the NUL.
    unsafe { p.add(written).write(0) };
}
