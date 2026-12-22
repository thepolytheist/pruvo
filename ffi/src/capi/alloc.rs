//! The allocator variables of `xmlmemory.h` (decision 0023, item 8). With
//! `LIBXML_THREAD_ALLOC_ENABLED` off, as in the pinned build, libxml2 declares `xmlFree`,
//! `xmlMalloc`, `xmlMallocAtomic`, `xmlRealloc` and `xmlMemStrdup` as global variables holding
//! function pointers, and callers free what the library returns with `xmlFree(p)`. Here they hold
//! the C library's functions, which allocate everything the shim returns. They are immutable:
//! the shim has no `xmlMemSetup`, and a caller must not assign them.

use super::libc;
use std::os::raw::{c_char, c_void};

/// `xmlFreeFunc xmlFree`.
#[unsafe(no_mangle)]
pub static xmlFree: unsafe extern "C" fn(*mut c_void) = libc::free;

/// `xmlMallocFunc xmlMalloc`.
#[unsafe(no_mangle)]
pub static xmlMalloc: unsafe extern "C" fn(usize) -> *mut c_void = libc::malloc;

/// `xmlMallocFunc xmlMallocAtomic`.
#[unsafe(no_mangle)]
pub static xmlMallocAtomic: unsafe extern "C" fn(usize) -> *mut c_void = libc::malloc;

/// `xmlReallocFunc xmlRealloc`.
#[unsafe(no_mangle)]
pub static xmlRealloc: unsafe extern "C" fn(*mut c_void, usize) -> *mut c_void = libc::realloc;

/// `xmlStrdupFunc xmlMemStrdup`.
#[unsafe(no_mangle)]
pub static xmlMemStrdup: unsafe extern "C" fn(*const c_char) -> *mut c_char = libc::strdup;
