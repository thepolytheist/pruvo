//! The C library functions the shim allocates with. Declared here rather than taken from a
//! crate, to add no dependency; their signatures are C99's.

use std::os::raw::{c_char, c_void};

unsafe extern "C" {
    pub fn malloc(size: usize) -> *mut c_void;
    pub fn calloc(n: usize, size: usize) -> *mut c_void;
    pub fn realloc(p: *mut c_void, size: usize) -> *mut c_void;
    pub fn free(p: *mut c_void);
    pub fn strdup(s: *const c_char) -> *mut c_char;
}
