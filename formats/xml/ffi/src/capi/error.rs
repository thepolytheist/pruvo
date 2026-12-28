//! The thread's last error (decision 0023, item 7): `xmlGetLastError` returns a pointer to it,
//! valid until the next call on the thread that sets or resets it, as libxml2's is.

use super::types::{XML_ERR_FATAL, XML_ERR_OK, XML_FROM_NONE, xmlError};
use std::cell::RefCell;
use std::ffi::CString;
use std::os::raw::c_int;
use std::ptr::null_mut;

/// An error and the strings its pointers point into. Boxed, so the `xmlError` does not move while
/// a caller holds a pointer to it.
struct Last {
    err: xmlError,
    _message: CString,
    _str1: Option<CString>,
}

thread_local! {
    static LAST: RefCell<Option<Box<Last>>> = const { RefCell::new(None) };
}

/// A C string of `s`, with any NUL (none of the shim's messages has one) dropped.
fn c_string(s: &str) -> CString {
    CString::new(s.replace('\0', "")).unwrap_or_default()
}

/// Sets the thread's last error: a fatal error of `domain` and `code`, with `message` (a newline
/// is added, as libxml2 ends its messages) and `str1`.
pub(crate) fn set(domain: c_int, code: c_int, message: &str, str1: Option<&str>) {
    let message = c_string(&format!("{message}\n"));
    let str1 = str1.map(c_string);
    let err = xmlError {
        domain,
        code,
        message: message.as_ptr().cast_mut(),
        level: XML_ERR_FATAL,
        file: null_mut(),
        line: 0,
        str1: str1.as_ref().map_or(null_mut(), |s| s.as_ptr().cast_mut()),
        str2: null_mut(),
        str3: null_mut(),
        int1: 0,
        int2: 0,
        ctxt: null_mut(),
        node: null_mut(),
    };
    let last = Box::new(Last {
        err,
        _message: message,
        _str1: str1,
    });
    LAST.with(|l| *l.borrow_mut() = Some(last));
}

/// Clears the thread's last error.
pub(crate) fn clear() {
    LAST.with(|l| *l.borrow_mut() = None);
}

/// `const xmlError *xmlGetLastError(void)`: the thread's last error, or null if there is none.
#[unsafe(no_mangle)]
pub extern "C" fn xmlGetLastError() -> *const xmlError {
    LAST.with(|l| {
        l.borrow()
            .as_ref()
            .filter(|b| b.err.code != XML_ERR_OK || b.err.domain != XML_FROM_NONE)
            .map_or(std::ptr::null(), |b| &b.err as *const xmlError)
    })
}

/// `void xmlResetLastError(void)`.
#[unsafe(no_mangle)]
pub extern "C" fn xmlResetLastError() {
    clear();
}
