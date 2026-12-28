//! The parsing entry points (decision 0023, items 4 to 7 and 9): `xmlReadMemory`,
//! `xmlReadFile`, `xmlParseDoc` and `pruvoReadMemoryBudget`, and `xmlDocGetRootElement`.
//!
//! Each one clears the thread's last error, checks its arguments, options and encoding, passes
//! the bytes and budget to `entry::parse_checked`, and returns the document's tree, or null with
//! the last error set. None lets a panic cross into C: each runs under `catch_unwind` and reports
//! `XML_ERR_INTERNAL_ERROR`.

#![allow(non_snake_case)] // libxml2's parameter names, such as `URL`

use super::build::{BuildError, doc_to_c};
use super::error;
use super::types::*;
use crate::codes::{self, Options};
use crate::entry::{MAX_INPUT_LEN, SizeError, parse_checked};
use pruvo_xml_spec::expansion::Budget;
use pruvo_xml_spec::interp::outcome::OutcomeX;
use std::ffi::CStr;
use std::os::raw::{c_char, c_int};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::ptr::null_mut;

/// Sets an error of the parser domain and returns null.
fn fail(code: c_int, message: &str) -> *mut xmlDoc {
    error::set(XML_FROM_PARSER, code, &format!("pruvo: {message}"), None);
    null_mut()
}

/// Runs `f`, turning a panic into `XML_ERR_INTERNAL_ERROR` and null.
fn guarded(f: impl FnOnce() -> *mut xmlDoc) -> *mut xmlDoc {
    error::clear();
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(d) => d,
        Err(_) => fail(XML_ERR_INTERNAL_ERROR, "internal error"),
    }
}

/// The options, or null after a refusal.
fn read_options(options: c_int, encoding: *const c_char) -> Result<Options, *mut xmlDoc> {
    let o = codes::options(options).map_err(|bit| {
        fail(
            XML_ERR_ARGUMENT,
            &format!("unsupported option {}", codes::option_name(bit)),
        )
    })?;
    if !encoding.is_null() {
        return Err(fail(
            XML_ERR_UNSUPPORTED_ENCODING,
            "an encoding argument is not supported; the encoding is read from the document",
        ));
    }
    Ok(o)
}

/// Parses `bytes` with `budget` and builds the C document.
fn parse_to_c(
    bytes: &[u8],
    budget: Budget,
    dtdattr: bool,
    url: Option<&CStr>,
    options: c_int,
) -> *mut xmlDoc {
    let doc = match parse_checked(bytes, budget) {
        Err(e @ SizeError::UnsupportedPlatform) => return fail(XML_ERR_SYSTEM, &e.to_string()),
        Err(e) => return fail(XML_ERR_RESOURCE_LIMIT, &e.to_string()),
        Ok(OutcomeX::NotWellFormed(rule) | OutcomeX::Unsupported(rule)) => {
            let c = codes::rule_code(rule);
            let id = rule.id();
            error::set(c.domain, c.code, &format!("pruvo: {id}"), Some(id));
            return null_mut();
        }
        Ok(OutcomeX::ResourceLimit(l)) => {
            let name = codes::limit_name(l);
            return fail(
                XML_ERR_RESOURCE_LIMIT,
                &format!("the document exceeds the {name} limit"),
            );
        }
        Ok(OutcomeX::Accepted(d)) => d,
    };
    match doc_to_c(&doc, dtdattr, url, options) {
        Ok(d) => d,
        Err(BuildError::Tree(e)) => fail(XML_ERR_INTERNAL_ERROR, &e.to_string()),
        Err(BuildError::OutOfMemory) => fail(XML_ERR_NO_MEMORY, "out of memory"),
    }
}

/// The bytes of a buffer and its size, or null after a refusal.
///
/// # Safety
/// `buffer` is null or points at `size` readable bytes.
unsafe fn buffer_bytes<'a>(buffer: *const c_char, size: c_int) -> Result<&'a [u8], *mut xmlDoc> {
    if buffer.is_null() {
        return Err(fail(XML_ERR_ARGUMENT, "the buffer is null"));
    }
    let Ok(n) = usize::try_from(size) else {
        return Err(fail(XML_ERR_ARGUMENT, "the size is negative"));
    };
    // SAFETY: the caller's contract; `n` fits in an `int`, so in `isize`.
    Ok(unsafe { std::slice::from_raw_parts(buffer.cast::<u8>(), n) })
}

/// An optional C string argument.
///
/// # Safety
/// `p` is null or a NUL-terminated string.
unsafe fn opt_cstr<'a>(p: *const c_char) -> Option<&'a CStr> {
    // SAFETY: the caller's contract.
    (!p.is_null()).then(|| unsafe { CStr::from_ptr(p) })
}

/// `xmlDocPtr xmlReadMemory(const char *buffer, int size, const char *URL, const char *encoding,
/// int options)`.
///
/// # Safety
/// `buffer` is null or points at `size` readable bytes; `URL` and `encoding` are null or
/// NUL-terminated.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlReadMemory(
    buffer: *const c_char,
    size: c_int,
    URL: *const c_char,
    encoding: *const c_char,
    options: c_int,
) -> *mut xmlDoc {
    guarded(|| {
        // SAFETY: the caller's contract.
        let bytes = match unsafe { buffer_bytes(buffer, size) } {
            Ok(b) => b,
            Err(d) => return d,
        };
        let o = match read_options(options, encoding) {
            Ok(o) => o,
            Err(d) => return d,
        };
        // SAFETY: the caller's contract.
        let url = unsafe { opt_cstr(URL) };
        parse_to_c(bytes, o.budget, o.dtdattr, url, options)
    })
}

/// `pruvoReadMemoryBudget`: `xmlReadMemory` with the budget's three fields given explicitly
/// (decision 0023, item 5); `XML_PARSE_HUGE` then has no further effect. Declared in
/// `formats/xml/ffi/include/pruvo_xml.h`.
///
/// # Safety
/// As for [`xmlReadMemory`].
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn pruvoReadMemoryBudget(
    buffer: *const c_char,
    size: c_int,
    URL: *const c_char,
    encoding: *const c_char,
    options: c_int,
    max_depth: u64,
    max_count: u64,
    max_size: u64,
) -> *mut xmlDoc {
    guarded(|| {
        // SAFETY: the caller's contract.
        let bytes = match unsafe { buffer_bytes(buffer, size) } {
            Ok(b) => b,
            Err(d) => return d,
        };
        let o = match read_options(options, encoding) {
            Ok(o) => o,
            Err(d) => return d,
        };
        let budget = Budget {
            max_depth,
            max_count,
            max_size,
        };
        // SAFETY: the caller's contract.
        let url = unsafe { opt_cstr(URL) };
        parse_to_c(bytes, budget, o.dtdattr, url, options)
    })
}

/// `xmlDocPtr xmlParseDoc(const xmlChar *cur)`: parses a NUL-terminated string with options `0`.
/// The terminating NUL is looked for in at most `MAX_INPUT_LEN + 1` bytes; a longer string is
/// refused without being read to its end.
///
/// # Safety
/// `cur` is null or a NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlParseDoc(cur: *const xmlChar) -> *mut xmlDoc {
    guarded(|| {
        if cur.is_null() {
            return fail(XML_ERR_ARGUMENT, "the string is null");
        }
        let mut n = 0usize;
        // SAFETY: the caller's contract: every byte up to the NUL is readable, and the loop
        // stops at the NUL.
        while unsafe { *cur.add(n) } != 0 {
            if n == MAX_INPUT_LEN {
                return fail(
                    XML_ERR_RESOURCE_LIMIT,
                    &format!(
                        "input is longer than the {MAX_INPUT_LEN} bytes the verified parser takes"
                    ),
                );
            }
            n += 1;
        }
        // SAFETY: the `n` bytes before the NUL are readable.
        let bytes = unsafe { std::slice::from_raw_parts(cur, n) };
        let o = match read_options(0, std::ptr::null()) {
            Ok(o) => o,
            Err(d) => return d,
        };
        parse_to_c(bytes, o.budget, o.dtdattr, None, 0)
    })
}

/// `xmlDocPtr xmlReadFile(const char *filename, const char *encoding, int options)`: reads at
/// most `MAX_INPUT_LEN + 1` bytes of the file, so an oversized file is refused without being read
/// to its end. The file name is the document's `URL`. A file that cannot be read sets
/// `XML_ERR_SYSTEM`.
///
/// # Safety
/// `filename` and `encoding` are null or NUL-terminated.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlReadFile(
    filename: *const c_char,
    encoding: *const c_char,
    options: c_int,
) -> *mut xmlDoc {
    guarded(|| {
        // SAFETY: the caller's contract.
        let Some(name) = (unsafe { opt_cstr(filename) }) else {
            return fail(XML_ERR_ARGUMENT, "the file name is null");
        };
        let o = match read_options(options, encoding) {
            Ok(o) => o,
            Err(d) => return d,
        };
        let bytes = match read_file(name) {
            Ok(b) => b,
            Err(e) => {
                return fail(
                    XML_ERR_SYSTEM,
                    &format!("cannot read {}: {e}", name.to_string_lossy()),
                );
            }
        };
        parse_to_c(&bytes, o.budget, o.dtdattr, Some(name), options)
    })
}

/// At most `MAX_INPUT_LEN + 1` bytes of the file `name`.
fn read_file(name: &CStr) -> std::io::Result<Vec<u8>> {
    use std::io::Read;
    #[cfg(unix)]
    let path = {
        use std::os::unix::ffi::OsStrExt;
        std::path::Path::new(std::ffi::OsStr::from_bytes(name.to_bytes()))
    };
    #[cfg(not(unix))]
    let path = std::path::Path::new(name.to_str().map_err(std::io::Error::other)?);
    let mut v = Vec::new();
    std::fs::File::open(path)?
        .take(MAX_INPUT_LEN as u64 + 1)
        .read_to_end(&mut v)?;
    Ok(v)
}

/// `xmlNodePtr xmlDocGetRootElement(const xmlDoc *doc)`: the document element, or null.
///
/// # Safety
/// `doc` is null or a document the shim returned and has not freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlDocGetRootElement(doc: *const xmlDoc) -> *mut xmlNode {
    if doc.is_null() {
        return null_mut();
    }
    // SAFETY: the caller's contract: the document's children are a valid list.
    unsafe {
        let mut c = (*doc).children;
        while !c.is_null() && (*c).type_ != XML_ELEMENT_NODE {
            c = (*c).next;
        }
        c
    }
}
