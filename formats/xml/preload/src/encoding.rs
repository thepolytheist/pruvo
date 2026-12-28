//! A caller-named encoding (decision 0024, item 5), in safe Rust: the bytes the verified parser
//! reads, or why the encoding is refused.
//!
//! The verified parser reads UTF-8 and UTF-16 and detects which from the bytes (decision 0014).
//! A caller names an encoding for its bytes when lxml passes a Python `str` (its buffer as
//! `UTF-8`, `ISO-8859-1`, `UTF-16LE`/`BE` or `UTF-32LE`/`BE`, by the string's kind), and when a
//! caller passes an `encoding` argument. One rule covers both:
//!
//! - `UTF-8`, and `UTF-16`, `UTF-16LE` or `UTF-16BE` with the matching byte order mark, pass
//!   unchanged: the verified parser detects them and checks any encoding declaration.
//! - `UTF-16LE` or `UTF-16BE` without a byte order mark, `ISO-8859-1`, `UTF-32LE` and
//!   `UTF-32BE` are converted to UTF-8. A converted text that begins with an XML declaration
//!   carrying an encoding declaration is refused: the declaration no longer describes the bytes
//!   the verified parser reads.
//! - Every other name is refused.
//!
//! The conversion is trusted code outside the proofs (plan §6.4).

use std::borrow::Cow;

/// Why a named encoding gives no bytes to parse.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EncodingError {
    /// The name is not one this library reads (`XML_ERR_UNSUPPORTED_ENCODING`).
    Unsupported(String),
    /// The text was converted, and it declares an encoding of its own
    /// (`XML_ERR_UNSUPPORTED_ENCODING`).
    DeclaredAfterConversion(String),
    /// The bytes are not text in the named encoding (`XML_ERR_INVALID_ENCODING`).
    Invalid(String),
}

impl std::fmt::Display for EncodingError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            EncodingError::Unsupported(n) => write!(f, "the encoding {n} is not supported"),
            EncodingError::DeclaredAfterConversion(n) => write!(
                f,
                "the text, converted from {n}, has an encoding declaration of its own"
            ),
            EncodingError::Invalid(n) => write!(f, "the bytes are not {n}"),
        }
    }
}

impl std::error::Error for EncodingError {}

/// The encodings a name can stand for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Named {
    Utf8,
    Utf16,
    Utf16Le,
    Utf16Be,
    Latin1,
    Utf32Le,
    Utf32Be,
}

/// The encoding a name stands for: libxml2's names for these encodings, compared without regard
/// to case.
fn named(name: &str) -> Option<Named> {
    Some(match name.to_ascii_uppercase().as_str() {
        "UTF-8" | "UTF8" => Named::Utf8,
        "UTF-16" | "UTF16" => Named::Utf16,
        "UTF-16LE" | "UTF16LE" => Named::Utf16Le,
        "UTF-16BE" | "UTF16BE" => Named::Utf16Be,
        "ISO-8859-1" | "ISO8859-1" | "ISO_8859-1" | "LATIN1" | "LATIN-1" => Named::Latin1,
        "UTF-32LE" | "UTF32LE" | "UCS-4LE" => Named::Utf32Le,
        "UTF-32BE" | "UTF32BE" | "UCS-4BE" => Named::Utf32Be,
        _ => return None,
    })
}

/// The encoding name libxml2 2.15.4 records on a document read with the caller's `name`:
/// `UTF-8` for any of UTF-8's names, otherwise `name` as given.
pub fn document_name(name: &str) -> &str {
    if named(name) == Some(Named::Utf8) {
        "UTF-8"
    } else {
        name
    }
}

/// The bytes the verified parser reads for `bytes` in the encoding `name`, if any.
pub fn prepare<'a>(bytes: &'a [u8], name: Option<&str>) -> Result<Cow<'a, [u8]>, EncodingError> {
    let Some(name) = name else {
        return Ok(Cow::Borrowed(bytes));
    };
    let Some(enc) = named(name) else {
        return Err(EncodingError::Unsupported(name.to_string()));
    };
    let le_bom = bytes.starts_with(&[0xFF, 0xFE]);
    let be_bom = bytes.starts_with(&[0xFE, 0xFF]);
    let text = match enc {
        // Passed on as given, so the verified parser's detection must find UTF-8 in them: it
        // reads anything else only from a UTF-16 byte order mark or a NUL in the first four
        // bytes (`spec::encoding::detect`), neither of which UTF-8 text starts with. Other bytes
        // that are not UTF-8 the parser rejects itself.
        Named::Utf8 if !(le_bom || be_bom || bytes.iter().take(4).any(|&b| b == 0)) => {
            return Ok(Cow::Borrowed(bytes));
        }
        Named::Utf8 => return Err(EncodingError::Invalid(name.to_string())),
        Named::Utf16 if le_bom || be_bom => return Ok(Cow::Borrowed(bytes)),
        Named::Utf16Le if le_bom => return Ok(Cow::Borrowed(bytes)),
        Named::Utf16Be if be_bom => return Ok(Cow::Borrowed(bytes)),
        Named::Utf16 => {
            return Err(EncodingError::Unsupported(format!(
                "{name} without a byte order mark"
            )));
        }
        Named::Utf16Le => utf16(bytes, u16::from_le_bytes),
        Named::Utf16Be => utf16(bytes, u16::from_be_bytes),
        Named::Latin1 => Some(bytes.iter().map(|&b| char::from(b)).collect()),
        Named::Utf32Le => utf32(bytes, u32::from_le_bytes),
        Named::Utf32Be => utf32(bytes, u32::from_be_bytes),
    };
    let Some(text) = text else {
        return Err(EncodingError::Invalid(name.to_string()));
    };
    if declares_encoding(&text) {
        return Err(EncodingError::DeclaredAfterConversion(name.to_string()));
    }
    Ok(Cow::Owned(text.into_bytes()))
}

fn utf16(bytes: &[u8], unit: fn([u8; 2]) -> u16) -> Option<String> {
    let (units, rest) = bytes.as_chunks::<2>();
    if !rest.is_empty() {
        return None;
    }
    char::decode_utf16(units.iter().map(|&u| unit(u)))
        .collect::<Result<String, _>>()
        .ok()
}

fn utf32(bytes: &[u8], unit: fn([u8; 4]) -> u32) -> Option<String> {
    let (units, rest) = bytes.as_chunks::<4>();
    if !rest.is_empty() {
        return None;
    }
    units.iter().map(|&u| char::from_u32(unit(u))).collect()
}

/// Whether `text` begins with an XML declaration that has an encoding declaration: `<?xml`,
/// white space, and `encoding` before the declaration's `?>`. A byte order mark may come first.
fn declares_encoding(text: &str) -> bool {
    let t = text.strip_prefix('\u{FEFF}').unwrap_or(text);
    let Some(rest) = t.strip_prefix("<?xml") else {
        return false;
    };
    if !rest.starts_with([' ', '\t', '\r', '\n']) {
        return false;
    }
    let decl = rest.find("?>").map_or(rest, |end| &rest[..end]);
    decl.contains("encoding")
}
