//! XML 1.0 (Fifth Edition) §4.3.3 Character Encoding in Entities.
//!
//! Productions [80] and [81], and the layer from bytes to characters (decision 0014): detection
//! by byte order mark and appendix F's signatures, and decoding UTF-8 and UTF-16 as Unicode
//! defines them.

#[cfg(verus_only)]
use crate::common::p_s;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::prolog::{p_eq, p_sd_decl, p_version_info};
#[cfg(verus_only)]
use crate::rules::Rule;
use vstd::prelude::*;

verus! {

/// `[A-Za-z]`.
pub open spec fn is_ascii_letter(c: u32) -> bool {
    (0x41 <= c && c <= 0x5A) || (0x61 <= c && c <= 0x7A)
}

/// Production [81] `EncName`, XML 1.0 (Fifth Edition) §4.3.3.
///
/// `EncName ::= [A-Za-z] ([A-Za-z0-9._] | '-')*`
pub open spec fn p_enc_name(s: Seq<u32>) -> bool {
    s.len() > 0 && is_ascii_letter(s[0])
        && forall|i: int| 1 <= i < s.len() ==> {
            let c = #[trigger] s[i];
            is_ascii_letter(c) || (0x30 <= c && c <= 0x39) || c == 0x2E || c == 0x5F || c == 0x2D
        }
}


/// `[A-Za-z]` as a character class.
pub open spec fn ascii_letter() -> spec_fn(u32) -> bool {
    |c: u32| is_ascii_letter(c)
}

/// `[A-Za-z0-9._] | '-'` as a character class.
pub open spec fn enc_name_rest() -> spec_fn(u32) -> bool {
    |c: u32| is_ascii_letter(c) || (0x30 <= c && c <= 0x39) || c == 0x2E || c == 0x5F || c == 0x2D
}

/// Production [81] `EncName` transcribed with the grammar combinators. Proven equal to
/// `p_enc_name` (`interp::encoding::lemma_enc_name_grammar`).
///
/// `EncName ::= [A-Za-z] ([A-Za-z0-9._] | '-')*`
pub open spec fn p_enc_name_grammar() -> Lang {
    cat(class(ascii_letter()), star(class(enc_name_rest())))
}


/// Production [80] `EncodingDecl`, XML 1.0 (Fifth Edition) §4.3.3.
///
/// `EncodingDecl ::= S 'encoding' Eq ('"' EncName '"' | "'" EncName "'")`
pub open spec fn p_encoding_decl() -> Lang {
    cat(
        p_s(),
        cat(
            lit(str("encoding")),
            cat(
                p_eq(),
                alt(
                    cat(lit(str("\"")), cat(p_enc_name_grammar(), lit(str("\"")))),
                    cat(lit(str("'")), cat(p_enc_name_grammar(), lit(str("'")))),
                ),
            ),
        ),
    )
}

// --- Detection (decision 0014, point 2) --------------------------------------------------------

/// What the first bytes of a document say about its encoding (decision 0014, point 2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Detected {
    /// UTF-8, with or without its byte order mark.
    Utf8,
    /// UTF-16, big-endian, with its byte order mark `FE FF`.
    Utf16Be,
    /// UTF-16, little-endian, with its byte order mark `FF FE`.
    Utf16Le,
    /// UTF-16BE without a mark: the bytes start with `<?` in UTF-16BE (`00 3C 00 3F`).
    Utf16BeNoMark,
    /// UTF-16LE without a mark: the bytes start with `<?` in UTF-16LE (`3C 00 3F 00`).
    Utf16LeNoMark,
    /// UCS-4 or EBCDIC, by appendix F's marks and signatures: an encoding v1 does not read.
    Unread,
}

/// `x` starts with the bytes `p`.
pub open spec fn starts_with(x: Seq<u8>, p: Seq<u8>) -> bool {
    p.len() <= x.len() && x.subrange(0, p.len() as int) == p
}

/// The four-byte UCS-4 byte order marks of appendix F, in the four byte orders.
pub open spec fn ucs4_mark(x: Seq<u8>) -> bool {
    starts_with(x, seq![0x00u8, 0x00, 0xFE, 0xFF]) || starts_with(x, seq![0xFFu8, 0xFE, 0x00, 0x00])
        || starts_with(x, seq![0x00u8, 0x00, 0xFF, 0xFE]) || starts_with(
        x,
        seq![0xFEu8, 0xFF, 0x00, 0x00],
    )
}

/// Appendix F's signatures of `<` in UCS-4, in the four byte orders, and of `<?xm` in EBCDIC.
pub open spec fn unread_signature(x: Seq<u8>) -> bool {
    starts_with(x, seq![0x00u8, 0x00, 0x00, 0x3C]) || starts_with(x, seq![0x3Cu8, 0x00, 0x00, 0x00])
        || starts_with(x, seq![0x00u8, 0x00, 0x3C, 0x00]) || starts_with(
        x,
        seq![0x00u8, 0x3C, 0x00, 0x00],
    ) || starts_with(x, seq![0x4Cu8, 0x6F, 0xA7, 0x94])
}

/// The encoding the first bytes of `x` determine, and the length of its byte order mark, XML 1.0
/// (Fifth Edition) §4.3.3 and appendix F (decision 0014, point 2). The cases are tried in
/// order: the UCS-4 marks before the UTF-16 marks that begin two of them. Without a mark or a
/// signature, the document is UTF-8.
pub open spec fn detect(x: Seq<u8>) -> (Detected, int) {
    if ucs4_mark(x) {
        (Detected::Unread, 0)
    } else if starts_with(x, seq![0xEFu8, 0xBB, 0xBF]) {
        (Detected::Utf8, 3)
    } else if starts_with(x, seq![0xFEu8, 0xFF]) {
        (Detected::Utf16Be, 2)
    } else if starts_with(x, seq![0xFFu8, 0xFE]) {
        (Detected::Utf16Le, 2)
    } else if starts_with(x, seq![0x00u8, 0x3C, 0x00, 0x3F]) {
        (Detected::Utf16BeNoMark, 0)
    } else if starts_with(x, seq![0x3Cu8, 0x00, 0x3F, 0x00]) {
        (Detected::Utf16LeNoMark, 0)
    } else if unread_signature(x) {
        (Detected::Unread, 0)
    } else {
        (Detected::Utf8, 0)
    }
}

// --- UTF-8 (decision 0014, point 3) ------------------------------------------------------------

/// A UTF-8 continuation byte in `lo..=hi`.
pub open spec fn byte_in(b: u8, lo: u8, hi: u8) -> bool {
    lo <= b && b <= hi
}

/// The scalar value that the well-formed UTF-8 sequence at the start of `x` encodes, and its
/// length, or `None` if `x` does not start with one: The Unicode Standard, §3.9, Table 3-7
/// (Well-Formed UTF-8 Byte Sequences), as RFC 3629 §4 also writes it. So no overlong form, no
/// surrogate (`ED A0..BF`), nothing above U+10FFFF, and no sequence cut short.
pub open spec fn utf8_first(x: Seq<u8>) -> Option<(u32, int)> {
    if x.len() == 0 {
        None
    } else if x[0] <= 0x7F {
        Some((x[0] as u32, 1))
    } else if x.len() >= 2 && byte_in(x[0], 0xC2, 0xDF) && byte_in(x[1], 0x80, 0xBF) {
        Some(((((x[0] as int) - 0xC0) * 64 + ((x[1] as int) - 0x80)) as u32, 2))
    } else if x.len() >= 3 && ((x[0] == 0xE0 && byte_in(x[1], 0xA0, 0xBF)) || (byte_in(
        x[0],
        0xE1,
        0xEC,
    ) && byte_in(x[1], 0x80, 0xBF)) || (x[0] == 0xED && byte_in(x[1], 0x80, 0x9F)) || (byte_in(
        x[0],
        0xEE,
        0xEF,
    ) && byte_in(x[1], 0x80, 0xBF))) && byte_in(x[2], 0x80, 0xBF) {
        Some(
            (
                (((x[0] as int) - 0xE0) * 4096 + ((x[1] as int) - 0x80) * 64 + ((x[2] as int)
                    - 0x80)) as u32,
                3,
            ),
        )
    } else if x.len() >= 4 && ((x[0] == 0xF0 && byte_in(x[1], 0x90, 0xBF)) || (byte_in(
        x[0],
        0xF1,
        0xF3,
    ) && byte_in(x[1], 0x80, 0xBF)) || (x[0] == 0xF4 && byte_in(x[1], 0x80, 0x8F))) && byte_in(
        x[2],
        0x80,
        0xBF,
    ) && byte_in(x[3], 0x80, 0xBF) {
        Some(
            (
                (((x[0] as int) - 0xF0) * 262144 + ((x[1] as int) - 0x80) * 4096 + ((x[2] as int)
                    - 0x80) * 64 + ((x[3] as int) - 0x80)) as u32,
                4,
            ),
        )
    } else {
        None
    }
}

/// `x` decoded as UTF-8 (decision 0014, point 3): the scalar values of the well-formed
/// sequences before the first ill-formed one, and whether all of `x` is well-formed.
pub open spec fn utf8_decode(x: Seq<u8>) -> (Seq<u32>, bool)
    decreases x.len(),
{
    if x.len() == 0 {
        (Seq::empty(), true)
    } else {
        match utf8_first(x) {
            Some((c, n)) => if 1 <= n <= x.len() {
                let r = utf8_decode(x.subrange(n, x.len() as int));
                (seq![c] + r.0, r.1)
            } else {
                (Seq::empty(), false)
            },
            None => (Seq::empty(), false),
        }
    }
}

// --- UTF-16 (decision 0014, point 3) -----------------------------------------------------------

/// The UTF-16 code unit at byte `i` of `x`, big-endian if `be`, else little-endian.
pub open spec fn utf16_unit(x: Seq<u8>, i: int, be: bool) -> int {
    if be {
        (x[i] as int) * 256 + (x[i + 1] as int)
    } else {
        (x[i + 1] as int) * 256 + (x[i] as int)
    }
}

/// The scalar value that the well-formed UTF-16 code unit sequence at the start of `x` encodes,
/// and its length in bytes, or `None`: The Unicode Standard, §3.9, D91 (UTF-16 encoding form),
/// RFC 2781 §2.2. A high surrogate must be followed by a low surrogate; a low surrogate alone,
/// and a lone byte at the end, are ill-formed.
pub open spec fn utf16_first(x: Seq<u8>, be: bool) -> Option<(u32, int)> {
    if x.len() < 2 {
        None
    } else {
        let u = utf16_unit(x, 0, be);
        if 0xD800 <= u && u <= 0xDBFF {
            if x.len() >= 4 && 0xDC00 <= utf16_unit(x, 2, be) && utf16_unit(x, 2, be) <= 0xDFFF {
                Some(
                    (
                        (0x10000 + (u - 0xD800) * 1024 + (utf16_unit(x, 2, be) - 0xDC00)) as u32,
                        4,
                    ),
                )
            } else {
                None
            }
        } else if 0xDC00 <= u && u <= 0xDFFF {
            None
        } else {
            Some((u as u32, 2))
        }
    }
}

/// `x` decoded as UTF-16 in the byte order `be` (decision 0014, point 3): the scalar values
/// before the first ill-formed code unit sequence, and whether all of `x` is well-formed.
pub open spec fn utf16_decode(x: Seq<u8>, be: bool) -> (Seq<u32>, bool)
    decreases x.len(),
{
    if x.len() == 0 {
        (Seq::empty(), true)
    } else {
        match utf16_first(x, be) {
            Some((c, n)) => if 1 <= n <= x.len() {
                let r = utf16_decode(x.subrange(n, x.len() as int), be);
                (seq![c] + r.0, r.1)
            } else {
                (Seq::empty(), false)
            },
            None => (Seq::empty(), false),
        }
    }
}

// --- The declared encoding (decision 0014, point 4) --------------------------------------------

/// `n` is the text of `e` between its first quote and its last character. In a match of [80]
/// `EncodingDecl`, `S 'encoding' Eq ('"' EncName '"' | "'" EncName "'")`, that is the
/// `EncName`, since `S`, `'encoding'` and `Eq` contain no quote.
pub open spec fn quoted_text(e: Seq<u32>, n: Seq<u32>) -> bool {
    exists|i: int|
        0 <= i < e.len() - 1 && (e[i] == 0x22 || e[i] == 0x27) && (forall|j: int|
            0 <= j < i ==> e[j] != 0x22 && e[j] != 0x27) && n == e.subrange(i + 1, e.len() - 1)
}

/// The XML declaration at the start of `c` declares the encoding name `n`, XML 1.0 (Fifth
/// Edition) §2.8 and §4.3.3 (decision 0014, point 4): `c[0..k]` matches [23] `XMLDecl`,
/// `'<?xml' VersionInfo EncodingDecl? SDDecl? S? '?>'`, with its `VersionInfo` at `[5, a)`, an
/// `EncodingDecl` at `[a, b)` whose `EncName` is `n`, and the rest at `[b, k)`.
pub open spec fn declares_encoding(c: Seq<u32>, n: Seq<u32>) -> bool {
    exists|a: int, b: int, k: int|
        #![trigger p_version_info()(c.subrange(5, a)), p_encoding_decl()(c.subrange(a, b)), c.subrange(b, k)]
        5 <= a <= b <= k <= c.len() && c.subrange(0, 5) == str("<?xml") && p_version_info()(
            c.subrange(5, a),
        ) && p_encoding_decl()(c.subrange(a, b)) && quoted_text(c.subrange(a, b), n) && cat(
            opt(p_sd_decl()),
            cat(opt(p_s()), lit(str("?>"))),
        )(c.subrange(b, k))
}

// --- Agreement (decision 0014, points 5 to 7) --------------------------------------------------

/// `c` with the ASCII lower-case letters made upper-case.
pub open spec fn ascii_upper(c: u32) -> u32 {
    if 0x61 <= c && c <= 0x7A {
        (c - 0x20) as u32
    } else {
        c
    }
}

/// The encoding name `n` is `t`, ASCII letters compared without case (§4.3.3: processors
/// "SHOULD match character encoding names in a case-insensitive way"); `t` is upper-case.
pub open spec fn name_is(n: Seq<u32>, t: Seq<u32>) -> bool {
    n.len() == t.len() && forall|i: int| 0 <= i < n.len() ==> ascii_upper(#[trigger] n[i]) == t[i]
}

/// Whether the declared name `n` agrees with what detection found (`d`, and `mark` if there was
/// a byte order mark): `None` if it does, else the rule it breaks (decision 0014, point 5).
pub open spec fn name_verdict(d: Detected, mark: bool, n: Seq<u32>) -> Option<Rule> {
    let u8n = name_is(n, str("UTF-8"));
    let u16n = name_is(n, str("UTF-16"));
    let ben = name_is(n, str("UTF-16BE"));
    let len = name_is(n, str("UTF-16LE"));
    if d == Detected::Utf16BeNoMark {
        if ben {
            None
        } else if u8n || u16n || len {
            Some(Rule::EncDeclarationMismatch)
        } else {
            Some(Rule::OutOfScopeEncoding)
        }
    } else if d == Detected::Utf16LeNoMark {
        if len {
            None
        } else if u8n || u16n || ben {
            Some(Rule::EncDeclarationMismatch)
        } else {
            Some(Rule::OutOfScopeEncoding)
        }
    } else if u8n {
        if d == Detected::Utf8 {
            None
        } else {
            Some(Rule::EncDeclarationMismatch)
        }
    } else if u16n {
        if d == Detected::Utf16Be || d == Detected::Utf16Le {
            None
        } else {
            Some(Rule::EncDeclarationMismatch)
        }
    } else if ben || len || mark {
        Some(Rule::EncDeclarationMismatch)
    } else {
        Some(Rule::OutOfScopeEncoding)
    }
}

/// The bytes after the mark decoded in the detected encoding (decision 0014, point 3).
pub open spec fn decode_as(d: Detected, x: Seq<u8>) -> (Seq<u32>, bool) {
    if d == Detected::Utf8 {
        utf8_decode(x)
    } else if d == Detected::Utf16Be || d == Detected::Utf16BeNoMark {
        utf16_decode(x, true)
    } else if d == Detected::Utf16Le || d == Detected::Utf16LeNoMark {
        utf16_decode(x, false)
    } else {
        (Seq::empty(), false)
    }
}

/// The characters of a document given as bytes, or the rule of §4.3.3 it breaks (decision
/// 0014, points 1 to 7), in this order: an encoding v1 does not read (`OUT-OF-SCOPE-ENCODING`),
/// then a declaration that disagrees with the detected encoding, or no declaration where a
/// mark-less UTF-16 document needs one (`ENC-DECLARATION-MISMATCH`), then bytes that do not
/// decode (`ENC-ILLEGAL-BYTE-SEQUENCE`). The declaration is read from the characters decoded
/// before the first illegal byte sequence.
pub open spec fn bytes_chars(x: Seq<u8>) -> Result<Seq<u32>, Rule> {
    let d = detect(x).0;
    let m = detect(x).1;
    let s = decode_as(d, x.subrange(m, x.len() as int)).0;
    let ok = decode_as(d, x.subrange(m, x.len() as int)).1;
    let no_mark_utf16 = d == Detected::Utf16BeNoMark || d == Detected::Utf16LeNoMark;
    if d == Detected::Unread {
        Err(Rule::OutOfScopeEncoding)
    } else if exists|n: Seq<u32>|
        #![trigger declares_encoding(s, n)]
        declares_encoding(s, n) && name_verdict(d, m > 0, n) == Some(Rule::OutOfScopeEncoding) {
        Err(Rule::OutOfScopeEncoding)
    } else if (exists|n: Seq<u32>|
        #![trigger declares_encoding(s, n)]
        declares_encoding(s, n) && name_verdict(d, m > 0, n) == Some(Rule::EncDeclarationMismatch))
        || (no_mark_utf16 && !exists|n: Seq<u32>| #[trigger] declares_encoding(s, n)) {
        Err(Rule::EncDeclarationMismatch)
    } else if !ok {
        Err(Rule::EncIllegalByteSequence)
    } else {
        Ok(s)
    }
}

} // verus!
