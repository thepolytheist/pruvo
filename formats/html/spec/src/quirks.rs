//! Which DOCTYPE puts a document into quirks mode (§13.2.6.4.1, the "initial" insertion mode).

#[cfg(verus_only)]
use crate::chars::lowercase;
#[cfg(verus_only)]
use crate::tokenizer::Doctype;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// The mode of a document (DOM Standard, §4.5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quirks {
    /// "No-quirks".
    No,
    Limited,
    Quirks,
}

/// "The public identifier starts with".
#[rustfmt::skip]
pub(crate) const QUIRKS_PREFIXES: [&str; 55] = [
    "+//Silmaril//dtd html Pro v0r11 19970101//",
    "-//AS//DTD HTML 3.0 asWedit + extensions//",
    "-//AdvaSoft Ltd//DTD HTML 3.0 asWedit + extensions//",
    "-//IETF//DTD HTML 2.0 Level 1//",
    "-//IETF//DTD HTML 2.0 Level 2//",
    "-//IETF//DTD HTML 2.0 Strict Level 1//",
    "-//IETF//DTD HTML 2.0 Strict Level 2//",
    "-//IETF//DTD HTML 2.0 Strict//",
    "-//IETF//DTD HTML 2.0//",
    "-//IETF//DTD HTML 2.1E//",
    "-//IETF//DTD HTML 3.0//",
    "-//IETF//DTD HTML 3.2 Final//",
    "-//IETF//DTD HTML 3.2//",
    "-//IETF//DTD HTML 3//",
    "-//IETF//DTD HTML Level 0//",
    "-//IETF//DTD HTML Level 1//",
    "-//IETF//DTD HTML Level 2//",
    "-//IETF//DTD HTML Level 3//",
    "-//IETF//DTD HTML Strict Level 0//",
    "-//IETF//DTD HTML Strict Level 1//",
    "-//IETF//DTD HTML Strict Level 2//",
    "-//IETF//DTD HTML Strict Level 3//",
    "-//IETF//DTD HTML Strict//",
    "-//IETF//DTD HTML//",
    "-//Metrius//DTD Metrius Presentational//",
    "-//Microsoft//DTD Internet Explorer 2.0 HTML Strict//",
    "-//Microsoft//DTD Internet Explorer 2.0 HTML//",
    "-//Microsoft//DTD Internet Explorer 2.0 Tables//",
    "-//Microsoft//DTD Internet Explorer 3.0 HTML Strict//",
    "-//Microsoft//DTD Internet Explorer 3.0 HTML//",
    "-//Microsoft//DTD Internet Explorer 3.0 Tables//",
    "-//Netscape Comm. Corp.//DTD HTML//",
    "-//Netscape Comm. Corp.//DTD Strict HTML//",
    "-//O'Reilly and Associates//DTD HTML 2.0//",
    "-//O'Reilly and Associates//DTD HTML Extended 1.0//",
    "-//O'Reilly and Associates//DTD HTML Extended Relaxed 1.0//",
    "-//SQ//DTD HTML 2.0 HoTMetaL + extensions//",
    "-//SoftQuad Software//DTD HoTMetaL PRO 6.0::19990601::extensions to HTML 4.0//",
    "-//SoftQuad//DTD HoTMetaL PRO 4.0::19971010::extensions to HTML 4.0//",
    "-//Spyglass//DTD HTML 2.0 Extended//",
    "-//Sun Microsystems Corp.//DTD HotJava HTML//",
    "-//Sun Microsystems Corp.//DTD HotJava Strict HTML//",
    "-//W3C//DTD HTML 3 1995-03-24//",
    "-//W3C//DTD HTML 3.2 Draft//",
    "-//W3C//DTD HTML 3.2 Final//",
    "-//W3C//DTD HTML 3.2//",
    "-//W3C//DTD HTML 3.2S Draft//",
    "-//W3C//DTD HTML 4.0 Frameset//",
    "-//W3C//DTD HTML 4.0 Transitional//",
    "-//W3C//DTD HTML Experimental 19960712//",
    "-//W3C//DTD HTML Experimental 970421//",
    "-//W3C//DTD W3 HTML//",
    "-//W3O//DTD W3 HTML 3.0//",
    "-//WebTechs//DTD Mozilla HTML 2.0//",
    "-//WebTechs//DTD Mozilla HTML//",
];

/// "In an ASCII case-insensitive manner".
pub open spec fn same_ignoring_case(s: Seq<u32>, t: Seq<u32>) -> bool {
    s.map_values(|c: u32| lowercase(c)) == t.map_values(|c: u32| lowercase(c))
}

/// `s` starts with `t`, in an ASCII case-insensitive manner.
pub open spec fn starts_with(s: Seq<u32>, t: Seq<u32>) -> bool {
    t.len() <= s.len() && same_ignoring_case(s.subrange(0, t.len() as int), t)
}

/// `s` starts with one of the first `n` strings of `t`.
pub open spec fn starts_with_one_of(s: Seq<u32>, t: Seq<&'static str>, n: nat) -> bool
    decreases n,
{
    if n == 0 || n > t.len() {
        false
    } else {
        starts_with(s, str(t[n - 1])) || starts_with_one_of(s, t, (n - 1) as nat)
    }
}

/// The public identifier `p` starts with one of the strings that always mean quirks mode.
pub closed spec fn quirks_prefix(p: Seq<u32>) -> bool {
    starts_with_one_of(p, QUIRKS_PREFIXES@, QUIRKS_PREFIXES@.len())
}

/// The rows, for a parser.
pub fn quirks_prefixes() -> (r: &'static [&'static str; 55])
    ensures
        forall|p: Seq<u32>| #[trigger] quirks_prefix(p) == starts_with_one_of(p, r@, r@.len()),
{
    &QUIRKS_PREFIXES
}

/// The public identifier `p` starts with one of the two strings of HTML 4.01 whose mode depends on
/// whether there is a system identifier.
pub open spec fn html_401(p: Seq<u32>) -> bool {
    starts_with(p, str("-//W3C//DTD HTML 4.01 Frameset//")) || starts_with(
        p,
        str("-//W3C//DTD HTML 4.01 Transitional//"),
    )
}

/// The mode that the DOCTYPE token `d` sets.
pub open spec fn quirks(d: Doctype) -> Quirks {
    // "The system identifier is missing or the empty string".
    let no_system = match d.system {
        Some(s) => s.len() == 0,
        None => true,
    };
    if d.force_quirks {
        Quirks::Quirks
    } else if d.name != Some(str("html")) {
        Quirks::Quirks
    } else if d.system is Some && same_ignoring_case(
        d.system->Some_0,
        str("http://www.ibm.com/data/dtd/v11/ibmxhtml1-transitional.dtd"),
    ) {
        Quirks::Quirks
    } else {
        match d.public {
            Some(p) => if same_ignoring_case(p, str("-//W3O//DTD W3 HTML Strict 3.0//EN//"))
                || same_ignoring_case(p, str("-/W3C/DTD HTML 4.0 Transitional/EN"))
                || same_ignoring_case(p, str("HTML")) || quirks_prefix(p) || (no_system && html_401(p)) {
                Quirks::Quirks
            } else if starts_with(p, str("-//W3C//DTD XHTML 1.0 Frameset//")) || starts_with(
                p,
                str("-//W3C//DTD XHTML 1.0 Transitional//"),
            ) || (!no_system && html_401(p)) {
                Quirks::Limited
            } else {
                Quirks::No
            },
            None => Quirks::No,
        }
    }
}

} // verus!
