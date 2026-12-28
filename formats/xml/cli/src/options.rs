//! xmllint 2.15.4's options, each honored, accepted as having nothing to do, or refused (decision
//! 0025, item 3), and the reading of a command line into [`Settings`] and file names.

use pruvo_xml_ffi_core::entry::MAX_BUDGET;
use pruvo_xml_spec::expansion::{Budget, DEFAULT_BUDGET};
use std::ffi::OsString;

/// What an option does here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Class {
    /// It changes what `pruvo-xmllint` does.
    Honored(Honored),
    /// The output is already what it asks for, or it governs something `pruvo-xmllint` does not
    /// have.
    Nothing,
    /// It asks for behavior out of v1's scope or for a different output.
    Refused,
}

/// The options that change what `pruvo-xmllint` does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Honored {
    Noout,
    Output,
    Dtdattr,
    Huge,
    Timing,
    Repeat,
    Version,
    Stream,
    Budget,
}

/// One option: its name without dashes, whether the next argument is its value, and its class.
struct Spec {
    name: &'static str,
    value: bool,
    class: Class,
}

const fn honored(name: &'static str, value: bool, h: Honored) -> Spec {
    Spec {
        name,
        value,
        class: Class::Honored(h),
    }
}

const fn nothing(name: &'static str) -> Spec {
    Spec {
        name,
        value: false,
        class: Class::Nothing,
    }
}

const fn refused(name: &'static str, value: bool) -> Spec {
    Spec {
        name,
        value,
        class: Class::Refused,
    }
}

/// Every option of xmllint 2.15.4, and `pruvo-xmllint`'s own `--budget`. The values of the
/// options that take one are those of xmllint's `skipArgs`.
const OPTIONS: &[Spec] = &[
    honored("noout", false, Honored::Noout),
    honored("output", true, Honored::Output),
    honored("o", true, Honored::Output),
    honored("dtdattr", false, Honored::Dtdattr),
    honored("huge", false, Honored::Huge),
    honored("timing", false, Honored::Timing),
    honored("repeat", false, Honored::Repeat),
    honored("version", false, Honored::Version),
    honored("stream", false, Honored::Stream),
    honored("budget", true, Honored::Budget),
    nothing("noent"),
    nothing("nocdata"),
    nothing("dropdtd"),
    nothing("nonet"),
    nothing("nocatalogs"),
    nothing("nofixup-base-uris"),
    nothing("noxincludenode"),
    nothing("nowarning"),
    nothing("pedantic"),
    nothing("nodict"),
    nothing("nocompact"),
    nothing("memory"),
    nothing("push"),
    nothing("quiet"),
    refused("valid", false),
    refused("postvalid", false),
    refused("dtdvalid", true),
    refused("dtdvalidfpi", true),
    refused("loaddtd", false),
    refused("insert", false),
    refused("nodefdtd", false),
    refused("relaxng", true),
    refused("schema", true),
    refused("schematron", true),
    refused("xpath", true),
    refused("xpath0", true),
    refused("pattern", true),
    refused("xinclude", false),
    refused("html", false),
    refused("xmlout", false),
    refused("catalogs", false),
    refused("path", true),
    refused("load-trace", false),
    refused("recover", false),
    refused("noblanks", false),
    refused("format", false),
    refused("nsclean", false),
    refused("c14n", false),
    refused("c14n11", false),
    refused("exc-c14n", false),
    refused("encode", true),
    refused("pretty", true),
    refused("compress", false),
    refused("oldxml10", false),
    refused("noenc", false),
    refused("copy", false),
    refused("debug", false),
    refused("shell", false),
    refused("walker", false),
    refused("sax", false),
    refused("sax1", false),
    refused("auto", false),
    refused("maxmem", true),
    refused("max-ampl", true),
    refused("strict-namespace", false),
];

/// What a command line asks for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Settings {
    /// `--noout` or `--stream`: write nothing for an accepted document.
    pub noout: bool,
    /// `--stream`: as `--noout`, and a document not well-formed or over a limit exits with
    /// status 1, as xmllint's reader does.
    pub stream: bool,
    /// `--output FILE`: where the output goes, standard output otherwise or for `-`. Kept as the
    /// operating system gave it, so a name that is not UTF-8 names the same file.
    pub output: Option<OsString>,
    /// `--dtdattr`: also write defaulted attributes.
    pub dtdattr: bool,
    /// `--timing`: report how long each step took.
    pub timing: bool,
    /// How many times each file is parsed and written: 100 with `--repeat`, and ten times more
    /// for each further `--repeat`, as xmllint's.
    pub repeat: u32,
    /// `--version`: print the version first.
    pub version: bool,
    /// [`DEFAULT_BUDGET`], every field [`MAX_BUDGET`] with `--huge`, or `--budget`'s.
    pub budget: Budget,
}

impl Default for Settings {
    fn default() -> Self {
        Settings {
            noout: false,
            stream: false,
            output: None,
            dtdattr: false,
            timing: false,
            repeat: 1,
            version: false,
            budget: DEFAULT_BUDGET,
        }
    }
}

/// A command line that cannot be run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UsageError {
    /// An option xmllint does not have.
    Unknown(String),
    /// An option out of v1's scope (decision 0025, item 3).
    Refused(String),
    /// An option whose value is missing.
    MissingValue(String),
    /// `--budget`'s value is not three numbers separated by commas.
    BadBudget(String),
}

impl std::fmt::Display for UsageError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            UsageError::Unknown(o) => write!(f, "Unknown option {o}"),
            UsageError::Refused(o) => write!(
                f,
                "{o}: not supported by pruvo-xmllint, which parses XML 1.0 and Namespaces only \
                 (decision 0025)"
            ),
            UsageError::MissingValue(o) => write!(f, "{o}: missing value"),
            UsageError::BadBudget(v) => write!(
                f,
                "--budget: expected DEPTH,COUNT,SIZE, three whole numbers, not {v}"
            ),
        }
    }
}

/// Reads a command line, without the program's name: the settings and the file names in order,
/// or the first argument that cannot be run. As xmllint's, an option may start with one dash or
/// two, and `-` alone is standard input. `--huge` and `--budget` both set the budget; the later
/// one wins. File names and `--output`'s are kept as the operating system gave them.
pub fn parse_args(args: &[OsString]) -> Result<(Settings, Vec<OsString>), UsageError> {
    let mut s = Settings::default();
    let mut files = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let raw = &args[i];
        i += 1;
        let bytes = raw.as_encoded_bytes();
        if bytes.first() != Some(&b'-') || bytes == b"-" {
            files.push(raw.clone());
            continue;
        }
        // Every option's name is ASCII; an argument that is not UTF-8 names none of them.
        let Some(arg) = raw.to_str() else {
            return Err(UsageError::Unknown(raw.to_string_lossy().into_owned()));
        };
        let name = arg.strip_prefix("--").unwrap_or(&arg[1..]);
        let Some(spec) = OPTIONS.iter().find(|o| o.name == name) else {
            return Err(UsageError::Unknown(arg.to_string()));
        };
        let value = if spec.value {
            let Some(v) = args.get(i) else {
                return Err(UsageError::MissingValue(arg.to_string()));
            };
            i += 1;
            Some(v.clone())
        } else {
            None
        };
        match spec.class {
            Class::Nothing => {}
            Class::Refused => return Err(UsageError::Refused(arg.to_string())),
            Class::Honored(h) => match h {
                Honored::Noout => s.noout = true,
                Honored::Stream => {
                    s.noout = true;
                    s.stream = true;
                }
                Honored::Output => s.output = value,
                Honored::Dtdattr => s.dtdattr = true,
                Honored::Huge => {
                    s.budget = Budget {
                        max_depth: MAX_BUDGET,
                        max_count: MAX_BUDGET,
                        max_size: MAX_BUDGET,
                    }
                }
                Honored::Timing => s.timing = true,
                // xmllint's: 100, then ten times more for each further `--repeat`.
                Honored::Repeat => {
                    s.repeat = if s.repeat > 1 {
                        s.repeat.saturating_mul(10)
                    } else {
                        100
                    }
                }
                Honored::Version => s.version = true,
                Honored::Budget => {
                    let v = value.unwrap_or_default();
                    s.budget = parse_budget(&v.to_string_lossy())?
                }
            },
        }
    }
    Ok((s, files))
}

/// `DEPTH,COUNT,SIZE` as a budget. The gate refuses fields over [`MAX_BUDGET`] with its own
/// message, so they are not checked here.
fn parse_budget(v: &str) -> Result<Budget, UsageError> {
    let fields: Vec<Option<u64>> = v.split(',').map(|f| f.parse().ok()).collect();
    match fields[..] {
        [Some(max_depth), Some(max_count), Some(max_size)] => Ok(Budget {
            max_depth,
            max_count,
            max_size,
        }),
        _ => Err(UsageError::BadBudget(v.to_string())),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(a: &[&str]) -> Vec<OsString> {
        a.iter().map(OsString::from).collect()
    }

    #[test]
    fn every_name_is_listed_once() {
        for (i, o) in OPTIONS.iter().enumerate() {
            assert!(
                OPTIONS[i + 1..].iter().all(|p| p.name != o.name),
                "{} is listed twice",
                o.name
            );
        }
    }

    /// The table covers xmllint 2.15.4's options, as its usage lists them.
    #[test]
    fn every_xmllint_option_has_a_class() {
        let xmllint = "version shell debug copy recover huge noent noenc noout path load-trace \
             nonet nocompact valid postvalid dtdvalid dtdvalidfpi insert strict-namespace quiet \
             timing repeat dropdtd html nodefdtd xmlout push memory maxmem nowarning noblanks \
             nocdata nodict pedantic output format encode pretty compress c14n c14n11 exc-c14n \
             nsclean catalogs nocatalogs auto xinclude noxincludenode nofixup-base-uris loaddtd \
             dtdattr stream walker pattern relaxng schema schematron sax1 sax oldxml10 xpath \
             xpath0 max-ampl";
        for name in xmllint.split_whitespace() {
            assert!(
                OPTIONS.iter().any(|o| o.name == name),
                "{name} has no class"
            );
        }
        assert_eq!(xmllint.split_whitespace().count(), 63);
    }

    #[test]
    fn files_and_options() {
        let (s, f) = parse_args(&args(&["-noout", "a.xml", "--huge", "-", "b.xml"])).unwrap();
        assert!(s.noout);
        assert_eq!(s.budget.max_depth, MAX_BUDGET);
        assert_eq!(f, args(&["a.xml", "-", "b.xml"]));
    }

    #[test]
    fn values_are_consumed() {
        let (s, f) = parse_args(&args(&["-o", "out.xml", "--budget", "8,100,1000", "a"])).unwrap();
        assert_eq!(s.output, Some(OsString::from("out.xml")));
        assert_eq!(
            (s.budget.max_depth, s.budget.max_count, s.budget.max_size),
            (8, 100, 1000)
        );
        assert_eq!(f, args(&["a"]));
    }

    #[test]
    fn repeats_multiply() {
        assert_eq!(parse_args(&args(&["--repeat"])).unwrap().0.repeat, 100);
        assert_eq!(
            parse_args(&args(&["--repeat", "-repeat"]))
                .unwrap()
                .0
                .repeat,
            1000
        );
    }

    /// A file name that is not UTF-8 is kept as it is.
    #[cfg(unix)]
    #[test]
    fn file_names_keep_their_bytes() {
        use std::os::unix::ffi::OsStringExt;
        let name = OsString::from_vec(b"doc-\xFF.xml".to_vec());
        let (_, f) = parse_args(std::slice::from_ref(&name)).unwrap();
        assert_eq!(f, vec![name]);
    }

    #[test]
    fn refusals() {
        assert_eq!(
            parse_args(&args(&["--valid", "a"])),
            Err(UsageError::Refused("--valid".into()))
        );
        assert_eq!(
            parse_args(&args(&["--bogus"])),
            Err(UsageError::Unknown("--bogus".into()))
        );
        assert_eq!(
            parse_args(&args(&["--output"])),
            Err(UsageError::MissingValue("--output".into()))
        );
        assert_eq!(
            parse_args(&args(&["--budget", "1,2"])),
            Err(UsageError::BadBudget("1,2".into()))
        );
    }
}
