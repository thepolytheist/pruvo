//! `pruvo-xmllint`: an xmllint-compatible command line over the verified parser (decision 0025).
//!
//! Each file is read through `pruvo-xml-ffi-core`'s size gate, `entry::parse_checked`, which refuses
//! what decision 0022's limits exclude and otherwise calls the verified `parse`. This crate is
//! outside the proofs: it reads the command line and the files, and reports.
#![forbid(unsafe_code)]

pub mod options;
pub mod write;

use options::{Settings, UsageError, parse_args};
use pruvo_xml_ffi_core::codes::limit_name;
use pruvo_xml_ffi_core::entry::{MAX_INPUT_LEN, parse_checked};
use pruvo_xml_ffi_core::tree;
use pruvo_xml_spec::interp::outcome::OutcomeX;
use std::ffi::{OsStr, OsString};
use std::io::{self, Read, Write};
use std::time::Instant;

/// xmllint's exit statuses (`xmllint.c`, `xmllintReturnCode`) that `pruvo-xmllint` uses.
pub mod status {
    /// Every file accepted and written.
    pub const OK: i32 = 0;
    /// A bad invocation or a refused option (`XMLLINT_ERR_UNCLASS`).
    pub const UNCLASS: i32 = 1;
    /// A file not well-formed, over a limit, or unreadable (`XMLLINT_ERR_RDFILE`).
    pub const RDFILE: i32 = 4;
    /// The output could not be written (`XMLLINT_ERR_OUT`).
    pub const OUT: i32 = 6;
}

/// The version `--version` prints, and the xmllint it follows.
pub const XMLLINT_VERSION: &str = "2.15.4";

/// Runs `pruvo-xmllint` with `args` (without the program's name, as the operating system gave
/// them), reading `-` from `stdin` and writing to `stdout` and `stderr`. Returns the exit status.
pub fn run(
    args: &[OsString],
    stdin: &mut dyn Read,
    stdout: &mut dyn Write,
    stderr: &mut dyn Write,
) -> i32 {
    let (settings, files) = match parse_args(args) {
        Ok(p) => p,
        Err(e) => {
            let _ = writeln!(stderr, "{e}");
            if matches!(e, UsageError::Unknown(_)) {
                usage(stderr);
            }
            return status::UNCLASS;
        }
    };
    if settings.version {
        let _ = writeln!(
            stderr,
            "pruvo-xmllint: pruvo {}, following xmllint {XMLLINT_VERSION}",
            env!("CARGO_PKG_VERSION")
        );
    }
    if files.is_empty() {
        if !settings.version {
            usage(stderr);
            return status::UNCLASS;
        }
        return status::OK;
    }
    let mut result = status::OK;
    for file in &files {
        if let Some(code) = one_file(file, &settings, stdin, stdout, stderr) {
            result = code;
        }
    }
    result
}

/// Reads `file`, then parses and reports on it `s.repeat` times, as xmllint's `--repeat` does.
/// Returns the exit status of the last failure, or `None`.
fn one_file(
    file: &OsStr,
    s: &Settings,
    stdin: &mut dyn Read,
    stdout: &mut dyn Write,
    stderr: &mut dyn Write,
) -> Option<i32> {
    let name = file.to_string_lossy();
    let bytes = match read_input(file, stdin) {
        Ok(b) => b,
        Err(e) => {
            let _ = writeln!(
                stderr,
                "I/O error : failed to load \"{name}\": {}",
                io_message(&e)
            );
            return Some(status::RDFILE);
        }
    };
    // As xmllint's: each step is timed when the file is parsed once, the whole run when it is
    // repeated.
    let step_timing = s.timing && s.repeat <= 1;
    let start = Instant::now();
    let mut result = None;
    for _ in 0..s.repeat.max(1) {
        if let Some(code) = parse_and_write(&name, &bytes, s, step_timing, stdout, stderr) {
            result = Some(code);
        }
    }
    if s.timing && s.repeat > 1 {
        let ms = start.elapsed().as_millis();
        let _ = writeln!(stderr, "{} iterations took {ms} ms", s.repeat);
    }
    result
}

/// Parses `bytes` once, then writes the document or reports why there is none. Returns the exit
/// status of a failure, or `None`.
fn parse_and_write(
    name: &str,
    bytes: &[u8],
    s: &Settings,
    step_timing: bool,
    stdout: &mut dyn Write,
    stderr: &mut dyn Write,
) -> Option<i32> {
    let start = Instant::now();
    let outcome = parse_checked(bytes, s.budget);
    if step_timing {
        let _ = writeln!(stderr, "Parsing took {} ms", start.elapsed().as_millis());
    }
    let message = match outcome {
        Ok(OutcomeX::Accepted(d)) => {
            if s.noout {
                return None;
            }
            let doc = match tree::build(&d, s.dtdattr) {
                Ok(doc) => doc,
                Err(e) => {
                    // A broken invariant of the parser's output, never a property of the input.
                    let _ = writeln!(stderr, "pruvo-xmllint: internal error: {e}");
                    return Some(status::UNCLASS);
                }
            };
            let start = Instant::now();
            let out = write::document(&doc);
            // `-` is standard output, as libxml2's output callbacks take it.
            let written = match s.output.as_deref() {
                Some(path) if path != "-" => std::fs::write(path, &out),
                _ => stdout.write_all(&out).and_then(|()| stdout.flush()),
            };
            if step_timing {
                let _ = writeln!(stderr, "Saving took {} ms", start.elapsed().as_millis());
            }
            if let Err(e) = written {
                let to = s
                    .output
                    .as_deref()
                    .map_or("-".into(), |p| p.to_string_lossy());
                let _ = writeln!(stderr, "failed to save to {to}: {}", io_message(&e));
                return Some(status::OUT);
            }
            return None;
        }
        Ok(OutcomeX::NotWellFormed(rule) | OutcomeX::Unsupported(rule)) => rule.id().to_string(),
        Ok(OutcomeX::ResourceLimit(l)) => format!("resource limit: {}", limit_name(l)),
        Err(e) => e.to_string(),
    };
    let _ = writeln!(stderr, "{name}: parser error : pruvo: {message}");
    // xmllint's reader (`--stream`) reports a document it cannot read through as an
    // unclassified error, not as `XMLLINT_ERR_RDFILE`.
    Some(if s.stream {
        status::UNCLASS
    } else {
        status::RDFILE
    })
}

/// At most `MAX_INPUT_LEN + 1` bytes of `file`, or of standard input for `-`: enough for the gate
/// to refuse an oversized input without it being read to its end.
fn read_input(file: &OsStr, stdin: &mut dyn Read) -> io::Result<Vec<u8>> {
    let limit = u64::try_from(MAX_INPUT_LEN).map_or(u64::MAX, |n| n.saturating_add(1));
    let mut bytes = Vec::new();
    if file == "-" {
        stdin.take(limit).read_to_end(&mut bytes)?;
    } else {
        std::fs::File::open(file)?
            .take(limit)
            .read_to_end(&mut bytes)?;
    }
    Ok(bytes)
}

/// The system's message for an I/O error, without Rust's `(os error N)`, as libxml2 words it.
fn io_message(e: &io::Error) -> String {
    match e.kind() {
        io::ErrorKind::NotFound => "No such file or directory".into(),
        io::ErrorKind::PermissionDenied => "Permission denied".into(),
        io::ErrorKind::IsADirectory => "Is a directory".into(),
        io::ErrorKind::NotADirectory => "Not a directory".into(),
        _ => {
            let m = e.to_string();
            match m.find(" (os error") {
                Some(i) => m[..i].to_string(),
                None => m,
            }
        }
    }
}

fn usage(stderr: &mut dyn Write) {
    let _ = writeln!(
        stderr,
        "Usage : pruvo-xmllint [options] XMLfiles ...\n\
         \tParse the XML files with the verified parser and output the result of the parsing\n\
         \tAccepts xmllint {XMLLINT_VERSION}'s options; those out of scope are refused \
         (formats/xml/docs/0025-xmllint-cli.md)\n\
         \t--noout : don't output the result tree\n\
         \t--output file or -o file: save to a given file\n\
         \t--dtdattr : also write the attributes the DTD defaults\n\
         \t--stream : check only, as --noout\n\
         \t--huge : the largest expansion budget\n\
         \t--budget DEPTH,COUNT,SIZE : the expansion budget\n\
         \t--timing : print some timings\n\
         \t--repeat : repeat 100 times, for timing or profiling\n\
         \t--version : display the version"
    );
}
