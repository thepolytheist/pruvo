//! The `pruvo-xmllint` binary (decision 0025): `pruvo_xml_cli::run` over the process's arguments and
//! standard streams.
#![forbid(unsafe_code)]

use std::io::Write;

/// Rust's allocations in this binary are mimalloc's (decision 0030).
#[cfg(feature = "mimalloc")]
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    // Kept as the operating system gave them, so a file name that is not UTF-8 names the same
    // file.
    let args: Vec<std::ffi::OsString> = std::env::args_os().skip(1).collect();
    let mut stdout = std::io::stdout().lock();
    let mut stderr = std::io::stderr().lock();
    let code = pruvo_xml_cli::run(
        &args,
        &mut std::io::stdin().lock(),
        &mut stdout,
        &mut stderr,
    );
    let _ = stdout.flush();
    std::process::exit(code);
}
