//! The `pruvo-xmllint` binary (decision 0025): `pruvo_cli::run` over the process's arguments and
//! standard streams.
#![forbid(unsafe_code)]

use std::io::Write;

fn main() {
    let args: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|a| a.to_string_lossy().into_owned())
        .collect();
    let mut stdout = std::io::stdout().lock();
    let mut stderr = std::io::stderr().lock();
    let code = pruvo_cli::run(
        &args,
        &mut std::io::stdin().lock(),
        &mut stdout,
        &mut stderr,
    );
    let _ = stdout.flush();
    std::process::exit(code);
}
