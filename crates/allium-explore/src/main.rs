//! `allium-explore`: the v4 engine's own command line (`allium check` runs the same, CLI1).

fn main() -> std::process::ExitCode {
    allium_explore::cli::run(std::env::args().skip(1).collect())
}
