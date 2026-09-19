// Scope the system-Z3 link path to the `z3-solver` feature only, so default builds (and other
// machines / the wasm target) are entirely unaffected. Baking an rpath means featured test
// binaries find libz3 at runtime with no DYLD_LIBRARY_PATH.
//
// Homebrew on Apple Silicon puts libz3 under /opt/homebrew/lib. Override with Z3_LIB_DIR for a
// different location. A real cross-platform integration would probe pkg-config or use static-link.
fn main() {
    if std::env::var_os("CARGO_FEATURE_Z3_SOLVER").is_some() {
        let libdir = std::env::var("Z3_LIB_DIR").unwrap_or_else(|_| "/opt/homebrew/lib".to_string());
        println!("cargo:rustc-link-search=native={libdir}");
        println!("cargo:rustc-link-arg=-Wl,-rpath,{libdir}");
    }
    println!("cargo:rerun-if-env-changed=CARGO_FEATURE_Z3_SOLVER");
    println!("cargo:rerun-if-env-changed=Z3_LIB_DIR");
}
