//! Links the `preload` target against the pinned shared libxml2 (decision 0024, item 7):
//! `scripts/fetch-libxml2.sh` builds it into `formats/xml/ffi/libxml2/lib`, or `PRUVO_LIBXML2_LIB` names
//! another directory (ClusterFuzzLite's build). The target's own functions are exported, so
//! libxml2 calls its `xmlSAX2StartElementNs` as it would the preload library's; it finds
//! libxml2 at run time next to itself or in that directory.
fn main() {
    let lib = std::env::var("PRUVO_LIBXML2_LIB")
        .unwrap_or_else(|_| format!("{}/../../ffi/libxml2/lib", env!("CARGO_MANIFEST_DIR")));
    // After the target's own objects and libraries, so the preload library's definitions win.
    println!("cargo:rustc-link-arg-bin=preload=-L{lib}");
    println!("cargo:rustc-link-arg-bin=preload=-lxml2");
    println!("cargo:rustc-link-arg-bin=preload=-Wl,--export-dynamic");
    println!("cargo:rustc-link-arg-bin=preload=-Wl,-rpath,{lib}");
    println!("cargo:rustc-link-arg-bin=preload=-Wl,-rpath,$ORIGIN");
    println!("cargo:rerun-if-env-changed=PRUVO_LIBXML2_LIB");
    println!("cargo:rerun-if-changed=build.rs");
}
