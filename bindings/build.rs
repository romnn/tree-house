use std::path::Path;
use std::{env, fs};

fn main() {
    if env::var_os("DISABLED_TS_BUILD").is_some() {
        return;
    }
    let mut config = cc::Build::new();

    let manifest_path = Path::new(env!("CARGO_MANIFEST_DIR"));
    let include_path = manifest_path.join("vendor/include");
    let src_path = manifest_path.join("vendor/src");
    let ext_path = manifest_path.join("ext/query_ext.c");
    println!("cargo:rerun-if-changed={}", ext_path.to_str().unwrap());
    // A bare Wasm target has no libc, so build the minimal one tree-sitter ships for its runtime.
    if env::var("TARGET").unwrap().starts_with("wasm32-unknown") {
        let libc_path = manifest_path.join("vendor/wasm-libc");
        println!("cargo:rerun-if-changed={}", libc_path.to_str().unwrap());
        // `flag_if_supported` probes by linking a program, which fails without a Wasm sysroot,
        // so pass the flags these sources need directly.
        config
            .flag("-std=c11")
            .flag("-Wno-incompatible-pointer-types")
            .include(libc_path.join("include"))
            .files(["stdio.c", "stdlib.c", "string.c"].map(|file| libc_path.join("src").join(file)));
    }
    for entry in fs::read_dir(&src_path).unwrap() {
        let entry = entry.unwrap();
        let path = src_path.join(entry.file_name());
        println!("cargo:rerun-if-changed={}", path.to_str().unwrap());
    }

    config
        .flag_if_supported("-std=c11")
        .flag_if_supported("-fvisibility=hidden")
        .flag_if_supported("-Wshadow")
        .flag_if_supported("-Wno-unused-parameter")
        .flag_if_supported("-Wno-incompatible-pointer-types")
        .include(&src_path)
        .include(&include_path)
        .define("_POSIX_C_SOURCE", "200112L")
        .define("_DEFAULT_SOURCE", None)
        .warnings(false)
        .file(ext_path)
        .compile("tree-sitter");
}
