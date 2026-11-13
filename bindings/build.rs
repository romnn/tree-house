use std::path::PathBuf;
use std::{env, fs};

/// A declaration that only the romnn/tree-sitter runtime's `api.h` has.
const QUERY_EXTENSION: &str = "ts_query_pattern_capture_depths";

fn main() {
    println!("cargo:rerun-if-changed=build.rs");

    // The `tree-sitter` crate exports its include directory through its `links` metadata.
    let include = env::var_os("DEP_TREE_SITTER_INCLUDE")
        .map(PathBuf::from)
        .expect("the tree-sitter crate did not export DEP_TREE_SITTER_INCLUDE");
    let api_header = include.join("tree_sitter").join("api.h");
    println!("cargo:rerun-if-changed={}", api_header.display());

    let api = fs::read_to_string(&api_header)
        .unwrap_or_else(|err| panic!("failed to read {}: {err}", api_header.display()));
    assert!(
        api.contains(QUERY_EXTENSION),
        "tree-house-bindings needs a tree-sitter runtime with the query extension \
         (romnn/tree-sitter); add [patch.crates-io]"
    );
}
