fn main() {
    // The directory embedded by include_dir! can gain migrations without a Rust edit.
    println!("cargo:rerun-if-changed=migrations");
}
