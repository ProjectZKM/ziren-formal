//! Optional native build. The default CPU build never probes the CUDA installation.
use std::path::Path;
use std::process::Command;

pub fn compile(out: &Path) {
    println!("cargo:rerun-if-changed=src/kernels.cu");
    for name in ["CUDA_HOME", "ZF_CUDA_ARCH"] {
        println!("cargo:rerun-if-env-changed={name}");
    }
    let toolkit = std::env::var("CUDA_HOME").unwrap_or_else(|_| "/usr/local/cuda".to_string());
    let arch = std::env::var("ZF_CUDA_ARCH").unwrap_or_else(|_| "native".into());
    let library = out.join("libzf_trace_kernel.a");
    let status = Command::new(Path::new(&toolkit).join("bin/nvcc"))
        .args(["--lib", "-O3", "-std=c++17", "-arch", &arch, "-I"])
        .arg(out)
        .arg("src/kernels.cu")
        .arg("-o")
        .arg(&library)
        .status()
        .expect("CUDA builds require nvcc under CUDA_HOME");
    assert!(status.success(), "nvcc failed to compile the trace kernel");
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-search=native={toolkit}/lib64");
    println!("cargo:rustc-link-lib=static=zf_trace_kernel");
    println!("cargo:rustc-link-lib=dylib=cudart");
    println!("cargo:rustc-link-lib=dylib=stdc++");
}
