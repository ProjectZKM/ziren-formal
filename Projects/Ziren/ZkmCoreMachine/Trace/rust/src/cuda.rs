//! CUDA runtime for the two row evaluators. One stream and bounded, reusable device buffers.
use crate::air::{self, Chip};
use std::ffi::{c_char, c_int, c_void, CStr};
use std::ptr::{null_mut, NonNull};
use std::time::Instant;

type Handle = *mut c_void;
type Status = c_int;
extern "C" {
    fn cudaGetErrorString(code: Status) -> *const c_char;
    fn cudaSetDevice(device: c_int) -> Status;
    fn cudaMalloc(ptr: *mut Handle, size: usize) -> Status;
    fn cudaFree(ptr: Handle) -> Status;
    fn cudaMemcpy(dst: Handle, src: *const c_void, bytes: usize, kind: c_int) -> Status;
    fn cudaStreamCreate(stream: *mut Handle) -> Status;
    fn cudaStreamDestroy(stream: Handle) -> Status;
    fn cudaStreamSynchronize(stream: Handle) -> Status;
    fn cudaEventCreate(event: *mut Handle) -> Status;
    fn cudaEventDestroy(event: Handle) -> Status;
    fn cudaEventRecord(event: Handle, stream: Handle) -> Status;
    fn cudaEventElapsedTime(time: *mut f32, start: Handle, end: Handle) -> Status;
    fn zf_launch(
        chip: c_int,
        input: *const u32,
        output: *mut u32,
        n: usize,
        width: usize,
        output_width: usize,
        stream: Handle,
    ) -> Status;
}

fn check(code: Status) -> Result<(), String> {
    if code == 0 {
        return Ok(());
    }
    // CUDA owns the static description. Unknown codes can return a null pointer.
    let msg = unsafe { cudaGetErrorString(code) };
    let text = if msg.is_null() {
        "unknown error".into()
    } else {
        unsafe { CStr::from_ptr(msg) }.to_string_lossy()
    };
    Err(format!("CUDA {code}: {text}"))
}

struct Resource(NonNull<c_void>, unsafe extern "C" fn(Handle) -> Status);

impl Resource {
    fn new(
        make: impl FnOnce(*mut Handle) -> Status,
        destroy: unsafe extern "C" fn(Handle) -> Status,
    ) -> Result<Self, String> {
        let mut raw = null_mut();
        check(make(&mut raw))?;
        Ok(Self(
            NonNull::new(raw).ok_or("CUDA returned null")?,
            destroy,
        ))
    }
    fn buffer(words: usize) -> Result<Self, String> {
        let bytes = words.checked_mul(4).ok_or("device allocation overflows")?;
        Self::new(|p| unsafe { cudaMalloc(p, bytes) }, cudaFree)
    }
    fn ptr(&self) -> Handle {
        self.0.as_ptr()
    }
}
impl Drop for Resource {
    fn drop(&mut self) {
        unsafe {
            (self.1)(self.ptr());
        }
    }
}

#[derive(Default, Debug)]
pub struct Times {
    pub upload_ms: f64,
    pub kernel_ms: f64,
    pub download_ms: f64,
}

pub struct Device {
    ordinal: i32,
    stream: Resource,
    start: Resource,
    stop: Resource,
    buffers: Option<(Resource, Resource, usize, usize)>,
}

impl Device {
    pub fn new(ordinal: i32) -> Result<Self, String> {
        check(unsafe { cudaSetDevice(ordinal) })?;
        Ok(Self {
            ordinal,
            stream: Resource::new(|p| unsafe { cudaStreamCreate(p) }, cudaStreamDestroy)?,
            start: Resource::new(|p| unsafe { cudaEventCreate(p) }, cudaEventDestroy)?,
            stop: Resource::new(|p| unsafe { cudaEventCreate(p) }, cudaEventDestroy)?,
            buffers: None,
        })
    }

    /// All host transfers are blocking. Only owned device buffers enter the stream.
    /// Cap each launch at 8192 rows and wait for completion before reading any outputs.
    pub fn evaluate(&mut self, chip: Chip, rows: &[u32]) -> Result<(Vec<u32>, Times), String> {
        let mut output = Vec::new();
        let (_, times) = self.evaluate_reusing(chip, rows, &mut output)?;
        Ok((output, times))
    }

    /// Retain host pages at the high-water mark. Only the checked prefix
    /// returned here belongs to this request, even after switching chips.
    pub fn evaluate_reusing<'a>(
        &mut self,
        chip: Chip,
        rows: &[u32],
        storage: &'a mut Vec<u32>,
    ) -> Result<(&'a [u32], Times), String> {
        let size = air::validate(chip, rows)?;
        let mut times = Times::default();
        if size == 0 {
            return Ok((&[], times));
        }
        check(unsafe { cudaSetDevice(self.ordinal) })?;
        let layout = chip.layout();
        let tile = (rows.len() / layout.width).min(8192);
        let (w, z) = (tile * layout.width, tile * layout.output_width);
        if !matches!(&self.buffers, Some((_,_,a,b)) if *a>=w && *b>=z) {
            self.buffers = Some((Resource::buffer(w)?, Resource::buffer(z)?, w, z));
        }
        let (src, dst, _, _) = self.buffers.as_ref().unwrap();
        if storage.len() < size {
            storage.resize(size, 0);
        }
        let values = &mut storage[..size];
        for (input, output) in rows.chunks(w).zip(values.chunks_mut(z)) {
            let n = input.len() / layout.width;
            let t = Instant::now();
            // SAFETY: validate checked exact whole rows and the flat output length.
            // Each allocation covers a full tile. cudaMemcpy completes while the host
            // slices are live. The kernel writes a disjoint span per row on this stream.
            unsafe {
                check(cudaMemcpy(
                    src.ptr(),
                    input.as_ptr().cast(),
                    std::mem::size_of_val(input),
                    1,
                ))?;
                times.upload_ms += t.elapsed().as_secs_f64() * 1e3;
                check(cudaEventRecord(self.start.ptr(), self.stream.ptr()))?;
                check(zf_launch(
                    chip as i32,
                    src.ptr().cast(),
                    dst.ptr().cast(),
                    n,
                    layout.width,
                    layout.output_width,
                    self.stream.ptr(),
                ))?;
                check(cudaEventRecord(self.stop.ptr(), self.stream.ptr()))?;
                check(cudaStreamSynchronize(self.stream.ptr()))?;
                let mut ms = 0f32;
                check(cudaEventElapsedTime(
                    &mut ms,
                    self.start.ptr(),
                    self.stop.ptr(),
                ))?;
                times.kernel_ms += ms as f64;
                let download = Instant::now();
                check(cudaMemcpy(
                    output.as_mut_ptr().cast(),
                    dst.ptr(),
                    std::mem::size_of_val(output),
                    2,
                ))?;
                times.download_ms += download.elapsed().as_secs_f64() * 1e3;
            }
        }
        Ok((values, times))
    }
}
impl Drop for Device {
    fn drop(&mut self) {
        unsafe {
            cudaSetDevice(self.ordinal);
            cudaStreamSynchronize(self.stream.ptr());
        }
    }
}
