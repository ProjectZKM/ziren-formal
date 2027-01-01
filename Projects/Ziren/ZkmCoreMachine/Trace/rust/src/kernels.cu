#include <cuda_runtime.h>
#include "air.cuh"

// All buffers contain canonical field elements in row-major order. The generated
// helpers use one common constraint and message order on CPU and device.
template <bool extend>
__global__ void run_rows(const uint32_t *rows, uint32_t *output, size_t n,
                         size_t input_width, size_t output_width) {
    size_t i = blockIdx.x * (size_t)blockDim.x + threadIdx.x;
    if (i >= n) return;
    if constexpr (extend)
        sha_extend(rows + i * input_width, output + i * output_width);
    else
        sha_compress(rows + i * input_width, output + i * output_width);
}

extern "C" int zf_launch(int extend, const uint32_t* rows, uint32_t* output,
                         size_t n, size_t input_width, size_t output_width, cudaStream_t stream) {
    constexpr unsigned threads = 128;
    unsigned blocks = (n + threads - 1) / threads;
    if (extend)
        run_rows<true><<<blocks, threads, 0, stream>>>(rows, output, n, input_width, output_width);
    else
        run_rows<false><<<blocks, threads, 0, stream>>>(rows, output, n, input_width, output_width);
    return cudaGetLastError();
}
