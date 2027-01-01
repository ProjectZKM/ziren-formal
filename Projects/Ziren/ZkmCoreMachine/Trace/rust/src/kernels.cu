#include <cuda_runtime.h>
#include "air.cuh"

// Each instantiation specializes one complete row evaluator.
template <auto evaluate>
__global__ void run_rows(const uint32_t *rows, uint32_t *output, size_t n,
                         size_t input_width, size_t output_width) {
    size_t i = blockIdx.x * (size_t)blockDim.x + threadIdx.x;
    if (i < n) evaluate(rows + i * input_width, output + i * output_width);
}

extern "C" int zf_launch(int chip, const uint32_t* rows, uint32_t* output,
                         size_t n, size_t input_width, size_t output_width, cudaStream_t stream) {
    constexpr unsigned threads = 128;
    unsigned blocks = (n + threads - 1) / threads;
    // Discriminants from air::Chip. Reject unknown chips before launch.
    switch (chip) {
    case 0:
        run_rows<sha_extend><<<blocks, threads, 0, stream>>>(rows, output, n, input_width, output_width);
        break;
    case 1:
        run_rows<sha_compress><<<blocks, threads, 0, stream>>>(rows, output, n, input_width, output_width);
        break;
    case 2:
        run_rows<jump><<<blocks, threads, 0, stream>>>(rows, output, n, input_width, output_width);
        break;
    case 3:
        run_rows<memory_bump><<<blocks, threads, 0, stream>>>(rows, output, n, input_width, output_width);
        break;
    case 4:
        run_rows<lookup><<<blocks, threads, 0, stream>>>(rows, output, n, input_width, output_width);
        break;
    default:
        return cudaErrorInvalidValue;
    }
    return cudaGetLastError();
}
