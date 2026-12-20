// Optional exact center-residual computation. Each panel represents complex
// int64 entries by signed digits. Integer GEMMs compute digit dot
// products. Reassemble each complex entry in int128 before taking absolute values.
#include <cstdint>
#include <cstdio>
#include <cublas_v2.h>
#include <cuda_runtime.h>

namespace {
using I = std::int64_t;
using Z = __int128;
using Digit = signed char;
constexpr int Block = 1024, Threads = 256;
constexpr int MaxN = 3306;
constexpr int LeftBits = 6, RightBits = 5;
constexpr int A = (36+LeftBits-1)/LeftBits, B = (55+RightBits-1)/RightBits;
// Keep all integer dot products exactly representable even if a cuBLAS
// implementation converts the final int32 accumulator to float and back.
static_assert(2LL*MaxN*((1<<LeftBits)-1)*((1<<RightBits)-1) < (1LL<<24),
              "digit product bound");

// No call is made unless |re|+|im| <= 2^35 on the left and <2^55 on
// the right. Every partial sum is bounded by the unsigned digit expansion.
// With n<=3306, n*(n*2^90 + 2^70) < 2^114 bounds each row.
template<bool right>
__global__ void digits(const I *panel, Digit *out, int k, int width, int rows) {
    const int pos = int(blockIdx.x)*blockDim.x+threadIdx.x;
    if (pos >= width*rows) return;
    const int row = pos/width, t = pos%width;
    const I x = t < k ? panel[row*k+t] : 0;
    const I mag = x < 0 ? -x : x;
    const int stride = width*rows;
    constexpr int bits = right ? RightBits : LeftBits;
    #pragma unroll
    for (int j=0; j<(right ? B : A); ++j) {
        const int u = int((mag >> (bits*j)) & ((1<<bits)-1));
        const int v = x < 0 ? -u : u;
        if (right) {
            // Dot (a,b) with (c,-d) and (d,c) for (a+ib)(c+id).
            out[j*stride+pos] = Digit((t & 1) ? -v : v);
            out[(B+j)*stride+(pos^1)] = Digit(v);
        } else {
            out[j*stride+pos] = Digit(v);
        }
    }
}

__global__ void combine(Z *out, const int *part, int size, int shift) {
    const int i = int(blockIdx.x)*blockDim.x+threadIdx.x;
    if (i < size) out[i] += Z(part[i])*(Z(1)<<shift);
}

__global__ void accumulate(Z *sums, const Z *out, int i0, int j0, int cols, bool real) {
    const int i = int(blockIdx.x), t = threadIdx.x;
    __shared__ Z partial[Threads];
    Z z = 0;
    for (int j=t; j<cols; j+=Threads) {
        Z x = out[i*cols+j];
        if (real && i0+i == j0+j) x -= Z(1)<<70;
        z += x < 0 ? -x : x;
    }
    partial[t] = z;
    __syncthreads();
    for (int a=Threads/2; a>0; a/=2) {
        if (t<a) partial[t] += partial[t+a];
        __syncthreads();
    }
    if (t == 0) sums[i0+i] += partial[0];
}

struct Handle {
    cublasHandle_t h = nullptr;
    ~Handle() { if (h) cublasDestroy(h); }
};
template<class T> struct Buffer {
    T *p = nullptr;
    cudaError_t alloc(size_t size) { return cudaMalloc(&p, size*sizeof(T)); }
    ~Buffer() { if (p) cudaFree(p); }
};

#define CUDA(x) do { auto err = (x); if (err != cudaSuccess) { \
    fprintf(stderr, "CUDA line %d: %s\n", __LINE__, cudaGetErrorString(err)); return 0; } } while (0)
#define BLAS(x) do { auto err = (x); if (err != CUBLAS_STATUS_SUCCESS) { \
    fprintf(stderr, "cuBLAS line %d: %d\n", __LINE__, int(err)); return 0; } } while (0)
int blocks(int n) { return (n+Threads-1)/Threads; }
}  // namespace

extern "C" int cuda_sums(int n, const I *mat, const I *bt, Z *result) {
    if (n <= 0 || n > MaxN) return 0;
    Handle handle;
    BLAS(cublasCreate(&handle.h));
    const int k = 2*n, width = (k+31)/32*32;
    const int block = n < Block ? n : Block;
    Buffer<I> panel;
    Buffer<Digit> left, right;
    Buffer<Z> out, sums;
    Buffer<int> part;
    CUDA(panel.alloc(block*k));
    CUDA(left.alloc(A*block*width));
    CUDA(right.alloc(2*B*block*width));
    CUDA(part.alloc(block*block));
    CUDA(out.alloc(block*block));
    CUDA(sums.alloc(n));
    CUDA(cudaMemset(sums.p, 0, n*sizeof(Z)));
    for (int j0=0; j0<n; j0+=block) {
        const int w = n-j0 < block ? n-j0 : block;
        CUDA(cudaMemcpy(panel.p, bt+size_t(j0)*k, w*k*sizeof(I), cudaMemcpyHostToDevice));
        digits<true><<<blocks(w*width), Threads>>>(panel.p, right.p, k, width, w);
        CUDA(cudaGetLastError());
        for (int i0=0; i0<n; i0+=block) {
            const int h = n-i0 < block ? n-i0 : block;
            CUDA(cudaMemcpy(panel.p, mat+size_t(i0)*k, h*k*sizeof(I), cudaMemcpyHostToDevice));
            digits<false><<<blocks(h*width), Threads>>>(panel.p, left.p, k, width, h);
            CUDA(cudaGetLastError());
            for (int c=0; c<2; ++c) {
                CUDA(cudaMemset(out.p, 0, h*w*sizeof(Z)));
                const int one=1, zero=0;
                for (int a=0; a<A; ++a) for (int b=0; b<B; ++b) {
                    BLAS(cublasGemmEx(handle.h, CUBLAS_OP_T, CUBLAS_OP_N,
                        w, h, width, &one,
                        right.p+(c*B+b)*w*width, CUDA_R_8I, width,
                        left.p+a*h*width, CUDA_R_8I, width, &zero,
                        part.p, CUDA_R_32I, w, CUBLAS_COMPUTE_32I, CUBLAS_GEMM_DEFAULT));
                    combine<<<blocks(h*w),Threads>>>(out.p, part.p, h*w, LeftBits*a+RightBits*b);
                    CUDA(cudaGetLastError());
                }
                accumulate<<<h,Threads>>>(sums.p, out.p, i0, j0, w, c==0);
                CUDA(cudaGetLastError());
            }
        }
    }
    CUDA(cudaMemcpy(result, sums.p, n*sizeof(Z), cudaMemcpyDeviceToHost));
    return 1;
}
