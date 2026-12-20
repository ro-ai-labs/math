// Exact fixed-point enclosures for the logarithmic Jacobian and its right inverse.
// The only floating-point step (outside this file) proposes an integer matrix.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using I = std::int64_t;
using Z = __int128;
constexpr Z pow2(int k) { return Z(1) << k; }
constexpr Z U = pow2(56), V = pow2(40), D = pow2(35);
constexpr int q = 19, r = 6;
static Z mag(Z a) { return a < 0 ? -a : a; }
static Z up(Z a, Z b) { return (a+b-1)/b; }
#define check(cond) demand((cond), __LINE__)
static void demand(bool ok, int line) {
    if (!ok) {
        std::cerr << "invalid matrix or arithmetic bound on line " << line << "\n";
        std::abort();
    }
}

// (x + iy)/V with l1 radius e/V. Each input a has l1 error at most 2/U.
struct Ball {
    Z x = 0, y = 0, e = 0;

    void multiply(const I *a) {
        const Z b = a[0], c = a[1];
        const Z z = mag(x)+mag(y), h = mag(b)+mag(c);
        check(z+e < pow2(64) && h+2 < pow2(62));
        const Z u = (x*b-y*c)/U, v = (x*c+y*b)/U;
        e = 2+up(e*(h+2)+2*z, U);
        x = u;
        y = v;
    }

    void add(const Ball& a, int sign) {
        x += sign*a.x;
        y += sign*a.y;
        e += a.e;
    }
};

// pattern[i] consists of six positive labels and six negative labels.
// coeff[d,t,k] contains U times the real and imaginary parts of R(k,t)
// or of its reciprocal for d = 0,1. id[t,k] encodes a signed column.
// For each monomial its derivative in logarithmic coordinates is obtained
// by multiplying its value by the signed exponent, with repetitions.
extern "C" I build(int n, const I *pattern, const I *coeff, const I *id, I *mat) {
    check(n > 0 && n <= 3306);
    I error = 0;
    #pragma omp parallel for schedule(static) reduction(max:error)
    for (int i=0; i<n; ++i) {
        std::vector<Ball> row(n);
        for (int j=0; j<2; ++j) {
            for (int k=0; k<n; ++k) {
                Ball z{V,0,0};
                int cols[2*r];
                for (int l=0; l<2*r; ++l) {
                    const I m = pattern[2*r*i+l];
                    check(m >= 0 && m < q);
                    const int t = (m+j)%q;
                    const int d = l/r;
                    z.multiply(coeff+2*((d*q+t)*n+k));
                    const I c = id[t*n+k];
                    check(c >= -n && c <= n);
                    cols[l] = d ? -c : c;
                }
                for (int c : cols) {
                    if (c) row[std::abs(c)-1].add(z,(j ? 1 : -1)*(c > 0 ? 1 : -1));
                }
            }
        }
        // Scale the whole row by V/(s*D). Each center is now stored
        // with denominator D, and each truncation costs at most 2/D.
        Z s = 1;
        for (const Ball& a : row) {
            while (mag(a.x)+mag(a.y) > s*D) s *= 2;
        }
        Z err = 0;
        for (int k=0; k<n; ++k) {
            const Ball& a = row[k];
            mat[2*(n*i+k)] = I(a.x/s);
            mat[2*(n*i+k)+1] = I(a.y/s);
            err += 2+up(a.e,s);
        }
        check(err < D);
        if (error < err) error = I(err);
    }
    return error;
}

#ifdef CUDA_RESIDUAL
extern "C" int cuda_sums(int n, const I *mat, const I *bt, Z *result);
#endif

// Bound ||I-JB||_infinity by the maximum l1 row sum of the exact
// center residual plus the error bound multiplied by ||B||_infinity.
// Both input matrices have denominator D and B is supplied transposed.
extern "C" int verify(int n, const I *mat, const I *bt, I error, I *report) {
    check(n > 0 && n <= 3306 && error >= 0 && error < D);
    Z norm = 0;
    for (int i=0; i<n; ++i) {
        Z tot = 0;
        for (int k=0; k<n; ++k) {
            const int a = 2*(n*k+i);
            check(mag(mat[a])+mag(mat[a+1]) <= D);
            const Z t = mag(bt[a])+mag(bt[a+1]);
            check(t < pow2(55));
            tot += t;
        }
        if (norm < tot) norm = tot;
    }
    // With these bounds all products, dot products and row sums
    // are below 2^116 in absolute value.
    std::vector<Z> sums(n);
#if !defined(CUDA_RESIDUAL) || defined(COMPARE_CUDA)
    #pragma omp parallel for schedule(static)
    for (int i=0; i<n; ++i) {
        const I *a = mat+2*n*i;
        Z total = 0;
        for (int j=0; j<n; ++j) {
            const I *b = bt+2*n*j;
            Z x = (i == j ? -D*D : 0), y = 0;
            for (int k=0; k<2*n; k+=2) {
                x += Z(a[k])*b[k]-Z(a[k+1])*b[k+1];
                y += Z(a[k])*b[k+1]+Z(a[k+1])*b[k];
            }
            total += mag(x)+mag(y);
        }
        sums[i] = total;
    }
#endif
#ifdef CUDA_RESIDUAL
    std::vector<Z> gpu(n);
    if (!cuda_sums(n, mat, bt, gpu.data())) return 0;
#ifdef COMPARE_CUDA
    check(sums == gpu);
#endif
    sums.swap(gpu);
#endif
    Z residual = 0;
    for (Z z : sums) if (residual < z) residual = z;
    Z bound = residual+norm*error;
    if (bound >= D*D) return 0;
    report[0] = I(up(norm,D));
    report[1] = I(up(residual,D));
    report[2] = I(up(bound,D));
    return 1;
}
