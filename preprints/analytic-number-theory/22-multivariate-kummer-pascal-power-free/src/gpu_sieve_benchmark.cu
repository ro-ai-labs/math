#include <cuda_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <cmath>

#define CHECK_CUDA(call) do { \
    cudaError_t err = (call); \
    if (err != cudaSuccess) { \
        fprintf(stderr, "CUDA error at %s:%d: %s\n", __FILE__, __LINE__, cudaGetErrorString(err)); \
        exit(1); \
    } \
} while (0)

typedef __int128 i128;
typedef unsigned __int128 u128;

__device__ __forceinline__ u128 u128_abs(i128 x) {
    return x < 0 ? (u128)(-x) : (u128)x;
}

__device__ u128 dev_gcd_u128(u128 a, u128 b) {
    while (b != 0) {
        u128 r = a % b;
        a = b;
        b = r;
    }
    return a;
}

__device__ u128 dev_mulmod(u128 a, u128 b, u128 m) {
    a %= m;
    b %= m;
    if ((m >> 64) == 0) {
        return (a * b) % m;
    }
    // 16-bit limb reduction: 128 - 16 = 112 bits safe against u128 overflow
    // if m < 2^110, ((a * limb) < 2^126) holds without overflow!
    if ((m >> 110) == 0) {
        u128 res = 0;
        while (b > 0) {
            u128 chunk = b & 0xFFFFULL;
            res = (res + a * chunk) % m;
            b >>= 16;
            if (b > 0) a = (a << 16) % m;
        }
        return res;
    }
    u128 res = 0;
    while (b > 0) {
        if (b & 1) {
            res += a;
            if (res >= m) res -= m;
        }
        a <<= 1;
        if (a >= m) a -= m;
        b >>= 1;
    }
    return res;
}

__device__ u128 dev_powmod(u128 a, u128 e, u128 m) {
    u128 res = 1 % m;
    a %= m;
    while (e > 0) {
        if (e & 1) res = dev_mulmod(res, a, m);
        a = dev_mulmod(a, a, m);
        e >>= 1;
    }
    return res;
}

__device__ bool dev_is_prime_u128(u128 n) {
    if (n < 2) return false;
    if (n == 2 || n == 3 || n == 5 || n == 7) return true;
    if ((n & 1) == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0) return false;
    if (n < 121) return true;
    u128 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    const uint64_t bases[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (int i = 0; i < 12; ++i) {
        u128 a = bases[i];
        if (a >= n) continue;
        u128 x = dev_powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = dev_mulmod(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

// Integer cube root of u128
__device__ uint64_t dev_icbrt(u128 n) {
    if (n == 0) return 0;
    u128 lo = 1, hi = (u128)1 << 42;
    while (lo <= hi) {
        u128 mid = (lo + hi) >> 1;
        u128 m3 = mid * mid * mid;
        if (m3 == n) return (uint64_t)mid;
        if (m3 < n) lo = mid + 1;
        else hi = mid - 1;
    }
    return (uint64_t)hi;
}

__device__ uint64_t dev_isqrt_u128(u128 n) {
    if (n == 0) return 0;
    u128 x = n, y = (x + 1) >> 1;
    while (y < x) {
        x = y;
        y = (x + n / x) >> 1;
    }
    return (uint64_t)x;
}

// Exact 8-term resultant N_{K/Q}(x0 + x1*theta + x2*theta^2) for theta^11 + 2 = 0:
// N = x0^11 + 22*x0^5*x1*x2^5 - 110*x0^4*x1^3*x2^4 + 154*x0^3*x1^5*x2^3
//     - 88*x0^2*x1^7*x2^2 + 22*x0*x1^9*x2 - 2*x1^11 + 4*x2^11
// Every intermediate term is <= 154 * W^11 < 2^81 at W=100 (zero i128 overflow up to W <= 2000).
__device__ u128 norm_d11_exact(int x0, int x1, int x2) {
    i128 X0 = (i128)x0, X1 = (i128)x1, X2 = (i128)x2;
    i128 p0[12], p1[12], p2[12];
    p0[0] = 1; p1[0] = 1; p2[0] = 1;
    for (int i = 1; i <= 11; ++i) {
        p0[i] = p0[i - 1] * X0;
        p1[i] = p1[i - 1] * X1;
        p2[i] = p2[i - 1] * X2;
    }
    i128 val = p0[11]
        + (i128)22  * p0[5] * p1[1] * p2[5]
        - (i128)110 * p0[4] * p1[3] * p2[4]
        + (i128)154 * p0[3] * p1[5] * p2[3]
        - (i128)88  * p0[2] * p1[7] * p2[2]
        + (i128)22  * p0[1] * p1[9] * p2[1]
        - (i128)2   * p1[11]
        + (i128)4   * p2[11];
    return u128_abs(val);
}

// Check if remaining cofactor C > 1 (after dividing out all primes <= P_CUT) has a k-th power prime divisor.
// For k = 3 and P_CUT = 2000, any q^3 | C has q > 2000 => if C < 2001^3 = 8.012e9, C is guaranteed cubefree!
// For C >= 8.012e9, if C is prime or C = p*q (or p^2), wait: check icbrt and isqrt and Pollard rho!
__device__ u128 pollard_rho(u128 n) {
    if ((n & 1) == 0) return 2;
    for (u128 c = 1; c <= 16; ++c) {
        u128 y = 2, r = 1, q = 1, g = 1;
        u128 x = y, ys = y;
        while (g == 1) {
            x = y;
            for (u128 i = 0; i < r; ++i) {
                y = (dev_mulmod(y, y, n) + c) % n;
            }
            u128 k = 0;
            while (k < r && g == 1) {
                ys = y;
                u128 lim = (r - k < 128) ? (r - k) : 128;
                for (u128 i = 0; i < lim; ++i) {
                    y = (dev_mulmod(y, y, n) + c) % n;
                    u128 diff = (x > y) ? (x - y) : (y - x);
                    q = dev_mulmod(q, diff, n);
                }
                g = dev_gcd_u128(q, n);
                k += 128;
            }
            r <<= 1;
            if (r > (1ULL << 20)) break;
        }
        if (g == n) {
            do {
                ys = (dev_mulmod(ys, ys, n) + c) % n;
                u128 diff = (x > ys) ? (x - ys) : (ys - x);
                g = dev_gcd_u128(diff, n);
            } while (g == 1);
        }
        if (g > 1 && g < n) return g;
    }
    return 0;
}

__device__ uint64_t dev_tonelli(uint64_t n, uint64_t p) {
    n %= p;
    if (n == 0) return 0;
    if (p == 2) return n;
    if (dev_powmod(n, (p - 1) / 2, p) != 1) return p; // sentinel: non-residue
    if ((p & 3ULL) == 3ULL) return (uint64_t)dev_powmod(n, (p + 1) / 4, p);
    uint64_t q = p - 1;
    int s = 0;
    while ((q & 1ULL) == 0) { q >>= 1; s++; }
    uint64_t z = 2;
    while (dev_powmod(z, (p - 1) / 2, p) != p - 1) z++;
    uint64_t m = s;
    uint64_t c = (uint64_t)dev_powmod(z, q, p);
    uint64_t t = (uint64_t)dev_powmod(n, q, p);
    uint64_t r = (uint64_t)dev_powmod(n, (q + 1) / 2, p);
    while (t != 1) {
        int i = 1;
        uint64_t tt = (uint64_t)dev_mulmod(t, t, p);
        while (i < (int)m && tt != 1) {
            tt = (uint64_t)dev_mulmod(tt, tt, p);
            i++;
        }
        if (i >= (int)m) return p;
        uint64_t b = (uint64_t)dev_powmod(c, 1ULL << (m - i - 1), p);
        m = (uint64_t)i;
        c = (uint64_t)dev_mulmod(b, b, p);
        t = (uint64_t)dev_mulmod(t, c, p);
        r = (uint64_t)dev_mulmod(r, b, p);
    }
    return r;
}

__device__ bool deg1_root_divides_pk(uint64_t p, int need, uint64_t r0, int64_t px0, int64_t px1, int64_t px2) {
    if ((dev_powmod(r0, 11, p) + 2) % p != 0) return false;
    u128 modpk = 1;
    for (int t = 0; t < need; ++t) modpk *= p;
    u128 rl = r0, cm = p;
    while (cm < modpk) {
        u128 nm = cm * cm;
        if (nm > modpk) nm = modpk;
        u128 val = (dev_powmod(rl, 11, nm) + 2) % nm;
        u128 der = (11 * dev_powmod(rl, 10, nm)) % nm;
        i128 a = (i128)der, m = (i128)nm, u = 1, v = 0;
        while (m) { i128 q = a / m; i128 t = a - q * m; a = m; m = t; t = u - q * v; u = v; v = t; }
        u = (u % (i128)nm + (i128)nm) % (i128)nm;
        rl = ((i128)rl - (i128)dev_mulmod(val, (u128)u, nm)) % (i128)nm;
        if ((i128)rl < 0) rl += nm;
        cm = nm;
    }
    u128 r2 = dev_mulmod(rl, rl, modpk);
    i128 ev = ((i128)px0 + (i128)px1 * (i128)rl + (i128)px2 * (i128)r2) % (i128)modpk;
    if (ev < 0) ev += modpk;
    return ev == 0;
}

__global__ void kernel_ternary_d11(
    int W, const int* d_primes, int n_primes,
    unsigned long long* d_counts // [0]=nonzero, [1]=ideal3, [2]=norm3, [3]=norm5
) {
    long long side = 2LL * W + 1LL;
    long long total = side * side * side;
    long long tid = (long long)blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= total) return;

    int x2 = (int)(tid % side) - W;
    long long t1 = tid / side;
    int x1 = (int)(t1 % side) - W;
    int x0 = (int)(t1 / side) - W;
    if (x0 == 0 && x1 == 0 && x2 == 0) return;

    u128 N = norm_d11_exact(x0, x1, x2);
    if (N == 0) return;

    atomicAdd(&d_counts[0], 1ULL);

    u128 C = N;
    bool n3 = true, n5 = true, id3 = true;

    for (int ip = 0; ip < n_primes; ++ip) {
        int p = d_primes[ip];
        if ((u128)p * p > C) break;
        if (C % p == 0) {
            int vp = 0;
            while (C % p == 0) { C /= p; vp++; }
            if (vp >= 3) {
                n3 = false;
                if (vp >= 5) n5 = false;
                if (id3) {
                    if (p == 2) {
                        int best = 9999;
                        int xs[3] = {x0, x1, x2};
                        for (int j = 0; j < 3; ++j) if (xs[j] != 0) {
                            int v = 0, z = xs[j] < 0 ? -xs[j] : xs[j];
                            while ((z & 1) == 0) { z >>= 1; v++; }
                            if (11 * v + j < best) best = 11 * v + j;
                        }
                        if (best >= 3) id3 = false;
                    } else if (p == 11) {
                        int a0 = x0 - 2 * x1 + 4 * x2, a1 = x1 - 4 * x2, a2 = x2;
                        int as[3] = {a0, a1, a2};
                        int best = 9999;
                        for (int j = 0; j < 3; ++j) if (as[j] != 0) {
                            int v = 0, z = as[j] < 0 ? -as[j] : as[j];
                            while (z % 11 == 0) { z /= 11; v++; }
                            if (11 * v + j < best) best = 11 * v + j;
                        }
                        if (best >= 3) id3 = false;
                    } else {
                        int g = abs(x0);
                        int b = abs(x1);
                        while (b) { int r = g % b; g = b; b = r; }
                        b = abs(x2);
                        while (b) { int r = g % b; g = b; b = r; }
                        int cg = 0, pw = 1;
                        while (g % p == 0) { g /= p; cg++; pw *= p; }
                        if (cg >= 3) {
                            id3 = false;
                        } else {
                            int need = 3 - cg;
                            int64_t modpk = 1;
                            for (int t = 0; t < need; ++t) modpk *= p;
                            int64_t px0 = x0 / pw, px1 = x1 / pw, px2 = x2 / pw;
                            // Check deg 1 roots mod p^need:
                            for (int r0 = 0; r0 < p; ++r0) {
                                u128 pv = dev_powmod(r0, 11, p);
                                if ((pv + 2) % p == 0 && (((px0 + px1 * r0 + px2 * r0 * r0) % p + p) % p) == 0) {
                                    int64_t rl = r0, cm = p;
                                    while (cm < modpk) {
                                        int64_t nm = ((u128)cm * (u128)cm > (u128)modpk) ? modpk : (cm * cm);
                                        u128 val = (dev_powmod(rl, 11, nm) + 2) % nm;
                                        u128 der = (11 * dev_powmod(rl, 10, nm)) % nm;
                                        int64_t a = (int64_t)der, m = nm, u = 1, v = 0;
                                        while (m) { int64_t q = a / m; int64_t t = a - q * m; a = m; m = t; t = u - q * v; u = v; v = t; }
                                        u = (u % nm + nm) % nm;
                                        rl = ((int64_t)rl - (int64_t)((val * (u128)u) % nm)) % nm;
                                        if (rl < 0) rl += nm;
                                        cm = nm;
                                    }
                                    u128 rl2 = dev_mulmod((u128)rl, (u128)rl, (u128)modpk);
                                    i128 ev128 = ((i128)px0 + (i128)px1 * (i128)rl + (i128)px2 * (i128)rl2) % (i128)modpk;
                                    if (ev128 < 0) ev128 += (i128)modpk;
                                    if (ev128 == 0) { id3 = false; break; }
                                }
                            }
                            if (id3 && 2 * need <= vp && (px2 % p) != 0) {
                                // Check irreducible quadratic prime ideal P | p (deg 2)
                                int64_t a = ((px2 % modpk) + modpk) % modpk, m = modpk, u = 1, v = 0;
                                while (m) { int64_t q = a / m; int64_t t = a - q * m; a = m; m = t; t = u - q * v; u = v; v = t; }
                                u = (u % modpk + modpk) % modpk;
                                int64_t B1 = ((px1 % modpk) * u) % modpk; if (B1 < 0) B1 += modpk;
                                int64_t B0 = ((px0 % modpk) * u) % modpk; if (B0 < 0) B0 += modpk;
                                u128 ra = 0, rc = 1, ba = 1, bc = 0;
                                int e = 11;
                                while (e > 0) {
                                    if (e & 1) {
                                        u128 t2 = dev_mulmod(ra, ba, modpk);
                                        u128 na = (dev_mulmod(ra, bc, modpk) + dev_mulmod(rc, ba, modpk) + (u128)(modpk - B1) * t2 % modpk) % modpk;
                                        u128 nc = (dev_mulmod(rc, bc, modpk) + (u128)(modpk - B0) * t2 % modpk) % modpk;
                                        ra = na; rc = nc;
                                    }
                                    e >>= 1;
                                    if (e) {
                                        u128 t2 = dev_mulmod(ba, ba, modpk);
                                        u128 na = (2 * dev_mulmod(ba, bc, modpk) + (u128)(modpk - B1) * t2 % modpk) % modpk;
                                        u128 nc = (dev_mulmod(bc, bc, modpk) + (u128)(modpk - B0) * t2 % modpk) % modpk;
                                        ba = na; bc = nc;
                                    }
                                }
                                if (ra == 0 && (rc + 2) % modpk == 0) id3 = false;
                            }
                        }
                    }
                }
            }
        }
    }
    int p_cut = d_primes[n_primes - 1];
    u128 thresh3 = (u128)(p_cut + 1) * (p_cut + 1) * (p_cut + 1);
    if (C >= thresh3 && (n3 || n5 || id3)) {
        u128 cc = C;
        while (cc >= thresh3) {
            if (dev_is_prime_u128(cc)) break;
            uint64_t cb = dev_icbrt(cc);
            u128 g = 0;
            if ((u128)cb * cb * cb == cc && dev_is_prime_u128(cb)) {
                g = cb;
            } else {
                g = pollard_rho(cc);
                if (g == 0) break;
                while (!dev_is_prime_u128(g)) {
                    u128 g2 = pollard_rho(g);
                    if (g2 == 0) break;
                    g = g2;
                }
            }
            int cnt = 0;
            while (cc % g == 0) { cc /= g; cnt++; }
            if (cnt >= 3) {
                n3 = false;
                if (cnt >= 5) n5 = false;
                if (id3 && g <= 1000000000ULL) {
                    uint64_t p = (uint64_t)g;
                    // Since gcd(x0,x1,x2) <= W < p_cut < p, cg == 0 automatically.
                    if ((x2 % (int64_t)p) == 0) {
                        // Linear mod p: x1*T + x0 = 0 mod p (x1 != 0 mod p since p \nmid gcd)
                        uint64_t x1m = (uint64_t)((((int64_t)x1 % (int64_t)p) + (int64_t)p) % (int64_t)p);
                        uint64_t x0m = (uint64_t)((((int64_t)x0 % (int64_t)p) + (int64_t)p) % (int64_t)p);
                        if (x1m != 0) {
                            uint64_t inv1 = (uint64_t)dev_powmod(x1m, p - 2, p);
                            uint64_t r0 = (uint64_t)dev_mulmod((p - x0m) % p, inv1, p);
                            if (deg1_root_divides_pk(p, 3, r0, x0, x1, x2)) id3 = false;
                        }
                    } else {
                        u128 modpk = (u128)p * p * p;
                        u128 a = ((i128)x2 % (i128)modpk + (i128)modpk) % (i128)modpk;
                        i128 sa = a, sb = modpk, su = 1, sv = 0;
                        while (sb) { i128 q = sa / sb; i128 t = sa - q * sb; sa = sb; sb = t; t = su - q * sv; su = sv; sv = t; }
                        su = (su % (i128)modpk + (i128)modpk) % (i128)modpk;
                        u128 invp = (u128)su;
                        u128 B1 = dev_mulmod(((i128)x1 % (i128)modpk + (i128)modpk) % (i128)modpk, invp, modpk);
                        u128 B0 = dev_mulmod(((i128)x0 % (i128)modpk + (i128)modpk) % (i128)modpk, invp, modpk);
                        uint64_t b1p = (uint64_t)(B1 % p), b0p = (uint64_t)(B0 % p);
                        uint64_t disc = (uint64_t)(((i128)b1p * b1p - 4 * (i128)b0p) % (i128)p + (i128)p) % p;
                        uint64_t sqd = (disc == 0) ? 0 : dev_tonelli(disc, p);
                        if (sqd < p) {
                            // Splits over F_p into linear roots r1, r2: check both via Hensel!
                            uint64_t inv2 = (p + 1) / 2;
                            uint64_t r1 = (uint64_t)dev_mulmod((p - b1p + sqd) % p, inv2, p);
                            uint64_t r2 = (uint64_t)dev_mulmod((p - b1p + p - sqd) % p, inv2, p);
                            if (deg1_root_divides_pk(p, 3, r1, x0, x1, x2)) id3 = false;
                            if (id3 && r2 != r1 && deg1_root_divides_pk(p, 3, r2, x0, x1, x2)) id3 = false;
                        } else {
                            // Irreducible quadratic mod p: test exact divisibility of T^11 + 2 by (T^2 + B1*T + B0) mod p^3
                            u128 ra = 0, rc = 1, ba = 1, bc = 0;
                            int e = 11;
                            while (e > 0) {
                                if (e & 1) {
                                    u128 t2 = dev_mulmod(ra, ba, modpk);
                                    u128 na = (dev_mulmod(ra, bc, modpk) + dev_mulmod(rc, ba, modpk) + dev_mulmod(modpk - B1, t2, modpk)) % modpk;
                                    u128 nc = (dev_mulmod(rc, bc, modpk) + dev_mulmod(modpk - B0, t2, modpk)) % modpk;
                                    ra = na; rc = nc;
                                }
                                e >>= 1;
                                if (e) {
                                    u128 t2 = dev_mulmod(ba, ba, modpk);
                                    u128 na = (2 * dev_mulmod(ba, bc, modpk) + dev_mulmod(modpk - B1, t2, modpk)) % modpk;
                                    u128 nc = (dev_mulmod(bc, bc, modpk) + dev_mulmod(modpk - B0, t2, modpk)) % modpk;
                                    ba = na; bc = nc;
                                }
                            }
                            if (ra == 0 && (rc + 2) % modpk == 0) id3 = false;
                        }
                    }
                }
            }
        }
    }
    if (id3) atomicAdd(&d_counts[1], 1ULL);
    if (n3)  atomicAdd(&d_counts[2], 1ULL);
    if (n5)  atomicAdd(&d_counts[3], 1ULL);
}

int main() {
    std::vector<int> primes;
    std::vector<bool> is_p(12001, true);
    for (int i = 2; i <= 12000; ++i) if (is_p[i]) {
        primes.push_back(i);
        for (int j = i * i; j <= 12000; j += i) is_p[j] = false;
    }
    int* d_primes = nullptr;
    unsigned long long* d_counts = nullptr;
    CHECK_CUDA(cudaMalloc(&d_primes, primes.size() * sizeof(int)));
    CHECK_CUDA(cudaMemcpy(d_primes, primes.data(), primes.size() * sizeof(int), cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMalloc(&d_counts, 4 * sizeof(unsigned long long)));

    int Ws[] = {5, 25, 50, 100};
    for (int W : Ws) {
        CHECK_CUDA(cudaMemset(d_counts, 0, 4 * sizeof(unsigned long long)));
        long long side = 2LL * W + 1LL;
        long long total = side * side * side;
        int blocks = (int)((total + 255) / 256);
        cudaEvent_t st, en; cudaEventCreate(&st); cudaEventCreate(&en);
        cudaEventRecord(st);
        kernel_ternary_d11<<<blocks, 256>>>(W, d_primes, (int)primes.size(), d_counts);
        CHECK_CUDA(cudaDeviceSynchronize());
        cudaEventRecord(en); cudaEventSynchronize(en);
        float ms = 0.0f; cudaEventElapsedTime(&ms, st, en);
        unsigned long long h[4];
        CHECK_CUDA(cudaMemcpy(h, d_counts, 4 * sizeof(unsigned long long), cudaMemcpyDeviceToHost));
        printf("W=%3d (total=%9lld, %.1f ms): nz=%llu | ideal_3free=%llu (%.6f) | norm_3free=%llu (%.6f) | norm_5free=%llu (%.6f)\n",
               W, total, ms, h[0], h[1], (double)h[1]/h[0], h[2], (double)h[2]/h[0], h[3], (double)h[3]/h[0]);
    }
    cudaFree(d_counts); cudaFree(d_primes);
    return 0;
}
