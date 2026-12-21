// Standalone RTX 4090 CUDA double-double (~31-digit) verifier for Paper 14
// Bergeron-Charollois-Garcia (BCG) complex elliptic gamma products across
// R in {1, 9, 27, 81} (degrees 6, 18, 54, 162; 3,149,280 factors at R = 81).
//
// Zero shared code with Python / FLINT:
//   - Exact base-10^9 BigInt decompression of (T_27, b_27), Pell identity check,
//     and 105-digit fixed-point target evaluation V_{n,j} = (T_m + b_m * d)/2.
//   - FMA-based IEEE double-double (dd) and complex double-double (cdd) arithmetic
//     on both CPU host and NVIDIA GPU device.
//
// Compile & run:
//   nvcc -O3 --fmad=false -arch=sm_89 src/cuda_bcg_verify.cu -o /tmp/cuda_bcg_verify && /tmp/cuda_bcg_verify
// (Also safe without --fmad=false because Dekker primitives use explicit _rn intrinsics on device.)

#include <cuda_runtime.h>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

#ifdef __CUDA_ARCH__
#define DD_FMA(a, b, c) __fma_rn((a), (b), (c))
#define DD_ADD(a, b) __dadd_rn((a), (b))
#define DD_SUB(a, b) __dadd_rn((a), -(b))
#define DD_MUL(a, b) __dmul_rn((a), (b))
#else
#define DD_FMA(a, b, c) std::fma((a), (b), (c))
#define DD_ADD(a, b) ((a) + (b))
#define DD_SUB(a, b) ((a) - (b))
#define DD_MUL(a, b) ((a) * (b))
#endif

// ---------------------------------------------------------------------------
// 1. IEEE-754 double-double (dd) & complex double-double (cdd)
// ---------------------------------------------------------------------------
struct dd {
    double hi, lo;
    __host__ __device__ dd() : hi(0.0), lo(0.0) {}
    __host__ __device__ dd(double h) : hi(h), lo(0.0) {}
    __host__ __device__ dd(double h, double l) : hi(h), lo(l) {}
};

__host__ __device__ inline dd quick_two_sum(double a, double b) {
    double s = DD_ADD(a, b);
    double e = DD_SUB(b, DD_SUB(s, a));
    return dd(s, e);
}

__host__ __device__ inline dd two_sum(double a, double b) {
    double s = DD_ADD(a, b);
    double v = DD_SUB(s, a);
    double e = DD_ADD(DD_SUB(a, DD_SUB(s, v)), DD_SUB(b, v));
    return dd(s, e);
}

__host__ __device__ inline dd two_prod(double a, double b) {
    double p = DD_MUL(a, b);
    double e = DD_FMA(a, b, -p);
    return dd(p, e);
}

__host__ __device__ inline dd dd_add(dd a, dd b) {
    dd s = two_sum(a.hi, b.hi);
    dd t = two_sum(a.lo, b.lo);
    s.lo = DD_ADD(s.lo, t.hi);
    s = quick_two_sum(s.hi, s.lo);
    s.lo = DD_ADD(s.lo, t.lo);
    return quick_two_sum(s.hi, s.lo);
}

__host__ __device__ inline dd dd_neg(dd a) { return dd(-a.hi, -a.lo); }
__host__ __device__ inline dd dd_sub(dd a, dd b) { return dd_add(a, dd_neg(b)); }

__host__ __device__ inline dd dd_mul(dd a, dd b) {
    dd p = two_prod(a.hi, b.hi);
    p.lo = DD_ADD(p.lo, DD_FMA(a.hi, b.lo, DD_MUL(a.lo, b.hi)));
    return quick_two_sum(p.hi, p.lo);
}

__host__ __device__ inline dd dd_div(dd a, dd b) {
    double q1 = a.hi / b.hi;
    dd r = dd_sub(a, dd_mul(dd(q1), b));
    double q2 = r.hi / b.hi;
    r = dd_sub(r, dd_mul(dd(q2), b));
    double q3 = r.hi / b.hi;
    dd out = quick_two_sum(q1, q2);
    return dd_add(out, dd(q3));
}

__host__ __device__ inline dd dd_abs(dd a) { return (a.hi < 0.0) ? dd_neg(a) : a; }

__host__ __device__ inline dd dd_sqrt(dd a) {
    if (a.hi <= 0.0) return dd(0.0);
    double x = 1.0 / sqrt(a.hi);
    double ax = a.hi * x;
    dd ax2 = dd_mul(dd(ax), dd(ax));
    dd dx = dd_sub(a, ax2);
    return dd_add(dd(ax), dd(dx.hi * (0.5 * x)));
}

// High-precision dd constants
__host__ __device__ inline dd dd_pi() {
    return dd(3.141592653589793116e+00, 1.224646799147353207e-16);
}
__host__ __device__ inline dd dd_two_pi() {
    return dd(6.283185307179586232e+00, 2.449293598294706414e-16);
}
__host__ __device__ inline dd dd_ln2() {
    return dd(6.931471805599452862e-01, 2.319046813846299558e-17);
}

__host__ __device__ inline dd dd_exp(dd x) {
    dd ln2 = dd_ln2();
    double kd = rint(x.hi / ln2.hi);
    int k = (int)kd;
    dd r = dd_sub(x, dd_mul(dd((double)k), ln2));
    // Halve 4 times so |r| <= 0.022
    r = dd_mul(r, dd(0.0625));
    dd sum(1.0), term(1.0);
    for (int n = 1; n <= 14; ++n) {
        term = dd_div(dd_mul(term, r), dd((double)n));
        sum = dd_add(sum, term);
    }
    for (int s = 0; s < 4; ++s) sum = dd_mul(sum, sum);
    double sc = ldexp(1.0, k);
    return dd(sum.hi * sc, sum.lo * sc);
}

__host__ __device__ inline dd dd_log(dd x) {
    int e = 0;
    double m_hi = frexp(x.hi, &e);
    double inv_p2 = ldexp(1.0, -e);
    dd m(x.hi * inv_p2, x.lo * inv_p2);
    // Keep m in [1/sqrt(2), sqrt(2)]
    if (m_hi < 0.7071067811865475) {
        m = dd(m.hi * 2.0, m.lo * 2.0);
        --e;
    }
    dd num = dd_sub(m, dd(1.0));
    dd den = dd_add(m, dd(1.0));
    dd y = dd_div(num, den);
    dd y2 = dd_mul(y, y);
    dd sum = y, yp = y;
    for (int k = 3; k <= 45; k += 2) {
        yp = dd_mul(yp, y2);
        sum = dd_add(sum, dd_div(yp, dd((double)k)));
    }
    sum = dd_mul(sum, dd(2.0));
    return dd_add(sum, dd_mul(dd((double)e), dd_ln2()));
}

__host__ __device__ inline void dd_sincos_pi(dd z, dd &s_out, dd &c_out) {
    // Compute sin(pi * z) and cos(pi * z) via quadrant reduction
    dd q = dd(rint(2.0 * z.hi));
    int qi = ((int)q.hi) & 3;
    dd r = dd_sub(z, dd_mul(q, dd(0.5)));
    dd x = dd_mul(r, dd_pi()); // |x| <= pi/4
    dd x2 = dd_mul(x, x);
    dd sv = x, cv = dd(1.0);
    dd st = x, ct = dd(1.0);
    for (int n = 1; n <= 12; ++n) {
        st = dd_neg(dd_div(dd_mul(st, x2), dd((double)((2 * n) * (2 * n + 1)))));
        ct = dd_neg(dd_div(dd_mul(ct, x2), dd((double)((2 * n - 1) * (2 * n)))));
        sv = dd_add(sv, st);
        cv = dd_add(cv, ct);
    }
    if (qi == 0) { s_out = sv; c_out = cv; }
    else if (qi == 1) { s_out = cv; c_out = dd_neg(sv); }
    else if (qi == 2) { s_out = dd_neg(sv); c_out = dd_neg(cv); }
    else { s_out = dd_neg(cv); c_out = sv; }
}

__host__ __device__ inline dd dd_atan(dd u) {
    bool neg = (u.hi < 0.0);
    if (neg) u = dd_neg(u);
    bool inv = (u.hi > 1.0);
    if (inv) u = dd_div(dd(1.0), u);
    for (int i = 0; i < 5; ++i) {
        u = dd_div(u, dd_add(dd(1.0), dd_sqrt(dd_add(dd(1.0), dd_mul(u, u)))));
    }
    dd u2 = dd_mul(u, u);
    dd sum = u, up = u;
    for (int k = 1; k <= 12; ++k) {
        up = dd_neg(dd_mul(up, u2));
        sum = dd_add(sum, dd_div(up, dd((double)(2 * k + 1))));
    }
    dd res = dd_mul(sum, dd(32.0));
    if (inv) res = dd_sub(dd_mul(dd_pi(), dd(0.5)), res);
    return neg ? dd_neg(res) : res;
}

__host__ __device__ inline dd dd_atan2(dd y, dd x) {
    dd pi = dd_pi();
    if (x.hi > 0.0) return dd_atan(dd_div(y, x));
    if (x.hi < 0.0) {
        dd a = dd_atan(dd_div(y, x));
        return (y.hi >= 0.0) ? dd_add(a, pi) : dd_sub(a, pi);
    }
    return (y.hi >= 0.0) ? dd_mul(pi, dd(0.5)) : dd_mul(pi, dd(-0.5));
}

struct cdd {
    dd re, im;
    __host__ __device__ cdd() {}
    __host__ __device__ cdd(dd r, dd i) : re(r), im(i) {}
    __host__ __device__ cdd(double r, double i = 0.0) : re(r), im(i) {}
};

__host__ __device__ inline cdd cdd_add(cdd a, cdd b) { return cdd(dd_add(a.re, b.re), dd_add(a.im, b.im)); }
__host__ __device__ inline cdd cdd_sub(cdd a, cdd b) { return cdd(dd_sub(a.re, b.re), dd_sub(a.im, b.im)); }
__host__ __device__ inline cdd cdd_mul(cdd a, cdd b) {
    return cdd(dd_sub(dd_mul(a.re, b.re), dd_mul(a.im, b.im)),
               dd_add(dd_mul(a.re, b.im), dd_mul(a.im, b.re)));
}
__host__ __device__ inline cdd cdd_div(cdd a, cdd b) {
    dd den = dd_add(dd_mul(b.re, b.re), dd_mul(b.im, b.im));
    dd nr = dd_add(dd_mul(a.re, b.re), dd_mul(a.im, b.im));
    dd ni = dd_sub(dd_mul(a.im, b.re), dd_mul(a.re, b.im));
    return cdd(dd_div(nr, den), dd_div(ni, den));
}
__host__ __device__ inline dd cdd_abs2(cdd a) { return dd_add(dd_mul(a.re, a.re), dd_mul(a.im, a.im)); }
__host__ __device__ inline dd cdd_abs(cdd a) { return dd_sqrt(cdd_abs2(a)); }

__host__ __device__ inline cdd cdd_exp_pi_i(cdd z) {
    // exp(2 * pi * i * (re + i * im)) = exp(-2*pi*im) * (cos(2*pi*re) + i sin(2*pi*re))
    dd mag = dd_exp(dd_mul(dd_mul(dd(-2.0), dd_pi()), z.im));
    dd s, c;
    dd_sincos_pi(dd_mul(dd(2.0), z.re), s, c);
    return cdd(dd_mul(mag, c), dd_mul(mag, s));
}

__host__ __device__ inline cdd cdd_exp(cdd z) {
    dd mag = dd_exp(z.re);
    dd z_pi = dd_div(z.im, dd_pi());
    dd s, c;
    dd_sincos_pi(z_pi, s, c);
    return cdd(dd_mul(mag, c), dd_mul(mag, s));
}

__host__ __device__ inline cdd cdd_log(cdd z) {
    dd r = dd_mul(dd(0.5), dd_log(cdd_abs2(z)));
    dd ang = dd_atan2(z.im, z.re);
    return cdd(r, ang);
}

__host__ __device__ inline cdd cdd_pow_int(cdd a, int p) {
    cdd res(1.0, 0.0), base = a;
    int e = p;
    while (e > 0) {
        if (e & 1) res = cdd_mul(res, base);
        base = cdd_mul(base, base);
        e >>= 1;
    }
    return res;
}

// ---------------------------------------------------------------------------
// 2. Host BigInt (base 10^9) for exact decompression & 105-digit fixed-pt
// ---------------------------------------------------------------------------
struct BigInt {
    static constexpr uint32_t BASE = 1000000000U;
    int sign; // 1 or -1 (0 has sign 1 and empty limbs)
    std::vector<uint32_t> a;

    BigInt(int64_t v = 0) {
        if (v == 0) { sign = 1; }
        else {
            uint64_t uv = (v < 0) ? (uint64_t)(-(v + 1)) + 1ULL : (uint64_t)v;
            sign = (v < 0) ? -1 : 1;
            while (uv) { a.push_back((uint32_t)(uv % BASE)); uv /= BASE; }
        }
    }
    void trim() {
        while (!a.empty() && a.back() == 0) a.pop_back();
        if (a.empty()) sign = 1;
    }
    bool is_zero() const { return a.empty(); }
    static int cmp_abs(const BigInt &x, const BigInt &y) {
        if (x.a.size() != y.a.size()) return (x.a.size() < y.a.size()) ? -1 : 1;
        for (int i = (int)x.a.size() - 1; i >= 0; --i)
            if (x.a[i] != y.a[i]) return (x.a[i] < y.a[i]) ? -1 : 1;
        return 0;
    }
    BigInt operator-() const { BigInt r = *this; if (!r.is_zero()) r.sign = -r.sign; return r; }
    static BigInt add_abs(const BigInt &x, const BigInt &y) {
        BigInt r;
        size_t n = x.a.size() > y.a.size() ? x.a.size() : y.a.size();
        r.a.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t s = carry + (i < x.a.size() ? x.a[i] : 0) + (i < y.a.size() ? y.a[i] : 0);
            r.a[i] = (uint32_t)(s % BASE);
            carry = s / BASE;
        }
        if (carry) r.a.push_back((uint32_t)carry);
        return r;
    }
    static BigInt sub_abs(const BigInt &x, const BigInt &y) { // assumes |x| >= |y|
        BigInt r;
        r.a.resize(x.a.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < x.a.size(); ++i) {
            int64_t d = (int64_t)x.a[i] - borrow - (i < y.a.size() ? (int64_t)y.a[i] : 0);
            if (d < 0) { d += BASE; borrow = 1; } else borrow = 0;
            r.a[i] = (uint32_t)d;
        }
        r.trim();
        return r;
    }
    BigInt operator+(const BigInt &o) const {
        if (sign == o.sign) { BigInt r = add_abs(*this, o); r.sign = sign; r.trim(); return r; }
        int c = cmp_abs(*this, o);
        if (c == 0) return BigInt(0);
        BigInt r = (c > 0) ? sub_abs(*this, o) : sub_abs(o, *this);
        r.sign = (c > 0) ? sign : o.sign;
        r.trim();
        return r;
    }
    BigInt operator-(const BigInt &o) const { return *this + (-o); }
    BigInt operator*(const BigInt &o) const {
        if (is_zero() || o.is_zero()) return BigInt(0);
        BigInt r;
        r.a.assign(a.size() + o.a.size(), 0);
        for (size_t i = 0; i < a.size(); ++i) {
            uint64_t carry = 0, ai = a[i];
            for (size_t j = 0; j < o.a.size(); ++j) {
                uint64_t cur = r.a[i + j] + ai * o.a[j] + carry;
                r.a[i + j] = (uint32_t)(cur % BASE);
                carry = cur / BASE;
            }
            if (carry) r.a[i + o.a.size()] += (uint32_t)carry;
        }
        r.sign = sign * o.sign;
        r.trim();
        return r;
    }
    bool operator==(const BigInt &o) const { return sign == o.sign && a == o.a; }
    bool operator!=(const BigInt &o) const { return !(*this == o); }
};

// Divmod helper by small or general BigInt (Knuth or binary search on limbs)
static BigInt big_abs(const BigInt &x) { return x.sign < 0 ? -x : x; }
static BigInt big_div(const BigInt &num, const BigInt &den) {
    assert(!den.is_zero());
    BigInt a = big_abs(num), b = big_abs(den);
    if (BigInt::cmp_abs(a, b) < 0) return BigInt(0);
    // Single-limb fast path
    if (b.a.size() == 1) {
        uint64_t d = b.a[0], rem = 0;
        BigInt q;
        q.a.resize(a.a.size(), 0);
        for (int i = (int)a.a.size() - 1; i >= 0; --i) {
            uint64_t cur = rem * BigInt::BASE + a.a[i];
            q.a[i] = (uint32_t)(cur / d);
            rem = cur % d;
        }
        q.sign = num.sign * den.sign;
        q.trim();
        return q;
    }
    // Base-10^9 long division via binary search per limb
    BigInt q, cur;
    q.a.resize(a.a.size(), 0);
    for (int i = (int)a.a.size() - 1; i >= 0; --i) {
        cur.a.insert(cur.a.begin(), a.a[i]);
        cur.trim();
        uint32_t lo = 0, hi = BigInt::BASE - 1, best = 0;
        while (lo <= hi) {
            uint32_t mid = lo + (hi - lo) / 2;
            BigInt prod = b * BigInt((int64_t)mid);
            if (BigInt::cmp_abs(prod, cur) <= 0) { best = mid; lo = mid + 1; }
            else { if (mid == 0) break; hi = mid - 1; }
        }
        q.a[i] = best;
        if (best) cur = cur - b * BigInt((int64_t)best);
    }
    q.sign = num.sign * den.sign;
    q.trim();
    return q;
}

static BigInt big_pow10(int n) {
    BigInt r(1);
    int k = n / 9, rem = n % 9;
    r.a.assign(k + 1, 0);
    r.a[k] = 1;
    uint32_t m = 1;
    for (int i = 0; i < rem; ++i) m *= 10;
    r.a[k] = m;
    return r;
}

// Polynomial in Z[W]/(g(W)) with BigInt coefficients
using BPoly = std::vector<BigInt>;
static BPoly poly_mod(BPoly p, const std::vector<int64_t> &g) {
    int deg = (int)g.size() - 1; // monic
    while ((int)p.size() > deg) {
        BigInt c = p.back();
        p.pop_back();
        if (!c.is_zero()) {
            int shift = (int)p.size() - deg;
            for (int j = 0; j < deg; ++j)
                if (g[j]) p[shift + j] = p[shift + j] - c * BigInt(g[j]);
        }
    }
    p.resize(deg, BigInt(0));
    return p;
}

static BPoly poly_mul(const BPoly &A, const BPoly &B, const std::vector<int64_t> &g) {
    BPoly prod(A.size() + B.size() - 1, BigInt(0));
    for (size_t i = 0; i < A.size(); ++i) {
        if (A[i].is_zero()) continue;
        for (size_t j = 0; j < B.size(); ++j)
            if (!B[j].is_zero()) prod[i + j] = prod[i + j] + A[i] * B[j];
    }
    return poly_mod(std::move(prod), g);
}

static std::vector<int64_t> minpoly_w(int m) {
    if (m == 1) return {1, 1};
    std::vector<int64_t> g = {0, 1};
    int k = 1;
    while (k < m) {
        // g -> g^3 - 3*g
        std::vector<int64_t> g2(2 * g.size() - 1, 0), g3(3 * g.size() - 2, 0);
        for (size_t i = 0; i < g.size(); ++i)
            for (size_t j = 0; j < g.size(); ++j) g2[i + j] += g[i] * g[j];
        for (size_t i = 0; i < g2.size(); ++i)
            for (size_t j = 0; j < g.size(); ++j) g3[i + j] += g2[i] * g[j];
        for (size_t i = 0; i < g.size(); ++i) g3[i] -= 3 * g[i];
        g = std::move(g3);
        k *= 3;
    }
    g[0] += 1;
    return g;
}

// Evaluate fixed-point integer X (scaled by 10^S_DIG) to dd
static dd bigint_fixed_to_dd(const BigInt &x, int S_DIG) {
    if (x.is_zero()) return dd(0.0);
    // Extract top 34 decimal digits via dividing by 10^shift
    BigInt ax = big_abs(x);
    int approx_digits = (int)(ax.a.size() - 1) * 9;
    uint32_t top = ax.a.back();
    while (top) { ++approx_digits; top /= 10; }
    int drop = approx_digits - 34;
    if (drop < 0) drop = 0;
    BigInt scaled = (drop > 0) ? big_div(ax, big_pow10(drop)) : ax;
    // Convert top 34 digits into dd
    dd val(0.0);
    dd b10(1e9);
    for (int i = (int)scaled.a.size() - 1; i >= 0; --i) {
        val = dd_add(dd_mul(val, b10), dd((double)scaled.a[i]));
    }
    // Multiply by 10^(drop - S_DIG)
    int exp10 = drop - S_DIG;
    dd p10(1.0), base10(10.0);
    int ae = exp10 >= 0 ? exp10 : -exp10;
    while (ae > 0) {
        if (ae & 1) p10 = dd_mul(p10, base10);
        base10 = dd_mul(base10, base10);
        ae >>= 1;
    }
    val = (exp10 >= 0) ? dd_mul(val, p10) : dd_div(val, p10);
    return (x.sign < 0) ? dd_neg(val) : val;
}

// ---------------------------------------------------------------------------
// 3. Exact Tables (paper22/paper14 constants: ROWS_27, H_EXP, BEZOUT, T3/T9)
// ---------------------------------------------------------------------------
static const int64_t ROWS_27[27][6] = {
    {-1898304, 399650, -1525596, -2557718, 4278754, -1002694},
    {481802, 2929158, -2010264, 87138, 1247718, -1860358},
    {-1140528, 111285, -460384, -342770, 1660163, -484689},
    {-442462, 1087226, -302897, 167931, 369739, -792019},
    {1266206, -1339743, 2550308, 1896740, -1828091, -663163},
    {-780934, -3062568, 2552925, 267753, -1224767, 1391917},
    {1174969, -230611, 2322142, 923897, -1747064, 732825},
    {741813, -977292, -2275205, 597038, -611840, 380585},
    {599459, 939217, -2941176, -1445717, 2263722, -42171},
    {1011001, 2244315, -2138951, -288352, 499871, 186070},
    {-553664, -87007, -1754852, -1596174, 1543925, 957913},
    {1006677, -22096, 2048062, -730807, -21493, 193470},
    {-101443, -1591685, 1162948, 359821, -1530430, 778929},
    {-1517277, -843407, 2642763, 1366040, -2623163, 409706},
    {-424313, 629727, 2061156, 1603387, -2369820, -767731},
    {-973933, -515446, -1985467, -382500, 412030, -56965},
    {1432919, 1204390, -1655879, -1127348, 1122152, -757287},
    {823396, -563058, -1366282, -2147774, 2672554, -84388},
    {279041, 814235, -2380480, -681737, 532190, 324051},
    {1694075, -12904, 340721, -123774, -202732, -411865},
    {-591175, -1379281, 124500, 1305583, -2022910, 1382799},
    {656143, 251345, 1312156, 1395927, -3198302, 1442493},
    {1570438, -3592043, 2140571, 734625, -1764802, 1164920},
    {1919973, -2678956, -906707, -866818, 1154990, 706849},
    {2558790, 853864, -1967797, -667409, 714575, -330437},
    {816702, -1527568, -2099874, -1092124, 2606270, 71034},
    {1488599, 1235217, -2248997, -68770, 212409, -540876},
};
static const int H_EXP[26] = {
    -27, -23, 0, -25, -16, -1, -21, -15, 10, -17, -18, 2, -23,
    -21, 9, -24, -17, 0, -27, -18, 5, -24, -19, 2, -25, -26,
};
static const int64_t T3_D31[9] = {20, -13, -22, -1, 0, 3, -7, 5, 7};
static const int64_t b3_D31[9] = {4, -19, 17, 0, 2, -3, -2, 7, -6};
static const int64_t T9_D31[27] = {
    6023262, -14723732, 8641315, 56964976, -139212523, 81670842,
    26463893, -64364364, 37488811, -165053734, 403414051, -236713251,
    -76120331, 185095330, -107771627, 117180047, -286254749, 167835804,
    55662884, -135472011, 78985635, -22291643, 54434573, -31897544,
    -10815176, 26338346, -15370817,
};
static const int64_t b9_D31[27] = {
    6718531, -6763113, -4518905, 64370016, -64813585, -43271375,
    36806194, -37194762, -24544407, -185360493, 186615352, 124637536,
    -106794806, 107936928, 71195197, 134937097, -135916298, -90636245,
    75381903, -76145380, -50316236, -26135687, 26334286, 17542045,
    -14279215, 14417845, 9539933,
};
static const int BEZOUT_A[27] = {
    6, 3, 8, -6, 4, 4, -6, 8, -7, 3, 6, -7, 8, 5, -3, 3, 5, 0,
    7, -7, 1, -3, 0, -7, -7, -1, -8,
};
static const int BEZOUT_B[27] = {
    -4, -3, -6, 4, -3, -3, 4, -6, 5, -2, -5, 5, -6, -4, 2, -2, -4, 0,
    -5, 5, 0, 2, 0, 5, 6, 1, 6,
};

// ---------------------------------------------------------------------------
// 4. GPU kernels: evaluate smooth_log for all (x, y, z) triples and reduce
// ---------------------------------------------------------------------------
struct CddPair { cdd a, b; };

struct GpuGammaData {
    int n_L;
    int terms;
    cdd L[80];
    cdd coeff[64]; // Horner order: coeff[0] = c_{terms}, ..., coeff[terms-1] = c_1
};

__device__ inline cdd gpu_gamma_log(cdd A, cdd B, const GpuGammaData &g) {
    cdd num(1.0, 0.0), den(1.0, 0.0);
    for (int i = 0; i < g.n_L; ++i) {
        cdd w = g.L[i];
        num = cdd_mul(num, cdd_sub(cdd(1.0, 0.0), cdd_mul(B, w)));
        den = cdd_mul(den, cdd_sub(cdd(1.0, 0.0), cdd_mul(A, w)));
    }
    cdd x(0.0, 0.0), y(0.0, 0.0);
    for (int i = 0; i < g.terms; ++i) {
        cdd c = g.coeff[i];
        x = cdd_add(cdd_mul(x, A), c);
        y = cdd_add(cdd_mul(y, B), c);
    }
    cdd lg = cdd_log(cdd_div(num, den));
    return cdd_add(lg, cdd_sub(cdd_mul(x, A), cdd_mul(y, B)));
}

__global__ void eval_bcg_triples_kernel(
    int p_smooth, int R, int Q,
    const cdd *e_tau, const cdd *e_sig, const cdd *e_z, cdd e_ts,
    const int *dl_tab,
    const GpuGammaData *ord, const GpuGammaData *sm,
    double *out_re_hi, double *out_re_lo, double *out_im_hi, double *out_im_lo,
    signed char *out_j, int total_triples
) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= total_triples) return;
    static const int H_RES[5] = {1, 9, 4, 3, 5};
    int R3 = R * R * R;
    int h_idx = tid / R3;
    int rem = tid - h_idx * R3;
    int R2 = R * R;
    int qx = rem / R2;
    int rem2 = rem - qx * R2;
    int qy = rem2 / R;
    int qz = rem2 - qy * R;
    int h = H_RES[h_idx];

    int cx = (p_smooth == 13) ? 9 : 10;   // -2 mod 11 = 9, -1 mod 11 = 10
    int cy = (p_smooth == 13) ? 1 : 6;
    int cz = 5;
    int x = (cx * h) % 11 + 11 * qx;
    int y = (cy * h) % 11 + 11 * qy;
    int z = (cz * h) % 11 + 11 * qz;

    int j_idx = 0;
    if (R > 1) {
        int64_t a_c = z;
        int64_t b_c = (p_smooth == 13) ? (-(int64_t)x - 3 * (int64_t)z) : ((int64_t)x + 2 * (int64_t)z);
        int64_t c_c = (p_smooth == 13) ? (3 * (int64_t)x - (int64_t)y + 6 * (int64_t)z)
                                       : (2 * (int64_t)x + (int64_t)y + 6 * (int64_t)z);
        int64_t nrm = a_c * a_c * a_c
                    - 2 * a_c * a_c * c_c
                    + a_c * (b_c * b_c - 3 * b_c * c_c + c_c * c_c)
                    + b_c * b_c * b_c
                    + b_c * c_c * c_c
                    + c_c * c_c * c_c;
        int n_mod = (int)((nrm / 121) % R);
        if (n_mod < 0) n_mod += R;
        if (n_mod % 3 == 0) {
            out_j[tid] = -1;
            return;
        }
        j_idx = dl_tab[n_mod];
    }

    cdd A = cdd_mul(cdd_mul(e_tau[Q - x], e_sig[y]), e_z[z]);
    cdd B = cdd_div(e_ts, A);
    cdd lg_ord = gpu_gamma_log(A, B, *ord);
    cdd Ap = cdd_pow_int(A, p_smooth);
    cdd Bp = cdd_pow_int(B, p_smooth);
    cdd lg_sm = gpu_gamma_log(Ap, Bp, *sm);
    cdd res = cdd_sub(cdd_mul(cdd((double)p_smooth, 0.0), lg_ord), lg_sm);

    out_j[tid] = (signed char)j_idx;
    out_re_hi[tid] = res.re.hi;
    out_re_lo[tid] = res.re.lo;
    out_im_hi[tid] = res.im.hi;
    out_im_lo[tid] = res.im.lo;
}

__global__ void reduce_by_j_kernel(
    int target_j, int total_triples,
    const double *re_hi, const double *re_lo, const double *im_hi, const double *im_lo,
    const signed char *j_arr,
    double *out_re_hi, double *out_re_lo, double *out_im_hi, double *out_im_lo,
    int *out_count
) {
    __shared__ double s_rhi[256], s_rlo[256], s_ihi[256], s_ilo[256];
    __shared__ int s_cnt[256];
    int tid = threadIdx.x;
    cdd acc(0.0, 0.0);
    int cnt = 0;
    for (int idx = tid; idx < total_triples; idx += blockDim.x) {
        if ((int)j_arr[idx] == target_j) {
            cdd v(dd(re_hi[idx], re_lo[idx]), dd(im_hi[idx], im_lo[idx]));
            acc = cdd_add(acc, v);
            ++cnt;
        }
    }
    s_rhi[tid] = acc.re.hi; s_rlo[tid] = acc.re.lo;
    s_ihi[tid] = acc.im.hi; s_ilo[tid] = acc.im.lo;
    s_cnt[tid] = cnt;
    __syncthreads();
    for (int stride = blockDim.x >> 1; stride > 0; stride >>= 1) {
        if (tid < stride) {
            cdd a(dd(s_rhi[tid], s_rlo[tid]), dd(s_ihi[tid], s_ilo[tid]));
            cdd b(dd(s_rhi[tid + stride], s_rlo[tid + stride]), dd(s_ihi[tid + stride], s_ilo[tid + stride]));
            cdd c = cdd_add(a, b);
            s_rhi[tid] = c.re.hi; s_rlo[tid] = c.re.lo;
            s_ihi[tid] = c.im.hi; s_ilo[tid] = c.im.lo;
            s_cnt[tid] += s_cnt[tid + stride];
        }
        __syncthreads();
    }
    if (tid == 0) {
        out_re_hi[target_j] = s_rhi[0]; out_re_lo[target_j] = s_rlo[0];
        out_im_hi[target_j] = s_ihi[0]; out_im_lo[target_j] = s_ilo[0];
        out_count[target_j] = s_cnt[0];
    }
}

static GpuGammaData host_prepare_gamma(cdd tau, cdd sig, int p, double ht, int terms) {
    cdd q = cdd_exp_pi_i(cdd_mul(cdd((double)p, 0.0), tau));
    cdd s = cdd_exp_pi_i(cdd_mul(cdd((double)p, 0.0), sig));
    double im_t = tau.im.hi, im_s = sig.im.hi;
    std::vector<cdd> L;
    for (int j = 0; j < 25; ++j) {
        for (int k = 0; k < 25; ++k) {
            if ((double)p * (j * im_t + k * im_s) < ht - 1e-6) {
                L.push_back(cdd_mul(cdd_pow_int(q, j), cdd_pow_int(s, k)));
            }
        }
    }
    assert((int)L.size() <= 80 && terms <= 64);
    GpuGammaData g;
    g.n_L = (int)L.size();
    g.terms = terms;
    for (int i = 0; i < g.n_L; ++i) g.L[i] = L[i];
    std::vector<cdd> pows = L;
    cdd a = q, b = s, one(1.0, 0.0);
    std::vector<cdd> cs;
    for (int k = 1; k <= terms; ++k) {
        cdd sump(0.0, 0.0);
        for (int i = 0; i < g.n_L; ++i) {
            sump = cdd_add(sump, pows[i]);
            pows[i] = cdd_mul(pows[i], L[i]);
        }
        cdd denom = cdd_mul(cdd_sub(one, a), cdd_sub(one, b));
        cdd val = cdd_div(cdd_sub(cdd_div(one, denom), sump), cdd((double)k, 0.0));
        cs.push_back(val);
        a = cdd_mul(a, q);
        b = cdd_mul(b, s);
    }
    for (int i = 0; i < terms; ++i) g.coeff[i] = cs[terms - 1 - i];
    return g;
}

static void eval_bcg_gpu(
    int p_smooth, int R, cdd tau, cdd sig, cdd t_root,
    std::vector<cdd> &logs_out
) {
    int Q = 11 * R;
    int m = (R == 1) ? 1 : R / 3;
    GpuGammaData ord = host_prepare_gamma(tau, sig, 1, 0.44, 48);
    GpuGammaData sm = host_prepare_gamma(tau, sig, p_smooth, 0.79, 28);

    std::vector<cdd> h_etau(Q + 1), h_esig(Q + 1), h_ez(Q + 1);
    cdd ddQ((double)Q, 0.0);
    for (int k = 0; k <= Q; ++k) {
        cdd dk((double)k, 0.0);
        h_etau[k] = cdd_exp_pi_i(cdd_div(cdd_mul(dk, tau), ddQ));
        h_esig[k] = cdd_exp_pi_i(cdd_div(cdd_mul(dk, sig), ddQ));
        h_ez[k]   = cdd_exp_pi_i(cdd_div(dk, ddQ));
    }
    cdd e_ts = cdd_exp_pi_i(cdd_add(tau, sig));

    std::vector<int> h_dl(R, 0);
    if (R > 1) {
        int pw = 1;
        for (int j = 0; j < m; ++j) {
            h_dl[pw % R] = j;
            h_dl[(R - (pw % R)) % R] = j;
            pw = (2 * pw) % R;
        }
    }

    int total_triples = 5 * R * R * R;
    cdd *d_etau, *d_esig, *d_ez;
    GpuGammaData *d_ord, *d_sm;
    int *d_dl, *d_cnt;
    double *d_rhi, *d_rlo, *d_ihi, *d_ilo, *d_out_rhi, *d_out_rlo, *d_out_ihi, *d_out_ilo;
    signed char *d_j;

    cudaMalloc(&d_ord,  sizeof(GpuGammaData));
    cudaMalloc(&d_sm,   sizeof(GpuGammaData));
    cudaMalloc(&d_etau, (Q + 1) * sizeof(cdd));
    cudaMalloc(&d_esig, (Q + 1) * sizeof(cdd));
    cudaMalloc(&d_ez,   (Q + 1) * sizeof(cdd));
    cudaMalloc(&d_dl,   R * sizeof(int));
    cudaMalloc(&d_rhi,  total_triples * sizeof(double));
    cudaMalloc(&d_rlo,  total_triples * sizeof(double));
    cudaMalloc(&d_ihi,  total_triples * sizeof(double));
    cudaMalloc(&d_ilo,  total_triples * sizeof(double));
    cudaMalloc(&d_j,    total_triples * sizeof(signed char));
    cudaMalloc(&d_out_rhi, m * sizeof(double));
    cudaMalloc(&d_out_rlo, m * sizeof(double));
    cudaMalloc(&d_out_ihi, m * sizeof(double));
    cudaMalloc(&d_out_ilo, m * sizeof(double));
    cudaMalloc(&d_cnt,  m * sizeof(int));

    cudaMemcpy(d_ord,  &ord,          sizeof(GpuGammaData),   cudaMemcpyHostToDevice);
    cudaMemcpy(d_sm,   &sm,           sizeof(GpuGammaData),   cudaMemcpyHostToDevice);
    cudaMemcpy(d_etau, h_etau.data(), (Q + 1) * sizeof(cdd),  cudaMemcpyHostToDevice);
    cudaMemcpy(d_esig, h_esig.data(), (Q + 1) * sizeof(cdd),  cudaMemcpyHostToDevice);
    cudaMemcpy(d_ez,   h_ez.data(),   (Q + 1) * sizeof(cdd),  cudaMemcpyHostToDevice);
    cudaMemcpy(d_dl,   h_dl.data(),   R * sizeof(int),        cudaMemcpyHostToDevice);

    int bs = 256;
    int nb = (total_triples + bs - 1) / bs;
    eval_bcg_triples_kernel<<<nb, bs>>>(
        p_smooth, R, Q, d_etau, d_esig, d_ez, e_ts, d_dl, d_ord, d_sm,
        d_rhi, d_rlo, d_ihi, d_ilo, d_j, total_triples
    );
    for (int j = 0; j < m; ++j) {
        reduce_by_j_kernel<<<1, 256>>>(
            j, total_triples, d_rhi, d_rlo, d_ihi, d_ilo, d_j,
            d_out_rhi, d_out_rlo, d_out_ihi, d_out_ilo, d_cnt
        );
    }
    cudaDeviceSynchronize();

    std::vector<double> rhi(m), rlo(m), ihi(m), ilo(m);
    std::vector<int> cnt(m);
    cudaMemcpy(rhi.data(), d_out_rhi, m * sizeof(double), cudaMemcpyDeviceToHost);
    cudaMemcpy(rlo.data(), d_out_rlo, m * sizeof(double), cudaMemcpyDeviceToHost);
    cudaMemcpy(ihi.data(), d_out_ihi, m * sizeof(double), cudaMemcpyDeviceToHost);
    cudaMemcpy(ilo.data(), d_out_ilo, m * sizeof(double), cudaMemcpyDeviceToHost);
    cudaMemcpy(cnt.data(), d_cnt,     m * sizeof(int),    cudaMemcpyDeviceToHost);

    int exp_cnt = (R == 1) ? 5 : (R == 9 ? 720 : (R == 27 ? 6480 : 58320));
    logs_out.resize(m);
    for (int j = 0; j < m; ++j) {
        assert(cnt[j] == exp_cnt);
        logs_out[j] = cdd(dd(rhi[j], rlo[j]), dd(ihi[j], ilo[j]));
    }

    cudaFree(d_ord); cudaFree(d_sm);
    cudaFree(d_etau); cudaFree(d_esig); cudaFree(d_ez); cudaFree(d_dl);
    cudaFree(d_rhi); cudaFree(d_rlo); cudaFree(d_ihi); cudaFree(d_ilo); cudaFree(d_j);
    cudaFree(d_out_rhi); cudaFree(d_out_rlo); cudaFree(d_out_ihi); cudaFree(d_out_ilo);
    cudaFree(d_cnt);
}

// ---------------------------------------------------------------------------
// 5. High-precision BigInt target evaluation (cancels 69-digit T_27 safely)
// ---------------------------------------------------------------------------
static void compute_105digit_embeddings(
    int S_DIG, BigInt &S_out,
    BigInt &tre, BigInt &tim, BigInt &dre, BigInt &dim,
    std::vector<BigInt> &w3_arr, std::vector<BigInt> &w9_arr, std::vector<BigInt> &w27_arr
) {
    BigInt S = big_pow10(S_DIG);
    S_out = S;
    // Newton r0 for r^3 + r - 1 = 0
    BigInt r(6823278038280193LL);
    r = r * big_pow10(S_DIG - 16);
    BigInt S2 = S * S, S3 = S2 * S;
    for (int it = 0; it < 6; ++it) {
        BigInt num = r * r * r + S2 * r - S3;
        BigInt den = BigInt(3) * r * r + S2;
        r = r - big_div(num * S, den); //Wait: num has S^3, den has S^2 -> num/den is S^1! Wait num has 3*S_DIG!
        // Careful: r ~ S, r^3 ~ S^3, S^2 r ~ S^3, S^3 -> numerator is S^3, den = 3r^2+S^2 ~ S^2 => num/den ~ S!
    }
    // Wait: let's redo Newton without the extra *S typo above!
    r = BigInt(6823278038280193LL) * big_pow10(S_DIG - 16);
    for (int it = 0; it < 7; ++it) {
        BigInt num = r * r * r + S2 * r - S3;
        BigInt den = BigInt(3) * r * r + S2;
        r = r - big_div(num, den);
    }
    tre = -big_div(r, BigInt(2));
    // im^2 = (1/r - r^2/4) * S^2 = S^3 / r - tre^2 (since im ~ S)
    BigInt im2 = big_div(S3, r) - tre * tre;
    auto big_isqrt = [&](const BigInt &n) {
        BigInt x = big_pow10(S_DIG);
        for (int it = 0; it < 9; ++it) {
            BigInt nx = big_div(x + big_div(n, x), BigInt(2));
            if (nx == x) break;
            x = nx;
        }
        return x;
    };
    tim = big_isqrt(im2);

    // -2 - t = (-2S - tre) + i(-tim) = a + i b, sqrt(a + ib)
    BigInt a = -BigInt(2) * S - tre;
    BigInt b = -tim;
    BigInt mod2 = big_isqrt(a * a + b * b); // ~ S
    BigInt d_re = big_isqrt(big_div((mod2 + a) * S, BigInt(2)));
    BigInt d_im = big_isqrt(big_div((mod2 - a) * S, BigInt(2)));
    if (b.sign < 0) d_im = -d_im;
    // Choose sign so |(t + t^2 + d)/2| > 1
    BigInt t2_re = big_div(tre * tre - tim * tim, S);
    BigInt t2_im = big_div(BigInt(2) * tre * tim, S);
    BigInt u_re = big_div(tre + t2_re + d_re, BigInt(2));
    BigInt u_im = big_div(tim + t2_im + d_im, BigInt(2));
    if (BigInt::cmp_abs(u_re * u_re + u_im * u_im, S2) < 0) {
        d_re = -d_re; d_im = -d_im;
    }
    dre = d_re; dim = d_im;

    // Pi to S_DIG fractional digits via Machin: 4*(4*atan(1/5) - atan(1/239))
    auto big_atan_inv = [&](int q) {
        BigInt q2 = BigInt((int64_t)q * q);
        BigInt term = big_div(S, BigInt(q));
        BigInt sum = term;
        for (int k = 1; ; ++k) {
            term = -big_div(term, q2);
            BigInt addt = big_div(term, BigInt(2 * k + 1));
            if (addt.is_zero()) break;
            sum = sum + addt;
        }
        return sum;
    };
    BigInt pi = BigInt(16) * big_atan_inv(5) - BigInt(4) * big_atan_inv(239);

    // 2*cos(2*pi*k/81) via 4 halvings of cos
    auto big_two_cos_81 = [&](int k) {
        k %= 81; if (k < 0) k += 81;
        BigInt x = big_div(BigInt(2 * k) * pi, BigInt(81)); // [0, 2*pi]
        // Reduce to [0, pi]
        if (BigInt::cmp_abs(x, pi) > 0) x = BigInt(2) * pi - x;
        // Halve 5 times: x /= 32 (|x| <= 0.1)
        x = big_div(x, BigInt(32));
        BigInt x2 = big_div(x * x, S);
        BigInt cs = S, term = S;
        for (int n = 1; n <= 32; ++n) {
            term = -big_div(big_div(term * x2, S), BigInt((int64_t)(2 * n - 1) * (2 * n)));
            if (term.is_zero()) break;
            cs = cs + term;
        }
        for (int s = 0; s < 5; ++s) {
            cs = big_div(BigInt(2) * cs * cs, S) - S;
        }
        return BigInt(2) * cs;
    };
    w3_arr.resize(3);
    for (int j = 0, pw = 1; j < 3; ++j, pw = (pw * 2) % 9) w3_arr[j] = big_two_cos_81(9 * pw);
    w9_arr.resize(9);
    for (int j = 0, pw = 1; j < 9; ++j, pw = (pw * 2) % 27) w9_arr[j] = big_two_cos_81(3 * pw);
    w27_arr.resize(27);
    for (int j = 0, pw = 1; j < 27; ++j, pw = (pw * 2) % 81) w27_arr[j] = big_two_cos_81(pw);
}

static void decompress_T27_b27(std::vector<BPoly> &T27, std::vector<BPoly> &b27) {
    auto g = minpoly_w(27);
    BPoly zero_p(27, BigInt(0)), one_p(27, BigInt(0));
    one_p[0] = BigInt(1);
    std::vector<BPoly> C(81, zero_p);
    C[0][0] = BigInt(2);
    C[1][1] = BigInt(1);
    BPoly W_p = C[1];
    for (int k = 2; k < 81; ++k) {
        BPoly prod = poly_mul(W_p, C[k - 1], g);
        for (int i = 0; i < 27; ++i) C[k][i] = prod[i] - C[k - 2][i];
    }
    BPoly inv = one_p;
    int pow2 = 41; // 2^{-1} mod 81
    for (int k = 0; k < 26; ++k) {
        int h = H_EXP[k];
        if (h != 0) {
            BPoly z = C[pow2];
            if (h > 0) {
                // z^{-1} mod g(W): since g(0)=1, -g_tail(z) where g(W)=1 + W*g_tail_shifted => 1 = -W * g_tail_shift
                // Specifically g(z) = 0 => 1 = -sum_{i=1}^{27} g[i] z^i => z^{-1} = -sum_{i=1}^{27} g[i] z^{i-1}
                BPoly zinv(27, BigInt(0));
                BPoly zp = one_p;
                for (int i = 1; i <= 27; ++i) {
                    if (g[i] != 0)
                        for (int j = 0; j < 27; ++j) zinv[j] = zinv[j] - BigInt(g[i]) * zp[j];
                    if (i < 27) zp = poly_mul(zp, z, g);
                }
                z = std::move(zinv);
            }
            int ah = h < 0 ? -h : h;
            for (int r = 0; r < ah; ++r) inv = poly_mul(inv, z, g);
        }
        pow2 = (pow2 * 2) % 81;
    }
    C[0][0] = BigInt(1);
    std::vector<BPoly> V(6);
    for (int col = 0; col < 6; ++col) {
        BPoly s = zero_p;
        for (int r = 0; r < 27; ++r) {
            int64_t coeff = ROWS_27[r][col];
            for (int j = 0; j < 27; ++j) s[j] = s[j] + BigInt(coeff) * C[r][j];
        }
        V[col] = poly_mul(s, inv, g);
    }
    T27.assign(V.begin(), V.begin() + 3);
    b27.assign(V.begin() + 3, V.end());
}

static cdd eval_big_Vn_log(
    const BPoly T_E[3], const BPoly b_E[3], int m,
    const BigInt &S, const BigInt &tre, const BigInt &tim,
    const BigInt &dre, const BigInt &dim, const BigInt &w_fp
) {
    BigInt t2re = big_div(tre * tre - tim * tim, S);
    BigInt t2im = big_div(BigInt(2) * tre * tim, S);
    BigInt wp = S;
    BigInt Tv_re(0), Tv_im(0), bv_re(0), bv_im(0);
    for (int k = 0; k < m; ++k) {
        BigInt tc_re = T_E[0][k] * S + T_E[1][k] * tre + T_E[2][k] * t2re;
        BigInt tc_im = T_E[1][k] * tim + T_E[2][k] * t2im;
        BigInt bc_re = b_E[0][k] * S + b_E[1][k] * tre + b_E[2][k] * t2re;
        BigInt bc_im = b_E[1][k] * tim + b_E[2][k] * t2im;
        Tv_re = Tv_re + big_div(tc_re * wp, S);
        Tv_im = Tv_im + big_div(tc_im * wp, S);
        bv_re = bv_re + big_div(bc_re * wp, S);
        bv_im = bv_im + big_div(bc_im * wp, S);
        if (k + 1 < m) wp = big_div(wp * w_fp, S);
    }
    // V = (Tv + bv * d) / 2 (multiply S inside: bv*d needs /S)
    BigInt bd_re = big_div(bv_re * dre - bv_im * dim, S);
    BigInt bd_im = big_div(bv_re * dim + bv_im * dre, S);
    BigInt V_re = big_div(Tv_re + bd_re, BigInt(2));
    BigInt V_im = big_div(Tv_im + bd_im, BigInt(2));
    // Rescale by 10^E_SHIFT if > 10^30 so dd never overflows when computing log(V)!
    // Wait: V_max ~ 10^65, so V_re ~ 10^65 * S! dd_abs handles up to 10^300 cleanly!
    cdd Vc(bigint_fixed_to_dd(V_re, 110), bigint_fixed_to_dd(V_im, 110));
    return cdd_log(Vc);
}

int main() {
    auto t0 = std::chrono::steady_clock::now();

    // 1. Fixed-point 110-digit embeddings & BigInt decompression of (T_27, b_27)
    const int S_DIG = 110;
    BigInt S_fp, tre_fp, tim_fp, dre_fp, dim_fp;
    std::vector<BigInt> w3_fp, w9_fp, w27_fp;
    compute_105digit_embeddings(S_DIG, S_fp, tre_fp, tim_fp, dre_fp, dim_fp, w3_fp, w9_fp, w27_fp);

    std::vector<BPoly> T27_E, b27_E;
    decompress_T27_b27(T27_E, b27_E);
    BPoly T3_E[3], b3_E[3], T9_E[3], b9_E[3];
    for (int t = 0; t < 3; ++t) {
        T3_E[t].resize(3); b3_E[t].resize(3);
        for (int k = 0; k < 3; ++k) {
            T3_E[t][k] = BigInt(T3_D31[3 * k + t]);
            b3_E[t][k] = BigInt(b3_D31[3 * k + t]);
        }
        T9_E[t].resize(9); b9_E[t].resize(9);
        for (int k = 0; k < 9; ++k) {
            T9_E[t][k] = BigInt(T9_D31[3 * k + t]);
            b9_E[t][k] = BigInt(b9_D31[3 * k + t]);
        }
    }
    BPoly T27_arr[3] = {T27_E[0], T27_E[1], T27_E[2]};
    BPoly b27_arr[3] = {b27_E[0], b27_E[1], b27_E[2]};

    // Exact Pell sanity check at m=27 in BigInt
    {
        auto g27 = minpoly_w(27);
        auto e_mul = [&](const BPoly A[3], const BPoly B[3], BPoly C[3]) {
            BPoly p0 = poly_mul(A[0], B[0], g27);
            BPoly p1 = poly_mul(A[0], B[1], g27), t1 = poly_mul(A[1], B[0], g27);
            BPoly p2 = poly_mul(A[0], B[2], g27), t2 = poly_mul(A[1], B[1], g27), t3 = poly_mul(A[2], B[0], g27);
            BPoly p3 = poly_mul(A[1], B[2], g27), t4 = poly_mul(A[2], B[1], g27);
            BPoly p4 = poly_mul(A[2], B[2], g27);
            for (int i = 0; i < 3; ++i) C[i].assign(27, BigInt(0));
            for (int j = 0; j < 27; ++j) {
                BigInt q1 = p1[j] + t1[j], q2 = p2[j] + t2[j] + t3[j], q3 = p3[j] + t4[j];
                C[0][j] = p0[j] + q3;
                C[1][j] = q1 - q3 + p4[j];
                C[2][j] = q2 - p4[j];
            }
        };
        BPoly T2[3], b2[3], D2[3], D_th[3];
        for (int i = 0; i < 3; ++i) D_th[i].assign(27, BigInt(0));
        D_th[0][0] = BigInt(2); D_th[1][0] = BigInt(1);
        e_mul(T27_arr, T27_arr, T2);
        e_mul(b27_arr, b27_arr, b2);
        e_mul(D_th, b2, D2);
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 27; ++j)
                assert(T2[i][j] + D2[i][j] == BigInt((i == 0 && j == 0) ? 4 : 0));
    }

    cdd t_c(bigint_fixed_to_dd(tre_fp, S_DIG), bigint_fixed_to_dd(tim_fp, S_DIG));
    cdd d_c(bigint_fixed_to_dd(dre_fp, S_DIG), bigint_fixed_to_dd(dim_fp, S_DIG));
    cdd t2_c = cdd_mul(t_c, t_c);
    cdd one(1.0, 0.0);

    // Periods (tau_13, sig_13) and (tau_17, sig_17) in cdd
    cdd den13 = cdd_add(cdd_sub(one, cdd_mul(cdd(3.0), t_c)), cdd_mul(cdd(6.0), t2_c));
    cdd tau13 = cdd_div(cdd_sub(t_c, cdd_mul(cdd(3.0), t2_c)), den13);
    cdd sig13 = cdd_div(cdd_mul(cdd(-1.0), t2_c), den13);

    cdd den17 = cdd_add(cdd_add(one, cdd_mul(cdd(2.0), t_c)), cdd_mul(cdd(6.0), t2_c));
    cdd tau17 = cdd_div(cdd_sub(cdd_mul(cdd(-1.0), t_c), cdd_mul(cdd(2.0), t2_c)), den17);
    cdd sig17 = cdd_div(t2_c, den17);

    cdd log_u = cdd_log(cdd_div(cdd_add(cdd_add(t_c, t2_c), d_c), cdd(2.0)));

    printf("RTX 4090 CUDA double-double (~31-digit) BCG complex-phase verification:\n");
    const int Rs[4] = {1, 9, 27, 81};
    for (int ridx = 0; ridx < 4; ++ridx) {
        int R = Rs[ridx];
        int m = (R == 1) ? 1 : R / 3;
        auto rt0 = std::chrono::steady_clock::now();
        std::vector<cdd> P13, P17;
        eval_bcg_gpu(13, R, tau13, sig13, t_c, P13);
        eval_bcg_gpu(17, R, tau17, sig17, t_c, P17);

        double max_p13 = 0.0, max_p17 = 0.0, max_A = 0.0;
        for (int j = 0; j < m; ++j) {
            cdd log_Vj(0.0, 0.0), log_Vjp6(0.0, 0.0), log_Vjpl13(0.0, 0.0);
            int l13 = (R == 1) ? 0 : ((R == 9) ? 2 : 8);
            int l17 = (R == 1) ? 0 : 6;
            if (R == 1) {
                log_Vj = log_u;
                // Check (-P_13 * u^7) - 1, (-P_17 * u^8) - 1, (-A_{1,0} / u) - 1
                cdd e13 = cdd_exp(cdd_add(P13[0], cdd_mul(cdd(7.0), log_u)));
                cdd e17 = cdd_exp(cdd_add(P17[0], cdd_mul(cdd(8.0), log_u)));
                cdd log_A1 = cdd_sub(cdd_mul(cdd(9.0), P13[0]), cdd_mul(cdd(8.0), P17[0]));
                cdd eA = cdd_exp(cdd_sub(log_A1, log_u));
                max_p13 = cdd_abs(cdd_add(e13, one)).hi;
                max_p17 = cdd_abs(cdd_add(e17, one)).hi;
                max_A   = cdd_abs(cdd_add(eA,  one)).hi;
            } else {
                const BPoly *Tp = (R == 9) ? T3_E : ((R == 27) ? T9_E : T27_arr);
                const BPoly *bp = (R == 9) ? b3_E : ((R == 27) ? b9_E : b27_arr);
                const std::vector<BigInt> &wfp = (R == 9) ? w3_fp : ((R == 27) ? w9_fp : w27_fp);
                log_Vj     = eval_big_Vn_log(Tp, bp, m, S_fp, tre_fp, tim_fp, dre_fp, dim_fp, wfp[j]);
                log_Vjp6   = eval_big_Vn_log(Tp, bp, m, S_fp, tre_fp, tim_fp, dre_fp, dim_fp, wfp[(j + l17) % m]);
                log_Vjpl13 = eval_big_Vn_log(Tp, bp, m, S_fp, tre_fp, tim_fp, dre_fp, dim_fp, wfp[(j + l13) % m]);
                // P13 * V_j^{13} * V_{j+l13} - 1, P17 * V_j^{17} / V_{j+6} - 1
                cdd d13 = cdd_add(P13[j], cdd_add(cdd_mul(cdd(13.0), log_Vj), log_Vjpl13));
                cdd d17 = cdd_add(P17[j], cdd_sub(cdd_mul(cdd(17.0), log_Vj), log_Vjp6));
                double e13 = cdd_abs(cdd_sub(cdd_exp(d13), one)).hi;
                double e17 = cdd_abs(cdd_sub(cdd_exp(d17), one)).hi;
                cdd log_A_obs(0.0, 0.0);
                for (int k = 0; k < 27; ++k) {
                    int idx = (j + 8 * k) % m;
                    log_A_obs = cdd_add(log_A_obs, cdd_mul(cdd((double)BEZOUT_A[k]), P13[idx]));
                    log_A_obs = cdd_add(log_A_obs, cdd_mul(cdd((double)BEZOUT_B[k]), P17[idx]));
                }
                cdd dA = cdd_sub(log_A_obs, cdd_mul(cdd(2.0), log_Vj));
                double eA = cdd_abs(cdd_sub(cdd_exp(dA), one)).hi;
                if (e13 > max_p13) max_p13 = e13;
                if (e17 > max_p17) max_p17 = e17;
                if (eA  > max_A)   max_A   = eA;
            }
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - rt0).count();
        printf("  R=%-2d (deg %3d, %6.3fs): P13 err = %.3e | P17 err = %.3e | A_R err = %.3e\n",
               R, (R == 1 ? 6 : 6 * m), sec, max_p13, max_p17, max_A);
        assert(max_p13 < 1e-24 && max_p17 < 1e-24 && max_A < 1e-24);
    }
    double tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("CUDA PASS: all 4 levels (including 3,149,280 R=81 factors) verified in modulus & phase in %.2fs.\n", tot);
    return 0;
}
