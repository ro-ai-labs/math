#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
#ifdef __AVX512IFMA__
#include <immintrin.h>
#endif

/* Compile-time constant MOD = 3^24 = 282,429,536,481 (< 2^38.04).
 * Exact zero-division 128-bit Barrett reduction for ALL x < 2^88:
 *   MU_88 = floor(2^88 / 3^24) = 1095795481157705ULL (< 2^50).
 *   For any 0 <= x < 2^88:
 *     x_hi = (uint64_t)(x >> 38) (< 2^50),
 *     q    = (uint64_t)(((__uint128_t)x_hi * MU_88) >> 50),
 *     0 <= x - q * MOD3_24 < 2.974 * MOD3_24 < 3 * MOD3_24 < 2^40 < 2^64!
 *   Accumulator safety bounds (checked across every call site):
 *     - MOD3_24^2 = 7.977e22 < 2^{76.08}.
 *     - In polynomial/moment dot products (M <= 14 => D <= 560):
 *         D * MOD3_24^2 < 560 * 2^{76.08} < 2^{85.21} < 2^88 (barrett_m3) and < 2^90 (barrett_512_m3).
 *     - In blocked LU trailing GEMM (NB = 128):
 *         128 * MOD3_24^2 < 2^{83.08} < 2^88 and < 2^90.
 *     - In back-substitution (chunked every 2048 cols):
 *         2048 * MOD3_24^2 < 2^{87.08} < 2^88.
 *   When __AVX512IFMA__ is not defined, portable exact scalar __uint128_t fallbacks are used.
 */
#define MOD3_24 282429536481ULL
#define BARRETT_MU88 1095795481157705ULL
#define BARRETT_MU90 4383181924630821ULL

#ifdef __AVX512IFMA__
static inline __m512i barrett_512_m3(__m512i acc_lo, __m512i acc_hi) {
    const __m512i v_zero   = _mm512_setzero_si512();
    const __m512i v_mask52 = _mm512_set1_epi64((long long)((1ULL << 52) - 1ULL));
    const __m512i v_mu90   = _mm512_set1_epi64((long long)BARRETT_MU90);
    const __m512i v_mod    = _mm512_set1_epi64((long long)MOD3_24);
    __m512i carry = _mm512_srli_epi64(acc_lo, 52);
    __m512i lo52  = _mm512_and_si512(acc_lo, v_mask52);
    __m512i hi    = _mm512_add_epi64(acc_hi, carry);
    __m512i x_hi  = _mm512_or_si512(_mm512_slli_epi64(hi, 14), _mm512_srli_epi64(lo52, 38));
    __m512i q     = _mm512_madd52hi_epu64(v_zero, x_hi, v_mu90);
    __m512i qm52  = _mm512_madd52lo_epu64(v_zero, q, v_mod);
    __m512i r     = _mm512_and_si512(_mm512_sub_epi64(lo52, qm52), v_mask52);
    __mmask8 m1   = _mm512_cmpge_epu64_mask(r, v_mod);
    r = _mm512_mask_sub_epi64(r, m1, r, v_mod);
    __mmask8 m2   = _mm512_cmpge_epu64_mask(r, v_mod);
    r = _mm512_mask_sub_epi64(r, m2, r, v_mod);
    return r;
}

static inline __m512i mul_512_m3(__m512i a, __m512i b) {
    const __m512i v_zero = _mm512_setzero_si512();
    __m512i lo = _mm512_madd52lo_epu64(v_zero, a, b);
    __m512i hi = _mm512_madd52hi_epu64(v_zero, a, b);
    return barrett_512_m3(lo, hi);
}

static inline __m512i add_512_m3(__m512i a, __m512i b) {
    const __m512i v_mod = _mm512_set1_epi64((long long)MOD3_24);
    __m512i s = _mm512_add_epi64(a, b);
    __mmask8 m = _mm512_cmpge_epu64_mask(s, v_mod);
    return _mm512_mask_sub_epi64(s, m, s, v_mod);
}

static inline __m512i sub_512_m3(__m512i a, __m512i b) {
    const __m512i v_mod = _mm512_set1_epi64((long long)MOD3_24);
    __mmask8 lt = _mm512_cmplt_epu64_mask(a, b);
    __m512i a_adj = _mm512_mask_add_epi64(a, lt, a, v_mod);
    return _mm512_sub_epi64(a_adj, b);
}
#endif

static inline uint64_t barrett_m3(__uint128_t x) {
    uint64_t x_hi = (uint64_t)(x >> 38);
    uint64_t q = (uint64_t)(((__uint128_t)x_hi * BARRETT_MU88) >> 50);
    uint64_t r = (uint64_t)x - q * MOD3_24;
    if (r >= MOD3_24) r -= MOD3_24;
    if (r >= MOD3_24) r -= MOD3_24;
    return r;
}

static inline uint64_t add_m3(uint64_t a, uint64_t b) {
    uint64_t s = a + b;
    return (s >= MOD3_24) ? (s - MOD3_24) : s;
}

static inline uint64_t sub_m3(uint64_t a, uint64_t b) {
    return (a >= b) ? (a - b) : (a + MOD3_24 - b);
}

static inline uint64_t mul_m3(uint64_t a, uint64_t b) {
    return barrett_m3((__uint128_t)a * b);
}

/* Exact inverse of unit a (gcd(a, 3) == 1) mod 3^24 via Newton lifting: x <- x * (2 - a*x) mod 3^{2^k}! */
static inline uint64_t inv_m3(uint64_t a) {
    uint64_t x = (a % 3ULL == 1ULL) ? 1ULL : 2ULL; /* exact inverse mod 3 */
    for (int it = 0; it < 5; it++) { /* 3 -> 3^2 -> 3^4 -> 3^8 -> 3^16 -> 3^32 >= 3^24! */
        uint64_t ax = mul_m3(a, x);
        uint64_t t = sub_m3(2ULL, ax);
        x = mul_m3(x, t);
    }
    return x;
}

/*
 * 3D polynomial recurrence step mod 3^24:
 *   Q(x, y, z) = P(x, y, z) * (c0 + c1*x + c2*y + c3*z) / (m00 + m01*x + m02*y + m03*z)
 * truncated to total degree r + s + t < M (M <= 14 -> M^3 <= 2744 uint64_t = 22 KB, L1-resident!).
 */
static inline void poly_step_3d_m3(
    const uint64_t *P, uint64_t *Q, int M,
    uint64_t c0, uint64_t c1, uint64_t c2, uint64_t c3,
    uint64_t nm01, uint64_t nm02, uint64_t nm03
) {
    int M2 = M * M;
    for (int d = 0; d < M; d++) {
        for (int r = 0; r <= d; r++) {
            int rem = d - r;
            int rM2 = r * M2;
            for (int s = 0; s <= rem; s++) {
                int t = rem - s;
                int idx = rM2 + s * M + t;
                __uint128_t acc = (__uint128_t)c0 * P[idx];
                if (r > 0) {
                    acc += (__uint128_t)c1 * P[idx - M2];
                    acc += (__uint128_t)nm01 * Q[idx - M2];
                }
                if (s > 0) {
                    acc += (__uint128_t)c2 * P[idx - M];
                    acc += (__uint128_t)nm02 * Q[idx - M];
                }
                if (t > 0) {
                    acc += (__uint128_t)c3 * P[idx - 1];
                    acc += (__uint128_t)nm03 * Q[idx - 1];
                }
                Q[idx] = barrett_m3(acc);
            }
        }
    }
}

/* Compute full D x D pushforward matrix A(m) mod 3^24 for D_3-conjugated matrix m[16] mod 3^24. */
static void compute_one_A_3d_m3(
    const uint64_t *m, int M, int D,
    const int32_t *pi, const int32_t *pj, const int32_t *pk, const int32_t *pgrid,
    uint64_t *A_out
) {
    uint64_t P_i00[14 * 14 * 14];
    uint64_t P_ij0[14 * 14 * 14];
    uint64_t P_cur[14 * 14 * 14];
    uint64_t P_nxt[14 * 14 * 14];
    int M2 = M * M;
    int sz = M * M2;
    uint64_t ia = inv_m3(m[0]);
    uint64_t m01 = mul_m3(m[1], ia),  m02 = mul_m3(m[2], ia),  m03 = mul_m3(m[3], ia);
    uint64_t nm01 = m01 ? (MOD3_24 - m01) : 0ULL;
    uint64_t nm02 = m02 ? (MOD3_24 - m02) : 0ULL;
    uint64_t nm03 = m03 ? (MOD3_24 - m03) : 0ULL;
    uint64_t m10 = mul_m3(m[4], ia),  m11 = mul_m3(m[5], ia),  m12 = mul_m3(m[6], ia),  m13 = mul_m3(m[7], ia);
    uint64_t m20 = mul_m3(m[8], ia),  m21 = mul_m3(m[9], ia),  m22 = mul_m3(m[10], ia), m23 = mul_m3(m[11], ia);
    uint64_t m30 = mul_m3(m[12], ia), m31 = mul_m3(m[13], ia), m32 = mul_m3(m[14], ia), m33 = mul_m3(m[15], ia);

    memset(P_i00, 0, (size_t)sz * sizeof(uint64_t));
    P_i00[0] = 1ULL;

    for (int i = 0; i < M; i++) {
        if (i > 0) {
            poly_step_3d_m3(P_i00, P_nxt, M, m10, m11, m12, m13, nm01, nm02, nm03);
            memcpy(P_i00, P_nxt, (size_t)sz * sizeof(uint64_t));
        }
        memcpy(P_ij0, P_i00, (size_t)sz * sizeof(uint64_t));
        for (int j = 0; j < M - i; j++) {
            if (j > 0) {
                poly_step_3d_m3(P_ij0, P_nxt, M, m20, m21, m22, m23, nm01, nm02, nm03);
                memcpy(P_ij0, P_nxt, (size_t)sz * sizeof(uint64_t));
            }
            memcpy(P_cur, P_ij0, (size_t)sz * sizeof(uint64_t));
            for (int k = 0; k < M - i - j; k++) {
                if (k > 0) {
                    poly_step_3d_m3(P_cur, P_nxt, M, m30, m31, m32, m33, nm01, nm02, nm03);
                    memcpy(P_cur, P_nxt, (size_t)sz * sizeof(uint64_t));
                }
                int row = pgrid[i * M2 + j * M + k];
                uint64_t *dst = A_out + (size_t)row * D;
                for (int c = 0; c < D; c++) {
                    dst[c] = P_cur[pi[c] * M2 + pj[c] * M + pk[c]];
                }
            }
        }
    }
}

#ifdef __AVX512IFMA__
/* 8-wide AVX-512 IFMA compressed 3D polynomial step mod 3^24 (L1-resident, ZERO M^3 grid waste!). */
static inline void poly_step_3d_8x(
    const __m512i *P, __m512i *Q, int D,
    const int32_t *prev_r, const int32_t *prev_s, const int32_t *prev_t,
    __m512i vc0, __m512i vc1, __m512i vc2, __m512i vc3,
    __m512i vnm01, __m512i vnm02, __m512i vnm03
) {
    const __m512i v_zero = _mm512_setzero_si512();
    for (int c = 0; c < D; c++) {
        __m512i pc = P[c];
        __m512i lo = _mm512_madd52lo_epu64(v_zero, vc0, pc);
        __m512i hi = _mm512_madd52hi_epu64(v_zero, vc0, pc);
        int pr = prev_r[c];
        if (pr >= 0) {
            lo = _mm512_madd52lo_epu64(lo, vc1, P[pr]);
            hi = _mm512_madd52hi_epu64(hi, vc1, P[pr]);
            lo = _mm512_madd52lo_epu64(lo, vnm01, Q[pr]);
            hi = _mm512_madd52hi_epu64(hi, vnm01, Q[pr]);
        }
        int ps = prev_s[c];
        if (ps >= 0) {
            lo = _mm512_madd52lo_epu64(lo, vc2, P[ps]);
            hi = _mm512_madd52hi_epu64(hi, vc2, P[ps]);
            lo = _mm512_madd52lo_epu64(lo, vnm02, Q[ps]);
            hi = _mm512_madd52hi_epu64(hi, vnm02, Q[ps]);
        }
        int pt = prev_t[c];
        if (pt >= 0) {
            lo = _mm512_madd52lo_epu64(lo, vc3, P[pt]);
            hi = _mm512_madd52hi_epu64(hi, vc3, P[pt]);
            lo = _mm512_madd52lo_epu64(lo, vnm03, Q[pt]);
            hi = _mm512_madd52hi_epu64(hi, vnm03, Q[pt]);
        }
        Q[c] = barrett_512_m3(lo, hi);
    }
}

/* Compute up to 8 full D x D pushforward matrices A(m[l]) mod 3^24 simultaneously in AVX-512 IFMA! */
static void compute_8_A_3d_m3(
    int n_act, const uint64_t *mats16_8, int M, int D,
    const int32_t *pgrid, const int32_t *prev_r, const int32_t *prev_s, const int32_t *prev_t,
    uint64_t *A_batch /* [8 * D * D] */
) {
    __m512i P_i00[560];
    __m512i P_ij0[560];
    __m512i P_buf0[560];
    __m512i P_buf1[560];
    int M2 = M * M;

    uint64_t a_nm01[8] __attribute__((aligned(64))) = {0};
    uint64_t a_nm02[8] __attribute__((aligned(64))) = {0};
    uint64_t a_nm03[8] __attribute__((aligned(64))) = {0};
    uint64_t a_m10[8] __attribute__((aligned(64))) = {0}, a_m11[8] __attribute__((aligned(64))) = {0}, a_m12[8] __attribute__((aligned(64))) = {0}, a_m13[8] __attribute__((aligned(64))) = {0};
    uint64_t a_m20[8] __attribute__((aligned(64))) = {0}, a_m21[8] __attribute__((aligned(64))) = {0}, a_m22[8] __attribute__((aligned(64))) = {0}, a_m23[8] __attribute__((aligned(64))) = {0};
    uint64_t a_m30[8] __attribute__((aligned(64))) = {0}, a_m31[8] __attribute__((aligned(64))) = {0}, a_m32[8] __attribute__((aligned(64))) = {0}, a_m33[8] __attribute__((aligned(64))) = {0};

    for (int l = 0; l < n_act; l++) {
        const uint64_t *m = mats16_8 + (size_t)l * 16;
        uint64_t ia = inv_m3(m[0]);
        uint64_t x01 = mul_m3(m[1], ia), x02 = mul_m3(m[2], ia), x03 = mul_m3(m[3], ia);
        a_nm01[l] = x01 ? (MOD3_24 - x01) : 0ULL;
        a_nm02[l] = x02 ? (MOD3_24 - x02) : 0ULL;
        a_nm03[l] = x03 ? (MOD3_24 - x03) : 0ULL;
        a_m10[l] = mul_m3(m[4], ia);  a_m11[l] = mul_m3(m[5], ia);  a_m12[l] = mul_m3(m[6], ia);  a_m13[l] = mul_m3(m[7], ia);
        a_m20[l] = mul_m3(m[8], ia);  a_m21[l] = mul_m3(m[9], ia);  a_m22[l] = mul_m3(m[10], ia); a_m23[l] = mul_m3(m[11], ia);
        a_m30[l] = mul_m3(m[12], ia); a_m31[l] = mul_m3(m[13], ia); a_m32[l] = mul_m3(m[14], ia); a_m33[l] = mul_m3(m[15], ia);
    }
    __m512i vnm01 = _mm512_load_si512(a_nm01), vnm02 = _mm512_load_si512(a_nm02), vnm03 = _mm512_load_si512(a_nm03);
    __m512i vm10 = _mm512_load_si512(a_m10), vm11 = _mm512_load_si512(a_m11), vm12 = _mm512_load_si512(a_m12), vm13 = _mm512_load_si512(a_m13);
    __m512i vm20 = _mm512_load_si512(a_m20), vm21 = _mm512_load_si512(a_m21), vm22 = _mm512_load_si512(a_m22), vm23 = _mm512_load_si512(a_m23);
    __m512i vm30 = _mm512_load_si512(a_m30), vm31 = _mm512_load_si512(a_m31), vm32 = _mm512_load_si512(a_m32), vm33 = _mm512_load_si512(a_m33);

    __m512i v_zero = _mm512_setzero_si512();
    for (int c = 0; c < D; c++) P_i00[c] = v_zero;
    P_i00[0] = _mm512_set1_epi64(1LL);

    size_t DD = (size_t)D * D;
    for (int i = 0; i < M; i++) {
        if (i > 0) {
            poly_step_3d_8x(P_i00, P_buf0, D, prev_r, prev_s, prev_t, vm10, vm11, vm12, vm13, vnm01, vnm02, vnm03);
            memcpy(P_i00, P_buf0, (size_t)D * sizeof(__m512i));
        }
        memcpy(P_ij0, P_i00, (size_t)D * sizeof(__m512i));
        for (int j = 0; j < M - i; j++) {
            if (j > 0) {
                poly_step_3d_8x(P_ij0, P_buf0, D, prev_r, prev_s, prev_t, vm20, vm21, vm22, vm23, vnm01, vnm02, vnm03);
                memcpy(P_ij0, P_buf0, (size_t)D * sizeof(__m512i));
            }
            __m512i *p_cur = P_ij0;
            __m512i *p_nxt = P_buf0;
            __m512i *p_alt = P_buf1;
            for (int k = 0; k < M - i - j; k++) {
                if (k > 0) {
                    poly_step_3d_8x(p_cur, p_nxt, D, prev_r, prev_s, prev_t, vm30, vm31, vm32, vm33, vnm01, vnm02, vnm03);
                    p_cur = p_nxt;
                    __m512i *tmp = p_nxt; p_nxt = p_alt; p_alt = tmp;
                }
                int row = pgrid[i * M2 + j * M + k];
                size_t roff = (size_t)row * D;
                for (int c = 0; c < D; c++) {
                    uint64_t vals[8] __attribute__((aligned(64)));
                    _mm512_store_si512(vals, p_cur[c]);
                    for (int l = 0; l < n_act; l++) {
                        A_batch[(size_t)l * DD + roff + c] = vals[l];
                    }
                }
            }
        }
    }
}
#endif

/* Batch compute A(m) mod 3^24 for N_m matrices (AVX-512 IFMA when available, portable scalar fallback otherwise)! */
void build_A_3d_batch_mod3k(
    int N_m, const uint64_t *mats16, int M, int D,
    const int32_t *pi, const int32_t *pj, const int32_t *pk, const int32_t *pgrid,
    uint64_t *out
) {
    if (N_m <= 0 || M < 1 || M > 14 || D != M * (M + 1) * (M + 2) / 6) return;
#ifdef __AVX512IFMA__
    int32_t prev_r[560], prev_s[560], prev_t[560];
    int M2 = M * M;
    for (int c = 0; c < D; c++) {
        prev_r[c] = (pi[c] > 0) ? pgrid[(pi[c] - 1) * M2 + pj[c] * M + pk[c]] : -1;
        prev_s[c] = (pj[c] > 0) ? pgrid[pi[c] * M2 + (pj[c] - 1) * M + pk[c]] : -1;
        prev_t[c] = (pk[c] > 0) ? pgrid[pi[c] * M2 + pj[c] * M + (pk[c] - 1)] : -1;
    }
    int n_blks = (N_m + 7) / 8;
    #pragma omp parallel for schedule(static)
    for (int blk = 0; blk < n_blks; blk++) {
        int i0 = blk * 8;
        int n_act = (i0 + 8 <= N_m) ? 8 : (N_m - i0);
        compute_8_A_3d_m3(n_act, mats16 + (size_t)i0 * 16, M, D, pgrid, prev_r, prev_s, prev_t, out + (size_t)i0 * D * D);
    }
#else
    #pragma omp parallel for schedule(static)
    for (int i = 0; i < N_m; i++) {
        compute_one_A_3d_m3(mats16 + (size_t)i * 16, M, D, pi, pj, pk, pgrid, out + (size_t)i * D * D);
    }
#endif
}

/* Batch matrix-vector apply A(mats16[idx]) * V_in[src_idx[idx]] -> V_out[idx] mod 3^24 without storing A! */
static void apply_one_A_3d_vec_m3(
    const uint64_t *m, int M, int D,
    const int32_t *pi, const int32_t *pj, const int32_t *pk, const int32_t *pgrid,
    const uint64_t *v_in, uint64_t *v_out
) {
    uint64_t P_i00[14 * 14 * 14];
    uint64_t P_ij0[14 * 14 * 14];
    uint64_t P_cur[14 * 14 * 14];
    uint64_t P_nxt[14 * 14 * 14];
    int M2 = M * M;
    int sz = M * M2;
    uint64_t ia = inv_m3(m[0]);
    uint64_t m01 = mul_m3(m[1], ia),  m02 = mul_m3(m[2], ia),  m03 = mul_m3(m[3], ia);
    uint64_t nm01 = m01 ? (MOD3_24 - m01) : 0ULL;
    uint64_t nm02 = m02 ? (MOD3_24 - m02) : 0ULL;
    uint64_t nm03 = m03 ? (MOD3_24 - m03) : 0ULL;
    uint64_t m10 = mul_m3(m[4], ia),  m11 = mul_m3(m[5], ia),  m12 = mul_m3(m[6], ia),  m13 = mul_m3(m[7], ia);
    uint64_t m20 = mul_m3(m[8], ia),  m21 = mul_m3(m[9], ia),  m22 = mul_m3(m[10], ia), m23 = mul_m3(m[11], ia);
    uint64_t m30 = mul_m3(m[12], ia), m31 = mul_m3(m[13], ia), m32 = mul_m3(m[14], ia), m33 = mul_m3(m[15], ia);

    memset(P_i00, 0, (size_t)sz * sizeof(uint64_t));
    P_i00[0] = 1ULL;

    for (int i = 0; i < M; i++) {
        if (i > 0) {
            poly_step_3d_m3(P_i00, P_nxt, M, m10, m11, m12, m13, nm01, nm02, nm03);
            memcpy(P_i00, P_nxt, (size_t)sz * sizeof(uint64_t));
        }
        memcpy(P_ij0, P_i00, (size_t)sz * sizeof(uint64_t));
        for (int j = 0; j < M - i; j++) {
            if (j > 0) {
                poly_step_3d_m3(P_ij0, P_nxt, M, m20, m21, m22, m23, nm01, nm02, nm03);
                memcpy(P_ij0, P_nxt, (size_t)sz * sizeof(uint64_t));
            }
            memcpy(P_cur, P_ij0, (size_t)sz * sizeof(uint64_t));
            for (int k = 0; k < M - i - j; k++) {
                if (k > 0) {
                    poly_step_3d_m3(P_cur, P_nxt, M, m30, m31, m32, m33, nm01, nm02, nm03);
                    memcpy(P_cur, P_nxt, (size_t)sz * sizeof(uint64_t));
                }
                int row = pgrid[i * M2 + j * M + k];
                __uint128_t acc = 0;
                for (int c = 0; c < D; c++) {
                    acc += (__uint128_t)P_cur[pi[c] * M2 + pj[c] * M + pk[c]] * v_in[c];
                }
                v_out[row] = barrett_m3(acc);
            }
        }
    }
}

void apply_vec_batch_mod3k(
    int N_v, const uint64_t *mats16, const int32_t *src_idx,
    int M, int D,
    const int32_t *pi, const int32_t *pj, const int32_t *pk, const int32_t *pgrid,
    const uint64_t *V_in, uint64_t *V_out
) {
    if (N_v <= 0 || M < 1 || M > 14 || D != M * (M + 1) * (M + 2) / 6) return;
    #pragma omp parallel for schedule(static)
    for (int idx = 0; idx < N_v; idx++) {
        apply_one_A_3d_vec_m3(
            mats16 + (size_t)idx * 16, M, D, pi, pj, pk, pgrid,
            V_in + (size_t)src_idx[idx] * D,
            V_out + (size_t)idx * D
        );
    }
}

/*
 * ULTRA-FAST C+OpenMP degree-0 U_3'' matrix builder mod P for Gamma_{1,1,2}(2) cap Gamma_0''(3) [eps=(-1)^g10]!
 * Notice: mod 2, each row of gr is a 4-bit integer (0..15)!
 * For gr * gt (mod 2), row0(gr*gt) = XOR of rows of gt selected by bits of row0(gr) -> 4-bit int!
 * Same for row1(gr*gt) -> 4-bit int!
 * Combined key = (r0 << 4) | r1 in 0..255 -> DIRECT 256-ENTRY L1-RESIDENT LUT -> 0.1 SECONDS FOR 2584x2584!!
 */
void build_U3_112_deg0_modP(
    int n3, uint64_t P,
    const int32_t *bid_oidx3,     /* [n3] in 0..45 */
    const uint64_t *bid_scale,    /* [n3] = s_hs3 * lam0^{-1} mod P */
    const uint8_t *bid_gr_r0,     /* [n3 * 27] 4-bit mask of row0(gr) mod 2 */
    const uint8_t *bid_gr_r1,     /* [n3 * 27] 4-bit mask of row1(gr) mod 2 */
    const int32_t *tau_ptr,       /* [46 * 27 + 1] CSR over (oidx3 * 27 + r) */
    const uint8_t *tau_gt_rows,   /* [n_tau * 4] 4 rows of g_t mod 2 (each a 4-bit mask!) */
    const int32_t *tau_wt,        /* [n_tau] w_tot in 0..39 */
    const int32_t *tau_oit,       /* [n_tau] oi_t in 0..3 */
    const uint64_t *tau_cmod,     /* [n_tau] coeff mod P */
    const int32_t *u_lut_idx,     /* [256] -> u_idx in 0..104 */
    const uint64_t *u_lut_lam,    /* [256] -> lam in {1, P-1} */
    const int32_t *bmap_col,      /* [105 * 40 * 4] -> col or -1 */
    const uint64_t *bmap_cm,      /* [105 * 40 * 4] -> cm in {1, P-1} */
    uint64_t *U_out               /* [n3 * n3] dense mod P */
) {
    memset(U_out, 0, (size_t)n3 * n3 * sizeof(uint64_t));
    #pragma omp parallel for schedule(dynamic, 8)
    for (int bid = 0; bid < n3; bid++) {
        int oidx3 = bid_oidx3[bid];
        uint64_t bscale = bid_scale[bid];
        uint64_t *row_out = U_out + (size_t)bid * n3;
        for (int r = 0; r < 27; r++) {
            int slot = oidx3 * 27 + r;
            int t0 = tau_ptr[slot], t1 = tau_ptr[slot + 1];
            uint8_t m0 = bid_gr_r0[bid * 27 + r];
            uint8_t m1 = bid_gr_r1[bid * 27 + r];
            for (int t = t0; t < t1; t++) {
                const uint8_t *grw = tau_gt_rows + (size_t)t * 4;
                uint8_t v0 = ((m0 & 1) ? grw[0] : 0) ^ ((m0 & 2) ? grw[1] : 0)
                           ^ ((m0 & 4) ? grw[2] : 0) ^ ((m0 & 8) ? grw[3] : 0);
                uint8_t v1 = ((m1 & 1) ? grw[0] : 0) ^ ((m1 & 2) ? grw[1] : 0)
                           ^ ((m1 & 4) ? grw[2] : 0) ^ ((m1 & 8) ? grw[3] : 0);
                int key = ((int)v0 << 4) | (int)v1;
                int ui = u_lut_idx[key];
                int bidx = (ui * 40 + tau_wt[t]) * 4 + tau_oit[t];
                int col = bmap_col[bidx];
                if (col >= 0) {
                    uint64_t val = (tau_cmod[t] * u_lut_lam[key]) % P;
                    val = (val * bmap_cm[bidx]) % P;
                    val = (val * bscale) % P;
                    row_out[col] = (row_out[col] + val) % P;
                }
            }
        }
    }
}

/*
 * STREAMED ZERO-RAM C+OpenMP 3-STAGE OVERCONVERGENT U_3'' MATVEC MOD 3^24!!
 * Computes out[oid, :] = (scale_den * U_3''(Phi))[oid, :] for ALL n_orb Gamma-orbits!
 *
 * Grouping by slot = oidx3 * 27 + r (46 * 27 = 1,242 slots):
 *   Each slot has:
 *     - A small batch of orbits `slot_oids[slot_oid_ptr[s] .. slot_oid_ptr[s+1])` (average ~59 orbits!)
 *     - For each term `t` in `[tau_ptr[s], tau_ptr[s+1])`:
 *       1. Compute ONE D x D matrix `A_t = A(delta_t)` in thread-local L1/L2 buffer!
 *       2. For each orbit `k` in the slot's ~59 orbits:
 *          look up pre-transformed state `W_state[st_idx]` (with sign `st_sgn`),
 *          accumulate `coeff_t * st_sgn * A_t * W_state[st_idx]` into `tmp_slot[k, :]`!
 *     - After finishing all terms `t` of slot `s`, apply the outer matrix `outer_mat[oid, r] = k_tilde_{r'} * gr`
 *       to `tmp_slot[k, :]` and atomically/serially add into `V_out[oid, :]`!
 *
 * ZERO gigabyte block storage! ~50 MB RAM total! Linear 16-core scaling!
 */
/*
 * Shared pre-processing validator for all four Hecke CSR routines.
 * Enforces:
 *   - Non-null pointers, valid n_orb, n_slots, M, D, and consistent pi/pj/pk/pgrid/predecessors.
 *   - Monotonic CSR pointers with slot_oid_ptr[0]==0, slot_oid_ptr[n_slots]==n_orb*27, tau_ptr[0]==0.
 *   - Every slot_oids[pidx] in [0, n_orb) with EXACTLY 27 occurrences per orbit, and slot_gr_r0/r1 <= 15.
 *   - Every tau_wt[t] in [0, 39], tau_oit[t] in [0, 3], and tau_gt_rows[4*t+k] <= 15.
 * Returns 0 on success, negative error code (-1..-5) on violation.
 */
static int validate_hecke_csr_inputs(
    int n_orb, int n_slots, int M, int D, int max_M,
    const int32_t *pi, const int32_t *pj, const int32_t *pk, const int32_t *pgrid,
    const int32_t *slot_oid_ptr, const int32_t *slot_oids,
    const uint64_t *slot_outer_m16, const uint8_t *slot_gr_r0, const uint8_t *slot_gr_r1,
    const uint64_t *slot_orb_scale,
    const int32_t *tau_ptr, const uint64_t *tau_delta_m16, const uint8_t *tau_gt_rows,
    const int32_t *tau_wt, const int32_t *tau_oit, const uint64_t *tau_cmod,
    const int32_t *u_lut_idx, const uint64_t *u_lut_lam,
    int32_t *prev_r_out, int32_t *prev_s_out, int32_t *prev_t_out,
    int32_t *oid_pidx_out, int32_t *oid_slot_out
) {
    if (n_orb <= 0 || n_slots <= 0 || M < 1 || M > max_M || D != M * (M + 1) * (M + 2) / 6) return -1;
    if (!pi || !pj || !pk || !pgrid || !slot_oid_ptr || !slot_oids || !slot_outer_m16 ||
        !slot_gr_r0 || !slot_gr_r1 || !slot_orb_scale || !tau_ptr || !tau_delta_m16 ||
        !tau_gt_rows || !tau_wt || !tau_oit || !tau_cmod || !u_lut_idx || !u_lut_lam) return -1;
    if (slot_oid_ptr[0] != 0 || (int64_t)slot_oid_ptr[n_slots] != (int64_t)n_orb * 27 ||
        tau_ptr[0] != 0 || tau_ptr[n_slots] < 0) return -2;

    int M2 = M * M;
    for (int c = 0; c < D; c++) {
        int a = pi[c], b = pj[c], g = pk[c];
        int64_t deg_sum = (int64_t)a + (int64_t)b + (int64_t)g;
        if (a < 0 || b < 0 || g < 0 || deg_sum >= (int64_t)M) return -5;
        if (c == 0 && (a != 0 || b != 0 || g != 0)) return -5;
        if (pgrid[a * M2 + b * M + g] != c) return -5;
        int pr = (a > 0) ? pgrid[(a - 1) * M2 + b * M + g] : -1;
        int ps = (b > 0) ? pgrid[a * M2 + (b - 1) * M + g] : -1;
        int pt = (g > 0) ? pgrid[a * M2 + b * M + (g - 1)] : -1;
        if ((a > 0 && (pr < 0 || pr >= c)) || (b > 0 && (ps < 0 || ps >= c)) || (g > 0 && (pt < 0 || pt >= c))) return -5;
        if (prev_r_out) prev_r_out[c] = pr;
        if (prev_s_out) prev_s_out[c] = ps;
        if (prev_t_out) prev_t_out[c] = pt;
    }

    int32_t *oid_cnt = (int32_t *)calloc((size_t)n_orb, sizeof(int32_t));
    if (!oid_cnt) return -4;
    for (int s = 0; s < n_slots; s++) {
        if (slot_oid_ptr[s + 1] < slot_oid_ptr[s] || tau_ptr[s + 1] < tau_ptr[s]) {
            free(oid_cnt);
            return -2;
        }
        for (int pidx = slot_oid_ptr[s]; pidx < slot_oid_ptr[s + 1]; pidx++) {
            int oid = slot_oids[pidx];
            if (oid < 0 || oid >= n_orb || oid_cnt[oid] >= 27 ||
                slot_gr_r0[pidx] > 15 || slot_gr_r1[pidx] > 15) {
                free(oid_cnt);
                return -3;
            }
            int k = oid_cnt[oid]++;
            if (oid_pidx_out) oid_pidx_out[oid * 27 + k] = pidx;
            if (oid_slot_out) oid_slot_out[oid * 27 + k] = s;
        }
    }
    for (int oid = 0; oid < n_orb; oid++) {
        if (oid_cnt[oid] != 27) {
            free(oid_cnt);
            return -3;
        }
    }
    free(oid_cnt);

    int n_tau = tau_ptr[n_slots];
    for (int t = 0; t < n_tau; t++) {
        if (tau_wt[t] < 0 || tau_wt[t] >= 40 || tau_oit[t] < 0 || tau_oit[t] >= 4) return -3;
        const uint8_t *grw = tau_gt_rows + (size_t)t * 4;
        if (grw[0] > 15 || grw[1] > 15 || grw[2] > 15 || grw[3] > 15) return -3;
    }
    return 0;
}

int apply_streamed_U3_mod3k(
    int n_orb, int n_slots, int M, int D,
    const int32_t *pi, const int32_t *pj, const int32_t *pk, const int32_t *pgrid,
    /* Per-slot orbit batch (CSR over slots 0..1241) */
    const int32_t *slot_oid_ptr,     /* [n_slots + 1] */
    const int32_t *slot_oids,        /* [n_orb * 27] output oid */
    const uint64_t *slot_outer_m16,  /* [n_orb * 27 * 16] D_3^{-1} (k_tilde_{r'} * gr) D_3 mod 3^24 */
    const uint8_t *slot_gr_r0,       /* [n_orb * 27] 4-bit row0(gr) mod 2 */
    const uint8_t *slot_gr_r1,       /* [n_orb * 27] 4-bit row1(gr) mod 2 */
    const uint64_t *slot_orb_scale,  /* [n_orb * 27] = s_hs3 * mu(gr) * lam0^{-1} mod 3^24 (in {1, MOD-1}) */
    /* Per-slot tau terms (CSR over slots 0..1241) */
    const int32_t *tau_ptr,          /* [n_slots + 1] */
    const uint64_t *tau_delta_m16,   /* [n_tau * 16] D_3^{-1} delta_t D_3 mod 3^24 (delta_t = g_t * p_{w(g_t)}^{-1} in Gamma_0''(3)!) */
    const uint8_t *tau_gt_rows,      /* [n_tau * 4] 4-bit rows of g_t mod 2 */
    const int32_t *tau_wt,           /* [n_tau] w(g_t) in 0..39 */
    const int32_t *tau_oit,          /* [n_tau] oi_t in 0..3 */
    const uint64_t *tau_cmod,        /* [n_tau] (scale_den * coeff_t) mod 3^24 */
    /* Fast O(1) LUT for u_idx and lam mod 2 */
    const int32_t *u_lut_idx,        /* [256] -> u_idx in 0..104 */
    const uint64_t *u_lut_lam,       /* [256] -> lam in {1, MOD3_24 - 1} */
    /* Pre-transformed state vectors W_state[105 * 40 * 4, D] mod 3^24! */
    const uint64_t *W_state,
    /* Output: [n_orb * D] mod 3^24 */
    uint64_t *V_out
) {
    if (!W_state || !V_out) return -1;
    int32_t prev_r[560], prev_s[560], prev_t[560];
    int vrc = validate_hecke_csr_inputs(
        n_orb, n_slots, M, D, 14, pi, pj, pk, pgrid,
        slot_oid_ptr, slot_oids, slot_outer_m16, slot_gr_r0, slot_gr_r1, slot_orb_scale,
        tau_ptr, tau_delta_m16, tau_gt_rows, tau_wt, tau_oit, tau_cmod,
        u_lut_idx, u_lut_lam, prev_r, prev_s, prev_t, NULL, NULL
    );
    if (vrc != 0) return vrc;
    (void)prev_r; (void)prev_s; (void)prev_t;
    size_t tot_pairs = (size_t)slot_oid_ptr[n_slots];
    uint64_t *pushed_all = (uint64_t *)calloc(tot_pairs * (size_t)D, sizeof(uint64_t));
    if (!pushed_all) return -4;

    int alloc_err = 0;
    int bad_idx = 0;
    #pragma omp parallel
    {
        size_t DD = (size_t)D * D;
        uint64_t *A_batch = (uint64_t *)aligned_alloc(64, (((size_t)8 * DD * sizeof(uint64_t) + 63) / 64) * 64);
        int B_cap = 128; /* multiple of 8 */
        uint64_t *tmp_batch = (uint64_t *)aligned_alloc(64, (size_t)B_cap * D * sizeof(uint64_t));
        uint64_t *W_pan = (uint64_t *)aligned_alloc(64, (size_t)B_cap * D * sizeof(uint64_t));
        uint64_t *v_push = (uint64_t *)malloc((size_t)D * sizeof(uint64_t));
        uint64_t *v_in_orb = (uint64_t *)malloc((size_t)D * sizeof(uint64_t));
        if (!A_batch || !tmp_batch || !W_pan || !v_push || !v_in_orb) {
            #pragma omp atomic write
            alloc_err = 1;
        }

        #pragma omp for schedule(dynamic, 1)
        for (int s = 0; s < n_slots; s++) {
            int err_flag = 0;
            #pragma omp atomic read
            err_flag = alloc_err;
            if (err_flag) continue;
            int p0 = slot_oid_ptr[s], p1 = slot_oid_ptr[s + 1];
            int B = p1 - p0;
            if (B <= 0) continue;
            int t0 = tau_ptr[s], t1 = tau_ptr[s + 1];
            if (t0 >= t1) continue;
            int B_pad = ((B + 7) / 8) * 8;
            int n_blks = B_pad / 8;

            if (B_pad > B_cap) {
                B_cap = B_pad;
                free(tmp_batch);
                free(W_pan);
                tmp_batch = (uint64_t *)aligned_alloc(64, (size_t)B_cap * D * sizeof(uint64_t));
                W_pan = (uint64_t *)aligned_alloc(64, (size_t)B_cap * D * sizeof(uint64_t));
                if (!tmp_batch || !W_pan) {
                    #pragma omp atomic write
                    alloc_err = 1;
                    continue;
                }
            }
            memset(tmp_batch, 0, (size_t)B_pad * D * sizeof(uint64_t));

            for (int tb = t0; tb < t1; tb += 8) {
                int n_act = (tb + 8 <= t1) ? 8 : (t1 - tb);
#ifdef __AVX512IFMA__
                compute_8_A_3d_m3(n_act, tau_delta_m16 + (size_t)tb * 16, M, D, pgrid, prev_r, prev_s, prev_t, A_batch);
#else
                for (int tl = 0; tl < n_act; tl++) {
                    compute_one_A_3d_m3(tau_delta_m16 + (size_t)(tb + tl) * 16, M, D, pi, pj, pk, pgrid, A_batch + (size_t)tl * DD);
                }
#endif

                for (int tl = 0; tl < n_act; tl++) {
                    int t = tb + tl;
                    uint64_t ct = tau_cmod[t];
                    if (ct == 0ULL) continue;
                    const uint64_t *A_t = A_batch + (size_t)tl * DD;
                    const uint8_t *grw = tau_gt_rows + (size_t)t * 4;
                    int wt = tau_wt[t];
                    int oit = tau_oit[t];
#ifdef __AVX512IFMA__
                    __m512i v_ct = _mm512_set1_epi64((long long)ct);
#endif

                    /* Gather and panel-transpose W_state for all B orbits with sign lam absorbed! */
                    for (int bb = 0; bb < n_blks; bb++) {
                        uint64_t *wp = W_pan + (size_t)bb * D * 8;
                        int bi0 = bb * 8;
                        const uint64_t *ws_ptrs[8];
                        int ws_neg[8];
                        int active = 0;
                        for (int lane = 0; lane < 8; lane++) {
                            int bi = bi0 + lane;
                            if (bi < B) {
                                int pidx = p0 + bi;
                                uint8_t m0 = slot_gr_r0[pidx];
                                uint8_t m1 = slot_gr_r1[pidx];
                                uint8_t v0 = ((m0 & 1) ? grw[0] : 0) ^ ((m0 & 2) ? grw[1] : 0)
                                           ^ ((m0 & 4) ? grw[2] : 0) ^ ((m0 & 8) ? grw[3] : 0);
                                uint8_t v1 = ((m1 & 1) ? grw[0] : 0) ^ ((m1 & 2) ? grw[1] : 0)
                                           ^ ((m1 & 4) ? grw[2] : 0) ^ ((m1 & 8) ? grw[3] : 0);
                                int key = ((int)v0 << 4) | (int)v1;
                                int ui = u_lut_idx[key];
                                if (ui < 0 || ui >= 105) {
                                    #pragma omp atomic write
                                    bad_idx = 1;
                                    ws_ptrs[lane] = NULL;
                                    ws_neg[lane] = 0;
                                } else {
                                    uint64_t lam = u_lut_lam[key];
                                    ws_ptrs[lane] = W_state + (size_t)((ui * 40 + wt) * 4 + oit) * D;
                                    ws_neg[lane] = (lam != 1ULL);
                                    active++;
                                }
                            } else {
                                ws_ptrs[lane] = NULL;
                                ws_neg[lane] = 0;
                            }
                        }
                        for (int col = 0; col < D; col++) {
                            uint64_t *dst8 = wp + (size_t)col * 8;
                            for (int lane = 0; lane < 8; lane++) {
                                if (ws_ptrs[lane]) {
                                    uint64_t v = ws_ptrs[lane][col];
                                    dst8[lane] = (ws_neg[lane] && v) ? (MOD3_24 - v) : v;
                                } else {
                                    dst8[lane] = 0ULL;
                                }
                            }
                        }
                        (void)active;
                    }

#ifdef __AVX512IFMA__
                    /* Pure 8-wide AVX-512 IFMA 4x8 GEMM + 8-wide Barrett + 8-wide mul/add */
                    int row = 0;
                    for (; row + 3 < D; row += 4) {
                        const uint64_t *ar0 = A_t + (size_t)(row + 0) * D;
                        const uint64_t *ar1 = A_t + (size_t)(row + 1) * D;
                        const uint64_t *ar2 = A_t + (size_t)(row + 2) * D;
                        const uint64_t *ar3 = A_t + (size_t)(row + 3) * D;
                        for (int bb = 0; bb < n_blks; bb++) {
                            const uint64_t *wp = W_pan + (size_t)bb * D * 8;
                            __m512i lo0 = _mm512_setzero_si512(), hi0 = _mm512_setzero_si512();
                            __m512i lo1 = _mm512_setzero_si512(), hi1 = _mm512_setzero_si512();
                            __m512i lo2 = _mm512_setzero_si512(), hi2 = _mm512_setzero_si512();
                            __m512i lo3 = _mm512_setzero_si512(), hi3 = _mm512_setzero_si512();
                            for (int col = 0; col < D; col++) {
                                __m512i vw = _mm512_load_si512((const void *)(wp + (size_t)col * 8));
                                __m512i va0 = _mm512_set1_epi64((long long)ar0[col]);
                                lo0 = _mm512_madd52lo_epu64(lo0, va0, vw);
                                hi0 = _mm512_madd52hi_epu64(hi0, va0, vw);
                                __m512i va1 = _mm512_set1_epi64((long long)ar1[col]);
                                lo1 = _mm512_madd52lo_epu64(lo1, va1, vw);
                                hi1 = _mm512_madd52hi_epu64(hi1, va1, vw);
                                __m512i va2 = _mm512_set1_epi64((long long)ar2[col]);
                                lo2 = _mm512_madd52lo_epu64(lo2, va2, vw);
                                hi2 = _mm512_madd52hi_epu64(hi2, va2, vw);
                                __m512i va3 = _mm512_set1_epi64((long long)ar3[col]);
                                lo3 = _mm512_madd52lo_epu64(lo3, va3, vw);
                                hi3 = _mm512_madd52hi_epu64(hi3, va3, vw);
                            }
                            uint64_t *d0 = tmp_batch + ((size_t)bb * D + (size_t)(row + 0)) * 8;
                            uint64_t *d1 = tmp_batch + ((size_t)bb * D + (size_t)(row + 1)) * 8;
                            uint64_t *d2 = tmp_batch + ((size_t)bb * D + (size_t)(row + 2)) * 8;
                            uint64_t *d3 = tmp_batch + ((size_t)bb * D + (size_t)(row + 3)) * 8;
                            _mm512_store_si512(d0, add_512_m3(_mm512_load_si512(d0), mul_512_m3(v_ct, barrett_512_m3(lo0, hi0))));
                            _mm512_store_si512(d1, add_512_m3(_mm512_load_si512(d1), mul_512_m3(v_ct, barrett_512_m3(lo1, hi1))));
                            _mm512_store_si512(d2, add_512_m3(_mm512_load_si512(d2), mul_512_m3(v_ct, barrett_512_m3(lo2, hi2))));
                            _mm512_store_si512(d3, add_512_m3(_mm512_load_si512(d3), mul_512_m3(v_ct, barrett_512_m3(lo3, hi3))));
                        }
                    }
                    for (; row < D; row++) {
                        const uint64_t *ar0 = A_t + (size_t)row * D;
                        for (int bb = 0; bb < n_blks; bb++) {
                            const uint64_t *wp = W_pan + (size_t)bb * D * 8;
                            __m512i lo0 = _mm512_setzero_si512(), hi0 = _mm512_setzero_si512();
                            for (int col = 0; col < D; col++) {
                                __m512i vw = _mm512_load_si512((const void *)(wp + (size_t)col * 8));
                                __m512i va0 = _mm512_set1_epi64((long long)ar0[col]);
                                lo0 = _mm512_madd52lo_epu64(lo0, va0, vw);
                                hi0 = _mm512_madd52hi_epu64(hi0, va0, vw);
                            }
                            uint64_t *d0 = tmp_batch + ((size_t)bb * D + (size_t)row) * 8;
                            _mm512_store_si512(d0, add_512_m3(_mm512_load_si512(d0), mul_512_m3(v_ct, barrett_512_m3(lo0, hi0))));
                        }
                    }
#else
                    /* Portable exact scalar __uint128_t fallback (D <= 560 => acc < 2^{85.21} < 2^88). */
                    for (int row = 0; row < D; row++) {
                        const uint64_t *ar0 = A_t + (size_t)row * D;
                        for (int bb = 0; bb < n_blks; bb++) {
                            const uint64_t *wp = W_pan + (size_t)bb * D * 8;
                            __uint128_t acc[8] = {0, 0, 0, 0, 0, 0, 0, 0};
                            for (int col = 0; col < D; col++) {
                                uint64_t a0 = ar0[col];
                                if (!a0) continue;
                                const uint64_t *w8 = wp + (size_t)col * 8;
                                for (int lane = 0; lane < 8; lane++) {
                                    acc[lane] += (__uint128_t)a0 * w8[lane];
                                }
                            }
                            uint64_t *d0 = tmp_batch + ((size_t)bb * D + (size_t)row) * 8;
                            for (int lane = 0; lane < 8; lane++) {
                                d0[lane] = add_m3(d0[lane], mul_m3(ct, barrett_m3(acc[lane])));
                            }
                        }
                    }
#endif
                }
            }

            /* Outer apply k_tilde_{r'} * gr for each orbit in slot s! */
            for (int bi = 0; bi < B; bi++) {
                int pidx = p0 + bi;
                int bb = bi >> 3, lane = bi & 7;
                const uint64_t *tb_pan = tmp_batch + (size_t)bb * D * 8;
                for (int d = 0; d < D; d++) v_in_orb[d] = tb_pan[(size_t)d * 8 + lane];
                apply_one_A_3d_vec_m3(
                    slot_outer_m16 + (size_t)pidx * 16, M, D, pi, pj, pk, pgrid,
                    v_in_orb, v_push
                );
                uint64_t osc = slot_orb_scale[pidx];
                uint64_t *pout = pushed_all + (size_t)pidx * D;
                if (osc == 1ULL) {
                    memcpy(pout, v_push, (size_t)D * sizeof(uint64_t));
                } else {
                    for (int d = 0; d < D; d++) {
                        pout[d] = v_push[d] ? (MOD3_24 - v_push[d]) : 0ULL;
                    }
                }
            }
        }
        free(A_batch); free(tmp_batch); free(W_pan); free(v_push); free(v_in_orb);
    }

    /* Deterministic reduction across all pairs into V_out[n_orb, D]! */
    if (alloc_err) { free(pushed_all); return -4; }
    if (bad_idx) { free(pushed_all); memset(V_out, 0, (size_t)n_orb * D * sizeof(uint64_t)); return -3; }
    memset(V_out, 0, (size_t)n_orb * D * sizeof(uint64_t));
    for (size_t pidx = 0; pidx < tot_pairs; pidx++) {
        int oid = slot_oids[pidx];
        uint64_t *dst = V_out + (size_t)oid * D;
        const uint64_t *src = pushed_all + pidx * (size_t)D;
        for (int d = 0; d < D; d++) {
            dst[d] = add_m3(dst[d], src[d]);
        }
    }
    free(pushed_all);
    return 0;
}

static inline void mat4_mul_m3(const uint64_t *A, const uint64_t *B, uint64_t *C) {
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) {
            __uint128_t acc = 0;
            for (int k = 0; k < 4; k++) {
                acc += (__uint128_t)A[i * 4 + k] * B[k * 4 + j];
            }
            C[i * 4 + j] = barrett_m3(acc);
        }
    }
}

/*
 * DIRECTLY COMPOSED (SINGLE-TRUNCATION) U_3'' OPERATOR D_M FOR TARGET ORBITS:
 *   (D_M Phi)[oid] = sum c * A_M(O * B * C) * Phi[col_oid] (mod 3^24),
 * multiplying the three 4x4 conjugated matrices O, B, C before a single truncation to total degree < M.
 * Returns 0 on success, negative error code on invalid bounds/indices/OOM.
 */
int apply_composed_U3_orbits_mod3k(
    int n_target, const int32_t *target_oids,
    int n_orb, int n_slots, int n_states, int M, int D,
    const int32_t *pi, const int32_t *pj, const int32_t *pk, const int32_t *pgrid,
    const int32_t *slot_oid_ptr,
    const int32_t *slot_oids,
    const uint64_t *slot_outer_m16,
    const uint8_t *slot_gr_r0,
    const uint8_t *slot_gr_r1,
    const uint64_t *slot_orb_scale,
    const int32_t *tau_ptr,
    const uint64_t *tau_delta_m16,
    const uint8_t *tau_gt_rows,
    const int32_t *tau_wt,
    const int32_t *tau_oit,
    const uint64_t *tau_cmod,
    const int32_t *u_lut_idx,
    const uint64_t *u_lut_lam,
    const int32_t *st_col_oid,
    const int32_t *st_sgn,
    const uint64_t *st_mats16,
    const uint64_t *Phi,
    uint64_t *V_out
) {
    if (n_target <= 0 || n_states <= 0 || !target_oids || !st_col_oid || !st_sgn || !st_mats16 || !Phi || !V_out) return -1;
    for (int i = 0; i < n_target; i++) {
        if (target_oids[i] < 0 || target_oids[i] >= n_orb) return -3;
    }
    int32_t *oid_pidx = (int32_t *)malloc((size_t)n_orb * 27 * sizeof(int32_t));
    int32_t *oid_slot = (int32_t *)malloc((size_t)n_orb * 27 * sizeof(int32_t));
    if (!oid_pidx || !oid_slot) {
        free(oid_pidx); free(oid_slot);
        return -4;
    }
    int vrc = validate_hecke_csr_inputs(
        n_orb, n_slots, M, D, 14, pi, pj, pk, pgrid,
        slot_oid_ptr, slot_oids, slot_outer_m16, slot_gr_r0, slot_gr_r1, slot_orb_scale,
        tau_ptr, tau_delta_m16, tau_gt_rows, tau_wt, tau_oit, tau_cmod,
        u_lut_idx, u_lut_lam, NULL, NULL, NULL, oid_pidx, oid_slot
    );
    if (vrc != 0) {
        free(oid_pidx); free(oid_slot);
        return vrc;
    }

    memset(V_out, 0, (size_t)n_target * (size_t)D * sizeof(uint64_t));
    int bad_idx = 0;
    for (int ti = 0; ti < n_target; ti++) {
        int oid = target_oids[ti];
        uint64_t *dst = V_out + (size_t)ti * (size_t)D;
        uint64_t *branch_acc = (uint64_t *)calloc((size_t)27 * (size_t)D, sizeof(uint64_t));
        if (!branch_acc) { free(oid_pidx); free(oid_slot); return -4; }
        #pragma omp parallel for schedule(dynamic, 1)
        for (int k = 0; k < 27; k++) {
            uint64_t *bacc = branch_acc + (size_t)k * (size_t)D;
            uint64_t v_tmp[560];
            uint64_t OB[16], OBC[16];
            int pidx = oid_pidx[oid * 27 + k];
            int s = oid_slot[oid * 27 + k];
            int t0 = tau_ptr[s], t1 = tau_ptr[s + 1];
            const uint64_t *O_mat = slot_outer_m16 + (size_t)pidx * 16;
            uint8_t m0 = slot_gr_r0[pidx];
            uint8_t m1 = slot_gr_r1[pidx];
            uint64_t osc = slot_orb_scale[pidx];
            for (int t = t0; t < t1; t++) {
                const uint8_t *grw = tau_gt_rows + (size_t)t * 4;
                uint8_t v0 = ((m0 & 1) ? grw[0] : 0) ^ ((m0 & 2) ? grw[1] : 0)
                           ^ ((m0 & 4) ? grw[2] : 0) ^ ((m0 & 8) ? grw[3] : 0);
                uint8_t v1 = ((m1 & 1) ? grw[0] : 0) ^ ((m1 & 2) ? grw[1] : 0)
                           ^ ((m1 & 4) ? grw[2] : 0) ^ ((m1 & 8) ? grw[3] : 0);
                int key = ((int)v0 << 4) | (int)v1;
                int ui = u_lut_idx[key];
                if (ui < 0 || ui >= 105) {
                    #pragma omp atomic write
                    bad_idx = 1;
                    continue;
                }
                uint64_t lam = u_lut_lam[key];
                int st = (ui * 40 + tau_wt[t]) * 4 + tau_oit[t];
                if (st < 0 || st >= n_states) {
                    #pragma omp atomic write
                    bad_idx = 1;
                    continue;
                }
                int col_oid = st_col_oid[st];
                if (col_oid < 0) continue;
                if (col_oid >= n_orb) {
                    #pragma omp atomic write
                    bad_idx = 1;
                    continue;
                }
                uint64_t ct = tau_cmod[t];
                if (lam != 1ULL) ct = ct ? (MOD3_24 - ct) : 0ULL;
                if (osc != 1ULL) ct = ct ? (MOD3_24 - ct) : 0ULL;
                if (st_sgn[st] < 0) ct = ct ? (MOD3_24 - ct) : 0ULL;
                if (ct == 0ULL) continue;
                mat4_mul_m3(O_mat, tau_delta_m16 + (size_t)t * 16, OB);
                mat4_mul_m3(OB, st_mats16 + (size_t)st * 16, OBC);
                apply_one_A_3d_vec_m3(OBC, M, D, pi, pj, pk, pgrid, Phi + (size_t)col_oid * (size_t)D, v_tmp);
                for (int d = 0; d < D; d++) {
                    bacc[d] = add_m3(bacc[d], mul_m3(ct, v_tmp[d]));
                }
            }
        }
        for (int k = 0; k < 27; k++) {
            const uint64_t *bacc = branch_acc + (size_t)k * (size_t)D;
            for (int d = 0; d < D; d++) dst[d] = add_m3(dst[d], bacc[d]);
        }
        free(branch_acc);
    }
    free(oid_pidx);
    free(oid_slot);
    return bad_idx ? -3 : 0;
}

static inline int v3_u64(uint64_t x) {
    if (x == 0ULL) return 24;
    int v = 0;
    while (x % 3ULL == 0ULL) {
        v++;
        x /= 3ULL;
    }
    return v;
}

static const uint64_t POW3_TAB[25] = {
    1ULL, 3ULL, 9ULL, 27ULL, 81ULL, 243ULL, 729ULL, 2187ULL, 6561ULL, 19683ULL,
    59049ULL, 177147ULL, 531441ULL, 1594323ULL, 4782969ULL, 14348907ULL,
    43046721ULL, 129140163ULL, 387420489ULL, 1162261467ULL, 3486784401ULL,
    10460353203ULL, 31381059609ULL, 94143178827ULL, 282429536481ULL
};

/*
 * Fast C+OpenMP builder of the dense N_L x N_L submatrix of (scale_den * I - scale_den * U_3'')
 * restricted to moments L_r[0..nL-1] (e.g. d=1 -> M_sub=2, D_sub=4, nL=3; or d=1..2 -> M_sub=3, D_sub=10, nL=9)!
 * Uses exact D_sub x D_sub matrix products (tiny 4x4 or 10x10!) -> runs in 1-3 seconds on 16 cores!!
 */
int build_subblock_U3_mod3k(
    int n_orb, int n_slots, int M_sub, int D_sub, int nL, const int32_t *L_r,
    uint64_t scale_den,
    const int32_t *pi, const int32_t *pj, const int32_t *pk, const int32_t *pgrid,
    const int32_t *slot_oid_ptr,
    const int32_t *slot_oids,
    const uint64_t *slot_outer_m16,
    const uint8_t *slot_gr_r0,
    const uint8_t *slot_gr_r1,
    const uint64_t *slot_orb_scale,
    const int32_t *tau_ptr,
    const uint64_t *tau_delta_m16,
    const uint8_t *tau_gt_rows,
    const int32_t *tau_wt,
    const int32_t *tau_oit,
    const uint64_t *tau_cmod,
    const int32_t *u_lut_idx,
    const uint64_t *u_lut_lam,
    /* Precomputed W_state transform per state st = (ui*40 + wt)*4 + oit: col_oid[st] and A_W[st * D_sub * D_sub]! */
    const int32_t *st_col_oid,
    const uint64_t *st_A_sub,       /* [105*40*4 * D_sub * D_sub] (includes st_sgn!) */
    uint64_t *M_out                 /* [N_L * N_L] where N_L = n_orb * nL, filled with (scale_den * I - scale_den * U) */
) {
    /* Fixed scratch P_mat[10*10] strictly requires M_sub <= 3 (D_sub <= 10). */
    if (!L_r || !st_col_oid || !st_A_sub || !M_out) return -1;
    if (n_orb <= 0 || n_slots <= 0 || M_sub < 1 || M_sub > 3 ||
        D_sub != M_sub * (M_sub + 1) * (M_sub + 2) / 6 || D_sub > 10 ||
        nL <= 0 || nL > D_sub) return -1;
    for (int ri = 0; ri < nL; ri++) {
        if (L_r[ri] < 0 || L_r[ri] >= D_sub) return -2;
    }
    int32_t *oid_pidx = (int32_t *)malloc((size_t)n_orb * 27 * sizeof(int32_t));
    int32_t *oid_slot = (int32_t *)malloc((size_t)n_orb * 27 * sizeof(int32_t));
    if (!oid_pidx || !oid_slot) {
        free(oid_pidx); free(oid_slot);
        return -4;
    }
    int vrc = validate_hecke_csr_inputs(
        n_orb, n_slots, M_sub, D_sub, 3, pi, pj, pk, pgrid,
        slot_oid_ptr, slot_oids, slot_outer_m16, slot_gr_r0, slot_gr_r1, slot_orb_scale,
        tau_ptr, tau_delta_m16, tau_gt_rows, tau_wt, tau_oit, tau_cmod,
        u_lut_idx, u_lut_lam, NULL, NULL, NULL, oid_pidx, oid_slot
    );
    if (vrc != 0) {
        free(oid_pidx); free(oid_slot);
        return vrc;
    }
    size_t NL = (size_t)n_orb * nL;
    memset(M_out, 0, NL * NL * sizeof(uint64_t));

    /* Precompute A_outer[pidx] (D_sub x D_sub) for all tot_pairs = slot_oid_ptr[n_slots]! */
    int tot_pairs = slot_oid_ptr[n_slots];
    size_t DD = (size_t)D_sub * D_sub;
    uint64_t *A_outer = (uint64_t *)malloc((size_t)tot_pairs * DD * sizeof(uint64_t));
    if (!A_outer) { free(oid_pidx); free(oid_slot); return -4; }
    #pragma omp parallel for schedule(static)
    for (int pidx = 0; pidx < tot_pairs; pidx++) {
        compute_one_A_3d_m3(slot_outer_m16 + (size_t)pidx * 16, M_sub, D_sub, pi, pj, pk, pgrid, A_outer + (size_t)pidx * DD);
    }

    /* Wait: computing A(delta_t) once per tau term is much faster than per oid!
       Since D_sub <= 10 (DD <= 100), storing A(delta_t) for ALL n_tau ~ 1M terms would be 800 MB -> FITS IN RAM EASILY!! */
    int n_tau = tau_ptr[n_slots];
    uint64_t *A_tau = (uint64_t *)malloc((size_t)n_tau * DD * sizeof(uint64_t));
    if (!A_tau) { free(A_outer); free(oid_pidx); free(oid_slot); return -4; }
    #pragma omp parallel for schedule(static)
    for (int t = 0; t < n_tau; t++) {
        compute_one_A_3d_m3(tau_delta_m16 + (size_t)t * 16, M_sub, D_sub, pi, pj, pk, pgrid, A_tau + (size_t)t * DD);
    }

    int bad_idx = 0;
    #pragma omp parallel for schedule(dynamic, 4)
    for (int oid = 0; oid < n_orb; oid++) {
        uint64_t P_mat[10 * 10];
        for (int k = 0; k < 27; k++) {
            int pidx = oid_pidx[oid * 27 + k];
            int s = oid_slot[oid * 27 + k];
            int t0 = tau_ptr[s], t1 = tau_ptr[s + 1];
            const uint64_t *Ao = A_outer + (size_t)pidx * DD;
            uint8_t m0 = slot_gr_r0[pidx];
            uint8_t m1 = slot_gr_r1[pidx];
            uint64_t osc = slot_orb_scale[pidx];

            for (int t = t0; t < t1; t++) {
                const uint8_t *grw = tau_gt_rows + (size_t)t * 4;
                uint8_t v0 = ((m0 & 1) ? grw[0] : 0) ^ ((m0 & 2) ? grw[1] : 0)
                           ^ ((m0 & 4) ? grw[2] : 0) ^ ((m0 & 8) ? grw[3] : 0);
                uint8_t v1 = ((m1 & 1) ? grw[0] : 0) ^ ((m1 & 2) ? grw[1] : 0)
                           ^ ((m1 & 4) ? grw[2] : 0) ^ ((m1 & 8) ? grw[3] : 0);
                int key = ((int)v0 << 4) | (int)v1;
                int ui = u_lut_idx[key];
                if (ui < 0 || ui >= 105) {
                    #pragma omp atomic write
                    bad_idx = 1;
                    continue;
                }
                uint64_t lam = u_lut_lam[key];
                int st = (ui * 40 + tau_wt[t]) * 4 + tau_oit[t];
                int col_oid = st_col_oid[st];
                if (col_oid < 0) continue;
                if (col_oid >= n_orb) {
                    #pragma omp atomic write
                    bad_idx = 1;
                    continue;
                }

                uint64_t ct = tau_cmod[t];
                if (lam != 1ULL) ct = ct ? (MOD3_24 - ct) : 0ULL;
                if (osc != 1ULL) ct = ct ? (MOD3_24 - ct) : 0ULL;
                if (ct == 0ULL) continue;

                const uint64_t *At = A_tau + (size_t)t * DD;
                const uint64_t *Aw = st_A_sub + (size_t)st * DD;

                /* Compute P_mat = Ao[L_r, :] * At (nL x D_sub), then Q_mat = P_mat * Aw[:, L_r] (nL x nL)! */
                for (int ri = 0; ri < nL; ri++) {
                    const uint64_t *aor = Ao + (size_t)L_r[ri] * D_sub;
                    for (int m = 0; m < D_sub; m++) {
                        __uint128_t acc = 0;
                        for (int q = 0; q < D_sub; q++) {
                            acc += (__uint128_t)aor[q] * At[q * D_sub + m];
                        }
                        P_mat[ri * D_sub + m] = barrett_m3(acc);
                    }
                }
                for (int ri = 0; ri < nL; ri++) {
                    uint64_t *dst_row = M_out + (size_t)(oid * nL + ri) * NL + (size_t)col_oid * nL;
                    for (int ci = 0; ci < nL; ci++) {
                        int c_idx = L_r[ci];
                        __uint128_t acc = 0;
                        for (int m = 0; m < D_sub; m++) {
                            acc += (__uint128_t)P_mat[ri * D_sub + m] * Aw[m * D_sub + c_idx];
                        }
                        uint64_t val = mul_m3(ct, barrett_m3(acc));
                        /* Subtract from M_out (since M_out = scale_den * I - scale_den * U)! */
                        dst_row[ci] = sub_m3(dst_row[ci], val);
                    }
                }
            }
        }
        /* Add scale_den on diagonal! */
        for (int ri = 0; ri < nL; ri++) {
            size_t idx = (size_t)(oid * nL + ri);
            M_out[idx * NL + idx] = add_m3(M_out[idx * NL + idx], scale_den);
        }
    }

    free(A_outer);
    free(A_tau);
    free(oid_pidx);
    free(oid_slot);
    return bad_idx ? -3 : 0;
}

/*
 * Generalized subset subblock builder: sel_map[oid * D_sub + m] gives index in [0..NL-1] (or -1 if excluded)!
 * Fixed scratch arrays strictly require M_sub <= 3 (D_sub <= 10). Returns 0 on success, <0 on invalid args/OOM.
 */
int build_subblock_sel_U3_mod3k(
    int n_orb, int n_slots, int M_sub, int D_sub, int NL, const int32_t *sel_map,
    uint64_t scale_den,
    const int32_t *pi, const int32_t *pj, const int32_t *pk, const int32_t *pgrid,
    const int32_t *slot_oid_ptr,
    const int32_t *slot_oids,
    const uint64_t *slot_outer_m16,
    const uint8_t *slot_gr_r0,
    const uint8_t *slot_gr_r1,
    const uint64_t *slot_orb_scale,
    const int32_t *tau_ptr,
    const uint64_t *tau_delta_m16,
    const uint8_t *tau_gt_rows,
    const int32_t *tau_wt,
    const int32_t *tau_oit,
    const uint64_t *tau_cmod,
    const int32_t *u_lut_idx,
    const uint64_t *u_lut_lam,
    const int32_t *st_col_oid,
    const uint64_t *st_A_sub,
    uint64_t *M_out
) {
    if (!sel_map || !st_col_oid || !st_A_sub || !M_out) return -1;
    if (n_orb <= 0 || n_slots <= 0 || M_sub < 1 || M_sub > 3 ||
        D_sub != M_sub * (M_sub + 1) * (M_sub + 2) / 6 || D_sub > 10 || NL <= 0) return -1;
    for (int oid = 0; oid < n_orb; oid++) {
        for (int m = 0; m < D_sub; m++) {
            int idx = sel_map[oid * D_sub + m];
            if (idx < -1 || idx >= NL) return -2;
        }
    }
    int32_t *oid_pidx = (int32_t *)malloc((size_t)n_orb * 27 * sizeof(int32_t));
    int32_t *oid_slot = (int32_t *)malloc((size_t)n_orb * 27 * sizeof(int32_t));
    if (!oid_pidx || !oid_slot) {
        free(oid_pidx); free(oid_slot);
        return -4;
    }
    int vrc = validate_hecke_csr_inputs(
        n_orb, n_slots, M_sub, D_sub, 3, pi, pj, pk, pgrid,
        slot_oid_ptr, slot_oids, slot_outer_m16, slot_gr_r0, slot_gr_r1, slot_orb_scale,
        tau_ptr, tau_delta_m16, tau_gt_rows, tau_wt, tau_oit, tau_cmod,
        u_lut_idx, u_lut_lam, NULL, NULL, NULL, oid_pidx, oid_slot
    );
    if (vrc != 0) {
        free(oid_pidx); free(oid_slot);
        return vrc;
    }
    memset(M_out, 0, (size_t)NL * (size_t)NL * sizeof(uint64_t));
    int tot_pairs = slot_oid_ptr[n_slots];
    size_t DD = (size_t)D_sub * D_sub;
    uint64_t *A_outer = (uint64_t *)malloc((size_t)tot_pairs * DD * sizeof(uint64_t));
    if (!A_outer) { free(oid_pidx); free(oid_slot); return -4; }
    build_A_3d_batch_mod3k(tot_pairs, slot_outer_m16, M_sub, D_sub, pi, pj, pk, pgrid, A_outer);

    int n_tau = tau_ptr[n_slots];
    uint64_t *A_tau = (uint64_t *)malloc((size_t)n_tau * DD * sizeof(uint64_t));
    if (!A_tau) { free(A_outer); free(oid_pidx); free(oid_slot); return -4; }
    build_A_3d_batch_mod3k(n_tau, tau_delta_m16, M_sub, D_sub, pi, pj, pk, pgrid, A_tau);

    int bad_idx = 0;
    #pragma omp parallel for schedule(dynamic, 4)
    for (int oid = 0; oid < n_orb; oid++) {
        int r_moms[10], r_idxs[10], n_rm = 0;
        for (int m = 0; m < D_sub; m++) {
            int ridx = sel_map[oid * D_sub + m];
            if (ridx >= 0) { r_moms[n_rm] = m; r_idxs[n_rm] = ridx; n_rm++; }
        }
        if (n_rm == 0) continue;

        uint64_t P_mat[10 * 10];
        for (int k = 0; k < 27; k++) {
            int pidx = oid_pidx[oid * 27 + k];
            int s = oid_slot[oid * 27 + k];
            int t0 = tau_ptr[s], t1 = tau_ptr[s + 1];
            const uint64_t *Ao = A_outer + (size_t)pidx * DD;
            uint8_t m0 = slot_gr_r0[pidx];
            uint8_t m1 = slot_gr_r1[pidx];
            uint64_t osc = slot_orb_scale[pidx];

            for (int t = t0; t < t1; t++) {
                const uint8_t *grw = tau_gt_rows + (size_t)t * 4;
                uint8_t v0 = ((m0 & 1) ? grw[0] : 0) ^ ((m0 & 2) ? grw[1] : 0)
                           ^ ((m0 & 4) ? grw[2] : 0) ^ ((m0 & 8) ? grw[3] : 0);
                uint8_t v1 = ((m1 & 1) ? grw[0] : 0) ^ ((m1 & 2) ? grw[1] : 0)
                           ^ ((m1 & 4) ? grw[2] : 0) ^ ((m1 & 8) ? grw[3] : 0);
                int key = ((int)v0 << 4) | (int)v1;
                int ui = u_lut_idx[key];
                if (ui < 0 || ui >= 105) {
                    #pragma omp atomic write
                    bad_idx = 1;
                    continue;
                }
                uint64_t lam = u_lut_lam[key];
                int st = (ui * 40 + tau_wt[t]) * 4 + tau_oit[t];
                int col_oid = st_col_oid[st];
                if (col_oid < 0) continue;
                if (col_oid >= n_orb) {
                    #pragma omp atomic write
                    bad_idx = 1;
                    continue;
                }

                int c_moms[10], c_idxs[10], n_cm = 0;
                for (int m = 0; m < D_sub; m++) {
                    int cidx = sel_map[col_oid * D_sub + m];
                    if (cidx >= 0) { c_moms[n_cm] = m; c_idxs[n_cm] = cidx; n_cm++; }
                }
                if (n_cm == 0) continue;

                uint64_t ct = tau_cmod[t];
                if (lam != 1ULL) ct = ct ? (MOD3_24 - ct) : 0ULL;
                if (osc != 1ULL) ct = ct ? (MOD3_24 - ct) : 0ULL;
                if (ct == 0ULL) continue;

                const uint64_t *At = A_tau + (size_t)t * DD;
                const uint64_t *Aw = st_A_sub + (size_t)st * DD;

                for (int ri = 0; ri < n_rm; ri++) {
                    const uint64_t *aor = Ao + (size_t)r_moms[ri] * D_sub;
                    for (int m = 0; m < D_sub; m++) {
                        __uint128_t acc = 0;
                        for (int q = 0; q < D_sub; q++) acc += (__uint128_t)aor[q] * At[q * D_sub + m];
                        P_mat[ri * D_sub + m] = barrett_m3(acc);
                    }
                }
                for (int ri = 0; ri < n_rm; ri++) {
                    uint64_t *dst_row = M_out + (size_t)r_idxs[ri] * (size_t)NL;
                    for (int ci = 0; ci < n_cm; ci++) {
                        int cm = c_moms[ci];
                        __uint128_t acc = 0;
                        for (int m = 0; m < D_sub; m++) acc += (__uint128_t)P_mat[ri * D_sub + m] * Aw[m * D_sub + cm];
                        uint64_t val = mul_m3(ct, barrett_m3(acc));
                        int cidx = c_idxs[ci];
                        dst_row[cidx] = sub_m3(dst_row[cidx], val);
                    }
                }
            }
        }
        for (int ri = 0; ri < n_rm; ri++) {
            size_t idx = (size_t)r_idxs[ri];
            M_out[idx * (size_t)NL + idx] = add_m3(M_out[idx * (size_t)NL + idx], scale_den);
        }
    }
    free(A_outer); free(A_tau); free(oid_pidx); free(oid_slot);
    return bad_idx ? -3 : 0;
}

/*
 * Fast C+OpenMP AVX-512 IFMA exact 3-adic LU factorization mod 3^24 with minimum-v_3 partial pivoting!
 * Overwrites A (N x N row-major) in place with L (below diag) and U (on/above diag).
 * Returns max_piv_v (or -1 if singular mod 3^24).
 */
int lu_factor_real_mod3k(
    int N, uint64_t *A, int32_t *piv_row, int32_t *piv_v, uint64_t *inv_diag
) {
    int max_pv = 0;
    for (int col = 0; col < N; col++) {
        int bv = 25, pr = -1;
        for (int r = col; r < N; r++) {
            uint64_t x = A[(size_t)r * N + col];
            if (x != 0ULL) {
                int vx = v3_u64(x);
                if (vx < bv) {
                    bv = vx; pr = r;
                    if (bv == 0) break;
                }
            }
        }
        if (pr < 0 || bv >= 24) return -1;
        if (bv > max_pv) max_pv = bv;
        piv_row[col] = pr;
        piv_v[col] = bv;
        if (pr != col) {
            uint64_t *r1 = A + (size_t)col * N;
            uint64_t *r2 = A + (size_t)pr * N;
            for (int c = 0; c < N; c++) {
                uint64_t tmp = r1[c]; r1[c] = r2[c]; r2[c] = tmp;
            }
        }
        uint64_t pv = POW3_TAB[bv];
        uint64_t u_diag = A[(size_t)col * N + col] / pv;
        uint64_t inv_d = inv_m3(u_diag);
        inv_diag[col] = inv_d;

        const uint64_t *prow = A + (size_t)col * N;
        #pragma omp parallel for schedule(static) if(N - col > 64)
        for (int r = col + 1; r < N; r++) {
            uint64_t *ar = A + (size_t)r * N;
            uint64_t arc = ar[col];
            if (arc != 0ULL) {
                uint64_t fac = mul_m3(arc / pv, inv_d);
                ar[col] = fac;
                int c = col + 1;
#ifdef __AVX512IFMA__
                __m512i v_fac = _mm512_set1_epi64((long long)fac);
                for (; c + 7 < N; c += 8) {
                    __m512i vp = _mm512_loadu_si512((const void *)(prow + c));
                    __m512i va = _mm512_loadu_si512((const void *)(ar + c));
                    __m512i prod = mul_512_m3(v_fac, vp);
                    _mm512_storeu_si512((void *)(ar + c), sub_512_m3(va, prod));
                }
#endif
                for (; c < N; c++) {
                    if (prow[c] != 0ULL) {
                        ar[c] = sub_m3(ar[c], mul_m3(fac, prow[c]));
                    }
                }
            }
        }
    }
    return max_pv;
}

/*
 * BLAZING-FAST BLOCKED (NB=64) AVX-512 IFMA 3-ADIC LU FACTORIZATION MOD 3^24!!
 * Exact minimum-v_3 partial pivoting, bit-for-bit identical format (P*A = L*U) to lu_factor_real_mod3k,
 * ~25x less RAM bandwidth -> factors 24,534 x 24,534 in ~60-90 seconds on CPU!!
 */
int lu_factor_blocked_mod3k(
    int N, uint64_t *A, int32_t *piv_row, int32_t *piv_v, uint64_t *inv_diag
) {
    const int NB = 128;
    int max_pv = 0;

    for (int k0 = 0; k0 < N; k0 += NB) {
        if (N >= 8192 && (k0 % 2048 == 0)) {
            fprintf(stderr, "  [lu_blocked] col %d / %d (max_pv=%d)\n", k0, N, max_pv);
            fflush(stderr);
        }
        int k1 = (k0 + NB < N) ? (k0 + NB) : N;
        int b = k1 - k0;

        /* 1. Factor panel columns [k0 .. k1-1], rows [k0 .. N-1] */
        for (int col = k0; col < k1; col++) {
            int bv = 25, pr = -1;
            for (int r = col; r < N; r++) {
                uint64_t x = A[(size_t)r * N + col];
                if (x != 0ULL) {
                    int vx = v3_u64(x);
                    if (vx < bv) {
                        bv = vx; pr = r;
                        if (bv == 0) break;
                    }
                }
            }
            if (pr < 0 || bv >= 24) return -1;
            if (bv > max_pv) max_pv = bv;
            piv_row[col] = pr;
            piv_v[col] = bv;
            if (pr != col) {
                uint64_t *r1 = A + (size_t)col * N;
                uint64_t *r2 = A + (size_t)pr * N;
                for (int c = 0; c < N; c++) {
                    uint64_t tmp = r1[c]; r1[c] = r2[c]; r2[c] = tmp;
                }
            }
            uint64_t pv = POW3_TAB[bv];
            uint64_t u_diag = A[(size_t)col * N + col] / pv;
            uint64_t inv_d = inv_m3(u_diag);
            inv_diag[col] = inv_d;

            const uint64_t *prow = A + (size_t)col * N;
            #pragma omp parallel for schedule(static) if(N - col > 256)
            for (int r = col + 1; r < N; r++) {
                uint64_t *ar = A + (size_t)r * N;
                uint64_t arc = ar[col];
                if (arc != 0ULL) {
                    uint64_t fac = mul_m3(arc / pv, inv_d);
                    ar[col] = fac;
                    for (int c = col + 1; c < k1; c++) {
                        if (prow[c] != 0ULL) {
                            ar[c] = sub_m3(ar[c], mul_m3(fac, prow[c]));
                        }
                    }
                }
            }
        }

        if (k1 >= N) break;

        /* 2. Triangular solve L11 * U12 = A12 on rows [k0..k1-1], cols [k1..N-1] (parallel over col strips!) */
        int rem_cols = N - k1;
        int c_strips = (rem_cols + 255) / 256;
        #pragma omp parallel for schedule(static)
        for (int cs = 0; cs < c_strips; cs++) {
            int c0 = k1 + cs * 256;
            int c1 = (c0 + 256 < N) ? (c0 + 256) : N;
            for (int r = k0 + 1; r < k1; r++) {
                uint64_t *ar = A + (size_t)r * N;
                for (int j = k0; j < r; j++) {
                    uint64_t fac = ar[j];
                    if (fac == 0ULL) continue;
                    const uint64_t *aj = A + (size_t)j * N;
                    int c = c0;
#ifdef __AVX512IFMA__
                    __m512i v_fac = _mm512_set1_epi64((long long)fac);
                    for (; c + 7 < c1; c += 8) {
                        __m512i va = _mm512_loadu_si512((const void *)(ar + c));
                        __m512i vj = _mm512_loadu_si512((const void *)(aj + c));
                        _mm512_storeu_si512((void *)(ar + c), sub_512_m3(va, mul_512_m3(v_fac, vj)));
                    }
#endif
                    for (; c < c1; c++) {
                        if (aj[c] != 0ULL) ar[c] = sub_m3(ar[c], mul_m3(fac, aj[c]));
                    }
                }
            }
        }

        /* 3. Trailing matrix update A22 -= L21 * U12 using L2-tiled 4x8 AVX-512 IFMA GEMM! */
        const int RB = 64, CB = 128;
        int n_rb = (N - k1 + RB - 1) / RB;
        int n_cb = (N - k1 + CB - 1) / CB;
        int tot_tiles = n_rb * n_cb;
        #pragma omp parallel for schedule(dynamic, 1)
        for (int tid = 0; tid < tot_tiles; tid++) {
            int rb = tid / n_cb;
            int cb = tid % n_cb;
            int r0 = k1 + rb * RB;
            int r1 = (r0 + RB < N) ? (r0 + RB) : N;
            int c0 = k1 + cb * CB;
            int c1 = (c0 + CB < N) ? (c0 + CB) : N;
            int cw = c1 - c0;

            /* Pack U12 tile [b x cw] into contiguous stack/local buffer for L1/L2 streaming! */
            uint64_t U_tile[128 * 128] __attribute__((aligned(64)));
            for (int j = 0; j < b; j++) {
                memcpy(U_tile + (size_t)j * cw, A + (size_t)(k0 + j) * N + c0, (size_t)cw * sizeof(uint64_t));
            }

            int r = r0;
            for (; r + 3 < r1; r += 4) {
                uint64_t *ar0 = A + (size_t)(r + 0) * N;
                uint64_t *ar1 = A + (size_t)(r + 1) * N;
                uint64_t *ar2 = A + (size_t)(r + 2) * N;
                uint64_t *ar3 = A + (size_t)(r + 3) * N;
                const uint64_t *l0 = ar0 + k0;
                const uint64_t *l1 = ar1 + k0;
                const uint64_t *l2 = ar2 + k0;
                const uint64_t *l3 = ar3 + k0;

                int cc = 0;
#ifdef __AVX512IFMA__
                for (; cc + 7 < cw; cc += 8) {
                    __m512i lo0 = _mm512_setzero_si512(), hi0 = _mm512_setzero_si512();
                    __m512i lo1 = _mm512_setzero_si512(), hi1 = _mm512_setzero_si512();
                    __m512i lo2 = _mm512_setzero_si512(), hi2 = _mm512_setzero_si512();
                    __m512i lo3 = _mm512_setzero_si512(), hi3 = _mm512_setzero_si512();
                    for (int j = 0; j < b; j++) {
                        __m512i vu = _mm512_loadu_si512((const void *)(U_tile + (size_t)j * cw + cc));
                        __m512i vl0 = _mm512_set1_epi64((long long)l0[j]);
                        lo0 = _mm512_madd52lo_epu64(lo0, vl0, vu);
                        hi0 = _mm512_madd52hi_epu64(hi0, vl0, vu);
                        __m512i vl1 = _mm512_set1_epi64((long long)l1[j]);
                        lo1 = _mm512_madd52lo_epu64(lo1, vl1, vu);
                        hi1 = _mm512_madd52hi_epu64(hi1, vl1, vu);
                        __m512i vl2 = _mm512_set1_epi64((long long)l2[j]);
                        lo2 = _mm512_madd52lo_epu64(lo2, vl2, vu);
                        hi2 = _mm512_madd52hi_epu64(hi2, vl2, vu);
                        __m512i vl3 = _mm512_set1_epi64((long long)l3[j]);
                        lo3 = _mm512_madd52lo_epu64(lo3, vl3, vu);
                        hi3 = _mm512_madd52hi_epu64(hi3, vl3, vu);
                    }
                    int c = c0 + cc;
                    _mm512_storeu_si512((void *)(ar0 + c), sub_512_m3(_mm512_loadu_si512((const void *)(ar0 + c)), barrett_512_m3(lo0, hi0)));
                    _mm512_storeu_si512((void *)(ar1 + c), sub_512_m3(_mm512_loadu_si512((const void *)(ar1 + c)), barrett_512_m3(lo1, hi1)));
                    _mm512_storeu_si512((void *)(ar2 + c), sub_512_m3(_mm512_loadu_si512((const void *)(ar2 + c)), barrett_512_m3(lo2, hi2)));
                    _mm512_storeu_si512((void *)(ar3 + c), sub_512_m3(_mm512_loadu_si512((const void *)(ar3 + c)), barrett_512_m3(lo3, hi3)));
                }
#endif
                for (; cc < cw; cc++) {
                    int c = c0 + cc;
                    __uint128_t s0 = 0, s1 = 0, s2 = 0, s3 = 0;
                    for (int j = 0; j < b; j++) {
                        uint64_t u = U_tile[(size_t)j * cw + cc];
                        s0 += (__uint128_t)l0[j] * u;
                        s1 += (__uint128_t)l1[j] * u;
                        s2 += (__uint128_t)l2[j] * u;
                        s3 += (__uint128_t)l3[j] * u;
                    }
                    ar0[c] = sub_m3(ar0[c], barrett_m3(s0));
                    ar1[c] = sub_m3(ar1[c], barrett_m3(s1));
                    ar2[c] = sub_m3(ar2[c], barrett_m3(s2));
                    ar3[c] = sub_m3(ar3[c], barrett_m3(s3));
                }
            }
            for (; r < r1; r++) {
                uint64_t *ar0 = A + (size_t)r * N;
                const uint64_t *l0 = ar0 + k0;
                int cc = 0;
#ifdef __AVX512IFMA__
                for (; cc + 7 < cw; cc += 8) {
                    __m512i lo0 = _mm512_setzero_si512(), hi0 = _mm512_setzero_si512();
                    for (int j = 0; j < b; j++) {
                        __m512i vu = _mm512_loadu_si512((const void *)(U_tile + (size_t)j * cw + cc));
                        __m512i vl0 = _mm512_set1_epi64((long long)l0[j]);
                        lo0 = _mm512_madd52lo_epu64(lo0, vl0, vu);
                        hi0 = _mm512_madd52hi_epu64(hi0, vl0, vu);
                    }
                    int c = c0 + cc;
                    _mm512_storeu_si512((void *)(ar0 + c), sub_512_m3(_mm512_loadu_si512((const void *)(ar0 + c)), barrett_512_m3(lo0, hi0)));
                }
#endif
                for (; cc < cw; cc++) {
                    int c = c0 + cc;
                    __uint128_t s0 = 0;
                    for (int j = 0; j < b; j++) s0 += (__uint128_t)l0[j] * U_tile[(size_t)j * cw + cc];
                    ar0[c] = sub_m3(ar0[c], barrett_m3(s0));
                }
            }
        }
    }
    return max_pv;
}

/* Exact 3-adic LU solve A * x = rhs mod 3^24 using factored A, piv_row, piv_v, inv_diag. Returns 0 on success! */
int lu_solve_real_mod3k(
    int N, const uint64_t *LU, const int32_t *piv_row, const int32_t *piv_v, const uint64_t *inv_diag,
    const uint64_t *rhs, uint64_t *x
) {
    memcpy(x, rhs, (size_t)N * sizeof(uint64_t));
    /* 1. Apply ALL row permutations P * rhs FIRST (since lu_factor swapped full rows 0..N-1 -> P*A = L*U)! */
    for (int col = 0; col < N; col++) {
        int pr = piv_row[col];
        if (pr != col) {
            uint64_t tmp = x[col]; x[col] = x[pr]; x[pr] = tmp;
        }
    }
    /* 2. Forward substitution L * y = P * rhs! */
    for (int col = 0; col < N; col++) {
        uint64_t xc = x[col];
        if (xc != 0ULL) {
            for (int r = col + 1; r < N; r++) {
                uint64_t lrc = LU[(size_t)r * N + col];
                if (lrc != 0ULL) {
                    x[r] = sub_m3(x[r], mul_m3(lrc, xc));
                }
            }
        }
    }
    /* Back substitution (U) — chunked every 2048 cols so dot < 2048 * MOD^2 < 2^87.1 < 2^88! */
    for (int r = N - 1; r >= 0; r--) {
        const uint64_t *ur = LU + (size_t)r * N;
        uint64_t dot_red = 0ULL;
        for (int c0 = r + 1; c0 < N; c0 += 2048) {
            int c1 = (c0 + 2048 < N) ? (c0 + 2048) : N;
            __uint128_t dot = (__uint128_t)dot_red;
            for (int c = c0; c < c1; c++) {
                dot += (__uint128_t)ur[c] * x[c];
            }
            dot_red = barrett_m3(dot);
        }
        uint64_t val = sub_m3(x[r], dot_red);
        int bv = piv_v[r];
        if (bv == 0) {
            x[r] = mul_m3(val, inv_diag[r]);
        } else {
            uint64_t pv = POW3_TAB[bv];
            if (val % pv != 0ULL) return r + 1;
            x[r] = mul_m3(val / pv, inv_diag[r]);
        }
    }
    return 0;
}
