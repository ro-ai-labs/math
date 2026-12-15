#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>

static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t mod) {
    return (uint64_t)(((__uint128_t)a * (__uint128_t)b) % mod);
}

static inline uint64_t addmod(uint64_t a, uint64_t b, uint64_t mod) {
    uint64_t s = a + b;
    return s >= mod ? s - mod : s;
}

static inline uint64_t submod(uint64_t a, uint64_t b, uint64_t mod) {
    return a >= b ? a - b : a + mod - b;
}

static inline uint64_t norm_i64(int64_t x, uint64_t mod) {
    int64_t r = x % (int64_t)mod;
    return (uint64_t)(r < 0 ? r + (int64_t)mod : r);
}

/* Compute (P * (c0 + c1*x + c2*y)) / (m00 + m01*x + m02*y) mod MOD,
 * where P and Q are M x M arrays (only r+s < M used), ia = m00^{-1} mod MOD. */
static inline void poly_step(
    const uint64_t *P, uint64_t *Q, int M,
    uint64_t c0, uint64_t c1, uint64_t c2,
    uint64_t m01, uint64_t m02, uint64_t ia, uint64_t mod
) {
    for (int d = 0; d < M; d++) {
        for (int r = 0; r <= d; r++) {
            int s = d - r;
            int idx = r * M + s;
            uint64_t t = mulmod(c0, P[idx], mod);
            if (r > 0) t = addmod(t, mulmod(c1, P[(r - 1) * M + s], mod), mod);
            if (s > 0) t = addmod(t, mulmod(c2, P[r * M + (s - 1)], mod), mod);
            if (r > 0) t = submod(t, mulmod(m01, Q[(r - 1) * M + s], mod), mod);
            if (s > 0) t = submod(t, mulmod(m02, Q[r * M + (s - 1)], mod), mod);
            Q[idx] = mulmod(t, ia, mod);
        }
    }
}

/* Compute A(M_k) of shape (D, D) mod MOD for a single D3-conjugated matrix m[9] and ia = m00^{-1} mod MOD. */
static void compute_one_A(
    const uint64_t *m, uint64_t ia, int M, int D,
    const int32_t *pi, const int32_t *pj, const int32_t *pidx_grid,
    uint64_t mod, uint64_t *A_out
) {
    uint64_t P_i0[32 * 32];
    uint64_t P_cur[32 * 32];
    uint64_t P_nxt[32 * 32];
    int sz = M * M;
    uint64_t m01 = m[1], m02 = m[2];
    uint64_t m10 = m[3], m11 = m[4], m12 = m[5];
    uint64_t m20 = m[6], m21 = m[7], m22 = m[8];

    memset(P_i0, 0, sz * sizeof(uint64_t));
    P_i0[0] = 1;

    for (int i = 0; i < M; i++) {
        if (i > 0) {
            poly_step(P_i0, P_nxt, M, m10, m11, m12, m01, m02, ia, mod);
            memcpy(P_i0, P_nxt, sz * sizeof(uint64_t));
        }
        memcpy(P_cur, P_i0, sz * sizeof(uint64_t));
        for (int j = 0; j < M - i; j++) {
            if (j > 0) {
                poly_step(P_cur, P_nxt, M, m20, m21, m22, m01, m02, ia, mod);
                memcpy(P_cur, P_nxt, sz * sizeof(uint64_t));
            }
            int row = pidx_grid[i * M + j];
            uint64_t *dst = A_out + (size_t)row * D;
            for (int c = 0; c < D; c++) {
                dst[c] = P_cur[pi[c] * M + pj[c]];
            }
        }
    }
}

/* Batch test / evaluation of A(M) for N_m matrices -> out[N_m * D * D]
 * Requires 1 <= M <= 32, D == M*(M+1)/2, mod > 0, and entries < mod. */
void build_A_batch_mod3k(
    int N_m, const uint64_t *mats9, const uint64_t *ias,
    int M, int D, const int32_t *pi, const int32_t *pj, const int32_t *pidx_grid,
    uint64_t mod, uint64_t *out
) {
    if (N_m <= 0 || M < 1 || M > 32 || D != M * (M + 1) / 2 || mod == 0) return;
    #pragma omp parallel for schedule(static)
    for (int k = 0; k < N_m; k++) {
        compute_one_A(mats9 + (size_t)k * 9, ias[k], M, D, pi, pj, pidx_grid, mod, out + (size_t)k * D * D);
    }
}

/*
 * Build aggregated orbit blocks directly in parallel over orbits oi = 0..n_orb-1!
 * Each orbit oi has terms t in [orb_ptr[oi], orb_ptr[oi+1]):
 *   matrix mats9[t*9..t*9+8], inv ias[t], target slot blk_slot[t] (global block index in 0..n_blocks-1),
 *   and scalar coeff c_re[t] (and optionally c_im[t] if is_complex != 0).
 * Wait: if multiple terms in the SAME orbit share the same matrix, we group by unique matrix per orbit:
 *   For each unique matrix u in [umat_ptr[oi], umat_ptr[oi+1]):
 *     compute A_u once, then for each term t in [uterm_ptr[u], uterm_ptr[u+1]):
 *       B_re[blk_slot[t]] += c_re[t] * A_u  (mod MOD)
 *       (and B_im[blk_slot[t]] += c_im[t] * A_u if is_complex)
 * Notice each orbit oi writes ONLY to its own disjoint range of blk_slot[t] -> ZERO locks, 100% parallel!!
 */
void build_orbit_blocks_mod3k(
    int n_orb, int M, int D, uint64_t mod, int is_complex,
    const int32_t *pi, const int32_t *pj, const int32_t *pidx_grid,
    const int32_t *umat_ptr, const uint64_t *umats9, const uint64_t *uias,
    const int32_t *uterm_ptr, const int32_t *term_slot,
    const uint64_t *term_cre, const uint64_t *term_cim,
    uint64_t *B_re, uint64_t *B_im
) {
    if (n_orb <= 0 || M < 1 || M > 32 || D != M * (M + 1) / 2 || mod == 0) return;
    size_t DD = (size_t)D * D;
    int max_threads = omp_get_max_threads();
    uint64_t *A_pool = (uint64_t *)malloc((size_t)max_threads * DD * sizeof(uint64_t));
    if (A_pool == NULL) return;
    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        uint64_t *A_tmp = A_pool + (size_t)tid * DD;
        #pragma omp for schedule(dynamic, 1)
        for (int oi = 0; oi < n_orb; oi++) {
            int u0 = umat_ptr[oi], u1 = umat_ptr[oi + 1];
            for (int u = u0; u < u1; u++) {
                compute_one_A(umats9 + (size_t)u * 9, uias[u], M, D, pi, pj, pidx_grid, mod, A_tmp);
                int t0 = uterm_ptr[u], t1 = uterm_ptr[u + 1];
                for (int t = t0; t < t1; t++) {
                    size_t off = (size_t)term_slot[t] * DD;
                    uint64_t cr = term_cre[t];
                    if (cr) {
                        uint64_t *dst = B_re + off;
                        for (size_t q = 0; q < DD; q++) {
                            dst[q] = addmod(dst[q], mulmod(cr, A_tmp[q], mod), mod);
                        }
                    }
                    if (is_complex) {
                        uint64_t ci = term_cim[t];
                        if (ci) {
                            uint64_t *dst = B_im + off;
                            for (size_t q = 0; q < DD; q++) {
                                dst[q] = addmod(dst[q], mulmod(ci, A_tmp[q], mod), mod);
                            }
                        }
                    }
                }
            }
        }
    }
    free(A_pool);
}

/* Fast parallel apply_9U for real blocks: out[oi, r] = sum_{slot in [blk_ptr[oi], blk_ptr[oi+1])} sum_c B[slot, r, c] * P[blk_toi[slot], c] mod MOD */
void apply_blocks_real_mod3k(
    int n_orb, int D, uint64_t mod,
    const int32_t *blk_ptr, const int32_t *blk_toi,
    const uint64_t *B_re, const uint64_t *P_in, uint64_t *P_out
) {
    size_t DD = (size_t)D * D;
    #pragma omp parallel for schedule(dynamic, 2)
    for (int oi = 0; oi < n_orb; oi++) {
        int s0 = blk_ptr[oi], s1 = blk_ptr[oi + 1];
        uint64_t *out_row = P_out + (size_t)oi * D;
        for (int r = 0; r < D; r++) {
            __uint128_t acc = 0;
            for (int s = s0; s < s1; s++) {
                const uint64_t *br = B_re + (size_t)s * DD + (size_t)r * D;
                const uint64_t *pv = P_in + (size_t)blk_toi[s] * D;
                for (int c = 0; c < D; c++) {
                    acc += (__uint128_t)br[c] * (__uint128_t)pv[c];
                }
                /* Prevent 128-bit overflow? max acc ~ 280 * 105 * (3^30)^2 ~ 1.2e33 << 3.4e38! Reduce once per row! */
            }
            out_row[r] = (uint64_t)(acc % mod);
        }
    }
}

/* Fast parallel apply_9U for Z_3[i] complex blocks (i^2 = -1)! */
void apply_blocks_complex_mod3k(
    int n_orb, int D, uint64_t mod,
    const int32_t *blk_ptr, const int32_t *blk_toi,
    const uint64_t *B_re, const uint64_t *B_im,
    const uint64_t *P_re, const uint64_t *P_im,
    uint64_t *O_re, uint64_t *O_im
) {
    size_t DD = (size_t)D * D;
    #pragma omp parallel for schedule(dynamic, 2)
    for (int oi = 0; oi < n_orb; oi++) {
        int s0 = blk_ptr[oi], s1 = blk_ptr[oi + 1];
        uint64_t *or_row = O_re + (size_t)oi * D;
        uint64_t *oi_row = O_im + (size_t)oi * D;
        for (int r = 0; r < D; r++) {
            __uint128_t acc_rr = 0, acc_ii = 0, acc_ri = 0;
            for (int s = s0; s < s1; s++) {
                size_t boff = (size_t)s * DD + (size_t)r * D;
                const uint64_t *br = B_re + boff;
                const uint64_t *bi = B_im + boff;
                const uint64_t *pr = P_re + (size_t)blk_toi[s] * D;
                const uint64_t *pi_ = P_im + (size_t)blk_toi[s] * D;
                for (int c = 0; c < D; c++) {
                    acc_rr += (__uint128_t)br[c] * (__uint128_t)pr[c];
                    acc_ii += (__uint128_t)bi[c] * (__uint128_t)pi_[c];
                    acc_ri += (__uint128_t)br[c] * (__uint128_t)pi_[c] + (__uint128_t)bi[c] * (__uint128_t)pr[c];
                }
            }
            uint64_t rr = (uint64_t)(acc_rr % mod);
            uint64_t ii = (uint64_t)(acc_ii % mod);
            or_row[r] = submod(rr, ii, mod);
            oi_row[r] = (uint64_t)(acc_ri % mod);
        }
    }
}

/* ================= EXACT Z_3[i] / 3^K GAUSSIAN ELIMINATION (LU) ================= */
static inline int v3_u64(uint64_t x, int cap) {
    if (x == 0) return cap;
    int v = 0;
    while (x % 3 == 0 && v < cap) { x /= 3; v++; }
    return v;
}

static inline int v3_cplx(uint64_t a, uint64_t b, int cap) {
    int va = v3_u64(a, cap);
    if (va == 0) return 0;
    int vb = v3_u64(b, va);
    return vb < va ? vb : va;
}

static uint64_t invmod_u64(uint64_t a, uint64_t mod) {
    int64_t t = 0, newt = 1;
    int64_t r = (int64_t)mod, newr = (int64_t)(a % mod);
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (t < 0) t += (int64_t)mod;
    return (uint64_t)t;
}

static inline void cmul(uint64_t ar, uint64_t ai, uint64_t br, uint64_t bi, uint64_t mod, uint64_t *or_, uint64_t *oi_) {
    uint64_t rr = mulmod(ar, br, mod);
    uint64_t ii = mulmod(ai, bi, mod);
    *or_ = submod(rr, ii, mod);
    *oi_ = addmod(mulmod(ar, bi, mod), mulmod(ai, br, mod), mod);
}

static inline void cinv_unit(uint64_t ar, uint64_t ai, uint64_t mod, uint64_t *or_, uint64_t *oi_) {
    uint64_t nrm = addmod(mulmod(ar, ar, mod), mulmod(ai, ai, mod), mod);
    uint64_t inrm = invmod_u64(nrm, mod);
    *or_ = mulmod(ar, inrm, mod);
    *oi_ = mulmod(ai ? mod - ai : 0, inrm, mod);
}

/* Exact integer Barrett modular multiply restricted strictly to the proved/tested
 * range 2^38 < mod < 2^39 (specifically mod = 3^24 = 282429536481ULL), where
 * mu = floor(2^78 / mod) satisfies 0 <= floor(a*b/mod) - q <= 2 for all 0 <= a,b < mod.
 * For any other modulus, falls back to exact 128-bit division. */
#define BARRETT_MOD_3_24 282429536481ULL

static inline uint64_t mulmod_fast(uint64_t a, uint64_t b, uint64_t mod, uint64_t mu) {
    if (mod == BARRETT_MOD_3_24) {
        __uint128_t p = (__uint128_t)a * (__uint128_t)b;
        uint64_t q = (uint64_t)(((__uint128_t)(uint64_t)(p >> 38) * (__uint128_t)mu) >> 40);
        uint64_t r = (uint64_t)(p - (__uint128_t)q * (__uint128_t)mod);
        while (r >= mod) r -= mod;
        return r;
    }
    return mulmod(a, b, mod);
}

static inline void cmul_f(uint64_t ar, uint64_t ai, uint64_t br, uint64_t bi, uint64_t mod, uint64_t mu, uint64_t *or_, uint64_t *oi_) {
    uint64_t rr = mulmod_fast(ar, br, mod, mu);
    uint64_t ii = mulmod_fast(ai, bi, mod, mu);
    *or_ = submod(rr, ii, mod);
    *oi_ = addmod(mulmod_fast(ar, bi, mod, mu), mulmod_fast(ai, br, mod, mu), mod);
}

/*
 * Compact in-place minimum-v_3 LU factorization of A (N x N over Z_3[i] / 3^K_mod).
 * Validates 1 <= K_mod <= 30 (ensuring 128-bit dot-product accumulators never overflow
 * up to N <= 10^9) and mod == 3^K_mod; uses Barrett fast path only at mod = 3^24.
 */
int lu_factor_complex_mod3k(
    int N, int K_mod, uint64_t mod,
    uint64_t *U_re, uint64_t *U_im,
    int32_t *piv_row, int32_t *piv_v, uint64_t *inv_re, uint64_t *inv_im
) {
    if (N <= 0 || K_mod < 1 || K_mod > 30 || mod == 0) return -2;
    uint64_t pow3[32];
    pow3[0] = 1;
    for (int k = 1; k <= K_mod; k++) pow3[k] = pow3[k - 1] * 3;
    if (pow3[K_mod] != mod) return -2;
    uint64_t mu = (mod == BARRETT_MOD_3_24) ? (uint64_t)((((__uint128_t)1) << 78) / mod) : 0ULL;
    int max_pv = 0;

    for (int col = 0; col < N; col++) {
        int bv = K_mod + 1, pr = -1;
        for (int r = col; r < N; r++) {
            uint64_t ur = U_re[(size_t)r * N + col];
            uint64_t ui = U_im[(size_t)r * N + col];
            if (ur | ui) {
                int v = v3_cplx(ur, ui, bv);
                if (v < bv) { bv = v; pr = r; if (bv == 0) break; }
            }
        }
        if (pr == -1 || bv >= K_mod - 2) return -1;
        if (bv > max_pv) max_pv = bv;
        piv_row[col] = pr;
        if (pr != col) {
            size_t o1 = (size_t)col * N, o2 = (size_t)pr * N;
            for (int c = 0; c < N; c++) {
                uint64_t t = U_re[o1 + c]; U_re[o1 + c] = U_re[o2 + c]; U_re[o2 + c] = t;
                t = U_im[o1 + c]; U_im[o1 + c] = U_im[o2 + c]; U_im[o2 + c] = t;
            }
        }
        uint64_t pv = pow3[bv];
        uint64_t dr = U_re[(size_t)col * N + col] / pv;
        uint64_t di = U_im[(size_t)col * N + col] / pv;
        uint64_t ir, ii;
        cinv_unit(dr, di, mod, &ir, &ii);
        piv_v[col] = bv; inv_re[col] = ir; inv_im[col] = ii;

        const uint64_t *Upr = U_re + (size_t)col * N;
        const uint64_t *Upi = U_im + (size_t)col * N;

        #pragma omp parallel for schedule(static) if (N - col > 64)
        for (int r = col + 1; r < N; r++) {
            uint64_t *Urr = U_re + (size_t)r * N;
            uint64_t *Uri = U_im + (size_t)r * N;
            if ((Urr[col] | Uri[col]) == 0) continue;
            uint64_t qr = Urr[col] / pv, qi = Uri[col] / pv;
            uint64_t fr, fi;
            cmul_f(qr, qi, ir, ii, mod, mu, &fr, &fi);
            Urr[col] = fr; Uri[col] = fi;
            for (int c = col + 1; c < N; c++) {
                uint64_t pr_v, pi_v;
                cmul_f(fr, fi, Upr[c], Upi[c], mod, mu, &pr_v, &pi_v);
                Urr[c] = submod(Urr[c], pr_v, mod);
                Uri[c] = submod(Uri[c], pi_v, mod);
            }
        }
    }
    return max_pv;
}

/* Solve A * x = rhs mod 3^K using compact factored LU! Returns 0 on exact divisibility, or -(r+1) if row r wasn't divisible by 3^{piv_v[r]}! */
int lu_solve_complex_mod3k(
    int N, int K_mod, uint64_t mod,
    const uint64_t *U_re, const uint64_t *U_im,
    const int32_t *piv_row, const int32_t *piv_v, const uint64_t *inv_re, const uint64_t *inv_im,
    const uint64_t *rhs_re, const uint64_t *rhs_im,
    uint64_t *x_re, uint64_t *x_im
) {
    if (N <= 0 || K_mod < 1 || K_mod > 30 || mod == 0) return -2;
    uint64_t pow3[32];
    pow3[0] = 1;
    for (int k = 1; k <= K_mod; k++) pow3[k] = pow3[k - 1] * 3;
    if (pow3[K_mod] != mod) return -2;
    uint64_t mu = (mod == BARRETT_MOD_3_24) ? (uint64_t)((((__uint128_t)1) << 78) / mod) : 0ULL;
    uint64_t *y_re = (uint64_t *)malloc((size_t)N * sizeof(uint64_t));
    uint64_t *y_im = (uint64_t *)malloc((size_t)N * sizeof(uint64_t));
    if (!y_re || !y_im) { free(y_re); free(y_im); return -3; }
    memcpy(y_re, rhs_re, (size_t)N * sizeof(uint64_t));
    memcpy(y_im, rhs_im, (size_t)N * sizeof(uint64_t));
    int bad_row = 0;

    /* Apply ALL row permutations P * rhs FIRST (since PA = LU swaps full rows 0..N-1)! */
    for (int col = 0; col < N; col++) {
        int pr = piv_row[col];
        if (pr != col) {
            uint64_t t = y_re[col]; y_re[col] = y_re[pr]; y_re[pr] = t;
            t = y_im[col]; y_im[col] = y_im[pr]; y_im[pr] = t;
        }
    }
    /* Forward substitution L * y' = P * rhs! */
    for (int col = 0; col < N; col++) {
        uint64_t yc_r = y_re[col], yc_i = y_im[col];
        if ((yc_r | yc_i) == 0) continue;
        for (int r = col + 1; r < N; r++) {
            uint64_t fr = U_re[(size_t)r * N + col];
            uint64_t fi = U_im[(size_t)r * N + col];
            if ((fr | fi) == 0) continue;
            uint64_t pr_v, pi_v;
            cmul_f(fr, fi, yc_r, yc_i, mod, mu, &pr_v, &pi_v);
            y_re[r] = submod(y_re[r], pr_v, mod);
            y_im[r] = submod(y_im[r], pi_v, mod);
        }
    }

    for (int r = N - 1; r >= 0; r--) {
        const uint64_t *Ur = U_re + (size_t)r * N;
        const uint64_t *Ui = U_im + (size_t)r * N;
        __uint128_t rr = 0, ii = 0, ri = 0;
        for (int c = r + 1; c < N; c++) {
            rr += (__uint128_t)Ur[c] * x_re[c];
            ii += (__uint128_t)Ui[c] * x_im[c];
            ri += (__uint128_t)Ur[c] * x_im[c] + (__uint128_t)Ui[c] * x_re[c];
        }
        uint64_t sr = submod((uint64_t)(rr % mod), (uint64_t)(ii % mod), mod);
        uint64_t si = (uint64_t)(ri % mod);
        uint64_t vr = submod(y_re[r], sr, mod);
        uint64_t vi = submod(y_im[r], si, mod);
        int v = piv_v[r];
        if (v > 0) {
            if ((vr % pow3[v]) != 0 || (vi % pow3[v]) != 0) {
                if (!bad_row) bad_row = -(r + 1);
            }
            vr /= pow3[v]; vi /= pow3[v];
        }
        cmul(vr, vi, inv_re[r], inv_im[r], mod, &x_re[r], &x_im[r]);
    }
    free(y_re); free(y_im);
    return bad_row;
}
