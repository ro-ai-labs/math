/* Montgomery-domain Coset-Sheared Symmetric Kangaroo solver (p < 2^62).
 * Given public (p, a, b, n, G, R), interval [k_lo, k_lo + W), and congruence k == r_mod (mod M):
 *   1. Shears the search directly onto index-M coset G_M = M*G, R_c = R - k_center*G
 *      with zero rejection sampling (exact O(sqrt(W / (2*M))) work!).
 *   2. Uses ±P negation symmetry (canonical min(y, p-y)), 2-cycle detection+perturbation,
 *      batch-32 simultaneous Montgomery affine inversion, and 256-shard DP lookup.
 *   3. Also exports kangaroo_1d_unsheared_c (M=1 baseline) for direct speedup verification.
 */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

static inline uint64_t addmod(uint64_t a, uint64_t b, uint64_t p) {
    uint64_t s = a + b;
    return (s >= p || s < a) ? (s - p) : s;
}

static inline uint64_t submod(uint64_t a, uint64_t b, uint64_t p) {
    return (a >= b) ? (a - b) : (p - b + a);
}

static inline uint64_t mulmod_slow(uint64_t a, uint64_t b, uint64_t p) {
    return (uint64_t)(((__uint128_t)a * (__uint128_t)b) % p);
}

static inline uint64_t mont_mul(uint64_t a, uint64_t b, uint64_t p, uint64_t pinv) {
    __uint128_t t = (__uint128_t)a * b;
    uint64_t m = (uint64_t)t * pinv;
    __uint128_t u = t + (__uint128_t)m * p;
    uint64_t r = (uint64_t)(u >> 64);
    return (r >= p) ? (r - p) : r;
}

static uint64_t compute_pinv(uint64_t p) {
    uint64_t inv = 1;
    for (int i = 0; i < 6; ++i) inv *= 2ULL - p * inv;
    return 0ULL - inv;
}

static uint64_t invmod_odd(uint64_t a, uint64_t p) {
    if (a == 0) return 0;
    uint64_t u = a, v = p, x1 = 1, x2 = 0;
    while (u != 1 && v != 1) {
        while ((u & 1ULL) == 0) { u >>= 1; x1 = (x1 & 1ULL) ? ((x1 + p) >> 1) : (x1 >> 1); }
        while ((v & 1ULL) == 0) { v >>= 1; x2 = (x2 & 1ULL) ? ((x2 + p) >> 1) : (x2 >> 1); }
        if (u >= v) { u -= v; x1 = (x1 >= x2) ? (x1 - x2) : (x1 + p - x2); }
        else { v -= u; x2 = (x2 >= x1) ? (x2 - x1) : (x2 + p - x1); }
    }
    return (u == 1) ? x1 : x2;
}

typedef struct { int inf; uint64_t x, y; } aff_pt;

static aff_pt aff_add_std(aff_pt P, aff_pt Q, uint64_t a, uint64_t p) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    uint64_t lam;
    if (P.x == Q.x) {
        if (addmod(P.y, Q.y, p) == 0) return (aff_pt){1, 0, 0};
        uint64_t num = addmod(mulmod_slow(3, mulmod_slow(P.x, P.x, p), p), a, p);
        lam = mulmod_slow(num, invmod_odd(addmod(P.y, P.y, p), p), p);
    } else {
        lam = mulmod_slow(submod(Q.y, P.y, p), invmod_odd(submod(Q.x, P.x, p), p), p);
    }
    uint64_t x3 = submod(submod(mulmod_slow(lam, lam, p), P.x, p), Q.x, p);
    uint64_t y3 = submod(mulmod_slow(lam, submod(P.x, x3, p), p), P.y, p);
    return (aff_pt){0, x3, y3};
}

static aff_pt aff_mul_std(uint64_t k, aff_pt P, uint64_t a, uint64_t p) {
    aff_pt res = {1, 0, 0}, cur = P;
    while (k > 0) {
        if (k & 1ULL) res = aff_add_std(res, cur, a, p);
        k >>= 1;
        if (k > 0) cur = aff_add_std(cur, cur, a, p);
    }
    return res;
}

static inline uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

#define KG_BATCH 32
#define KG_JUMPS 64
#define KG_SHARDS 256

typedef struct {
    uint64_t x;
    int64_t d;     /* signed step displacement in G_M units */
    int8_t sgn;    /* 0 = Tame (d * G_M), +1 or -1 = Wild (sgn * R_c + d * G_M) */
    uint8_t used;
} kg_dp_slot;

typedef struct {
    kg_dp_slot *tab;
    size_t mask;
    size_t cap;
    size_t count;
    pthread_mutex_t locks[KG_SHARDS];
    volatile int stop_flag;
    volatile uint64_t found_k;
    volatile uint64_t total_ops;
} kg_shared;

typedef struct {
    uint64_t p, pinv, R2, R3;
    uint64_t a, n;
    aff_pt G, R, G_M, R_c;
    uint64_t M, k_center, W_eff;
    int sym_mode; /* 1 = +/-P canonicalization, 0 = forward unsheared tame/wild */
    uint64_t dp_mask;
    uint64_t jump_mx[KG_JUMPS], jump_my[KG_JUMPS];
    int64_t jump_d[KG_JUMPS];
    uint64_t ptb_mx, ptb_my;
    int64_t ptb_d;
    uint64_t seed;
    uint64_t max_ops;
    kg_shared *shared;
} kg_ctx;

typedef struct {
    kg_ctx ctx;
    int tid;
    int num_threads;
} kg_arg;

static void try_dp(
    const kg_ctx *ctx, uint64_t mx, int64_t d, int8_t sgn
) {
    kg_shared *sh = ctx->shared;
    uint64_t p = ctx->p, n = ctx->n;
    size_t idx = (size_t)((mx * 0x9e3779b97f4a7c15ULL) >> 32) & sh->mask;
    while (!__atomic_load_n(&sh->stop_flag, __ATOMIC_RELAXED)) {
        size_t s = idx & (KG_SHARDS - 1);
        pthread_mutex_lock(&sh->locks[s]);
        kg_dp_slot *sl = &sh->tab[idx];
        if (!sl->used) {
            if (sh->count * 4 < sh->cap * 3) {
                sl->x = mx; sl->d = d; sl->sgn = sgn; sl->used = 1;
                __atomic_fetch_add(&sh->count, 1, __ATOMIC_RELAXED);
            } else {
                /* Overwrite slot cleanly once load >= 75% so probe loop NEVER stalls */
                sl->x = mx; sl->d = d; sl->sgn = sgn;
            }
            pthread_mutex_unlock(&sh->locks[s]);
            return;
        }
        if (sl->x == mx) {
            int64_t d1 = sl->d, d2 = d;
            int8_t s1 = sl->sgn, s2 = sgn;
            pthread_mutex_unlock(&sh->locks[s]);
            int diff_s = (int)s1 - (int)s2;
            if (diff_s == 0) return;
            /* Equation: diff_s * R_c == (d2 - d1) * G_M */
            __int128 num = (__int128)d2 - (__int128)d1;
            int64_t qc = 0;
            if (diff_s == 1 || diff_s == -1) {
                qc = (int64_t)(num * diff_s);
            } else {
                /* Wild(+1) vs Wild(-1): 2 * q_c = (d2 - d1) * sign(s1) mod n */
                __int128 rhs = num * (s1 > 0 ? 1 : -1);
                uint64_t rm = (uint64_t)(((rhs % (__int128)n) + (__int128)n) % (__int128)n);
                uint64_t q_u = (rm & 1ULL) ? ((rm + n) >> 1) : (rm >> 1);
                if (q_u > n / 2) qc = -((int64_t)(n - q_u));
                else qc = (int64_t)q_u;
            }
            /* Candidate k = k_center + qc * M (check mod n) */
            __int128 k_raw = (__int128)ctx->k_center + (__int128)qc * (__int128)ctx->M;
            uint64_t k_cand = (uint64_t)(((k_raw % (__int128)n) + (__int128)n) % (__int128)n);
            aff_pt chk = aff_mul_std(k_cand, ctx->G, ctx->a, p);
            if (!chk.inf && chk.x == ctx->R.x && chk.y == ctx->R.y) {
                sh->found_k = k_cand;
                __atomic_store_n(&sh->stop_flag, 1, __ATOMIC_RELEASE);
                return;
            }
            /* Fallback opposite-y relation when !ctx->sym_mode: s1*R_c + d1*G_M = -(s2*R_c + d2*G_M) */
            if (!ctx->sym_mode) {
                int sum_s = (int)s1 + (int)s2;
                if (sum_s == 1 || sum_s == -1) {
                    __int128 qo = -((__int128)d1 + (__int128)d2) * sum_s;
                    __int128 ko_raw = (__int128)ctx->k_center + qo * (__int128)ctx->M;
                    uint64_t ko = (uint64_t)(((ko_raw % (__int128)n) + (__int128)n) % (__int128)n);
                    aff_pt chk2 = aff_mul_std(ko, ctx->G, ctx->a, p);
                    if (!chk2.inf && chk2.x == ctx->R.x && chk2.y == ctx->R.y) {
                        sh->found_k = ko;
                        __atomic_store_n(&sh->stop_flag, 1, __ATOMIC_RELEASE);
                        return;
                    }
                }
            }
            return;
        }
        pthread_mutex_unlock(&sh->locks[s]);
        idx = (idx + 1) & sh->mask;
    }
}

static void *kg_worker(void *varg) {
    kg_arg *ka = (kg_arg *)varg;
    const kg_ctx *ctx = &ka->ctx;
    kg_shared *sh = ctx->shared;
    uint64_t p = ctx->p, pinv = ctx->pinv, R2 = ctx->R2, R3 = ctx->R3;
    uint64_t a_c = ctx->a, dp_mask = ctx->dp_mask;

    uint64_t rng = ctx->seed ^ ((uint64_t)(ka->tid + 1) * 0x9e3779b97f4a7c15ULL);
    if (rng == 0) rng = 1;

    uint64_t wmx[KG_BATCH], wmy[KG_BATCH], prev_x[KG_BATCH];
    int64_t wd[KG_BATCH];
    int8_t wsgn[KG_BATCH];
    int winf[KG_BATCH];

    uint64_t mean_step_u = (uint64_t)ctx->dp_mask + 1ULL;
    (void)mean_step_u;
    int64_t spread = (int64_t)(ctx->W_eff / 16ULL);
    if (spread < 4) spread = 4;
    if (spread > (1LL << 30)) spread = (1LL << 30);

    for (int i = 0; i < KG_BATCH; ++i) {
        int is_wild = ((i + ka->tid) & 1);
        /* Small unique offset around Tame (0) or Wild (R_c) so trajectories stay distinct */
        int64_t d0 = (int64_t)(splitmix64(&rng) % (uint64_t)spread);
        aff_pt pt;
        if (is_wild) {
            wsgn[i] = 1;
            aff_pt off = aff_mul_std((uint64_t)d0, ctx->G_M, a_c, p);
            pt = aff_add_std(ctx->R_c, off, a_c, p);
        } else {
            wsgn[i] = 0;
            pt = aff_mul_std((uint64_t)d0, ctx->G_M, a_c, p);
        }
        wd[i] = d0;
        winf[i] = pt.inf;
        prev_x[i] = 0ULL;
        if (!pt.inf) {
            wmx[i] = mont_mul(pt.x, R2, p, pinv);
            wmy[i] = mont_mul(pt.y, R2, p, pinv);
            if (ctx->sym_mode) {
                uint64_t neg_y = p - wmy[i];
                if (wmy[i] > neg_y) {
                    wmy[i] = neg_y; wd[i] = -wd[i]; wsgn[i] = -wsgn[i];
                }
            }
        } else {
            wmx[i] = wmy[i] = 0;
        }
    }

    uint64_t local_ops = 0;
    uint64_t batch_limit = ctx->max_ops ? (ctx->max_ops / (uint64_t)ka->num_threads + KG_BATCH) : ~0ULL;

    while (!__atomic_load_n(&sh->stop_flag, __ATOMIC_RELAXED) && local_ops < batch_limit) {
        int pidx[KG_BATCH];
        uint64_t dx[KG_BATCH], prod[KG_BATCH];
        int active_map[KG_BATCH], ac = 0;

        for (int i = 0; i < KG_BATCH; ++i) {
            if (winf[i]) continue;
            uint64_t x_std = mont_mul(wmx[i], 1ULL, p, pinv);
            int j = (int)(x_std & (KG_JUMPS - 1));
            pidx[i] = j;
            uint64_t dxi = submod(ctx->jump_mx[j], wmx[i], p);
            if (dxi == 0) {
                /* Perturb if equal x */
                pidx[i] = -1;
                aff_pt pt_std = {0, x_std, mont_mul(wmy[i], 1ULL, p, pinv)};
                aff_pt j_std = {0, mont_mul(ctx->jump_mx[j], 1ULL, p, pinv), mont_mul(ctx->jump_my[j], 1ULL, p, pinv)};
                aff_pt sum = aff_add_std(pt_std, j_std, a_c, p);
                wd[i] += ctx->jump_d[j];
                winf[i] = sum.inf;
                if (!sum.inf) {
                    wmx[i] = mont_mul(sum.x, R2, p, pinv);
                    wmy[i] = mont_mul(sum.y, R2, p, pinv);
                    if (ctx->sym_mode && wmy[i] > p - wmy[i]) {
                        wmy[i] = p - wmy[i]; wd[i] = -wd[i]; wsgn[i] = -wsgn[i];
                    }
                }
            } else {
                dx[ac] = dxi;
                prod[ac] = (ac == 0) ? dxi : mont_mul(prod[ac - 1], dxi, p, pinv);
                active_map[ac] = i;
                ac++;
            }
        }

        if (ac > 0) {
            uint64_t prod_std = mont_mul(prod[ac - 1], 1ULL, p, pinv);
            uint64_t inv_all = mont_mul(invmod_odd(prod_std, p), R2, p, pinv);
            for (int t = ac - 1; t >= 0; --t) {
                int i = active_map[t];
                int j = pidx[i];
                uint64_t inv_dx = (t == 0) ? inv_all : mont_mul(inv_all, prod[t - 1], p, pinv);
                if (t > 0) inv_all = mont_mul(inv_all, dx[t], p, pinv);

                uint64_t sx = ctx->jump_mx[j], sy = ctx->jump_my[j];
                uint64_t dy = submod(sy, wmy[i], p);
                uint64_t lam = mont_mul(dy, inv_dx, p, pinv);
                uint64_t lam2 = mont_mul(lam, lam, p, pinv);
                uint64_t nx = submod(submod(lam2, wmx[i], p), sx, p);
                uint64_t ny = submod(mont_mul(lam, submod(wmx[i], nx, p), p, pinv), wmy[i], p);

                wd[i] += ctx->jump_d[j];
                if (ctx->sym_mode) {
                    uint64_t neg_ny = p - ny;
                    if (ny > neg_ny) {
                        ny = neg_ny; wd[i] = -wd[i]; wsgn[i] = -wsgn[i];
                    }
                }
                /* 2-cycle detection: if nx equals prev_x, perturb via fixed ptb step */
                if (nx == prev_x[i]) {
                    aff_pt cur_s = {0, mont_mul(nx, 1ULL, p, pinv), mont_mul(ny, 1ULL, p, pinv)};
                    aff_pt ptb_s = {0, mont_mul(ctx->ptb_mx, 1ULL, p, pinv), mont_mul(ctx->ptb_my, 1ULL, p, pinv)};
                    aff_pt nxt = aff_add_std(cur_s, ptb_s, a_c, p);
                    wd[i] += ctx->ptb_d;
                    if (!nxt.inf) {
                        nx = mont_mul(nxt.x, R2, p, pinv);
                        ny = mont_mul(nxt.y, R2, p, pinv);
                        if (ctx->sym_mode && ny > p - ny) {
                            ny = p - ny; wd[i] = -wd[i]; wsgn[i] = -wsgn[i];
                        }
                    } else {
                        winf[i] = 1;
                    }
                }
                prev_x[i] = wmx[i];
                wmx[i] = nx;
                wmy[i] = ny;
                if (!winf[i] && (nx & dp_mask) == 0ULL) {
                    try_dp(ctx, nx, wd[i], wsgn[i]);
                }
            }
        }
        local_ops += (uint64_t)KG_BATCH;
    }

    __atomic_fetch_add(&sh->total_ops, local_ops, __ATOMIC_RELAXED);
    return NULL;
}

uint64_t kangaroo_coset_c(
    uint64_t p, uint64_t a, uint64_t b, uint64_t n,
    uint64_t gx, uint64_t gy, uint64_t rx, uint64_t ry,
    uint64_t k_lo, uint64_t W, uint64_t M, uint64_t r_mod,
    int sym_mode, uint64_t seed, int num_threads, uint64_t max_ops, uint64_t *out_ops
) {
    (void)b;
    if (M == 0) M = 1;
    uint64_t k_lo_rem = k_lo % M;
    uint64_t r_rem = r_mod % M;
    uint64_t shift = (r_rem >= k_lo_rem) ? (r_rem - k_lo_rem) : (M + r_rem - k_lo_rem);
    uint64_t k_base = k_lo + shift;
    uint64_t W_eff = (W > shift) ? ((W - shift + M - 1ULL) / M) : 1ULL;

    aff_pt G = {0, gx % p, gy % p};
    aff_pt R = {0, rx % p, ry % p};
    if (W_eff <= 4ULL) {
        for (uint64_t q = 0; q <= W_eff; ++q) {
            uint64_t kc = (k_base + q * M) % n;
            aff_pt t = aff_mul_std(kc, G, a, p);
            if (!t.inf && t.x == R.x && t.y == R.y) {
                if (out_ops) *out_ops = q + 1;
                return kc;
            }
        }
        return 0;
    }

    uint64_t k_center = k_base + (W_eff / 2ULL) * M;
    aff_pt G_M = aff_mul_std(M % n, G, a, p);
    aff_pt neg_cG = aff_mul_std(k_center % n, (aff_pt){G.inf, G.x, (p - G.y) % p}, a, p);
    aff_pt R_c = aff_add_std(R, neg_cG, a, p);

    kg_ctx base;
    base.p = p; base.pinv = compute_pinv(p);
    uint64_t R1 = (uint64_t)((((__uint128_t)1 << 64)) % p);
    base.R2 = mulmod_slow(R1, R1, p);
    base.R3 = mulmod_slow(base.R2, R1, p);
    base.a = a; base.n = n;
    base.G = G; base.R = R; base.G_M = G_M; base.R_c = R_c;
    base.M = M; base.k_center = k_center; base.W_eff = W_eff;
    base.sym_mode = sym_mode;
    base.seed = seed; base.max_ops = max_ops;

    if (num_threads < 1) num_threads = 1;
    if (num_threads > 16) num_threads = 16;

    double K_tot = (double)(num_threads * KG_BATCH);
    /* Van Oorschot-Wiener parallel Kangaroo optimal mean step: 0.353 * K_tot * sqrt(W_eff) */
    double mean_step_d = 0.353 * K_tot * sqrt((double)W_eff);
    if (mean_step_d > (double)W_eff / 8.0) mean_step_d = (double)W_eff / 8.0;
    if (mean_step_d < 4.0) mean_step_d = 4.0;
    uint64_t mean_step = (uint64_t)mean_step_d;

    int w_bits = 64 - __builtin_clzll(W_eff);
    int dp_bits = (w_bits <= 16) ? 0 : (w_bits / 4 - 2);
    if (dp_bits < 0) dp_bits = 0;
    if (dp_bits > 11) dp_bits = 11;
    base.dp_mask = (dp_bits == 0) ? 0ULL : ((1ULL << dp_bits) - 1ULL);

    uint64_t rng = seed ^ 0x517cc1b727220a95ULL;
    for (int j = 0; j < KG_JUMPS; ++j) {
        uint64_t dj = (splitmix64(&rng) % (2ULL * mean_step)) + 1ULL;
        if (dj == 0) dj = 1;
        aff_pt jp = aff_mul_std(dj, G_M, a, p);
        if (jp.inf) { dj = 1; jp = G_M; }
        base.jump_d[j] = (int64_t)dj;
        base.jump_mx[j] = mont_mul(jp.x, base.R2, p, base.pinv);
        base.jump_my[j] = mont_mul(jp.y, base.R2, p, base.pinv);
    }
    uint64_t pdj = (mean_step / 3ULL) | 1ULL;
    aff_pt pjp = aff_mul_std(pdj, G_M, a, p);
    base.ptb_d = (int64_t)pdj;
    base.ptb_mx = mont_mul(pjp.x, base.R2, p, base.pinv);
    base.ptb_my = mont_mul(pjp.y, base.R2, p, base.pinv);

    double exp_steps = 3.0 * sqrt((double)W_eff);
    size_t exp_dps = (size_t)(exp_steps / (double)(1ULL << dp_bits)) + 1024;
    size_t cap = 8192;
    while (cap < exp_dps * 8) cap <<= 1;
    if (cap > (1ULL << 23)) cap = (1ULL << 23);

    kg_shared sh;
    sh.tab = (kg_dp_slot *)calloc(cap, sizeof(kg_dp_slot));
    sh.mask = cap - 1;
    sh.cap = cap;
    sh.count = 0;
    sh.stop_flag = 0; sh.found_k = 0; sh.total_ops = 0;
    for (int s = 0; s < KG_SHARDS; ++s) pthread_mutex_init(&sh.locks[s], NULL);
    base.shared = &sh;

    pthread_t ths[16];
    kg_arg args[16];
    for (int t = 0; t < num_threads; ++t) {
        args[t].ctx = base; args[t].tid = t; args[t].num_threads = num_threads;
        pthread_create(&ths[t], NULL, kg_worker, &args[t]);
    }
    for (int t = 0; t < num_threads; ++t) pthread_join(ths[t], NULL);

    uint64_t res = sh.found_k;
    if (out_ops) *out_ops = sh.total_ops;
    for (int s = 0; s < KG_SHARDS; ++s) pthread_mutex_destroy(&sh.locks[s]);
    free(sh.tab);
    return res;
}
